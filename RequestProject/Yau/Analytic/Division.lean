import RequestProject.Yau.Basic.Convergent

/-! Analytic division by a finite list with specified initial monomials.
Distinct prime weights encode exponents. Taking high powers of the weights
makes the strictly higher terms summable with total norm less than one. -/
open Finsupp Filter Topology
noncomputable section
set_option maxHeartbeats 1800000
namespace Yau.AnalyticDivision
abbrev E (n : ℕ) := Fin n →₀ ℕ
variable {n : ℕ}
class Priority where
  gap : ℕ
instance (priority := low) defaultPriority : Priority := ⟨0⟩
section
variable [o : Priority]
def index (i : Fin n) := if i.val = 0 then 0 else i.val + o.gap
def prime (i : Fin n) := Nat.nth Nat.Prime (index i)
lemma prime_ok (i : Fin n) : Nat.Prime (prime i) := Nat.prime_nth_prime _
lemma prime_inj : Function.Injective (prime (n := n)) := by
  intro i j h
  have h' : index i = index j := (Nat.nth_strictMono Nat.infinite_setOf_prime).injective h
  apply Fin.ext
  unfold index at h'
  split_ifs at h' <;> omega
def code (a : E n) := ∏ i, prime i ^ a i
lemma code_pos (a : E n) : 0 < code a :=
  Finset.prod_pos fun i _ => pow_pos (prime_ok i).pos _
lemma decode (a : E n) (i : Fin n) : (code a).factorization (prime i) = a i := by
  rw [code,Nat.factorization_prod (fun j _ => pow_ne_zero _ (prime_ok j).ne_zero),
    Finsupp.finset_sum_apply]
  simp [fun j => (prime_ok j).factorization_pow (k := a j),single_apply,prime_inj.eq_iff]
lemma code_inj : Function.Injective (code (n := n)) := by
  intro a b h
  ext i
  rw [← decode a i,← decode b i,h]
def w (a : E n) : ℝ := code a
lemma wpos (a : E n) : 0 < w a := by unfold w; exact_mod_cast code_pos a
lemma wadd (a b : E n) : w (a+b) = w a * w b := by
  simp [w,code,pow_add,Finset.prod_mul_distrib]
lemma wlow (a : E n) : (2 : ℝ)^a.degree ≤ w a := by
  unfold w code
  rw [degree_eq_sum,← Finset.prod_pow_eq_pow_sum,Nat.cast_prod]
  exact Finset.prod_le_prod (fun _ _ => by positivity) fun i _ => by
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast (prime_ok i).two_le) _
lemma wupper : ∃ M : ℝ, 0 < M ∧ ∀ a : E n, w a ≤ M^a.degree := by
  let M := 1 + ∑ i : Fin n, (prime i : ℝ)
  refine ⟨M,by unfold M; positivity,fun a => ?_⟩
  rw [w,code,Nat.cast_prod,degree_eq_sum,← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod (fun _ _ => by positivity) fun i _ => ?_
  rw [Nat.cast_pow]
  apply pow_le_pow_left₀ (by positivity)
  exact (Finset.single_le_sum (f := fun i : Fin n => (prime i : ℝ))
    (fun _ _ => by positivity) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)

lemma growth (F : ConvSeries n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k : ℕ in atTop, ∀ a, ‖F.val a‖ ≤ C * w a ^ k := by
  obtain ⟨C,R,hR,h⟩ := F.property
  have hc := IsConvergent.nonneg_const h
  refine ⟨C,hc,?_⟩
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually
    (eventually_ge_atTop R)] with k hk a
  refine (h a).trans (mul_le_mul_of_nonneg_left ?_ hc)
  refine (pow_le_pow_left₀ hR hk _).trans ?_
  rw [← pow_mul,mul_comm,pow_mul]
  exact pow_le_pow_left₀ (by positivity) (wlow a) _

def cost (F : ConvSeries n) (b : E n) (k : ℕ) (a : E n) :=
  if code b < code a then ‖F.val a‖ * (w b / w a)^k else 0
lemma cost_pos (F : ConvSeries n) (b : E n) (k : ℕ) (a : E n) : 0 ≤ cost F b k a := by
  unfold cost
  have := wpos a
  have := wpos b
  split <;> positivity

lemma small (F : ConvSeries n) (b : E n) :
    (∀ᶠ k : ℕ in atTop, Summable (cost F b k)) ∧
    Tendsto (fun k => ∑' a, cost F b k a) atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := growth F
  obtain ⟨d,hd⟩ := h.exists
  let B (a : E n) := C * w b ^ (d+2) * (1 / (w a)^2)
  have hb := wpos b
  have hsum : Summable B := Summable.mul_left _
    ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).comp_injective
      (code_inj (n:=n)))
  have he : ∀ᶠ k in atTop, ∀ a, ‖cost F b k a‖ ≤ B a := by
    filter_upwards [eventually_ge_atTop (d+2)] with k hk a
    rw [Real.norm_of_nonneg (cost_pos _ _ _ _)]
    have ha := wpos a
    unfold cost B
    split
    next hlt =>
      have hr : w b / w a < 1 := (div_lt_one ha).mpr (by unfold w; exact_mod_cast hlt)
      apply (mul_le_mul (hd a) (pow_le_pow_of_le_one (by positivity) hr.le hk)
        (by positivity) (by positivity)).trans
      rw [div_pow,pow_add (w a)]
      exact le_of_eq (by field_simp)
    next => positivity
  refine ⟨he.mono fun k hk => hsum.of_norm_bounded hk,?_⟩
  have hl (a : E n) : Tendsto (fun k => cost F b k a) atTop (𝓝 0) := by
    unfold cost
    by_cases hlt : code b < code a
    · have ha := wpos a
      have hr : w b / w a < 1 := (div_lt_one ha).mpr (by unfold w; exact_mod_cast hlt)
      simpa [hlt] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr).const_mul ‖F.val a‖
    simp [hlt]
  simpa using tendsto_tsum_of_dominated_convergence (f := cost F b) (g := fun _ => 0) hsum hl he

variable {ι : Type} [Fintype ι] [DecidableEq ι]
open Classical in
def owner (b : ι → E n) (a : E n) : Option ι :=
  if h : ∃ i, b i ≤ a then some h.choose else none
omit [DecidableEq ι] o in
lemma own (b : ι → E n) (a : E n) (i : ι) (h : owner b a = some i) : b i ≤ a := by
  unfold owner at h
  split at h
  next he => rw [← Option.some.inj h]; exact he.choose_spec
  next => contradiction

variable (b : ι → E n) (g : ι → ConvSeries n) (F : ConvSeries n)
def qpart (u : E n → ℂ) (i : ι) : MvPowerSeries (Fin n) ℂ :=
  fun a => if owner b (b i + a) = some i then u (b i + a) else 0
omit [DecidableEq ι] [Fintype ι] in
lemma drop (a : E n) (p : ↥(Finset.antidiagonal a)) (i : ι)
    (h : code (b i) < code p.val.1) : code (b i + p.val.2) < code a := by
  have he : p.val.1 + p.val.2 = a := Finset.mem_antidiagonal.mp p.property
  have hw : w (b i + p.val.2) < w a := by
    rw [wadd,← congrArg w he,wadd]
    exact mul_lt_mul_of_pos_right (by unfold w; exact_mod_cast h) (wpos _)
  unfold w at hw
  exact_mod_cast hw

def residual (a : E n) : ℂ :=
  F.val a - ∑ i, ∑ p : ↥(Finset.antidiagonal a),
    if _h : code (b i) < code p.val.1 then
      (g i).val p.val.1 * (if owner b (b i + p.val.2) = some i then
        residual (b i + p.val.2) else 0) else 0
termination_by code a
decreasing_by exact drop b a p i _h

def err (u : E n → ℂ) (i : ι) (p : E n × E n) :=
  if code (b i) < code p.1 then (g i).val p.1 * qpart b u i p.2 else 0
lemma residual_eq (a : E n) :
    residual b g F a = F.val a - ∑ i, ∑ p ∈ Finset.antidiagonal a, err b g (residual b g F) i p := by
  rw [residual]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  conv_rhs => rw [← Finset.sum_attach]
  simp only [Finset.attach_eq_univ,err,qpart,dite_eq_ite]

lemma residual_bound :
    ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ a, ‖residual b g F a‖ ≤ C * w a ^ k := by
  obtain ⟨C,hC,h⟩ := growth F
  have ht : Tendsto (fun k => ∑ i, ∑' a, cost (g i) (b i) k a) atTop (𝓝 0) := by
    simpa using tendsto_finset_sum (f := fun i k => ∑' a, cost (g i) (b i) k a)
      Finset.univ (fun i _ => (small (g i) (b i)).2)
  have hs : ∀ᶠ k in atTop, ∀ i, Summable (cost (g i) (b i) k) :=
    eventually_all.mpr fun i => (small _ _).1
  obtain ⟨k,hk,hks,hkt⟩ := (h.and (hs.and (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))))).exists
  refine ⟨2*C,k,by positivity,?_⟩
  intro a
  induction a using (measure code).wf.induction with
  | h a ih =>
    let D := 2*C*w a^k
    have ha := wpos a
    have hD : 0 ≤ D := by unfold D; positivity
    have he (i : ι) (p : E n × E n) (hp : p ∈ Finset.antidiagonal a) :
        ‖err b g (residual b g F) i p‖ ≤ D * cost (g i) (b i) k p.1 := by
      unfold err cost
      split
      next hlt =>
        rw [norm_mul]
        unfold qpart
        split
        next =>
          apply (mul_le_mul_of_nonneg_left (ih _ (drop b a ⟨p,hp⟩ i hlt)) (norm_nonneg _)).trans
          have hp' := wpos p.1
          unfold D
          simp only [wadd,← congrArg w (Finset.mem_antidiagonal.mp hp),div_pow,mul_pow]
          exact le_of_eq (by field_simp)
        next => rw [norm_zero,mul_zero]; have := wpos p.1; have := wpos (b i); positivity
      next => simp
    have hj (i : ι) : ‖∑ p ∈ Finset.antidiagonal a, err b g (residual b g F) i p‖ ≤
        D * ∑' t, cost (g i) (b i) k t := by
      apply (norm_sum_le _ _).trans
      apply (Finset.sum_le_sum (he i)).trans
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ hD
      rw [← Finset.sum_image]
      · exact (hks i).sum_le_tsum _ (fun t _ => cost_pos _ _ _ _)
      intro p hp q hq hh
      ext1
      · exact hh
      · have hp' := Finset.mem_antidiagonal.mp hp
        rw [hh] at hp'
        exact add_left_cancel (hp'.trans (Finset.mem_antidiagonal.mp hq).symm)
    rw [residual_eq]
    apply (norm_sub_le _ _).trans
    apply (add_le_add (hk a) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hj i))).trans
    rw [← Finset.mul_sum]
    apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left hkt.le hD)).trans
    unfold D
    exact le_of_eq (by ring)

lemma qconv (i : ι) : IsConvergent (qpart b (residual b g F) i) := by
  obtain ⟨C,k,hC,h⟩ := residual_bound b g F
  obtain ⟨M,hM,hm⟩ := wupper (n:=n)
  have hb := wpos (b i)
  refine ⟨C*w (b i)^k,M^k,by positivity,fun a => ?_⟩
  rw [MvPowerSeries.coeff_apply,qpart]
  split
  · apply (h _).trans
    rw [wadd,mul_pow,← mul_assoc,← pow_mul,mul_comm k,pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (wpos a).le (hm a) _) (by positivity)
  · rw [norm_zero]; positivity
def quotient (i : ι) : ConvSeries n := ⟨_,qconv b g F i⟩
def Initial (G : ConvSeries n) (d : E n) : Prop :=
  G.val d = 1 ∧ ∀ a, code a < code d → G.val a = 0

open Finset
lemma product (hg : ∀ i, Initial (g i) (b i)) (a : E n) (i : ι) :
    ((g i * quotient b g F i).val a) =
      (if owner b a = some i then residual b g F a else 0) +
        ∑ p ∈ antidiagonal a, err b g (residual b g F) i p := by
  let t := fun p : E n × E n => if p.1 = b i then qpart b (residual b g F) i p.2 else 0
  have ht : (∑ p ∈ antidiagonal a, t p) =
      if owner b a = some i then residual b g F a else 0 := by
    by_cases h : b i ≤ a
    · rw [sum_eq_single_of_mem (b i,a-b i) (mem_antidiagonal.mpr (add_tsub_cancel_of_le h))]
      · simp [t,qpart,add_tsub_cancel_of_le h]
      intro p hp hn
      have he : p.1 ≠ b i := by
        intro e
        apply hn
        refine Prod.ext e ?_
        change p.2 = a - b i
        rw [← mem_antidiagonal.mp hp,e,add_tsub_cancel_left]
      exact if_neg he
    rw [if_neg (fun e => h (own b a i e))]
    apply sum_eq_zero
    intro p hp
    exact if_neg (fun e => h (by rw [← mem_antidiagonal.mp hp,e]; exact le_self_add))
  change MvPowerSeries.coeff a ((g i).val * (qpart b (residual b g F) i)) = _
  rw [MvPowerSeries.coeff_mul,← ht,← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  simp only [MvPowerSeries.coeff_apply,err,t]
  rcases lt_trichotomy (code p.1) (code (b i)) with h|h|h
  · rw [if_neg (fun e => h.ne (congrArg code e)),if_neg (not_lt.mpr h.le),
      (hg i).2 _ h,zero_mul,add_zero]
  · rw [if_pos (code_inj h),if_neg (not_lt.mpr h.le),code_inj h,(hg i).1,one_mul,add_zero]
  rw [if_neg (fun e => h.ne (congrArg code e.symm)),if_pos h,zero_add]

def remainder := F - ∑ i, g i * quotient b g F i

lemma rem_eq (hg : ∀ i, Initial (g i) (b i)) (a : E n) (i : ι) (h : b i ≤ a) :
    (remainder b g F).val a = 0 := by
  have ho : ∃ j, owner b a = some j := by
    have he : ∃ i, b i ≤ a := ⟨i,h⟩
    exact ⟨he.choose,by simp [owner,he]⟩
  obtain ⟨j,hj⟩ := ho
  change MvPowerSeries.coeff a (remainder b g F).val = 0
  simp only [remainder,Subalgebra.coe_sub,AddSubmonoidClass.coe_finset_sum,map_sub,map_sum,
    MvPowerSeries.coeff_apply,product b g F hg, sum_add_distrib,hj,Option.some.injEq,
    Finset.sum_ite_eq,mem_univ,if_true]
  rw [residual_eq]; ring

def support (I : Ideal (ConvSeries n)) : Set (E n) :=
  {d | ∃ G ∈ I, Initial G d}

lemma normalize (G : ConvSeries n) (d : E n) (h : G.val d ≠ 0)
    (hl : ∀ a, code a < code d → G.val a = 0) :
    Initial (polyToConv (MvPolynomial.C (G.val d)⁻¹) * G) d := by
  have he (a : E n) : (polyToConv (MvPolynomial.C (G.val d)⁻¹) * G).val a =
      (G.val d)⁻¹ * G.val a := by
    change MvPowerSeries.coeff a ((polyToConv (MvPolynomial.C (G.val d)⁻¹)).val * G.val) = _
    rw [polyToConv_coe,MvPolynomial.coe_C,MvPowerSeries.coeff_C_mul]
    rfl
  exact ⟨(he d).trans (inv_mul_cancel₀ h),fun a ha => by rw [he,hl a ha,mul_zero]⟩
end
lemma witness (I : Ideal (ConvSeries n)) (G : ConvSeries n) (h : G ∈ I) (hne : G ≠ 0) :
    ∃ d ∈ support I, G.val d ≠ 0 := by
  have he : ∃ a, G.val a ≠ 0 := by
    by_contra! hx
    exact hne (Subtype.ext (funext hx))
  obtain ⟨a,ha⟩ := he
  obtain ⟨d,hd,hl⟩ := (measure code).wf.has_min {d | G.val d ≠ 0} ⟨a,ha⟩
  exact ⟨d,⟨_,I.mul_mem_left _ h,normalize G d hd fun e hlt => by
    by_contra hn
    exact hl e hn hlt⟩,hd⟩

lemma dickson (s : Set (E n)) :
    ∃ t : Set (E n), t.Finite ∧ t ⊆ s ∧ ∀ a ∈ s, ∃ b ∈ t, b ≤ a := by
  letI : WellQuasiOrderedLE (E n) :=
    ⟨fun f => wellQuasiOrdered_le (fun j => fun i : Fin n => f j i)⟩
  let t := {a | Minimal (· ∈ s) a}
  refine ⟨t,WellQuasiOrderedLE.finite_of_isAntichain ?_,fun _ h => h.1,?_⟩
  · intro a ha b hb hne hab
    exact hne (le_antisymm hab (hb.2 ha.1 hab))
  intro a ha
  obtain ⟨b,hba,hb⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ s) a ha
  exact ⟨b,hb,hba⟩

theorem noetherian (n : ℕ) : IsNoetherianRing (ConvSeries n) := by
  classical
  rw [isNoetherianRing_iff_ideal_fg]
  intro I
  obtain ⟨t,ht,hs,hm⟩ := dickson (support I)
  letI := ht.fintype
  choose g hg hi using fun i : t => (show ∃ G ∈ I, Initial G i.val from hs i.property)
  let b : t → E n := Subtype.val
  suffices he : I = Ideal.span (Set.range g) by
    exact ⟨Finset.univ.image g,by simp [he]⟩
  refine le_antisymm (fun F hF => ?_) (Ideal.span_le.mpr (Set.range_subset_iff.mpr hg))
  have hz : remainder b g F = 0 := by
    by_contra hn
    have hr : remainder b g F ∈ I :=
      I.sub_mem hF (I.sum_mem fun i _ => I.mul_mem_right _ (hg i))
    obtain ⟨a,ha,hne⟩ := witness I _ hr hn
    obtain ⟨i,hit,hii⟩ := hm a ha
    exact hne (rem_eq b g F hi a ⟨i,hit⟩ hii)
  rw [remainder,sub_eq_zero] at hz
  rw [hz]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_range_self i))

def residue (n : ℕ) : ConvSeries n →+* ℂ :=
  MvPowerSeries.constantCoeff.comp (ConvSeries n).val.toRingHom
lemma residue_eq (x : ConvSeries n) : residue n x = x.val 0 := by
  change MvPowerSeries.constantCoeff x.val = MvPowerSeries.coeff 0 x.val
  rw [MvPowerSeries.coeff_zero_eq_constantCoeff]
lemma unit_iff (x : ConvSeries n) : IsUnit x ↔ residue n x ≠ 0 := by
  refine ⟨fun h => (h.map (residue n)).ne_zero,fun h => ?_⟩
  rw [residue_eq] at h
  let c := polyToConv (MvPolynomial.C (x.val 0)⁻¹ : MvPolynomial (Fin n) ℂ)
  let g : Unit → ConvSeries n := fun _ => c * x
  let b : Unit → E n := fun _ => 0
  have hi (i) : Initial (g i) (b i) := normalize x 0 h (fun a ha => by
    have := code_pos a
    rw [show code (0 : E n) = 1 by simp [code]] at ha; omega)
  have hr : remainder b g 1 = 0 := by
    apply Subtype.ext
    funext a
    exact rem_eq b g 1 hi a () (zero_le _)
  rw [remainder,sub_eq_zero,Fintype.sum_unique] at hr
  exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left
    (show IsUnit (c*x*quotient b g 1 ()) from hr ▸ isUnit_one))

theorem localRing (n : ℕ) : IsLocalRing (ConvSeries n) := by
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro x
  by_cases h : residue n x = 0
  · right; rw [unit_iff,map_sub,map_one,h,sub_zero]; exact one_ne_zero
  exact Or.inl ((unit_iff x).mpr h)
end Yau.AnalyticDivision
