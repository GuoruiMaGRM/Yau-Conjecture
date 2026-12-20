import RequestProject.Yau.Analytic.LocalMilnor
import RequestProject.Yau.Analytic.Division

/-! A projection argument for isolated common zeros. Sequence germs over
an ultrafilter allow exact polynomial elimination without choosing
single-valued analytic branches of the roots. -/
open Filter Topology
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000
namespace Yau.AnalyticZero
section
open Polynomial
abbrev K (U : Ultrafilter ℕ) := Filter.Germ (U : Filter ℕ) ℂ
def mk (U : Ultrafilter ℕ) : (ℕ → ℂ) →+* K U := Filter.Germ.coeRingHom _
lemma represent (U : Ultrafilter ℕ) : Function.Surjective (mk U) := by
  intro x
  exact Filter.Germ.inductionOn x (fun f => ⟨f,rfl⟩)
lemma mk_eq (U : Ultrafilter ℕ) (f g : ℕ → ℂ) :
    mk U f = mk U g ↔ ∀ᶠ i in (U : Filter ℕ), f i = g i := Filter.Germ.coe_eq
lemma mk_zero (U : Ultrafilter ℕ) (f : ℕ → ℂ) :
    mk U f = 0 ↔ ∀ᶠ i in (U : Filter ℕ), f i = 0 := by
  rw [← map_zero (mk U),mk_eq]; rfl

def low {R : Type} [CommRing R] (d : ℕ) (a : ℕ → R) : R[X] :=
  ∑ i ∈ Finset.range d, C (a i) * X ^ i
lemma low_deg {R : Type} [CommRing R] (d : ℕ) (a : ℕ → R) :
    (low d a).degree < d := by
  rw [degree_lt_iff_coeff_zero]
  intro j hj
  simp only [low,finset_sum_coeff,coeff_C_mul_X_pow]
  exact Finset.sum_eq_zero fun i hi => if_neg (by have := Finset.mem_range.mp hi; omega)

theorem closed (U : Ultrafilter ℕ) : IsAlgClosed (K U) := by
  apply IsAlgClosed.of_exists_root
  intro p hp hi
  let d := p.natDegree
  have hd : 0 < d := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hi)
  choose a ha using fun i => represent U (-p.coeff i)
  let P (j : ℕ) : ℂ[X] := X^d - low d (fun i => a i j)
  have hP (j) : (P j).degree ≠ 0 := by
    unfold P
    rw [degree_sub_eq_left_of_degree_lt (by rw [degree_X_pow]; exact low_deg _ _),degree_X_pow]
    exact_mod_cast hd.ne'
  choose x hx using fun j => IsAlgClosed.exists_root (P j) (hP j)
  have he : x ^ d - ∑ i ∈ Finset.range d, a i * x ^ i = 0 := by
    funext j
    have h : eval (x j) (P j) = 0 := hx j
    simpa [P,low,eval_finset_sum,Finset.sum_apply] using h
  refine ⟨mk U x,?_⟩
  have hh := congrArg (mk U) he
  simp only [map_sub,map_sum,map_pow,map_mul,ha,map_zero,neg_mul,Finset.sum_neg_distrib,sub_neg_eq_add] at hh
  rw [hp.as_sum]
  simpa only [eval_add,eval_pow,eval_X,eval_finset_sum,eval_mul,eval_C] using hh

theorem lift_root {R L : Type} [CommRing R] [Field L] [IsAlgClosed L]
    (I : Ideal R[X]) (φ : R →+* L)
    (hc : ∀ x, C x ∈ I → φ x = 0)
    (P : R[X]) (hm : P.Monic) (hd : P.natDegree ≠ 0) (hp : P ∈ I) :
    ∃ t : L, ∀ Q ∈ I, eval₂ φ t Q = 0 := by
  classical
  let s := (P.map φ).roots.toFinset
  let J (x : L) := RingHom.ker (eval₂RingHom φ x)
  suffices h : (I : Set R[X]) ⊆ ⋃ i ∈ (s : Set L), (J i : Set R[X]) by
    obtain ⟨t,_,ht⟩ := (Ideal.subset_union_prime (s := s) (f := J) 0 0
      (fun i _ _ _ => RingHom.ker_isPrime _) (I := I)).mp h
    exact ⟨t,fun _ hq => ht hq⟩
  intro Q hQ
  obtain ⟨a,b,_,_,e⟩ := exists_mul_add_mul_eq_C_resultant P Q le_rfl le_rfl (Or.inl hd)
  have h := hc _ (e ▸ I.add_mem (I.mul_mem_right a hp) (I.mul_mem_right b hQ) :
    C (P.resultant Q) ∈ I)
  rw [← resultant_map_map,← hm.natDegree_map φ,resultant_eq_prod_eval _ _ _
    natDegree_map_le (IsAlgClosed.splits _),(hm.map φ).leadingCoeff,one_pow,one_mul] at h
  obtain ⟨t,ht,he⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h)
  exact Set.mem_iUnion.mpr ⟨t,Set.mem_iUnion.mpr
    ⟨Multiset.mem_toFinset.mpr ht,show eval₂ φ t Q = 0 from (eval_map φ t).symm.trans he⟩⟩

theorem tiny {d : ℕ} {t : ℂ} {a : ℕ → ℂ} (h : t^d = ∑ i ∈ Finset.range d, a i * t^i)
    {ε : ℝ} (hε : 0 < ε) (ha : ∑ i ∈ Finset.range d, ‖a i‖ < min 1 (ε^d)) :
    ‖t‖ < ε := by
  by_contra! hn
  have h₁ : ‖t‖^d ≤ ∑ i ∈ Finset.range d, ‖a i‖ * ‖t‖^i := by
    rw [← norm_pow,h]
    simpa only [norm_mul,norm_pow] using norm_sum_le (Finset.range d) (fun i => a i * t^i)
  rcases le_total ‖t‖ 1 with ht|ht
  · apply (not_le.mpr (lt_min_iff.mp ha).2)
    refine (pow_le_pow_left₀ hε.le hn d).trans (h₁.trans (Finset.sum_le_sum fun i hi => ?_))
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ht)
  · have he := mul_lt_mul_of_pos_right (lt_min_iff.mp ha).1 (pow_pos (hε.trans_le hn) d)
    rw [one_mul,Finset.sum_mul] at he
    exact (not_le.mpr he) (h₁.trans (Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (Finset.mem_range.mp hi).le) (norm_nonneg _)))

theorem tendsto_root {U : Ultrafilter ℕ} {x : ℕ → ℂ} (d : ℕ) (a : ℕ → ℕ → ℂ)
    (ha : ∀ i < d, Tendsto (a i) (U : Filter ℕ) (𝓝 0))
    (he : (mk U x)^d = ∑ i ∈ Finset.range d, mk U (a i) * mk U x^i) :
    Tendsto x (U : Filter ℕ) (𝓝 0) := by
  have h : mk U (x ^ d) = mk U (∑ i ∈ Finset.range d, a i * x ^ i) := by
    simpa only [map_sum,map_pow,map_mul] using he
  have ht : Tendsto (fun j => ∑ i ∈ Finset.range d, ‖a i j‖) (U : Filter ℕ) (𝓝 0) := by
    simpa using tendsto_finset_sum (f := fun i j => ‖a i j‖) (Finset.range d)
      (fun i hi => (ha i (Finset.mem_range.mp hi)).norm)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [(mk_eq _ _ _).mp h,ht.eventually (gt_mem_nhds
    (by positivity : (0 : ℝ) < min 1 (ε^d)))] with j hj hj'
  simp only [Pi.pow_apply,Finset.sum_apply,Pi.mul_apply] at hj
  rw [dist_zero_right]
  exact tiny (a := fun i => a i j) hj hε hj'
end

abbrev Sp (n : ℕ) := Fin n → ℂ
variable {n : ℕ}
section
variable {U : Ultrafilter ℕ} {x : ℕ → Sp n}
variable (hx : Tendsto x (U : Filter ℕ) (𝓝 0))
include hx
lemma atTaylor {f : Sp n → ℂ} (hf : AnalyticAt ℂ f 0) :
    mk U (fun j => sumAt (taylorAt f 0) 0 (x j)) = mk U (fun j => f (x j)) :=
  (mk_eq _ _ _).mpr ((sumAt_taylorAt hf).comp_tendsto hx)

def ev (hx : Tendsto x (U : Filter ℕ) (𝓝 0)) : ConvSeries n →+* K U where
  toFun F := mk U (fun j => sumAt F 0 (x j))
  map_zero' := by simpa [taylorAt_const] using atTaylor hx (analyticAt_const (v := (0:ℂ)))
  map_one' := by simpa [taylorAt_const] using atTaylor hx (analyticAt_const (v := (1:ℂ)))
  map_add' F G := by
    rw [← map_add]
    have h := atTaylor hx ((analyticAt_sumAt F 0).add (analyticAt_sumAt G 0))
    simp only [Pi.add_def,taylorAt_add (analyticAt_sumAt F 0) (analyticAt_sumAt G 0),taylorAt_sumAt] at h
    exact h
  map_mul' F G := by
    rw [← map_mul]
    have h := atTaylor hx ((analyticAt_sumAt F 0).mul (analyticAt_sumAt G 0))
    simp only [Pi.mul_def,taylorAt_mul (analyticAt_sumAt F 0) (analyticAt_sumAt G 0),taylorAt_sumAt] at h
    exact h
end

def Isolated (I : Ideal (ConvSeries n)) : Prop :=
  ∀ (V : Ultrafilter ℕ) (y : ℕ → Sp n) (hy : Tendsto y (V : Filter ℕ) (𝓝 0)),
    (∀ F ∈ I, ev hy F = 0) → ∀ᶠ j in (V : Filter ℕ), y j = 0

open Finsupp AnalyticDivision
def join (i : ℕ) (b : E n) : E (n+1) := Finsupp.equivFunOnFinite.symm (Fin.cons i b)
def rest (a : E (n+1)) : E n := Finsupp.equivFunOnFinite.symm (fun i => a i.succ)
@[simp] lemma join_zero (i : ℕ) (b : E n) : join i b 0 = i := by simp [join]
@[simp] lemma join_succ (i : ℕ) (b : E n) (j : Fin n) : join i b j.succ = b j := by simp [join]
@[simp] lemma rest_apply (a : E (n+1)) (i : Fin n) : rest a i = a i.succ := by simp [rest]
@[simp] lemma join_rest (a : E (n+1)) : join (a 0) (rest a) = a := by
  ext i; cases i using Fin.cases <;> simp
@[simp] lemma rest_join (i : ℕ) (b : E n) : rest (join i b) = b := by ext; simp
lemma deg_join (i : ℕ) (b : E n) : (join i b).degree = i + b.degree := by
  simp [degree_eq_sum,Fin.sum_univ_succ]
def slice (F : ConvSeries (n+1)) (i : ℕ) : ConvSeries n := by
  refine ⟨fun b => F.val (join i b),?_⟩
  obtain ⟨C,R,hR,h⟩ := F.property
  refine ⟨C*R^i,R,hR,fun b => ?_⟩
  simpa only [MvPowerSeries.coeff_apply,deg_join,pow_add,mul_assoc] using h (join i b)
def insertVar (F : ConvSeries n) : ConvSeries (n+1) := by
  refine ⟨fun a => if a 0 = 0 then F.val (rest a) else 0,?_⟩
  obtain ⟨C,R,hR,h⟩ := F.property
  have hc := IsConvergent.nonneg_const h
  refine ⟨C,R,hR,fun a => ?_⟩
  change ‖if a 0 = 0 then F.val (rest a) else 0‖ ≤ _
  split
  next ha =>
    have he := deg_join (a 0) (rest a)
    rw [join_rest,ha,zero_add] at he
    rw [he]; exact h _
  next => rw [norm_zero]; positivity

def tailPt (x : Fin (n+1) → ℂ) : Fin n → ℂ := fun i => x i.succ
lemma diag (F : ConvSeries n) (x : Fin n → ℂ) :
    sumAt F 0 x = ∑' m : ℕ, ∑ a ∈ (Finset.univ : Finset (Fin n)).finsuppAntidiag m,
      F.val a * ∏ j, x j ^ a j := by
  simp only [sumAt,sub_zero,sumFun,FormalMultilinearSeries.sum]
  apply tsum_congr
  intro m
  rw [← eval_homogPoly,homogPoly_convFML,map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [MvPolynomial.eval_monomial,Finsupp.prod_fintype]
  · rfl
  · simp

lemma sum_insert (F : ConvSeries n) (x : Fin (n+1) → ℂ) :
    sumAt (insertVar F) 0 x = sumAt F 0 (tailPt x) := by
  rw [diag,diag]
  symm
  apply tsum_congr
  intro m
  have he {k : ℕ} (a : E k) : a ∈ (Finset.univ : Finset (Fin k)).finsuppAntidiag m ↔
      a.degree = m := by simp [Finset.mem_finsuppAntidiag,degree_eq_sum]
  apply Finset.sum_of_injOn (join 0)
  · intro a _ b _ hab
    simpa using congrArg rest hab
  · intro a ha
    exact (he _).mpr (by rw [deg_join,zero_add,(he _).mp ha])
  · intro a ha hn
    have h : a 0 ≠ 0 := by
      intro h
      have hj : join 0 (rest a) = a := by simpa [h] using join_rest a
      apply hn
      exact ⟨rest a,(he _).mpr (by simpa [deg_join] using (he _).mp (hj.symm ▸ ha :
        join 0 (rest a) ∈ (Finset.univ : Finset (Fin (n+1))).finsuppAntidiag m)),hj⟩
    simp [insertVar,h]
  · intro a _
    simp [insertVar,Fin.prod_univ_succ,tailPt]

lemma tail_an : AnalyticAt ℂ (tailPt (n := n)) 0 :=
  analyticAt_pi_iff.2 fun i =>
    (analyticAt_pi_iff.1 (analyticAt_id : AnalyticAt ℂ (id : Sp (n+1) → _) 0)) i.succ

lemma insert_eq (F : ConvSeries n) :
    taylorAt (fun x => sumAt F 0 (tailPt x)) 0 = insertVar F := by
  simp_rw [← sum_insert,taylorAt_sumAt]
def inc : ConvSeries n →+* ConvSeries (n+1) where
  toFun := insertVar
  map_one' := by
    rw [← insert_eq,← show taylorAt (fun _ => (1 : ℂ)) (0 : Sp (n+1)) = 1 by rw [taylorAt_const,map_one]]
    apply taylorAt_congr
    exact (eventuallyEq_of_taylorAt_eq (analyticAt_sumAt (1 : ConvSeries n) 0)
      (analyticAt_const (v := (1:ℂ))) (by rw [taylorAt_sumAt,taylorAt_const,map_one])).comp_tendsto
      tail_an.continuousAt
  map_zero' := by
    rw [← insert_eq,← show taylorAt (fun _ => (0 : ℂ)) (0 : Sp (n+1)) = 0 by rw [taylorAt_const,map_zero]]
    apply taylorAt_congr
    exact (eventuallyEq_of_taylorAt_eq (analyticAt_sumAt (0 : ConvSeries n) 0)
      (analyticAt_const (v := (0:ℂ))) (by rw [taylorAt_sumAt,taylorAt_const,map_zero])).comp_tendsto
      tail_an.continuousAt
  map_add' F G := by
    have h (H : ConvSeries n) : AnalyticAt ℂ (fun x => sumAt H 0 (tailPt x)) 0 :=
      (analyticAt_sumAt H 0).comp (f := tailPt) tail_an
    rw [← insert_eq,← insert_eq,← insert_eq,← taylorAt_add (h F) (h G)]
    apply taylorAt_congr
    have he : sumAt (F + G) 0 =ᶠ[𝓝 0] fun x => sumAt F 0 x + sumAt G 0 x :=
      eventuallyEq_of_taylorAt_eq (analyticAt_sumAt _ _) ((analyticAt_sumAt F 0).add (analyticAt_sumAt G 0))
        (by rw [taylorAt_add (analyticAt_sumAt F 0) (analyticAt_sumAt G 0),taylorAt_sumAt,taylorAt_sumAt,taylorAt_sumAt])
    exact he.comp_tendsto tail_an.continuousAt
  map_mul' F G := by
    have h (H : ConvSeries n) : AnalyticAt ℂ (fun x => sumAt H 0 (tailPt x)) 0 :=
      (analyticAt_sumAt H 0).comp (f := tailPt) tail_an
    rw [← insert_eq,← insert_eq,← insert_eq,← taylorAt_mul (h F) (h G)]
    apply taylorAt_congr
    have he : sumAt (F * G) 0 =ᶠ[𝓝 0] fun x => sumAt F 0 x * sumAt G 0 x :=
      eventuallyEq_of_taylorAt_eq (analyticAt_sumAt _ _) ((analyticAt_sumAt F 0).mul (analyticAt_sumAt G 0))
        (by rw [taylorAt_mul (analyticAt_sumAt F 0) (analyticAt_sumAt G 0),taylorAt_sumAt,taylorAt_sumAt,taylorAt_sumAt])
    exact he.comp_tendsto tail_an.continuousAt

def Z : ConvSeries (n+1) := polyToConv (MvPolynomial.X 0)
def ψ : Polynomial (ConvSeries n) →+* ConvSeries (n+1) := Polynomial.eval₂RingHom inc Z
lemma inc_coord (i : Fin n) :
    inc (polyToConv (MvPolynomial.X i)) = polyToConv (MvPolynomial.X i.succ) := by
  change insertVar _ = _
  rw [← insert_eq,← taylorAt_eval_zero,← taylorAt_eval_zero]
  apply taylorAt_congr
  simpa only [MvPolynomial.eval_X] using
    (sumAt_taylorAt (analyticAt_eval (MvPolynomial.X i) 0)).comp_tendsto (tail_an (n:=n)).continuousAt

section
open MvPowerSeries
lemma term (F : ConvSeries (n+1)) (i : ℕ) (a : E (n+1)) :
    (inc (slice F i) * Z^i).val a = if a 0 = i then F.val a else 0 := by
  rw [mul_comm]
  change coeff a ((polyToConv (MvPolynomial.X 0) : ConvSeries (n+1)).val^i * (insertVar (slice F i)).val) = _
  rw [polyToConv_coe,MvPolynomial.coe_X,X_pow_eq,MvPowerSeries.coeff_monomial_mul]
  simp only [single_le_iff]
  have hr : rest (a - single 0 i) = rest a := by ext j; simp
  by_cases h : i ≤ a 0
  · rw [if_pos h,one_mul,coeff_apply]
    simp only [insertVar,slice,hr,tsub_apply,single_eq_same]
    split_ifs with h1 h2 h2
    · subst i; rw [join_rest]
    · omega
    · omega
    · rfl
  · rw [if_neg h,if_neg (by omega)]

lemma psi_C (b : ConvSeries n) : ψ (Polynomial.C b) = inc b := Polynomial.eval₂_C _ _
lemma psi_X : ψ (Polynomial.X : Polynomial (ConvSeries n)) = Z := Polynomial.eval₂_X _ _
lemma psi_sub (A B : Polynomial (ConvSeries n)) : ψ (A - B) = ψ A - ψ B := map_sub ψ A B
lemma reconstruct (F : ConvSeries (n+1)) (d : ℕ) (hf : ∀ a : E (n+1), d ≤ a 0 → F.val a = 0) :
    ψ (low d (slice F)) = F := by
  apply Subtype.ext
  apply MvPowerSeries.ext
  intro a
  simp only [low,map_sum,map_mul,map_pow,psi_C,psi_X,AddSubmonoidClass.coe_finset_sum]
  simp only [coeff_apply,term]
  by_cases h : a 0 < d
  · simp [h]
  · simp [hf a (by omega)]
end

def axis (z : ℂ) : Sp (n+1) := Fin.cons z 0
lemma pure (a : E (n+1)) (h : ∀ j : Fin n, a j.succ = 0) :
    a = single 0 (a 0) := by
  ext i; cases i using Fin.cases <;> simp [h]
lemma axis_zero (F : ConvSeries (n+1)) (h : ∀ d : ℕ, F.val (single 0 d) = 0)
    (z : ℂ) : sumAt F 0 (axis z) = 0 := by
  rw [diag]
  convert (tsum_zero : (∑' _ : ℕ, (0:ℂ)) = 0) using 1
  apply tsum_congr
  intro m
  apply Finset.sum_eq_zero
  intro a _
  by_cases ha : ∀ j : Fin n, a j.succ = 0
  · rw [pure a ha,h,zero_mul]
  push Not at ha
  obtain ⟨j,hj⟩ := ha
  rw [Finset.prod_eq_zero (Finset.mem_univ j.succ) (by simp [axis,zero_pow hj]),mul_zero]

lemma hit (I : Ideal (ConvSeries (n+1))) (hi : Isolated I) :
    ∃ d : ℕ, ∃ F ∈ I, F.val (single 0 d) ≠ 0 := by
  by_contra! hh
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let z : ℕ → ℂ := fun j => ((j:ℂ)+1)⁻¹
  have hz : Tendsto z (U : Filter ℕ) (𝓝 0) := by
    simpa [z,U,one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)).mono_left (Ultrafilter.of_le _)
  have ht : Tendsto (fun j => axis (n:=n) (z j)) (U : Filter ℕ) (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    cases i using Fin.cases
    · simpa [axis] using hz
    · simp [axis]
  obtain ⟨j,hj⟩ := (hi U _ ht (fun F hf => (mk_zero _ _).mpr
    (Eventually.of_forall fun j => axis_zero F (fun d => hh d _ hf) _))).exists
  have he := congrFun hj 0
  simp [axis,z] at he
  exact (show (j:ℂ)+1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero j) he

section
variable [o : Priority]
lemma pure_code (d : ℕ) : code (single (0 : Fin (n+1)) d) = 2^d := by
  simp [code,Fin.prod_univ_succ,prime,index,Nat.nth_prime_zero_eq_two]
lemma cheap (d : ℕ) (ho : o.gap = 2^d) (a : E (n+1))
    (h : code a < code (single (0 : Fin (n+1)) d)) :
    a = single 0 (a 0) ∧ a 0 < d := by
  have ha : a = single 0 (a 0) := by
    apply pure
    intro j
    by_contra hj
    have he : o.gap ≤ prime j.succ := by
      have hu : index j.succ ≤ prime j.succ :=
        Nat.le_nth fun hf => (Nat.infinite_setOf_prime hf).elim
      exact le_trans (by simp [index]) hu
    have hh : prime j.succ ≤ code a := by
      apply le_trans (Nat.le_self_pow hj _)
      exact Finset.single_le_prod' (f := fun i => prime i ^ a i)
        (fun i _ => Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (prime_ok i).ne_zero))
        (Finset.mem_univ j.succ)
    rw [pure_code,← ho] at h
    exact (not_le.mpr h) (he.trans hh)
  refine ⟨ha,?_⟩
  rw [ha,pure_code,pure_code] at h
  exact (pow_lt_pow_iff_right₀ (by decide : (1:ℕ)<2)).mp h

lemma divide (G F : ConvSeries (n+1)) (d : ℕ)
    (h : Initial G (single 0 d)) :
    ∃ q R : ConvSeries (n+1), F = G*q + ψ (low d (slice R)) ∧
      ψ (low d (slice R)) = R ∧ ∀ a : E (n+1), d ≤ a 0 → R.val a = 0 := by
  let b : Unit → E (n+1) := fun _ => single 0 d
  let g : Unit → ConvSeries (n+1) := fun _ => G
  let R := remainder b g F
  have hr : ∀ a : E (n+1), d ≤ a 0 → R.val a = 0 :=
    fun a ha => rem_eq b g F (fun _ => h) a () (single_le_iff.mpr ha)
  refine ⟨quotient b g F (),R,?_,reconstruct R d hr,hr⟩
  rw [reconstruct R d hr,show R = F - G * quotient b g F () by
    simp only [R,remainder,Fintype.sum_unique,g]]
  abel

open Polynomial
lemma prepAux (I : Ideal (ConvSeries (n+1))) (d : ℕ) (ho : o.gap = 2^d)
    (hd : ∃ F ∈ I, F.val (single 0 d) ≠ 0)
    (hmin : ∀ i < d, ∀ F ∈ I, F.val (single 0 i) = 0) :
    ∃ a : ℕ → ConvSeries n, (∀ i < d, (a i).val 0 = 0) ∧
      ψ (X^d - low d a) ∈ I ∧ ∀ F : ConvSeries (n+1),
      ∃ q Q, F = ψ (X^d - low d a)*q + ψ Q := by
  obtain ⟨F,hf,hne⟩ := hd
  have hl (H : ConvSeries (n+1)) (hh : H ∈ I) (a : E (n+1))
      (ha : code a < code (single (0 : Fin (n+1)) d)) : H.val a = 0 := by
    obtain ⟨he,ht⟩ := cheap d ho a ha
    rw [he]; exact hmin _ ht _ hh
  let G := polyToConv (MvPolynomial.C (F.val (single 0 d))⁻¹) * F
  have hg : Initial G (single 0 d) := normalize F _ hne (hl F hf)
  obtain ⟨q,R,hq,hr,hzero⟩ := divide G (Z^d) d hg
  let P := X^d - low d (slice R)
  have he : ψ P = (Z : ConvSeries (n+1))^d - R := by
    unfold P
    rw [psi_sub,map_pow,psi_X,hr]
  have hp : ψ P ∈ I := by
    rw [he,hq,hr,add_sub_cancel_right]
    exact I.mul_mem_right _ (I.mul_mem_left _ hf)
  have coeff (i : ℕ) : (ψ P).val (single 0 i) =
      (if (single (0:Fin (n+1)) d : E (n+1)) = single 0 i then (1:ℂ) else 0) - R.val (single 0 i) := by
    rw [he]
    change MvPowerSeries.coeff (single 0 i) ((polyToConv (MvPolynomial.X 0) : ConvSeries (n+1)).val ^ d - R.val) = _
    rw [map_sub,polyToConv_coe,MvPolynomial.coe_X,MvPowerSeries.X_pow_eq,MvPowerSeries.coeff_monomial]
    simp only [MvPowerSeries.coeff_apply,eq_comm]
  refine ⟨slice R,?_,hp,?_⟩
  · intro i hi
    have hz := hmin i hi _ hp
    have hn : (single (0:Fin (n+1)) d : E (n+1)) ≠ single 0 i :=
      fun e => hi.ne' (single_injective _ e)
    rw [coeff,if_neg hn,zero_sub,neg_eq_zero] at hz
    change R.val (join i 0) = 0
    rwa [show join i (0 : E n) = single 0 i by ext j; cases j using Fin.cases <;> simp]
  · have hpi : Initial (ψ P) (single 0 d) := by
      refine ⟨?_,hl _ hp⟩
      rw [coeff,if_pos rfl,hzero _ (by simp),sub_zero]
    intro H
    obtain ⟨b,T,hb,_⟩ := divide _ H d hpi
    exact ⟨b,low d (slice T),hb⟩
end

open Polynomial
lemma ev_Z {U : Ultrafilter ℕ} {x : ℕ → Sp (n+1)}
    (hx : Tendsto x (U : Filter ℕ) (𝓝 0)) :
    ev hx Z = mk U (fun j => x j 0) := by
  have h := atTaylor hx (analyticAt_eval (MvPolynomial.X 0) 0)
  rw [taylorAt_eval_zero] at h
  simpa only [MvPolynomial.eval_X] using h

lemma ev_psi {U : Ultrafilter ℕ} {x : ℕ → Sp n} (hx : Tendsto x (U : Filter ℕ) (𝓝 0))
    {y : ℕ → ℂ} (hz : Tendsto (fun j => (Fin.cons (y j) (x j) : Sp (n+1))) (U : Filter ℕ) (𝓝 0))
    (Q : Polynomial (ConvSeries n)) :
    ev hz (ψ Q) = eval₂ (ev hx) (mk U y) Q := by
  have h : (ev hz).comp ψ = eval₂RingHom (ev hx) (mk U y) := by
    apply Polynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply,psi_C]
      change mk U (fun j => sumAt (insertVar c) 0 (Fin.cons (y j) (x j))) =
        eval₂ (ev hx) (mk U y) (C c)
      rw [eval₂_C]
      apply (mk_eq _ _ _).mpr
      exact Eventually.of_forall fun j => by
        rw [sum_insert,show tailPt (Fin.cons (y j) (x j)) = x j by funext i; simp [tailPt]]
    · rw [RingHom.comp_apply,psi_X,ev_Z]
      change _ = eval₂ (ev hx) (mk U y) X
      rw [eval₂_X]
      simp
  exact DFunLike.congr_fun h Q
lemma constant_taylor {h : Sp n → ℂ} (H : AnalyticAt ℂ h 0) :
    MvPowerSeries.constantCoeff (taylorAt h 0).val = h 0 := by
  have he : (taylorAt h 0).val = taylorSeries0 h := by simp [taylorAt]
  rw [he,← MvPowerSeries.coeff_zero_eq_constantCoeff,coeff_taylorSeries0,map_zero,
    ← MvPolynomial.constantCoeff_eq,← MvPolynomial.eval_zero]
  have hG := isHomogExpansion_expansion H
  obtain ⟨r,hr,hs⟩ := hG.sum
  have hz := (hs 0 (by simpa using hr)).2
  symm
  apply hz.unique
  apply hasSum_single 0
  intro i hi
  simpa [zero_pow hi] using eval_smul_of_isHomogeneous (hG.homog i) 0 0

lemma origin (F : ConvSeries n) : sumAt F 0 0 = F.val 0 := by
  have h := constant_taylor (analyticAt_sumAt F 0)
  rw [taylorAt_sumAt,← MvPowerSeries.coeff_zero_eq_constantCoeff] at h
  exact h.symm

theorem project (I : Ideal (ConvSeries (n+1))) (hi : Isolated I)
    (d : ℕ) (hd : d ≠ 0) (a : ℕ → ConvSeries n) (ha : ∀ i < d, (a i).val 0 = 0)
    (hp : ψ (X^d - low d a) ∈ I)
    (hdiv : ∀ F : ConvSeries (n+1), ∃ q Q, F = ψ (X^d - low d a)*q + ψ Q) :
    Isolated (I.comap inc) := by
  intro U x hx hann
  letI := closed U
  let P := X^d - low d a
  have hm : P.Monic := monic_X_pow_sub (low_deg d a)
  have hdeg : P.natDegree ≠ 0 := by
    have he : P.degree = d := by
      unfold P
      rw [degree_sub_eq_left_of_degree_lt (by rw [degree_X_pow]; exact low_deg _ _),degree_X_pow]
    rw [degree_eq_natDegree hm.ne_zero] at he
    exact fun h => hd (by simpa [h] using he.symm)
  have hc (b) (hb : C b ∈ I.comap ψ) : ev hx b = 0 := by
    apply hann
    change ψ (C b) ∈ I at hb
    rw [psi_C] at hb
    exact hb
  obtain ⟨t,ht⟩ := lift_root (I.comap ψ) (ev hx) hc P hm hdeg hp
  obtain ⟨y,rfl⟩ := represent U t
  have hy : Tendsto y (U : Filter ℕ) (𝓝 0) := by
    apply tendsto_root d (fun i j => sumAt (a i) 0 (x j))
    · intro i h
      have he := (analyticAt_sumAt (a i) 0).continuousAt.tendsto.comp hx
      rw [origin,ha _ h] at he
      exact he
    have he := ht P hp
    change eval₂RingHom (ev hx) (mk U y) (X^d - low d a) = 0 at he
    have hs (A B : Polynomial (ConvSeries n)) : eval₂RingHom (ev hx) (mk U y) (A - B) =
        eval₂RingHom (ev hx) (mk U y) A - eval₂RingHom (ev hx) (mk U y) B :=
      map_sub (eval₂RingHom (ev hx) (mk U y)) A B
    rw [hs,sub_eq_zero,map_pow,low,map_sum] at he
    have hX : eval₂RingHom (ev hx) (mk U y) X = mk U y := eval₂_X _ _
    have hC (b) : eval₂RingHom (ev hx) (mk U y) (C b) = ev hx b := eval₂_C _ _
    simp only [map_mul,map_pow,hX,hC] at he
    exact he
  have hz : Tendsto (fun j => (Fin.cons (y j) (x j) : Sp (n+1))) (U : Filter ℕ) (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    cases i using Fin.cases
    · simpa using hy
    · rename_i j
      simpa using tendsto_pi_nhds.mp hx j
  have hall : ∀ F ∈ I, ev hz F = 0 := by
    intro F hf
    obtain ⟨q,Q,he⟩ := hdiv F
    have hQ : ψ Q ∈ I := by
      rw [he] at hf
      exact (I.add_mem_iff_right (I.mul_mem_right q hp)).mp hf
    rw [he,map_add,map_mul,ev_psi hx hz,ev_psi hx hz,ht P hp,ht Q hQ,zero_mul,zero_add]
  filter_upwards [hi U _ hz hall] with j hj
  funext i
  simpa using congrFun hj i.succ
end Yau.AnalyticZero
