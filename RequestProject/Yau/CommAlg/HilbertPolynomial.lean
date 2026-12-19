import Mathlib
set_option maxHeartbeats 1200000

open Filter Topology
noncomputable section
namespace Yau.Samuel
variable {R : Type*} [CommRing R]

def len (I : Ideal R) := Module.length R (R ⧸ I)
def col (I : Ideal R) (x : R) : Ideal R where
  carrier := {a | a*x ∈ I}
  zero_mem' := by simp
  add_mem' := by intro a b ha hb; change (a+b)*x ∈ I; rw [add_mul]; exact I.add_mem ha hb
  smul_mem' := by intro c a ha; change c*a*x ∈ I; rw [mul_assoc]; exact I.mul_mem_left c ha

lemma mem_col {I : Ideal R} {x a : R} : a ∈ col I x ↔ a*x ∈ I := Iff.rfl

lemma cut (I : Ideal R) (x : R) :
    len I = len (col I x) + len (I ⊔ Ideal.span {x}) := by
  let J := I ⊔ Ideal.span {x}
  let f : R →ₗ[R] (R ⧸ I) := I.mkQ.comp (LinearMap.mulRight R x)
  have hker : col I x = LinearMap.ker f := by
    ext a
    exact mem_col.trans Ideal.Quotient.eq_zero_iff_mem.symm
  let g := (col I x).liftQ f hker.le
  let π := Submodule.mapQ I J (LinearMap.id : R →ₗ[R] R) (show I ≤ J from le_sup_left)
  apply Module.length_eq_add_of_exact g π
  · apply (injective_iff_map_eq_zero g).mpr
    intro a ha
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hker.ge ha)
  · intro b
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨Ideal.Quotient.mk I b,rfl⟩
  · intro a
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
    change Ideal.Quotient.mk J a = 0 ↔ ∃ b, g b = Ideal.Quotient.mk I a
    rw [Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro ha
      obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp ha
      obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp hw
      refine ⟨Ideal.Quotient.mk (col I x) b,?_⟩
      change Ideal.Quotient.mk I (b*x) = _
      rw [map_add,Ideal.Quotient.eq_zero_iff_mem.mpr hu,zero_add,mul_comm]
    · rintro ⟨b,hb⟩
      obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective b
      change Ideal.Quotient.mk I (b*x) = Ideal.Quotient.mk I a at hb
      have ht : b*x - a ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub,hb,sub_self])
      have hx : b*x ∈ J := J.mul_mem_left b ((le_sup_right : Ideal.span {x} ≤ I ⊔ Ideal.span {x}) (Ideal.subset_span (Set.mem_singleton x)))
      simpa using J.sub_mem hx (show b*x-a ∈ J from (le_sup_left : I ≤ J) ht)

lemma len_anti {I J : Ideal R} (h : I ≤ J) : len J ≤ len I := by
  let π := Submodule.mapQ I J (LinearMap.id : R →ₗ[R] R) h
  apply Module.length_le_of_surjective π
  intro b
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective b
  exact ⟨Ideal.Quotient.mk I b,rfl⟩

/-- Artin-Rees comparison for one cyclic factor of the filtration. -/
theorem compare [IsNoetherianRing R] (I Q : Ideal R) (x : R) :
    ∃ k : ℕ, ∀ n ≥ k,
      col I x ⊔ Q^n ≤ col (I ⊔ Q^n) x ∧
      col (I ⊔ Q^n) x ≤ col I x ⊔ Q^(n-k) := by
  let J : Ideal R := I ⊔ Ideal.span {x}
  obtain ⟨k,hk⟩ := Q.exists_pow_inf_eq_pow_smul J
  refine ⟨k,fun n hn => ⟨sup_le ?_ ?_,?_⟩⟩
  · intro a ha; exact mem_col.mpr ((le_sup_left : I ≤ I ⊔ Q^n) (mem_col.mp ha))
  · intro a ha; exact mem_col.mpr ((le_sup_right : Q^n ≤ I ⊔ Q^n) (Ideal.mul_mem_right _ _ ha))
  intro a ha
  obtain ⟨b,hb,c,hc,he⟩ := Submodule.mem_sup.mp (mem_col.mp ha)
  have hx : a*x ∈ J := J.mul_mem_left a ((le_sup_right : Ideal.span {x} ≤ I ⊔ Ideal.span {x}) (Ideal.subset_span rfl))
  have hcJ : c ∈ J := by
    rw [show c = a*x-b by rw [← he]; ring]
    exact J.sub_mem hx (show b ∈ J from (le_sup_left : I ≤ J) hb)
  have ht := hk n hn
  change Q^n * (⊤ : Ideal R) ⊓ J = Q^(n-k) * (Q^k * (⊤ : Ideal R) ⊓ J) at ht
  rw [Ideal.mul_top,Ideal.mul_top] at ht
  have hc' : c ∈ Q^(n-k) * J :=
    (Ideal.mul_mono (le_refl (Q^(n-k))) (inf_le_right : Q^k ⊓ J ≤ J)) (ht ▸ (show c ∈ Q^n ⊓ J from ⟨hc,hcJ⟩))
  rw [show J = I ⊔ Ideal.span {x} by rfl,Ideal.mul_sup] at hc'
  obtain ⟨b',hb',y,hy,rfl⟩ := Submodule.mem_sup.mp hc'
  obtain ⟨z,hz,rfl⟩ := Ideal.mem_mul_span_singleton.mp hy
  refine Submodule.mem_sup.mpr ⟨a-z,mem_col.mpr ?_,z,hz,sub_add_cancel _ _⟩
  rw [sub_mul,← he,← add_assoc,add_sub_cancel_right]
  exact I.add_mem hb (Ideal.mul_le_left hb')

lemma chain_step [IsNoetherianRing R] (I : Ideal R) (hi : I ≠ ⊤) :
    ∃ x : R, (col I x).IsPrime ∧ I < I ⊔ Ideal.span {x} := by
  haveI : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hi
  obtain ⟨P,hP,y,h⟩ := associatedPrimes.nonempty R (R ⧸ I)
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
  have he : P = col I x := by
    rw [h]; ext a
    rw [Submodule.mem_colon_singleton,Submodule.mem_bot,mem_col,
      ← Ideal.Quotient.eq_zero_iff_mem,map_mul]
    rfl
  rw [he] at hP
  refine ⟨x,hP,lt_of_le_not_ge le_sup_left (fun hh => ?_)⟩
  have hx : x ∈ I := hh ((le_sup_right : Ideal.span {x} ≤ I ⊔ Ideal.span {x}) (Ideal.subset_span rfl))
  exact hP.ne_top ((Ideal.eq_top_iff_one _).mpr (mem_col.mpr (by simpa using hx)))

lemma localized_col (I : Ideal R) (x : R) (M : Submonoid R)
    (S : Type*) [CommRing S] [Algebra R S] [IsLocalization M S] :
    (col I x).map (algebraMap R S) = col (I.map (algebraMap R S)) (algebraMap R S x) := by
  ext a
  obtain ⟨⟨b,s⟩,he⟩ := IsLocalization.surj M a
  dsimp at he
  rw [mem_col,← Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units S s),
    ← Ideal.unit_mul_mem_iff_mem (I.map (algebraMap R S)) (IsLocalization.map_units S s),
    ← mul_assoc,mul_comm _ a,he,← map_mul,
    IsLocalization.algebraMap_mem_map_algebraMap_iff M,
    IsLocalization.algebraMap_mem_map_algebraMap_iff M]
  simp only [mem_col,mul_assoc]

def locLen (P : Ideal R) [P.IsPrime] (I : Ideal R) :=
  len (I.map (algebraMap R (Localization.AtPrime P)))

lemma loc_step (P : Ideal R) [P.IsPrime] (I : Ideal R) (x : R) :
    locLen P I = locLen P (col I x) + locLen P (I ⊔ Ideal.span {x}) := by
  unfold locLen
  rw [localized_col I x P.primeCompl,Ideal.map_sup,Ideal.map_span,Set.image_singleton,cut]

lemma loc_off (P : Ideal R) [P.IsPrime] (I : Ideal R) (h : ¬ I ≤ P) : locLen P I = 0 := by
  have he : I.map (algebraMap R (Localization.AtPrime P)) = ⊤ := by
    by_contra hn
    have hd := (IsLocalization.map_algebraMap_ne_top_iff_disjoint
      P.primeCompl (Localization.AtPrime P) I).mp hn
    exact h fun x hx => by
      by_contra hx'
      exact Set.disjoint_left.mp hd (show x ∈ P.primeCompl from hx') hx
  rw [locLen,he,len]
  exact Module.length_eq_zero

lemma loc_self (P : Ideal R) [P.IsPrime] : locLen P P = 1 := by
  rw [locLen,IsLocalization.AtPrime.map_eq_maximalIdeal,len]
  apply Module.length_eq_one_iff.mpr
  exact isSimpleModule_iff_isCoatom.mpr (IsLocalRing.maximalIdeal.isMaximal _).out

lemma finite_add {a b : ℕ∞} : a+b ≠ ⊤ ↔ a ≠ ⊤ ∧ b ≠ ⊤ := by simp only [← lt_top_iff_ne_top,ENat.add_lt_top]
variable [IsNoetherianRing R]
lemma local_finite (P : Ideal R) [P.IsPrime] (hp : P ∈ minimalPrimes R) (I : Ideal R) :
    locLen P I ≠ ⊤ := by
  induction I using IsNoetherian.induction with
  | _ I ih =>
    by_cases hi : I = ⊤
    · rw [hi,loc_off P ⊤ (by simpa using (show ¬ ⊤ ≤ P from fun e => ‹P.IsPrime›.ne_top (top_unique e)))]
      simp
    obtain ⟨x,hx,hj⟩ := chain_step I hi
    rw [loc_step P I x]
    have he : locLen P (col I x) ≠ ⊤ := by
      by_cases hc : col I x ≤ P
      · rw [le_antisymm hc (hp.2 ⟨hx,bot_le⟩ hc),loc_self]; simp
      rw [loc_off P _ hc]; simp
    exact finite_add.mpr ⟨he,ih _ hj⟩

def hilbert (Q I : Ideal R) (n : ℕ) := (len (I ⊔ Q^n)).toNat

/-- Leading coefficient normalized by r!, with Q acting on R/I. -/
def HasMultiplicity (Q I : Ideal R) (r : ℕ) (e : ℝ) : Prop :=
  Tendsto (fun n : ℕ => (r.factorial : ℝ) * hilbert Q I n / (n : ℝ)^r) atTop (𝓝 e)

omit [IsNoetherianRing R] in
lemma shift {Q I : Ideal R} {r : ℕ} {e : ℝ} (h : HasMultiplicity Q I r e) (k : ℕ) :
    Tendsto (fun n : ℕ => (r.factorial : ℝ) * hilbert Q I (n-k) / (n : ℝ)^r) atTop (𝓝 e) := by
  have hv : Tendsto (fun n : ℕ => (1:ℝ) - k/(n:ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_const_nhds (x := (k : ℝ)) |>.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  have ha := (Filter.Tendsto.comp h (tendsto_sub_atTop_nat k)).mul (hv.pow r)
  rw [one_pow,mul_one] at ha
  apply ha.congr'
  filter_upwards [eventually_gt_atTop k] with n hn
  simp only [Function.comp_apply]
  rw [Nat.cast_sub hn.le]
  have ht : (k : ℝ) < n := by exact_mod_cast hn
  have he : (n : ℝ) ≠ 0 := by linarith [(Nat.cast_nonneg (α := ℝ) k)]
  have hn' : (n : ℝ) - k ≠ 0 := by linarith
  rw [show 1 - (k : ℝ)/n = (n-k)/n by field_simp,div_pow]
  field_simp

def FinitePowers (Q : Ideal R) := ∀ n : ℕ, len (Q^n) ≠ ⊤
omit [IsNoetherianRing R] in
lemma subfinite {Q : Ideal R} (hf : FinitePowers Q) (I : Ideal R) (n : ℕ) :
    len (I ⊔ Q^n) ≠ ⊤ :=
  (lt_of_le_of_lt (len_anti le_sup_right) (lt_top_iff_ne_top.mpr (hf n))).ne

omit [IsNoetherianRing R] in
lemma nat_cut {Q : Ideal R} (hf : FinitePowers Q) (I : Ideal R) (x : R) (n : ℕ) :
    hilbert Q I n = (len (col (I ⊔ Q^n) x)).toNat + hilbert Q (I ⊔ Ideal.span {x}) n := by
  have he := cut (I ⊔ Q^n) x
  rw [sup_right_comm I (Q^n) (Ideal.span {x})] at he
  have hn := subfinite hf I n
  rw [he,finite_add] at hn
  exact (congrArg ENat.toNat he).trans (ENat.toNat_add hn.1 hn.2)

omit [IsNoetherianRing R] in
lemma upper {Q : Ideal R} (hf : FinitePowers Q) (I : Ideal R) (x : R) (n : ℕ) :
    hilbert Q I n ≤ hilbert Q (col I x) n + hilbert Q (I ⊔ Ideal.span {x}) n := by
  rw [nat_cut hf I x n]
  apply Nat.add_le_add_right
  apply ENat.toNat_le_toNat _ (subfinite hf _ _)
  apply len_anti
  apply sup_le
  · intro a ha; exact mem_col.mpr ((le_sup_left : I ≤ I ⊔ Q^n) (mem_col.mp ha))
  · intro a ha; exact mem_col.mpr ((le_sup_right : Q^n ≤ I ⊔ Q^n) (Ideal.mul_mem_right _ _ ha))

theorem add_cut {Q I : Ideal R} {r : ℕ} {e f : ℝ} (hf : FinitePowers Q) (x : R)
    (hp : HasMultiplicity Q (col I x) r e)
    (hj : HasMultiplicity Q (I ⊔ Ideal.span {x}) r f) :
    HasMultiplicity Q I r (e+f) := by
  obtain ⟨k,hk⟩ := compare I Q x
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ((shift hp k).add hj)
    (Filter.Tendsto.add hp hj)
  · filter_upwards [eventually_ge_atTop k] with n hn
    have hl := len_anti (hk n hn).2
    have hn' := subfinite hf I n
    rw [cut _ x,finite_add] at hn'
    have hu := Nat.add_le_add_right (ENat.toNat_le_toNat hl hn'.1)
      (hilbert Q (I ⊔ Ideal.span {x}) n)
    rw [← nat_cut hf I x n] at hu
    rw [← add_div,← mul_add]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hu) (by positivity))
      (by positivity)
  · filter_upwards with n
    rw [← add_div,← mul_add]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by exact_mod_cast upper hf I x n) (by positivity)) (by positivity)

section
omit [IsNoetherianRing R]
lemma incl (I : Ideal R) (x : R) : I ≤ col I x :=
  fun _ h => mem_col.mpr (Ideal.mul_mem_right _ _ h)
lemma htop (Q : Ideal R) (r : ℕ) : HasMultiplicity Q ⊤ r 0 := by
  simp [HasMultiplicity,hilbert,len,Module.length_eq_zero]

lemma hmono {Q : Ideal R} (h : FinitePowers Q) (I : Ideal R) :
    Monotone (hilbert Q I) := fun _ _ hmn =>
  ENat.toNat_le_toNat (len_anti (sup_le_sup_left (Ideal.pow_le_pow_right hmn) _)) (subfinite h _ _)

lemma linear_bound {Q : Ideal R} (h : FinitePowers Q) (I : Ideal R) (x : R) (hx : x ∈ Q)
    (n : ℕ) : hilbert Q I n ≤ n * hilbert Q (I ⊔ Ideal.span {x}) n := by
  induction n with
  | zero => simp [hilbert,len,Ideal.one_eq_top,Module.length_eq_zero]
  | succ n ih =>
    have he : I ⊔ Q^n ≤ col (I ⊔ Q^(n+1)) x := by
      refine sup_le ?_ ?_
      · exact (incl I x).trans fun a ha => mem_col.mpr
          ((le_sup_left : I ≤ I ⊔ Q^(n+1)) (mem_col.mp ha))
      · intro a ha
        apply mem_col.mpr
        exact (le_sup_right : Q^(n+1) ≤ I ⊔ Q^(n+1)) (by rw [pow_succ]; exact Ideal.mul_mem_mul ha hx)
    rw [nat_cut h I x (n+1),Nat.succ_mul]
    apply Nat.add_le_add_right
    exact (ENat.toNat_le_toNat (len_anti he) (subfinite h I n)).trans
      (ih.trans (Nat.mul_le_mul_left n (hmono h _ (Nat.le_succ n))))

lemma bound_zero {Q I J : Ideal R} {r : ℕ} (hj : HasMultiplicity Q J r 0)
    (hb : ∀ n, hilbert Q I n ≤ n * hilbert Q J n) :
    HasMultiplicity Q I (r+1) 0 := by
  have ht := (Filter.Tendsto.const_mul ((r:ℝ)+1) hj)
  rw [mul_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · filter_upwards with n
    positivity
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  calc
    _ ≤ ((r+1).factorial:ℝ) * ((n:ℝ) * hilbert Q J n) / n^(r+1) := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by exact_mod_cast hb n) (by positivity)) (by positivity)
    _ = _ := by rw [Nat.factorial_succ,pow_succ]; push_cast; field_simp

lemma bounded_zero {Q I : Ideal R} (r : ℕ) (h : Q ≤ I) :
    HasMultiplicity Q I (r+1) 0 := by
  have ht := tendsto_const_nhds (f := (atTop : Filter ℕ)) (x := (((r+1).factorial:ℝ) * (len I).toNat))
  apply (ht.div_atTop ((Filter.tendsto_pow_atTop (by omega : r+1 ≠ 0)).comp (tendsto_natCast_atTop_atTop (R := ℝ)))).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [hilbert,sup_eq_left.mpr ((Ideal.pow_le_self hn.ne').trans h)]
  rfl
end

def dimAt (P : Ideal R) (hp : P.IsPrime) := Order.coheight (⟨P,hp⟩ : PrimeSpectrum R)

theorem lower {Q : Ideal R} (hf : FinitePowers Q) (I : Ideal R) (r : ℕ)
    (hd : ∀ (P : Ideal R) (hp : P.IsPrime), I ≤ P → dimAt P hp < r) :
    HasMultiplicity Q I r 0 := by
  induction I using IsNoetherian.induction generalizing r with
  | _ I ih =>
    by_cases hi : I = ⊤
    · exact hi.symm ▸ htop Q r
    obtain ⟨x,hx,hj⟩ := chain_step I hi
    by_cases hp : Ideal.IsPrime I
    · have hi' := hd I hp le_rfl
      cases r with
      | zero => simp at hi'
      | succ r =>
        by_cases h : Q ≤ I
        · exact bounded_zero r h
        obtain ⟨a,ha,hna⟩ := Set.not_subset.mp (show ¬(Q : Set R) ⊆ I from h)
        have hj' : I < I ⊔ Ideal.span {a} :=
          lt_of_le_not_ge le_sup_left fun he =>
            hna ((le_trans le_sup_right he : Ideal.span {a} ≤ I) (Ideal.subset_span rfl))
        refine bound_zero (ih _ hj' r ?_) (linear_bound hf I a ha)
        intro P hP hle
        have hlt : (⟨I,hp⟩ : PrimeSpectrum R) < ⟨P,hP⟩ := hj'.trans_le hle
        have he := Order.coheight_anti hlt.le
        have hl := Order.coheight_strictAnti hlt
          (lt_top_of_lt (he.trans_lt hi'))
        exact hl.trans_le ((ENat.lt_add_one_iff (ENat.coe_ne_top r)).mp (by simpa using hi'))
    have hl : I < col I x := lt_of_le_of_ne (incl I x) fun e => hp (e.symm ▸ hx)
    simpa using add_cut hf x (ih _ hl r (fun P hP h => hd P hP (hl.le.trans h)))
      (ih _ hj r (fun P hP h => hd P hP (hj.le.trans h)))

/-- Top-dimensional minimal primes. Coheight is the dimension of the
ordered set of primes containing P. -/
def components (R : Type*) [CommRing R] (r : ℕ) : Set (Ideal R) :=
  {P | P ∈ minimalPrimes R ∧ ∃ h : P.IsPrime, dimAt P h = r}

instance componentFinite (R : Type*) [CommRing R] [IsNoetherianRing R] (r : ℕ) :
    Fintype (components R r) :=
  ((minimalPrimes.finite_of_isNoetherianRing R).subset
    (show components R r ⊆ minimalPrimes R from fun _ h => h.1)).fintype

def weight {r : ℕ} (P : components R r) (I : Ideal R) :=
  (@locLen R _ P.val P.property.1.1.1 I).toNat

def total {r : ℕ} (e : components R r → ℝ) (I : Ideal R) :=
  ∑ P, (weight P I : ℝ) * e P

lemma total_step {r : ℕ} (e : components R r → ℝ) (I : Ideal R) (x : R) :
    total e I = total e (col I x) + total e (I ⊔ Ideal.span {x}) := by
  unfold total
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro P _
  haveI : P.val.IsPrime := P.property.1.1.1
  unfold weight
  rw [loc_step P.val I x,ENat.toNat_add (local_finite _ P.property.1 _)
    (local_finite _ P.property.1 _),Nat.cast_add,add_mul]

lemma total_off {r : ℕ} (e : components R r → ℝ) (I : Ideal R)
    (h : ∀ P : components R r, ¬ I ≤ P.val) : total e I = 0 := by
  apply Finset.sum_eq_zero
  intro P _
  haveI : P.val.IsPrime := P.property.1.1.1
  simp [weight,loc_off P.val I (h P)]

lemma total_prime {r : ℕ} (e : components R r → ℝ) (P : components R r) :
    total e P.val = e P := by
  classical
  unfold total
  rw [Finset.sum_eq_single P]
  · haveI : P.val.IsPrime := P.property.1.1.1
    simp [weight,loc_self]
  · intro T _ ht
    haveI : T.val.IsPrime := T.property.1.1.1
    have hn : ¬ P.val ≤ T.val := fun h => ht (Subtype.ext
      (le_antisymm (T.property.1.2 P.property.1.1 h) h))
    simp [weight,loc_off _ _ hn]
  · simp

theorem associativity_quotient {Q : Ideal R} (hf : FinitePowers Q) {r : ℕ}
    (hd : ∀ (P : Ideal R) (h : P.IsPrime), dimAt P h ≤ r)
    (e : components R r → ℝ) (he : ∀ P, HasMultiplicity Q P.val r (e P))
    (I : Ideal R) : HasMultiplicity Q I r (total e I) := by
  induction I using IsNoetherian.induction with
  | _ I ih =>
    by_cases hi : I = ⊤
    · subst I
      rw [total_off e ⊤ (fun P h => P.property.1.1.1.ne_top (top_unique h))]
      exact htop Q r
    obtain ⟨x,hx,hj⟩ := chain_step I hi
    rw [total_step e I x]
    refine add_cut hf x ?_ (ih _ hj)
    let A := col I x
    have hm := hd A hx
    rcases hm.eq_or_lt with h | h
    · have hmin : A ∈ minimalPrimes R := by
        refine ⟨⟨hx,bot_le⟩,?_⟩
        intro B hb hle
        by_contra hn
        have hl : (⟨B,hb.1⟩ : PrimeSpectrum R) < ⟨A,hx⟩ := lt_of_le_not_ge hle hn
        exact (not_lt_of_ge (hd B hb.1)) (h ▸
          (show dimAt A hx < dimAt B hb.1 from
            Order.coheight_strictAnti hl (lt_of_le_of_lt hm (by simp))))
      let P : components R r := ⟨A,hmin,hx,h⟩
      rw [show total e (col I x) = e P from total_prime e P]
      exact he P
    · rw [total_off e A (fun T ht => by
        obtain ⟨hp,hd'⟩ := T.property.2
        have hle : dimAt T.val hp ≤ dimAt A hx :=
          Order.coheight_anti (show (⟨A,hx⟩ : PrimeSpectrum R) ≤ ⟨T.val,hp⟩ from ht)
        exact (ne_of_lt (hle.trans_lt h)) hd')]
      apply lower hf
      intro P hp hle
      exact lt_of_le_of_lt (Order.coheight_anti
        (show (⟨A,hx⟩ : PrimeSpectrum R) ≤ ⟨P,hp⟩ from hle)) h

local instance comp_prime {r : ℕ} (P : components R r) : P.val.IsPrime := P.property.1.1.1

/-- Associativity formula. The inputs e(P) are the Hilbert–Samuel
multiplicities on the top-dimensional prime quotients, specified by
their defining asymptotics. The conclusion proves the asymptotic on R. -/
theorem associativity {Q : Ideal R} (hf : FinitePowers Q) {r : ℕ}
    (hd : ∀ (P : Ideal R) (h : P.IsPrime), dimAt P h ≤ r)
    (e : components R r → ℝ) (he : ∀ P, HasMultiplicity Q P.val r (e P)) :
    HasMultiplicity Q ⊥ r
      (∑ P, ((Module.length (Localization.AtPrime (P : components R r).val)
        (Localization.AtPrime P.val)).toNat : ℝ) * e P) := by
  convert associativity_quotient hf hd e he ⊥ using 1
  unfold total
  apply Finset.sum_congr rfl
  intro P _
  unfold weight locLen len
  rw [Ideal.map_bot, (Submodule.quotEquivOfEqBot _ rfl).length_eq]

theorem associativity_eq {Q : Ideal R} (hf : FinitePowers Q) {r : ℕ}
    (hd : ∀ (P : Ideal R) (h : P.IsPrime), dimAt P h ≤ r)
    (e : components R r → ℝ) (he : ∀ P, HasMultiplicity Q P.val r (e P))
    {a : ℝ} (ha : HasMultiplicity Q ⊥ r a) :
    a = ∑ P, ((Module.length (Localization.AtPrime (P : components R r).val)
        (Localization.AtPrime P.val)).toNat : ℝ) * e P :=
  tendsto_nhds_unique ha (associativity hf hd e he)

lemma finite_powers {Q : Ideal R} (h : len Q ≠ ⊤) : FinitePowers Q := by
  intro n
  suffices ∀ I : Ideal R, Q^n ≤ I → len I ≠ ⊤ from this _ le_rfl
  intro I
  induction I using IsNoetherian.induction with
  | _ I ih =>
    intro he
    by_cases hi : I = ⊤
    · subst I; simp [len,Module.length_eq_zero]
    obtain ⟨x,hx,hj⟩ := chain_step I hi
    have hq : Q ≤ col I x := Ideal.IsPrime.le_of_pow_le (he.trans (incl I x))
    rw [cut I x,finite_add]
    exact ⟨(lt_of_le_of_lt (len_anti hq) (lt_top_iff_ne_top.mpr h)).ne,ih _ hj (he.trans hj.le)⟩
end Yau.Samuel
end
open Filter Topology Polynomial
noncomputable section
namespace Yau.Samuel

/-- Eventually a finite linear combination of binomial polynomials. -/
inductive Bin : (ℕ → ℝ) → Prop
  | atom (k : ℕ) : Bin (fun n => (n.choose k : ℝ))
  | smul {f} (c : ℝ) : Bin f → Bin (fun n => c * f n)
  | add {f g} : Bin f → Bin g → Bin (fun n => f n + g n)
  | congr {f g} : Bin f → f =ᶠ[atTop] g → Bin g

lemma bin_const (c : ℝ) : Bin (fun _ => c) := by
  simpa using Bin.smul c (.atom 0)

lemma Bin.sub {f g} (hf : Bin f) (hg : Bin g) : Bin (fun n => f n - g n) := by
  simpa [sub_eq_add_neg] using hf.add (hg.smul (-1))

lemma Bin.primitive {f} (h : Bin f) :
    ∃ g, Bin g ∧ ∀ᶠ n in atTop, g (n+1) - g n = f n := by
  induction h with
  | atom k =>
    refine ⟨_,.atom (k+1),Eventually.of_forall fun n => ?_⟩
    simp [Nat.choose_succ_succ]
  | smul c _ ih =>
    obtain ⟨g,hg,he⟩ := ih
    refine ⟨_,hg.smul c,?_⟩
    filter_upwards [he] with n hn
    rw [← mul_sub,hn]
  | add _ _ ih ih' =>
    obtain ⟨g,hg,he⟩ := ih
    obtain ⟨g',hg',he'⟩ := ih'
    refine ⟨_,hg.add hg',?_⟩
    filter_upwards [he,he'] with n hn hn'
    rw [← hn,← hn']; ring
  | congr _ e ih =>
    obtain ⟨g,hg,he⟩ := ih
    exact ⟨g,hg,he.and e |>.mono fun _ h => h.1.trans h.2⟩

lemma bin_diff {f : ℕ → ℝ} (h : Bin (fun n => f (n+1) - f n)) : Bin f := by
  obtain ⟨g,hg,he⟩ := h.primitive
  obtain ⟨k,hk⟩ := eventually_atTop.1 he
  apply (hg.add (bin_const (f k - g k))).congr
  apply eventually_atTop.2
  refine ⟨k,fun n hn => ?_⟩
  induction n,hn using Nat.le_induction with
  | base => ring
  | succ n hn ih => linarith [hk n hn]

lemma Bin.poly {f} (h : Bin f) : ∃ P : ℝ[X], ∀ᶠ n : ℕ in atTop, P.eval (n : ℝ) = f n := by
  induction h with
  | atom k =>
    refine ⟨C ((k.factorial:ℝ)⁻¹) * descPochhammer ℝ k,Eventually.of_forall fun n => ?_⟩
    rw [eval_mul,eval_C,descPochhammer_eval_eq_descFactorial,
      Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,inv_mul_cancel_left₀ (by positivity)]
  | smul c _ ih =>
    obtain ⟨P,hP⟩ := ih
    refine ⟨C c * P,?_⟩
    filter_upwards [hP] with n hn; rw [eval_mul,eval_C,hn]
  | add _ _ ih ih' =>
    obtain ⟨P,hP⟩ := ih
    obtain ⟨Q,hQ⟩ := ih'
    refine ⟨P+Q,?_⟩
    filter_upwards [hP,hQ] with n hn hn'; rw [eval_add,hn,hn']
  | congr _ e ih =>
    obtain ⟨P,hP⟩ := ih
    exact ⟨P,hP.and e |>.mono fun _ h => h.1.trans h.2⟩

variable {R : Type*} [CommRing R]
def l (I : Ideal R) : ℝ := (len I).toNat

lemma rec_length (A B : Ideal R) (x : R) (ha : len A ≠ ⊤) (hb : len B ≠ ⊤) :
    l A + l B = l (A ⊓ col B x) + l (B ⊔ Ideal.span {x} * A) := by
  let C := A ⊓ col B x
  let D := B ⊔ Ideal.span {x} * A
  have hmul (a : R) (h : a ∈ A) : a*x ∈ D :=
    (le_sup_right : Ideal.span {x} * A ≤ D) (Ideal.mem_span_singleton_mul.mpr ⟨a,h,mul_comm _ _⟩)
  let f := (C.mapQ A (LinearMap.id : R →ₗ[R] R) (show C ≤ A from inf_le_left)).prod
    (C.mapQ B (LinearMap.mulRight R x) (fun _ ha => ha.2))
  let g := (A.mapQ D (LinearMap.mulRight R x) (fun a ha => hmul a ha)).coprod
    (-(B.mapQ D (LinearMap.id : R →ₗ[R] R) (show B ≤ D from le_sup_left)))
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro a h
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ⟨Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Prod.fst h),
      mem_col.mpr (Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Prod.snd h))⟩
  have hg : Function.Surjective g := by
    intro a
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨(0,Ideal.Quotient.mk B (-a)),?_⟩
    change Ideal.Quotient.mk D (0*x) + -Ideal.Quotient.mk D (-a) = _
    simp
  have he : Function.Exact f g := by
    rintro ⟨a,b⟩
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective b
    change Ideal.Quotient.mk D (a*x) + - Ideal.Quotient.mk D b = 0 ↔
      ∃ c, f c = (Ideal.Quotient.mk A a,Ideal.Quotient.mk B b)
    rw [← sub_eq_add_neg,← map_sub,Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro h
      obtain ⟨u,hu,v,hv,h⟩ := Submodule.mem_sup.mp h
      obtain ⟨z,hz,rfl⟩ := Ideal.mem_span_singleton_mul.mp hv
      refine ⟨Ideal.Quotient.mk C (a-z),Prod.ext ?_ ?_⟩
      · change Ideal.Quotient.mk A (a-z) = _
        rw [map_sub,Ideal.Quotient.eq_zero_iff_mem.mpr hz,sub_zero]
      · change Ideal.Quotient.mk B ((a-z)*x) = _
        rw [← sub_eq_zero,← map_sub,Ideal.Quotient.eq_zero_iff_mem]
        rwa [show (a-z)*x-b = u by linear_combination -h]
    · rintro ⟨c,hc⟩
      obtain ⟨c,rfl⟩ := Ideal.Quotient.mk_surjective c
      have h₁ : Ideal.Quotient.mk A c = Ideal.Quotient.mk A a := congrArg Prod.fst hc
      have h₂ : Ideal.Quotient.mk B (c*x) = Ideal.Quotient.mk B b := congrArg Prod.snd hc
      have he₁ : a-c ∈ A := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub,h₁,sub_self])
      have he₂ : c*x-b ∈ B := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub,h₂,sub_self])
      rw [show a*x-b = (a-c)*x + (c*x-b) by ring]
      exact D.add_mem (hmul _ he₁) ((le_sup_left : B ≤ D) he₂)
  have h := Module.length_eq_add_of_exact f g hf hg he
  rw [Module.length_prod] at h
  change len A + len B = len C + len D at h
  have hs := finite_add.mpr ⟨ha,hb⟩
  rw [h,finite_add] at hs
  unfold l
  exact_mod_cast (ENat.toNat_add ha hb).symm.trans
    ((congrArg ENat.toNat h).trans (ENat.toNat_add hs.1 hs.2))

def filt (J : Ideal R) (A : ℕ → Ideal R) :=
  (∀ n, A (n+1) ≤ A n) ∧ ∀ n, J * A n ≤ A (n+1)

def gen (J : Ideal R) (A B : ℕ → Ideal R) :=
  ∀ᶠ n in atTop, A (n+1) ≤ J * A n ⊔ B (n+1)

lemma smaller {J T : Ideal R} (ht : T ≤ J) {A : ℕ → Ideal R} (h : filt J A) :
    filt T A := ⟨h.1,fun n => (Ideal.mul_mono ht le_rfl).trans (h.2 n)⟩

lemma subgen [IsNoetherianRing R] {J : Ideal R} {A K B : ℕ → Ideal R}
    (hk : filt J K) (hb : filt J B)
    (hka : ∀ n, K n ≤ A n) (hbk : ∀ n, B n ≤ K n)
    (hg : gen J A B) : gen J K B := by
  obtain ⟨d,hd⟩ := eventually_atTop.1 hg
  let F := J.stableFiltration (A d)
  let G : J.Filtration R :=
    ⟨fun i => K (d+i),fun i => by simpa [← add_assoc] using hk.1 (d+i),
      fun i => by simpa [← add_assoc] using hk.2 (d+i)⟩
  have he (i : ℕ) : A (d+i) ≤ F.N i ⊔ B (d+i) := by
    change A (d+i) ≤ J^i * A d ⊔ B (d+i)
    induction i with
    | zero => simp
    | succ i ih =>
      rw [← add_assoc,pow_succ',mul_assoc]
      refine (hd _ (by omega)).trans (sup_le ?_ le_sup_right)
      apply (Ideal.mul_mono (le_refl J) ih).trans
      rw [Ideal.mul_sup]
      exact sup_le_sup_left (hb.2 _) _
  obtain ⟨c,hc⟩ := (J.stableFiltration_stable (A d)).inter_right G
  apply eventually_atTop.2
  refine ⟨d+c,fun n hn => ?_⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show d ≤ n by omega)
  have hu := hc i (by omega)
  change J * (J^i * A d ⊓ K (d+i)) = J^(i+1) * A d ⊓ K (d+(i+1)) at hu
  rw [← add_assoc] at hu
  have hh := (hka (d+(i+1))).trans (he (i+1))
  change K (d+(i+1)) ≤ J^(i+1)*A d ⊔ B (d+(i+1)) at hh
  rw [← add_assoc] at hh
  have he' := sup_inf_assoc_of_le (J^(i+1)*A d) (hbk (d+i+1))
  rw [sup_comm] at hh
  have hl := le_inf hh (le_refl (K (d+i+1)))
  rw [he',← hu,sup_comm] at hl
  exact hl.trans (sup_le_sup_right (Ideal.mul_mono le_rfl inf_le_right) _)

/-- Hilbert-Serre induction on the chosen homogeneous generators.
Multiplication by the last generator gives a kernel and cokernel
both generated in high degrees by the remaining variables. -/
theorem bin_pair [IsNoetherianRing R] (s : Finset R) (A B : ℕ → Ideal R)
    (ha : filt (Ideal.span (s : Set R)) A) (hb : filt (Ideal.span (s : Set R)) B)
    (h : ∀ n, B n ≤ A n) (hf : ∀ n, len (B n) ≠ ⊤)
    (hg : gen (Ideal.span (s : Set R)) A B) :
    Bin (fun n => l (B n) - l (A n)) := by
  classical
  induction s using Finset.induction_on generalizing A B with
  | empty =>
    simp [gen] at hg
    apply (bin_const 0).congr
    obtain ⟨k,hk⟩ := hg
    filter_upwards [eventually_ge_atTop (k+1)] with n hn
    cases n with
    | zero => omega
    | succ n => rw [le_antisymm (hk n (by omega)) (h _),sub_self]
  | @insert x s hx ih =>
    let T := Ideal.span (s : Set R)
    let X := Ideal.span ({x} : Set R)
    let J := X ⊔ T
    rw [Finset.coe_insert,Ideal.span_insert] at ha hb hg
    have hT : T ≤ J := le_sup_right
    have hxJ : x ∈ J := (le_sup_left : X ≤ J) (Ideal.subset_span rfl)
    let K := fun n => A n ⊓ col (B (n+1)) x
    let D := fun n => B (n+1) ⊔ X * A n
    have hbk (n) : B n ≤ K n := by
      refine le_inf (h n) fun b hb' => mem_col.mpr ?_
      rw [mul_comm]
      exact hb.2 n (Ideal.mul_mem_mul hxJ hb')
    have hda (n) : D n ≤ A (n+1) :=
      sup_le (h _) ((Ideal.mul_mono (show X ≤ J from le_sup_left) le_rfl).trans (ha.2 n))
    have hk : filt J K := by
      constructor
      · intro n
        exact inf_le_inf (ha.1 n) (fun a h' => mem_col.mpr (hb.1 _ (mem_col.mp h')))
      intro n
      apply Ideal.mul_le.mpr
      intro a ha' b hb'
      refine ⟨ha.2 _ (Ideal.mul_mem_mul ha' hb'.1),mem_col.mpr ?_⟩
      rw [mul_assoc]
      exact hb.2 _ (Ideal.mul_mem_mul ha' (mem_col.mp hb'.2))
    have hd : filt J D := by
      constructor
      · exact fun n => sup_le_sup (hb.1 _) (Ideal.mul_mono le_rfl (ha.1 _))
      intro n
      unfold D
      rw [Ideal.mul_sup,mul_left_comm J X]
      exact sup_le_sup (hb.2 _) (Ideal.mul_mono le_rfl (ha.2 _))
    have hk' : gen T K B := by
      filter_upwards [subgen hk hb (fun n => inf_le_left) hbk hg] with n hn
      apply hn.trans
      unfold J
      rw [Ideal.sup_mul]
      refine sup_le (sup_le ?_ le_sup_left) le_sup_right
      apply le_trans _ le_sup_right
      intro y hy
      obtain ⟨a,ha',rfl⟩ := Ideal.mem_span_singleton_mul.mp hy
      rw [mul_comm]; exact mem_col.mp ha'.2
    have hd' : gen T (fun n => A (n+1)) D := by
      filter_upwards [(tendsto_add_atTop_nat 1).eventually hg] with n hn
      apply hn.trans
      rw [Ideal.sup_mul]
      exact sup_le (sup_le (le_sup_right.trans le_sup_right) le_sup_left)
        (le_sup_left.trans le_sup_right)
    have hfa (n) : len (A n) ≠ ⊤ :=
      (lt_of_le_of_lt (len_anti (h n)) (lt_top_iff_ne_top.mpr (hf n))).ne
    have hfd (n) : len (D n) ≠ ⊤ :=
      (lt_of_le_of_lt (len_anti (show B (n+1) ≤ D n from le_sup_left))
        (lt_top_iff_ne_top.mpr (hf _))).ne
    have h₁ := ih K B (smaller hT hk) (smaller hT hb) hbk hf hk'
    have h₂ := ih (fun n => A (n+1)) D
      (smaller hT ⟨fun n => ha.1 _,fun n => ha.2 _⟩) (smaller hT hd) hda hfd hd'
    apply bin_diff
    apply (h₂.sub h₁).congr
    filter_upwards with n
    unfold K D X
    linarith [rec_length (A n) (B (n+1)) x (hfa n) (hf _)]

theorem hilbert_polynomial [IsNoetherianRing R] {Q : Ideal R} (hf : FinitePowers Q)
    (I : Ideal R) : ∃ P : ℝ[X], ∀ᶠ n : ℕ in atTop, P.eval (n:ℝ) = hilbert Q I n := by
  obtain ⟨s,hs⟩ := IsNoetherian.noetherian Q
  change Ideal.span (s : Set R) = Q at hs
  let A := fun n : ℕ => I ⊔ Q^n
  have h (n : ℕ) : A (n+1) ≤ A n := sup_le_sup_left (Ideal.pow_le_pow_right (by omega)) _
  have hh (n : ℕ) : Q * A n ≤ A (n+1) := by
    unfold A
    rw [Ideal.mul_sup,pow_succ']
    exact sup_le_sup_right Ideal.mul_le_left _
  have hg : gen Q A (fun n => A (n+1)) := by
    filter_upwards with n
    unfold A
    rw [Ideal.mul_sup,pow_succ' Q n]
    exact sup_le (le_sup_left.trans le_sup_right) (le_sup_right.trans le_sup_left)
  apply Bin.poly
  apply bin_diff
  exact bin_pair s A (fun n => A (n+1)) (hs.symm ▸ (show filt Q A from ⟨h,hh⟩))
    (by rw [hs]; exact ⟨fun n => h _,fun n => hh _⟩) h (fun n => subfinite hf _ _) (by rwa [hs])

lemma deg_bound (P : ℝ[X]) (r : ℕ)
    (hz : Tendsto (fun n : ℕ => P.eval (n:ℝ) / (n:ℝ)^(r+1)) atTop (𝓝 0)) :
    P.degree ≤ (r : WithBot ℕ) := by
  by_contra! h
  have hp : P ≠ 0 := by rintro rfl; simp at h
  let D := (X:ℝ[X])^(r+1)
  have hd : D.degree ≤ P.degree := by
    unfold D
    rw [degree_X_pow,degree_eq_natDegree hp]
    rw [degree_eq_natDegree hp] at h
    have h₁ : r < P.natDegree := WithBot.coe_lt_coe.mp h
    exact WithBot.coe_le_coe.mpr (show r+1 ≤ P.natDegree from h₁)
  have hf := tendsto_natCast_atTop_atTop (R := ℝ)
  rcases hd.eq_or_lt with he | he
  · have ht := (P.div_tendsto_atTop_leadingCoeff_div_of_degree_eq D he.symm).comp hf
    have hl : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
    simp [D,Function.comp_def] at ht
    exact hl (tendsto_nhds_unique ht hz)
  by_cases ha : 0 ≤ P.leadingCoeff
  · have ht := (P.div_tendsto_atTop_of_degree_gt D he (by simp [D]) (by simpa [D])).comp hf
    apply not_tendsto_atTop_of_tendsto_nhds hz
    simpa [D,Function.comp_def] using ht
  have ht := ((-P).div_tendsto_atTop_of_degree_gt D (by rwa [degree_neg])
    (by simp [D]) (by simp [D,leadingCoeff_neg]; linarith)).comp hf
  apply not_tendsto_atTop_of_tendsto_nhds hz.neg
  simpa [D,Function.comp_def,neg_div] using ht

theorem exists_mult [IsNoetherianRing R] {Q : Ideal R} (hf : FinitePowers Q) {r : ℕ}
    (hd : ∀ (P : Ideal R) (h : P.IsPrime), dimAt P h ≤ r) (I : Ideal R) :
    ∃ e : ℝ, HasMultiplicity Q I r e := by
  obtain ⟨P,hP⟩ := hilbert_polynomial hf I
  have hz := lower hf I (r+1) (fun T h _ =>
    lt_of_le_of_lt (hd T h) (by exact_mod_cast Nat.lt_succ_self r))
  have hb : P.degree ≤ (X^r : ℝ[X]).degree := by
    rw [degree_X_pow]
    apply deg_bound
    have ht := Filter.Tendsto.const_mul (((r+1).factorial:ℝ)⁻¹) hz
    rw [mul_zero] at ht
    apply ht.congr'
    filter_upwards [hP] with n hn
    rw [hn,← mul_div_assoc,inv_mul_cancel_left₀ (by positivity)]
  obtain ⟨e,he⟩ : ∃ e : ℝ, Tendsto (fun x : ℝ => P.eval x / (X^r : ℝ[X]).eval x) atTop (𝓝 e) := by
    rcases hb.eq_or_lt with he | he
    · exact ⟨_,P.div_tendsto_atTop_leadingCoeff_div_of_degree_eq _ he⟩
    · exact ⟨_,P.div_tendsto_atTop_zero_of_degree_lt _ he⟩
  refine ⟨_,((he.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (r.factorial:ℝ)).congr' ?_⟩
  filter_upwards [hP] with n hn
  simp [hn,mul_div_assoc]

def mult (Q I : Ideal R) (r : ℕ) : ℝ :=
  limUnder atTop (fun n : ℕ => (r.factorial:ℝ) * hilbert Q I n / (n:ℝ)^r)

lemma mult_spec [IsNoetherianRing R] {Q : Ideal R} (hf : FinitePowers Q) {r : ℕ}
    (hd : ∀ (P : Ideal R) (h : P.IsPrime), dimAt P h ≤ r) (I : Ideal R) :
    HasMultiplicity Q I r (mult Q I r) := by
  obtain ⟨e,he⟩ := exists_mult hf hd I
  unfold mult
  rw [Filter.Tendsto.limUnder_eq he]
  exact he

local instance top_prime {r : ℕ} (P : components R r) : P.val.IsPrime := P.property.1.1.1

/-- Hilbert-Samuel associativity, including existence of all the limits.
Only finite colength of Q and the dimension bound on Spec R are required. -/
theorem hilbert_samuel_associativity [IsNoetherianRing R] {Q : Ideal R}
    (hQ : len Q ≠ ⊤) {r : ℕ} (hd : ∀ (P : Ideal R) (h : P.IsPrime), dimAt P h ≤ r) :
    mult Q ⊥ r = ∑ P : components R r,
      ((Module.length (Localization.AtPrime P.val) (Localization.AtPrime P.val)).toNat : ℝ) *
        mult Q P.val r :=
  associativity_eq (finite_powers hQ) hd (fun P => mult Q P.val r)
    (fun P => mult_spec (finite_powers hQ) hd P.val) (mult_spec (finite_powers hQ) hd ⊥)
end Yau.Samuel
end
