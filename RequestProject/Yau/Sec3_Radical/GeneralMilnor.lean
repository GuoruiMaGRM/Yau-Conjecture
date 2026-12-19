import RequestProject.Yau.Appendix.Isolated
import RequestProject.Yau.Sec3_Radical.SeriesRegular
import RequestProject.Yau.Sec3_Radical.GermFamily
import RequestProject.Yau.Sec3_Radical.FormalHessian
import RequestProject.Yau.Appendix.AnalyticMilnor

open MvPowerSeries IsLocalRing
noncomputable section
namespace Yau.Germ
variable {n : ℕ} {A : Type*} [CommRing A]
def jac (g : Fin n → A) := Ideal.span (Set.range g)
def pert (g b : Fin n → A) (a : A) (s : Finset (Fin n)) (j : Fin n) :=
  g j + a * (if j ∈ s then b j else 0)

lemma same_radical (g b : Fin n → A) (a : A) (Y : Set (Fin n))
    (ha : a ∈ (Ideal.span (g '' Y)).radical) (hb : ∀ i ∈ Y, b i = 0)
    (s : Finset (Fin n)) : (jac (pert g b a s)).radical = (jac g).radical := by
  have hK (u : Fin n → A) (hu : ∀ i ∈ Y, u i = g i) : a ∈ (jac u).radical := by
    refine Ideal.radical_mono (show Ideal.span (g '' Y) ≤ jac u from ?_) ha
    apply Ideal.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact Ideal.subset_span ⟨i,hu i hi⟩
  have h0 := hK g (fun _ _ => rfl)
  have h1 := hK (pert g b a s) (fun i hi => by simp [pert,hb i hi])
  apply le_antisymm
  · rw [Ideal.radical_le_radical_iff,jac,Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    exact Ideal.add_mem _ (Ideal.le_radical (Ideal.subset_span ⟨i,rfl⟩))
      (Ideal.mul_mem_right _ _ h0)
  · rw [Ideal.radical_le_radical_iff,jac,Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    have e : pert g b a s i ∈ (jac (pert g b a s)).radical :=
      Ideal.le_radical (Ideal.subset_span ⟨i,rfl⟩)
    simpa [pert] using Ideal.sub_mem _ e
      (Ideal.mul_mem_right (if i ∈ s then b i else 0) _ h1)

lemma jac_split (g : Fin n → A) (i : Fin n) :
    jac g = Ideal.span (g '' {j | j ≠ i}) ⊔ Ideal.span {g i} := by
  rw [jac,← Ideal.span_union]
  congr 1
  ext x
  constructor
  · rintro ⟨j,rfl⟩
    by_cases e : j = i
    · subst j; exact Or.inr rfl
    exact Or.inl ⟨j,e,rfl⟩
  · rintro (⟨j,_,rfl⟩|h)
    · exact ⟨j,rfl⟩
    exact ⟨i, (Set.mem_singleton_iff.mp h).symm⟩

theorem milnor_pert (g b : Fin n → Series n) (a : Series n) (Y : Set (Fin n))
    (ha : a ∈ (Ideal.span (g '' Y)).radical) (hb : ∀ i ∈ Y, b i = 0)
    (hg : ∀ i, g i ∈ maximalIdeal (Series n))
    (hi : ∀ i, X i ∈ (jac g).radical) (s : Finset (Fin n)) :
    size (jac (pert g b a s)) = size (jac g) := by
  classical
  have hreg (t : Finset (Fin n)) (i : Fin n) :
      regularMod (Ideal.span (pert g b a t '' {j | j ≠ i})) (pert g b a t i) := by
    have hm : jac g ≤ maximalIdeal (Series n) := Ideal.span_le.mpr (Set.range_subset_iff.mpr hg)
    have he := same_radical g b a Y ha hb t
    apply regular_last
    · intro j
      have h : pert g b a t j ∈ (jac (pert g b a t)).radical :=
        Ideal.le_radical (Ideal.subset_span ⟨j,rfl⟩)
      rw [he] at h
      exact (inferInstance : (maximalIdeal (Series n)).IsPrime).isRadical (Ideal.radical_mono hm h)
    · intro j; rw [← jac, he]; exact hi j
  induction s using Finset.induction_on with
  | empty => simp [show pert g b a ∅ = g by funext j; simp [pert]]
  | @insert i s his ih =>
    rw [← ih,jac_split _ i,jac_split (pert g b a s) i]
    have he : pert g b a (insert i s) '' {j | j ≠ i} = pert g b a s '' {j | j ≠ i} :=
      Set.image_congr fun j hj => by simp [pert,show j ≠ i from hj]
    rw [he]
    apply replace_one
    · rw [← he]; exact hreg _ _
    · exact hreg _ _
    · by_cases hy : i ∈ Y
      · simp [pert,hb i hy]
      have hle : Ideal.span (g '' Y) ≤ Ideal.span (pert g b a s '' {j | j ≠ i}) := by
        apply Ideal.span_mono
        rintro _ ⟨j,hj,rfl⟩
        exact ⟨j,show j ≠ i from fun e => hy (e ▸ hj),by simp [pert,hb j hj]⟩
      simpa [pert,his] using neg_mem (Ideal.mul_mem_right (b i) _ (Ideal.radical_mono hle ha))
end Yau.Germ

namespace Yau.Germ
variable {n : ℕ}
set_option maxHeartbeats 1800000 in
lemma analytic_size (J : Ideal (ConvSeries n))
    (hi : ∀ i, polyToConv (MvPolynomial.X i) ∈ J.radical) :
    Module.Finite ℂ (ConvSeries n ⧸ J) ∧
    size (J.map (ConvSeries n).val) = size J := by
  classical
  let I := J.comap polyToConv
  have hp : ∀ i, ∃ N : ℕ, (MvPolynomial.X i : Poly n) ^ N ∈ I := by
    intro i
    obtain ⟨k,hk⟩ := hi i
    exact ⟨k,by rw [show I = J.comap polyToConv from rfl,Ideal.mem_comap,map_pow]; exact hk⟩
  obtain ⟨b,hb⟩ := exists_box hp
  have hle : convIdeal I ≤ J := Ideal.map_comap_le
  have htr (F : ConvSeries n) : F - polyToConv (trunc' ℂ b F.val) ∈ J :=
    hle (sub_trunc_mem_convIdeal hb F)
  have he : J = convIdeal I := by
    apply le_antisymm _ hle
    intro F hF
    have h := sub_trunc_mem_convIdeal hb F
    have hm : trunc' ℂ b F.val ∈ I := by
      change polyToConv _ ∈ J
      simpa using J.sub_mem hF (hle h)
    simpa using (convIdeal I).add_mem h (Ideal.mem_map_of_mem polyToConv hm)
  have hf : Module.Finite ℂ (ConvSeries n ⧸ J) := by
    rw [he]
    letI := finite_quotient_of_pow_X_mem _ hp
    exact Module.Finite.of_surjective (quotientEquivConv hp).toLinearMap
      (quotientEquivConv hp).surjective
  refine ⟨hf,?_⟩
  let K := J.map (ConvSeries n).val
  have hk : K ≤ RingHom.ker (boxTrunc I b hb) := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro F hF
    change Ideal.Quotient.mk I (trunc' ℂ b F.val) = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change polyToConv _ ∈ J
    simpa using J.sub_mem hF (htr F)
  let E := Ideal.quotientMapₐ K (ConvSeries n).val (show J ≤ K.comap (ConvSeries n).val from
    fun _ h => Ideal.mem_map_of_mem _ h)
  have hE : Function.Bijective E := by
    constructor
    · apply (injective_iff_map_eq_zero E).mpr
      intro x hx
      obtain ⟨F,rfl⟩ := Ideal.Quotient.mk_surjective x
      change Ideal.Quotient.mk K F.val = 0 at hx
      have hm := hk (Ideal.Quotient.eq_zero_iff_mem.mp hx)
      change Ideal.Quotient.mk I (trunc' ℂ b F.val) = 0 at hm
      have ht : polyToConv (trunc' ℂ b F.val) ∈ J := by
        change trunc' ℂ b F.val ∈ I
        exact Ideal.Quotient.eq_zero_iff_mem.mp hm
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      simpa using J.add_mem (htr F) ht
    · intro x
      obtain ⟨F,rfl⟩ := Ideal.Quotient.mk_surjective x
      refine ⟨Ideal.Quotient.mk J (polyToConv (trunc' ℂ b F)),?_⟩
      change Ideal.Quotient.mk K (polyToConv (trunc' ℂ b F)).val = _
      rw [Ideal.Quotient.eq,polyToConv_coe,← neg_sub,sub_trunc_eq_sum]
      apply K.neg_mem
      refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ ?_
      have hi' : polyToConv ((MvPolynomial.X i : Poly n) ^ (b i+1)) ∈ J := hb i
      have ht := Ideal.mem_map_of_mem (ConvSeries n).val hi'
      change (polyToConv ((MvPolynomial.X i : Poly n) ^ (b i+1))).val ∈ K at ht
      simpa using ht
  exact (AlgEquiv.ofBijective E hE).toLinearEquiv.length_eq.symm

lemma partial_conv (i : Fin n) (F : ConvSeries n) :
    partialD i F.val ∈ ConvSeries n := by
  obtain ⟨B,R,hR,hB⟩ := F.property
  have h0 := IsConvergent.nonneg_const hB
  refine ⟨B*R,2*R,by positivity,fun a => ?_⟩
  rw [coeff_partial,norm_mul]
  have h : ‖(a i : ℂ)+1‖ ≤ (2:ℝ)^a.degree := by
    rw [← Nat.cast_succ,Complex.norm_natCast]
    exact_mod_cast (Nat.succ_le_of_lt ((Finsupp.le_degree i a).trans_lt Nat.lt_two_pow_self))
  apply (mul_le_mul h (hB _) (norm_nonneg _) (by positivity)).trans
  rw [map_add,Finsupp.degree_single,pow_succ,mul_pow]
  exact le_of_eq (by ring)

def deriv (i : Fin n) (f : ConvSeries n) : ConvSeries n :=
  ⟨partialD i f.val,partial_conv i f⟩

lemma jac_map (g : Fin n → ConvSeries n) :
    (jac g).map (ConvSeries n).val = jac (fun i => (g i).val) := by
  rw [jac,Ideal.map_span,← Set.range_comp]; rfl

lemma analytic_pert (g b : Fin n → ConvSeries n) (a : ConvSeries n) (Y : Set (Fin n))
    (ha : a ∈ (Ideal.span (g '' Y)).radical) (hb : ∀ i ∈ Y, b i = 0)
    (hg : ∀ i, constantCoeff (g i).val = 0)
    (hi : ∀ i, polyToConv (MvPolynomial.X i) ∈ (jac g).radical) :
    (jac (fun i => g i + a*b i)).radical = (jac g).radical ∧
    Module.Finite ℂ (ConvSeries n ⧸ jac (fun i => g i + a*b i)) ∧
    Module.finrank ℂ (ConvSeries n ⧸ jac (fun i => g i + a*b i)) =
    Module.finrank ℂ (ConvSeries n ⧸ jac g) := by
  let G := fun i => g i + a*b i
  have hr : (jac G).radical = (jac g).radical := by
    rw [show G = pert g b a Finset.univ by funext i; simp [G,pert]]
    exact same_radical g b a Y ha hb Finset.univ
  obtain ⟨hf,he⟩ := analytic_size (jac g) hi
  obtain ⟨hf',he'⟩ := analytic_size (jac G) (fun i => by rw [hr]; exact hi i)
  refine ⟨hr,hf',?_⟩
  have hsize : size (jac G) = size (jac g) := by
    rw [← he',← he,jac_map,jac_map]
    have ha' := Ideal.map_radical_le (ConvSeries n).val (Ideal.mem_map_of_mem (ConvSeries n).val ha)
    rw [Ideal.map_span,← Set.image_comp] at ha'
    have hi' : ∀ i, X i ∈ (jac (fun i => (g i).val)).radical := by
      intro i
      have h := Ideal.map_radical_le (ConvSeries n).val (Ideal.mem_map_of_mem (ConvSeries n).val (hi i))
      rw [jac_map] at h
      simpa using h
    have h := milnor_pert (fun i => (g i).val) (fun i => (b i).val) a.val Y ha'
      (by intro i hy; simp [hb i hy])
      (by intro i; change ¬ IsUnit _; simp [MvPowerSeries.isUnit_iff_constantCoeff,hg i]) hi'
      Finset.univ
    rw [show pert (fun i => (g i).val) (fun i => (b i).val) a.val Finset.univ =
      (fun i => (G i).val) by funext i; simp [G,pert]] at h
    exact h
  unfold size at hsize
  rw [Module.length_eq_finrank,Module.length_eq_finrank] at hsize
  exact_mod_cast hsize

def deform (f a : ConvSeries n) (t : ℂ) := f + t • (a*a)
lemma deriv_deform (i : Fin n) (f a : ConvSeries n) (t : ℂ) :
    deriv i (deform f a t) = deriv i f + a * (t • (deriv i a + deriv i a)) := by
  apply Subtype.ext
  change partialD i (f.val + t • (a.val * a.val)) =
    partialD i f.val + a.val * (t • (partialD i a.val + partialD i a.val))
  have hs (u : Series n) : partialD i (t • u) = t • partialD i u := by
    apply MvPowerSeries.ext
    intro d
    rw [coeff_partial,map_smul,map_smul,coeff_partial,smul_eq_mul,smul_eq_mul]
    ring
  rw [show partialD i (f.val + t • (a.val*a.val)) =
    partialD i f.val + partialD i (t • (a.val*a.val)) from map_add (D i) _ _,
    hs,partial_mul,mul_smul_comm,mul_add,mul_comm (partialD i a.val)]

/-- Lemma 3.3 for arbitrary convergent series. Isolation is expressed by
powers of the variables in the Jacobian ideal. No homogeneity is assumed. -/
theorem analytic_square (f a : ConvSeries n) (Y : Set (Fin n))
    (ha : a ∈ (Ideal.span ((fun i => deriv i f) '' Y)).radical)
    (hb : ∀ i ∈ Y, deriv i a = 0)
    (hg : ∀ i, constantCoeff (deriv i f).val = 0)
    (hi : ∀ i, polyToConv (MvPolynomial.X i) ∈ (jac (fun j => deriv j f)).radical)
    (t : ℂ) :
    (jac (fun i => deriv i (deform f a t))).radical = (jac (fun i => deriv i f)).radical ∧
    Module.Finite ℂ (ConvSeries n ⧸ jac (fun i => deriv i (deform f a t))) ∧
    Module.finrank ℂ (ConvSeries n ⧸ jac (fun i => deriv i (deform f a t))) =
    Module.finrank ℂ (ConvSeries n ⧸ jac (fun i => deriv i f)) := by
  rw [show (fun i => deriv i (deform f a t)) = (fun i => deriv i f + a * (t • (deriv i a + deriv i a))) from funext fun i => deriv_deform i f a t]
  exact analytic_pert _ (fun i => t • (deriv i a + deriv i a)) a Y ha
    (by intro i hi; simp [hb i hi]) hg hi
end Yau.Germ
