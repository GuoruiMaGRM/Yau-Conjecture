import RequestProject.Yau.Sec3_Radical.GermFamily
open MvPowerSeries IsLocalRing
noncomputable section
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
    have h := perturb_by_multiplicity (fun i => (g i).val) (fun i => (b i).val) a.val Y ha'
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
