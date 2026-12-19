import RequestProject.Yau.Sec3_Radical.AnalyticFamily
open Filter Topology MvPolynomial
noncomputable section
namespace Yau.Germ
variable {n : ℕ}
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000

lemma infinite_length (I : Ideal (ConvSeries n))
    (h : ¬Module.Finite ℂ (ConvSeries n ⧸ I)) : size I = ⊤ := by
  by_contra hn
  haveI h' := (isFiniteLength_iff_isNoetherian_isArtinian.mp
    (Module.length_ne_top_iff.mp hn)).1
  exact h inferInstance

/-- The geometric hypothesis alone suffices for constancy. The extended
length equality records the infinite case without collapsing it to zero. -/
theorem geometric_family {f a : Space n → ℂ}
    (hf : AnalyticAt ℂ f 0) (ha : AnalyticAt ℂ a 0) (hf0 : f 0 = 0)
    (hiso : IsIsolatedCriticalPointAt f 0)
    (Y : Set (Fin n)) (hy : ∀ i ∈ Y, taylorAt (partialFun i a) 0 = 0)
    (hr : taylorAt a 0 ∈ (Ideal.span ((fun i => taylorAt (partialFun i f) 0) '' Y)).radical) :
    (∀ t : ℂ, IsIsolatedCriticalPointAt (ft f a t) 0 ∧ ft f a t 0 = 0 ∧
      localMilnorNumber (ft f a t) 0 = localMilnorNumber f 0 ∧
      size (localJacobianIdeal (ft f a t) 0) = size (localJacobianIdeal f 0)) ∧
    (∀ᶠ x in 𝓝 (0 : Space n), ∀ t : ℂ, fderiv ℂ (ft f a t) x = 0 ↔ x = 0) := by
  classical
  let g := fun i => taylorAt (partialFun i f) 0
  have hc := hiso.1
  have hgf := fun i => analyticAt_partialFun hf i
  have hga := fun i => analyticAt_partialFun ha i
  have hg (i : Fin n) : MvPowerSeries.constantCoeff (g i).val = 0 :=
    (constant_taylor (hgf i)).trans ((grad_zero f 0).mp hc i)
  have haz := zero_of_radical Y ha hgf hr
  have ha0 : a 0 = 0 := haz.self_of_nhds (fun i _ => (grad_zero f 0).mp hc i)
  have hzero : ∀ᶠ x in 𝓝 (0 : Space n), ∀ i ∈ Y, partialFun i a x = 0 := by
    apply (eventually_all_finite (Set.toFinite Y)).mpr
    intro i h
    exact eventuallyEq_of_taylorAt_eq (hga i) (analyticAt_const (v := (0 : ℂ)))
      (by rw [hy i h,taylorAt_const,map_zero])
  have hor : ∀ᶠ x in 𝓝 (0 : Space n), ∀ i, (∀ j, partialFun j f x = 0) → x i = 0 := by
    obtain ⟨U,hU,h⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hiso.2
    filter_upwards [hU] with x hx i hgrad
    have he : x = 0 := by
      by_contra hne
      exact h ⟨hx,hne⟩ ((grad_zero f x).mpr hgrad)
    rw [he]; rfl
  have hs : ∀ᶠ x in 𝓝 (0 : Space n), ∀ t : ℂ, fderiv ℂ (ft f a t) x = 0 ↔ x = 0 := by
    filter_upwards [hf.eventually_analyticAt,ha.eventually_analyticAt,haz,hzero,hor]
      with x hfx hax hz hyx hx t
    rw [grad_zero]
    simp_rw [ft_rule hfx hax]
    constructor
    · intro he
      have h := hz fun j hj => by simpa [hyx j hj] using he j
      exact funext fun i => hx i (fun j => by simpa [h] using he j)
    · rintro rfl i
      simp [ha0,(grad_zero f 0).mp hc i]
  refine ⟨fun t => ⟨⟨(hs.self_of_nhds t).mpr rfl,?_⟩,by simp [ft,hf0,ha0],?_⟩,hs⟩
  · filter_upwards [hs.filter_mono nhdsWithin_le_nhds,eventually_mem_nhdsWithin] with x hx hne
    exact fun h => hne ((hx t).mp h)
  · let b := fun i => (2*t) • taylorAt (partialFun i a) 0
    have he : localJacobianIdeal (ft f a t) 0 = jac (fun i => g i + taylorAt a 0 * b i) := by
      unfold localJacobianIdeal jac
      congr 2
      funext i
      have heq : partialFun i (ft f a t) =ᶠ[𝓝 0]
          fun x => partialFun i f x + a x * ((2*t)*partialFun i a x) := by
        filter_upwards [hf.eventually_analyticAt,ha.eventually_analyticAt] with x hx hx'
        exact ft_rule hx hx' t i
      have hb : AnalyticAt ℂ (fun x => (2*t)*partialFun i a x) 0 := analyticAt_const.mul (hga i)
      have hab : AnalyticAt ℂ (fun x => a x * ((2*t)*partialFun i a x)) 0 := ha.mul hb
      rw [taylorAt_congr heq,taylorAt_add (hgf i) hab,taylorAt_mul ha hb,
        taylorAt_smul (hga i)]
    rw [localMilnorNumber,localMilnorNumber,he]
    let G := fun i => g i + taylorAt a 0 * b i
    have hb : ∀ i ∈ Y, b i = 0 := by intro i h; simp [b,hy i h]
    change Module.finrank ℂ (ConvSeries n ⧸ jac G) =
      Module.finrank ℂ (ConvSeries n ⧸ jac g) ∧ size (jac G) = size (jac g)
    by_cases hfin : Module.Finite ℂ (ConvSeries n ⧸ jac g)
    · have hi (i : Fin n) : polyToConv (X i) ∈ (jac g).radical :=
        ⟨_,X_pow_finrank_mem_conv (jac g) i⟩
      obtain ⟨_,hf',heq⟩ := analytic_pert g b (taylorAt a 0) Y hr hb hg hi
      haveI : Module.Finite ℂ (ConvSeries n ⧸ jac G) := hf'
      refine ⟨heq,?_⟩
      unfold size
      rw [Module.length_eq_finrank,Module.length_eq_finrank,heq]
    have hrad : (jac G).radical = (jac g).radical := by
      rw [show G = pert g b (taylorAt a 0) Finset.univ by funext i; simp [G,pert]]
      exact same_radical g b (taylorAt a 0) Y hr hb Finset.univ
    have hnf : ¬Module.Finite ℂ (ConvSeries n ⧸ jac G) := by
      intro h
      exact hfin (analytic_size (jac g) (fun i => by
        rw [← hrad]; exact ⟨_,X_pow_finrank_mem_conv (jac G) i⟩)).1
    rw [Module.finrank_of_not_finite hnf,Module.finrank_of_not_finite hfin,
      infinite_length _ hnf,infinite_length _ hfin]
    exact ⟨rfl,rfl⟩
end Yau.Germ
