import RequestProject.Yau.Analytic.Isolated
import RequestProject.Yau.Sec3_Radical.FamilyRing
open Filter Topology MvPolynomial
noncomputable section
namespace Yau.Germ
variable {n : ℕ}
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000

/-- Geometric isolation implies finite colength in the convergent local ring. -/
theorem isolated_finite {f : Space n → ℂ} (hf : AnalyticAt ℂ f 0)
    (hiso : IsIsolatedCriticalPointAt f 0) :
    Module.Finite ℂ (ConvSeries n ⧸ localJacobianIdeal f 0) := by
  let g := fun i => taylorAt (partialFun i f) 0
  have hcrit := (grad_zero f 0).mp hiso.1
  have hg (i : Fin n) : MvPowerSeries.constantCoeff (g i).val = 0 :=
    (constant_taylor (analyticAt_partialFun hf i)).trans (hcrit i)
  apply AnalyticDivision.finite
  apply AnalyticDivision.full g hg
  apply AnalyticZero.isolated_radical
  intro U x hx hann
  have he : ∀ᶠ j in (U : Filter ℕ), ∀ i, partialFun i f (x j) = 0 := by
    apply eventually_all.mpr
    intro i
    apply (AnalyticZero.mk_zero U (fun j => partialFun i f (x j))).mp
    rw [← AnalyticZero.atTaylor hx (analyticAt_partialFun hf i)]
    exact hann (g i) (Ideal.subset_span (Set.mem_range_self i))
  obtain ⟨V,hV,h⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hiso.2
  filter_upwards [he,hx.eventually hV] with j hj hv
  by_contra hne
  exact h ⟨hv,hne⟩ ((grad_zero f _).mpr hj)

/-- Lemma 3.3 with geometric isolation alone. -/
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
  haveI := isolated_finite hf hiso
  obtain ⟨h,hs⟩ := analytic_family hf ha hf0 hiso.1 Y hy hr
  refine ⟨fun t => ⟨(h t).1,(h t).2.1,(h t).2.2,?_⟩,hs⟩
  have ht : AnalyticAt ℂ (ft f a t) 0 := hf.add (analyticAt_const.mul (ha.mul ha))
  haveI := isolated_finite ht (h t).1
  unfold size
  rw [Module.length_eq_finrank,Module.length_eq_finrank]
  exact_mod_cast (h t).2.2

/-- The relative critical locus in the joint local ring, with geometric isolation. -/
theorem geometric_zero_section {f a : Space n → ℂ}
    (hf : AnalyticAt ℂ f 0) (ha : AnalyticAt ℂ a 0) (hiso : IsIsolatedCriticalPointAt f 0)
    (Y : Set (Fin n)) (hy : ∀ i ∈ Y, taylorAt (partialFun i a) 0 = 0)
    (hr : taylorAt a 0 ∈ (Ideal.span ((fun i => taylorAt (partialFun i f) 0) '' Y)).radical) :
    (Parameter.relativeJacobian f a).radical = (Parameter.sectionIdeal n).radical := by
  haveI := isolated_finite hf hiso
  exact Parameter.relative_zero_section hf ha hiso.1 Y hy hr
end Yau.Germ
