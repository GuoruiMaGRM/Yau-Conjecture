import RequestProject.Yau.Final.ThreeNewLocal
import RequestProject.Yau.Final.MainResult

/-! The analytic moduli algebra with the grading transported by the
canonical inclusion of polynomials. All theorems here use AGV explicitly. -/

noncomputable section
namespace Yau

variable {n : ℕ} {w : Fin n → ℕ} {d : ℕ} {f : Poly n}

abbrev AnalyticModuliQuotient (f : Poly n) :=
  ConvSeries n ⧸ convIdeal (moduliIdeal f)

/-- The canonical comparison, including Euler's identity in the local ring. -/
def milnorToAnalyticModuli (hw : ∀ i, 0 < w i) (hf : f.IsWeightedHomogeneous w d)
    (hd : 0 < d) (hc : HasIsolatedCriticalPoint f) :
    MilnorAlgebra f ≃ₐ[ℂ] AnalyticModuliQuotient f :=
  (milnorAlgebraEquivAnalytic hw hf hc).trans
    (Ideal.quotientEquivAlgOfEq ℂ (convModuliIdeal_eq hf hd).symm)

/-- A graded piece consists of images of homogeneous polynomial classes. -/
def analyticModuliPiece (hw : ∀ i, 0 < w i) (hf : f.IsWeightedHomogeneous w d)
    (hd : 0 < d) (hc : HasIsolatedCriticalPoint f) (m : ℤ) :
    Submodule ℂ (AnalyticModuliQuotient f) :=
  (gradedPiece w f m).map (milnorToAnalyticModuli hw hf hd hc).toLinearMap

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
theorem yau_analytic_moduli_of_agv148 (hA : ∀ m, 2 ≤ m → AGVTheorem148For m)
    (hw : ∀ i, 0 < w i) (hf : f.IsWeightedHomogeneous w d)
    (hd : 0 < d) (hc : HasIsolatedCriticalPoint f) (k : ℤ) (hk : k < 0)
    (δ : Derivation ℂ (AnalyticModuliQuotient f) (AnalyticModuliQuotient f))
    (hδ : ∀ j : ℕ, ∀ a ∈ analyticModuliPiece hw hf hd hc j,
      δ a ∈ analyticModuliPiece hw hf hd hc (j + k)) : δ = 0 := by
  let e := milnorToAnalyticModuli hw hf hd hc
  have hz : conjDer e.symm δ = 0 := by
    refine yau_conjecture_of_agv148 hA w d f hw hf hc k hk _ ?_
    intro j a ha
    obtain ⟨b, hb, he⟩ := hδ j (e a) ⟨a, ha, rfl⟩
    change e b = δ (e a) at he
    change e.symm (δ (e a)) ∈ gradedPiece w f (j + k)
    rwa [← he, e.symm_apply_apply]
  ext x
  have hx := DFunLike.congr_fun hz (e.symm x)
  change e.symm (δ (e (e.symm x))) = 0 at hx
  rw [e.apply_symm_apply] at hx
  exact e.symm.injective (hx.trans (map_zero e.symm).symm)

end Yau
