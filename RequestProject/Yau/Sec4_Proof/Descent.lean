import RequestProject.Yau.Sec4_Proof.Action

open Polynomial
noncomputable section
namespace Yau.Orbit
set_option maxHeartbeats 1800000

/-- Invert the scalar Vandermonde matrix before base change. This works
over the entire reduction, including when it has zero divisors. -/
theorem scalar_vandermonde {B : Type*} [CommRing B] [Algebra ℂ B] {N : ℕ}
    (f : Fin N → ℂ) (hf : Function.Injective f) (v : Fin N → B)
    (h : ∀ j, ∑ i : Fin N, algebraMap ℂ B (f j) ^ (i : ℕ) * v i = 0) : v = 0 := by
  let M := (Matrix.vandermonde f).map (algebraMap ℂ B)
  have hu : IsUnit M.det := by
    rw [show M.det = algebraMap ℂ B (Matrix.vandermonde f).det from
      (RingHom.map_det (algebraMap ℂ B) (Matrix.vandermonde f)).symm]
    exact (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hf)).map _
  have hz : M.mulVec v = 0 := by
    funext j
    simpa only [M,Matrix.mulVec,dotProduct,Matrix.map_apply,Matrix.vandermonde_apply,
      map_pow,Pi.zero_apply] using h j
  have he := congrArg M⁻¹.mulVec hz
  rwa [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hu,Matrix.one_mulVec,Matrix.mulVec_zero] at he

variable {A : Type*} [CommRing A] [Algebra ℂ A] (D : Derivation ℂ A A)
    (hn : ∀ x, ∃ k : ℕ, (⇑D)^[k] x = 0)
include hn

theorem reduced_coefficients (x : A) (hx : x ∈ nilradical A) (k : ℕ) :
    Ideal.Quotient.mk (nilradical A) ((expPoly D hn x).coeff k) = 0 := by
  let J := nilradical A
  let φ := Ideal.Quotient.mk J
  let p := expPoly D hn x
  let N := p.natDegree + k + 1
  let f := fun j : Fin N => (j.val : ℂ)
  let v := fun i : Fin N => φ (p.coeff i.val)
  have hf : Function.Injective f := fun _ _ h => Fin.ext (Nat.cast_injective (R := ℂ) h)
  have hv : v = 0 := by
    apply scalar_vandermonde f hf
    intro j
    have hnil : IsNilpotent (flowEquiv D hn (f j) x) :=
      (mem_nilradical.mp hx).map (flowEquiv D hn (f j))
    have ht : φ (p.eval (algebraMap ℂ A (f j))) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (mem_nilradical.mpr hnil)
    rw [eval_eq_sum_range' (show p.natDegree < N by unfold N; omega),
      ← Fin.sum_univ_eq_sum_range,map_sum] at ht
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ht
    simp only [map_mul,map_pow]
    exact mul_comm _ _
  exact congrFun hv (⟨k,by unfold N; omega⟩ : Fin N)

theorem preserves (x : A) (hx : x ∈ nilradical A) : D x ∈ nilradical A := by
  simpa [exp_coeff,Ideal.Quotient.eq_zero_iff_mem] using reduced_coefficients D hn x hx 1

theorem descends :
    ∃ d : Derivation ℂ (A ⧸ nilradical A) (A ⧸ nilradical A),
      ∀ x, d (Ideal.Quotient.mk (nilradical A) x) = Ideal.Quotient.mk (nilradical A) (D x) := by
  let φ := Ideal.Quotient.mkₐ ℂ (nilradical A)
  have hs : Function.Surjective φ := Ideal.Quotient.mk_surjective
  have h (x : A) (hx : φ x = 0) : φ (D x) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (preserves D hn _ (Ideal.Quotient.eq_zero_iff_mem.mp hx))
  exact ⟨Derivation.liftOfSurjective hs h,Derivation.liftOfSurjective_apply hs h⟩
end Yau.Orbit
