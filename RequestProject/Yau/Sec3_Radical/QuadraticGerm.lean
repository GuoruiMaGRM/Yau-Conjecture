import RequestProject.Yau.Sec3_Radical.FormalHessian
import RequestProject.Yau.Basic.Basic
open MvPolynomial Filter Topology
noncomputable section
namespace Yau.Germ
variable {p q : ℕ}
/-- Coefficient of z^α in F, a polynomial in the Y variables. -/
def block (H : Matrix (Fin q) (Fin q) (PS p)) (L : Fin q → PS p) (c : PS p)
    (α : Fin p →₀ ℕ) : Poly q :=
  C ((2 : ℂ)⁻¹) * (∑ a, ∑ b, X a * C (MvPowerSeries.coeff α (H a b)) * X b) +
    (∑ b, C (MvPowerSeries.coeff α (L b)) * X b) + C (MvPowerSeries.coeff α c)

/-- General quadratic presentation. The hypotheses on the blocks express
the relevant vanishing jets. Isolation is only used on the slice z=0.
The second conclusion tests independence of Y by evaluation on all tuples. -/
theorem quadratic_presentation (H : Matrix (Fin q) (Fin q) (PS p))
    (L : Fin q → PS p) (c : PS p) (hs : ∀ a b, H a b = H b a)
    (hH : ∀ a b, MvPowerSeries.coeff 0 (H a b) = 0)
    (hL : ∀ b, MvPowerSeries.coeff 0 (L b) = 0)
    (hL' : ∀ i b, MvPowerSeries.coeff (Finsupp.single i 1) (L b) = 0)
    (hc : ∀ i, MvPowerSeries.coeff (Finsupp.single i 1) c = 0)
    (hi : ∀ᶠ v in 𝓝 (0 : Fin q → ℂ),
      (∀ i, eval v (block H L c (Finsupp.single i 1)) = 0) →
      (∀ b, eval v (pderiv b (block H L c 0)) = 0) → v = 0) :
    H.det ≠ 0 ∧ ∀ k : Fin q → PS p,
      (∀ y : Fin q → PS p, (∑ a, k a * ((∑ b, H a b * y b) + L a)) =
        ∑ a, k a * L a) → k = 0 := by
  have hi' : ∀ᶠ v in 𝓝 (0 : Fin q → ℂ),
      (∀ i, sliceZ H L c i v = 0) → (∀ i, sliceY H L i v = 0) → v = 0 := by
    filter_upwards [hi] with v hv hz _
    apply hv
    · intro i
      have h := hz i
      unfold sliceZ quad at h
      simpa [block,div_eq_mul_inv,mul_comm] using h
    · intro b
      simp [block,hH,hL]
  obtain ⟨hd,hk⟩ := quadratic_germ H L c hs hH hL hL' hc hi'
  refine ⟨hd,fun k hy => hk k (fun b => ?_)⟩
  have h := hy (Pi.single b 1)
  simp only [Pi.single_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,
    if_true,mul_add,Finset.sum_add_distrib] at h
  exact add_right_cancel (h.trans (zero_add _).symm)
end Yau.Germ
