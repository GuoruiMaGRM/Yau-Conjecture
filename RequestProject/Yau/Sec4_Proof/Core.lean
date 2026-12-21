import RequestProject.Yau.Sec2_Splitting.Potential
import RequestProject.Yau.Sec3_Radical.Radical

/-! # The core proof after removal of quadratic variables -/

open MvPolynomial

noncomputable section

namespace Yau

variable {n : ℕ} {w : Fin n → ℕ} {d : ℕ} {f : Poly n}

/-- The main theorem after splitting: there is no nonzero negative-degree derivation. -/
theorem Setup.no_neg_derivation (H : Setup w d f) (hV : SquareDeformationProperty w d f)
    (k : ℤ) (hk : k < 0) (δ : Derivation ℂ (MilnorAlgebra f) (MilnorAlgebra f))
    (hδ : IsDerivationOfDegree w f k δ) : δ = 0 := by
  classical
  by_contra hδ0
  set s := k.natAbs with hs_def
  have hs : 0 < s := by omega
  have hks : k = -(s : ℤ) := by omega
  rw [hks] at hδ
  obtain ⟨s',hs',h',hh',hJ',hg,h2',hzer,_⟩ := H.minimum_full hs δ hδ hδ0
  have hne' : h' ≠ 0 := by
    rintro rfl
    exact hg (by simp [polyDer_apply])
  obtain ⟨j0, hj0⟩ : ∃ j, h' j ≠ 0 := by
    by_contra hc; push_neg at hc; exact hne' (funext hc)
  obtain ⟨k0, hk0mem, hk0min⟩ := Finset.exists_min_image
    (Finset.univ.filter fun j => h' j ≠ 0) w ⟨j0, by simp [hj0]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk0mem hk0min
  have hk0s : s' ≤ w k0 := by
    by_contra hc; exact hk0mem ((hh' k0).2 (by omega))
  set r := w k0 - s'
  have hpos : 0 < r := H.positive_degree (hh' k0).1 (hzer k0) hk0mem
  have hlt : r < w k0 := by omega
  have hr : ∀ j, w j ≤ r → h' j = 0 := by
    intro j hj
    by_contra hc
    have := hk0min j hc
    omega
  obtain ⟨_,hred⟩ := H.quotient_reduced hs' hh' hJ' h2' r hr
  have he := hred (X k0)
  rw [mkDerivation_X,Ideal.Quotient.eq_zero_iff_mem] at he
  obtain ⟨N,hN⟩ := he
  have hn : 0 < N := by
    by_contra! hz
    rw [show N = 0 by omega,pow_zero] at hN
    have h := eval_eq_zero_of_mem_partialIdeal (x := 0) (fun i _ => H.gradient_origin i) hN
    exact one_ne_zero ((map_one _).symm.trans h)
  exact hk0mem (H.radical hV r (h' k0) (hh' k0).1 ⟨N,hN⟩)
end Yau
