import RequestProject.Yau.Sec3_Radical.Radical

open MvPolynomial
noncomputable section
namespace Yau

/-- JDG 159. The empty polynomial ring and its Milnor quotient. -/
def empty_milnor (g : Poly 0) : MilnorAlgebra g ≃ₐ[ℂ] ℂ := by
  have h : jacobianIdeal g = ⊥ := by
    rw [jacobianIdeal,Set.range_eq_empty,Ideal.span_empty]
  exact (Ideal.quotientEquivAlgOfEq ℂ h).trans
    ((AlgEquiv.quotientBot ℂ (Poly 0)).trans (isEmptyAlgEquiv ℂ (Fin 0)))

theorem empty_derivation (g : Poly 0) (D : Derivation ℂ (MilnorAlgebra g) (MilnorAlgebra g)) :
    D = 0 := by
  ext x
  change D x = 0
  have h : algebraMap ℂ (MilnorAlgebra g) (empty_milnor g x) = x := by
    apply (empty_milnor g).injective
    exact (empty_milnor g).commutes _
  rw [← h, Derivation.map_algebraMap]

/-- JDG 407–410, 439. Both blocks must occur in a putative counterexample. -/
theorem both_blocks {n r : ℕ} {w : Fin n → ℕ} {f a : Poly n} (hr : 0 < r)
    (ha : a.IsWeightedHomogeneous w r) (hne : a ≠ 0)
    (hm : a ∈ (partialIdeal w f r).radical) :
    (∃ i, w i ≤ r) ∧ (∃ i, r < w i) := by
  constructor
  · by_contra! hall
    obtain ⟨x,hx⟩ := exists_eval_ne_zero hne
    have h := taylor0 a 0 x (fun i _ => pderiv1_zero ha i (hall i))
    rw [zero_add,eval_zero_of_isWH_pos ha hr] at h
    exact hx h
  · by_contra! hall
    have h : {i | r < w i} = ∅ := Set.eq_empty_of_forall_notMem fun i => not_lt.mpr (hall i)
    rw [partialIdeal,h,Set.image_empty,Ideal.span_empty,Ideal.radical_bot_of_noZeroDivisors] at hm
    exact hne hm

/-- JDG 522. Removing zero equations does not change the ideal. -/
theorem omit_zero_equations {A ι : Type*} [CommRing A] (q : ι → A) :
    Ideal.span (Set.range fun i : {j // q j ≠ 0} => q i.val) =
      Ideal.span (Set.range q) := by
  apply le_antisymm
  · apply Ideal.span_mono
    rintro _ ⟨i,rfl⟩
    exact Set.mem_range_self i.val
  · rw [Ideal.span_le]
    rintro _ ⟨j,rfl⟩
    by_cases h : q j = 0
    · rw [h]
      exact Ideal.zero_mem _
    · exact Ideal.subset_span ⟨⟨j,h⟩,rfl⟩
end Yau
