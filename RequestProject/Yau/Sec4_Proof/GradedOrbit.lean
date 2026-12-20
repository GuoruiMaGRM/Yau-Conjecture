import RequestProject.Yau.Sec4_Proof.AbstractOrbit
open MvPolynomial DirectSum
noncomputable section
namespace Yau
variable {n m : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R]

/-- Lemma 4.1 with a mathlib grading and arbitrary homogeneous generators. -/
theorem graded_orbit (𝒜 : ℕ → Submodule ℂ R) [GradedAlgebra 𝒜]
    (z : Fin n → R) (w : Fin n → ℕ) (hw : ∀ i, 0 < w i)
    (hz : ∀ i, z i ∈ 𝒜 (w i)) (hgen : Algebra.adjoin ℂ (Set.range z) = ⊤)
    (q : Fin m → R) (d : Fin m → ℕ) (hq : ∀ i, q i ∈ 𝒜 (d i))
    (hd : ∀ i j, w j < d i)
    [Module.Finite ℂ (R ⧸ Ideal.span (Set.range q))]
    (δ : Derivation ℂ R R) (hn : ∀ r, ∃ k : ℕ, (⇑δ)^[k] r = 0)
    (h2 : ∀ i, δ (δ (q i)) = 0) :
    ∀ r, Ideal.Quotient.mk (nilradical R) (δ r) = 0 := by
  rw [Algebra.adjoin_range_eq_range_aeval] at hgen
  have hs : Function.Surjective (aeval (R := ℂ) z) := by
    intro r
    change r ∈ (aeval (R := ℂ) z).range
    rw [hgen]; trivial
  apply abstract_orbit hw (aeval z) hs (GradedAlgebra.proj 𝒜) _ q d
    (fun i => decompose_of_mem_same 𝒜 (hq i)) hd δ hn h2
  intro e p
  rw [p.as_sum,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro a _
  have h := isWeightedHomogeneous_monomial w a (p.coeff a) rfl
  have hm : aeval z (monomial a (p.coeff a)) ∈ 𝒜 (Finsupp.weight w a) := by
    rw [aeval_monomial,← Algebra.smul_def]
    apply Submodule.smul_mem
    exact SetLike.prod_pow_mem_graded 𝒜 w z a (F := a.support) (fun i _ => hz i)
  by_cases he : e = Finsupp.weight w a
  · subst e
    rw [h.weightedHomogeneousComponent_same]
    exact (decompose_of_mem_same 𝒜 hm).symm
  · rw [h.weightedHomogeneousComponent_ne _ he,map_zero,GradedAlgebra.proj_apply,
        decompose_of_mem_ne 𝒜 hm (Ne.symm he)]
/-- The induced derivation on the reduced ring exists and vanishes. -/
theorem graded_orbit_reduced (𝒜 : ℕ → Submodule ℂ R) [GradedAlgebra 𝒜]
    (z : Fin n → R) (w : Fin n → ℕ) (hw : ∀ i, 0 < w i)
    (hz : ∀ i, z i ∈ 𝒜 (w i)) (hgen : Algebra.adjoin ℂ (Set.range z) = ⊤)
    (q : Fin m → R) (d : Fin m → ℕ) (hq : ∀ i, q i ∈ 𝒜 (d i))
    (hd : ∀ i j, w j < d i)
    [Module.Finite ℂ (R ⧸ Ideal.span (Set.range q))]
    (δ : Derivation ℂ R R) (hn : ∀ r, ∃ k : ℕ, (⇑δ)^[k] r = 0)
    (h2 : ∀ i, δ (δ (q i)) = 0) :
    ∃ D : Derivation ℂ (R ⧸ nilradical R) (R ⧸ nilradical R),
      (∀ r, D (Ideal.Quotient.mk (nilradical R) r) = Ideal.Quotient.mk (nilradical R) (δ r)) ∧
      D = 0 := by
  obtain ⟨D,hD⟩ := Orbit.descends δ hn
  refine ⟨D,hD,?_⟩
  ext r
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective r
  exact (hD a).trans (graded_orbit 𝒜 z w hw hz hgen q d hq hd δ hn h2 a)
end Yau
