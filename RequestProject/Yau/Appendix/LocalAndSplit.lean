import RequestProject.Yau.Appendix.AnalyticYau
open MvPolynomial
noncomputable section
namespace Yau
variable {n : ℕ} {w : Fin n → ℕ} {d : ℕ} {f : Poly n}

lemma proper_jac_of_critical (hc : HasIsolatedCriticalPoint f) :
    jacobianIdeal f ≠ ⊤ := by
  intro h
  have hh := mem_jac_eval_zero hc.1 (p := 1) (by rw [h]; trivial)
  exact one_ne_zero ((map_one _).symm.trans hh)

/-- The local algebra is finite, and its maximal ideal consists of the
classes represented by polynomials with zero constant coefficient. -/
theorem local_milnor (hw : ∀ i, 0 < w i) (hf : f.IsWeightedHomogeneous w d)
    (hc : HasIsolatedCriticalPoint f) :
    Module.Finite ℂ (MilnorAlgebra f) ∧
    ∃ _h : IsLocalRing (MilnorAlgebra f), ∀ p : Poly n,
      Ideal.Quotient.mk (jacobianIdeal f) p ∈ IsLocalRing.maximalIdeal (MilnorAlgebra f) ↔
        eval 0 p = 0 := by
  let π := Ideal.Quotient.mk (jacobianIdeal f)
  haveI : Nontrivial (MilnorAlgebra f) := Ideal.Quotient.nontrivial_iff.mpr (proper_jac_of_critical hc)
  have hz (p : Poly n) (hp : eval 0 p = 0) : IsNilpotent (π p) := by
    have hm : p ∈ (jacobianIdeal f).radical := by
      rw [radical_jacobianIdeal_eq_idealOfVars hw hf hc,← pow_one (idealOfVars (Fin n) ℂ),
          mem_pow_idealOfVars_iff']
      intro x hx
      have he : x.degree = 0 := by omega
      rw [Finsupp.degree_eq_zero_iff] at he
      rw [he,← constantCoeff_eq,← eval_zero,hp]
    obtain ⟨k,hk⟩ := hm
    exact ⟨k,by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hk⟩
  have hu (p : Poly n) (hp : eval 0 p ≠ 0) : IsUnit (π p) := by
    have h := hz (p - C (eval 0 p)) (by simp)
    have u := ((IsUnit.mk0 _ hp).map (C : ℂ →+* Poly n)).map π
    simpa using h.isUnit_add_left_of_commute u (Commute.all _ _)
  have hlocal : IsLocalRing (MilnorAlgebra f) := by
    apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
    intro x
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
    by_cases h : eval 0 p = 0
    · exact Or.inr (hz p h).isUnit_one_sub
    exact Or.inl (hu p h)
  refine ⟨isIsolatedSingularity_of_hasIsolatedCriticalPoint hw hf hc,hlocal,fun p => ?_⟩
  change ¬ IsUnit (π p) ↔ _
  constructor
  · exact fun h => Classical.byContradiction fun h' => h (hu p h')
  · intro h u
    obtain ⟨k,hk⟩ := hz p h
    exact (u.pow k).ne_zero hk

theorem splitting_critical (hw : ∀ i, 0 < w i) (hf : f.IsWeightedHomogeneous w d)
    (hd : 0 < d) (hc : HasIsolatedCriticalPoint f) :
    ∃ (m : ℕ) (u : Fin m → ℕ) (g : Poly m), GradedLink w f u g ∧
      (∀ i, 0 < u i) ∧ g.IsWeightedHomogeneous u d ∧ HasIsolatedCriticalPoint g ∧
      g ∈ idealOfVars (Fin m) ℂ ^ 3 ∧ ∀ i, 2 * u i < d := by
  obtain ⟨m,u,g,H,e,_⟩ := graded_splitting n w d f hw hf
    (isIsolatedSingularity_of_hasIsolatedCriticalPoint hw hf hc) (proper_jac_of_critical hc)
  exact ⟨m,u,g,e,H.pos,H.hom,hasIsolatedCriticalPoint_of_isIsolatedSingularity H.pos H.hom
    H.iso (e.proper (proper_jac_of_critical hc)), H.cubic hd,H.big⟩

theorem stable_potential (D : Derivation ℂ (Poly n) (Poly n))
    (hp : ∀ p ∈ jacobianIdeal f, D p ∈ jacobianIdeal f)
    (g : Poly n) (hg : InV f g) : InV f (D g) := by
  have h : D = polyDer (fun i => D (X i)) := by
    ext i
    simp [polyDer]
  rw [h] at hp ⊢
  exact polyDer_inV _ hp hg
end Yau
