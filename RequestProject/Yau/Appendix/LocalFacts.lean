import RequestProject.Yau.Analytic.RegularLocal

/-! The local algebra facts in Appendix A. -/
open IsLocalRing RingTheory.Sequence MvPolynomial
noncomputable section
namespace Yau.Samuel
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 400000

variable {R : Type*} [CommRing R] [Algebra ℂ R] [IsLocalRing R]
  (hc : ∀ r : R, ∃ c : ℂ, r - algebraMap ℂ R c ∈ maximalIdeal R)
include hc

lemma simple_scalar {M : Type*} [AddCommGroup M] [Module R M] [Module ℂ M]
    [IsScalarTower ℂ R M] [IsSimpleModule R M] : IsSimpleModule ℂ M := by
  rw [isSimpleModule_iff_toSpanSingleton_surjective]
  refine ⟨IsSimpleModule.nontrivial R M,fun x hx y => ?_⟩
  obtain ⟨r,hr⟩ := IsSimpleModule.toSpanSingleton_surjective R hx y
  obtain ⟨c,hc'⟩ := hc r
  have ha : Module.annihilator R M = maximalIdeal R :=
    eq_maximalIdeal (IsSimpleModule.annihilator_isMaximal (R := R) (M := M))
  rw [← ha] at hc'
  have hz := Module.mem_annihilator.mp hc' x
  rw [sub_smul,algebraMap_smul,sub_eq_zero] at hz
  exact ⟨c,hz.symm.trans hr⟩

theorem length_scalar {M : Type*} [AddCommGroup M] [Module R M]
    [mC : Module ℂ M] [IsScalarTower ℂ R M] (h : IsFiniteLength R M) :
    Module.length R M = Module.length ℂ M := by
  revert mC
  induction h with
  | of_subsingleton => intro _ _; rw [Module.length_eq_zero,Module.length_eq_zero]
  | @of_simple_quotient M _ _ N _ _ ih =>
    intro _ _
    have hq : Function.Exact N.subtype N.mkQ := LinearMap.exact_subtype_mkQ N
    haveI : IsSimpleModule ℂ (M ⧸ N) := simple_scalar hc
    rw [Module.length_eq_add_of_exact N.subtype N.mkQ N.subtype_injective N.mkQ_surjective hq,
      Module.length_eq_add_of_exact (N.subtype.restrictScalars ℂ) (N.mkQ.restrictScalars ℂ)
        N.subtype_injective N.mkQ_surjective hq,
      Module.length_eq_one R (M ⧸ N),Module.length_eq_one ℂ (M ⧸ N),ih]

theorem length_finrank {M : Type*} [AddCommGroup M] [Module R M]
    [Module ℂ M] [IsScalarTower ℂ R M] (h : IsFiniteLength R M) :
    Module.Finite ℂ M ∧ Module.length R M = Module.finrank ℂ M := by
  have he := length_scalar hc h
  have ht := Module.length_ne_top_iff.mpr h
  rw [he] at ht
  haveI := (isFiniteLength_iff_isNoetherian_isArtinian.mp (Module.length_ne_top_iff.mp ht)).1
  exact ⟨inferInstance,he.trans (Module.length_eq_finrank _ _)⟩

omit hc in
theorem local_poly (n : ℕ) :
    ringKrullDim (LocalPoly n) = n ∧ DepthAtLeast (LocalPoly n) n := by
  let l := ((List.finRange n).map X).map (algebraMap (Poly n) (LocalPoly n))
  have h : IsWeaklyRegular (LocalPoly n) l :=
    isWeaklyRegular_localization _ _ isWeaklyRegular_X
  have he : Ideal.ofList ((List.finRange n).map X) = originIdeal n := by
    have hx : Ideal.ofList ((List.finRange n).map X) = idealOfVars (Fin n) ℂ := by
      rw [Ideal.ofList,idealOfVars]
      congr 1; ext x; simp
    rw [hx]
    apply le_antisymm
    · exact Ideal.span_le.mpr (Set.range_subset_iff.mpr X_mem_originIdeal)
    intro p hp
    rw [← pow_one (idealOfVars (Fin n) ℂ),mem_pow_idealOfVars_iff']
    intro a ha
    have hh : a.degree = 0 := by omega
    rw [Finsupp.degree_eq_zero_iff] at hh
    rw [hh,← constantCoeff_eq]
    exact hp
  have hm : Ideal.ofList l = maximalIdeal (LocalPoly n) := by
    unfold l
    rw [ofList_map,he]
    exact Localization.AtPrime.map_eq_maximalIdeal (I := originIdeal n)
  have hs (x) (hx : x ∈ l) : x ∈ maximalIdeal (LocalPoly n) := by
    rw [← hm]; exact Ideal.subset_span hx
  refine ⟨?_,l,by simp [l],hs,h⟩
  have hr : IsRegular (LocalPoly n) l :=
    (isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal (M := LocalPoly n) (rs := l) hs).mpr h
  have hdim := ringKrullDim_add_length_eq_ringKrullDim_of_isRegular l hr
  letI := Ideal.Quotient.field (maximalIdeal (LocalPoly n))
  rw [hm,ringKrullDim_eq_zero_of_field,zero_add] at hdim
  simpa [l] using hdim.symm
end Yau.Samuel
