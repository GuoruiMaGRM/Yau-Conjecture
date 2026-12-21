import RequestProject.Yau.Basic.Setup
open MvPolynomial
noncomputable section
namespace Yau
/-- Lemma B.2: every derivation of a finite-dimensional local `ℂ`-algebra preserves its maximal ideal. -/
theorem derivation_mem_maximalIdeal {B : Type*} [CommRing B] [Algebra ℂ B] [IsLocalRing B]
    [Module.Finite ℂ B] (D : Derivation ℂ B B) {a : B} (ha : a ∈ IsLocalRing.maximalIdeal B) :
    D a ∈ IsLocalRing.maximalIdeal B := by
  haveI : IsArtinianRing B := IsArtinianRing.of_finite ℂ B
  have hnil : IsNilpotent a := by
    obtain ⟨k, hk⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := B)
    refine ⟨k, ?_⟩
    have : a ∈ (⊥ : Ideal B).jacobson := by
      rwa [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    have := Ideal.pow_mem_pow this k
    rw [hk] at this
    simpa using this
  classical
  have hex : ∃ N, a ^ N = 0 := hnil
  set N := Nat.find hex
  have hNa : a ^ N = 0 := Nat.find_spec hex
  by_contra hD
  have hu : IsUnit (D a) := by
    by_contra h; exact hD ((IsLocalRing.mem_maximalIdeal _).mpr h)
  have hN0 : N ≠ 0 := by
    intro h; rw [h, pow_zero] at hNa; exact one_ne_zero hNa
  have h1 : D (a ^ N) = 0 := by rw [hNa, map_zero]
  rw [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h1
  have hNu : IsUnit ((N : B)) := by
    have : ((N : B)) = algebraMap ℂ B (N : ℂ) := by simp
    rw [this]; exact (IsUnit.mk0 _ (by exact_mod_cast hN0)).map _
  have : a ^ (N - 1) = 0 :=
    (hNu.mul hu).mul_left_eq_zero.mp (by rw [← h1]; ring)
  exact Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hN0) one_pos) this


variable {n : ℕ} {w : Fin n → ℕ} {d : ℕ} {f : Poly n}

lemma Setup.gradient_origin (H : Setup w d f) (i : Fin n) : eval 0 (pderiv i f) = 0 :=
  eval_zero_of_isWH_pos (pderiv_f_isWH H.hom i) (by have := H.big i; omega)

/-- Appendix B uses the local algebra before the orbit argument. -/
lemma Setup.local_at_origin (H : Setup w d f) :
    Module.Finite ℂ (MilnorAlgebra f) ∧
    ∃ _h : IsLocalRing (MilnorAlgebra f), ∀ p : Poly n,
      Ideal.Quotient.mk (jacobianIdeal f) p ∈ IsLocalRing.maximalIdeal (MilnorAlgebra f) ↔
        eval 0 p = 0 := by
  let π := Ideal.Quotient.mk (jacobianIdeal f)
  haveI : Nontrivial (MilnorAlgebra f) := Ideal.Quotient.nontrivial_iff.mpr (by
    intro he
    have hh := mem_jac_eval_zero H.gradient_origin (p := 1) (by rw [he]; trivial)
    exact one_ne_zero ((map_one _).symm.trans hh))
  have hz (p : Poly n) (hp : eval 0 p = 0) : IsNilpotent (π p) := by
    have hm : p ∈ (jacobianIdeal f).radical := by
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ),mem_vanishingIdeal_iff]
      intro x hx
      rw [mem_zeroLocus_iff] at hx
      have he := H.common_zero x (fun i => by
        simpa [coe_aeval_eq_eval] using hx (pderiv i f) (Ideal.subset_span ⟨i,rfl⟩))
      rw [he]
      exact hp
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
  refine ⟨H.iso,hlocal,fun p => ?_⟩
  change ¬ IsUnit (π p) ↔ _
  constructor
  · exact fun h => Classical.byContradiction fun h' => h (hu p h')
  · intro h u
    obtain ⟨k,hk⟩ := hz p h
    exact (u.pow k).ne_zero hk


lemma Setup.positive_degree (H : Setup w d f) {a : Poly n} {r : ℕ}
    (ha : a.IsWeightedHomogeneous w r) (hz : eval 0 a = 0) (hn : a ≠ 0) : 0 < r := by
  by_contra! h
  have hr : r = 0 := by omega
  subst r
  apply hn
  apply MvPolynomial.funext
  intro x
  have he := eval_scale ha 0 x
  have hx : (fun j => (0 : ℂ) ^ w j * x j) = 0 := by
    funext j; simp [zero_pow (H.pos j).ne']
  rw [hx,hz,pow_zero,one_mul] at he
  exact he.symm.trans (map_zero _).symm
end Yau
