import RequestProject.Yau.Sec4_Proof.FiniteGrading
import RequestProject.Yau.Sec4_Proof.Descent
open MvPolynomial
noncomputable section
namespace Yau
variable {n m : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R]
/-- JDG 503. A tuple annihilating the homogeneous relations represents
a complex point. Scaling it by the weights again gives a complex point. -/
theorem scaled_character {w : Fin n → ℕ} (π : Poly n →ₐ[ℂ] R)
    (hs : Function.Surjective π) (pr : ℕ → R →ₗ[ℂ] R)
    (hpr : ∀ e p, π (weightedHomogeneousComponent w e p) = pr e (π p))
    (x : Fin n → ℂ) (hx : ∀ p : Poly n, π p = 0 → ∀ e, p.IsWeightedHomogeneous w e →
      eval x p = 0) (t : ℂ) :
    ∃ χ : R →ₐ[ℂ] ℂ, ∀ p : Poly n, χ (π p) = eval (fun j => t ^ w j * x j) p := by
  classical
  let y := fun j => t ^ w j * x j
  have hk : RingHom.ker π.toRingHom ≤ RingHom.ker (aeval (R := ℂ) y).toRingHom := by
    intro p hp
    change π p = 0 at hp
    change aeval y p = (0 : ℂ)
    rw [aeval_eq_eval,← sum_weightedHomogeneousComponent w p,
      finsum_eq_sum _ (weightedHomogeneousComponent_finsupp p),map_sum]
    apply Finset.sum_eq_zero
    intro e _
    have he := weightedHomogeneousComponent_isWeightedHomogeneous (w := w) e p
    exact (eval_scale he t x).trans (by rw [hx _ (by rw [hpr,hp,map_zero]) e he,mul_zero])
  refine ⟨AlgHom.liftOfSurjective π hs (aeval y) hk,fun p => ?_⟩
  rw [AlgHom.liftOfSurjective_apply,aeval_eq_eval]

/-- JDG 503. On the punctured line scale the additive orbit. Every
relation, including inhomogeneous ones, then vanishes identically as a
polynomial. Evaluation at zero also factors through the given algebra. -/
theorem extend_character {w : Fin n → ℕ} (π : Poly n →ₐ[ℂ] R)
    (hs : Function.Surjective π) (pr : ℕ → R →ₗ[ℂ] R)
    (hpr : ∀ e p, π (weightedHomogeneousComponent w e p) = pr e (π p))
    (P γ : Fin n → Polynomial ℂ) (a b : ℕ)
    (hP : ∀ p : Poly n, π p = 0 → aeval P p = 0)
    (hγ : ∀ ζ : ℂ, ζ ≠ 0 → ∀ j, (γ j).eval ζ = (ζ ^ b) ^ w j * (P j).eval (ζ⁻¹ ^ a)) :
    ∀ ζ : ℂ, ∃ χ : R →ₐ[ℂ] ℂ, ∀ p, χ (π p) = eval (fun j => (γ j).eval ζ) p := by
  have punctured (ζ : ℂ) (hζ : ζ ≠ 0) :
      ∃ χ : R →ₐ[ℂ] ℂ, ∀ p, χ (π p) = eval (fun j => (γ j).eval ζ) p := by
    simp_rw [hγ ζ hζ]
    apply scaled_character π hs pr hpr
    intro p hp _ _
    rw [← polynomial_eval_aeval,hP p hp,Polynomial.eval_zero]
  have relations (p : Poly n) (hp : π p = 0) : aeval γ p = 0 := by
    apply poly_eq_of_eval_ne_zero
    intro ζ hζ
    obtain ⟨χ,hχ⟩ := punctured ζ hζ
    rw [polynomial_eval_aeval,← hχ,hp,map_zero,Polynomial.eval_zero]
  intro ζ
  let x := fun j => (γ j).eval ζ
  have hk : RingHom.ker π.toRingHom ≤ RingHom.ker (aeval (R := ℂ) x).toRingHom := by
    intro p hp
    change aeval x p = (0 : ℂ)
    unfold x
    rw [aeval_eq_eval,← polynomial_eval_aeval,relations p hp,Polynomial.eval_zero]
  refine ⟨AlgHom.liftOfSurjective π hs (aeval x) hk,fun p => ?_⟩
  rw [AlgHom.liftOfSurjective_apply,aeval_eq_eval]

/-- Grading described by linear projections on the homogeneous pieces.
The presentation map is arbitrary, and the target need not be reduced. -/
theorem abstract_orbit {w : Fin n → ℕ} (hw : ∀ j, 0 < w j)
    (π : Poly n →ₐ[ℂ] R) (hs : Function.Surjective π)
    (pr : ℕ → R →ₗ[ℂ] R)
    (hpr : ∀ e p, π (weightedHomogeneousComponent w e p) = pr e (π p))
    (q : Fin m → R) (d : Fin m → ℕ) (hq : ∀ i, pr (d i) (q i) = q i)
    (hd : ∀ i j, w j < d i)
    [Module.Finite ℂ (R ⧸ Ideal.span (Set.range q))]
    (δ : Derivation ℂ R R) (hn : ∀ r, ∃ k : ℕ, (⇑δ)^[k] r = 0)
    (h2 : ∀ i, δ (δ (q i)) = 0) :
    ∀ r, Ideal.Quotient.mk (nilradical R) (δ r) = 0 := by
  classical
  choose b hb using fun i => hs (q i)
  let Q := fun i => weightedHomogeneousComponent w (d i) (b i)
  have hQ : ∀ i, π (Q i) = q i := by intro i; unfold Q; rw [hpr,hb,hq]
  have hhom : ∀ i, (Q i).IsWeightedHomogeneous w (d i) :=
    fun i => weightedHomogeneousComponent_isWeightedHomogeneous _ _
  let I := RingHom.ker π.toRingHom
  let J := Ideal.span (Set.range q)
  have ho : ∀ (P γ : Fin n → Polynomial ℂ) (a b : ℕ),
      (∀ p ∈ I, aeval P p = 0) →
      (∀ ζ : ℂ, ζ ≠ 0 → ∀ j, (γ j).eval ζ = (ζ ^ b) ^ w j * (P j).eval (ζ⁻¹ ^ a)) →
      (∀ i, eval (fun j => (γ j).eval 0) (Q i) = 0) → (fun j => (γ j).eval 0) = 0 := by
    intro P γ a b hP hγ hxq
    obtain ⟨χ,hχ⟩ := extend_character π hs pr hpr P γ a b hP hγ 0
    have hJ : J ≤ RingHom.ker χ.toRingHom := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change χ (q i) = 0
      rw [← hQ,hχ,hxq]
    obtain ⟨N,_,hN⟩ := quotient_coordinate_powers hw π hs pr hpr q d Q hQ hhom
    funext j
    have hz : χ (π (X j) ^ N) = 0 := hJ (hN j)
    rw [map_pow,hχ,eval_X] at hz
    exact eq_zero_of_pow_eq_zero hz
  choose h hh using fun j => hs (δ (π (X j)))
  have liftD (p : Poly n) : π (polyDer h p) = δ (π p) := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [derivation_C,map_zero, show π (C a) = algebraMap ℂ R a from π.commutes a,
        Derivation.map_algebraMap]
    | add p q hp hq => simp only [map_add,hp,hq]
    | mul_X p j hp =>
      rw [Derivation.leibniz,map_mul,Derivation.leibniz,map_add,smul_eq_mul,smul_eq_mul,
        map_mul,map_mul,hp,mkDerivation_X,hh,smul_eq_mul,smul_eq_mul]
  choose N hN using fun j => hn (π (X j))
  have hn' : ∀ j k, N j < k → (polyDer h)^[k] (X j) ∈ I := by
    intro j k hk
    change π _ = 0
    rw [Function.Semiconj.iterate_right (show Function.Semiconj π (polyDer h) δ from liftD) k (X j),
      ← Nat.sub_add_cancel hk.le,Function.iterate_add_apply,hN,Function.iterate_fixed (map_zero δ)]
  have ha := orbit_of_coordinate_nilpotence hw Q d hhom hd I ho h
    (by intro p hp; change π p = 0 at hp; change π _ = 0; rw [liftD,hp,map_zero])
    N hn' (by intro i; change π _ = 0; rw [liftD,liftD,hQ,h2])
  obtain ⟨δred,hδred⟩ := Orbit.descends δ hn
  have hgens (j : Fin n) : δred (Ideal.Quotient.mk (nilradical R) (π (X j))) = 0 := by
    rw [hδred,Ideal.Quotient.eq_zero_iff_mem]
    obtain ⟨k,hk⟩ := ha j
    change π (h j ^ k) = 0 at hk
    rw [map_pow,hh] at hk
    exact mem_nilradical.mpr ⟨k,hk⟩
  intro r
  rw [Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨p,rfl⟩ := hs r
  induction p using MvPolynomial.induction_on with
  | C a => rw [show π (C a) = algebraMap ℂ R a from π.commutes a,Derivation.map_algebraMap]; simp
  | add p q hp hq => rw [map_add,map_add]; exact Ideal.add_mem _ hp hq
  | mul_X p j hp =>
    have hj := hgens j
    rw [hδred,Ideal.Quotient.eq_zero_iff_mem] at hj
    rw [map_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hj) (Ideal.mul_mem_left _ _ hp)
end Yau
