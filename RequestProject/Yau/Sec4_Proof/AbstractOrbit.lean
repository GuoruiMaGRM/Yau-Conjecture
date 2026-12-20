import RequestProject.Yau.Sec4_Proof.Nilradical
open MvPolynomial
noncomputable section
namespace Yau
variable {n m : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R]
/-- The coordinates of any complex point in a finite algebra have finite image. -/
lemma finite_character_values (A : Type*) [CommRing A] [Algebra ℂ A]
    [Module.Finite ℂ A] (v : A) :
    (Set.range fun χ : A →ₐ[ℂ] ℂ => χ v).Finite := by
  obtain ⟨p,hp,h⟩ := IsIntegral.of_finite ℂ v
  change Polynomial.aeval v p = 0 at h
  apply (Polynomial.finite_setOf_isRoot hp.ne_zero).subset
  rintro _ ⟨χ,rfl⟩
  change p.eval (χ v) = 0
  rw [← Polynomial.coe_aeval_eq_eval, Polynomial.aeval_algHom_apply, h, map_zero]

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
  let S : Set (Poly n) := {p | p ∈ I ∧ ∃ e, p.IsWeightedHomogeneous w e}
  let J := Ideal.span (Set.range q)
  have ho : ∀ x : Fin n → ℂ, (∀ p ∈ S, eval x p = 0) →
      (∀ i, eval x (Q i) = 0) → x = 0 := by
    intro x hx hxq
    let y := fun (t : ℂ) j => t ^ w j * x j
    have hk (t : ℂ) : I ≤ RingHom.ker (aeval (R := ℂ) (y t)).toRingHom := by
      intro p hp
      change π p = 0 at hp
      change aeval (y t) p = (0 : ℂ)
      rw [aeval_eq_eval, ← sum_weightedHomogeneousComponent w p]
      by_cases hf : (Function.support fun e => weightedHomogeneousComponent w e p).Finite
      · rw [finsum_eq_sum_of_support_subset _ (s := hf.toFinset) (by simp),map_sum]
        apply Finset.sum_eq_zero
        intro e _
        have he := weightedHomogeneousComponent_isWeightedHomogeneous (w := w) e p
        exact (eval_scale he t x).trans (by
          rw [hx _ ⟨show π _ = 0 by rw [hpr,hp,map_zero],e,he⟩,mul_zero])
      · rw [finsum_of_infinite_support hf,map_zero]
    let χ := fun t => AlgHom.liftOfSurjective π hs (aeval (y t)) (hk t)
    have hχ (t : ℂ) (p : Poly n) : χ t (π p) = eval (y t) p := by
      unfold χ
      rw [AlgHom.liftOfSurjective_apply, aeval_eq_eval]
    have hJ (t : ℂ) : ∀ a ∈ J, χ t a = 0 := by
      change J ≤ RingHom.ker (χ t).toRingHom
      apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change χ t (q i) = 0
      rw [← hQ, hχ, show eval (y t) (Q i) = _ from eval_scale (hhom i) t x,hxq,mul_zero]
    funext j
    change x j = 0
    by_contra hj
    apply Set.infinite_univ (α := ℂ)
    apply (finite_character_values (R ⧸ J) (Ideal.Quotient.mk J (π (X j)))).subset
    intro a _
    obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (a / x j) (hw j)
    refine ⟨Ideal.Quotient.liftₐ J (χ t) (hJ t), ?_⟩
    change χ t (π (X j)) = a
    rw [hχ,eval_X]
    exact (div_eq_iff hj).mp ht.symm |>.symm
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
  have ha := orbit_of_coordinate_nilpotence hw Q d hhom hd I S (fun _ h => h) ho h
    (by intro p hp; change π p = 0 at hp; change π _ = 0; rw [liftD,hp,map_zero])
    N hn' (by intro i; change π _ = 0; rw [liftD,liftD,hQ,h2])
  intro r
  rw [Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨p,rfl⟩ := hs r
  induction p using MvPolynomial.induction_on with
  | C a => rw [show π (C a) = algebraMap ℂ R a from π.commutes a,Derivation.map_algebraMap]; simp
  | add p q hp hq => rw [map_add,map_add]; exact Ideal.add_mem _ hp hq
  | mul_X p j hp =>
    have hj : δ (π (X j)) ∈ nilradical R := by
      obtain ⟨k,hk⟩ := ha j
      change π (h j ^ k) = 0 at hk
      rw [map_pow,hh] at hk
      exact mem_nilradical.mpr ⟨k,hk⟩
    rw [map_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hj) (Ideal.mul_mem_left _ _ hp)
end Yau
