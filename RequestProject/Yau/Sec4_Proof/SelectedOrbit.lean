import RequestProject.Yau.Appendix.Maximal
import RequestProject.Yau.Sec4_Proof.AbstractOrbit
open MvPolynomial
noncomputable section
namespace Yau
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 500000
variable {n : ℕ} {w : Fin n → ℕ} {d : ℕ} {f : Poly n}

/-- JDG 554–562. Quotienting by the remaining equations gives exactly S/J. -/
theorem selected_double_quotient (w : Fin n → ℕ) (f : Poly n) (r : ℕ) :
    let I := partialIdeal w f r
    let π := Ideal.Quotient.mkₐ ℂ I
    let q := fun i => π (pderiv i f)
    Nonempty (MilnorAlgebra f ≃ₐ[ℂ] ((Poly n ⧸ I) ⧸ Ideal.span (Set.range q))) := by
  classical
  intro I π q
  let J := Ideal.span (Set.range q)
  let ρ := Ideal.Quotient.mkₐ ℂ J
  have hs : Function.Surjective (ρ.comp π) :=
    (Ideal.Quotient.mkₐ_surjective ℂ J).comp (Ideal.Quotient.mkₐ_surjective ℂ I)
  have hi : I ≤ jacobianIdeal f := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,_,rfl⟩
    exact pderiv_mem_jac i
  have he : RingHom.ker (ρ.comp π) = jacobianIdeal f := by
    apply le_antisymm
    · intro p hp
      have hm : π p ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp hp
      obtain ⟨c,hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hm
      choose b hb using fun i => (Ideal.Quotient.mkₐ_surjective ℂ I) (c i)
      let t := ∑ i, b i * pderiv i f
      have ht : π t = π p := by
        unfold q at hc
        simpa only [t,map_sum,map_mul,π,hb] using hc
      have hm' : t - p ∈ I := Ideal.Quotient.eq.mp ht
      have hmt : t ∈ jacobianIdeal f :=
        Ideal.sum_mem _ (fun i _ => Ideal.mul_mem_left _ _ (pderiv_mem_jac i))
      simpa using Ideal.sub_mem _ hmt (hi hm')
    · apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change ρ (q i) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))
  exact ⟨(Ideal.quotientEquivAlgOfEq ℂ he.symm).trans (Ideal.quotientKerAlgEquivOfSurjective hs)⟩

/-- Retain exactly the indices of weight at most r. -/
theorem selected_equations {m : ℕ} (w : Fin n → ℕ) (f : Poly n) (r : ℕ)
    (L : Fin m ≃ {i // w i ≤ r}) :
    let π := Ideal.Quotient.mkₐ ℂ (partialIdeal w f r)
    let q := fun i => π (pderiv i f)
    Ideal.span (Set.range fun j => q (L j).val) = Ideal.span (Set.range q) := by
  intro π q
  apply le_antisymm
  · apply Ideal.span_mono
    rintro _ ⟨j,rfl⟩
    exact Set.mem_range_self _
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    by_cases hi : w i ≤ r
    · apply Ideal.subset_span
      obtain ⟨j,hj⟩ := L.surjective ⟨i,hi⟩
      refine ⟨j,?_⟩
      change q (L j).val = q i
      rw [hj]
    · have hz : q i = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (mem_partialIdeal (lt_of_not_ge hi))
      rw [hz]
      exact Ideal.zero_mem _

/-- JDG 554. The zero component of the selected quotient consists of
the scalars, with unique scalar representative, also for an empty index set. -/
theorem Setup.selected_constants (H : Setup w d f) (r : ℕ) :
    let R := Poly n ⧸ partialIdeal w f r
    let π := Ideal.Quotient.mkₐ ℂ (partialIdeal w f r)
    ∀ pr : ℕ → R →ₗ[ℂ] R,
      (∀ e p, π (weightedHomogeneousComponent w e p) = pr e (π p)) →
      ∀ x : R, pr 0 x = x ↔ ∃! c : ℂ, π (C c) = x := by
  intro R π pr hpr x
  have hk : partialIdeal w f r ≤ RingHom.ker (eval (0 : Fin n → ℂ)) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,_,rfl⟩
    exact H.gradient_origin i
  constructor
  · intro hx
    obtain ⟨p,rfl⟩ := (Ideal.Quotient.mkₐ_surjective ℂ (partialIdeal w f r)) x
    rw [← hpr,weightedHomogeneousComponent_zero _ (fun j => (H.pos j).ne')] at hx
    refine ⟨coeff 0 p,hx,fun c hc => ?_⟩
    have hm : C c - C (coeff 0 p) ∈ partialIdeal w f r :=
      Ideal.Quotient.eq.mp (hc.trans hx.symm)
    have hz : eval 0 (C c - C (coeff 0 p) : Poly n) = 0 := hk hm
    simpa [sub_eq_zero] using hz
  · rintro ⟨c,rfl,_⟩
    rw [← hpr,(isWeightedHomogeneous_C w c).weightedHomogeneousComponent_same]

/-- The derivation descends to S/I, is locally nilpotent there, and the
abstract orbit lemma makes every derivative zero in the reduction. -/
theorem Setup.selected_orbit (H : Setup w d f) (r : ℕ) (D : Derivation ℂ (Poly n) (Poly n))
    (hn : ∀ p, ∃ k : ℕ, (⇑D)^[k] p = 0)
    (hI : ∀ p ∈ partialIdeal w f r, D p ∈ partialIdeal w f r)
    (h2 : ∀ i, D (D (pderiv i f)) ∈ partialIdeal w f r) :
    ∀ p, D p ∈ (partialIdeal w f r).radical := by
  classical
  let I := partialIdeal w f r
  let π := Ideal.Quotient.mkₐ ℂ I
  let q := fun i => π (pderiv i f)
  have hs : Function.Surjective π := Ideal.Quotient.mkₐ_surjective ℂ I
  have hproj (p) (hp : π p = 0) (e) : π (weightedHomogeneousComponent w e p) = 0 := by
    have h : p ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hp
    have he : I = Ideal.span (Set.range fun i : {j // r < w j} => pderiv i.val f) := by
      unfold I partialIdeal
      congr 1
      ext x
      constructor
      · rintro ⟨i,hi,rfl⟩; exact ⟨⟨i,hi⟩,rfl⟩
      · rintro ⟨i,rfl⟩; exact ⟨i.val,i.property,rfl⟩
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [he] at h ⊢
    exact weightedHomogeneousComponent_mem_span _ (fun i => d-w i.val)
      (fun i => pderiv_f_isWH H.hom i.val) h e
  obtain ⟨pr,hpr⟩ := quotient_projections π hs hproj
  have hq (i) : pr (d-w i) (q i) = q i := by
    unfold q
    rw [← hpr,(pderiv_f_isWH H.hom i).weightedHomogeneousComponent_same]
  have hδ (p) (hp : π p = 0) : π (D p) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hI p (Ideal.Quotient.eq_zero_iff_mem.mp hp))
  let δ := Derivation.liftOfSurjective (d := D) hs hδ
  have hcomm (p) : δ (π p) = π (D p) := Derivation.liftOfSurjective_apply hs hδ p
  have hnil (x) : ∃ k : ℕ, (⇑δ)^[k] x = 0 := by
    obtain ⟨p,rfl⟩ := hs x
    obtain ⟨k,hk⟩ := hn p
    refine ⟨k,?_⟩
    rw [← Function.Semiconj.iterate_right (show Function.Semiconj π D δ from
      fun a => (hcomm a).symm) k p,hk,map_zero]
  have hsq (i) : δ (δ (q i)) = 0 := by
    unfold q
    rw [hcomm,hcomm]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (h2 i)
  obtain ⟨E⟩ := selected_double_quotient w f r
  haveI : Module.Finite ℂ (MilnorAlgebra f) := H.iso
  haveI : Module.Finite ℂ ((Poly n ⧸ I) ⧸ Ideal.span (Set.range q)) :=
    Module.Finite.of_surjective E.toLinearMap E.surjective
  let L := (Fintype.equivFin {i // w i ≤ r}).symm
  let Q := fun j => q (L j).val
  haveI : Module.Finite ℂ ((Poly n ⧸ I) ⧸ Ideal.span (Set.range Q)) := by
    have he : Ideal.span (Set.range Q) = Ideal.span (Set.range q) := selected_equations w f r L
    rw [he]
    infer_instance
  intro p
  have hz := abstract_orbit H.pos π hs pr hpr Q (fun i => d-w (L i).val)
    (fun i => hq (L i).val)
    (fun i j => by
      change w j < d - w (L i).val
      have := H.big (L i).val
      have := H.big j
      omega) δ hnil (fun i => hsq (L i).val) (π p)
  rw [hcomm,Ideal.Quotient.eq_zero_iff_mem,mem_nilradical] at hz
  obtain ⟨k,hk⟩ := hz
  rw [← map_pow] at hk
  exact ⟨k,Ideal.Quotient.eq_zero_iff_mem.mp hk⟩
end Yau
