import RequestProject.Yau.Appendix.OrdinaryJets
import RequestProject.Yau.Sec3_Radical.AnalyticFamily
import RequestProject.Yau.Final.AnalyticEndpoint
open MvPolynomial Filter Topology
noncomputable section
namespace Yau.Germ
variable {n : ℕ}

/-- Corollary 3.5 via the full analytic family theorem, followed by
the local statement of Lemma 3.4. -/
theorem square_of_agv148 (hA : ∀ m, 2 ≤ m → AGVTheorem148For m) :
    VarchenkoHypothesis := by
  intro n w d f H r a ha hr haI
  have h0 := eval_zero_of_isWH_pos H.hom (by omega)
  have hcrit : HasIsolatedCriticalPoint f := by
    refine ⟨fun i => eval_zero_of_isWH_pos (pderiv_f_isWH H.hom i) ?_,
      Set.univ,Filter.univ_mem,fun x _ hx => H.common_zero x hx⟩
    have := H.big i
    have := H.pos i
    omega
  have h2 : (a^2).IsWeightedHomogeneous w (2*r) := by
    simpa only [smul_eq_mul] using ha.pow 2
  apply lemma34_of_agv148 hA n w d f H.pos H.hom hcrit h0 _ _ h2 (by omega)
  let F := fun x => eval x f
  let A := fun x => eval x a
  let Y := {i | r < w i}
  have hC : fderiv ℂ F 0 = 0 := (grad_zero F 0).mpr fun i => by
    unfold F; rw [partialFun_eval]; exact hcrit.1 i
  haveI : Module.Finite ℂ (MilnorAlgebra f) := H.iso
  haveI : Module.Finite ℂ (ConvSeries n ⧸ localJacobianIdeal F 0) := by
    unfold F
    rw [localJacobianIdeal_eval_zero]
    exact Module.Finite.equiv (Paper.analyticEquiv H.pos H.hom hcrit).toLinearEquiv
  have hy : ∀ i ∈ Y, taylorAt (partialFun i A) 0 = 0 := by
    intro i hi
    unfold A
    rw [partialFun_eval,pderiv_eq_zero_of_lt ha i hi,taylorAt_eval_zero,map_zero]
  have hh : taylorAt A 0 ∈
      (Ideal.span ((fun i => taylorAt (partialFun i F) 0) '' Y)).radical := by
    have he := Ideal.map_radical_le (polyToConv (n := n))
      (Ideal.mem_map_of_mem polyToConv haI)
    rw [partialIdeal,Ideal.map_span,← Set.image_comp] at he
    simpa only [A,F,Y,taylorAt_eval_zero,partialFun_eval,Function.comp_def] using he
  have ht := (analytic_family (analyticAt_eval f 0) (analyticAt_eval a 0) h0 hC Y hy hh).1
  apply Filter.Eventually.of_forall
  intro t
  have he : (fun x => eval x (f + C t * a^2)) = ft F A t := by
    funext x; simp [ft,F,A,pow_two]
  have hv := ht t
  change IsIsolatedCriticalPointAt (fun x => eval x (f + C t * a^2)) 0 ∧
    (fun x => eval x (f + C t * a^2)) 0 = 0 ∧ _
  rw [he]
  exact hv

theorem radical_of_agv148 (hA : ∀ m, 2 ≤ m → AGVTheorem148For m)
    {w : Fin n → ℕ} {d : ℕ} {f : Poly n} (H : Setup w d f)
    (r : ℕ) (a : Poly n) (ha : a.IsWeightedHomogeneous w r)
    (hr : a ∈ (partialIdeal w f r).radical) : a = 0 :=
  H.radical (square_of_agv148 hA n w d f H) r a ha hr

/-- The full Tjurina ideal, defined directly from an analytic representative. -/
def tjurina (f : Space n → ℂ) :=
  Ideal.span {taylorAt f 0} ⊔ localJacobianIdeal f 0
def piece (I : Ideal (ConvSeries n)) (w : Fin n → ℕ) (m : ℤ) :
    Submodule ℂ (ConvSeries n ⧸ I) :=
  if 0 ≤ m then (weightedHomogeneousSubmodule ℂ w m.toNat).map
    ((Ideal.Quotient.mkₐ ℂ I).comp polyToConv).toLinearMap else ⊥

set_option maxHeartbeats 1200000 in
lemma piece_transport {p : Poly n} {d : ℕ} {w : Fin n → ℕ}
    (hw : ∀ i, 0 < w i) (hp : p.IsWeightedHomogeneous w d)
    (hc : HasIsolatedCriticalPoint p) (m : ℤ) (x : MilnorAlgebra p) :
    Paper.analyticEquiv hw hp hc x ∈ piece (convIdeal (jacobianIdeal p)) w m ↔
      x ∈ gradedPiece w p m := by
  unfold gradedPiece piece
  split
  · constructor
    · rintro ⟨q,hq,he⟩
      exact ⟨q,hq,(Paper.analyticEquiv hw hp hc).injective
        ((Paper.analyticEquiv_mk hw hp hc q).trans he)⟩
    · rintro ⟨q,hq,rfl⟩
      exact ⟨q,hq,(Paper.analyticEquiv_mk hw hp hc q).symm⟩
  · simp

set_option synthInstance.maxHeartbeats 500000 in
set_option maxHeartbeats 1600000 in
theorem yau_germ_of_agv148 (hA : ∀ m, 2 ≤ m → AGVTheorem148For m)
    (f : Space n → ℂ) (hf : AnalyticAt ℂ f 0)
    (w : Fin n → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hd : 0 < d)
    (hh : PowerSeriesIsWeightedHomogeneous w (taylorAt f 0).val d)
    (hc : IsIsolatedCriticalPointAt f 0)
    (k : ℤ) (hk : k < 0)
    (δ : Derivation ℂ (ConvSeries n ⧸ tjurina f) (ConvSeries n ⧸ tjurina f))
    (hδ : ∀ j : ℕ, ∀ a ∈ piece (tjurina f) w j, δ a ∈ piece (tjurina f) w (j+k)) :
    δ = 0 := by
  obtain ⟨p,he,hp⟩ := exists_poly_of_isWeightedHomogeneous hw hh
  have ht : polyToConv p = taylorAt f 0 := Subtype.ext he
  have heq := eventuallyEq_of_taylorAt_eq (analyticAt_eval p 0) hf
    ((taylorAt_eval_zero p).trans ht)
  have hdif := heq.fderiv (𝕜 := ℂ)
  have hpc : HasIsolatedCriticalPoint p := by
    have hiff (x : Space n) : (∀ i, eval x (pderiv i p) = 0) ↔
        fderiv ℂ (fun y => eval y p) x = 0 := by
      rw [grad_zero]; simp only [partialFun_eval]
    refine ⟨(hiff 0).mpr (hdif.self_of_nhds.trans hc.1),?_⟩
    have hh' : ∀ᶠ x in 𝓝 (0 : Space n), (∀ i, eval x (pderiv i p) = 0) → x = 0 := by
      obtain ⟨U,hU,h⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hc.2
      filter_upwards [hU,hdif] with x hx he' hz
      by_contra hne
      exact h ⟨hx,hne⟩ (he'.symm.trans ((hiff x).mp hz))
    exact ⟨_,hh',fun _ h => h⟩
  have hI : tjurina f = convIdeal (jacobianIdeal p) := by
    rw [tjurina,← ht,← localJacobianIdeal_congr heq,localJacobianIdeal_eval_zero]
    apply sup_eq_right.mpr
    rw [Ideal.span_le,Set.singleton_subset_iff]
    exact Ideal.mem_map_of_mem _ (mem_jacobianIdeal_self hp hd)
  have hzero : ∀ (J : Ideal (ConvSeries n)), J = convIdeal (jacobianIdeal p) →
      ∀ D : Derivation ℂ (ConvSeries n ⧸ J) (ConvSeries n ⧸ J),
      (∀ j : ℕ, ∀ a ∈ piece J w j, D a ∈ piece J w (j+k)) → D = 0 := by
    intro J hJ; subst J; intro D hD
    let e := Paper.analyticEquiv hw hp hpc
    have hz : conjDer e.symm D = 0 := by
      apply yau_conjecture_of_critical (square_of_agv148 hA) w d p hw hp hpc k hk
      intro j a ha
      apply (piece_transport hw hp hpc (j+k) _).mp
      change e (e.symm (D (e a))) ∈ _
      rw [e.apply_symm_apply]
      exact hD j _ ((piece_transport hw hp hpc j a).mpr ha)
    ext x
    have hx := DFunLike.congr_fun hz (e.symm x)
    change e.symm (D (e (e.symm x))) = 0 at hx
    rw [e.apply_symm_apply] at hx
    exact e.symm.injective (hx.trans (map_zero e.symm).symm)
  exact hzero _ hI δ hδ
end Yau.Germ
