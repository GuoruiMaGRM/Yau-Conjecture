import RequestProject.Yau.Analytic.Mixed
import RequestProject.Yau.Sec3_Radical.QuadraticJets

open MvPolynomial Filter Topology
noncomputable section
namespace Yau.Mixed
open Germ
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 500000
variable {p q : ℕ}

lemma joint_analytic (P : RingXY p q) :
    AnalyticAt ℂ (Function.uncurry (value P)) 0 := by
  refine P.support.analyticAt_fun_sum (fun b _ => ?_)
  exact ((analyticAt_eval (monomial b 1) _).comp analyticAt_snd).mul
    (AnalyticAt.comp_of_eq (g := sumAt (coeff b P) 0) (f := fun x : Space p × Space q => x.1)
      (analyticAt_sumAt (coeff b P) 0) analyticAt_fst rfl)

lemma pair_of_isolated (P : RingXY p q)
    (hi : ∀ᶠ x in 𝓝[≠] (0 : Space p × Space q),
      fderiv ℂ (Function.uncurry (value P)) x ≠ 0) : isolatedPair (value P) := by
  obtain ⟨V,hV,h⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hi
  filter_upwards [(joint_analytic P).eventually_analyticAt,hV] with x hx hv hz hy
  by_contra hne
  apply h ⟨hv,hne⟩
  let F := Function.uncurry (value P)
  have hd : HasFDerivAt F (fderiv ℂ F x) x := hx.differentiableAt.hasFDerivAt
  have hz' : HasFDerivAt (fun z : Space p => (z,x.2))
      (ContinuousLinearMap.inl ℂ (Space p) (Space q)) x.1 :=
    (hasFDerivAt_id x.1).prodMk (hasFDerivAt_const x.2 x.1)
  have hy' : HasFDerivAt (fun y : Space q => (x.1,y))
      (ContinuousLinearMap.inr ℂ (Space p) (Space q)) x.2 :=
    (hasFDerivAt_const x.1 x.2).prodMk (hasFDerivAt_id x.2)
  have h1 := (hd.comp x.1 hz').fderiv
  have h2 := (hd.comp x.2 hy').fderiv
  replace h1 := h1.symm.trans hz
  replace h2 := h2.symm.trans hy
  apply ContinuousLinearMap.ext
  rintro ⟨a,b⟩
  have ha : fderiv ℂ F x (a,0) = 0 := DFunLike.congr_fun h1 a
  have hb : fderiv ℂ F x (0,b) = 0 := DFunLike.congr_fun h2 b
  change fderiv ℂ F x (a,b) = 0
  rw [show (a,b) = (a,(0 : Space q)) + ((0 : Space p),b) by simp, map_add,ha,hb,add_zero]

/-- Lemma 3.1 for a polynomial in Y with convergent series coefficients.
The cubic hypothesis is membership in the third power of the origin ideal.
Only the punctured-neighborhood part of isolation is needed. -/
theorem lemma31 (P : RingXY p q) (hd : P.totalDegree ≤ 2)
    (hc : P ∈ origin p q ^ 3)
    (hi : ∀ᶠ x in 𝓝[≠] (0 : Space p × Space q),
      fderiv ℂ (Function.uncurry (value P)) x ≠ 0) :
    (hessian P).det ≠ 0 ∧
    ∀ k : Fin q → ConvSeries p, (∃ r : ConvSeries p,
      ∑ i, C (k i) * pderiv i P = C r) → k = 0 := by
  have h := Germ.lemma31_of_degree (blocks P) (value P)
    (fun a => (degree P a).trans hd) (fun a => by
      simpa only [idealOfVars,paramIdeal] using cubic P hc a)
    (Eventually.of_forall (taylor P)) (pair_of_isolated P hi)
  let φ := (ConvSeries p).val.toRingHom
  have he : (hessian P).map φ = extractedH (blocks P) := by
    ext i j a
    exact hessian_coeff P i j a
  have hn : (hessian P).det ≠ 0 := by
    intro hz
    apply h.2.1
    rw [← he]
    exact (RingHom.map_det φ (hessian P)).symm.trans ((congrArg φ hz).trans (map_zero φ))
  exact ⟨hn,independent P hn⟩
end Yau.Mixed
