import RequestProject.Yau.Sec3_Radical.Corollary35
import RequestProject.Yau.Sec3_Radical.MixedGerm
import RequestProject.Yau.Sec3_Radical.GeometricFamily
import RequestProject.Yau.Final.AGV148

open MvPolynomial Filter Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace Yau

/-- JDG 344. The basis contains 1, independently of its ordering. -/
theorem constant_in_basis {n μ : ℕ} {f : Poly n} {β : Fin μ → (Fin n →₀ ℕ)}
    (hc : HasIsolatedCriticalPoint f) (hb : IsMonomialBasis f β) :
    ∃ j, β j = 0 := by
  by_contra! hn
  let φ : MilnorAlgebra f →ₐ[ℂ] ℂ :=
    Ideal.Quotient.liftₐ (jacobianIdeal f) (aeval (0 : Fin n → ℂ))
      (fun _ h => mem_jac_eval_zero hc.1 h)
  have hz : (⊤ : Submodule ℂ (MilnorAlgebra f)) ≤ LinearMap.ker φ.toLinearMap := by
    rw [← hb.2,Submodule.span_le]
    rintro _ ⟨j,rfl⟩
    change eval (0 : Fin n → ℂ) (monomial (β j) (1 : ℂ)) = 0
    rw [MvPolynomial.eval_zero,constantCoeff_monomial,if_neg (hn j)]
  have h : φ 1 = 0 := hz (Submodule.mem_top (x := 1))
  exact one_ne_zero ((map_one φ).symm.trans h)

/-- JDG 237. The linear determinant cannot survive an empty z-block. -/
theorem Mixed.positive_left {p q : ℕ} (hq : 1 ≤ q) (P : Mixed.RingXY p q)
    (hd : P.totalDegree ≤ 2) (hc : P ∈ Mixed.origin p q ^ 3)
    (hi : ∀ᶠ x in 𝓝[≠] (0 : Germ.Space p × Germ.Space q),
      fderiv ℂ (Function.uncurry (Mixed.value P)) x ≠ 0) : 0 < p := by
  by_contra! hp
  have ep : p = 0 := by omega
  subst p
  letI : Nonempty (Fin q) := ⟨⟨0,hq⟩⟩
  have h := (Germ.lemma31_of_degree (Mixed.blocks P) (Mixed.value P)
    (fun a => (Mixed.degree P a).trans hd) (fun a => by
      simpa only [idealOfVars,paramIdeal] using Mixed.cubic P hc a)
    (Eventually.of_forall (Mixed.taylor P)) (Mixed.pair_of_isolated P hi)).1
  apply h
  have hz : (Germ.extractedH (Mixed.blocks P)).map Germ.linPart = 0 := by
    ext i j : 1
    simp [Germ.linPart]
  rw [hz, Matrix.det_zero inferInstance]

/-- JDG 288, 313. Critical value on the joint critical locus. -/
theorem Germ.joint_critical_value {n : ℕ} {f a : Germ.Space n → ℂ}
    (hf : AnalyticAt ℂ f 0) (ha : AnalyticAt ℂ a 0) (hf0 : f 0 = 0)
    (hiso : IsIsolatedCriticalPointAt f 0)
    (Y : Set (Fin n)) (hy : ∀ i ∈ Y, taylorAt (partialFun i a) 0 = 0)
    (hr : taylorAt a 0 ∈ (Ideal.span ((fun i => taylorAt (partialFun i f) 0) '' Y)).radical) :
    ∀ᶠ z in 𝓝 (0 : Germ.Space n × ℂ),
      (fderiv ℂ (Germ.ft f a z.2) z.1 = 0 ↔ z.1 = 0) ∧
      (fderiv ℂ (Germ.ft f a z.2) z.1 = 0 → Germ.ft f a z.2 z.1 = 0) := by
  obtain ⟨hall,hs⟩ := Germ.geometric_family hf ha hf0 hiso Y hy hr
  have ht : Tendsto Prod.fst (𝓝 (0 : Germ.Space n × ℂ)) (𝓝 0) := continuous_fst.tendsto _
  filter_upwards [ht.eventually hs] with z hz
  refine ⟨hz z.2, fun h => ?_⟩
  rw [(hz z.2).mp h]
  exact (hall z.2).2.1

/-- JDG 353–355. Sign test after normalization of weights. -/
theorem parameter_weight_positive (d e : ℕ) (hd : 0 < d) :
    0 < 1 - (e : ℚ) / d ↔ e < d := by
  have h : 0 < (d : ℚ) := by exact_mod_cast hd
  rw [sub_pos, div_lt_iff₀ h, one_mul]
  simp

/-- JDG 357–363. The two neighborhoods can have independent radii. -/
def StratumGerm (n : ℕ) : Prop :=
  ∀ (w : Fin n → ℕ) (d : ℕ) (f : Poly n), (∀ i, 0 < w i) → 0 < d →
    f.IsWeightedHomogeneous w d → HasIsolatedCriticalPoint f → eval 0 f = 0 →
    ∀ (μ : ℕ) (β : Fin μ → (Fin n →₀ ℕ)), IsMonomialBasis f β →
    ∃ ε > 0, ∃ ρ > 0, ∀ s : Fin μ → ℂ, ‖s‖ < ε →
      ((∃ p : Fin n → ℂ, ‖p‖ < ρ ∧
          IsIsolatedCriticalPointAt (miniversalDeformation f β s) p ∧
          miniversalDeformation f β s p = 0 ∧
          localMilnorNumber (miniversalDeformation f β s) p =
            localMilnorNumber (fun x => eval x f) 0) ↔
        ∀ j, Finsupp.weight w (β j) < d → s j = 0)

theorem stratumGerm_iff (n : ℕ) : StratumGerm n ↔ AGVTheorem148For n := by
  constructor
  · intro hg
    apply AGV_of_varchenkoTheoremFor
    intro w d f hw hf hcrit hf0 μ β hβ
    rcases Nat.eq_zero_or_pos d with hd | hd
    · exact ⟨1, one_pos, fun _ _ _ _ _ _ _ j hj => absurd hj (by omega)⟩
    obtain ⟨ε,he,ρ,hr,H⟩ := hg w d f hw hd hf hcrit hf0 μ β hβ
    refine ⟨min ε ρ,lt_min he hr,fun s p hs hp h1 h2 h3 => ?_⟩
    exact (H s (lt_of_lt_of_le hs (min_le_left _ _))).mp
      ⟨p,lt_of_lt_of_le hp (min_le_right _ _),h1,h2,h3⟩
  · intro ha w d f hw hd hf hcrit hf0 μ β hβ
    obtain ⟨ε,he,H⟩ := ha w d f hw hd hf hcrit hf0 μ β hβ
    exact ⟨ε,he,ε,he,H⟩
end Yau

namespace Yau.Germ
variable {p n : ℕ}

/-- JDG 288. Write a = A ∘ u with u the projection to the retained variables.
The hypothesis on u says precisely that changing a y coordinate leaves u fixed. -/
theorem lemma33_projection {f : Space n → ℂ} {A : Space p → ℂ}
    (u : Space n →L[ℂ] Space p) (Y : Set (Fin n))
    (hu : ∀ i ∈ Y, u (Pi.single i 1) = 0)
    (hf : AnalyticAt ℂ f 0) (hA : AnalyticAt ℂ A 0) (hf0 : f 0 = 0)
    (hiso : IsIsolatedCriticalPointAt f 0)
    (hr : taylorAt (A ∘ u) 0 ∈ (Ideal.span ((fun i => taylorAt (partialFun i f) 0) '' Y)).radical) :
    (∀ t : ℂ, IsIsolatedCriticalPointAt (ft f (A ∘ u) t) 0 ∧
      localMilnorNumber (ft f (A ∘ u) t) 0 = localMilnorNumber f 0) ∧
    (∀ᶠ z in 𝓝 (0 : Space n × ℂ),
      (fderiv ℂ (ft f (A ∘ u) z.2) z.1 = 0 ↔ z.1 = 0) ∧
      (fderiv ℂ (ft f (A ∘ u) z.2) z.1 = 0 → ft f (A ∘ u) z.2 z.1 = 0)) := by
  have ha : AnalyticAt ℂ (A ∘ u) 0 := AnalyticAt.comp_of_eq hA (u.analyticAt 0) (map_zero u)
  have ht : Tendsto u (𝓝 0) (𝓝 0) := by simpa using u.continuous.tendsto 0
  have hy (i) (hi : i ∈ Y) : taylorAt (partialFun i (A ∘ u)) 0 = 0 := by
    have he : partialFun i (A ∘ u) =ᶠ[𝓝 0] (fun _ => 0) := by
      filter_upwards [ht.eventually hA.eventually_analyticAt] with x hx
      change fderiv ℂ (A ∘ u) x (Pi.single i 1) = 0
      rw [fderiv_comp x hx.differentiableAt u.differentiableAt,u.hasFDerivAt.fderiv,
        ContinuousLinearMap.comp_apply,hu i hi,map_zero]
    rw [taylorAt_congr he,taylorAt_const,map_zero]
  have hall := (geometric_family hf ha hf0 hiso Y hy hr).1
  exact ⟨fun t => ⟨(hall t).1,(hall t).2.2.1⟩,
    joint_critical_value hf ha hf0 hiso Y hy hr⟩
end Yau.Germ
