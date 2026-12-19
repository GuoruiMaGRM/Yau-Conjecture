import RequestProject.Yau.Sec3_Radical.GeneralMilnor
import RequestProject.Yau.Final.ThreeNewLocal
open Filter Topology MvPolynomial
noncomputable section
namespace Yau.Germ
variable {n : ℕ}
abbrev Space (n : ℕ) := Fin n → ℂ
lemma constant_taylor {h : Space n → ℂ} (H : AnalyticAt ℂ h 0) :
    MvPowerSeries.constantCoeff (taylorAt h 0).val = h 0 := by
  have he : (taylorAt h 0).val = taylorSeries0 h := by simp [taylorAt]
  rw [he,← MvPowerSeries.coeff_zero_eq_constantCoeff,coeff_taylorSeries0,map_zero,
    ← constantCoeff_eq,← MvPolynomial.eval_zero]
  have hG := isHomogExpansion_expansion H
  obtain ⟨r,hr,hs⟩ := hG.sum
  have hz := (hs 0 (by simpa using hr)).2
  symm
  apply hz.unique
  apply hasSum_single 0
  intro i hi
  simpa [zero_pow hi] using eval_smul_of_isHomogeneous (hG.homog i) 0 0

lemma zero_of_radical {h : Space n → ℂ} {g : Fin n → Space n → ℂ} (Y : Set (Fin n))
    (H : AnalyticAt ℂ h 0) (G : ∀ i, AnalyticAt ℂ (g i) 0)
    (hr : taylorAt h 0 ∈ (Ideal.span ((fun i => taylorAt (g i) 0) '' Y)).radical) :
    ∀ᶠ x in 𝓝 (0 : Space n), (∀ i ∈ Y, g i x = 0) → h x = 0 := by
  classical
  obtain ⟨k,hk⟩ := hr
  have he : (fun i => taylorAt (g i) 0) '' Y = Set.range fun i : Y => taylorAt (g i) 0 := by
    ext r; simp
  rw [he] at hk
  obtain ⟨c,hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hk
  let u := fun i : Y => fun x => sumAt (c i) 0 x * g i x
  have hu (i : Y) : AnalyticAt ℂ (u i) 0 := (analyticAt_sumAt _ _).mul (G i)
  have hp : taylorAt (fun x => h x ^ k) 0 = taylorAt h 0 ^ k := by
    clear hc hk
    induction k with
    | zero => simp [taylorAt_const]
    | succ k ih =>
      simp_rw [pow_succ]
      have hj : AnalyticAt ℂ (fun x => h x ^ k) 0 := H.pow k
      rw [taylorAt_mul hj H,ih]
  have hv : taylorAt (fun x => ∑ i, u i x) 0 = taylorAt (fun x => h x ^ k) 0 := by
    rw [hp,← hc,taylorAt_sum _ (fun i _ => hu i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold u; rw [taylorAt_mul (analyticAt_sumAt (c i) 0) (G i),taylorAt_sumAt]
  have ht := eventuallyEq_of_taylorAt_eq
    (Finset.analyticAt_fun_sum _ (fun i _ => hu i)) (H.pow k) hv
  filter_upwards [ht] with x hx hh
  apply eq_zero_of_pow_eq_zero (n := k)
  change (∑ i, u i x) = h x ^ k at hx
  rw [← hx]
  exact Finset.sum_eq_zero fun i _ => by simp [u,hh i i.property]

lemma grad_zero (f : Space n → ℂ) (x : Space n) :
    fderiv ℂ f x = 0 ↔ ∀ i, partialFun i f x = 0 := by
  constructor
  · intro h i; simp [partialFun,h]
  intro h
  apply ContinuousLinearMap.ext
  intro v
  have hv : v = ∑ j, v j • (Pi.single j (1 : ℂ) : Space n) := by
    ext k; simp [Pi.single_apply]
  rw [hv,map_sum]
  exact Finset.sum_eq_zero fun j _ => by rw [map_smul,show fderiv ℂ f x _ = 0 from h j,smul_zero]

def ft (f a : Space n → ℂ) (t : ℂ) := fun x => f x + t * (a x * a x)
lemma ft_rule {f a : Space n → ℂ} {x : Space n}
    (hf : AnalyticAt ℂ f x) (ha : AnalyticAt ℂ a x) (t : ℂ) (i : Fin n) :
    partialFun i (ft f a t) x =
      partialFun i f x + a x * ((2*t) * partialFun i a x) := by
  have H := ha.differentiableAt.hasFDerivAt
  have he := (hf.differentiableAt.hasFDerivAt.add ((H.mul H).const_mul t)).fderiv
  unfold partialFun ft
  change fderiv ℂ (f + fun x => t * (a*a) x) x _ = _
  rw [he]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

/-- The isolated-germ convention is criticality plus a finite-dimensional
local Jacobian algebra. The conclusion includes geometric isolation and
a single neighbourhood valid for all parameters. -/
theorem analytic_family {f a : Space n → ℂ}
    (hf : AnalyticAt ℂ f 0) (ha : AnalyticAt ℂ a 0) (hf0 : f 0 = 0)
    (hc : fderiv ℂ f 0 = 0) [Module.Finite ℂ (ConvSeries n ⧸ localJacobianIdeal f 0)]
    (Y : Set (Fin n)) (hy : ∀ i ∈ Y, taylorAt (partialFun i a) 0 = 0)
    (hr : taylorAt a 0 ∈ (Ideal.span ((fun i => taylorAt (partialFun i f) 0) '' Y)).radical) :
    (∀ t : ℂ, IsIsolatedCriticalPointAt (ft f a t) 0 ∧ ft f a t 0 = 0 ∧
      localMilnorNumber (ft f a t) 0 = localMilnorNumber f 0) ∧
    (∀ᶠ x in 𝓝 (0 : Space n), ∀ t : ℂ, fderiv ℂ (ft f a t) x = 0 ↔ x = 0) := by
  classical
  let g := fun i => taylorAt (partialFun i f) 0
  have hi (i : Fin n) : polyToConv (X i) ∈ (jac g).radical :=
    ⟨_,X_pow_finrank_mem_conv (localJacobianIdeal f 0) i⟩
  have hgf := fun i => analyticAt_partialFun hf i
  have hga := fun i => analyticAt_partialFun ha i
  have hg (i : Fin n) : MvPowerSeries.constantCoeff (g i).val = 0 :=
    (constant_taylor (hgf i)).trans ((grad_zero f 0).mp hc i)
  have haz := zero_of_radical Y ha hgf hr
  have ha0 : a 0 = 0 := haz.self_of_nhds (fun i _ => (grad_zero f 0).mp hc i)
  have hzero : ∀ᶠ x in 𝓝 (0 : Space n), ∀ i ∈ Y, partialFun i a x = 0 := by
    apply (eventually_all_finite (Set.toFinite Y)).mpr
    intro i h
    exact eventuallyEq_of_taylorAt_eq (hga i) (analyticAt_const (v := (0 : ℂ)))
      (by rw [hy i h,taylorAt_const,map_zero])
  have hor : ∀ᶠ x in 𝓝 (0 : Space n), ∀ i, (∀ j, partialFun j f x = 0) → x i = 0 := by
    apply eventually_all.mpr
    intro i
    have hp := analyticAt_eval (X i : Poly n) 0
    have hm : taylorAt (fun x => eval x (X i : Poly n)) 0 ∈
        (Ideal.span (g '' Set.univ)).radical := by rw [taylorAt_eval_zero,Set.image_univ]; exact hi i
    filter_upwards [zero_of_radical Set.univ hp hgf hm] with x hx h
    simpa using hx (fun j _ => h j)
  have hs : ∀ᶠ x in 𝓝 (0 : Space n), ∀ t : ℂ, fderiv ℂ (ft f a t) x = 0 ↔ x = 0 := by
    filter_upwards [hf.eventually_analyticAt,ha.eventually_analyticAt,haz,hzero,hor]
      with x hfx hax hz hyx hx t
    rw [grad_zero]
    simp_rw [ft_rule hfx hax]
    constructor
    · intro he
      have h := hz fun j hj => by simpa [hyx j hj] using he j
      exact funext fun i => hx i (fun j => by simpa [h] using he j)
    · rintro rfl i
      simp [ha0,(grad_zero f 0).mp hc i]
  refine ⟨fun t => ⟨⟨(hs.self_of_nhds t).mpr rfl,?_⟩,by simp [ft,hf0,ha0],?_⟩,hs⟩
  · filter_upwards [hs.filter_mono nhdsWithin_le_nhds,eventually_mem_nhdsWithin] with x hx hne
    exact fun h => hne ((hx t).mp h)
  · let b := fun i => (2*t) • taylorAt (partialFun i a) 0
    have he : localJacobianIdeal (ft f a t) 0 = jac (fun i => g i + taylorAt a 0 * b i) := by
      unfold localJacobianIdeal jac
      congr 2
      funext i
      have heq : partialFun i (ft f a t) =ᶠ[𝓝 0]
          fun x => partialFun i f x + a x * ((2*t)*partialFun i a x) := by
        filter_upwards [hf.eventually_analyticAt,ha.eventually_analyticAt] with x hx hx'
        exact ft_rule hx hx' t i
      have hb : AnalyticAt ℂ (fun x => (2*t)*partialFun i a x) 0 := analyticAt_const.mul (hga i)
      have hab : AnalyticAt ℂ (fun x => a x * ((2*t)*partialFun i a x)) 0 := ha.mul hb
      rw [taylorAt_congr heq,taylorAt_add (hgf i) hab,taylorAt_mul ha hb,
        taylorAt_smul (hga i)]
    rw [localMilnorNumber,he]
    exact (analytic_pert g b (taylorAt a 0) Y hr (by intro i h; simp [b,hy i h]) hg hi).2.2
end Yau.Germ
