import RequestProject.Yau.Versality.FixedPoint

/-! Joint analytic right equivalence for linear deformations with a fixed critical locus. -/
open MvPolynomial Filter Topology
noncomputable section
namespace Yau.Joint
variable {n : ℕ}
abbrev Base (n : ℕ) := ℂ × (Fin n → ℂ)
abbrev Aux (n : ℕ) := Base n × (Fin n → Fin n → ℂ)

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 600000

def grad (f q : Poly n) (i : Fin n) (z : Base n) :=
  eval z.2 (pderiv i (f + C z.1 * q))

lemma grad_eq (f q : Poly n) (i : Fin n) (z : Base n) :
    grad f q i z = eval z.2 (pderiv i f) + z.1 * eval z.2 (pderiv i q) := by
  have h : pderiv i (C z.1 * q) = C z.1 * pderiv i q := by
    rw [Derivation.leibniz,pderiv_C,smul_zero,add_zero,smul_eq_mul]
  rw [grad,map_add,h,map_add,map_mul,eval_C]

lemma analytic_grad (f q : Poly n) (i : Fin n) :
    AnalyticAt ℂ (grad f q i) 0 := by
  simp_rw [funext (grad_eq f q i)]
  exact ((analyticAt_eval _ _).comp analyticAt_snd).add
    (analyticAt_fst.mul ((analyticAt_eval _ _).comp analyticAt_snd))

/-- The coefficients of the quadratic Jacobian expression vanish along t=0.
The inverse function theorem solves for the whole matrix in a single neighborhood. -/
theorem correction (f q : Poly n) (g : Base n → ℂ)
    (hcrit : ∀ i, grad f q i 0 = 0)
    (c : Fin n → Fin n → Base n → ℂ) (han : ∀ i k, AnalyticAt ℂ (c i k) 0)
    (hc0 : ∀ i k x, c i k (0,x) = 0)
    (hc : ∀ᶠ x in 𝓝 (0 : Base n), g x - eval x.2 (f + C x.1 * q) =
      ∑ i, ∑ k, grad f q i x * grad f q k x * c i k x) :
    ∃ T : Base n → Base n, AnalyticAt ℂ T 0 ∧ T 0 = 0 ∧
      HasFDerivAt T (ContinuousLinearMap.id ℂ _) 0 ∧
      (∀ᶠ x in 𝓝 (0 : Fin n → ℂ), T (0,x) = (0,x)) ∧
      (∀ x, (T x).1 = x.1) ∧
      ∀ᶠ x in 𝓝 0, g x = eval (T x).2 (f + C x.1 * q) := by
  obtain ⟨H,hH⟩ := exists_taylor_remainder f
  obtain ⟨L,hL⟩ := exists_taylor_remainder q
  let D := grad f q
  let U : Aux n → Fin n → Fin n → ℂ := fun z a l => z.2 a l + c a l z.1
  let W : Aux n → Fin n → ℂ := fun z a => ∑ l, D l z.1 * U z a l
  let HH : Aux n → Fin n → Fin n → ℂ := fun z a b =>
    eval (Sum.elim z.1.2 (W z)) (H a b) + z.1.1 * eval (Sum.elim z.1.2 (W z)) (L a b)
  let Q : Aux n → Fin n → Fin n → ℂ :=
    fun z i k => ∑ a, ∑ b, U z a i * U z b k * HH z a b
  let Θ : Aux n → Aux n := fun z => (z.1, z.2 + Q z)
  have hkey : ∀ z : Aux n, eval (z.1.2 + W z) (f + C z.1.1 * q) =
      eval z.1.2 (f + C z.1.1 * q) + ∑ i, ∑ k, D i z.1 * D k z.1 * (U z i k + Q z i k) := by
    intro z
    have ht : eval (z.1.2 + W z) (f + C z.1.1 * q) =
        eval z.1.2 (f + C z.1.1 * q) + ∑ a, D a z.1 * W z a +
        ∑ a, ∑ b, W z a * W z b * HH z a b := by
      have swap (a b : ℂ) : a * (z.1.1 * b) = z.1.1 * (a * b) := by ring
      simp only [map_add,map_mul,eval_C,hH z.1.2 (W z),hL z.1.2 (W z),D,grad_eq,HH,
        add_mul,mul_add,swap,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]
      ring
    rw [ht]
    have h1 : ∑ a, D a z.1 * W z a = ∑ i, ∑ k, D i z.1 * D k z.1 * U z i k := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [W, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    have h2 : ∑ a, ∑ b, W z a * W z b * HH z a b =
        ∑ i, ∑ k, D i z.1 * D k z.1 * Q z i k := by
      have e1 : ∀ a b, W z a * W z b * HH z a b =
          ∑ i, ∑ k, D i z.1 * D k z.1 * (U z a i * U z b k * HH z a b) := by
        intro a b
        show (∑ i, D i z.1 * U z a i) * (∑ k, D k z.1 * U z b k) * HH z a b = _
        rw [Finset.sum_mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by ring
      simp only [e1]
      rw [sum4_perm]
      simp only [Q, Finset.mul_sum]
    rw [h1, h2, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring

  have hD (i) : AnalyticAt ℂ (fun z : Aux n => D i z.1) 0 :=
    AnalyticAt.comp_of_eq (g := D i) (f := fun z : Aux n => z.1) (analytic_grad f q i) analyticAt_fst rfl
  have hU (a l) : AnalyticAt ℂ (fun z => U z a l) 0 := by
    have h := analyticAt_pi_iff.mp (analyticAt_pi_iff.mp
      (show AnalyticAt ℂ (fun z : Aux n => z.2) 0 from analyticAt_snd) a) l
    exact h.add (AnalyticAt.comp_of_eq (g := c a l) (f := fun z : Aux n => z.1) (han a l) analyticAt_fst rfl)
  have hW (a) : AnalyticAt ℂ (fun z => W z a) 0 :=
    Finset.univ.analyticAt_fun_sum fun l _ => (hD l).mul (hU a l)
  have hHaux (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
      AnalyticAt ℂ (fun z : Aux n => eval (Sum.elim z.1.2 (W z)) P) 0 := by
    have hco : ∀ c, AnalyticAt ℂ (fun z : Aux n => Sum.elim z.1.2 (W z) c) 0 := by
      rintro (i | i)
      · exact analyticAt_pi_iff.mp (show AnalyticAt ℂ (fun z : Aux n => z.1.2) 0 from
          analyticAt_snd.comp analyticAt_fst) i
      · exact hW i
    simpa [MvPolynomial.coe_aeval_eq_eval] using AnalyticAt.aeval_mvPolynomial hco P
  have hHH (a b) : AnalyticAt ℂ (fun z => HH z a b) 0 :=
    (hHaux _).add ((analyticAt_fst.comp analyticAt_fst).mul (hHaux _))
  have hQ (i k) : AnalyticAt ℂ (fun z => Q z i k) 0 :=
    Finset.univ.analyticAt_fun_sum fun a _ => Finset.univ.analyticAt_fun_sum fun b _ =>
      ((hU a i).mul (hU b k)).mul (hHH a b)
  have hΘan : AnalyticAt ℂ Θ 0 :=
    analyticAt_fst.prod (analyticAt_snd.add (analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 (hQ i)))
  have hU0 : ∀ a l, U 0 a l = 0 := fun a l => by
    change (0 : ℂ) + c a l (0,0) = 0
    rw [hc0,zero_add]
  have hQd : HasFDerivAt Q (0 : Aux n →L[ℂ] (Fin n → Fin n → ℂ)) 0 := by
    rw [hasFDerivAt_pi']
    intro i
    rw [ContinuousLinearMap.comp_zero, hasFDerivAt_pi']
    intro k
    rw [ContinuousLinearMap.comp_zero]
    have hterm : ∀ a b, HasFDerivAt (fun z => U z a i * U z b k * HH z a b)
        (0 : Aux n →L[ℂ] ℂ) 0 := by
      intro a b
      have h1 := hasFDerivAt_mul_of_eq_zero (hU a i).differentiableAt
        (hU b k).differentiableAt (hU0 a i) (hU0 b k)
      refine (h1.mul (hHH a b).differentiableAt.hasFDerivAt).congr_fderiv ?_
      exact ContinuousLinearMap.ext fun v => by simp [hU0]
    have := HasFDerivAt.fun_sum (u := Finset.univ) fun a _ =>
      HasFDerivAt.fun_sum (u := Finset.univ) fun b _ => hterm a b
    simpa [Q] using this
  have hΘd : HasFDerivAt Θ (ContinuousLinearMap.id ℂ _) 0 := by
    refine (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.add hQd)).congr_fderiv ?_
    ext v <;> simp
  have hQ0 : Q 0 = 0 := by
    funext i k
    simp [Q, hU0]
  have hΘ0 : Θ 0 = 0 := by
    show ((0 : Base n), (0 : Fin n → Fin n → ℂ) + Q 0) = 0
    rw [hQ0, add_zero]; rfl
  obtain ⟨Ψ, hΨan, hΨ0, hleft, hright, -⟩ := exists_analytic_localInverse_id hΘan hΘd.fderiv
  rw [hΘ0] at hΨan hΨ0 hright
  let ι : Base n → Aux n := fun x => (x, 0)
  have hιan : AnalyticAt ℂ ι 0 := analyticAt_id.prod analyticAt_const
  have hι0 : ι 0 = 0 := rfl
  have hι : Tendsto ι (𝓝 0) (𝓝 0) := by
    have := hιan.continuousAt.tendsto; rwa [hι0] at this
  let zz : Base n → Aux n := fun x => Ψ (ι x)
  have hzan : AnalyticAt ℂ zz 0 := AnalyticAt.comp_of_eq hΨan hιan hι0
  have hz0 : zz 0 = 0 := hΨ0
  have hev : ∀ᶠ x in 𝓝 0, Θ (zz x) = ι x := hι.eventually hright

  have hWd : HasFDerivAt W (0 : Aux n →L[ℂ] (Fin n → ℂ)) 0 := by
    rw [hasFDerivAt_pi']
    intro a
    rw [ContinuousLinearMap.comp_zero]
    have hterm (l) : HasFDerivAt (fun z : Aux n => D l z.1 * U z a l)
        (0 : Aux n →L[ℂ] ℂ) 0 :=
      hasFDerivAt_mul_of_eq_zero (hD l).differentiableAt (hU a l).differentiableAt
        (hcrit l) (hU0 a l)
    simpa [W] using HasFDerivAt.fun_sum (u := Finset.univ) (fun l _ => hterm l)
  have hw : AnalyticAt ℂ (W ∘ zz) 0 :=
    AnalyticAt.comp_of_eq (analyticAt_pi_iff.mpr hW) hzan hz0
  refine ⟨fun x => (x.1, x.2 + W (zz x)), analyticAt_fst.prod (analyticAt_snd.add hw),
    ?_, ?_, ?_, fun _ => rfl, ?_⟩
  · change ((0 : ℂ), (0 : Fin n → ℂ) + W (zz 0)) = 0
    rw [hz0]
    have he : W 0 = 0 := by funext a; simp [W,hU0]
    rw [he,add_zero]; rfl
  · have hd := (show HasFDerivAt W (0 : Aux n →L[ℂ] (Fin n → ℂ)) (zz 0) by
      rw [hz0]; exact hWd).comp 0 hzan.differentiableAt.hasFDerivAt
    refine (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.add hd)).congr_fderiv ?_
    ext v <;> simp
  · have ht : Tendsto (fun x : Fin n → ℂ => ι (0,x)) (𝓝 0) (𝓝 0) :=
      hι.comp (tendsto_const_nhds.prodMk_nhds tendsto_id)
    filter_upwards [ht.eventually hleft] with x hx
    have hu (a l) : U (ι (0,x)) a l = 0 := by simp [U,ι,hc0]
    have he : Θ (ι (0,x)) = ι (0,x) := by
      have hq : Q (ι (0,x)) = 0 := by funext i k; simp [Q,hu]
      unfold Θ; rw [hq,add_zero]
    rw [he] at hx
    have hwx : W (zz (0,x)) = 0 := by
      change W (Ψ (ι (0,x))) = 0
      rw [hx]; funext a; simp [W,hu]
    rw [hwx,add_zero]
  · filter_upwards [hev,hc] with x hx hc'
    have h1 : (zz x).1 = x := congrArg Prod.fst hx
    have h2 : (zz x).2 + Q (zz x) = 0 := congrArg Prod.snd hx
    have hk := hkey (zz x)
    rw [h1] at hk
    have h4 : ∀ i k, U (zz x) i k + Q (zz x) i k = c i k x := by
      intro i k
      have := congrFun (congrFun h2 i) k
      simp only [Pi.add_apply, Pi.zero_apply] at this
      simp only [U, h1]
      linear_combination this
    simp only [h4,D] at hk
    change g x = eval (x.2 + W (zz x)) (f + C x.1 * q)
    rw [hk,← hc']; ring

abbrev Big (n : ℕ) := MvPolynomial (Option (Fin n)) ℂ
def point (z : Base n) : Option (Fin n) → ℂ := fun i => Option.elim i z.1 z.2
def spatial (f q : Poly n) (i : Fin n) : Big n :=
  rename some (pderiv i f) + X none * rename some (pderiv i q)

lemma spatial_eval (f q : Poly n) (i : Fin n) (z : Base n) :
    eval (point z) (spatial f q i) = grad f q i z := by
  rw [grad_eq,spatial,map_add,map_mul,eval_X,eval_rename,eval_rename]
  rfl

lemma analytic_big (P : Big n) : AnalyticAt ℂ (fun z : Base n => eval (point z) P) 0 := by
  have hco (i) : AnalyticAt ℂ (fun z : Base n => point z i) 0 := by
    cases i with
    | none => exact analyticAt_fst
    | some i => exact analyticAt_pi_iff.mp (show AnalyticAt ℂ (fun z : Base n => z.2) 0 from
        analyticAt_snd) i
  simpa [MvPolynomial.coe_aeval_eq_eval] using AnalyticAt.aeval_mvPolynomial hco P

/-- Uniform powers in the spatial Jacobian ideal over the parameter line. -/
lemma powers (f q : Poly n) (hz : ∀ t : ℂ, ∀ x : Fin n → ℂ,
    (∀ i, eval x (pderiv i (f + C t * q)) = 0) → x = 0) :
    ∃ b : Fin n →₀ ℕ, ∀ j, (X (some j) : Big n) ^ (b j) ∈
      Ideal.span (Set.range (spatial f q)) := by
  classical
  let I := Ideal.span (Set.range (spatial f q))
  have h (j : Fin n) : X (some j) ∈ I.radical := by
    suffices X (some j) ∈ vanishingIdeal ℂ (zeroLocus ℂ I) by
      rwa [vanishingIdeal_zeroLocus_eq_radical] at this
    rw [mem_vanishingIdeal_iff]
    intro x hx
    rw [mem_zeroLocus_iff] at hx
    let z : Base n := (x none,fun i => x (some i))
    have he : point z = x := by funext i; cases i <;> rfl
    have hx0 := hz z.1 z.2 fun i => by
      change grad f q i z = 0
      rw [← spatial_eval,he]
      simpa using hx _ (Ideal.subset_span (Set.mem_range_self i))
    simpa using congrFun hx0 j
  change ∀ j, ∃ k : ℕ, (X (some j) : Big n)^k ∈ I at h
  choose b hb using h
  exact ⟨Finsupp.equivFunOnFinite.symm b,fun j => by simpa using hb j⟩

lemma split_high (f q : Poly n) (b : Fin n →₀ ℕ)
    (hb : ∀ j, (X (some j) : Big n) ^ b j ∈ Ideal.span (Set.range (spatial f q)))
    (α : Fin n →₀ ℕ) (hα : ¬ α ≤ b + b) :
    ∃ r : Fin n → Fin n → Big n, ∀ z : Base n,
      eval z.2 (monomial α 1) =
      ∑ i, ∑ k, grad f q i z * grad f q k z * eval (point z) (r i k) := by
  classical
  obtain ⟨j,hj⟩ : ∃ j, b j + b j < α j := by
    by_contra! he
    exact hα fun i => by simpa using he i
  let m := Finsupp.single j (b j + b j)
  have hle : m ≤ α := Finsupp.single_le_iff.mpr hj.le
  obtain ⟨a,ha⟩ := Ideal.mem_span_range_iff_exists_fun.1 (hb j)
  let M : Poly n := monomial (α - m) 1
  refine ⟨fun i k => a i * a k * rename some M, fun z => ?_⟩
  have hM : (monomial α 1 : Poly n) = X j ^ (b j + b j) * M := by
    rw [X_pow_eq_monomial,show M = monomial (α - m) 1 from rfl,monomial_mul,one_mul,
      show Finsupp.single j (b j + b j) = m from rfl,add_tsub_cancel_of_le hle]
  have he := congrArg (eval (point z)) ha
  simp only [map_sum,map_mul,map_pow,eval_X,spatial_eval] at he
  change _ = z.2 j ^ b j at he
  rw [hM,map_mul,map_pow,eval_X,pow_add,← he,Finset.sum_mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul,map_mul,eval_rename,show point z ∘ some = z.2 from rfl]
  ring

/-- Separate every high monomial of a polynomial family. The support is
bounded independently of t, and each scalar coefficient varies analytically. -/
theorem factor (f q : Poly n) (b : Fin n →₀ ℕ)
    (hb : ∀ j, (X (some j) : Big n) ^ b j ∈ Ideal.span (Set.range (spatial f q)))
    (P : ℂ → Poly n) (S : Finset (Fin n →₀ ℕ)) (hs : ∀ t, (P t).support ⊆ S)
    (ha : ∀ α, AnalyticAt ℂ (fun t => coeff α (P t)) 0) (hp : P 0 = 0)
    (hlo : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ α ≤ b + b, coeff α (P t) = 0) :
    ∃ c : Fin n → Fin n → Base n → ℂ, (∀ i k, AnalyticAt ℂ (c i k) 0) ∧
      (∀ i k x, c i k (0,x) = 0) ∧
      ∀ᶠ z in 𝓝 (0 : Base n), eval z.2 (P z.1) =
        ∑ i, ∑ k, grad f q i z * grad f q k z * c i k z := by
  classical
  let T := S.filter (fun α => ¬ α ≤ b+b)
  have hs' : ∀ᶠ t in 𝓝 (0 : ℂ), (P t).support ⊆ T := by
    filter_upwards [hlo] with t ht
    exact fun α h => Finset.mem_filter.mpr ⟨hs t h,fun he => (mem_support_iff.mp h) (ht α he)⟩
  have hr (α : Fin n →₀ ℕ) : ∃ r : Fin n → Fin n → Big n, α ∈ T → ∀ z : Base n,
      eval z.2 (monomial α 1) =
        ∑ i, ∑ k, grad f q i z * grad f q k z * eval (point z) (r i k) := by
    by_cases h : α ∈ T
    · obtain ⟨r,he⟩ := split_high f q b hb α (Finset.mem_filter.mp h).2
      exact ⟨r,fun _ => he⟩
    exact ⟨0,fun h' => (h h').elim⟩
  choose r hr using hr
  refine ⟨fun i k z => ∑ α ∈ T, coeff α (P z.1) * eval (point z) (r α i k),
    fun i k => T.analyticAt_fun_sum fun α _ =>
      (AnalyticAt.comp_of_eq (ha α) analyticAt_fst rfl).mul (analytic_big _),fun i k x => by simp [hp],?_⟩
  filter_upwards [(continuousAt_fst (p := (0 : Base n))).eventually hs'] with z hz
  have he : P z.1 = ∑ α ∈ T, monomial α (coeff α (P z.1)) := by
    refine (P z.1).as_sum.trans (Finset.sum_subset hz ?_)
    intro α _ h
    rw [notMem_support_iff.mp h,map_zero]
  conv_lhs => rw [he,map_sum]
  simp only [Finset.mul_sum]
  have swap (A : Fin n → Fin n → (Fin n →₀ ℕ) → ℂ) :
      ∑ i, ∑ k, ∑ α ∈ T, A i k α = ∑ α ∈ T, ∑ i, ∑ k, A i k α := by
    rw [Finset.sum_comm (f := fun α i => ∑ k, A i k α)]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [swap]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hm : monomial α (coeff α (P z.1)) = C (coeff α (P z.1)) * monomial α 1 := by
    rw [C_mul_monomial,mul_one]
  rw [hm,map_mul,eval_C,hr α hα]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

/-- Analytic versality along the linear family used in Lemma 3.4. -/
theorem versality {f : Poly n} {μ : ℕ} {β : Fin μ → (Fin n →₀ ℕ)}
    (hβ : IsMonomialBasis f β) (q : Poly n)
    (hcrit : ∀ i, eval 0 (pderiv i f) = 0)
    (hz : ∀ t : ℂ, ∀ x : Fin n → ℂ,
      (∀ i, eval x (pderiv i (f + C t * q)) = 0) → x = 0) :
    ∃ (γ : ℂ → (Fin μ → ℂ)) (Φ : ℂ → (Fin n → ℂ) → (Fin n → ℂ)),
      AnalyticAt ℂ γ 0 ∧ γ 0 = 0 ∧
      AnalyticAt ℂ (fun z : Base n => Φ z.1 z.2) (0, 0) ∧
      (∀ᶠ x in 𝓝 (0 : Fin n → ℂ), Φ 0 x = x) ∧
      ∀ᶠ z in 𝓝 ((0 : ℂ), (0 : Fin n → ℂ)),
        eval z.2 (f + C z.1 * q) = miniversalDeformation f β (γ z.1) (Φ z.1 z.2) := by
  classical
  obtain ⟨b,hb⟩ := powers f q hz
  obtain ⟨m, mono, A, σc, hinj, hbox, hA⟩ := exists_jet_data hβ (b+b)
  obtain ⟨v, hvan, hv0, -, hjet⟩ := exists_jet_solution hinj hA q
  let P := fun t => jetPoly f β A σc (v t) - (f + C t * q)
  let S := (uPoly f β A σc).support ∪ (f.support ∪ q.support)
  have hs (t) : (P t).support ⊆ S := by
    intro α h
    by_contra h'
    simp only [S,Finset.mem_union,not_or] at h'
    apply mem_support_iff.mp h
    simp only [P,coeff_sub,← map_eval_uPoly,coeff_map,coeff_add,coeff_C_mul,
      notMem_support_iff.mp h'.1,notMem_support_iff.mp h'.2.1,notMem_support_iff.mp h'.2.2,
      map_zero,mul_zero,add_zero,sub_zero]
  have ha (α) : AnalyticAt ℂ (fun t => coeff α (P t)) 0 := by
    simp only [P,coeff_sub,← map_eval_uPoly,coeff_map,coeff_add,coeff_C_mul]
    exact ((analyticAt_eval _ _).comp hvan).sub
      (analyticAt_const.add (analyticAt_id.mul analyticAt_const))
  have hp : P 0 = 0 := by simp [P,hv0,jetPoly_zero]
  have hlo : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ α ≤ b+b, coeff α (P t) = 0 := by
    filter_upwards [hjet] with t ht
    intro α hα
    obtain ⟨a,rfl⟩ := hbox α hα
    unfold P
    rw [coeff_sub,ht,sub_self]
  obtain ⟨c,han,hc0,hc⟩ := factor f q b hb P S hs ha hp hlo
  let g : Base n → ℂ := fun z => eval z.2 (jetPoly f β A σc (v z.1))
  have hd (i) : grad f q i 0 = 0 := by
    rw [grad_eq]; change eval 0 (pderiv i f) + (0 : ℂ) * _ = 0
    rw [hcrit,zero_mul,zero_add]
  obtain ⟨T,hT,hT0,hTd,hTx,hTt,he⟩ := correction f q g hd c han hc0 (by
    simpa only [P,map_sub,g] using hc)
  obtain ⟨R,hR,hR0,hl,hr,-⟩ := exists_analytic_localInverse_id hT hTd.fderiv
  rw [hT0] at hR hR0 hr
  have hRt : Tendsto R (𝓝 0) (𝓝 0) := by
    have h := hR.continuousAt.tendsto
    rwa [hR0] at h
  set γ : ℂ → (Fin μ → ℂ) := fun t => jetParam σc (v t)
  have hvc : ∀ a, AnalyticAt ℂ (fun t => v t a) 0 := analyticAt_pi_iff.1 hvan
  have hγan : AnalyticAt ℂ γ 0 := analyticAt_pi_iff.2 fun j =>
    Finset.univ.analyticAt_fun_sum fun a _ => (hvc a).mul analyticAt_const
  have hγ0 : γ 0 = 0 := by funext j; simp [γ, jetParam, hv0]
  set Φ : ℂ → (Fin n → ℂ) → (Fin n → ℂ) := fun t x i => eval x (jetMap A (v t) i)
  have hΦform : ∀ t x i, Φ t x i = x i + ∑ a, v t a * eval x (A a i) := fun t x i => by
    simp [Φ, jetMap]
  have hΦan : AnalyticAt ℂ (fun z : ℂ × (Fin n → ℂ) => Φ z.1 z.2) (0, 0) := by
    rw [analyticAt_pi_iff]
    intro i
    have e : (fun z : ℂ × (Fin n → ℂ) => Φ z.1 z.2 i) =
        fun z => z.2 i + ∑ a, v z.1 a * eval z.2 (A a i) := funext fun z => hΦform _ _ _
    rw [e]
    refine AnalyticAt.add ?_ ?_
    · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).analyticAt _).comp
        analyticAt_snd
    exact Finset.univ.analyticAt_fun_sum fun a _ =>
      (AnalyticAt.comp_of_eq (hvc a) analyticAt_fst rfl).mul
        ((analyticAt_eval (A a i) _).comp analyticAt_snd)
  have hΦ0 : ∀ᶠ x in 𝓝 (0 : Fin n → ℂ), Φ 0 x = x :=
    Eventually.of_forall fun x => by funext i; simp [hΦform, hv0]
  refine ⟨γ,fun t x => Φ (R (t,x)).1 (R (t,x)).2,hγan,hγ0,
    AnalyticAt.comp_of_eq hΦan hR hR0,?_,?_⟩
  · have ht : Tendsto (fun x : Fin n → ℂ => ((0 : ℂ),x)) (𝓝 0) (𝓝 0) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [ht.eventually hl,hTx,hΦ0] with x hx hx' hφ
    rw [hx'] at hx
    rw [hx]; exact hφ
  · filter_upwards [hr,hRt.eventually he] with z hz he'
    have ht := hTt (R z)
    rw [hz] at ht he'
    change eval z.2 (f + C z.1 * q) = miniversalDeformation f β (γ z.1) (Φ (R z).1 (R z).2)
    rw [ht,← he']
    unfold g
    rw [jetPoly,eval_bind₁_eq]
    rfl
end Yau.Joint
