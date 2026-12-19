import RequestProject.Yau.Sec3_Radical.Hessian
import RequestProject.Yau.Sec3_Radical.LeadingDet
import RequestProject.Yau.Sec3_Radical.QuadraticGerm
import RequestProject.Yau.Versality.Jet
import RequestProject.Yau.Sec3_Radical.AnalyticFamily
set_option maxHeartbeats 1200000
open MvPolynomial Finsupp Filter Topology
noncomputable section
namespace Yau.Germ
variable {p q : ℕ} (H : Matrix (Fin q) (Fin q) (PS p)) (L : Fin q → PS p) (c : PS p)
local notation "cf" => MvPowerSeries.coeff

lemma block_deriv (hs : ∀ i j, H i j = H j i) (α : Fin p →₀ ℕ) (b : Fin q) :
    pderiv b (block H L c α) =
      (∑ j, C (cf α (H b j)) * X j) + C (cf α (L b)) := by
  classical
  simp only [block,map_add,pderiv_C,add_zero,map_sum,
    Derivation.leibniz,smul_eq_mul,pderiv_X,Pi.single_apply,
    mul_zero,add_zero,zero_add,Finset.sum_add_distrib]
  simp only [mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]
  simp_rw [show ∀ j, X j * C (cf α (H j b)) = C (cf α (H b j)) * X j from
    fun j => by rw [hs j b,mul_comm]]
  rw [Finset.sum_eq_single b (f := fun x => ∑ j, if x = b then X j * C (cf α (H x j)) else 0)
    (by intro x _ hx; simp [hx]) (by simp)]
  simp only [if_true]
  have he (j : Fin q) : X j * C (cf α (H b j)) = C (cf α (H b j)) * X j := mul_comm _ _
  simp_rw [he]
  rw [← two_mul,← mul_assoc,← map_ofNat (C : ℂ →+* Poly q),← map_mul,
    inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0),map_one,one_mul]

def cubicBlocks : Prop :=
  ∀ α, block H L c α ∈ (paramIdeal q) ^ (3 - α.degree)

lemma vanish_of_cubic (h : cubicBlocks H L c) :
    block H L c 0 = 0 := by
  have hdeg : (block H L c 0).totalDegree ≤ 2 := by
    apply (totalDegree_add _ _).trans
    refine max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) (by simp)
    · apply (totalDegree_mul _ _).trans
      rw [totalDegree_C,zero_add]
      apply totalDegree_finsetSum_le
      intro a _
      apply totalDegree_finsetSum_le
      intro b _
      exact (totalDegree_mul _ _).trans
        ((Nat.add_le_add (totalDegree_mul _ _) le_rfl).trans (by simp))
    · apply totalDegree_finsetSum_le
      intro a _
      exact (totalDegree_mul _ _).trans (by simp)
  have hm : block H L c 0 ∈ (idealOfVars (Fin q) ℂ)^3 := by
    simpa [paramIdeal,idealOfVars] using h 0
  rw [mem_pow_idealOfVars_iff'] at hm
  ext d
  rw [coeff_zero]
  by_contra hn
  have hd : d.degree ≤ 2 := (le_totalDegree (MvPolynomial.mem_support_iff.mpr hn)).trans hdeg
  exact hn (hm d (by omega))

lemma cubic_jets (hs : ∀ a b, H a b = H b a) (h : cubicBlocks H L c) :
    (∀ a b, cf 0 (H a b) = 0) ∧ (∀ b, cf 0 (L b) = 0) ∧
    (∀ i b, cf (single i 1) (L b) = 0) ∧ (∀ i, cf (single i 1) c = 0) := by
  have h0 := vanish_of_cubic H L c h
  have he (b : Fin q) := block_deriv H L c hs 0 b
  simp only [h0,map_zero] at he
  have hi (i : Fin p) : block H L c (single i 1) ∈ paramIdeal q ^ 2 := by
    simpa using h (single i 1)
  refine ⟨fun a b => ?_,fun b => ?_,fun i b => ?_,fun i => ?_⟩
  · have he' := congrArg (pderiv b) (he a)
    simp [map_sum,pderiv_X,Pi.single_apply] at he'
    simpa using congrArg (eval 0) he'.symm
  · simpa using congrArg (eval 0) (he b).symm
  · simpa [block_deriv H L c hs] using eval_zero_pderiv_of_mem_sq (hi i) b
  · have hx := eval_zero_of_mem_paramIdeal
      ((Ideal.pow_le_self (by decide : 2 ≠ 0)) (hi i))
    simpa [block] using hx

lemma first_taylor {g : Space p → ℂ} (hg : AnalyticAt ℂ g 0) (i : Fin p) :
    cf (single i 1) (taylorAt g 0).val = partialFun i g 0 := by
  have he : (taylorAt g 0).val = taylorSeries0 g := by simp [taylorAt]
  rw [he,coeff_taylorSeries0,degree_single,expansion,dif_pos hg,partialFun,
    hg.choose_spec.hasFDerivAt.fderiv]
  have hh := eval_homogPoly hg.choose 1 (Pi.single i 1)
  have hi : coeff (single i 1) (homogPoly hg.choose 1) =
      eval (Pi.single i 1) (homogPoly hg.choose 1) := by
    simp [homogPoly,coeff_sum,coeff_C_mul,coeff_X',Pi.single_apply,
      Finsupp.single_left_injective (one_ne_zero : (1 : ℕ) ≠ 0) |>.eq_iff,eq_comm]
  exact hi.trans hh

/-- The functions are written with the two groups of variables curried.
The coefficient of z^α is a polynomial of degree at most two in Y. -/
def represents (F : Space p → Space q → ℂ) : Prop :=
  ∀ᶠ y in 𝓝 (0 : Space q), AnalyticAt ℂ (fun z => F z y) 0 ∧
    ∀ α, cf α (taylorAt (fun z => F z y) 0).val = eval y (block H L c α)

def isolatedPair (F : Space p → Space q → ℂ) : Prop :=
  ∀ᶠ x in 𝓝 (0 : Space p × Space q),
    fderiv ℂ (fun z => F z x.2) x.1 = 0 → fderiv ℂ (F x.1) x.2 = 0 → x = 0

theorem lemma31 (F : Space p → Space q → ℂ)
    (hs : ∀ a b, H a b = H b a) (h : cubicBlocks H L c)
    (hr : represents H L c F) (hi : isolatedPair F) :
    (H.map linPart).det ≠ 0 ∧ H.det ≠ 0 ∧ ∀ k : Fin q → PS p,
      (∀ y : Fin q → PS p, (∑ a, k a * ((∑ b, H a b * y b) + L a)) =
        ∑ a, k a * L a) → k = 0 := by
  obtain ⟨hH,hL,hL',hc⟩ := cubic_jets H L c hs h
  have h0 := vanish_of_cubic H L c h
  have hz : F 0 =ᶠ[𝓝 (0 : Space q)] (fun _ => 0) := by
    filter_upwards [hr] with y hy
    have he := hy.2 0
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff,constant_taylor hy.1,h0,map_zero] at he
    exact he
  have ht : Tendsto (fun y : Space q => ((0 : Space p),y)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hquad : ∀ᶠ y in 𝓝 (0 : Space q), (∀ i, quad H i y = 0) → y = 0 := by
    filter_upwards [hr,ht.eventually hi,hz.fderiv (𝕜 := ℂ)] with y hy hyi hdy hq
    have hz' : fderiv ℂ (fun z => F z y) 0 = 0 := by
      apply (grad_zero _ _).mpr
      intro i
      rw [← first_taylor hy.1,hy.2]
      simp [block,hL',hc,quad] at hq ⊢
      exact hq i
    have hy' : fderiv ℂ (F 0) y = 0 := hdy.trans (by simp)
    exact congrArg Prod.snd (hyi hz' hy')
  obtain ⟨hl,hd⟩ := hessian_by_rank H hs hH hquad
  refine ⟨hl,hd,fun k hk => ?_⟩
  letI : IsDomain (PS p) := NoZeroDivisors.to_isDomain _
  by_contra hn
  apply hd
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨k,hn,?_⟩
  funext b
  have he := hk (Pi.single b 1)
  simp only [Pi.single_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,
    if_true,mul_add,Finset.sum_add_distrib] at he
  change ∑ a, H b a * k a = 0
  rw [← add_right_cancel (he.trans (zero_add _).symm)]
  exact Finset.sum_congr rfl fun a _ => by rw [hs b a,mul_comm]
end Yau.Germ

namespace Yau.Germ
variable {p q : ℕ}

/-- Coefficients in z, with polynomial dependence on Y. -/
abbrev Blocks (p q : ℕ) := (Fin p →₀ ℕ) → Poly q

def extractedH (B : Blocks p q) : Matrix (Fin q) (Fin q) (PS p) :=
  Matrix.of fun i j α => eval 0 (pderiv j (pderiv i (B α)))
def extractedL (B : Blocks p q) (i : Fin q) : PS p :=
  fun α => eval 0 (pderiv i (B α))
def extractedC (B : Blocks p q) : PS p :=
  fun α => eval 0 (B α)

lemma third_vanish (P : Poly q) (hd : P.totalDegree ≤ 2) (a b c : Fin q) :
    pderiv a (pderiv b (pderiv c P)) = 0 := by
  rw [← sum_homogeneousComponent P,map_sum,map_sum,map_sum]
  apply Finset.sum_eq_zero
  intro m hm
  have hm' := Finset.mem_range.mp hm
  have hh : (homogeneousComponent m P).IsWeightedHomogeneous (1 : Fin q → ℕ) m :=
    homogeneousComponent_isHomogeneous m P
  exact pderiv3_zero hh a b c (by simp; omega) (by simp)

lemma extract_block (B : Blocks p q) (hd : ∀ α, (B α).totalDegree ≤ 2)
    (α : Fin p →₀ ℕ) :
    block (extractedH B) (extractedL B) (extractedC B) α = B α := by
  apply MvPolynomial.funext
  intro y
  have h := taylor2 (B α) 0 y (fun a b c _ _ _ => third_vanish _ (hd α) a b c)
  rw [zero_add] at h
  simp only [block,map_add,map_mul,map_sum,eval_C,eval_X,MvPowerSeries.coeff_apply,
    extractedH,Matrix.of_apply,extractedL,extractedC]
  conv => rhs; rw [h]
  simp_rw [show ∀ i j, y i * eval 0 (pderiv j (pderiv i (B α))) * y j =
      y i * y j * eval 0 (pderiv j (pderiv i (B α))) from fun i j => by ring]
  simp_rw [show ∀ i, eval 0 (pderiv i (B α)) * y i = y i * eval 0 (pderiv i (B α)) from fun _ => mul_comm _ _]
  ring

/-- The Y-gradient evaluated coefficientwise in z. -/
def blockGradient (B : Blocks p q) (i : Fin q) (y : Fin q → ℂ) : PS p :=
  fun α => eval y (pderiv i (B α))

theorem lemma31_of_degree (B : Blocks p q) (F : Space p → Space q → ℂ)
    (hd : ∀ α, (B α).totalDegree ≤ 2)
    (hc : ∀ α, B α ∈ (paramIdeal q) ^ (3 - α.degree))
    (hr : ∀ᶠ y in 𝓝 (0 : Space q), AnalyticAt ℂ (fun z => F z y) 0 ∧
      ∀ α, MvPowerSeries.coeff α (taylorAt (fun z => F z y) 0).val = eval y (B α))
    (hi : isolatedPair F) :
    ((extractedH B).map linPart).det ≠ 0 ∧ (extractedH B).det ≠ 0 ∧
      ∀ k : Fin q → PS p, (∀ y : Fin q → ℂ,
        ∑ i, k i * blockGradient B i y = ∑ i, k i * blockGradient B i 0) → k = 0 := by
  have hs (i j) : extractedH B i j = extractedH B j i := by
    funext α
    simp only [extractedH,Matrix.of_apply,pderiv_comm' j i]
  obtain ⟨hl,hdet,_⟩ := lemma31 (extractedH B) (extractedL B) (extractedC B) F hs
    (fun α => by rw [extract_block B hd]; exact hc α)
    (by simpa only [represents,extract_block B hd] using hr) hi
  refine ⟨hl,hdet,fun k hk => ?_⟩
  have hdif (i j : Fin q) :
      blockGradient B i (Pi.single j 1) - blockGradient B i 0 = extractedH B i j := by
    ext α
    rw [map_sub, MvPowerSeries.coeff_apply, MvPowerSeries.coeff_apply]
    change eval (Pi.single j 1) (pderiv i (B α)) - eval 0 (pderiv i (B α)) = _
    rw [← extract_block B hd α,block_deriv _ _ _ hs]
    simp [Pi.single_apply]
  letI : IsDomain (PS p) := NoZeroDivisors.to_isDomain _
  by_contra hn
  apply hdet
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨k,hn,?_⟩
  funext j
  change ∑ i, extractedH B j i * k i = 0
  simp_rw [hs j,← hdif,mul_comm _ (k _),mul_sub,Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (hk _)
end Yau.Germ
