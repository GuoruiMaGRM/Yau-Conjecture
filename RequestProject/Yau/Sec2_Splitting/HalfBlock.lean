import RequestProject.Yau.Sec2_Splitting.Steps
import RequestProject.Yau.Sec3_Radical.Hessian

/-! Simultaneous completion of the square in the half-weight block, Lemma 2.1. -/
open MvPolynomial
noncomputable section
namespace Yau.Half
variable {n : ℕ} {w : Fin n → ℕ} {d : ℕ} {f : Poly n}
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 300000

def indices (w : Fin n → ℕ) (d : ℕ) := Finset.univ.filter fun i => 2*w i = d

@[simp] lemma mem (i : Fin n) : i ∈ indices w d ↔ 2*w i = d := by simp [indices]

structure Data (w : Fin n → ℕ) (d : ℕ) (f : Poly n) : Prop where
  pos : ∀ i, 0 < w i
  wt : f.IsWeightedHomogeneous w d
  bound : ∀ i, 2*w i ≤ d
  iso : IsIsolatedSingularity f
  proper : jacobianIdeal f ≠ ⊤

variable (w d f)
def B := (hessY (indices w d) f).map (eval 0)
def U (i : Fin n) : Poly n := if i ∈ indices w d then X i else 0
def G (i : Fin n) : Poly n := if i ∈ indices w d then pderiv i f else 0
def T (i : Fin n) : Poly n := ∑ k, C ((B w d f)⁻¹ i k) * G w d f k
def K (i : Fin n) : Poly n := T w d f i - U w d i
def A (i : Fin n) : Poly n := ∑ j, C (B w d f i j) * K w d f j
variable {w d f}

lemma symm (i j : Fin n) : B w d f i j = B w d f j i := by
  simp only [B,Matrix.map_apply,hessY_symm _ _ i j]

lemma outside {i : Fin n} (hi : i ∉ indices w d) (j : Fin n) :
    B w d f i j = if i = j then 1 else 0 := by
  simp only [B,Matrix.map_apply,hessY,hi,false_and,if_false]
  split <;> simp

lemma inside {i j : Fin n} (hi : i ∈ indices w d) (hj : j ∈ indices w d) :
    B w d f i j = eval 0 (pderiv j (pderiv i f)) := by
  simp only [B,Matrix.map_apply,hessY,hi,hj,and_self,if_true]

variable (h : Data w d f)
include h

/-- A kernel vector would give a whole line of critical points. -/
theorem det_ne : (B w d f).det ≠ 0 := by
  intro he
  obtain ⟨v,hv,hB⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
  have hs (i) (hi : v i ≠ 0) : i ∈ indices w d := by
    by_contra hn
    apply hi
    have H := congrFun hB i
    simpa only [Matrix.mulVec,dotProduct,outside hn,ite_mul,one_mul,zero_mul,
      Finset.sum_ite_eq,Finset.mem_univ,if_true,Pi.zero_apply] using H
  apply hv
  apply common_zero_eq_zero h.pos h.wt h.iso
  intro i
  have ht := taylor1 (pderiv i f) 0 v (fun j k hj hk => by
    apply pderiv3_zero h.wt j k i _ (h.pos j)
    have := (mem j).mp (hs j hj)
    have := (mem k).mp (hs k hk)
    have := h.pos i
    omega)
  rw [zero_add,eval_zero_pderiv h.pos h.wt h.proper,zero_add] at ht
  rw [ht]
  by_cases hi : i ∈ indices w d
  · refine Eq.trans ?_ (congrFun hB i)
    change _ = ∑ j, B w d f i j * v j
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : v j = 0
    · simp [hj]
    rw [inside hi (hs j hj),mul_comm]
  · refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : v j = 0
    · rw [hj,zero_mul]
    have hw := (mem j).mp (hs j hj)
    have hi' := mt (mem i).mpr hi
    have hu := h.bound i
    rw [eval_zero_of_isWH_pos (pderiv_isWH (pderiv_isWH h.wt i).1 j).1 (by omega),mul_zero]

lemma recover (i : Fin n) :
    ∑ j, C (B w d f i j) * T w d f j = G w d f i := by
  have he (k) : ∑ j, B w d f i j * (B w d f)⁻¹ j k = if i = k then 1 else 0 := by
    rw [← Matrix.mul_apply,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (det_ne h)),
      Matrix.one_apply]
  simp only [T,Finset.mul_sum,← mul_assoc,← map_mul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul,← map_sum,he]
  simp [apply_ite C,ite_mul]

lemma off {i : Fin n} (hi : i ∉ indices w d) : T w d f i = 0 := by
  have he := recover h i
  simp only [outside hi,apply_ite C,map_zero,map_one,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,if_true,G,hi,if_false] at he
  exact he

lemma dG {j : Fin n} (hj : j ∈ indices w d) (i : Fin n) :
    pderiv j (G w d f i) = C (B w d f i j) := by
  by_cases hi : i ∈ indices w d
  · rw [G,if_pos hi,inside hi hj]
    have ht := (pderiv_isWH (pderiv_isWH h.wt i).1 j).1
    have := (mem i).mp hi
    have := (mem j).mp hj
    rw [show d - w i - w j = 0 by omega] at ht
    exact eq_C_of_isWH_zero h.pos ht
  have hij : i ≠ j := by rintro rfl; exact hi hj
  rw [G,if_neg hi,map_zero,outside hi,if_neg hij,map_zero]

lemma dT {j : Fin n} (hj : j ∈ indices w d) (i : Fin n) :
    pderiv j (T w d f i) = if i = j then 1 else 0 := by
  simp only [T,map_sum,pderiv_C_mul,dG h hj,← map_mul]
  rw [← map_sum,← Matrix.mul_apply,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (det_ne h)),
    Matrix.one_apply]
  split <;> simp

lemma dK {j : Fin n} (hj : j ∈ indices w d) (i : Fin n) :
    pderiv j (K w d f i) = 0 := by
  rw [K,map_sub,dT h hj,U]
  by_cases hi : i = j
  · subst i; simp only [hj,if_true,pderiv_X_self,sub_self]
  rw [if_neg hi]
  split
  · rw [pderiv_X_of_ne (Ne.symm hi),sub_self]
  · rw [map_zero,sub_self]

lemma homogeneous {i : Fin n} (hi : i ∈ indices w d) :
    (T w d f i).IsWeightedHomogeneous w (w i) := by
  refine IsWeightedHomogeneous.sum _ _ _ fun j _ => isWH_C_mul ?_ _
  unfold G
  split
  next hj =>
    have := (mem i).mp hi
    have := (mem j).mp hj
    rw [show w i = d - w j by omega]
    exact (pderiv_isWH h.wt j).1
  simp [isWeightedHomogeneous_zero]

omit h in
lemma fixed (ρ : Poly n →ₐ[ℂ] Poly n) (hr : ∀ j ∉ indices w d, ρ (X j) = X j)
    (P : Poly n) (hp : ∀ j ∈ indices w d, pderiv j P = 0) : ρ P = P := by
  apply MvPolynomial.funext
  intro x
  let y := fun i => eval x (ρ (X i))
  have he : (aeval x).comp ρ = aeval y := by
    apply algHom_ext; intro i
    simp [y]
  have hx : eval x (ρ P) = eval y P := by
    simpa [coe_aeval_eq_eval] using DFunLike.congr_fun he P
  rw [hx]
  conv_lhs => rw [show y = x + (y-x) by abel]
  exact taylor0 P x (y-x) (fun i hi => hp i (by
    by_contra hn
    exact hi (by simp [y,hr i hn])))

lemma offK {i : Fin n} (hi : i ∉ indices w d) : K w d f i = 0 := by
  rw [K,off h hi,U,if_neg hi,sub_zero]

lemma wtK (i : Fin n) : (K w d f i).IsWeightedHomogeneous w (w i) := by
  by_cases hi : i ∈ indices w d
  · rw [K,U,if_pos hi]; exact isWH_sub (homogeneous h hi) (isWeightedHomogeneous_X _ _ _)
  rw [offK h hi]; simp [isWeightedHomogeneous_zero]

/-- Simultaneous translation in the half-weight variables. -/
theorem automorphism : ∃ E : Poly n ≃ₐ[ℂ] Poly n, (∀ i, E (X i) = X i + K w d f i) ∧
    (∀ i, (E (X i)).IsWeightedHomogeneous w (w i)) ∧
    (∀ i, (E.symm (X i)).IsWeightedHomogeneous w (w i)) := by
  let R : Poly n →ₐ[ℂ] Poly n := aeval fun i => X i + K w d f i
  let S : Poly n →ₐ[ℂ] Poly n := aeval fun i => X i - K w d f i
  have hr (i) : R (X i) = X i + K w d f i := aeval_X _ _
  have hs (i) : S (X i) = X i - K w d f i := aeval_X _ _
  have hrk (i) := fixed (w := w) (d := d) R (fun j hj => by rw [hr,offK h hj,add_zero])
    (K w d f i) (fun _ hj => dK h hj i)
  have hsk (i) := fixed (w := w) (d := d) S (fun j hj => by rw [hs,offK h hj,sub_zero])
    (K w d f i) (fun _ hj => dK h hj i)
  have he : R.comp S = AlgHom.id ℂ (Poly n) := by
    apply algHom_ext; intro i
    rw [AlgHom.comp_apply,hs,map_sub,hr,hrk,add_sub_cancel_right]; rfl
  have he' : S.comp R = AlgHom.id ℂ (Poly n) := by
    apply algHom_ext; intro i
    rw [AlgHom.comp_apply,hr,map_add,hs,hsk,sub_add_cancel]; rfl
  refine ⟨AlgEquiv.ofAlgHom R S he he',hr,fun i => ?_,fun i => ?_⟩
  · change (R (X i)).IsWeightedHomogeneous w (w i)
    rw [hr]; exact (isWeightedHomogeneous_X _ _ _).add (wtK h i)
  · change (S (X i)).IsWeightedHomogeneous w (w i)
    rw [hs]; exact isWH_sub (isWeightedHomogeneous_X _ _ _) (wtK h i)

omit h in
def rest (w : Fin n → ℕ) (d : ℕ) (f : Poly n) :=
  f - C (2:ℂ)⁻¹ * ∑ i, T w d f i * G w d f i

lemma drest {j : Fin n} (hj : j ∈ indices w d) :
    pderiv j (rest w d f) = 0 := by
  have hm : ∑ i, T w d f i * C (B w d f i j) = G w d f j := by
    conv_rhs => rw [← recover h j]
    exact Finset.sum_congr rfl fun i _ => by rw [symm i j,mul_comm]
  rw [rest,map_sub,pderiv_C_mul,map_sum]
  simp only [Derivation.leibniz,smul_eq_mul,dG h hj,dT h hj,Finset.sum_add_distrib,hm,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [G,if_pos hj,← two_mul,← mul_assoc,← map_ofNat (C : ℂ →+* Poly n),← map_mul,
    inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0),map_one,one_mul,sub_self]

lemma dA {j : Fin n} (hj : j ∈ indices w d) (i : Fin n) :
    pderiv j (A w d f i) = 0 := by
  simp only [A,map_sum,pderiv_C_mul,dK h hj,mul_zero,Finset.sum_const_zero]

/-- The constant part b is recovered from the completed square remainder. -/
theorem complete :
    ∃ b : Poly n, (∀ j ∈ indices w d, pderiv j b = 0) ∧
    f = C (2:ℂ)⁻¹ * (∑ i, ∑ j, U w d i * C (B w d f i j) * U w d j) +
      (∑ i, U w d i * A w d f i) + b ∧
    rest w d f = b - C (2:ℂ)⁻¹ * ∑ i, A w d f i * K w d f i := by
  let u := U w d
  let k := K w d f
  let a := A w d f
  let M := fun i j => (C : ℂ →+* Poly n) (B w d f i j)
  let L := fun i => ∑ j, M i j * u j
  let c : Poly n := C (2:ℂ)⁻¹
  have hc : c * 2 = 1 := by
    unfold c; rw [← map_ofNat (C : ℂ →+* Poly n),← map_mul,inv_mul_cancel₀ (by norm_num),map_one]
  have ht (i) : T w d f i = u i + k i := by simp [u,k,K]
  have hg (i) : G w d f i = L i + a i := by
    rw [← recover h i]
    simp only [ht,L,M,a,A,k,mul_add,Finset.sum_add_distrib]
  have he : ∑ i, k i * L i = ∑ i, u i * a i := by
    simp only [L,a,A,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      unfold M; rw [symm j i]; ring
  refine ⟨rest w d f + c * ∑ i, a i * k i,fun j hj => ?_,?_,by rw [add_sub_cancel_right]⟩
  · simp only [map_add,drest h hj,c,pderiv_C,map_sum,Derivation.leibniz,
      a,k,dA h hj,dK h hj,smul_zero,add_zero,Finset.sum_const_zero]
  have hm : (∑ i, ∑ j, u i * M i j * u j) = ∑ i, u i * L i := by
    simp only [L,Finset.mul_sum,mul_assoc]
  have hs : rest w d f = f - c * ((∑ i, u i * L i) + (∑ i, u i * a i) +
      ((∑ i, u i * a i) + ∑ i, a i * k i)) := by
    simp only [rest,ht,hg,add_mul,mul_add,Finset.sum_add_distrib,he,
      show ∀ i, k i * a i = a i * k i from fun _ => mul_comm _ _]
    rfl
  change f = c * (∑ i, ∑ j, u i * M i j * u j) + (∑ i, u i * a i) +
    (rest w d f + c * ∑ i, a i * k i)
  rw [hm,hs]
  linear_combination (∑ i, u i * a i) * hc

omit h in
lemma T_mem (i : Fin n) : T w d f i ∈ jacobianIdeal f := by
  refine Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ ?_
  unfold G
  split
  · exact pderiv_mem_jac _
  exact zero_mem _

/-- Delete the entire block by evaluating u at -H⁻¹a. The section keeps
the smaller-weight variables and the kernel lies in the gradient ideal. -/
theorem removal {m : ℕ} (e : Fin m ≃ {i : Fin n // i ∉ indices w d}) :
    ∃ g : Poly m, g.IsWeightedHomogeneous (fun i => w (e i)) d ∧
      IsIsolatedSingularity g ∧ GradedLink w f (fun i => w (e i)) g ∧
      (NoNegDer (fun i => w (e i)) g → NoNegDer w f) := by
  classical
  let v := fun i => w (e i)
  let s : Poly m →ₐ[ℂ] Poly n := rename (fun i => (e i).val)
  let π : Poly n →ₐ[ℂ] Poly m := aeval fun i => if hi : i ∉ indices w d
    then X (e.symm ⟨i,hi⟩) else 0
  let φ := fun i => π (X i - K w d f i)
  let ψ : Poly n →ₐ[ℂ] Poly m := aeval φ
  have hπ (i) : π (X i) = if hi : i ∉ indices w d then X (e.symm ⟨i,hi⟩) else 0 :=
    aeval_X _ _
  have hπw (i) : (π (X i)).IsWeightedHomogeneous v (w i) := by
    rw [hπ]
    split
    next hi =>
      simpa only [v,e.apply_symm_apply] using isWeightedHomogeneous_X ℂ v (e.symm ⟨i,hi⟩)
    simp [isWeightedHomogeneous_zero]
  have hφ (i) : (φ i).IsWeightedHomogeneous v (w i) :=
    algHom_isWH π hπw (isWH_sub (isWeightedHomogeneous_X _ _ _) (wtK h i))
  have hψ (i) : ψ (X i) = φ i := aeval_X _ _
  have hs (i) : s (X i) = X (e i).val := rename_X _ _
  have hsmall (i) : φ (e i).val = X i := by
    unfold φ
    rw [offK h (e i).property,sub_zero,hπ,dif_pos (e i).property]
    simp
  have hψs : ψ.comp s = AlgHom.id ℂ (Poly m) := by
    apply algHom_ext; intro i
    rw [AlgHom.comp_apply,hs,hψ,hsmall]; rfl
  have hinj : Function.Injective s := Function.LeftInverse.injective
    (show Function.LeftInverse ψ s from fun z => DFunLike.congr_fun hψs z)
  have hπ' (i) (hi : i ∉ indices w d) : (s.comp π) (X i) = X i := by
    rw [AlgHom.comp_apply,hπ,dif_pos hi,hs,e.apply_symm_apply]
  have hlarge (i) (hi : i ∈ indices w d) : s (φ i) = -K w d f i := by
    have hh := fixed (w := w) (d := d) _ hπ' (K w d f i) (fun _ hj => dK h hj i)
    rw [AlgHom.comp_apply] at hh
    unfold φ
    rw [map_sub,hπ,dif_neg (not_not.mpr hi),map_sub,map_zero,zero_sub,hh]
  have hρ (i) (hi : i ∉ indices w d) : (s.comp ψ) (X i) = X i := by
    rw [AlgHom.comp_apply,hψ]
    unfold φ
    rw [offK h hi,sub_zero]; exact hπ' i hi
  have hzero (i) : ψ (T w d f i) = 0 := by
    by_cases hi : i ∈ indices w d
    · apply hinj
      have hh := fixed (w := w) (d := d) _ hρ (K w d f i) (fun _ hj => dK h hj i)
      rw [AlgHom.comp_apply] at hh
      rw [show T w d f i = X i + K w d f i by rw [K,U,if_pos hi]; ring,
        map_add,hψ,map_add,hlarge i hi,hh,neg_add_cancel,map_zero]
    rw [off h hi,map_zero]
  have hder (i) (hi : i ∈ indices w d) : ψ (pderiv i f) = 0 := by
    have he := recover h i
    rw [G,if_pos hi] at he
    rw [← he]; simp only [map_sum,map_mul,hzero,mul_zero,Finset.sum_const_zero]
  let J := jacobianIdeal f
  let r := Ideal.Quotient.mkₐ ℂ J
  have hker (P : Poly n) : P - s (ψ P) ∈ J := by
    have he : r = r.comp (s.comp ψ) := by
      apply algHom_ext; intro i
      rw [AlgHom.comp_apply]
      by_cases hi : i ∈ indices w d
      · rw [AlgHom.comp_apply,hψ,hlarge i hi]
        apply Ideal.Quotient.eq.mpr
        rw [K,U,if_pos hi,show X i - -(T w d f i - X i) = T w d f i by ring]
        exact T_mem (w := w) (d := d) i
      rw [hρ i hi]
    exact Ideal.Quotient.eq.mp (show r P = r (s (ψ P)) from DFunLike.congr_fun he P)
  let g := ψ f
  have hg (j) : pderiv j g = ψ (pderiv (e j).val f) := by
    change pderiv j (aeval φ f) = _
    rw [pderiv_aeval,Finset.sum_eq_single (e j).val]
    · rw [hsmall,pderiv_X_self,mul_one]
    · intro i _ hi
      by_cases ht : i ∈ indices w d
      · exact mul_eq_zero_of_left (hder i ht) _
      obtain ⟨k,hk⟩ := e.surjective ⟨i,ht⟩
      have hk' := congrArg Subtype.val hk
      have hne : j ≠ k := by rintro rfl; exact hi hk'.symm
      change (e k).val = i at hk'
      rw [← hk',hsmall,pderiv_X_of_ne hne,mul_zero]
    · simp
  have hin (j) : s (pderiv j g) ∈ J := by
    rw [hg]
    exact (J.sub_mem_iff_right (pderiv_mem_jac _)).mp (hker _)
  have hout (i) : ψ (pderiv i f) ∈ jacobianIdeal g := by
    by_cases hi : i ∈ indices w d
    · rw [hder i hi]; exact zero_mem _
    obtain ⟨k,hk⟩ := e.surjective ⟨i,hi⟩
    have hk' : (e k).val = i := congrArg Subtype.val hk
    rw [← hk',← hg k]; exact pderiv_mem_jac k
  have hr := removal_transfer (w := w) (w' := v) (f := f) (F := g) ψ s
    (fun P => DFunLike.congr_fun hψs P) (fun _ _ hp => aeval_isWH hφ hp)
    (fun _ _ hp => algHom_isWH s (fun j => by rw [hs]; exact isWeightedHomogeneous_X _ _ _) hp)
    hker hin hout
  exact ⟨g,aeval_isWH hφ h.wt,hr.1.mp h.iso,hr.2⟩

/-- The shift is exactly H⁻¹a on the selected coordinates. -/
theorem inverse_shift (i : Fin n) :
    K w d f i = ∑ j, C ((B w d f)⁻¹ i j) * A w d f j := by
  have he (k) : ∑ j, (B w d f)⁻¹ i j * B w d f j k = if i = k then 1 else 0 := by
    rw [← Matrix.mul_apply,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (det_ne h)),
      Matrix.one_apply]
  symm
  simp only [A,Finset.mul_sum,← mul_assoc,← map_mul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul,← map_sum,he]
  simp [apply_ite C,ite_mul]

/-- The linear coefficients in the half-weight variables have no terms of
order zero or one in the complementary variables. -/
theorem no_low_terms {i : Fin n} (hi : i ∈ indices w d) :
    (A w d f i).IsWeightedHomogeneous w (w i) ∧ eval 0 (A w d f i) = 0 ∧
      ∀ j, eval 0 (pderiv j (A w d f i)) = 0 := by
  have hw : (A w d f i).IsWeightedHomogeneous w (w i) := by
    refine IsWeightedHomogeneous.sum _ _ _ fun j _ => ?_
    by_cases hj : j ∈ indices w d
    · have := (mem i).mp hi
      have := (mem j).mp hj
      rw [show w i = w j by omega]
      exact isWH_C_mul (wtK h j) _
    rw [offK h hj,mul_zero]
    simp [isWeightedHomogeneous_zero]
  refine ⟨hw,eval_zero_of_isWH_pos hw (h.pos i),fun j => ?_⟩
  by_cases hj : j ∈ indices w d
  · rw [dA h hj i,map_zero]
  have := (mem i).mp hi
  have := mt (mem j).mpr hj
  have := h.bound j
  exact eval_zero_of_isWH_pos (pderiv_isWH hw j).1 (by omega)
end Yau.Half
