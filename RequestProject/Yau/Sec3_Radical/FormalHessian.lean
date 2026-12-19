import Mathlib.RingTheory.MvPowerSeries.LexOrder
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
open MvPowerSeries Finsupp Finset Filter Topology
noncomputable section
namespace Yau.Germ
variable {p q : ℕ}
abbrev PS (p : ℕ) := MvPowerSeries (Fin p) ℂ
/-- Formal partial derivative, without any convergence restriction. -/
def partialD (i : Fin p) (f : PS p) : PS p :=
  fun a => ((a i : ℂ) + 1) * coeff (a + single i 1) f
lemma coeff_partial (i : Fin p) (f : PS p) (a : Fin p →₀ ℕ) :
    coeff a (partialD i f) = ((a i : ℂ) + 1) * coeff (a + single i 1) f := rfl
lemma euler_coeff (i : Fin p) (f : PS p) (a : Fin p →₀ ℕ) :
    coeff a (X i * partialD i f) = (a i : ℂ) * coeff a f := by
  by_cases ha : a i = 0
  · rw [ha,Nat.cast_zero,zero_mul]
    apply (X_pow_dvd_iff (s := i) (n := 1)).mp (by simp) a (by omega)
  have h : single i 1 ≤ a := by
    intro j
    by_cases e : i = j
    · subst j; simp; omega
    simp [e]
  rw [coeff_mul, sum_eq_single_of_mem (single i 1,a - single i 1)
    (mem_antidiagonal.mpr (add_tsub_cancel_of_le h))]
  · rw [coeff_X,if_pos rfl,one_mul,coeff_partial,tsub_add_cancel_of_le h,
      Finsupp.tsub_apply,single_eq_same,Nat.cast_sub (by omega),Nat.cast_one,sub_add_cancel]
  · rintro ⟨u,v⟩ huv hne
    rw [coeff_X,if_neg,zero_mul]
    intro e
    change u = single i 1 at e
    subst u
    rw [mem_antidiagonal] at huv
    exact hne (by simp [← huv])
lemma partial_mul (i : Fin p) (f g : PS p) :
    partialD i (f*g) = partialD i f * g + f * partialD i g := by
  letI : IsDomain (PS p) := NoZeroDivisors.to_isDomain _
  have hx : (X i : PS p) ≠ 0 := by
    intro h
    have he := coeff_index_single_self_X (R := ℂ) i
    rw [h,map_zero] at he
    exact zero_ne_one he
  apply mul_left_cancel₀ hx
  rw [mul_add,← mul_assoc,mul_left_comm (X i) f]
  ext a
  rw [euler_coeff, map_add,coeff_mul,coeff_mul,coeff_mul,Finset.mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨u,v⟩ huv
  rw [mem_antidiagonal] at huv
  subst a
  rw [euler_coeff,euler_coeff,Finsupp.add_apply,Nat.cast_add]
  ring
def D (i : Fin p) : PS p →+ PS p where
  toFun := partialD i
  map_zero' := by ext; simp [coeff_partial]
  map_add' := by intros; ext; simp [coeff_partial,mul_add]

lemma lead_mul {f g : PS p} {a b : Fin p →₀ ℕ}
    (hf : toLex a ≤ lexOrder f) (hg : toLex b ≤ lexOrder g) :
    coeff (a+b) (f*g) = coeff a f * coeff b g := by
  rw [coeff_mul, Finset.sum_eq_single_of_mem ⟨a,b⟩ (by simp)]
  rintro ⟨u,v⟩ h h'
  simp only [Finset.mem_antidiagonal] at h
  rcases trichotomy_of_add_eq_add (congrArg toLex h) with e | e | e
  · exact False.elim (h' (by simp [e.1,e.2]))
  · rw [coeff_eq_zero_of_lt_lexOrder (d := u) ((WithTop.coe_lt_coe.mpr e).trans_le hf),zero_mul]
  · rw [coeff_eq_zero_of_lt_lexOrder (d := v) ((WithTop.coe_lt_coe.mpr e).trans_le hg),mul_zero]

def quad (H : Matrix (Fin q) (Fin q) (PS p)) (i : Fin p) (v : Fin q → ℂ) :=
  ∑ a, ∑ b, v a * coeff (single i 1) (H a b) * v b

theorem hessian (H : Matrix (Fin q) (Fin q) (PS p))
    (hs : ∀ a b, H a b = H b a)
    (hiso : ∀ᶠ v in 𝓝 (0 : Fin q → ℂ), (∀ i, quad H i v = 0) → v = 0) :
    H.det ≠ 0 := by
  classical
  letI : IsDomain (PS p) := NoZeroDivisors.to_isDomain _
  intro hdet
  obtain ⟨k, hk0, hk⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hkrow : ∀ a, ∑ b, H a b * k b = 0 := fun a => by
    have := congrFun hk a; simpa [Matrix.mulVec, dotProduct] using this
  have hid : ∀ j, ∑ a, ∑ b, k a * D j (H a b) * k b = 0 := by
    intro j
    have h1 : ∀ a, ∑ b, (D j (H a b) * k b + H a b * D j (k b)) = 0 := by
      intro a
      have := congrArg (D j) (hkrow a)
      rw [map_sum, map_zero] at this
      rw [← this]
      refine Finset.sum_congr rfl fun b _ => ?_
      exact (partial_mul j (H a b) (k b)).symm
    have h3 : ∑ a, k a * ∑ b, H a b * D j (k b) = 0 := by
      have : ∑ a, k a * ∑ b, H a b * D j (k b) =
          ∑ b, (∑ a, H b a * k a) * D j (k b) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
        rw [show H a b = H b a from hs a b]; ring
      rw [this]; exact Finset.sum_eq_zero fun b _ => by rw [hkrow b, zero_mul]
    have h2 : ∑ a, k a * ∑ b, (D j (H a b) * k b + H a b * D j (k b)) = 0 := by
      exact Finset.sum_eq_zero fun a _ => by rw [h1 a, mul_zero]
    simp_rw [Finset.mul_sum, mul_add, Finset.sum_add_distrib] at h2
    simp_rw [Finset.mul_sum] at h3
    rw [h3, add_zero] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hk0
  obtain ⟨l,_,hl⟩ := univ.exists_min_image (fun i => lexOrder (k i)) ⟨j,mem_univ _⟩
  have kl : k l ≠ 0 := by
    intro h
    have he := hl j (mem_univ _)
    rw [h,lexOrder_zero,top_le_iff,lexOrder_eq_top_iff_eq_zero] at he
    exact hj he
  obtain ⟨a,ha⟩ := exists_finsupp_eq_lexOrder_of_ne_zero kl
  have hlow (b : Fin q) : toLex a ≤ lexOrder (k b) := ha ▸ hl b (mem_univ _)
  let v := fun b => coeff a (k b)
  have hv (i : Fin p) : quad H i v = 0 := by
    have h := congrArg (coeff (a+a)) (hid i)
    simp only [map_sum,map_zero] at h
    rw [quad,← h]
    refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
    have h0 : toLex (0 : Fin p →₀ ℕ) ≤ lexOrder (D i (H b c)) := by
      apply le_lexOrder_iff.mpr
      intro d hd
      exact False.elim ((not_lt_of_ge (show toLex (0 : Fin p →₀ ℕ) ≤ toLex d from
        Finsupp.toLex_monotone (zero_le d))) (WithTop.coe_lt_coe.mp hd))
    have hb : toLex a ≤ lexOrder (k b * D i (H b c)) := by
      have he := (add_le_add (hlow b) h0).trans (le_lexOrder_mul _ _)
      simpa using he
    rw [lead_mul hb (hlow c)]
    have he := lead_mul (hlow b) h0
    rw [add_zero] at he
    rw [he]
    simp [D,v,coeff_partial]
  have ht : Tendsto (fun t : ℂ => t • v) (𝓝[≠] 0) (𝓝 0) := by
    have he : Tendsto (fun t : ℂ => t • v) (𝓝 0) (𝓝 ((0 : ℂ) • v)) :=
      tendsto_id.smul tendsto_const_nhds
    rw [zero_smul] at he
    exact he.mono_left nhdsWithin_le_nhds
  obtain ⟨t,ht0,htv⟩ := (eventually_mem_nhdsWithin.and (ht.eventually hiso)).exists
  have hz : t • v = 0 := by
    apply htv
    intro i
    rw [← mul_zero (t*t),← hv i,quad,quad]
    simp only [Finset.mul_sum,Pi.smul_apply,smul_eq_mul]
    exact sum_congr rfl fun b _ => sum_congr rfl fun c _ => by ring
  exact coeff_ne_zero_of_lexOrder ha.symm ((mul_eq_zero.mp
    (show t * coeff a (k l) = 0 from congrFun hz l)).resolve_left ht0)

/-- The restriction to z=0 of the gradient of the quadratic presentation
1/2 YᵀH(z)Y + L(z)ᵀY + c(z). -/
def sliceZ (H : Matrix (Fin q) (Fin q) (PS p)) (L : Fin q → PS p) (c : PS p)
    (i : Fin p) (v : Fin q → ℂ) :=
  quad H i v / 2 + (∑ b, coeff (single i 1) (L b) * v b) + coeff (single i 1) c
def sliceY (H : Matrix (Fin q) (Fin q) (PS p)) (L : Fin q → PS p)
    (i : Fin q) (v : Fin q → ℂ) :=
  (∑ b, coeff 0 (H i b) * v b) + coeff 0 (L i)

theorem quadratic_germ (H : Matrix (Fin q) (Fin q) (PS p))
    (L : Fin q → PS p) (c : PS p) (hs : ∀ a b, H a b = H b a)
    (hH : ∀ a b, coeff 0 (H a b) = 0)
    (hL : ∀ b, coeff 0 (L b) = 0)
    (hL' : ∀ i b, coeff (single i 1) (L b) = 0)
    (hc : ∀ i, coeff (single i 1) c = 0)
    (hi : ∀ᶠ v in 𝓝 (0 : Fin q → ℂ),
      (∀ i, sliceZ H L c i v = 0) → (∀ i, sliceY H L i v = 0) → v = 0) :
    H.det ≠ 0 ∧ ∀ k : Fin q → PS p, (∀ b, ∑ a, k a * H a b = 0) → k = 0 := by
  letI : IsDomain (PS p) := NoZeroDivisors.to_isDomain _
  have hd : H.det ≠ 0 := by
    apply hessian H hs
    filter_upwards [hi] with v hv h
    exact hv (fun i => by simp [sliceZ,h i,hL',hc]) (fun i => by simp [sliceY,hH,hL])
  refine ⟨hd,fun k hk => ?_⟩
  by_contra h
  apply hd
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨k,h,?_⟩
  funext b
  change ∑ a, H b a * k a = 0
  rw [← hk b]
  exact sum_congr rfl fun a _ => by rw [hs b a,mul_comm]
end Yau.Germ
