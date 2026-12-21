import RequestProject.Yau.Sec4_Proof.Orbit

/-! The polynomial exponential in Lemma 4.1. -/
open Polynomial
noncomputable section
namespace Yau.Orbit
set_option maxHeartbeats 1500000
variable {A : Type*} [CommRing A] [Algebra ℂ A] (D : Derivation ℂ A A)
    (hn : ∀ x, ∃ k : ℕ, (⇑D)^[k] x = 0)
include hn

def expPoly (x : A) : A[X] :=
  ∑ k ∈ Finset.range (hn x).choose,
    monomial k (algebraMap ℂ A (k.factorial : ℂ)⁻¹ * (⇑D)^[k] x)

lemma exp_coeff (x : A) (k : ℕ) :
    (expPoly D hn x).coeff k = algebraMap ℂ A (k.factorial : ℂ)⁻¹ * (⇑D)^[k] x := by
  rw [expPoly,finset_sum_coeff]
  by_cases hk : k < (hn x).choose
  · rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hk)]
    · simp
    · intro i _ h; simp [coeff_monomial,h]
  rw [Finset.sum_eq_zero (fun i hi => by
    have h := (Finset.mem_range.mp hi).trans_le (not_lt.mp hk)
    simp [coeff_monomial,h.ne])]
  rw [← Nat.sub_add_cancel (not_lt.mp hk),Function.iterate_add_apply,(hn x).choose_spec,
    Function.iterate_fixed (map_zero D),mul_zero]

def exponential : A →+* A[X] where
  toFun := expPoly D hn
  map_zero' := by ext k; simp [exp_coeff,Function.iterate_fixed (map_zero D)]
  map_one' := by
    ext k
    rw [exp_coeff]
    cases k with
    | zero => simp
    | succ k => simp [Polynomial.coeff_one,Function.iterate_succ_apply,Function.iterate_fixed (map_zero D)]
  map_add' x y := by
    ext k
    rw [coeff_add,exp_coeff,exp_coeff,exp_coeff,iterate_map_add,mul_add]
  map_mul' x y := by
    ext k
    rw [exp_coeff,coeff_mul,iterate_leibniz,Finset.mul_sum]
    refine Finset.sum_congr rfl fun ij hij => ?_
    rw [exp_coeff,exp_coeff]
    obtain ⟨i,j⟩ := ij
    rw [Finset.mem_antidiagonal] at hij
    subst hij
    have e := congrArg (algebraMap ℂ A) (choose_factorial_inv (i:=i) (j:=j))
    simp only [map_mul,map_natCast] at e
    linear_combination ((⇑D)^[i] x * (⇑D)^[j] y) * e

end Yau.Orbit
