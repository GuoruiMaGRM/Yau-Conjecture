import RequestProject.Yau.Sec4_Proof.Orbit

/-! The polynomial exponential, Vandermonde interpolation and descent in Lemma 4.1. -/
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

theorem preserves (x : A) (hx : x ∈ nilradical A) : D x ∈ nilradical A := by
  rw [mem_nilradical,nilpotent_iff_mem_prime]
  intro J hJ
  let φ := Ideal.Quotient.mk J
  let p := expPoly D hn x
  let N := p.natDegree + 2
  let f : Fin N → A ⧸ J := fun j => φ (algebraMap ℂ A j.val)
  let v : Fin N → A ⧸ J := fun i => φ (p.coeff i.val)
  have hf : Function.Injective f := by
    intro i j h
    apply Fin.ext
    have e : algebraMap ℂ (A ⧸ J) i.val = algebraMap ℂ (A ⧸ J) j.val := h
    exact Nat.cast_injective (R := ℂ) ((algebraMap ℂ (A ⧸ J)).injective e)
  have hv : v = 0 := by
    apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero hf
    intro j
    let t := algebraMap ℂ A j.val
    have hp' : IsNilpotent p := (mem_nilradical.mp hx).map (exponential D hn)
    have ht : φ (p.eval t) = 0 :=
      (show IsNilpotent (φ (p.eval t)) from (hp'.map (evalRingHom t)).map φ).eq_zero
    rw [eval_eq_sum_range' (show p.natDegree < N by unfold N; omega),
      ← Fin.sum_univ_eq_sum_range,map_sum] at ht
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ht
    rw [map_mul,map_pow,mul_comm]
  have h1 := congrFun hv (⟨1,by unfold N; omega⟩ : Fin N)
  change φ ((expPoly D hn x).coeff 1) = 0 at h1
  simpa [φ,exp_coeff,Ideal.Quotient.eq_zero_iff_mem] using h1

theorem descends :
    ∃ d : Derivation ℂ (A ⧸ nilradical A) (A ⧸ nilradical A),
      ∀ x, d (Ideal.Quotient.mk (nilradical A) x) = Ideal.Quotient.mk (nilradical A) (D x) := by
  let φ := Ideal.Quotient.mkₐ ℂ (nilradical A)
  have hs : Function.Surjective φ := Ideal.Quotient.mk_surjective
  have h (x : A) (hx : φ x = 0) : φ (D x) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (preserves D hn _ (Ideal.Quotient.eq_zero_iff_mem.mp hx))
  exact ⟨Derivation.liftOfSurjective hs h,Derivation.liftOfSurjective_apply hs h⟩
end Yau.Orbit
