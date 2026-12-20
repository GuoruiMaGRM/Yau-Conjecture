import RequestProject.Yau.Sec4_Proof.Nilradical
import Mathlib.Algebra.Polynomial.Taylor

/-! The additive group action of JDG lines 460–464. -/
open Polynomial
noncomputable section
namespace Yau.Orbit
variable {A : Type*} [CommRing A] [Algebra ℂ A] (D : Derivation ℂ A A)
    (hn : ∀ x, ∃ k : ℕ, (⇑D)^[k] x = 0)
include hn

lemma exp_scalar (c : ℂ) : expPoly D hn (algebraMap ℂ A c) = C (algebraMap ℂ A c) := by
  ext k
  rw [exp_coeff]
  cases k with
  | zero => simp
  | succ k =>
    simp [coeff_C,Function.iterate_succ_apply,Derivation.map_algebraMap,
      Function.iterate_fixed (map_zero D)]

def flow (t : ℂ) : A →ₐ[ℂ] A where
  toRingHom := (evalRingHom (algebraMap ℂ A t)).comp (exponential D hn)
  commutes' c := by
    change (expPoly D hn (algebraMap ℂ A c)).eval (algebraMap ℂ A t) = _
    rw [exp_scalar,eval_C]

lemma flow_apply (t : ℂ) (x : A) :
    flow D hn t x = (expPoly D hn x).eval (algebraMap ℂ A t) := rfl

lemma flow_zero (x : A) : flow D hn 0 x = x := by
  rw [flow_apply,map_zero,← coeff_zero_eq_eval_zero,exp_coeff]
  simp

lemma exp_hasse (x : A) (k : ℕ) :
    hasseDeriv k (expPoly D hn x) = C (algebraMap ℂ A (k.factorial : ℂ)⁻¹) *
      expPoly D hn ((⇑D)^[k] x) := by
  ext i
  rw [hasseDeriv_coeff,coeff_C_mul,exp_coeff,exp_coeff,Function.iterate_add_apply]
  have h := congrArg (algebraMap ℂ A) (choose_factorial_inv (i:=k) (j:=i))
  rw [Nat.add_comm k i, map_mul,map_mul,map_natCast] at h
  rw [← mul_assoc,h,mul_assoc]

lemma flow_translate (t : ℂ) (x : A) :
    (expPoly D hn x).map (flow D hn t).toRingHom =
      taylor (algebraMap ℂ A t) (expPoly D hn x) := by
  ext k
  rw [coeff_map,exp_coeff,taylor_coeff,exp_hasse,eval_mul,eval_C]
  change flow D hn t (_ * _) = _
  rw [map_mul,AlgHom.commutes,flow_apply]

theorem flow_add (s t : ℂ) (x : A) :
    flow D hn t (flow D hn s x) = flow D hn (s+t) x := by
  rw [flow_apply D hn s,flow_apply D hn (s+t),map_add]
  have h := eval_map_apply (p := expPoly D hn x) (flow D hn t).toRingHom (algebraMap ℂ A s)
  rw [flow_translate,taylor_eval] at h
  change (expPoly D hn x).eval (flow D hn t (algebraMap ℂ A s) + _) =
    flow D hn t _ at h
  rw [AlgHom.commutes] at h
  exact h.symm

def flowEquiv (t : ℂ) : A ≃ₐ[ℂ] A :=
  AlgEquiv.ofAlgHom (flow D hn t) (flow D hn (-t))
    (by ext x; change flow D hn t (flow D hn (-t) x) = x
        rw [flow_add,neg_add_cancel,flow_zero])
    (by ext x; change flow D hn (-t) (flow D hn t x) = x
        rw [flow_add,add_neg_cancel,flow_zero])
end Yau.Orbit
