import RequestProject.Yau.Sec3_Radical.LinearSystem
import RequestProject.Yau.Sec3_Radical.Hessian
import Mathlib.RingTheory.Localization.FractionRing

/-! The fraction-field argument of Theorem 3.6. The Hessian is padded by the
identity off Y, as in hessY. The added equations set the dummy variables to zero. -/
open MvPolynomial
noncomputable section
namespace Yau
variable {n : ℕ} {w : Fin n → ℕ} {d : ℕ} {f : Poly n}

/-- First-order expansion of `∂_a f` in the selected variables, using the Hessian matrix. -/
lemma Setup.pderiv_expand (H : Setup w d f) (Y : Finset (Fin n))
    (hY : ∀ i ∈ Y, d < 3 * w i) (x0 y : Fin n → ℂ) (hy : ∀ b, y b ≠ 0 → b ∈ Y)
    {a : Fin n} (ha : a ∈ Y) :
    eval (x0 + y) (pderiv a f) =
      eval x0 (pderiv a f) + ∑ c, ((hessY Y f).map (eval x0)) a c * y c := by
  rw [taylor1 _ x0 y (fun b c hb hc => by
    have := hY a ha; have := hY b (hy b hb); have := hY c (hy c hc)
    exact pderiv2_zero (pderiv_f_isWH H.hom a) b c (by omega) (H.pos b))]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : y c = 0
  · simp [hc]
  · simp [hessY, ha, hy c hc, mul_comm]

end Yau

namespace Yau.Block
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 500000
variable {n : ℕ} (Y : Finset (Fin n))

abbrev Light := {i : Fin n // i ∉ Y}
abbrev R := MvPolynomial (Light Y) ℂ
abbrev K := FractionRing (R Y)
abbrev B := MvPolynomial (Fin n) (R Y)

def splitVars : Poly n →+* B Y :=
  eval₂Hom (C.comp C) (fun i => if h : i ∈ Y then X i else C (X (⟨i,h⟩ : Light Y)))

def base : Poly n →+* R Y := (eval 0).comp (splitVars Y)

def atPair (u : Light Y → ℂ) (y : Fin n → ℂ) (i : Fin n) :=
  if h : i ∈ Y then y i else u ⟨i,h⟩

def test (u : Light Y → ℂ) (y : Fin n → ℂ) : B Y →+* ℂ :=
  (eval y).comp (MvPolynomial.map (eval u))

lemma test_split (p : Poly n) (u : Light Y → ℂ) (y : Fin n → ℂ) :
    test Y u y (splitVars Y p) = eval (atPair Y u y) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [test,splitVars]
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,hp]
    by_cases h : i ∈ Y <;> simp [test,splitVars,atPair,h]

lemma test_C (p : R Y) (u : Light Y → ℂ) (y : Fin n → ℂ) :
    test Y u y (C p) = eval u p := by simp [test]

lemma eval_base (p : Poly n) (u : Light Y → ℂ) :
    eval u (base Y p) = eval (atPair Y u 0) p := by
  rw [← test_split]
  change eval u (eval 0 (splitVars Y p)) = eval 0 (MvPolynomial.map (eval u) (splitVars Y p))
  simp only [MvPolynomial.eval_zero,constantCoeff_eq,coeff_map]

lemma tests {p q : B Y} (h : ∀ u y, test Y u y p = test Y u y q) : p = q := by
  apply MvPolynomial.ext
  intro m
  apply MvPolynomial.funext
  intro u
  have e : MvPolynomial.map (eval u) p = MvPolynomial.map (eval u) q :=
    MvPolynomial.funext (h u)
  rw [← coeff_map,← coeff_map,e]

lemma split_constant (p : Poly n) (hp : ∀ i ∈ Y, pderiv i p = 0) :
    splitVars Y p = C (base Y p) := by
  apply tests
  intro u y
  rw [test_split,test_C,eval_base]
  let v := atPair Y u y - atPair Y u 0
  have h := taylor0 p (atPair Y u 0) v (fun i hi => hp i (by
    by_contra he
    exact hi (by simp [v,atPair,he])))
  dsimp only [v] at h
  rw [add_comm,sub_add_cancel] at h
  exact h

lemma split_injective : Function.Injective (splitVars Y) := by
  intro p q e
  apply MvPolynomial.funext
  intro x
  have h := congrArg (test Y (fun i => x i.val) x) e
  rw [test_split,test_split] at h
  have hx : atPair Y (fun i => x i.val) x = x := by
    funext i
    by_cases hi : i ∈ Y <;> simp [atPair,hi]
  rw [hx] at h
  exact h

variable {w : Fin n → ℕ} {d : ℕ} {f : Poly n}

lemma det_base (H : Setup w d f) (hY : ∀ i ∈ Y, d < 3 * w i) :
    base Y (hessY Y f).det ≠ 0 := by
  have he : (hessY Y f).map (splitVars Y) =
      (hessY Y f).map ((C : R Y →+* B Y).comp (base Y)) := by
    ext i j : 1
    apply split_constant
    intro k hk
    by_cases h : i ∈ Y ∧ j ∈ Y
    · rw [hessY,if_pos h]
      exact pderiv3_zero H.hom k j i (by
        have := hY i h.1
        have := hY j h.2
        have := hY k hk
        omega) (H.pos k)
    · simp [hessY,h,apply_ite (pderiv k)]
  intro hz
  apply H.hessY_det_ne_zero Y hY
  apply split_injective Y
  rw [map_zero]
  exact (RingHom.map_det (splitVars Y) (hessY Y f)).trans ((congrArg Matrix.det he).trans
    ((RingHom.map_det ((C : R Y →+* B Y).comp (base Y)) (hessY Y f)).symm.trans
      (by simp [hz])))

lemma expand (H : Setup w d f) (hY : ∀ i ∈ Y, d < 3 * w i) (i : Fin n) (hi : i ∈ Y) :
    splitVars Y (pderiv i f) =
      (∑ j, C (base Y (hessY Y f i j)) * X j) + C (base Y (pderiv i f)) := by
  apply tests
  intro u y
  simp only [test_split,map_add,map_sum,map_mul,test_C,eval_base]
  let v := atPair Y u y - atPair Y u 0
  have hv (j) (hj : v j ≠ 0) : j ∈ Y := by
    by_contra h
    exact hj (by simp [v,atPair,h])
  have he := H.pderiv_expand Y hY (atPair Y u 0) v hv hi
  dsimp only [v] at he
  rw [add_comm,sub_add_cancel] at he
  rw [he,add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j ∈ Y
  · simp [atPair,hj,test]
  · have hij : i ≠ j := by rintro rfl; contradiction
    simp [hessY,hj,hij]

theorem radical_large (H : Setup w d f) (r : ℕ) (hr : d ≤ 3*r) (a : Poly n)
    (ha : a.IsWeightedHomogeneous w r) (hm : a ∈ (partialIdeal w f r).radical) : a = 0 := by
  classical
  let S := Finset.univ.filter (fun i => r < w i)
  have hs (i) : i ∈ S ↔ r < w i := by simp [S]
  have hw (i) (hi : i ∈ S) : d < 3 * w i := by have := (hs i).mp hi; omega
  let ι := algebraMap (R S) (K S)
  let φ : Poly n →+* MvPolynomial (Fin n) (K S) := (MvPolynomial.map ι).comp (splitVars S)
  let M := (hessY S f).map (ι.comp (base S))
  let L := fun i => if i ∈ S then ι (base S (pderiv i f)) else 0
  have hdet : M.det ≠ 0 := by
    rw [show M.det = (ι.comp (base S)) (hessY S f).det from
      (RingHom.map_det (ι.comp (base S)) (hessY S f)).symm]
    exact (map_ne_zero_iff ι (IsFractionRing.injective _ _)).mpr (det_base S H hw)
  have hle : partialIdeal w f r ≤ (LinearSystem.ideal M L).comap φ := by
    rw [partialIdeal,Ideal.span_le]
    rintro _ ⟨i,hi,rfl⟩
    change φ (pderiv i f) ∈ LinearSystem.ideal M L
    have e : φ (pderiv i f) = LinearSystem.equations M L i := by
      simp only [φ,RingHom.comp_apply,expand S H hw i ((hs i).mpr hi),map_add,map_sum,
        map_mul,map_C,map_X,LinearSystem.equations,M,L,Matrix.map_apply,if_pos ((hs i).mpr hi)]
    rw [e]
    exact Ideal.subset_span (Set.mem_range_self i)
  have he := split_constant S a (fun i hi => pderiv1_zero ha i ((hs i).mp hi))
  by_contra hn
  have hn' : ι (base S a) ≠ 0 := by
    apply (map_ne_zero_iff ι (IsFractionRing.injective _ _)).mpr
    intro h
    apply hn
    apply split_injective S
    rw [he,h,map_zero,map_zero]
  apply LinearSystem.constant_not_radical M L hdet hn'
  obtain ⟨m,h⟩ := hm
  have hm' : φ (a^m) ∈ LinearSystem.ideal M L := hle h
  refine ⟨m,?_⟩
  rw [map_pow,show φ a = C (ι (base S a)) by simp [φ,he]] at hm'
  exact hm'
end Yau.Block
