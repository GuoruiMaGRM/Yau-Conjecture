import RequestProject.Yau.Sec3_Radical.LeadingDet
import RequestProject.Yau.Sec3_Radical.LowestOrder

/-!
# Nondegeneracy of the heavy-variable Hessian block: Lemma 3.1

Variables of weight greater than `d/3` occur at most quadratically.
The corresponding Hessian block has nonzero determinant. For simpler indexing,
the block is extended by the identity outside the selected variables.
-/

open MvPolynomial

noncomputable section

namespace Yau

variable {n : ℕ} {w : Fin n → ℕ} {d : ℕ} {f : Poly n}

/-- The Hessian block in the variables in `Y`, extended by the identity outside `Y`. -/
def hessY (Y : Finset (Fin n)) (f : Poly n) : Matrix (Fin n) (Fin n) (Poly n) :=
  fun a b => if a ∈ Y ∧ b ∈ Y then pderiv b (pderiv a f) else if a = b then 1 else 0

lemma hessY_symm (Y : Finset (Fin n)) (f : Poly n) (a b : Fin n) :
    hessY Y f a b = hessY Y f b a := by
  unfold hessY
  by_cases ha : a ∈ Y <;> by_cases hb : b ∈ Y <;> simp [ha, hb, pderiv_comm', eq_comm]

lemma pderiv1_zero {p : Poly n} {m : ℕ} (hp : p.IsWeightedHomogeneous w m) (c : Fin n)
    (h : m < w c) : pderiv c p = 0 :=
  pderiv_eq_zero_of_lt hp c h

lemma pderiv2_zero {p : Poly n} {m : ℕ} (hp : p.IsWeightedHomogeneous w m) (b c : Fin n)
    (h : m < w b + w c) (hb : 0 < w b) : pderiv b (pderiv c p) = 0 :=
  pderiv_eq_zero_of_lt (pderiv_isWH hp c).1 b (by omega)

lemma pderiv3_zero {p : Poly n} {m : ℕ} (hp : p.IsWeightedHomogeneous w m) (a b c : Fin n)
    (h : m < w a + w b + w c) (ha : 0 < w a) : pderiv a (pderiv b (pderiv c p)) = 0 :=
  pderiv_eq_zero_of_lt (pderiv_isWH (pderiv_isWH hp c).1 b).1 a (by omega)

open Finsupp

lemma first_coeff_eval (i : Fin n) (p : Poly n) :
    coeff (single i 1) p = eval 0 (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [coeff_C,eq_comm]
  | add a b ha hb => simp [ha,hb]
  | mul_X p j _ =>
    rw [coeff_mul_X',Derivation.leibniz,smul_eq_mul,smul_eq_mul,pderiv_X]
    by_cases e : j = i
    · subst j
      simp [← constantCoeff_eq,← eval_zero]
    · simp [e]

set_option maxHeartbeats 1200000 in
lemma Setup.hessY_det_ne_zero (H : Setup w d f) (Y : Finset (Fin n))
    (hY : ∀ i ∈ Y, d < 3 * w i) : (hessY Y f).det ≠ 0 := by
  classical
  intro hdet
  obtain ⟨k, hk0, hk⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  set Hm := hessY Y f with hHm
  have hkrow : ∀ a, ∑ b, Hm a b * k b = 0 := fun a => by
    have := congrFun hk a; simpa [Matrix.mulVec, dotProduct] using this
  have hkY : ∀ a, a ∉ Y → k a = 0 := by
    intro a ha; have := hkrow a; simpa [hHm, hessY, ha] using this
  let e : Fin Y.card ≃ Y := (Fintype.equivFinOfCardEq (Fintype.card_coe Y)).symm
  let a (i : Fin Y.card) : Fin n := (e i).val
  have ha (i) : a i ∈ Y := (e i).property
  have restrict {B : Type} [AddCommMonoid B] (g : Fin n → B)
      (hg : ∀ i, i ∉ Y → g i = 0) : ∑ i, g i = ∑ j, g (a j) := by
    rw [← Finset.sum_subset (Finset.subset_univ Y) (fun i _ hi => hg i hi)]
    exact (Finset.sum_attach Y g).symm.trans (e.sum_comp (fun i => g i.val)).symm
  let φ : Poly n →+* Germ.PS n := coeToMvPowerSeries.ringHom
  let A := Matrix.of fun i j => φ (Hm (a i) (a j))
  have hs (i j) : A i j = A j i := congrArg φ (hessY_symm Y f _ _)
  have h0 (i j) : MvPowerSeries.coeff 0 (A i j) = 0 := by
    simp only [A,Matrix.of_apply,φ,coeToMvPowerSeries.ringHom_apply,coeff_coe,
      hHm,hessY,ha,and_self,if_true,← constantCoeff_eq,← eval_zero]
    exact eval_zero_of_isWH_pos (pderiv_isWH (pderiv_f_isWH H.hom (a i)) (a j)).1
      (by have := H.big (a i); have := H.big (a j); omega)
  have iso (u : Fin Y.card → ℂ) (hu : ∀ i, Germ.quad A i u = 0) : u = 0 := by
    let v (j : Fin n) : ℂ := if h : j ∈ Y then u (e.symm ⟨j,h⟩) else 0
    have va (j) : v (a j) = u j := by simp [v,a]
    have vz (j) (hj : j ∉ Y) : v j = 0 := by simp [v,hj]
    have hvY (j) (hj : v j ≠ 0) : j ∈ Y := Classical.byContradiction fun hn => hj (vz j hn)
    suffices v = 0 from funext fun j => (va j).symm.trans (congrFun this (a j))
    apply H.common_zero
    intro i
    have hfi := pderiv_f_isWH H.hom i
    have hwpos := H.pos
    have hbig := H.big
    have key := taylor2 (pderiv i f) 0 v (fun a b c ha hb hc => by
      have := hY a (hvY a ha); have := hY b (hvY b hb); have := hY c (hvY c hc)
      exact pderiv3_zero hfi a b c (by omega) (hwpos a))
    rw [zero_add] at key
    rw [key]
    have e0 : eval 0 (pderiv i f) = 0 :=
      eval_zero_of_isWH_pos hfi (by have := hbig i; omega)
    have e1 : ∀ c, eval 0 (pderiv c (pderiv i f)) = 0 := fun c =>
      eval_zero_of_isWH_pos (pderiv_isWH hfi c).1 (by have := hbig i; have := hbig c; omega)
    have e2 : ∑ c, ∑ b, v c * v b * eval 0 (pderiv b (pderiv c (pderiv i f))) = 0 := by
      refine (restrict _ ?_).trans ?_
      · intro j hj; simp [vz j hj]
      rw [← hu i,Germ.quad]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine (restrict _ ?_).trans ?_
      · intro b hb; simp [vz b hb]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [va,A,Matrix.of_apply,φ,coeToMvPowerSeries.ringHom_apply,coeff_coe,
        hHm,hessY,ha,and_self,if_true,first_coeff_eval]
      rw [pderiv_comm' (a j) i,pderiv_comm' (a b) i]
      ring
    rw [e0, e2, Finset.sum_eq_zero (fun c _ => by rw [e1 c, mul_zero])]; ring
  have hd := (Germ.hessian_by_rank A hs h0 (Filter.Eventually.of_forall iso)).2
  letI : IsDomain (Germ.PS n) := NoZeroDivisors.to_isDomain _
  apply hd
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨fun i => φ (k (a i)), ?_, ?_⟩
  · intro hz
    apply hk0
    funext j
    by_cases hj : j ∈ Y
    · have h := congrFun hz (e.symm ⟨j,hj⟩)
      change φ (k (a (e.symm ⟨j,hj⟩))) = 0 at h
      apply MvPolynomial.coe_injective (Fin n) ℂ
      simpa [a,φ] using h
    exact hkY j hj
  · funext i
    have hr := hkrow (a i)
    rw [restrict (fun j => Hm (a i) j * k j) (fun j hj => by simp [hkY j hj])] at hr
    simpa only [Matrix.mulVec,dotProduct,A,Matrix.of_apply,map_sum,map_mul,map_zero,
      Pi.zero_apply] using congrArg φ hr

end Yau
