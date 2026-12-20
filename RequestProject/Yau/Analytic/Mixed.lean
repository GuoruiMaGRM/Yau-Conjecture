import RequestProject.Yau.Analytic.Division
import RequestProject.Yau.Analytic.LocalMilnor
import RequestProject.Yau.Basic.PolyCalculus

/-! Taylor blocks of polynomials in Y with convergent coefficients in z. -/
open MvPolynomial Filter Topology
noncomputable section
namespace Yau.Mixed
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 500000
variable {p q : ℕ}

abbrev RingXY (p q : ℕ) := MvPolynomial (Fin q) (ConvSeries p)
abbrev Index (p : ℕ) := Fin p →₀ ℕ

/-- The ideal of germs vanishing at the origin. -/
def origin (p q : ℕ) : Ideal (RingXY p q) :=
  RingHom.ker ((AnalyticDivision.residue p).comp constantCoeff)

def takeZ (a : Index p) : ConvSeries p →ₗ[ℂ] ℂ :=
  (MvPowerSeries.coeff a).comp (ConvSeries p).val.toLinearMap

lemma order (m : ℕ) (P : RingXY p q) (h : P ∈ origin p q ^ m) :
    ∀ (a : Index p) (b : Index q), a.degree + b.degree < m →
      takeZ a (coeff b P) = 0 := by
  classical
  induction m generalizing P with
  | zero => intro a b h; omega
  | succ m ih =>
    rw [pow_succ] at h
    refine Submodule.mul_induction_on h ?_ ?_
    · intro A hA B hB a b hd
      rw [coeff_mul,map_sum]
      refine Finset.sum_eq_zero fun ⟨i,j⟩ hij => ?_
      have hb : i+j = b := Finset.mem_antidiagonal.mp hij
      subst b
      change MvPowerSeries.coeff a ((coeff i A).val * (coeff j B).val) = 0
      rw [MvPowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun ⟨k,l⟩ hkl => ?_
      have ha : k+l = a := Finset.mem_antidiagonal.mp hkl
      subst a
      rw [map_add,map_add] at hd
      by_cases ht : k.degree + i.degree < m
      · exact mul_eq_zero_of_left (ih A hA k i ht) _
      have hl := (Finsupp.degree_eq_zero_iff _).mp (show l.degree = 0 by omega)
      have hj := (Finsupp.degree_eq_zero_iff _).mp (show j.degree = 0 by omega)
      subst l; subst j
      apply mul_eq_zero_of_right
      change MvPowerSeries.coeff 0 (coeff 0 B).val = 0
      rw [MvPowerSeries.coeff_zero_eq_constantCoeff,← constantCoeff_eq]
      exact hB
    · intro A B hA hB a b hd
      rw [coeff_add,map_add,hA a b hd,hB a b hd,add_zero]

def blocks (P : RingXY p q) (a : Index p) : Poly q :=
  ∑ b ∈ P.support, monomial b (takeZ a (coeff b P))

lemma blocks_coeff (P : RingXY p q) (a : Index p) (b : Index q) :
    coeff b (blocks P a) = takeZ a (coeff b P) := by
  classical
  rw [blocks,coeff_sum,Finset.sum_eq_single b]
  · simp
  · intro i _ hi
    simp [coeff_monomial,hi]
  · intro h
    simp [notMem_support_iff.mp h]

lemma degree (P : RingXY p q) (a : Index p) :
    (blocks P a).totalDegree ≤ P.totalDegree := by
  unfold totalDegree
  apply Finset.sup_mono
  intro b hb
  contrapose! hb
  rw [notMem_support_iff,blocks_coeff,notMem_support_iff.mp hb,map_zero]

lemma cubic (P : RingXY p q) (h : P ∈ origin p q ^ 3) (a : Index p) :
    blocks P a ∈ (idealOfVars (Fin q) ℂ) ^ (3 - a.degree) := by
  rw [mem_pow_idealOfVars_iff']
  intro b hb
  rw [blocks_coeff]
  exact order 3 P h a b (by omega)

def value (P : RingXY p q) (z : Fin p → ℂ) (y : Fin q → ℂ) :=
  ∑ b ∈ P.support, eval y (monomial b 1) * sumAt (coeff b P) 0 z

lemma taylor (P : RingXY p q) (y : Fin q → ℂ) :
    AnalyticAt ℂ (fun z => value P z y) 0 ∧ ∀ a : Index p,
      MvPowerSeries.coeff a (taylorAt (fun z => value P z y) 0).val = eval y (blocks P a) := by
  let u := fun b : Index q => eval y (monomial b 1)
  let g := fun b : Index q => sumAt (coeff b P) 0
  have ha (b) : AnalyticAt ℂ (fun z => u b * g b z) 0 :=
    analyticAt_const.mul (analyticAt_sumAt _ _)
  refine ⟨P.support.analyticAt_fun_sum (fun b _ => ha b),fun a => ?_⟩
  change takeZ a (taylorAt (fun z => ∑ b ∈ P.support, u b * g b z) 0) = _
  rw [taylorAt_sum _ (h := fun b z => u b * g b z) (fun b _ => ha b),map_sum,blocks,map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold g
  rw [taylorAt_smul (analyticAt_sumAt _ _),taylorAt_sumAt,map_smul,smul_eq_mul]
  rw [show monomial b (takeZ a (coeff b P)) = C (takeZ a (coeff b P)) * monomial b 1 by
    rw [C_mul_monomial,mul_one],map_mul,eval_C,mul_comm]
end Yau.Mixed

namespace Yau.Mixed
variable {p q : ℕ}

/-- Hessian over the convergent coefficient ring, evaluated at Y=0. -/
def hessian (P : RingXY p q) : Matrix (Fin q) (Fin q) (ConvSeries p) :=
  Matrix.of fun i j => constantCoeff (pderiv j (pderiv i P))

lemma hessian_coeff (P : RingXY p q) (i j : Fin q) (a : Index p) :
    takeZ a (hessian P i j) = eval 0 (pderiv j (pderiv i (blocks P a))) := by
  classical
  have hc (r : ConvSeries p) (m : ℕ) : takeZ a (r * ↑m) = takeZ a r * ↑m := by
    simpa only [nsmul_eq_mul,mul_comm] using map_nsmul (takeZ a) m r
  rw [hessian,Matrix.of_apply,blocks,eval_zero]
  conv_lhs => rw [P.as_sum]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [pderiv_monomial,constantCoeff_monomial]
  split <;> simp only [hc,map_zero]

lemma independent (P : RingXY p q) (hd : (hessian P).det ≠ 0) (k : Fin q → ConvSeries p)
    (hk : ∃ r : ConvSeries p, ∑ i, C (k i) * pderiv i P = C r) : k = 0 := by
  obtain ⟨r,hr⟩ := hk
  letI : IsDomain (ConvSeries p) := NoZeroDivisors.to_isDomain _
  by_contra hn
  apply hd
  rw [← Matrix.det_transpose]
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨k,hn,?_⟩
  funext j
  have he := congrArg (fun Q : RingXY p q => constantCoeff (pderiv j Q)) hr
  simp only [map_sum,pderiv_C_mul,map_mul,constantCoeff_C,pderiv_C,map_zero] at he
  change ∑ i, hessian P i j * k i = 0
  simpa only [hessian,Matrix.of_apply,mul_comm] using he
end Yau.Mixed
