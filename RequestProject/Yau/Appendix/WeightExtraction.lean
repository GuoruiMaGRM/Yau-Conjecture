import RequestProject.Yau.Appendix.AnalyticMilnor
import RequestProject.Yau.Sec3_Radical.WeightFiltration

open MvPolynomial
noncomputable section
namespace Yau.Paper
set_option maxHeartbeats 1500000
variable {n : ℕ} {w : Fin n → ℕ} {ι : Type*} [Fintype ι]

def weightBox (n e : ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun _ => e)

/-- The weight e-d portion of a coefficient series. A negative index
gives zero. The finite box contains every monomial of weight at most e. -/
def part (w : Fin n → ℕ) (e d : ℕ) (F : ConvSeries n) : Poly n :=
  if d ≤ e then weightedHomogeneousComponent w (e-d)
    (MvPowerSeries.trunc' ℂ (weightBox n e) F.val) else 0

lemma part_coeff (hw : ∀ i, 0 < w i) (e d : ℕ) (F : ConvSeries n) (a : Fin n →₀ ℕ) :
    coeff a (part w e d F) =
      if Finsupp.weight w a + d = e then F.val a else 0 := by
  classical
  unfold part
  split_ifs with hd h h
  · have hb : a ≤ weightBox n e := by
      intro i
      change a i ≤ e
      have hle : a i ≤ Finsupp.weight w a := by
        rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by simp)]
        exact (Nat.le_mul_of_pos_right _ (hw i)).trans
          (Finset.single_le_sum (f := fun j => a j * w j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      omega
    rw [coeff_weightedHomogeneousComponent,if_pos (by omega),MvPowerSeries.coeff_trunc',
      if_pos hb,MvPowerSeries.coeff_apply]
  · rw [coeff_weightedHomogeneousComponent,if_neg (by omega)]
  · omega
  · exact coeff_zero _

/-- JDG 635–639. Extract a specified weight from the given analytic
representation, retaining the actual Taylor coefficients of each multiplier. -/
theorem extract (hw : ∀ i, 0 < w i) (v : ι → Poly n) (d : ι → ℕ)
    (hv : ∀ i, (v i).IsWeightedHomogeneous w (d i))
    (F : ι → ConvSeries n) (p : Poly n)
    (hp : polyToConv p = ∑ i, F i * polyToConv (v i)) (e : ℕ) :
    weightedHomogeneousComponent w e p = ∑ i, part w e (d i) (F i) * v i := by
  classical
  let I := highIdeal w (e+1)
  let b := weightBox n e
  have hb (i : Fin n) : (X i : Poly n) ^ (b i + 1) ∈ I := by
    change (X i : Poly n) ^ (e+1) ∈ highIdeal w (e+1)
    apply isWH_mem_highIdeal ((isWeightedHomogeneous_X ℂ w i).pow (e+1))
    simpa [smul_eq_mul] using Nat.mul_le_mul_left (e+1) (hw i)
  let φ : ConvSeries n →+* Poly n ⧸ I :=
    (boxTrunc I b hb).comp (ConvSeries n).val.toRingHom
  have hφ (q : Poly n) : φ (polyToConv q) = Ideal.Quotient.mk I q := by
    show boxTrunc I b hb ((polyToConv q : ConvSeries n) : MvPowerSeries (Fin n) ℂ) = _
    rw [polyToConv_coe,boxTrunc_coe]
  let t := fun i => MvPowerSeries.trunc' ℂ b (F i).val
  have he : p - ∑ i, t i * v i ∈ I := by
    apply Ideal.Quotient.eq.mp
    rw [← hφ,hp,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul,hφ,map_mul]
    rfl
  have hz := weightedHomogeneousComponent_eq_zero_of_mem_highIdeal he (Nat.lt_succ_self e)
  rw [map_sub,map_sum,sub_eq_zero] at hz
  rw [hz]
  apply Finset.sum_congr rfl
  intro i _
  rw [weightedHomogeneousComponent_mul_of_right _ _ _ _ (hv i)]
  by_cases h : d i ≤ e
  · rw [if_pos h,part,if_pos h]
  · rw [if_neg h,part,if_neg h,zero_mul]

/-- JDG 384–389. The high-weight parameter sum drops out. -/
theorem tangent {f q r : Poly n} {d e : ℕ} (hw : ∀ i, 0 < w i)
    (hf : f.IsWeightedHomogeneous w d) (hq : q.IsWeightedHomogeneous w e)
    (F : Fin n → ConvSeries n)
    (ht : polyToConv (q-r) = ∑ i, F i * polyToConv (pderiv i f))
    (hr : weightedHomogeneousComponent w e r = 0) :
    q = ∑ i, part w e (d-w i) (F i) * pderiv i f := by
  have h := extract hw _ _ (pderiv_f_isWH hf) F (q-r) ht e
  rw [map_sub,hq.weightedHomogeneousComponent_same,hr,sub_zero] at h
  exact h
end Yau.Paper
