import RequestProject.Yau.Appendix.AnalyticMilnor
import RequestProject.Yau.Appendix.Isolated
import RequestProject.Yau.Sec3_Radical.WeightFiltration

/-! The ordinary Taylor jet and the weighted-component argument in Appendix A. -/
open MvPolynomial
noncomputable section
namespace Yau.Paper
variable {n : ℕ} {w : Fin n → ℕ} {I : Ideal (Poly n)} {b : Fin n →₀ ℕ}
set_option maxHeartbeats 1200000

theorem box_power (h : ∀ i, (X i : Poly n) ^ (b i + 1) ∈ I) :
    (idealOfVars (Fin n) ℂ) ^ (b.degree + 1) ≤ I := by
  intro p hp
  rw [mem_pow_idealOfVars_iff] at hp
  apply mem_of_coeff_box I b h
  intro a ha
  by_contra hn
  exact (Nat.not_succ_le_self _) ((hp a (mem_support_iff.mpr hn)).trans (Finsupp.degree_mono ha))

/-- The coefficients of total degree at most k, in all variables. -/
def jet (F : ConvSeries n) (k : ℕ) : Poly n :=
  ∑ j ∈ Finset.range (k+1), ∑ a ∈ (Finset.univ : Finset (Fin n)).finsuppAntidiag j,
    monomial a (F.val a)

lemma jet_coeff (F : ConvSeries n) (k : ℕ) (a : Fin n →₀ ℕ) :
    coeff a (jet F k) = if a.degree ≤ k then F.val a else 0 := by
  classical
  simp only [jet,coeff_sum,coeff_monomial]
  simp [Finset.mem_finsuppAntidiag,← Finsupp.degree_eq_sum]

theorem jet_surj (h : ∀ i, (X i : Poly n) ^ (b i + 1) ∈ I) (F : ConvSeries n) :
    F - polyToConv (jet F b.degree) ∈ convIdeal I := by
  let p := MvPowerSeries.trunc' ℂ b F.val
  have hp : p - jet F b.degree ∈ I := by
    apply mem_of_coeff_box I b h
    intro a ha
    rw [coeff_sub,jet_coeff,if_pos (Finsupp.degree_mono ha),MvPowerSeries.coeff_trunc',
      if_pos ha,MvPowerSeries.coeff_apply,sub_self]
  have he := (convIdeal I).add_mem (sub_trunc_mem_convIdeal h F)
    (Ideal.mem_map_of_mem polyToConv hp)
  rw [map_sub,sub_add_sub_cancel] at he
  exact he

/-- Contraction for a homogeneous ideal, without a finite-colength assumption. -/
theorem weighted_inj {ι : Type*} [Fintype ι] (hw : ∀ i, 0 < w i)
    (v : ι → Poly n) (e : ι → ℕ) (hv : ∀ i, (v i).IsWeightedHomogeneous w (e i))
    {p : Poly n} (hp : polyToConv p ∈ convIdeal (Ideal.span (Set.range v))) :
    p ∈ Ideal.span (Set.range v) := by
  classical
  let J := Ideal.span (Set.range v)
  have hc (c : ℕ) : weightedHomogeneousComponent w c p ∈ J := by
    let T := highIdeal w (c+1)
    have ht (i : Fin n) : ∃ k : ℕ, (X i : Poly n)^k ∈ J ⊔ T := by
      refine ⟨c+1,le_sup_right (b := T) ?_⟩
      apply isWH_mem_highIdeal ((isWeightedHomogeneous_X ℂ w i).pow (c+1))
      simpa [smul_eq_mul] using Nat.mul_le_mul_left (c+1) (hw i)
    have hm : convIdeal J ≤ convIdeal (J ⊔ T) := Ideal.map_mono le_sup_left
    obtain ⟨q,hq,r,hr,he⟩ := Submodule.mem_sup.mp (mem_of_polyToConv_mem_convIdeal ht (hm hp))
    rw [← he,map_add,weightedHomogeneousComponent_eq_zero_of_mem_highIdeal hr (Nat.lt_succ_self c),
      add_zero]
    exact weightedHomogeneousComponent_mem_span v e hv hq c
  rw [← sum_weightedHomogeneousComponent w p,
    finsum_eq_sum _ (weightedHomogeneousComponent_finsupp p)]
  exact Ideal.sum_mem _ fun c _ => hc c

theorem lemmaA1 {ι : Type*} [Fintype ι] (hw : ∀ i, 0 < w i)
    (v : ι → Poly n) (e : ι → ℕ) (hv : ∀ i, (v i).IsWeightedHomogeneous w (e i))
    (h : ∀ i, ∃ k : ℕ, (X i : Poly n)^k ∈ Ideal.span (Set.range v)) :
    Function.Bijective (quotientToConv (Ideal.span (Set.range v))) := by
  constructor
  · intro a a' he
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective a'
    rw [quotientToConv_mk,quotientToConv_mk,Ideal.Quotient.eq,← map_sub] at he
    exact Ideal.Quotient.eq.mpr (weighted_inj hw v e hv he)
  · intro a
    obtain ⟨F,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b,hb⟩ := exists_box h
    refine ⟨Ideal.Quotient.mk _ (jet F b.degree),?_⟩
    rw [quotientToConv_mk,Ideal.Quotient.eq,← neg_sub]
    exact neg_mem (jet_surj hb F)

variable {d : ℕ} {f : Poly n}
def analyticEquiv (hw : ∀ i, 0 < w i) (hf : f.IsWeightedHomogeneous w d)
    (h : HasIsolatedCriticalPoint f) :
    MilnorAlgebra f ≃ₐ[ℂ] ConvSeries n ⧸ convIdeal (jacobianIdeal f) :=
  AlgEquiv.ofBijective (quotientToConv (jacobianIdeal f))
    (lemmaA1 hw (fun i => pderiv i f) (fun i => d - w i) (pderiv_f_isWH hf)
      (exists_pow_X_mem_jac (critical_eq_zero_of_isolated hw hf h.2)))

theorem analyticEquiv_mk (hw : ∀ i, 0 < w i) (hf : f.IsWeightedHomogeneous w d)
    (h : HasIsolatedCriticalPoint f) (p : Poly n) :
    analyticEquiv hw hf h (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (polyToConv p) := rfl
end Yau.Paper
