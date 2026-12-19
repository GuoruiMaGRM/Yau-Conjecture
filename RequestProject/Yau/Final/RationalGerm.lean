import RequestProject.Yau.Final.GermEndpoint
import RequestProject.Yau.Final.Rational
open MvPolynomial
noncomputable section
namespace Yau.Germ
variable {n : ℕ}
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 500000

def pieceRat (I : Ideal (ConvSeries n)) (w : Fin n → ℚ) (j : ℚ) :=
  (weightedHomogeneousSubmodule ℂ w j).map
    ((Ideal.Quotient.mkₐ ℂ I).comp polyToConv).toLinearMap

/-- Analytic version with no preliminary choice of integral normalization. -/
theorem yau_rational_germ_of_agv148 (hA : ∀ m, 2 ≤ m → AGVTheorem148For m)
    (f : Space n → ℂ) (hf : AnalyticAt ℂ f 0)
    (w : Fin n → ℚ) (d : ℚ) (hw : ∀ i, 0 < w i) (hd : 0 < d)
    (hh : ∀ μ, MvPowerSeries.coeff μ (taylorAt f 0).val ≠ 0 → Finsupp.weight w μ = d)
    (hc : IsIsolatedCriticalPointAt f 0)
    (k : ℚ) (hk : k < 0)
    (δ : Derivation ℂ (ConvSeries n ⧸ tjurina f) (ConvSeries n ⧸ tjurina f))
    (hδ : ∀ j : ℚ, ∀ a ∈ pieceRat (tjurina f) w j, δ a ∈ pieceRat (tjurina f) w (j+k)) :
    δ = 0 := by
  let u : Fin (n+1) → ℚ := Fin.cons d w
  have hu : ∀ i, 0 < u i := by
    intro i
    cases i using Fin.cases with
    | zero => simpa [u] using hd
    | succ j => simpa [u] using hw j
  obtain ⟨N,hN,⟨v,hv,he⟩,k',hk'⟩ := exists_clearing u hu k
  let w' := fun i : Fin n => v i.succ
  have hW : ∀ i, (w' i : ℚ) = N * w i := fun i => by simpa [u,w'] using he i.succ
  have hd' : (v 0 : ℚ) = N * d := by simpa [u] using he 0
  have hh' : PowerSeriesIsWeightedHomogeneous w' (taylorAt f 0).val (v 0) := by
    intro μ hμ
    have hm := weight_cast_of_scaled hW μ
    rw [hh μ hμ,← hd'] at hm
    exact_mod_cast hm
  have hNq : (0 : ℚ) < N := by exact_mod_cast hN
  have hk'neg : k' < 0 := by
    have : (k' : ℚ) < 0 := by rw [hk']; exact mul_neg_of_pos_of_neg hNq hk
    exact_mod_cast this
  refine yau_germ_of_agv148 hA f hf w' (v 0) (fun i => hv i.succ) (hv 0) hh' hc k' hk'neg δ ?_
  intro j a ha
  simp only [piece, Nat.cast_nonneg, if_true, Int.toNat_natCast] at ha
  obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp ha
  have hpQ : p ∈ weightedHomogeneousSubmodule ℂ w ((j : ℚ) / N) := by
    rw [mem_weightedHomogeneousSubmodule]
    exact isWH_rat_of_nat hN hW hp (by field_simp)
  obtain ⟨q, hq, hqeq⟩ := Submodule.mem_map.mp (hδ _ _ (Submodule.mem_map_of_mem hpQ))
  rw [← hqeq]
  rw [mem_weightedHomogeneousSubmodule] at hq
  have hdeg : ((j : ℤ) + k' : ℚ) = N * ((j : ℚ) / N + k) := by
    push_cast; rw [mul_add, hk']; field_simp
  by_cases h : 0 ≤ (j : ℤ) + k'
  · rw [piece, if_pos h]
    refine Submodule.mem_map_of_mem ?_
    rw [mem_weightedHomogeneousSubmodule]
    refine isWH_nat_of_rat hW hq ?_
    rw [← hdeg]
    have : ((((j : ℤ) + k').toNat : ℤ) : ℚ) = ((j : ℤ) + k' : ℤ) := by
      rw [Int.toNat_of_nonneg h]
    exact_mod_cast this
  · have hneg : (j : ℚ) / N + k < 0 := by
      have : ((j : ℤ) + k' : ℚ) < 0 := by exact_mod_cast (not_le.mp h)
      rw [hdeg] at this
      by_contra hc
      exact absurd this (not_lt.mpr (mul_nonneg hNq.le (not_lt.mp hc)))
    rw [eq_zero_of_isWH_neg (fun i => (hw i).le) hq hneg]
    simp

end Yau.Germ
