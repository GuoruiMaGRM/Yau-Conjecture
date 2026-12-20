import RequestProject.Yau.Analytic.Projection
import RequestProject.Yau.Analytic.RegularLocal

/-! An isolated analytic zero forces the coordinate functions into the radical. -/
open Filter Topology
noncomputable section
namespace Yau.AnalyticZero
open AnalyticDivision
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 400000
variable {n : ℕ}
lemma prepare (I : Ideal (ConvSeries (n+1))) (hi : Isolated I) (hne : I ≠ ⊤) :
    ∃ (d : ℕ) (a : ℕ → ConvSeries n), d ≠ 0 ∧ (∀ i < d, (a i).val 0 = 0) ∧
      ψ (Polynomial.X^d - low d a) ∈ I ∧ ∀ F : ConvSeries (n+1),
      ∃ q Q, F = ψ (Polynomial.X^d - low d a)*q + ψ Q := by
  classical
  have h := hit I hi
  let d := Nat.find h
  have hd : ∃ F ∈ I, F.val (Finsupp.single 0 d) ≠ 0 := Nat.find_spec h
  have hp : d ≠ 0 := by
    intro he
    obtain ⟨F,hf,hc⟩ := hd
    rw [he,Finsupp.single_zero] at hc
    exact hne (I.eq_top_of_isUnit_mem hf ((unit_iff _).mpr (by rw [residue_eq]; exact hc)))
  letI : Priority := ⟨2^d⟩
  obtain ⟨a,ha,hb⟩ := prepAux I d rfl hd (fun i hi F hf => by
    by_contra hc
    exact Nat.find_min h hi ⟨F,hf,hc⟩)
  exact ⟨d,a,hp,ha,hb⟩

theorem isolated_radical (I : Ideal (ConvSeries n)) (hi : Isolated I) :
    ∀ i : Fin n, coord i ∈ I.radical := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    by_cases h : I = ⊤
    · exact fun i => Ideal.le_radical (by rw [h]; trivial)
    obtain ⟨d,a,hd,ha,hp,hdiv⟩ := prepare I hi h
    have hJ := ih _ (project I hi d hd a ha hp hdiv)
    have hm : Germ.jac (coord (n := n)) ≤ (I.comap inc).radical :=
      Ideal.span_le.mpr (Set.range_subset_iff.mpr hJ)
    have transfer (u : ConvSeries n) (hu : u ∈ (I.comap inc).radical) : inc u ∈ I.radical := by
      obtain ⟨k,hk⟩ := hu
      exact ⟨k,by rw [← map_pow]; exact hk⟩
    intro i
    cases i using Fin.cases
    · have ht : ψ (low d a) ∈ I.radical := by
        simp only [low,map_sum,map_mul,psi_C]
        apply Ideal.sum_mem
        intro j hj
        apply Ideal.mul_mem_right
        apply transfer
        apply hm
        rw [← max_eq,mem_max,← MvPowerSeries.coeff_zero_eq_constantCoeff]
        exact ha _ (Finset.mem_range.mp hj)
      rw [psi_sub,map_pow,psi_X] at hp
      have he := I.radical.add_mem (Ideal.le_radical hp) ht
      rw [sub_add_cancel] at he
      obtain ⟨k,hk⟩ := he
      refine ⟨d*k,?_⟩
      rw [pow_mul]
      exact hk
    · rename_i j
      change polyToConv (MvPolynomial.X j.succ) ∈ I.radical
      rw [← inc_coord]
      exact transfer _ (hJ j)
end Yau.AnalyticZero
