import RequestProject.Yau.Sec3_Radical.GeometricFamily
import RequestProject.Yau.Analytic.RegularLocal

open MvPowerSeries
noncomputable section
namespace Yau.Germ
variable {n : ℕ}
open scoped Classical

/-- Set the variables in s to zero at the level of formal coefficients. -/
def restrictVars (s : Set (Fin n)) (f : Series n) : Series n :=
  fun a => if ∀ i ∈ s, a i = 0 then coeff a f else 0

lemma restrictVars_mul (s : Set (Fin n)) (f g : Series n) :
    restrictVars s (f*g) = restrictVars s f * restrictVars s g := by
  apply MvPowerSeries.ext
  intro a
  rw [coeff_mul,coeff_apply]
  change (if ∀ i ∈ s, a i = 0 then coeff a (f*g) else 0) = _
  rw [coeff_mul]
  split
  next h =>
    apply Finset.sum_congr rfl
    rintro ⟨u,v⟩ huv
    rw [Finset.mem_antidiagonal] at huv
    have hz (i) (hi : i ∈ s) : u i = 0 ∧ v i = 0 := by
      have e := h i hi
      rw [← huv,Finsupp.add_apply] at e
      exact Nat.add_eq_zero_iff.mp e
    change _ = restrictVars s f u * restrictVars s g v
    rw [restrictVars s f,restrictVars s g,if_pos (fun i hi => (hz i hi).1),
      if_pos (fun i hi => (hz i hi).2)]
  next h =>
    symm
    apply Finset.sum_eq_zero
    rintro ⟨u,v⟩ huv
    rw [Finset.mem_antidiagonal] at huv
    change restrictVars s f u * restrictVars s g v = 0
    by_cases hu : ∀ i ∈ s, u i = 0
    · have hv : ¬ ∀ i ∈ s, v i = 0 := by
        intro hv
        apply h
        intro i hi
        rw [← huv,Finsupp.add_apply,hu i hi,hv i hi,zero_add]
      rw [restrictVars s g,if_neg hv,mul_zero]
    · rw [restrictVars s f,if_neg hu,zero_mul]

lemma restrictVars_eq_zero (s : Set (Fin n)) (f : Series n) :
    restrictVars s f = 0 ↔ f ∈ Ideal.span (X '' s) := by
  rw [mem_variables]
  constructor
  · intro h a ha
    have e := congrArg (coeff a) h
    rw [map_zero,coeff_apply] at e
    simpa only [restrictVars,if_pos ha] using e
  · intro h
    funext a
    change (if ∀ i ∈ s, a i = 0 then coeff a f else 0) = (0 : ℂ)
    split
    · exact h a ‹_›
    · rfl

theorem coord_radical (s : Set (Fin n)) :
    (Ideal.span (AnalyticDivision.coord '' s)).radical =
      Ideal.span (AnalyticDivision.coord '' s) := by
  refine le_antisymm ?_ Ideal.le_radical
  intro f hf
  obtain ⟨k,hk⟩ := Ideal.mem_radical.mp hf
  rw [AnalyticDivision.coord_mem,← restrictVars_eq_zero] at hk ⊢
  rw [Subalgebra.coe_pow] at hk
  have he : ∀ m : ℕ, restrictVars s (f.val ^ (m+1)) =
      restrictVars s f.val ^ (m+1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ,restrictVars_mul,ih,← pow_succ]
  have hzero : restrictVars s f.val ^ (k+1) = 0 := by
    rw [← he,pow_succ,restrictVars_mul,hk,zero_mul]
  exact (pow_eq_zero_iff'.mp hzero).1

theorem Parameter.section_radical (n : ℕ) :
    (Parameter.sectionIdeal n).radical = Parameter.sectionIdeal n := by
  have h := coord_radical (Set.range (Fin.castSucc : Fin n → Fin (n+1)))
  rw [← Set.range_comp] at h
  exact h

theorem relative_section {f a : Space n → ℂ}
    (hf : AnalyticAt ℂ f 0) (ha : AnalyticAt ℂ a 0) (hiso : IsIsolatedCriticalPointAt f 0)
    (Y : Set (Fin n)) (hy : ∀ i ∈ Y, taylorAt (partialFun i a) 0 = 0)
    (hr : taylorAt a 0 ∈ (Ideal.span ((fun i => taylorAt (partialFun i f) 0) '' Y)).radical) :
    (Parameter.relativeJacobian f a).radical = Parameter.sectionIdeal n :=
  (geometric_zero_section hf ha hiso Y hy hr).trans (Parameter.section_radical n)
end Yau.Germ
