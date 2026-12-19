import RequestProject.Yau.CommAlg.RegularSequence
import RequestProject.Yau.Sec3_Radical.SeriesDimension
open MvPowerSeries Finsupp RingTheory.Sequence IsLocalRing
noncomputable section
namespace Yau.Germ
variable {n : ℕ}
lemma mem_variables (s : Set (Fin n)) (f : Series n) :
    f ∈ Ideal.span (X '' s) ↔
      ∀ a : Fin n →₀ ℕ, (∀ i ∈ s, a i = 0) → coeff a f = 0 := by
  classical
  constructor
  · intro hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,hi,rfl⟩ := hx
      exact fun a ha => X_dvd_iff.mp (dvd_refl _) a (ha i hi)
    | zero => simp
    | add x y _ _ hx hy => intro a ha; rw [map_add,hx a ha,hy a ha,add_zero]
    | smul r x _ hx =>
      intro a ha
      rw [smul_eq_mul,coeff_mul]
      apply Finset.sum_eq_zero
      rintro ⟨u,v⟩ huv
      rw [Finset.mem_antidiagonal] at huv
      rw [hx v (by
        intro i hi
        have h := ha i hi
        rw [← huv,Finsupp.add_apply] at h
        exact (Nat.add_eq_zero_iff.mp h).2),mul_zero]
  · induction s, Set.toFinite s using Set.Finite.induction_on generalizing f with
    | empty =>
      intro h
      have h0 : f = 0 := MvPowerSeries.ext fun a => by rw [h a (by simp),map_zero]
      rw [h0]; exact Ideal.zero_mem _
    | @insert i s hi hs ih =>
      intro h
      let g : Series n := fun a => if a i = 0 then coeff a f else 0
      have hg : g ∈ Ideal.span (X '' s) := by
        apply ih
        intro a ha
        change (if a i = 0 then coeff a f else 0) = 0
        split_ifs with e
        · exact h a (by simpa using And.intro e ha)
        rfl
      have hdiv : X i ∣ (f-g) := by
        apply X_dvd_iff.mpr
        intro a ha
        rw [map_sub,sub_eq_zero]
        exact (if_pos ha : (if a i = 0 then coeff a f else 0) = _).symm
      have hm : Ideal.span (X '' s) ≤ Ideal.span ((X : Fin n → Series n) '' insert i s) :=
        Ideal.span_mono (Set.image_mono (Set.subset_insert _ _))
      have hX : (X i : Series n) ∈ Ideal.span (X '' insert i s) :=
        Ideal.subset_span ⟨i,Set.mem_insert _ _,rfl⟩
      obtain ⟨b,hb⟩ := hdiv
      rw [← sub_add_cancel f g,hb]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hX) (hm hg)

lemma var_cancel {s : Set (Fin n)} {i : Fin n} (hi : i ∉ s) (b : Series n)
    (h : X i * b ∈ Ideal.span (X '' s)) : b ∈ Ideal.span (X '' s) := by
  rw [mem_variables] at h ⊢
  intro m hm
  have he := h (single i 1 + m) (by
    intro j hj
    have hij : i ≠ j := fun e => hi (e.symm ▸ hj)
    simp [hij,hm j hj])
  rw [coeff_mul,Finset.sum_eq_single_of_mem (single i 1,m) (by simp)] at he
  · simpa using he
  · rintro ⟨u,v⟩ huv hne
    rw [coeff_X,if_neg,zero_mul]
    intro e
    change u = single i 1 at e
    subst u
    rw [Finset.mem_antidiagonal] at huv
    exact hne (congrArg (Prod.mk (single i 1)) (add_left_cancel huv))

theorem coords_regular :
    IsWeaklyRegular (Series n) ((List.finRange n).map (X : Fin n → Series n)) := by
  rw [isWeaklyRegular_self_iff]
  intro i hi b hb
  simp only [List.length_map, List.length_finRange] at hi
  have hset : {r | r ∈ ((List.finRange n).map (X : Fin n → Series n)).take i} =
      X '' {j : Fin n | (j : ℕ) < i} := by
    ext r
    simp only [Set.mem_setOf_eq, ← List.map_take, List.mem_map, Set.mem_image,
      mem_take_finRange_iff]
  rw [Ideal.ofList,hset] at hb ⊢
  simp only [List.getElem_map,List.getElem_finRange,Fin.cast_mk] at hb
  exact var_cancel (by simp) b hb

lemma coords_max (i : Fin n) : (X i : Series n) ∈ maximalIdeal (Series n) := by
  change ¬ IsUnit (X i : Series n)
  simp [MvPowerSeries.isUnit_iff_constantCoeff]

theorem regular_last (g : Fin n → Series n)
    (hg : ∀ i, g i ∈ maximalIdeal (Series n))
    (hi : ∀ i, X i ∈ (Ideal.span (Set.range g)).radical) (i : Fin n) :
    ∀ b, g i * b ∈ Ideal.span (g '' {j | j ≠ i}) → b ∈ Ideal.span (g '' {j | j ≠ i}) := by
  classical
  letI := series_noetherian n
  let l := (Finset.univ.erase i).toList.map g
  have hmem (r : Series n) : r ∈ l ↔ ∃ j, j ≠ i ∧ g j = r := by simp [l]
  have hr : IsWeaklyRegular (Series n) (l ++ [g i]) := by
    refine Depth.isWeaklyRegular_of_primes_isMaximal _ (Series n) ⊥ n bot_le ?_ ?_ ?_ ?_
    · refine ⟨(List.finRange n).map X,by simp,?_,coords_regular⟩
      intro r hr
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hr
      exact coords_max j
    · have h := i.isLt
      simp [l,Finset.card_erase_of_mem]; omega
    · intro r hr
      rw [List.mem_append,hmem,List.mem_singleton] at hr
      rcases hr with ⟨j,_,rfl⟩|rfl
      · exact hg j
      exact hg i
    · intro P hP _ hp
      have hle : Ideal.span (Set.range g) ≤ P := by
        apply Ideal.span_le.mpr
        rintro _ ⟨j,rfl⟩
        apply hp
        rw [List.mem_append,hmem,List.mem_singleton]
        by_cases e : j = i
        · exact Or.inr (congrArg g e)
        exact Or.inl ⟨j,e,rfl⟩
      have hX : Ideal.span ((X : Fin n → Series n) '' Set.univ) ≤ P := by
        apply Ideal.span_le.mpr
        rintro _ ⟨j,_,rfl⟩
        exact hP.isRadical (Ideal.radical_mono hle (hi j))
      suffices maximalIdeal (Series n) ≤ P by
        rw [le_antisymm (le_maximalIdeal hP.ne_top) this]; infer_instance
      intro f hf
      apply hX
      apply (mem_variables _ _).mpr
      intro a ha
      have e : a = 0 := Finsupp.ext fun j => ha j (Set.mem_univ _)
      rw [e,coeff_zero_eq_constantCoeff]
      change ¬ IsUnit f at hf
      simpa [MvPowerSeries.isUnit_iff_constantCoeff] using hf
  have hlast := (isWeaklyRegular_self_iff _).mp hr l.length (by simp)
  have he : Ideal.ofList l = Ideal.span (g '' {j | j ≠ i}) := by
    rw [Ideal.ofList]
    congr 1
    exact Set.ext hmem
  simpa [he] using hlast
end Yau.Germ
