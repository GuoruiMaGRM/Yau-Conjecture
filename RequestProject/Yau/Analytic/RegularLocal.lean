import RequestProject.Yau.Analytic.Division
import RequestProject.Yau.Sec3_Radical.GermFamily

open IsLocalRing RingTheory.Sequence
noncomputable section
namespace Yau.Samuel
variable {R : Type*} [CommRing R] {n : ℕ}
lemma gen_list (g : Fin n → R) (l : List (Fin n)) :
    Ideal.ofList (l.map g) = gens g l.toFinset := by
  rw [Ideal.ofList,gens]
  congr 1
  ext x
  simp

lemma weak_list (g : Fin n → R) (s : Finset (Fin n)) (h : PermReg ⊥ g s) :
    IsWeaklyRegular R (s.toList.map g) := by
  rw [isWeaklyRegular_self_iff]
  intro i hi b hb
  rw [List.length_map] at hi
  let j := s.toList[i]
  let t := (s.toList.take i).toFinset
  have hj : j ∈ s := Finset.mem_toList.mp (List.getElem_mem _)
  have ht : t ⊆ s := by
    intro k hk
    exact Finset.mem_toList.mp (List.mem_of_mem_take (List.mem_toFinset.mp hk))
  have hn : j ∉ t := by
    intro he
    obtain ⟨k,hk,heq⟩ := List.mem_take_iff_getElem.mp (List.mem_toFinset.mp he)
    exact (lt_of_lt_of_le hk (min_le_left _ _)).ne
      ((s.nodup_toList.getElem_inj_iff).mp heq)
  rw [← List.map_take,gen_list] at hb ⊢
  rw [List.getElem_map,mul_comm] at hb
  have hr := h _ hj t ht hn
  rw [bot_sup_eq] at hr
  exact hr (mem_col.mpr hb)

variable [IsNoetherianRing R] [IsLocalRing R]
theorem quotient_cm (g : Fin n → R) (s : Finset (Fin n))
    (h : PermReg ⊥ g Finset.univ) (hm : ∀ i, g i ∈ maximalIdeal R)
    (hd : ringKrullDim R = n) :
    ringKrullDim (R ⧸ gens g s) + s.card = n ∧
    ∃ _ : IsLocalRing (R ⧸ gens g s),
      DepthAtLeast (R ⧸ gens g s) (n - s.card) := by
  have hl : gens g s ≤ maximalIdeal R :=
    Ideal.span_le.mpr (Set.image_subset_iff.mpr fun i _ => hm i)
  haveI : Nontrivial (R ⧸ gens g s) := Ideal.Quotient.nontrivial_iff.mpr
    (ne_of_lt (lt_of_le_of_lt hl (maximalIdeal.isMaximal _).out.1.lt_top))
  let φ := Ideal.Quotient.mk (gens g s)
  haveI := IsLocalRing.of_surjective' φ Ideal.Quotient.mk_surjective
  constructor
  · have hr : IsRegular R (s.toList.map g) := by
      refine (isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal (M := R)
        (rs := s.toList.map g) ?_).mpr (weak_list g s (perm_sub h (Finset.subset_univ _)))
      intro x hx
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      exact hm _
    have he := ringKrullDim_add_length_eq_ringKrullDim_of_isRegular _ hr
    rw [gen_list,Finset.toList_toFinset,hd] at he
    simpa using he
  · refine ⟨inferInstance,sᶜ.toList.map (φ ∘ g),by simp [Finset.card_compl],?_,weak_list _ _ (Germ.descend g s h)⟩
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    change φ (g i) ∈ _
    have he : (maximalIdeal R).map φ = maximalIdeal (R ⧸ gens g s) :=
      eq_maximalIdeal (Ideal.IsMaximal.map_of_surjective_of_ker_le
        Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hl))
    rw [← he]
    exact Ideal.mem_map_of_mem _ (hm i)
end Yau.Samuel
end
open MvPowerSeries IsLocalRing RingTheory.Sequence
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1200000
namespace Yau.AnalyticDivision
open Yau.Germ Yau.Samuel
variable {n : ℕ}
local instance analyticNoeth (n : ℕ) : IsNoetherianRing (ConvSeries n) := noetherian n
local instance analyticLocal (n : ℕ) : IsLocalRing (ConvSeries n) := localRing n

def coord (i : Fin n) : ConvSeries n := polyToConv (MvPolynomial.X i)
@[simp] lemma coord_val (i : Fin n) : (coord i).val = X i := by simp [coord]

lemma coord_initial (i : Fin n) : Initial (coord i) (Finsupp.single i 1) := by
  constructor
  · rw [coord_val,← coeff_apply (X i : Series n) (Finsupp.single i 1),coeff_X,if_pos rfl]
  intro a ha
  rw [coord_val,← coeff_apply (X i : Series n) a,coeff_X,if_neg]
  exact fun e => ha.ne (congrArg code e)

lemma coord_mem (s : Set (Fin n)) (f : ConvSeries n) :
    f ∈ Ideal.span (coord '' s) ↔ f.val ∈ Ideal.span (X '' s) := by
  classical
  have forward (z : ConvSeries n) (hz : z ∈ Ideal.span (coord '' s)) :
      z.val ∈ Ideal.span (X '' s) := by
    have h := Ideal.mem_map_of_mem (ConvSeries n).val hz
    rw [Ideal.map_span,← Set.image_comp] at h
    simpa only [Function.comp_def,Subalgebra.val_apply,coord_val] using h
  refine ⟨forward _,fun hf => ?_⟩
  let b : s → E n := fun i => Finsupp.single i.val 1
  let g : s → ConvSeries n := fun i => coord i.val
  let p := ∑ i, g i * quotient b g f i
  have hp : p ∈ Ideal.span (coord '' s) :=
    Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i.val,i.property,rfl⟩)
  have hr : remainder b g f = 0 := by
    apply Subtype.ext
    funext a
    by_cases h : ∀ i ∈ s, a i = 0
    · exact (mem_variables s (remainder b g f).val).mp
        (show f.val - p.val ∈ Ideal.span (X '' s) from sub_mem hf (forward p hp)) a h
    push Not at h
    obtain ⟨i,hi,hne⟩ := h
    exact rem_eq b g f (fun j => coord_initial j.val) a ⟨i,hi⟩
      (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hne))
  exact (sub_eq_zero.mp hr : f = p).symm ▸ hp

theorem coord_regular (n : ℕ) :
    IsWeaklyRegular (ConvSeries n) ((List.finRange n).map coord) := by
  rw [isWeaklyRegular_self_iff]
  intro i hi b hb
  simp only [List.length_map, List.length_finRange] at hi
  have hset : {r | r ∈ ((List.finRange n).map coord).take i} =
      coord '' {j : Fin n | (j : ℕ) < i} := by
    ext r
    simp only [Set.mem_setOf_eq, ← List.map_take, List.mem_map, Set.mem_image,
      mem_take_finRange_iff]
  rw [Ideal.ofList,hset,coord_mem] at hb ⊢
  simp only [List.getElem_map,List.getElem_finRange,Fin.cast_mk,Subalgebra.coe_mul,coord_val] at hb
  exact var_cancel (by simp) b.val hb

lemma mem_max (x : ConvSeries n) :
    x ∈ maximalIdeal (ConvSeries n) ↔ constantCoeff x.val = 0 := by
  change ¬IsUnit x ↔ _
  rw [unit_iff,not_not]; rfl

lemma max_eq (n : ℕ) : maximalIdeal (ConvSeries n) = jac coord := by
  ext f
  rw [mem_max,jac,← Set.image_univ,coord_mem,mem_variables]
  constructor
  · intro h a ha
    have he : a = 0 := by ext i; exact ha i (Set.mem_univ _)
    rw [he,coeff_zero_eq_constantCoeff,h]
  intro h
  rw [← coeff_zero_eq_constantCoeff]
  exact h _ (by simp)

lemma coord_max (i : Fin n) : coord i ∈ maximalIdeal (ConvSeries n) := by
  rw [max_eq]; exact Ideal.subset_span (Set.mem_range_self _)
theorem depth (n : ℕ) : DepthAtLeast (ConvSeries n) n := by
  refine ⟨(List.finRange n).map coord,by simp,?_,coord_regular n⟩
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  exact coord_max i
lemma residue_surj (u : ConvSeries n) :
    ∃ c : ℂ, u - algebraMap ℂ (ConvSeries n) c ∈ maximalIdeal (ConvSeries n) := by
  refine ⟨constantCoeff u.val,?_⟩
  rw [mem_max,Subalgebra.coe_sub,map_sub,Subalgebra.coe_algebraMap]
  change constantCoeff u.val - constantCoeff (C (constantCoeff u.val) : Series n) = 0
  rw [constantCoeff_C,sub_self]

theorem dimension (n : ℕ) : ringKrullDim (ConvSeries n) = n := by
  let l := (List.finRange n).map coord
  have hm : Ideal.ofList l = maximalIdeal (ConvSeries n) := by
    rw [max_eq,Ideal.ofList,jac]
    congr 1
    ext r
    simp [l]
  have hr : IsRegular (ConvSeries n) l := by
    refine (isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal (M := ConvSeries n) (rs := l) ?_).mpr (coord_regular n)
    intro r h
    rw [← hm]
    exact Ideal.subset_span h
  have he := ringKrullDim_add_length_eq_ringKrullDim_of_isRegular l hr
  letI := Ideal.Quotient.field (maximalIdeal (ConvSeries n))
  rw [hm,ringKrullDim_eq_zero_of_field,zero_add] at he
  simpa [l] using he.symm

lemma full (g : Fin n → ConvSeries n) (hg : ∀ i, constantCoeff (g i).val = 0)
    (hi : ∀ i, coord i ∈ (jac g).radical) :
    (jac g).radical = maximalIdeal (ConvSeries n) := by
  apply le_antisymm
  · have h : jac g ≤ maximalIdeal (ConvSeries n) :=
      Ideal.span_le.mpr (Set.range_subset_iff.mpr fun i => (mem_max _).mpr (hg i))
    exact (Ideal.radical_mono h).trans (maximalIdeal.isMaximal _).isPrime.isRadical
  rw [max_eq]
  exact Ideal.span_le.mpr (Set.range_subset_iff.mpr hi)

lemma finite (J : Ideal (ConvSeries n)) (hm : J.radical = maximalIdeal (ConvSeries n)) :
    Module.Finite ℂ (ConvSeries n ⧸ J) := by
  obtain ⟨h,h'⟩ := compare_base residue_surj J hm.ge
  have hn : size J ≠ ⊤ := h ▸ h'
  haveI := (isFiniteLength_iff_isNoetherian_isArtinian.mp (Module.length_ne_top_iff.mp hn)).1
  infer_instance

theorem compare_analytic (g b : Fin n → ConvSeries n) (a : ConvSeries n) (Y : Set (Fin n))
    (ha : a ∈ (Ideal.span (g '' Y)).radical) (hb : ∀ i ∈ Y, b i = 0)
    (hg : ∀ i, constantCoeff (g i).val = 0)
    (hi : ∀ i, coord i ∈ (jac g).radical) :
    size (jac (fun i => g i + a*b i)) = size (jac g) := by
  classical
  let G := fun i => g i + a*b i
  have hm := full g hg hi
  have he : (jac G).radical = maximalIdeal (ConvSeries n) := by
    rw [show G = pert g b a Finset.univ by funext i; simp [G,pert]]
    exact (same_radical g b a Y ha hb Finset.univ).trans hm
  symm
  apply compare_jac residue_surj g G Y.toFinset (fun i h => by simp [G,hb i (by simpa using h)])
    (regular_parameters g (depth n) (by simpa [gens,jac] using hm))
    (regular_parameters G (depth n) (by simpa [gens,jac] using he)) hm he
  intro i
  simp only [gens,Set.coe_toFinset,G]
  rw [show g i - (g i + a * b i) = -(a*b i) by ring]
  exact neg_mem (Ideal.mul_mem_right _ _ ha)
theorem analytic_quotient_cm (g : Fin n → ConvSeries n) (s : Finset (Fin n))
    (hg : ∀ i, constantCoeff (g i).val = 0)
    (hi : ∀ i, coord i ∈ (jac g).radical) :
    ringKrullDim (ConvSeries n ⧸ gens g s) + s.card = n ∧
    ∃ _ : IsLocalRing (ConvSeries n ⧸ gens g s),
      DepthAtLeast (ConvSeries n ⧸ gens g s) (n - s.card) :=
  quotient_cm g s (regular_parameters g (depth n) (by simpa [gens,jac] using full g hg hi))
    (fun i => (mem_max _).mpr (hg i)) (dimension n)
end Yau.AnalyticDivision
