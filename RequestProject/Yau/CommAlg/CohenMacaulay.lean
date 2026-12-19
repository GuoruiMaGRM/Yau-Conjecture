import RequestProject.Yau.CommAlg.Parameters
import RequestProject.Yau.CommAlg.RegularSequence
open IsLocalRing RingTheory.Sequence
set_option maxHeartbeats 1200000
noncomputable section
namespace Yau.Samuel
variable {n : ℕ} {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]

/-- Depth at least n, witnessed by a regular sequence in the maximal ideal.
In dimension n this is the Cohen–Macaulay condition. -/
def DepthAtLeast (R : Type*) [CommRing R] [IsLocalRing R] (n : ℕ) : Prop :=
  ∃ xs : List R, xs.length = n ∧ (∀ x ∈ xs, x ∈ maximalIdeal R) ∧ IsWeaklyRegular R xs

lemma regular_parameters (g : Fin n → R) (hd : DepthAtLeast R n)
    (hm : (gens g Finset.univ).radical = maximalIdeal R) :
    PermReg ⊥ g Finset.univ := by
  classical
  have hg (i : Fin n) : g i ∈ maximalIdeal R := by
    rw [← hm]
    exact Ideal.le_radical (Ideal.subset_span ⟨i,by simp,rfl⟩)
  intro i _ t _ hne
  rw [bot_sup_eq]
  let u := (insert i t)ᶜ
  let l := t.toList.map g
  let m := u.toList.map g
  have hl : Ideal.ofList l = gens g t := by
    rw [Ideal.ofList,gens]
    congr 1
    ext a; simp [l]
  have he (j : Fin n) : g j ∈ l ++ (g i :: m) := by
    by_cases h : j ∈ t
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨j,by simpa,rfl⟩)
    by_cases e : j = i
    · simp [e]
    exact List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨j,by simp [u,e,h],rfl⟩))
  have hr : IsWeaklyRegular R (l ++ (g i :: m)) := by
    refine Depth.isWeaklyRegular_of_primes_isMaximal _ R ⊥ n bot_le ?_ ?_ ?_ ?_
    · exact hd
    · have ht := Finset.card_le_univ (insert i t)
      simp [Finset.card_insert_of_notMem hne] at ht
      have hu : u.card = n - (t.card + 1) := by
        unfold u; rw [Finset.card_compl,Finset.card_insert_of_notMem hne,Fintype.card_fin]
      simp [l,m,hu]; omega
    · intro r hr
      simp only [l,m,List.mem_append,List.mem_cons,List.mem_map] at hr
      rcases hr with ⟨j,_,rfl⟩ | rfl | ⟨j,_,rfl⟩
      · exact hg j
      · exact hg i
      · exact hg j
    · intro P hp _ hP
      have hle : gens g Finset.univ ≤ P :=
        Ideal.span_le.mpr (Set.image_subset_iff.mpr fun j _ => hP (g j) (he j))
      have hle' := (Ideal.radical_mono hle).trans hp.isRadical
      rw [hm] at hle'
      rw [le_antisymm (le_maximalIdeal hp.ne_top) hle']; infer_instance
  have hh := (isWeaklyRegular_self_iff _).mp hr l.length (by simp)
  intro a ha
  rw [mem_col,mul_comm] at ha
  simp [hl] at hh
  exact hh a ha


lemma finite_colength (I : Ideal R) (h : maximalIdeal R ≤ I.radical) : len I ≠ ⊤ := by
  induction I using IsNoetherian.induction with
  | _ I ih =>
    by_cases hi : I = ⊤
    · subst I; simp [len,Module.length_eq_zero]
    obtain ⟨x,hx,hj⟩ := chain_step I hi
    have he : col I x = maximalIdeal R :=
      le_antisymm (le_maximalIdeal hx.ne_top)
        (h.trans ((Ideal.radical_mono (incl I x)).trans hx.isRadical))
    have hp : len (maximalIdeal R) = 1 :=
      Module.length_eq_one_iff.mpr (isSimpleModule_iff_isCoatom.mpr (maximalIdeal.isMaximal R).out)
    rw [cut I x,he,hp,finite_add]
    exact ⟨by simp,ih _ hj (h.trans (Ideal.radical_mono hj.le))⟩

local instance cm_prime {r : ℕ} (P : components R r) : P.val.IsPrime := P.property.1.1.1

/-- Both appendix formulas for a system of parameters. The depth witness
need not consist of the given parameters. -/
theorem cm_parameter (g : Fin n → R) (hd : DepthAtLeast R n)
    (hm : (gens g Finset.univ).radical = maximalIdeal R) :
    len (gens g Finset.univ) ≠ ⊤ ∧
    mult (gens g Finset.univ) ⊥ n = l (gens g Finset.univ) ∧
    mult (gens g Finset.univ) ⊥ n = ∑ P : components R n,
      ((Module.length (Localization.AtPrime P.val)
        (Localization.AtPrime P.val)).toNat : ℝ) *
          mult (gens g Finset.univ) P.val n := by
  have hf := finite_colength _ hm.ge
  refine ⟨hf,?_,hilbert_samuel_associativity hf ?_⟩
  · simpa using parameter_multiplicity g _ (regular_parameters g hd hm) hf
  · simpa using dimBound hm

end Yau.Samuel
