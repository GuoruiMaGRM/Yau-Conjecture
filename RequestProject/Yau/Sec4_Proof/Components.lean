import Mathlib
open DirectSum Finset
noncomputable section
namespace Yau.Components
variable {A : Type*} [CommRing A] [Algebra ℂ A] (G : ℕ → Submodule ℂ A) [GradedAlgebra G]

def pr (k : ℤ) : A →ₗ[ℂ] A :=
  if k < 0 then 0 else GradedAlgebra.proj G k.toNat
lemma pr_nat (i : ℕ) (x : A) : pr G i x = GradedAlgebra.proj G i x := by rw [pr,if_neg (by omega),Int.toNat_natCast]

lemma pr_mul {x : A} {i : ℕ} (hx : x ∈ G i) (y : A) (k : ℤ) :
    pr G (i+k) (x*y) = x * pr G k y := by
  by_cases h : k < 0
  · by_cases h' : (i : ℤ)+k < 0
    · simp [pr,h,h']
    rw [pr,if_neg h',pr,if_pos h,LinearMap.zero_apply,mul_zero,GradedAlgebra.proj_apply]
    exact coe_decompose_mul_of_left_mem_of_not_le G hx (by omega)
  rw [pr,if_neg (by omega),pr,if_neg h,GradedAlgebra.proj_apply,GradedAlgebra.proj_apply,
    coe_decompose_mul_of_left_mem_of_le G hx (by omega),
    show ((i : ℤ)+k).toNat-i = k.toNat by omega]

lemma finite_degrees [Module.Finite ℂ A] :
    ∃ S : Finset ℕ, ∀ i ∉ S, ∀ x, GradedAlgebra.proj G i x = 0 := by
  classical
  let b := Module.finBasis ℂ A
  refine ⟨univ.biUnion (fun j => (decompose G (b j)).support),fun i hi x => ?_⟩
  have h (j) : GradedAlgebra.proj G i (b j) = 0 := by
    by_contra hne
    exact hi (mem_biUnion.mpr ⟨j,mem_univ _,(GradedAlgebra.mem_support_iff G _ _).mpr hne⟩)
  conv_lhs => rw [← b.sum_repr x]
  rw [map_sum]
  exact sum_eq_zero fun j _ => by rw [map_smul,h,smul_zero]

variable (S : Finset ℕ) (hS : ∀ i ∉ S, ∀ x, GradedAlgebra.proj G i x = 0)
  (D : Derivation ℂ A A)
def part (k : ℤ) : A →ₗ[ℂ] A :=
  ∑ i ∈ S, (pr G (i+k)).comp (D.toLinearMap.comp (GradedAlgebra.proj G i))

include hS in
lemma part_apply (k : ℤ) {i : ℕ} {x : A} (hx : x ∈ G i) :
    part G S D k x = pr G (i+k) (D x) := by
  by_cases hi : i ∈ S
  · rw [part,LinearMap.sum_apply,Finset.sum_eq_single_of_mem i hi]
    · simp only [LinearMap.comp_apply,GradedAlgebra.proj_apply,decompose_of_mem_same G hx]; rfl
    · intro j _ hj
      simp only [LinearMap.comp_apply,GradedAlgebra.proj_apply,decompose_of_mem_ne G hx
        (Ne.symm hj),map_zero]
  · have h := hS i hi x
    rw [GradedAlgebra.proj_apply,decompose_of_mem_same G hx] at h
    rw [h,map_zero,map_zero,map_zero]

include hS in
lemma leibniz_part (k : ℤ) : ∀ x y,
    part G S D k (x*y) = x • part G S D k y + y • part G S D k x := by
  refine DirectSum.Decomposition.inductionOn G (by simp) ?_ ?_
  · rintro i ⟨x,hx⟩
    refine DirectSum.Decomposition.inductionOn G (by simp) ?_ ?_
    · rintro j ⟨y,hy⟩
      change part G S D k (x*y) = x • part G S D k y + y • part G S D k x
      rw [part_apply G S hS D k (SetLike.mul_mem_graded hx hy),part_apply G S hS D k hy,
        part_apply G S hS D k hx,Derivation.leibniz,map_add,smul_eq_mul,smul_eq_mul,
        smul_eq_mul,smul_eq_mul,Nat.cast_add,add_assoc,pr_mul G hx,
        show (i : ℤ)+(j+k) = j+(i+k) by omega,pr_mul G hy]
    · intro y z h1 h2
      rw [mul_add,map_add,h1,h2,map_add,smul_add,add_smul]
      abel
  · intro x z h1 h2 y
    rw [add_mul,map_add,h1,h2,map_add,smul_add,add_smul]
    abel

/-- The final remark. Each output on a homogeneous input is the appropriate
projection of the original derivation. The sum is over finitely many shifts. -/
theorem finite_decomposition [Module.Finite ℂ A] :
    ∃ (T : Finset ℤ) (E : ℤ → Derivation ℂ A A),
      (∀ k (i : ℕ) x, x ∈ G i → E k x = pr G (i+k) (D x)) ∧
      (∀ k ∉ T, E k = 0) ∧ ∀ x, ∑ k ∈ T, E k x = D x := by
  classical
  obtain ⟨S,hS⟩ := finite_degrees G
  let T := (S ×ˢ S).image (fun p => (p.2 : ℤ) - p.1)
  let E := fun k => Derivation.mk' (part G S D k) (leibniz_part G S hS D k)
  have he (k : ℤ) (i : ℕ) (x : A) (hx : x ∈ G i) :
      E k x = pr G (i+k) (D x) := part_apply G S hS D k hx
  have hz (i : ℕ) (x : A) (hx : x ∈ G i) (k : ℤ)
      (h : k ∉ S.image (fun j : ℕ => (j : ℤ)-i)) : E k x = 0 := by
    rw [he k i x hx,pr]
    split
    · rfl
    · apply hS
      intro hmem
      exact h (mem_image.mpr ⟨((i : ℤ)+k).toNat,hmem,by omega⟩)
  have hm (i : ℕ) (hi : i ∈ S) : S.image (fun j : ℕ => (j : ℤ)-i) ⊆ T := by
    intro k hk
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
    exact mem_image.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,rfl⟩
  have hout (i : ℕ) (hi : i ∉ S) (x : A) (hx : x ∈ G i) : x = 0 := by
    simpa only [GradedAlgebra.proj_apply,decompose_of_mem_same G hx] using hS i hi x
  refine ⟨T,E,he,?_,?_⟩
  · intro k hk
    apply DFunLike.ext
    refine DirectSum.Decomposition.inductionOn G (by simp) ?_ ?_
    · rintro i ⟨x,hx⟩
      change E k x = 0
      by_cases hi : i ∈ S
      · exact hz i x hx k (fun h => hk (hm i hi h))
      rw [hout i hi x hx,map_zero]
    · intro a b ha hb; rw [map_add,ha,hb,map_add]
  · refine DirectSum.Decomposition.inductionOn G (by simp) ?_ ?_
    · rintro i ⟨x,hx⟩
      change (∑ k ∈ T, E k x) = D x
      by_cases hi : i ∈ S
      · rw [← sum_subset (hm i hi) (fun k _ hk => hz i x hx k hk),sum_image
          (by intro a _ b _ h; change (a : ℤ)-i = (b : ℤ)-i at h; omega)]
        have eq (j : ℕ) : E ((j : ℤ)-i) x = GradedAlgebra.proj G j (D x) := by
          rw [he _ i x hx,show (i : ℤ)+(j-i) = j by omega,pr_nat]
        simp_rw [eq]
        have hsub : (decompose G (D x)).support ⊆ S := by
          intro j hj
          by_contra h
          exact (GradedAlgebra.mem_support_iff G _ _).mp hj (hS j h _)
        rw [← sum_subset hsub (fun j _ hj => by
          by_contra hn; exact hj ((GradedAlgebra.mem_support_iff G _ _).mpr hn))]
        exact sum_support_decompose G _
      simp [hout i hi x hx]
    · intro x y hx hy
      simp only [map_add,sum_add_distrib,hx,hy]
end Yau.Components
