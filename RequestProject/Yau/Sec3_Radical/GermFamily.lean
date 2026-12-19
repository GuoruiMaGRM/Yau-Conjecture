import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.Length
import Mathlib.Analysis.Complex.Basic
open LinearMap
namespace Yau.Germ
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
noncomputable def colength (T : Module.End ℂ V) := Module.length ℂ (V ⧸ LinearMap.range T)
lemma colength_mul (T S : Module.End ℂ V) (hT : Function.Injective T) :
    colength (T*S) = colength S + colength T := by
  let U := LinearMap.range (T*S)
  let f := (LinearMap.range S).liftQ (U.mkQ.comp T) (by
    rintro _ ⟨v,rfl⟩
    exact Submodule.Quotient.mk_eq_zero _ |>.mpr ⟨v,rfl⟩)
  have h : U ≤ LinearMap.range T := by
    rintro _ ⟨v,rfl⟩
    exact ⟨S v,rfl⟩
  let g := Submodule.factor h
  apply Module.length_eq_add_of_exact f g
  · rw [← LinearMap.ker_eq_bot,eq_bot_iff]
    intro x hx
    obtain ⟨v,rfl⟩ := Submodule.mkQ_surjective _ x
    change U.mkQ (T v) = 0 at hx
    obtain ⟨w,hw⟩ := (Submodule.Quotient.mk_eq_zero U).mp hx
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨w,hT hw⟩
  · exact Submodule.factor_surjective h
  · intro x
    obtain ⟨v,rfl⟩ := U.mkQ_surjective x
    constructor
    · intro hv
      obtain ⟨w,rfl⟩ := (Submodule.Quotient.mk_eq_zero (LinearMap.range T)).mp hv
      exact ⟨(LinearMap.range S).mkQ w,rfl⟩
    · rintro ⟨y,hy⟩
      obtain ⟨w,rfl⟩ := (LinearMap.range S).mkQ_surjective y
      rw [← hy]
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨w,rfl⟩
end Yau.Germ
open Filter Topology
namespace Yau.Germ
variable {n : ℕ}

/-- The analytic-family assertion on representatives. The radical identity is
an identity of germs: its neighbourhood is independent of the parameter. -/
theorem critical_section {E : Type*} [TopologicalSpace E] [Zero E]
    (f a : E → ℂ) (g b : Fin n → E → ℂ) (Y : Finset (Fin n))
    (hf : f 0 = 0) (hg : ∀ᶠ x in 𝓝 (0 : E), (∀ i, g i x = 0) ↔ x = 0)
    (hb : ∀ᶠ x in 𝓝 (0 : E), ∀ i ∈ Y, b i x = 0)
    (k : ℕ) (c : Fin n → E → ℂ)
    (ha : ∀ᶠ x in 𝓝 (0 : E), a x ^ k = ∑ i ∈ Y, c i x * g i x) :
    ∀ᶠ x in 𝓝 (0 : E), ∀ t : ℂ,
      ((∀ i, g i x + 2 * t * a x * b i x = 0) ↔ x = 0) ∧
      (x = 0 → f x + t * a x ^ 2 = 0) := by
  classical
  filter_upwards [hg,hb,ha] with x hx hbx hax
  intro t
  have az (h : ∀ i ∈ Y, g i x = 0) : a x = 0 := by
    apply eq_zero_of_pow_eq_zero (n := k)
    rw [hax]
    exact Finset.sum_eq_zero fun i hi => by rw [h i hi,mul_zero]
  have a0 (h : x = 0) : a x = 0 := az fun i _ => hx.mpr h i
  refine ⟨⟨fun h => ?_,fun h i => ?_⟩,fun h => ?_⟩
  · have he := az fun i hi => by simpa [hbx i hi] using h i
    exact hx.mp fun i => by simpa [he] using h i
  · simp [a0 h,hx.mpr h i]
  · rw [a0 h,h,hf]; norm_num
end Yau.Germ
open scoped ENat
namespace Yau.Germ
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
lemma pow_length (T : Module.End ℂ V) (hT : Function.Injective T) (n : ℕ) :
    colength (T^n) = n * colength T := by
  induction n with
  | zero => simp [colength,Module.length_quotient]; exact LinearMap.range_eq_top.mpr Function.surjective_id
  | succ n ih => rw [pow_succ',colength_mul _ _ hT,ih,Nat.cast_succ,add_mul,one_mul]
lemma growth {a b : ℕ∞} (k : ℕ) (h : ∀ n : ℕ, n * a ≤ ((n+k : ℕ) : ℕ∞) * b) :
    a ≤ b := by
  induction b using ENat.recTopCoe with
  | top => exact le_top
  | coe b =>
    have ha : a ≠ ⊤ := by
      have ht := h 1
      rw [Nat.cast_one,one_mul,← ENat.coe_mul] at ht
      exact (lt_of_le_of_lt ht (ENat.coe_lt_top _)).ne
    lift a to ℕ using ha
    have he := h (k*b+1)
    rw [← ENat.coe_mul,← ENat.coe_mul,ENat.coe_le_coe] at he
    rw [ENat.coe_le_coe]
    by_contra! hc
    have ht := Nat.mul_le_mul_left (k*b+1) (show b+1 ≤ a from hc)
    rw [Nat.mul_add,mul_one] at ht
    rw [Nat.add_mul (k*b+1) k b] at he
    omega

lemma colength_le (T S : Module.End ℂ V) (hT : Function.Injective T)
    (hS : Function.Injective S) (hc : Commute T S) (hn : IsNilpotent (S-T)) :
    colength T ≤ colength S := by
  obtain ⟨k,hk⟩ := hn
  apply growth k
  intro n
  rw [← pow_length T hT,← pow_length S hS,colength,colength,Module.length_quotient,
    Module.length_quotient]
  apply Order.coheight_anti
  have hd : T^n ∣ S^(n+k) := by
    have he := (hc.sub_right (Commute.refl T)).add_pow (n+k)
    rw [add_sub_cancel] at he
    rw [he]
    apply Finset.dvd_sum
    intro i _
    by_cases hi : n ≤ i
    · rw [show i = n+(i-n) by omega,pow_add, mul_assoc,mul_assoc]
      exact dvd_mul_right _ _
    · have h0 : (S-T)^(n+k-i) = 0 := by
        rw [show n+k-i = k+(n-i) by omega,pow_add,hk,zero_mul]
      rw [h0,mul_zero,zero_mul]
      exact dvd_zero _
  obtain ⟨U,hU⟩ := hd
  rw [hU]
  rintro _ ⟨v,rfl⟩
  exact ⟨U v,rfl⟩

theorem colength_eq (T S : Module.End ℂ V) (hT : Function.Injective T)
    (hS : Function.Injective S) (hc : Commute T S) (hn : IsNilpotent (S-T)) :
    colength T = colength S := by
  apply le_antisymm (colength_le T S hT hS hc hn)
  apply colength_le S T hS hT hc.symm
  rw [← neg_sub S T]
  obtain ⟨k,hk⟩ := hn
  exact ⟨k,by rw [neg_pow,hk,mul_zero]⟩
end Yau.Germ

namespace Yau.Germ
variable {A : Type*} [CommRing A] [Algebra ℂ A]
noncomputable def size (I : Ideal A) := Module.length ℂ (A ⧸ I)
def regularMod (I : Ideal A) (x : A) := ∀ b : A, x * b ∈ I → b ∈ I

lemma mul_inj (I : Ideal A) (x : A) (hx : regularMod I x) :
    Function.Injective (Algebra.lmul ℂ (A ⧸ I) (Ideal.Quotient.mk I x)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro r hr
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective r
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply hx
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_mul]
  exact hr

lemma size_add (I : Ideal A) (x : A) :
    size (I ⊔ Ideal.span {x}) =
    colength (Algebra.lmul ℂ (A ⧸ I) (Ideal.Quotient.mk I x)) := by
  let P := (Ideal.span {x}).map (Ideal.Quotient.mkₐ ℂ I)
  have he : LinearMap.range (Algebra.lmul ℂ (A ⧸ I) (Ideal.Quotient.mk I x)) =
      P.restrictScalars ℂ := by
    ext z
    change (∃ y, Ideal.Quotient.mk I x * y = z) ↔ z ∈ P
    unfold P
    rw [Ideal.map_span,Set.image_singleton,Ideal.mem_span_singleton]
    exact exists_congr fun y => eq_comm
  rw [colength,he]
  exact (DoubleQuot.quotQuotEquivQuotSupₐ ℂ I (Ideal.span {x})).toLinearEquiv.length_eq.symm

theorem replace_one (I : Ideal A) (x y : A) (hx : regularMod I x) (hy : regularMod I y)
    (hn : y-x ∈ I.radical) : size (I ⊔ Ideal.span {x}) = size (I ⊔ Ideal.span {y}) := by
  rw [size_add,size_add]
  apply colength_eq _ _ (mul_inj _ _ hx) (mul_inj _ _ hy)
  · exact (Commute.all _ _).map (Algebra.lmul ℂ (A ⧸ I))
  · obtain ⟨k,hk⟩ := hn
    refine ⟨k,?_⟩
    rw [← map_sub,← map_sub,← map_pow,← map_pow,Ideal.Quotient.eq_zero_iff_mem.mpr hk,map_zero]
end Yau.Germ
