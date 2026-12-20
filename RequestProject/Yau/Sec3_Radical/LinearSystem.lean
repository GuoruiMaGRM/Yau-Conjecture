import RequestProject.Yau.Basic.Setup

open MvPolynomial
noncomputable section
namespace Yau
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 600000

namespace LinearSystem
variable {K : Type*} [Field K] {q : ℕ}
    (H : Matrix (Fin q) (Fin q) K) (L : Fin q → K)

def equations (i : Fin q) : MvPolynomial (Fin q) K :=
  (∑ j, C (H i j) * X j) + C (L i)

def ideal : Ideal (MvPolynomial (Fin q) K) := Ideal.span (Set.range (equations H L))

lemma solve (hd : H.det ≠ 0) :
    H.mulVec (H⁻¹.mulVec (-L)) = -L := by
  rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),
    Matrix.one_mulVec]

/-- JDG 449–453, for any field, in particular K = ℂ(u). -/
theorem quotient (hd : H.det ≠ 0) :
    Nonempty ((MvPolynomial (Fin q) K ⧸ ideal H L) ≃ₐ[K] K) := by
  let y := H⁻¹.mulVec (-L)
  have hy : H.mulVec y = -L := solve H L hd
  let Q := MvPolynomial (Fin q) K ⧸ ideal H L
  let π := Ideal.Quotient.mkₐ K (ideal H L)
  let c := algebraMap K Q
  have he : ideal H L ≤ RingHom.ker (eval y) := by
    rw [ideal,Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    change eval y (equations H L i) = 0
    simp only [equations,map_add,map_sum,map_mul,eval_C,eval_X]
    change H.mulVec y i + L i = 0
    rw [hy,Pi.neg_apply,neg_add_cancel]
  let φ : Q →ₐ[K] K := Ideal.Quotient.liftₐ _ (aeval y) (fun _ h => he h)
  let ψ : K →ₐ[K] Q := Algebra.ofId K Q
  have hc (r : K) : π (C r) = c r := π.commutes r
  have hm : IsUnit (H.map c).det := by
    rw [show (H.map c).det = c H.det from (RingHom.map_det c H).symm]
    exact (isUnit_iff_ne_zero.mpr hd).map c
  have hinj : Function.Injective (H.map c).mulVec := by
    have hl : Function.LeftInverse (H.map c)⁻¹.mulVec (H.map c).mulVec := by
      intro v
      rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hm,Matrix.one_mulVec]
    exact hl.injective
  have hx : (fun i => π (X i)) = (fun i => c (y i)) := by
    apply hinj
    funext i
    have h : π (equations H L i) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))
    simp only [equations,map_add,map_sum,map_mul,hc] at h
    have h' := congrArg c (congrFun hy i)
    simp only [Matrix.mulVec,dotProduct,map_sum,map_mul,Pi.neg_apply,map_neg] at h'
    change (∑ j, c (H i j) * π (X j)) = ∑ j, c (H i j) * c (y j)
    exact (eq_neg_of_add_eq_zero_left h).trans h'.symm
  have hπ : (ψ.comp φ).comp π = π := by
    apply MvPolynomial.algHom_ext
    intro i
    change c (eval y (X i)) = π (X i)
    rw [eval_X]
    exact (congrFun hx i).symm
  refine ⟨AlgEquiv.ofAlgHom φ ψ ?_ ?_⟩
  · apply AlgHom.ext
    intro r
    exact φ.commutes r
  · apply AlgHom.ext
    intro z
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
    exact DFunLike.congr_fun hπ p

theorem constant_not_radical (hd : H.det ≠ 0) {a : K} (ha : a ≠ 0) :
    C a ∉ (ideal H L).radical := by
  obtain ⟨e⟩ := quotient H L hd
  rintro ⟨m,hm⟩
  have h : Ideal.Quotient.mk (ideal H L) (C a ^ m) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hm
  have he : e (Ideal.Quotient.mk (ideal H L) (C a)) = a := e.commutes a
  rw [map_pow] at h
  have h' := congrArg e h
  rw [map_pow,he,map_zero] at h'
  exact pow_ne_zero m ha h'
end LinearSystem
end Yau
