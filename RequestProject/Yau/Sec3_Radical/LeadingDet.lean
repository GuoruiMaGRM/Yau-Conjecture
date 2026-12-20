import Mathlib
import RequestProject.Yau.Sec3_Radical.FormalHessian
set_option maxHeartbeats 1200000
open Matrix Filter Topology
noncomputable section
namespace Yau.Pencil
variable {q p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
abbrev V (q : ℕ) := Fin q → ℂ
abbrev Mat (q : ℕ) := Matrix (Fin q) (Fin q) ℂ

def gram (M : Mat q) (u : ι → V q) : Matrix ι ι ℂ :=
  Matrix.of fun i j => u i ⬝ᵥ (M *ᵥ u j)
lemma bound (M : Mat q) (u : ι → V q) (h : (gram M u).det ≠ 0) :
    Fintype.card ι ≤ M.rank := by
  let U : Matrix ι (Fin q) ℂ := Matrix.of u
  have he : gram M u = U * (M * Uᵀ) := by
    ext i j
    rfl
  rw [← rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)),he]
  exact (rank_mul_le_right _ _).trans (rank_mul_le_left _ _)

def extend (u : ι → V q) (v : V q) : ι ⊕ Unit → V q := Sum.elim u (fun _ => v)
def divided (M N : Mat q) (u : ι → V q) (v : V q) (t : ℂ) :
    Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ :=
  Matrix.of fun i j => Sum.elim
    (fun a => u a ⬝ᵥ ((M + t • N) *ᵥ extend u v j))
    (fun _ => v ⬝ᵥ (N *ᵥ extend u v j)) i

lemma factor_row (M N : Mat q) (u : ι → V q) (v : V q)
    (hs : Mᵀ = M) (hv : M *ᵥ v = 0) (t : ℂ) :
    (gram (M + t • N) (extend u v)).det = t * (divided M N u v t).det := by
  let r : ι ⊕ Unit → ℂ := Sum.elim (fun _ => 1) (fun _ => t)
  have he : gram (M + t • N) (extend u v) =
      Matrix.of fun i j => r i * divided M N u v t i j := by
    ext i j
    cases i with
    | inl a => simp [gram,extend,divided,r]
    | inr b =>
      have hz : v ᵥ* M = 0 := by rw [← mulVec_transpose,hs,hv]
      simp [gram,divided,r,extend,add_mulVec,smul_mulVec,dotProduct_add,
        dotProduct_smul, dotProduct_mulVec,hz]
  rw [he,det_mul_column]
  simp [Fintype.prod_sum_type,r]

lemma first_coefficient (M N : Mat q) (u : ι → V q) (v : V q)
    (hv : M *ᵥ v = 0) :
    (divided M N u v 0).det = (gram M u).det * (v ⬝ᵥ (N *ᵥ v)) := by
  let C : Matrix Unit ι ℂ := Matrix.of fun _ j => v ⬝ᵥ (N *ᵥ u j)
  let D : Matrix Unit Unit ℂ := Matrix.of fun _ _ => v ⬝ᵥ (N *ᵥ v)
  have he : divided M N u v 0 = fromBlocks (gram M u) 0 C D := by
    ext i j
    cases i <;> cases j <;> simp [divided,extend,gram,C,D,hv]
  rw [he,det_fromBlocks_zero₁₂,det_unique D]
  rfl

lemma kernel_quad (M N : Mat q) (u : ι → V q) (v : V q)
    (hs : Mᵀ = M) (hv : M *ᵥ v = 0) (hu : (gram M u).det ≠ 0)
    (ht : ∀ t : ℂ, (gram (M + t • N) (extend u v)).det = 0) :
    v ⬝ᵥ (N *ᵥ v) = 0 := by
  have hc : Continuous (fun t : ℂ => (divided M N u v t).det) := by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    cases i <;> simp only [divided,of_apply,Sum.elim_inl,Sum.elim_inr,
      dotProduct,mulVec,add_apply,smul_apply,smul_eq_mul] <;> fun_prop
  by_contra hn
  have hne : (divided M N u v 0).det ≠ 0 := by
    rw [first_coefficient M N u v hv]; exact mul_ne_zero hu hn
  have hnear := hc.continuousAt.eventually_ne hne
  obtain ⟨t,ht0,hd⟩ := (eventually_mem_nhdsWithin.and
    (hnear.filter_mono (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ)))).exists
  exact mul_ne_zero (show t ≠ 0 from ht0) hd ((factor_row M N u v hs hv t).symm.trans (ht t))

/-- Restriction of a symmetric form to a complement of its kernel. -/
theorem nonsingular_part (M : Mat q) (hs : Mᵀ = M) :
    ∃ (r : ℕ) (u : Fin r → V q), r = M.rank ∧ (gram M u).det ≠ 0 := by
  classical
  let K := LinearMap.ker M.mulVecLin
  obtain ⟨U,hU⟩ := Submodule.exists_isCompl K
  let r := Module.finrank ℂ U
  let b := Module.finBasis ℂ U
  let u : Fin r → V q := fun i => b i
  have hr : r = M.rank := Nat.add_right_cancel
    ((Submodule.finrank_add_eq_of_isCompl hU.symm).trans
      (LinearMap.finrank_range_add_finrank_ker M.mulVecLin).symm)
  refine ⟨r,u,hr,?_⟩
  intro h
  obtain ⟨c,hc,hg⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  let v : U := ∑ j, c j • b j
  have hv : (v : V q) = ∑ j, c j • u j := by simp [v,u]
  have hu (i : Fin r) : u i ⬝ᵥ (M *ᵥ (v : V q)) = 0 := by
    rw [hv]
    change u i ⬝ᵥ M.mulVecLin (∑ j, c j • u j) = 0
    rw [map_sum,dotProduct_sum]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (congrFun hg i)
    rw [map_smul,dotProduct_smul,smul_eq_mul,mul_comm]
    rfl
  have hall (x : V q) : x ⬝ᵥ (M *ᵥ (v : V q)) = 0 := by
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp
      (show x ∈ K ⊔ U by rw [hU.sup_eq_top]; trivial)
    have hy' : M *ᵥ y = 0 := hy
    rw [add_dotProduct,dotProduct_mulVec,← mulVec_transpose,hs,hy',zero_dotProduct,zero_add]
    have hz' : z = ∑ j, b.repr ⟨z,hz⟩ j • u j := by
      simpa only [map_sum,map_smul,Submodule.subtype_apply,u] using congrArg U.subtype (b.sum_repr ⟨z,hz⟩).symm
    rw [hz',sum_dotProduct]
    exact Finset.sum_eq_zero fun j _ => by rw [smul_dotProduct,hu,smul_zero]
  have hk : (v : V q) ∈ K := by
    change M *ᵥ (v : V q) = 0
    funext i
    simpa using hall (Pi.single i 1)
  have hv0 : v = 0 := Subtype.ext (Submodule.disjoint_def.mp hU.disjoint _ hk v.property)
  exact hc (funext (Fintype.linearIndependent_iff.mp b.linearIndependent c hv0))

/-- Choose a member of maximal matrix rank, then test the full pencil
through it in an arbitrary direction of the linear system. -/
theorem invertible_member (A : Fin p → Mat q) (hs : ∀ i, (A i)ᵀ = A i)
    (h0 : ∀ v : V q, (∀ i, v ⬝ᵥ (A i *ᵥ v) = 0) → v = 0) :
    ∃ z : V p, (∑ i, z i • A i).det ≠ 0 := by
  classical
  let B := fun z : V p => ∑ i, z i • A i
  let P := fun e : ℕ => ∃ z : V p, (B z).rank = e
  have hb (y : V p) : (B y).rank ≤ q := by simpa using (B y).rank_le_card_width
  let e := Nat.findGreatest P q
  obtain ⟨z,hz⟩ := (show P e from Nat.findGreatest_spec (hb 0) ⟨0,rfl⟩)
  have hm (y : V p) : (B y).rank ≤ (B z).rank := by
    rw [hz]; exact Nat.le_findGreatest (hb y) ⟨y,rfl⟩
  have hsym : (B z)ᵀ = B z := by simp [B,transpose_sum,hs]
  obtain ⟨r,u,hr,hu⟩ := nonsingular_part (B z) hsym
  refine ⟨z,?_⟩
  change (B z).det ≠ 0
  intro h
  obtain ⟨v,hv,hk⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have hdir (y : V p) : v ⬝ᵥ (B y *ᵥ v) = 0 := by
    apply kernel_quad _ _ u _ hsym hk hu
    intro t
    by_contra hn
    have he : B (z + t • y) = B z + t • B y := by
      simp [B,add_smul,Finset.sum_add_distrib,Finset.smul_sum,SemigroupAction.mul_smul]
    have ht := hm (z + t • y)
    rw [he] at ht
    have hle := (bound _ _ hn).trans ht
    simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_unit] at hle
    omega
  apply hv
  apply h0
  intro i
  simpa [B,Pi.single_apply,ite_smul] using hdir (Pi.single i 1)
end Yau.Pencil
end
open MvPolynomial Finsupp Filter Topology
noncomputable section
namespace Yau.Germ
variable {p q : ℕ}
def linPart (f : PS p) : MvPolynomial (Fin p) ℂ :=
  ∑ i, C (MvPowerSeries.coeff (single i 1) f) * X i
lemma linCoeff (f : PS p) (d : Fin p →₀ ℕ) :
    coeff d (linPart f) = if d.degree = 1 then MvPowerSeries.coeff d f else 0 := by
  classical
  simp only [linPart,coeff_sum,coeff_C_mul,coeff_X']
  split
  next h =>
    obtain ⟨i,rfl⟩ := (show d ∈ Set.range (fun i : Fin p => single i (1 : ℕ)) by
      rw [range_single_one]; exact h)
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      have hn : single j (1 : ℕ) ≠ single i 1 := by
        intro he
        have := DFunLike.congr_fun he j
        simp [hj] at this
      simp [hn]
    · simp
  next h =>
    apply Finset.sum_eq_zero
    intro j _
    have hn : single j (1 : ℕ) ≠ d := by rintro rfl; simp at h
    simp [hn]

lemma lowest_prod (s : Finset (Fin q)) (f : Fin q → PS p)
    (h : ∀ i, MvPowerSeries.coeff 0 (f i) = 0) (d : Fin p →₀ ℕ) :
    (d.degree < s.card → MvPowerSeries.coeff d (∏ i ∈ s, f i) = 0) ∧
    coeff d (∏ i ∈ s, linPart (f i)) =
      if d.degree = s.card then MvPowerSeries.coeff d (∏ i ∈ s, f i) else 0 := by
  classical
  induction s using Finset.induction_on generalizing d with
  | empty =>
    by_cases hd : d = 0 <;> simp [MvPowerSeries.coeff_one,coeff_one,hd,eq_comm]
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi,Finset.prod_insert hi,Finset.prod_insert hi,
      MvPowerSeries.coeff_mul,coeff_mul]
    constructor
    · intro hd
      apply Finset.sum_eq_zero
      rintro ⟨a,b⟩ hab
      rw [Finset.mem_antidiagonal] at hab
      change a+b = d at hab
      subst d
      rw [map_add] at hd
      by_cases ha : a.degree = 0
      · rw [degree_eq_zero_iff] at ha; simp [ha,h]
      exact mul_eq_zero_of_right _ ((ih b).1 (by omega))
    · split
      next hd =>
        apply Finset.sum_congr rfl
        rintro ⟨a,b⟩ hab
        rw [Finset.mem_antidiagonal] at hab
        change a+b = d at hab
        subst d
        rw [map_add] at hd
        dsimp only
        rw [linCoeff,(ih b).2]
        by_cases ha : a.degree = 1
        · rw [if_pos ha,if_pos (show b.degree = s.card by omega)]
        rw [if_neg ha,zero_mul]
        by_cases hz : a.degree = 0
        · rw [degree_eq_zero_iff] at hz; simp [hz,h]
        rw [(ih b).1 (by omega),mul_zero]
      next hd =>
        apply Finset.sum_eq_zero
        rintro ⟨a,b⟩ hab
        rw [Finset.mem_antidiagonal] at hab
        change a+b = d at hab
        subst d
        rw [map_add] at hd
        dsimp only
        rw [linCoeff,(ih b).2]
        by_cases ha : a.degree = 1
        · rw [if_neg (show b.degree ≠ s.card by omega),mul_zero]
        rw [if_neg ha,zero_mul]

/-- Exactly the degree q part of det H, coefficient by coefficient. -/
theorem det_initial (H : Matrix (Fin q) (Fin q) (PS p))
    (h : ∀ i j, MvPowerSeries.coeff 0 (H i j) = 0) (d : Fin p →₀ ℕ) :
    coeff d (H.map linPart).det =
      if d.degree = q then MvPowerSeries.coeff d H.det else 0 := by
  rw [Matrix.det_apply',Matrix.det_apply',coeff_sum,map_sum]
  have term (σ : Equiv.Perm (Fin q)) :=
    (lowest_prod Finset.univ (fun i => H (σ i) i) (fun i => h _ _) d).2
  simp only [Finset.card_univ,Fintype.card_fin] at term
  have he (m : ℤ) (x : MvPolynomial (Fin p) ℂ) :
      coeff d ((m : MvPolynomial (Fin p) ℂ) * x) = (m : ℂ) * coeff d x := by
    rw [← map_intCast (C : ℂ →+* MvPolynomial (Fin p) ℂ),coeff_C_mul]
  have hf (m : ℤ) (x : PS p) :
      MvPowerSeries.coeff d ((m : PS p) * x) = (m : ℂ) * MvPowerSeries.coeff d x := by
    rw [← map_intCast (MvPowerSeries.C : ℂ →+* PS p),MvPowerSeries.coeff_C_mul]
  simp only [Matrix.map_apply,he,hf,term]
  split <;> simp_all only [ite_true,ite_false,mul_zero,Finset.sum_const_zero]

def linearMatrices (H : Matrix (Fin q) (Fin q) (PS p)) (i : Fin p) : Pencil.Mat q :=
  H.map (MvPowerSeries.coeff (single i 1))

theorem hessian_by_rank (H : Matrix (Fin q) (Fin q) (PS p))
    (hs : ∀ a b, H a b = H b a) (h : ∀ i j, MvPowerSeries.coeff 0 (H i j) = 0)
    (hiso : ∀ᶠ v in 𝓝 (0 : Fin q → ℂ), (∀ i, quad H i v = 0) → v = 0) :
    (H.map linPart).det ≠ 0 ∧ H.det ≠ 0 := by
  have symm (i : Fin p) : (linearMatrices H i).transpose = linearMatrices H i := by
    ext a b; simp only [linearMatrices,Matrix.transpose_apply,Matrix.map_apply,hs b a]
  have hz (v : Pencil.V q) (hv : ∀ i, dotProduct v ((linearMatrices H i).mulVec v) = 0) :
      v = 0 := by
    have ht : Tendsto (fun t : ℂ => t • v) (𝓝[≠] 0) (𝓝 0) := by
      have he : Tendsto (fun t : ℂ => t • v) (𝓝 0) (𝓝 ((0 : ℂ) • v)) :=
        tendsto_id.smul tendsto_const_nhds
      rw [zero_smul] at he
      exact he.mono_left nhdsWithin_le_nhds
    obtain ⟨t,ht0,htv⟩ := (eventually_mem_nhdsWithin.and (ht.eventually hiso)).exists
    apply (smul_eq_zero.mp (htv ?_)).resolve_left ht0
    intro i
    rw [← mul_zero (t*t),← hv i,quad]
    simp only [dotProduct,Matrix.mulVec,linearMatrices,Matrix.map_apply,Finset.mul_sum,
      Pi.smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
  obtain ⟨z,hz'⟩ := Pencil.invertible_member (linearMatrices H) symm hz
  have hL : (H.map linPart).det ≠ 0 := by
    intro he
    have he' := congrArg (eval z) he
    rw [RingHom.map_det,map_zero] at he'
    apply hz'
    rw [← he']
    congr 1
    ext a b
    simp [RingHom.mapMatrix_apply,Matrix.sum_apply,linearMatrices,linPart,mul_comm]
  refine ⟨hL,fun he => hL ?_⟩
  ext d
  simp [det_initial H h,he]
end Yau.Germ
end
