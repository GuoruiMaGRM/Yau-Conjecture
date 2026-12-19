import RequestProject.Yau.CommAlg.CohenMacaulay
import RequestProject.Yau.Appendix.Isolated
import RequestProject.Yau.Sec3_Radical.SeriesRegular
import RequestProject.Yau.CommAlg.Parameters
import RequestProject.Yau.Sec3_Radical.FormalHessian
import RequestProject.Yau.Appendix.AnalyticMilnor

open MvPowerSeries IsLocalRing RingTheory.Sequence
set_option maxHeartbeats 1200000
noncomputable section
namespace Yau.Germ
variable {n : ℕ} {A : Type*} [CommRing A]
noncomputable def size {A : Type*} [CommRing A] [Algebra ℂ A] (I : Ideal A) := Module.length ℂ (A ⧸ I)
def jac (g : Fin n → A) := Ideal.span (Set.range g)
def pert (g b : Fin n → A) (a : A) (s : Finset (Fin n)) (j : Fin n) :=
  g j + a * (if j ∈ s then b j else 0)

lemma same_radical (g b : Fin n → A) (a : A) (Y : Set (Fin n))
    (ha : a ∈ (Ideal.span (g '' Y)).radical) (hb : ∀ i ∈ Y, b i = 0)
    (s : Finset (Fin n)) : (jac (pert g b a s)).radical = (jac g).radical := by
  have hK (u : Fin n → A) (hu : ∀ i ∈ Y, u i = g i) : a ∈ (jac u).radical := by
    refine Ideal.radical_mono (show Ideal.span (g '' Y) ≤ jac u from ?_) ha
    apply Ideal.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact Ideal.subset_span ⟨i,hu i hi⟩
  have h0 := hK g (fun _ _ => rfl)
  have h1 := hK (pert g b a s) (fun i hi => by simp [pert,hb i hi])
  apply le_antisymm
  · rw [Ideal.radical_le_radical_iff,jac,Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    exact Ideal.add_mem _ (Ideal.le_radical (Ideal.subset_span ⟨i,rfl⟩))
      (Ideal.mul_mem_right _ _ h0)
  · rw [Ideal.radical_le_radical_iff,jac,Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    have e : pert g b a s i ∈ (jac (pert g b a s)).radical :=
      Ideal.le_radical (Ideal.subset_span ⟨i,rfl⟩)
    simpa [pert] using Ideal.sub_mem _ e
      (Ideal.mul_mem_right (if i ∈ s then b i else 0) _ h1)

/-- Extend to an arbitrary parameter algebra. The parameter need not
specialize to a complex scalar. -/
theorem family_radical {B : Type*} [CommRing B] (φ : A →+* B) (t : B)
    (g b : Fin n → A) (a : A) (Y : Set (Fin n))
    (ha : a ∈ (Ideal.span (g '' Y)).radical) (hb : ∀ i ∈ Y, b i = 0) :
    (jac (fun i => φ (g i) + φ a * (2 * t * φ (b i)))).radical =
      ((jac g).map φ).radical := by
  have hr := Ideal.map_radical_le φ (Ideal.mem_map_of_mem φ ha)
  rw [Ideal.map_span,← Set.image_comp] at hr
  have he := same_radical (φ ∘ g) (fun i => 2 * t * φ (b i)) (φ a) Y hr
    (fun i h => by simp [hb i h]) Finset.univ
  unfold pert at he
  simpa only [Finset.mem_univ,if_true,jac,Ideal.map_span,Set.range_comp,
    Function.comp_apply] using he

lemma jac_split (g : Fin n → A) (i : Fin n) :
    jac g = Ideal.span (g '' {j | j ≠ i}) ⊔ Ideal.span {g i} := by
  rw [jac,← Ideal.span_union]
  congr 1
  ext x
  constructor
  · rintro ⟨j,rfl⟩
    by_cases e : j = i
    · subst j; exact Or.inr rfl
    exact Or.inl ⟨j,e,rfl⟩
  · rintro (⟨j,_,rfl⟩|h)
    · exact ⟨j,rfl⟩
    exact ⟨i, (Set.mem_singleton_iff.mp h).symm⟩

end Yau.Germ
namespace Yau.Germ
open Yau.Samuel
variable {R : Type*} [CommRing R] [Algebra ℂ R]
lemma cut_base (I : Ideal R) (x : R) :
    size I = size (col I x) + size (I ⊔ Ideal.span {x}) := by
  let J := I ⊔ Ideal.span {x}
  let f : R →ₗ[R] (R ⧸ I) := I.mkQ.comp (LinearMap.mulRight R x)
  have hker : col I x = LinearMap.ker f := by
    ext a
    exact mem_col.trans Ideal.Quotient.eq_zero_iff_mem.symm
  let g := (col I x).liftQ f hker.le
  let π := Submodule.mapQ I J (LinearMap.id : R →ₗ[R] R) (show I ≤ J from le_sup_left)
  apply Module.length_eq_add_of_exact (g.restrictScalars ℂ) (π.restrictScalars ℂ)
  · change Function.Injective g
    apply (injective_iff_map_eq_zero g).mpr
    intro a ha
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hker.ge ha)
  · intro b
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨Ideal.Quotient.mk I b,rfl⟩
  · intro a
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
    change Ideal.Quotient.mk J a = 0 ↔ ∃ b, g b = Ideal.Quotient.mk I a
    rw [Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro ha
      obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp ha
      obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp hw
      refine ⟨Ideal.Quotient.mk (col I x) b,?_⟩
      change Ideal.Quotient.mk I (b*x) = _
      rw [map_add,Ideal.Quotient.eq_zero_iff_mem.mpr hu,zero_add,mul_comm]
    · rintro ⟨b,hb⟩
      obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective b
      change Ideal.Quotient.mk I (b*x) = Ideal.Quotient.mk I a at hb
      have ht : b*x - a ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub,hb,sub_self])
      have hx : b*x ∈ J := J.mul_mem_left b ((le_sup_right : Ideal.span {x} ≤ I ⊔ Ideal.span {x}) (Ideal.subset_span (Set.mem_singleton x)))
      simpa using J.sub_mem hx (show b*x-a ∈ J from (le_sup_left : I ≤ J) ht)


lemma compare_base [IsNoetherianRing R] [IsLocalRing R]
    (hc : ∀ a : R, ∃ c : ℂ, a - algebraMap ℂ R c ∈ maximalIdeal R)
    (I : Ideal R) (h : maximalIdeal R ≤ I.radical) : size I = len I ∧ len I ≠ ⊤ := by
  induction I using IsNoetherian.induction with
  | _ I ih =>
    by_cases hi : I = ⊤
    · subst I; simp [size,len,Module.length_eq_zero]
    obtain ⟨x,hx,hj⟩ := chain_step I hi
    have he : col I x = maximalIdeal R :=
      le_antisymm (le_maximalIdeal hx.ne_top)
        (h.trans ((Ideal.radical_mono (incl I x)).trans hx.isRadical))
    have hp : len (maximalIdeal R) = 1 :=
      Module.length_eq_one_iff.mpr (isSimpleModule_iff_isCoatom.mpr (maximalIdeal.isMaximal R).out)
    have hu : size (maximalIdeal R) = 1 := by
      let f := Algebra.linearMap ℂ (R ⧸ maximalIdeal R)
      have hs : Function.Surjective f := by
        intro y
        obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective y
        obtain ⟨c,hc'⟩ := hc a
        exact ⟨c,(Ideal.Quotient.eq.mpr hc').symm⟩
      have hi' : Function.Injective f := (algebraMap ℂ (R ⧸ maximalIdeal R)).injective
      exact (LinearEquiv.ofBijective f ⟨hi',hs⟩).length_eq.symm.trans (Module.length_eq_one _ _)
    obtain ⟨hs,ht⟩ := ih _ hj (h.trans (Ideal.radical_mono hj.le))
    rw [cut_base I x,cut I x,he,hp,hu,hs,finite_add]
    simp [ht]

variable {n : ℕ}
lemma formal_max (g : Fin n → Series n) (hg : ∀ i, g i ∈ maximalIdeal (Series n))
    (hi : ∀ i, X i ∈ (jac g).radical) : (jac g).radical = maximalIdeal (Series n) := by
  apply le_antisymm
  · exact (Ideal.radical_mono (show jac g ≤ maximalIdeal (Series n) from
      Ideal.span_le.mpr (Set.range_subset_iff.mpr hg))).trans
        (inferInstance : (maximalIdeal (Series n)).IsPrime).isRadical
  have hX : Ideal.span ((X : Fin n → Series n) '' Set.univ) ≤ (jac g).radical := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j,_,rfl⟩
    exact hi j
  intro f hf
  apply hX
  apply (mem_variables _ _).mpr
  intro a ha
  have e : a = 0 := Finsupp.ext fun j => ha j (Set.mem_univ _)
  rw [e,coeff_zero_eq_constantCoeff]
  change ¬ IsUnit f at hf
  simpa [MvPowerSeries.isUnit_iff_constantCoeff] using hf

lemma formal_regular (g : Fin n → Series n) (hg : ∀ i, g i ∈ maximalIdeal (Series n))
    (hi : ∀ i, X i ∈ (jac g).radical) :
    PermReg ⊥ g Finset.univ := by
  classical
  letI := series_noetherian n
  apply regular_parameters g
  · refine ⟨(List.finRange n).map X,by simp,?_,coords_regular⟩
    intro r hr
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hr
    exact coords_max j
  · simpa [gens,jac] using formal_max g hg hi

omit [Algebra ℂ R] in
lemma map_gens {S : Type*} [CommRing S] (φ : R →+* S) (g : Fin n → R)
    (s : Finset (Fin n)) : (gens g s).map φ = gens (φ ∘ g) s := by
  rw [gens,gens,Ideal.map_span,Set.image_image]; rfl

omit [Algebra ℂ R] in
lemma split_gens (g : Fin n → R) (s : Finset (Fin n)) :
    gens g s ⊔ gens g sᶜ = jac g := by
  rw [gens,gens,← Ideal.span_union,← Set.image_union,Finset.coe_compl,
    Set.union_compl_self,Set.image_univ]; rfl

omit [Algebra ℂ R] in
lemma descend (g : Fin n → R) (s : Finset (Fin n)) (h : PermReg ⊥ g Finset.univ) :
    PermReg ⊥ (Ideal.Quotient.mk (gens g s) ∘ g) sᶜ := by
  let I := gens g s
  let φ := Ideal.Quotient.mk I
  intro i hi t ht hne
  rw [bot_sup_eq,← map_gens]
  intro a ha
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
  have he : ((gens g t).map φ).comap φ = gens g (t ∪ s) := by
    rw [Ideal.comap_map_of_surjective' φ Ideal.Quotient.mk_surjective,
        show RingHom.ker φ = I from Ideal.mk_ker]
    simp [I,gens,Set.image_union,Ideal.span_union]
  rw [mem_col,Function.comp_apply,← map_mul] at ha
  change a * g i ∈ ((gens g t).map φ).comap φ at ha
  change a ∈ ((gens g t).map φ).comap φ
  rw [he] at ha ⊢
  have hh := h i (Finset.mem_univ _) (t ∪ s) (Finset.subset_univ _)
    (by simp [hne,Finset.mem_compl.mp hi])
  rw [bot_sup_eq] at hh
  exact hh (mem_col.mpr ha)

lemma compare_jac [IsNoetherianRing R] [IsLocalRing R]
    (hc : ∀ a : R, ∃ c : ℂ, a - algebraMap ℂ R c ∈ maximalIdeal R)
    (g f : Fin n → R) (s : Finset (Fin n)) (hs : ∀ i ∈ s, g i = f i)
    (hg : PermReg ⊥ g Finset.univ) (hf : PermReg ⊥ f Finset.univ)
    (hg' : (jac g).radical = maximalIdeal R) (hf' : (jac f).radical = maximalIdeal R)
    (he : ∀ i, g i - f i ∈ (gens g s).radical) :
    size (jac g) = size (jac f) := by
  let I := gens g s
  let φ := Ideal.Quotient.mk I
  have hI : I = gens f s := congrArg Ideal.span (Set.image_congr (show Set.EqOn g f s from hs))
  have hl : I ≤ jac g := (split_gens g s) ▸ le_sup_left
  have hm : I ≤ maximalIdeal R := hl.trans (Ideal.le_radical.trans hg'.le)
  haveI : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr
    (ne_of_lt (lt_of_le_of_lt hm (maximalIdeal.isMaximal _).out.1.lt_top))
  haveI := IsLocalRing.of_surjective' φ Ideal.Quotient.mk_surjective
  have hmax : (maximalIdeal R).map φ = maximalIdeal (R ⧸ I) :=
    eq_maximalIdeal (Ideal.IsMaximal.map_of_surjective_of_ker_le
      Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hm))
  have hc' : ∀ a : R ⧸ I, ∃ c : ℂ, a - algebraMap ℂ (R ⧸ I) c ∈ maximalIdeal (R ⧸ I) := by
    intro a
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨c,hc''⟩ := hc a
    refine ⟨c,?_⟩
    rw [← hmax]
    have hu := Ideal.mem_map_of_mem φ hc''
    rw [map_sub] at hu
    exact hu
  have bridge (u : Fin n → R) (hu : I = gens u s) (hm' : (jac u).radical = maximalIdeal R) :
      (gens (φ ∘ u) sᶜ).radical = maximalIdeal (R ⧸ I) ∧
      size (jac u) = len (gens (φ ∘ u) sᶜ) ∧ len (gens (φ ∘ u) sᶜ) ≠ ⊤ := by
    have hu' : I ⊔ gens u sᶜ = jac u := by rw [hu,split_gens]
    have hker : RingHom.ker φ ≤ jac u := by rw [Ideal.mk_ker,← hu']; exact le_sup_left
    have hu'' : (jac u).map φ = gens (φ ∘ u) sᶜ := by
      rw [← hu',Ideal.map_sup,show I.map φ = ⊥ from Ideal.map_quotient_self I,
        bot_sup_eq,map_gens]
    have hm'' : (gens (φ ∘ u) sᶜ).radical = maximalIdeal (R ⧸ I) := by
      rw [← hu'',← Ideal.map_radical_of_surjective Ideal.Quotient.mk_surjective hker,hm',hmax]
    refine ⟨hm'',?_⟩
    have hz : size (jac u) = size (gens (φ ∘ u) sᶜ) := by
      rw [← hu',← map_gens]
      exact (DoubleQuot.quotQuotEquivQuotSupₐ ℂ I (gens u sᶜ)).toLinearEquiv.length_eq.symm
    rw [hz]
    exact compare_base hc' _ hm''.ge
  obtain ⟨h₁,h₂,h₃⟩ := bridge g rfl hg'
  obtain ⟨_,h₄,h₅⟩ := bridge f hI hf'
  rw [h₂,h₄]
  have hfr : PermReg ⊥ (φ ∘ f) sᶜ := by
    unfold φ
    exact (show ∀ J : Ideal R, J = gens f s → PermReg ⊥ (Ideal.Quotient.mk J ∘ f) sᶜ
      from by rintro _ rfl; exact descend _ _ hf) I hI
  apply parameter_comparison _ _ _ (descend g s hg) hfr h₁ h₃ h₅
  intro i _
  obtain ⟨k,hk⟩ := he i
  change IsNilpotent (φ (g i) - φ (f i))
  exact ⟨k,by rw [← map_sub,← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hk⟩

theorem perturb_by_multiplicity (g b : Fin n → Series n) (a : Series n) (Y : Set (Fin n))
    (ha : a ∈ (Ideal.span (g '' Y)).radical) (hb : ∀ i ∈ Y, b i = 0)
    (hg : ∀ i, g i ∈ maximalIdeal (Series n))
    (hi : ∀ i, X i ∈ (jac g).radical) (s : Finset (Fin n)) :
    size (jac (pert g b a s)) = size (jac g) := by
  classical
  letI := series_noetherian n
  have hc (u : Series n) : ∃ c : ℂ, u - algebraMap ℂ (Series n) c ∈ maximalIdeal (Series n) := by
    refine ⟨constantCoeff u,?_⟩
    change ¬IsUnit (u - C (constantCoeff u))
    simp [MvPowerSeries.isUnit_iff_constantCoeff]
  have hm := formal_max g hg hi
  have he := (same_radical g b a Y ha hb s).trans hm
  have hf (i) : pert g b a s i ∈ maximalIdeal (Series n) := by
    rw [← he]
    exact Ideal.le_radical (Ideal.subset_span ⟨i,rfl⟩)
  have hf' (i) : X i ∈ (jac (pert g b a s)).radical := by rw [he,← hm]; exact hi i
  symm
  apply compare_jac hc g _ Y.toFinset (fun i h => by simp [pert,hb i (by simpa using h)])
    (formal_regular g hg hi) (formal_regular _ hf hf') hm he
  intro i
  simp only [gens,Set.coe_toFinset,pert]
  rw [show g i - (g i + a * (if i ∈ s then b i else 0)) =
      -(a * (if i ∈ s then b i else 0)) by ring]
  exact neg_mem (Ideal.mul_mem_right _ _ ha)
end Yau.Germ
