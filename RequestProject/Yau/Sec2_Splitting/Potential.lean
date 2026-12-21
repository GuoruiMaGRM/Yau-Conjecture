import RequestProject.Yau.Sec4_Proof.SelectedOrbit
import RequestProject.Yau.Appendix.Maximal
import RequestProject.Yau.Sec4_Proof.Orbit
import RequestProject.Yau.Appendix.Syzygy
open MvPolynomial
noncomputable section
namespace Yau
variable {n : ℕ} {w : Fin n → ℕ} {d s q : ℕ} {f : Poly n}
abbrev MD (f : Poly n) := Derivation ℂ (MilnorAlgebra f) (MilnorAlgebra f)
def Lifts (w : Fin n → ℕ) (s : ℕ) (δ : MD f) (h : Fin n → Poly n) :=
  IsNegHomog w s h ∧ ∀ p, Ideal.Quotient.mk (jacobianIdeal f) (polyDer h p) =
    δ (Ideal.Quotient.mk (jacobianIdeal f) p)
lemma Lifts.preserves {δ : MD f} {h : Fin n → Poly n} (hl : Lifts w s δ h) :
    ∀ p ∈ jacobianIdeal f, polyDer h p ∈ jacobianIdeal f := by
  intro p hp
  rw [← Ideal.Quotient.eq_zero_iff_mem,hl.2,Ideal.Quotient.eq_zero_iff_mem.mpr hp,map_zero]

lemma Setup.lift_unique (H : Setup w d f) {δ : MD f} {h h' : Fin n → Poly n}
    (a : Lifts w s δ h) (b : Lifts w s δ h') : h = h' := by
  funext i
  have he := (a.2 (X i)).trans (b.2 (X i)).symm
  rw [mkDerivation_X,mkDerivation_X,Ideal.Quotient.eq] at he
  have hh : (h i-h' i).IsWeightedHomogeneous w (w i-s) :=
    (weightedHomogeneousSubmodule ℂ w _).sub_mem (a.1 i).1 (b.1 i).1
  obtain ⟨k,_,hk,heq⟩ := jacobian_homog_decomp H.hom he hh H.wd
  apply sub_eq_zero.mp
  rw [heq]
  exact Finset.sum_eq_zero fun j _ => by rw [hk j (by have := H.big i; have := H.big j; omega),zero_mul]

lemma nil_on_poly {h : Fin n → Poly n} (hh : IsNegHomog w s h) (hs : 0 < s) (p : Poly n) :
    ∃ N : ℕ, (polyDer h)^[N] p = 0 := by
  classical
  refine ⟨p.support.sup (Finsupp.weight w) + 1,?_⟩
  generalize hk : p.support.sup (Finsupp.weight w) + 1 = k at *
  have hsum : ∀ (t : Finset (Fin n →₀ ℕ)), (∀ i ∈ t, Finsupp.weight w i < k) →
      (polyDer h)^[k] (∑ i ∈ t, monomial i (p.coeff i)) = 0 := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp [Function.iterate_fixed (map_zero (polyDer h))]
    | insert i t hi ih =>
      intro ht
      rw [Finset.sum_insert hi,iterate_map_add,polyDer_iterate_eq_zero hh hs
        (isWeightedHomogeneous_monomial w i _ rfl) (ht _ (Finset.mem_insert_self _ _)),
        zero_add,ih (fun j hj => ht j (Finset.mem_insert_of_mem hj))]
  exact (congrArg ((polyDer h)^[k]) p.as_sum).trans
    (hsum p.support fun i hi => by subst k; exact Nat.lt_succ_of_le (Finset.le_sup hi))

lemma Setup.origin_coefficients (H : Setup w d f) {h : Fin n → Poly n} (_hs : 0 < s)
    (_hh : IsNegHomog w s h) (hJ : ∀ p ∈ jacobianIdeal f, polyDer h p ∈ jacobianIdeal f)
    (i : Fin n) : eval 0 (h i) = 0 := by
  obtain ⟨hfin,hlocal,hmax⟩ := H.local_at_origin
  letI := hfin
  letI := hlocal
  let π := Ideal.Quotient.mkₐ ℂ (jacobianIdeal f)
  have sur : Function.Surjective π := Ideal.Quotient.mkₐ_surjective _ _
  have hdesc : ∀ p, π p = 0 → π (polyDer h p) = 0 := fun p hp =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (hJ p (Ideal.Quotient.eq_zero_iff_mem.mp hp))
  let δ : MD f := Derivation.liftOfSurjective (d := polyDer h) sur hdesc
  have he : δ (π (X i)) = π (h i) := by
    change Derivation.liftOfSurjective (d := polyDer h) sur hdesc _ = _
    rw [Derivation.liftOfSurjective_apply,mkDerivation_X]
  apply (hmax _).mp
  change π (h i) ∈ IsLocalRing.maximalIdeal (MilnorAlgebra f)
  rw [← he]
  exact derivation_mem_maximalIdeal δ ((hmax (X i)).mpr (by simp))

theorem Setup.full_lift (H : Setup w d f) (hs : 0 < s) (δ : MD f)
    (hδ : IsDerivationOfDegree w f (-(s : ℤ)) δ) :
    ∃! h, Lifts w s δ h ∧ (∀ i, eval 0 (h i) = 0) ∧
      (∀ p ∈ jacobianIdeal f, polyDer h p ∈ jacobianIdeal f) ∧
      ∀ p, ∃ N : ℕ, (polyDer h)^[N] p = 0 := by
  obtain ⟨h,hh,hl⟩ := lift_of_deg δ hδ
  have a : Lifts w s δ h := ⟨hh,hl⟩
  refine ⟨h,⟨a,?_,a.preserves,nil_on_poly hh hs⟩,fun _ hb => H.lift_unique hb.1 a⟩
  exact H.origin_coefficients hs hh a.preserves

def potentialGraph (w : Fin n → ℕ) (s : ℕ) (δ : MD f) (g : Poly n) :=
  ∃ h, Lifts w s δ h ∧ polyDer h f = g

lemma potential_degree {δ : MD f} {g : Poly n} (a : potentialGraph w s δ g) :
    IsDerivationOfDegree w f (-(s : ℤ)) δ := by
  obtain ⟨h,hl,_⟩ := a
  intro j x hx
  obtain ⟨p,hp,rfl⟩ := mem_gradedPiece_nat hx
  rw [← hl.2]
  by_cases hj : j < s
  · rw [(polyDer_isWH hl.1 hp).2 hj,map_zero]; exact Submodule.zero_mem _
  rw [show (j : ℤ) + -(s : ℤ) = ((j-s : ℕ) : ℤ) by omega]
  exact mk_mem_gradedPiece (polyDer_isWH hl.1 hp).1

lemma Setup.same_potential (H : Setup w d f) (hq : q < d)
    {h k : Fin n → Poly n} (hh : IsNegHomog w (d-q) h) (hk : IsNegHomog w (d-q) k)
    (he : polyDer h f = polyDer k f) : h = k := by
  apply syzygy_unique H.pos H.hom H.iso (fun i => by have := H.big i; omega)
    (W := (d-1)/2) (fun i => by have := H.big i; omega) (q := q) (by omega)
  · intro i; rw [show q+w i-d = w i-(d-q) by omega]; exact (hh i).1
  · exact fun i hi => (hh i).2 (by omega)
  · intro i; rw [show q+w i-d = w i-(d-q) by omega]; exact (hk i).1
  · exact fun i hi => (hk i).2 (by omega)
  · simpa only [polyDer_apply] using he

theorem Setup.potential_bijection (H : Setup w d f) (hq : q < d) :
    (∀ δ : MD f, IsDerivationOfDegree w f (-((d-q : ℕ) : ℤ)) δ →
      ∃! g, InV f g ∧ g.IsWeightedHomogeneous w q ∧ potentialGraph w (d-q) δ g) ∧
    (∀ g : Poly n, InV f g → g.IsWeightedHomogeneous w q →
      ∃! δ : MD f, IsDerivationOfDegree w f (-((d-q : ℕ) : ℤ)) δ ∧
        potentialGraph w (d-q) δ g) := by
  constructor
  · intro δ hδ
    obtain ⟨h,hh,he⟩ := lift_of_deg δ hδ
    have hl : Lifts w (d-q) δ h := ⟨hh,he⟩
    refine ⟨polyDer h f,⟨polyDer_f_inV h hl.preserves,?_,h,hl,rfl⟩,?_⟩
    · simpa only [show d-(d-q) = q by omega] using (polyDer_isWH hh H.hom).1
    · rintro _ ⟨_,_,k,hk,rfl⟩
      rw [H.lift_unique hk hl]
  · intro g hg hdeg
    obtain ⟨k,h1,h2,h3⟩ := jacobian_homog_decomp H.hom hg.1 hdeg H.wd
    have hk : IsNegHomog w (d-q) k := by
      intro j
      refine ⟨by rw [show w j-(d-q) = q+w j-d by omega]; exact h1 j,fun hj => h2 j (by omega)⟩
    have he : polyDer k f = g := by rw [polyDer_apply,h3]
    have hJ : ∀ p ∈ jacobianIdeal f, polyDer k p ∈ jacobianIdeal f := by
      apply der_preserves_span _ _ _ pderiv_mem_jac
      intro i
      have h := pderiv_polyDer k i f
      rw [he] at h
      rw [show polyDer k (pderiv i f) = pderiv i g - ∑ j, pderiv i (k j) * pderiv j f by rw [h]; ring]
      exact Ideal.sub_mem _ (hg.2 i) (Ideal.sum_mem _ fun j _ =>
        Ideal.mul_mem_left _ _ (pderiv_mem_jac j))
    let π := Ideal.Quotient.mkₐ ℂ (jacobianIdeal f)
    have hs : Function.Surjective π := Ideal.Quotient.mkₐ_surjective _ _
    have hd : ∀ p, π p = 0 → π (polyDer k p) = 0 := fun p hp =>
      Ideal.Quotient.eq_zero_iff_mem.mpr (hJ p (Ideal.Quotient.eq_zero_iff_mem.mp hp))
    let δ : MD f := Derivation.liftOfSurjective (d := polyDer k) hs hd
    have hl : Lifts w (d-q) δ k :=
      ⟨hk,fun p => (Derivation.liftOfSurjective_apply (d := polyDer k) hs hd p).symm⟩
    have hgraph : potentialGraph w (d-q) δ g := ⟨k,hl,he⟩
    refine ⟨δ,⟨potential_degree hgraph,hgraph⟩,?_⟩
    rintro δ' ⟨_,l,hl',he'⟩
    have hkl := H.same_potential hq hl'.1 hk (he'.trans he.symm)
    subst l
    ext x
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← hl'.2,← hl.2]

theorem potential_linear {δ ε : MD f} {g r : Poly n}
    (a : potentialGraph w s δ g) (b : potentialGraph w s ε r) (c : ℂ) :
    potentialGraph w s (c • δ + ε) (c • g + r) := by
  obtain ⟨h,hh,rfl⟩ := a
  obtain ⟨k,hk,rfl⟩ := b
  have e (p : Poly n) : polyDer (c • h + k) p = c • polyDer h p + polyDer k p := by
    simp only [polyDer_apply,Pi.add_apply,Pi.smul_apply,add_mul,smul_mul_assoc,
      Finset.sum_add_distrib,Finset.smul_sum]
  refine ⟨c • h + k,⟨fun i => ?_,fun p => ?_⟩,e f⟩
  · let V := weightedHomogeneousSubmodule ℂ w (w i-s)
    exact ⟨V.add_mem (V.smul_mem c (hh.1 i).1) (hk.1 i).1,
      fun h => by simp [(hh.1 i).2 h,(hk.1 i).2 h]⟩
  · rw [e,map_add]
    let π := Ideal.Quotient.mkₐ ℂ (jacobianIdeal f)
    change π (c • polyDer h p) + π (polyDer k p) = c • δ (π p) + ε (π p)
    rw [map_smul]
    exact congrArg₂ (· + ·) (congrArg (c • ·) (hh.2 p)) (hk.2 p)

theorem Setup.minimum_full (H : Setup w d f) (hs : 0 < s) (δ : MD f)
    (hδ : IsDerivationOfDegree w f (-(s : ℤ)) δ) (hne : δ ≠ 0) :
    ∃ t : ℕ, 0 < t ∧ ∃ k : Fin n → Poly n, IsNegHomog w t k ∧
      (∀ p ∈ jacobianIdeal f, polyDer k p ∈ jacobianIdeal f) ∧
      polyDer k f ≠ 0 ∧ polyDer k (polyDer k f) = 0 ∧
      (∀ i, eval 0 (k i) = 0) ∧ ∀ p, ∃ N : ℕ, (polyDer k)^[N] p = 0 := by
  obtain ⟨h,⟨hl,_,hp,_⟩,_⟩ := H.full_lift hs δ hδ
  have h0 : h ≠ 0 := by
    rintro rfl
    apply hne
    ext x
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← hl.2]
    simp [polyDer_apply]
  classical
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h0
  have hsd : s < d := by
    have := H.big i
    by_contra hc
    exact hi ((hl.1 i).2 (by omega))
  have hDf : polyDer h f ≠ 0 := by
    intro hz
    have hh : IsNegHomog w (d-(d-s)) h := by
      rw [show d-(d-s) = s by omega]; exact hl.1
    exact h0 (H.same_potential (q := d-s) (by omega) hh
      (k := 0) (by intro j; exact ⟨isWeightedHomogeneous_zero _ _ _,fun _ => rfl⟩)
      (by rw [hz]; simp [polyDer_apply]))
  have hv := polyDer_f_inV h hp
  have ex : ∃ q : ℕ, 0 < q ∧ q < d ∧ ∃ g : Poly n,
      g ≠ 0 ∧ InV f g ∧ g.IsWeightedHomogeneous w q :=
    ⟨d-s,H.positive_degree (polyDer_isWH hl.1 H.hom).1
      (mem_jac_eval_zero H.gradient_origin hv.1) hDf,by omega,_,hDf,hv,(polyDer_isWH hl.1 H.hom).1⟩
  let q := Nat.find ex
  have spec : 0 < q ∧ q < d ∧ ∃ g : Poly n, g ≠ 0 ∧ InV f g ∧ g.IsWeightedHomogeneous w q := Nat.find_spec ex
  obtain ⟨hpos,hqd,g,hg,hV,hdeg⟩ := spec
  obtain ⟨ε,⟨_,k,hk,he⟩,_⟩ := (H.potential_bijection hqd).2 g hV hdeg
  have ht : 0 < d-q := by omega
  refine ⟨d-q,ht,k,hk.1,hk.preserves,he.symm ▸ hg,?_,
    H.origin_coefficients ht hk.1 hk.preserves,nil_on_poly hk.1 ht⟩
  rw [he]
  have hD := polyDer_inV k hk.preserves hV
  have hweight := (polyDer_isWH hk.1 hdeg).1
  by_contra hn
  have hpositive := H.positive_degree hweight (mem_jac_eval_zero H.gradient_origin hD.1) hn
  exact Nat.find_min ex (show q-(d-q) < Nat.find ex by change q-(d-q) < q; omega)
    ⟨hpositive,by omega,_,hn,hD,hweight⟩

theorem Setup.quotient_reduced (H : Setup w d f) {h : Fin n → Poly n} (hs : 0 < s)
    (hh : IsNegHomog w s h) (hJ : ∀ p ∈ jacobianIdeal f, polyDer h p ∈ jacobianIdeal f)
    (h2 : polyDer h (polyDer h f) = 0) (r : ℕ) (hr : ∀ i, w i ≤ r → h i = 0) :
    (∀ p ∈ partialIdeal w f r, polyDer h p ∈ partialIdeal w f r) ∧
    ∀ p, Ideal.Quotient.mk (partialIdeal w f r).radical (polyDer h p) = 0 := by
  obtain ⟨hp,ht⟩ := H.quotient hh hJ h2 r hr
  exact ⟨hp,fun p => Ideal.Quotient.eq_zero_iff_mem.mpr
    (H.selected_orbit r (polyDer h) (nil_on_poly hh hs) hp ht p)⟩
end Yau
