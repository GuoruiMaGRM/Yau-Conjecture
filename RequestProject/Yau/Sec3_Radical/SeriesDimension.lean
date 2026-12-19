import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finsupp.Fin
namespace Yau.Germ
open MvPowerSeries Finsupp Finset
noncomputable section
variable {n : ℕ}
abbrev Series (n : ℕ) := MvPowerSeries (Fin n) ℂ

def expand (f : Series (n+1)) : PowerSeries (Series n) :=
  PowerSeries.mk fun i a => coeff (Finsupp.cons i a) f
lemma expand_apply (f : Series (n+1)) (i : ℕ) (a : Fin n →₀ ℕ) :
    coeff a (PowerSeries.coeff i (expand f)) = coeff (Finsupp.cons i a) f := by
  rw [expand,PowerSeries.coeff_mk]; rfl
lemma cons_sum (i j : ℕ) (a b : Fin n →₀ ℕ) :
    Finsupp.cons i a + Finsupp.cons j b = Finsupp.cons (i+j) (a+b) := by
  ext t
  cases t using Fin.cases <;> simp

lemma expand_mul (f g : Series (n+1)) : expand (f*g) = expand f * expand g := by
  apply PowerSeries.ext
  intro i
  apply MvPowerSeries.ext
  intro a
  rw [expand_apply,PowerSeries.coeff_mul,map_sum,coeff_mul]
  simp only [coeff_mul, expand_apply]
  rw [← Finset.sum_product']
  symm
  apply Finset.sum_bij (fun u _ => (Finsupp.cons u.1.1 u.2.1,Finsupp.cons u.1.2 u.2.2))
  · intro u hu
    simp only [mem_product,mem_antidiagonal] at hu
    rw [mem_antidiagonal,cons_sum,hu.1,hu.2]
  · rintro ⟨⟨i,j⟩,⟨a,b⟩⟩ _ ⟨⟨l,k⟩,⟨c,d⟩⟩ _ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Prod.ext (Prod.ext (congrArg (fun v => v 0) h1) (congrArg (fun v => v 0) h2))
      (Prod.ext (by simpa using congrArg Finsupp.tail h1) (by simpa using congrArg Finsupp.tail h2))
  · rintro ⟨a,b⟩ h
    rw [mem_antidiagonal] at h
    refine ⟨((a 0,b 0),(tail a,tail b)),?_,by simp⟩
    simp only [mem_product,mem_antidiagonal]
    exact ⟨by simpa using congrArg (fun v => v 0) h,
      by ext t; simpa [tail_apply] using congrArg (fun v => v t.succ) h⟩
  · intros; rfl

def seriesSucc (n : ℕ) : Series (n+1) ≃+* PowerSeries (Series n) where
  toFun := expand
  invFun f a := coeff (tail a) (PowerSeries.coeff (a 0) f)
  left_inv f := by
    apply MvPowerSeries.ext
    intro a
    change coeff (tail a) (PowerSeries.coeff (a 0) (expand f)) = _
    rw [expand_apply,cons_tail]
  right_inv f := by
    apply PowerSeries.ext
    intro i
    apply MvPowerSeries.ext
    intro a
    rw [expand_apply,coeff_apply]
    simp
  map_mul' := expand_mul
  map_add' f g := by
    apply PowerSeries.ext
    intro i
    apply MvPowerSeries.ext
    intro a
    rw [map_add,map_add,expand_apply,expand_apply,expand_apply,map_add]

theorem series_noetherian (n : ℕ) : IsNoetherianRing (Series n) := by
  induction n with
  | zero =>
    apply isNoetherianRing_of_surjective ℂ _ MvPowerSeries.C
    intro f
    refine ⟨constantCoeff f,?_⟩
    apply MvPowerSeries.ext
    intro a
    have h : a = 0 := Finsupp.ext fun i => Fin.elim0 i
    rw [h,coeff_zero_eq_constantCoeff,constantCoeff_C]
  | succ n ih =>
    letI : IsNoetherianRing (Series n) := ih
    exact isNoetherianRing_of_surjective _ _ (seriesSucc n).symm.toRingHom (seriesSucc n).symm.surjective
end
end Yau.Germ
