import RequestProject.Yau.CommAlg.HilbertPolynomial
open Filter Topology IsLocalRing
set_option maxHeartbeats 1200000
noncomputable section
namespace Yau.Samuel
variable {R ι : Type*} [CommRing R] [DecidableEq ι]
def gens (g : ι → R) (s : Finset ι) := Ideal.span (g '' (s : Set ι))
omit [DecidableEq ι] in
@[simp] lemma gens_empty (g : ι → R) : gens g ∅ = ⊥ := by simp [gens]
lemma gens_insert (g : ι → R) (s : Finset ι) (i : ι) :
    gens g (insert i s) = Ideal.span {g i} ⊔ gens g s := by
  rw [gens,Finset.coe_insert,Set.image_insert_eq,Ideal.span_insert]; rfl

lemma split_power (X T : Ideal R) (n : ℕ) :
    (X ⊔ T)^(n+1) = T^(n+1) ⊔ X * (X ⊔ T)^n := by
  refine le_antisymm ?_ (sup_le (Ideal.pow_right_mono le_sup_right _)
    (by rw [pow_succ' (X ⊔ T)]; exact Ideal.mul_mono le_sup_left le_rfl))
  induction n with
  | zero => simp [sup_comm]
  | succ n ih =>
    rw [pow_succ' (X ⊔ T) (n+1),Ideal.sup_mul]
    refine sup_le le_sup_right ((Ideal.mul_mono (le_refl T) ih).trans ?_)
    rw [Ideal.mul_sup,← pow_succ',mul_left_comm T X]
    apply sup_le_sup_left
    apply Ideal.mul_mono le_rfl
    rw [pow_succ' (X ⊔ T) n]
    exact Ideal.mul_mono le_sup_right le_rfl

/-- Regularity of the family in every order, relative to the quotient by I. -/
def PermReg (I : Ideal R) (g : ι → R) (s : Finset ι) :=
  ∀ i ∈ s, ∀ t ⊆ s, i ∉ t → col (I ⊔ gens g t) (g i) ≤ I ⊔ gens g t

lemma reg_more {I : Ideal R} {g : ι → R} {s : Finset ι} {i : ι}
    (h : PermReg I g (insert i s)) : PermReg (I ⊔ Ideal.span {g i}) g (s.erase i) := by
  intro j hj t ht hne
  rw [sup_assoc,← gens_insert]
  exact h j (Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hj)) _
    (Finset.insert_subset_insert i (ht.trans (Finset.erase_subset _ _)))
    (by simp [hne,(Finset.mem_erase.mp hj).1])

lemma cancel_power (I T : Ideal R) (x : R) (n : ℕ)
    (h : col (I ⊔ T^(n+1)) x ≤ I ⊔ T^(n+1)) :
    col (I ⊔ (Ideal.span {x} ⊔ T)^(n+1)) x = I ⊔ (Ideal.span {x} ⊔ T)^n := by
  let X := Ideal.span {x}
  let J := X ⊔ T
  have hx : x ∈ J := (le_sup_left : X ≤ J) (Ideal.subset_span rfl)
  apply le_antisymm
  · rw [split_power,← sup_assoc]
    intro a ha
    obtain ⟨b,hb,w,hw,he⟩ := Submodule.mem_sup.mp (mem_col.mp ha)
    obtain ⟨z,hz,rfl⟩ := Ideal.mem_span_singleton_mul.mp hw
    have hh : a-z ∈ I ⊔ T^(n+1) := h (mem_col.mpr (by
      rw [sub_mul,← he,mul_comm x z,add_sub_cancel_right]; exact hb))
    have hl : T^(n+1) ≤ J^n :=
      (Ideal.pow_le_pow_right (Nat.le_succ n)).trans (Ideal.pow_right_mono le_sup_right _)
    exact Submodule.mem_sup.mpr (by
      obtain ⟨u,hu,v,hv,he'⟩ := Submodule.mem_sup.mp hh
      exact ⟨u,hu,v+z,(J^n).add_mem (hl hv) hz,by rw [← add_assoc,he',sub_add_cancel]⟩)
  refine sup_le ((incl I x).trans fun a ha =>
    mem_col.mpr ((le_sup_left : I ≤ I ⊔ J^(n+1)) (mem_col.mp ha))) ?_
  intro a ha
  apply mem_col.mpr
  exact (le_sup_right : J^(n+1) ≤ I ⊔ J^(n+1)) (by rw [pow_succ]; exact Ideal.mul_mem_mul ha hx)

omit [DecidableEq ι] in
lemma perm_sub {I : Ideal R} {g : ι → R} {s t : Finset ι}
    (h : PermReg I g s) (ht : t ⊆ s) : PermReg I g t :=
  fun i hi u hu => h i (ht hi) u (hu.trans ht)

lemma reg_add {I : Ideal R} {g : ι → R} {s : Finset ι} {i : ι}
    (h : PermReg I g (insert i s)) (hi : i ∉ s) :
    PermReg (I ⊔ Ideal.span {g i}) g s := by
  simpa [hi] using reg_more h

lemma reg_power (I : Ideal R) (g : ι → R) (s : Finset ι) (i : ι)
    (hi : i ∉ s) (h : PermReg I g (insert i s)) (n : ℕ) :
    col (I ⊔ (gens g s)^n) (g i) ≤ I ⊔ (gens g s)^n := by
  induction s using Finset.induction_on generalizing i I n with
  | empty =>
    cases n with
    | zero => simp [Ideal.one_eq_top]
    | succ n =>
      rw [show gens g ∅ = 0 by exact gens_empty g,zero_pow (by omega : n+1 ≠ 0)]
      simpa using h i (by simp) ∅ (by simp) (by simp)
  | @insert j s hj ih =>
    have hij : i ≠ j := fun he => hi (he.symm ▸ Finset.mem_insert_self j s)
    have hi' : i ∉ s := fun hm => hi (Finset.mem_insert_of_mem hm)
    let X := Ideal.span {g j}
    let T := gens g s
    let J := X ⊔ T
    have hr := perm_sub h (Finset.subset_insert i (insert j s))
    have h' : PermReg (I ⊔ X) g (insert i s) := by
      rw [Finset.insert_comm] at h
      exact reg_add h (by simp [hj,Ne.symm hij])
    rw [gens_insert]
    induction n with
    | zero => simp [Ideal.one_eq_top]
    | succ n ihn =>
      intro a ha
      have hred : I ⊔ J^(n+1) ≤ I ⊔ X ⊔ T^(n+1) := by
        unfold J
        rw [split_power]
        exact sup_le (le_sup_left.trans le_sup_left)
          (sup_le le_sup_right (Ideal.mul_le_right.trans (le_sup_right.trans le_sup_left)))
      have hb := ih (I ⊔ X) i hi' h' (n+1) (mem_col.mpr (hred (mem_col.mp ha)))
      rw [sup_right_comm] at hb
      obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp hb
      obtain ⟨z,rfl⟩ := Ideal.mem_span_singleton.mp hw
      have hu' : u ∈ I ⊔ J^(n+1) :=
        (sup_le_sup_left (Ideal.pow_right_mono (show T ≤ J from le_sup_right) _) I) hu
      have hz : z * g i ∈ I ⊔ J^n := by
        rw [← cancel_power I T (g j) n (ih I j hj hr (n+1))]
        apply mem_col.mpr
        have hm := (I ⊔ J^(n+1)).sub_mem (mem_col.mp ha) (Ideal.mul_mem_right (g i) _ hu')
        rwa [show (z * g i)*g j = (u + g j * z)*g i - u*g i by ring]
      have hz' := ihn (mem_col.mpr hz)
      apply (I ⊔ J^(n+1)).add_mem hu'
      obtain ⟨b,hbi,c,hci,heq⟩ := Submodule.mem_sup.mp hz'
      rw [← heq]
      rw [mul_add]
      exact Submodule.mem_sup.mpr ⟨_,I.mul_mem_left _ hbi,_,by
        rw [pow_succ']
        exact Ideal.mul_mem_mul ((le_sup_left : X ≤ J) (Ideal.subset_span rfl)) hci,rfl⟩

lemma simplify_sup (I X T : Ideal R) (n : ℕ) :
    I ⊔ (X ⊔ T)^(n+1) ⊔ X = I ⊔ X ⊔ T^(n+1) := by
  rw [sup_right_comm I,split_power]
  exact le_antisymm (sup_le le_sup_left (sup_le le_sup_right
    (Ideal.mul_le_right.trans (le_sup_right.trans le_sup_left))))
    (sup_le_sup_left le_sup_left _)

lemma parameter_count [IsNoetherianRing R] (I : Ideal R) (g : ι → R) (s : Finset ι)
    (h : PermReg I g s) (hf : len (I ⊔ gens g s) ≠ ⊤) (n : ℕ) :
    l (I ⊔ (gens g s)^(n+1)) = ((n+s.card).choose s.card:ℝ) * l (I ⊔ gens g s) := by
  induction s using Finset.induction_on generalizing I n with
  | empty =>
    rw [gens_empty,show (⊥ : Ideal R) = 0 from rfl,zero_pow (by omega : n+1 ≠ 0)]
    simp
  | @insert i s hi ih =>
    induction n with
    | zero => simp
    | succ n hin =>
      let X := Ideal.span {g i}
      let T := gens g s
      let Q := gens g (insert i s)
      have hm : len (I ⊔ Q^(n+1+1)) ≠ ⊤ := by
        apply (lt_of_le_of_lt (len_anti _) (lt_top_iff_ne_top.mpr (finite_powers hf (n+1+1)))).ne
        have hn : (I ⊔ Q)^(n+1+1) ≤ I ⊔ Q^(n+1+1) := by
          rw [split_power]
          exact sup_le le_sup_right (Ideal.mul_le_right.trans le_sup_left)
        exact hn
      have he := cut (I ⊔ Q^(n+1+1)) (g i)
      rw [he,finite_add] at hm
      have hv := ENat.toNat_add hm.1 hm.2
      rw [← he] at hv
      have hv' : l (I ⊔ Q^(n+1+1)) = l (I ⊔ Q^(n+1)) + l (I ⊔ X ⊔ T^(n+1+1)) := by
        unfold Q at hv
        rw [gens_insert,cancel_power I T (g i) (n+1) (reg_power I g s i hi h _),
          simplify_sup] at hv
        unfold Q
        rw [gens_insert]
        unfold l
        exact_mod_cast hv
      change l (I ⊔ Q^(n+1+1)) = _
      rw [hv',hin,ih _ (reg_add h hi) (by simpa [gens_insert,sup_assoc] using hf) (n+1)]
      rw [Finset.card_insert_of_notMem hi,gens_insert,sup_assoc,
        show n+1+(s.card+1) = (n+1+s.card)+1 by omega,
        Nat.choose_succ_succ' (n+1+s.card) s.card,
        show n+(s.card+1) = n+1+s.card by omega,Nat.cast_add,add_mul,add_comm]

lemma param_limit (r : ℕ) :
    Tendsto (fun n : ℕ => ((r.factorial:ℝ) * ((n-1+r).choose r:ℝ)) / (n:ℝ)^r)
      atTop (𝓝 1) := by
  have hv : Tendsto (fun n : ℕ => (1:ℝ) + r/(n:ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_const_nhds (x := (r : ℝ)) |>.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  have ht := hv.pow r
  rw [one_pow] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    apply (one_le_div (by positivity : (0:ℝ) < (n:ℝ)^r)).mpr
    have he := Nat.pow_sub_le_descFactorial (n-1+r) r
    rw [show n-1+r+1-r = n by omega,Nat.descFactorial_eq_factorial_mul_choose] at he
    exact_mod_cast he
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [show 1+(r:ℝ)/n = (n+r)/n by field_simp,div_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have he := (Nat.descFactorial_le_pow (n-1+r) r).trans
    (Nat.pow_le_pow_left (show n-1+r ≤ n+r by omega) r)
  rw [Nat.descFactorial_eq_factorial_mul_choose] at he
  exact_mod_cast he

namespace Koszul
universe u
variable {R : Type u} [CommRing R]

/-- The total graded module, differential, and degree-zero augmentation. -/
structure Chain (R : Type u) [CommRing R] where
  M : Type u
  [add : AddCommGroup M]
  [mod : Module R M]
  g : ℕ → Submodule R M
  d : M →ₗ[R] M
  ε : M →ₗ[R] R

attribute [instance] Chain.add Chain.mod
variable {C : Chain R} {I : Ideal R}

/-- Exactness of the augmented Koszul complex over the quotient by I. -/
structure ExactOver (C : Chain R) (I : Ideal R) : Prop where
  square : ∀ a, C.d (C.d a) = 0
  bottom : ∀ a ∈ C.g 0, C.d a = 0
  down : ∀ j, ∀ a ∈ C.g (j+1), C.d a ∈ C.g j
  onto : ∀ t, ∃ a ∈ C.g 0, C.ε a = t
  zero : ∀ a ∈ C.g 0, C.ε a ∈ I ↔ ∃ b ∈ C.g 1, C.d b = a
  pos : ∀ j, ∀ a ∈ C.g (j+1), C.d a = 0 → ∃ b ∈ C.g (j+2), C.d b = a

def base (R : Type u) [CommRing R] : Chain R where
  M := R
  g := fun j => if j = 0 then ⊤ else ⊥
  d := 0
  ε := LinearMap.id

/-- Adjoining x by the mapping cone of multiplication by x. -/
def step (C : Chain R) (x : R) : Chain R where
  M := C.M × C.M
  g := fun j => (C.g j).prod (match j with | 0 => ⊥ | k+1 => C.g k)
  d := ((C.d.comp (LinearMap.fst R C.M C.M)) + x • LinearMap.snd R C.M C.M).prod
    (-(C.d.comp (LinearMap.snd R C.M C.M)))
  ε := C.ε.comp (LinearMap.fst R C.M C.M)

def complex : List R → Chain R
  | [] => base R
  | x :: xs => step (complex xs) x

theorem exact_base : ExactOver (base R) ⊥ := by
  constructor <;> simp [base,eq_comm]

theorem exact_step (h : ExactOver C I) (x : R) (hr : col I x ≤ I) :
    ExactOver (step C x) (I ⊔ Ideal.span {x}) := by
  have hd (a b : C.M) : (step C x).d (a,b) = (C.d a + x • b, -C.d b) := rfl
  have hz (a b : C.M) : (a,b) ∈ (step C x).g 0 ↔ a ∈ C.g 0 ∧ b = 0 := by
    change a ∈ C.g 0 ∧ b ∈ (⊥ : Submodule R C.M) ↔ _
    simp
  have hs (j : ℕ) (a b : C.M) :
      (a,b) ∈ (step C x).g (j+1) ↔ a ∈ C.g (j+1) ∧ b ∈ C.g j := Iff.rfl
  constructor
  · rintro ⟨a,b⟩
    rw [hd,hd]
    simp [h.square]; rfl
  · rintro ⟨a,b⟩ hab
    obtain ⟨ha,rfl⟩ := (hz _ _).mp hab
    rw [hd]; simp [h.bottom _ ha]; rfl
  · rintro j ⟨a,b⟩ hab
    obtain ⟨ha,hb⟩ := (hs _ _ _).mp hab
    rw [hd]
    have H := (C.g j).add_mem (h.down j a ha) ((C.g j).smul_mem x hb)
    cases j with
    | zero => exact (hz _ _).mpr ⟨H,by rw [h.bottom b hb,neg_zero]⟩
    | succ j => exact (hs _ _ _).mpr ⟨H,(C.g j).neg_mem (h.down j b hb)⟩
  · intro t
    obtain ⟨a,ha,e⟩ := h.onto t
    exact ⟨(a,0),(hz _ _).mpr ⟨ha,rfl⟩,e⟩
  · rintro ⟨a,b⟩ hab
    obtain ⟨ha,rfl⟩ := (hz _ _).mp hab
    change C.ε a ∈ _ ↔ _
    constructor
    · intro he
      obtain ⟨i,hi,w,hw,eq⟩ := Submodule.mem_sup.mp he
      obtain ⟨t,rfl⟩ := Ideal.mem_span_singleton.mp hw
      obtain ⟨v,hv,ev⟩ := h.onto t
      have hm := (C.g 0).sub_mem ha ((C.g 0).smul_mem x hv)
      obtain ⟨u,hu,eu⟩ := (h.zero _ hm).mp (by
        rw [map_sub,map_smul,ev,smul_eq_mul,← eq,add_sub_cancel_right]; exact hi)
      refine ⟨(u,v),(hs _ _ _).mpr ⟨hu,hv⟩,?_⟩
      rw [hd,eu,sub_add_cancel,h.bottom _ hv,neg_zero]
    · rintro ⟨⟨u,v⟩,huv,he⟩
      obtain ⟨hu,hv⟩ := (hs _ _ _).mp huv
      have he' : C.d u + x • v = a := congrArg Prod.fst he
      rw [← he',map_add,map_smul,smul_eq_mul]
      exact Submodule.mem_sup.mpr ⟨_,(h.zero _ (h.down _ u hu)).mpr ⟨u,hu,rfl⟩,
        _,Ideal.mem_span_singleton.mpr (dvd_mul_right x _),rfl⟩
  · rintro j ⟨a,b⟩ hab he
    obtain ⟨ha,hb⟩ := (hs _ _ _).mp hab
    have e : C.d a + x • b = 0 := congrArg Prod.fst he
    have eb : C.d b = 0 := neg_eq_zero.mp (show -C.d b = 0 from congrArg Prod.snd he)
    have hb' : ∃ v ∈ C.g (j+1), C.d v = b := by
      cases j with
      | succ j => exact h.pos j b hb eb
      | zero =>
        apply (h.zero _ hb).mp
        apply hr
        rw [mem_col,mul_comm,← smul_eq_mul,← map_smul,eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans e),map_neg]
        exact I.neg_mem ((h.zero _ (h.down _ a ha)).mpr ⟨a,ha,rfl⟩)
    obtain ⟨v,hv,ev⟩ := hb'
    obtain ⟨u,hu,eu⟩ := h.pos j _ ((C.g _).add_mem ha ((C.g _).smul_mem x hv))
      (by rw [map_add,map_smul,ev,e])
    refine ⟨(u,-v),(hs _ _ _).mpr ⟨hu,(C.g _).neg_mem hv⟩,?_⟩
    rw [hd,eu,smul_neg,add_neg_cancel_right,map_neg,ev,neg_neg]

def cycles (C : Chain R) (j : ℕ) := C.g j ⊓ LinearMap.ker C.d
def boundaries (C : Chain R) (j : ℕ) :=
  ((C.g (j+1)).map C.d).comap (cycles C j).subtype
abbrev H (C : Chain R) (j : ℕ) := (cycles C j) ⧸ boundaries C j

theorem boundaries_in_cycles (h : ExactOver C I) (j : ℕ) :
    (C.g (j+1)).map C.d ≤ cycles C j := by
  rintro _ ⟨a,ha,rfl⟩
  exact ⟨h.down _ a ha,h.square a⟩

theorem positive (h : ExactOver C I) (j : ℕ) : Subsingleton (H C (j+1)) := by
  apply Submodule.Quotient.subsingleton_iff.mpr
  apply top_unique
  intro a _
  exact h.pos j a.val a.property.1 a.property.2

def H0 (h : ExactOver C I) : H C 0 ≃ₗ[R] R ⧸ I := by
  let f := I.mkQ.comp (C.ε.comp (cycles C 0).subtype)
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨t,rfl⟩ := I.mkQ_surjective y
    obtain ⟨a,ha,rfl⟩ := h.onto t
    exact ⟨⟨a,ha,h.bottom a ha⟩,rfl⟩
  have hk : boundaries C 0 = LinearMap.ker f := by
    ext a
    change (∃ b ∈ C.g 1, C.d b = a.val) ↔ I.mkQ (C.ε a.val) = 0
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,h.zero _ a.property.1]
  exact (Submodule.quotEquivOfEq _ _ hk).trans (f.quotKerEquivOfSurjective hf)

theorem acyclic (g : ι → R) (xs : List ι) (hn : xs.Nodup)
    (hr : PermReg ⊥ g xs.toFinset) :
    ExactOver (complex (xs.map g)) (gens g xs.toFinset) := by
  induction xs with
  | nil => simpa [complex] using exact_base (R:=R)
  | cons i xs ih =>
    rw [List.toFinset_cons] at hr ⊢
    rw [gens_insert,sup_comm,List.map_cons,complex]
    apply exact_step (ih (List.nodup_cons.mp hn).2 (perm_sub hr (Finset.subset_insert _ _)))
    simpa using hr i (Finset.mem_insert_self _ _) xs.toFinset (Finset.subset_insert _ _)
      (by simpa using (List.nodup_cons.mp hn).1)

def euler (C : Chain R) (r : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (r+1), (-1:ℝ)^j * (Module.length R (H C j)).toNat

lemma euler_eq (h : ExactOver C I) (r : ℕ) : euler C r = l I := by
  rw [euler,Finset.sum_eq_single_of_mem 0 (by simp)]
  · rw [(H0 h).length_eq]; simp [l,len]
  · intro j _ hj
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    haveI := positive h k
    simp [Module.length_eq_zero]

theorem euler_parameter [IsNoetherianRing R] (g : ι → R) (s : Finset ι)
    (h : PermReg ⊥ g s) (hf : len (gens g s) ≠ ⊤) :
    mult (gens g s) ⊥ s.card = euler (complex (s.toList.map g)) s.card := by
  have he : ExactOver (complex (s.toList.map g)) (gens g s) := by
    simpa using acyclic g s.toList s.nodup_toList (by simpa using h)
  rw [euler_eq he]
  apply Filter.Tendsto.limUnder_eq
  have ht := (param_limit s.card).mul_const (l (gens g s))
  rw [one_mul] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have he := parameter_count ⊥ g s h (by simpa) (n-1)
  rw [Nat.sub_add_cancel hn] at he
  change _ = (s.card.factorial:ℝ) * l (⊥ ⊔ (gens g s)^n) / _
  rw [he,bot_sup_eq]
  ring

end Koszul

theorem parameter_multiplicity [IsNoetherianRing R] (g : ι → R) (s : Finset ι)
    (h : PermReg ⊥ g s) (hf : len (gens g s) ≠ ⊤) :
    mult (gens g s) ⊥ s.card = l (gens g s) := by
  have he : Koszul.ExactOver (Koszul.complex (s.toList.map g)) (gens g s) := by
    simpa using Koszul.acyclic g s.toList s.nodup_toList (by simpa using h)
  exact (Koszul.euler_parameter g s h hf).trans (Koszul.euler_eq he s.card)

lemma component_power (P Q : Ideal R) (n : ℕ) :
    P ⊔ (P ⊔ Q)^n = P ⊔ Q^n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [split_power]
    exact le_antisymm (sup_le le_sup_left
      (sup_le le_sup_right (Ideal.mul_le_right.trans le_sup_left)))
      (sup_le_sup_left le_sup_left _)

theorem mult_congr [IsNoetherianRing R] {Q T : Ideal R} {r : ℕ}
    (hq : len Q ≠ ⊤) (ht : len T ≠ ⊤)
    (hd : ∀ (P : Ideal R) (h : P.IsPrime), dimAt P h ≤ r)
    (he : ∀ P : Ideal R, P ∈ minimalPrimes R → P ⊔ Q = P ⊔ T) :
    mult Q ⊥ r = mult T ⊥ r := by
  rw [hilbert_samuel_associativity hq hd,hilbert_samuel_associativity ht hd]
  apply Finset.sum_congr rfl
  intro P _
  have hh : hilbert Q P.val = hilbert T P.val := by
    funext n
    unfold hilbert
    rw [← component_power P.val Q n,he _ P.property.1,component_power]
  simp only [mult,hh]

omit [DecidableEq ι] in
lemma dimBound [IsNoetherianRing R] [IsLocalRing R] {g : ι → R} {s : Finset ι}
    (h : (gens g s).radical = maximalIdeal R) :
    ∀ (P : Ideal R) (hp : P.IsPrime), dimAt P hp ≤ s.card := by
  classical
  have hm : maximalIdeal R ∈ (Ideal.span ((s.image g : Finset R) : Set R)).minimalPrimes := by
    rw [Finset.coe_image]
    refine ⟨⟨inferInstance,h ▸ (Ideal.le_radical : gens g s ≤ (gens g s).radical)⟩,?_⟩
    intro P hp _
    rw [← h]
    exact (Ideal.radical_mono hp.2).trans hp.1.isRadical
  have hh := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hm
  intro P hp
  have he := Order.coheight_le_krullDim (⟨P,hp⟩ : PrimeSpectrum R)
  change (dimAt P hp : WithBot ℕ∞) ≤ ringKrullDim R at he
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim] at he
  exact (WithBot.coe_le_coe.mp he).trans (hh.trans (by exact_mod_cast Finset.card_image_le))

theorem parameter_comparison [IsNoetherianRing R] [IsLocalRing R]
    (g f : ι → R) (s : Finset ι)
    (hg : PermReg ⊥ g s) (hf : PermReg ⊥ f s)
    (hq : (gens g s).radical = maximalIdeal R)
    (hg' : len (gens g s) ≠ ⊤) (hf' : len (gens f s) ≠ ⊤)
    (he : ∀ i ∈ s, g i - f i ∈ nilradical R) :
    len (gens g s) = len (gens f s) := by
  have hp (P : Ideal R) (hP : P ∈ minimalPrimes R) : P ⊔ gens g s = P ⊔ gens f s := by
    have h (i) (hi : i ∈ s) : g i - f i ∈ P :=
      hP.1.1.isRadical (Ideal.radical_mono (bot_le : (⊥ : Ideal R) ≤ P) (he i hi))
    apply le_antisymm <;> apply sup_le le_sup_left <;> apply Ideal.span_le.mpr
    · rintro _ ⟨i,hi,rfl⟩
      exact Submodule.mem_sup.mpr ⟨_,h i hi,_,Ideal.subset_span ⟨i,hi,rfl⟩,sub_add_cancel _ _⟩
    · rintro _ ⟨i,hi,rfl⟩
      exact Submodule.mem_sup.mpr ⟨_,P.neg_mem (h i hi),_,Ideal.subset_span ⟨i,hi,rfl⟩,by ring⟩
  have ht := mult_congr hg' hf' (dimBound hq) hp
  rw [parameter_multiplicity _ _ hg hg',parameter_multiplicity _ _ hf hf'] at ht
  unfold l at ht
  have heq : (len (gens g s)).toNat = (len (gens f s)).toNat := by exact_mod_cast ht
  rw [← ENat.coe_toNat hg',← ENat.coe_toNat hf',heq]
end Yau.Samuel
