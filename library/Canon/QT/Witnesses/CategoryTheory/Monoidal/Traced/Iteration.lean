import Canon.CategoryTheory.Monoidal.Traced.Iteration
import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Logic.Relation

namespace QT.Witnesses.CategoryTheory.Monoidal.Traced.Iteration

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Relation

/-- The category of types and binary relations (Selinger's `Rel`): a morphism `X ⟶ Y` is a
relation `X → Y → Prop`, composed by `(f ≫ g) x z ↔ ∃ y, f x y ∧ g y z`. -/
structure RelT : Type 1 where
  /-- The underlying type. -/
  carrier : Type

instance : CoeSort RelT Type := ⟨RelT.carrier⟩

instance : LargeCategory RelT where
  Hom X Y := X → Y → Prop
  id _ := fun x y => x = y
  comp f g := fun x z => ∃ y, f x y ∧ g y z
  id_comp _ := funext fun x => funext fun _ =>
    propext ⟨fun ⟨_, h, h'⟩ => h ▸ h', fun h => ⟨x, rfl, h⟩⟩
  comp_id _ := funext fun _ => funext fun y =>
    propext ⟨fun ⟨_, h, h'⟩ => h' ▸ h, fun h => ⟨y, h, rfl⟩⟩
  assoc _ _ _ := funext fun _ => funext fun _ =>
    propext ⟨fun ⟨_, ⟨y, a, b⟩, c⟩ => ⟨y, a, _, b, c⟩, fun ⟨y, a, z, b, c⟩ => ⟨z, ⟨y, a, b⟩, c⟩⟩

namespace RelT

variable {X Y Z A B T : RelT}

/-- The relation underlying a morphism of `RelT`. -/
def R (f : X ⟶ Y) : X → Y → Prop := f

/-- The morphism of `RelT` given by a relation. -/
def ofRel (r : X → Y → Prop) : X ⟶ Y := r

@[simp] theorem R_ofRel (r : X → Y → Prop) (x : X) (y : Y) : R (ofRel r) x y ↔ r x y := Iff.rfl

@[simp] theorem comp_apply (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) (z : Z) :
    R (f ≫ g) x z ↔ ∃ y, R f x y ∧ R g y z := Iff.rfl

@[simp] theorem id_apply (x y : X) : R (𝟙 X) x y ↔ x = y := Iff.rfl

theorem hom_ext {f g : X ⟶ Y} (h : ∀ x y, R f x y ↔ R g x y) : f = g :=
  funext fun x => funext fun y => propext (h x y)

/-- An isomorphism of `RelT` is the graph of a bijection. -/
theorem iso_graph (i : X ≅ Y) :
    ∃ e : X → Y, Function.Bijective e ∧ ∀ x y, R i.hom x y ↔ y = e x := by
  have h1 : ∀ x x', (∃ y, R i.hom x y ∧ R i.inv y x') ↔ x = x' := fun x x' =>
    Iff.of_eq (congrFun (congrFun i.hom_inv_id x) x')
  have h2 : ∀ y y', (∃ x, R i.inv y x ∧ R i.hom x y') ↔ y = y' := fun y y' =>
    Iff.of_eq (congrFun (congrFun i.inv_hom_id y) y')
  choose f hf using fun x => (h1 x x).2 rfl
  choose g hg using fun y => (h2 y y).2 rfl
  have hfun : ∀ x y, R i.hom x y → y = f x := fun x y h => ((h2 _ _).1 ⟨x, (hf x).2, h⟩).symm
  have hl : ∀ x, g (f x) = x := fun x =>
    ((h1 _ _).1 ⟨f x, (hf x).1, hfun (g (f x)) (f x) (hg (f x)).2 ▸ (hg (f x)).1⟩).symm
  have hr : ∀ y, f (g y) = y := fun y => (hfun _ _ (hg y).2).symm
  exact ⟨f, Function.bijective_iff_has_inverse.2 ⟨g, hl, hr⟩,
    fun x y => ⟨hfun x y, fun h => h ▸ (hf x).1⟩⟩

/-- The disjoint union `A ⊕ B` as an object of `RelT`. -/
abbrev sm (A B : RelT) : RelT := ⟨A ⊕ B⟩

@[simp] theorem exists_sm {p : sm A B → Prop} :
    (∃ s, p s) ↔ (∃ a, p (Sum.inl a)) ∨ ∃ b, p (Sum.inr b) := Sum.exists

/-- The left injection `A ⟶ A ⊕ B`. -/
def inlR : A ⟶ sm A B := ofRel fun a s => s = Sum.inl a

/-- The right injection `B ⟶ A ⊕ B`. -/
def inrR : B ⟶ sm A B := ofRel fun b s => s = Sum.inr b

/-- The copairing `[f, g] : A ⊕ B ⟶ T`. -/
def descR (f : A ⟶ T) (g : B ⟶ T) : sm A B ⟶ T := ofRel fun s t => Sum.elim (R f · t) (R g · t) s

@[simp] theorem inlR_apply (a : A) (s : sm A B) : R (inlR : A ⟶ sm A B) a s ↔ s = Sum.inl a :=
  Iff.rfl
@[simp] theorem inrR_apply (b : B) (s : sm A B) : R (inrR : B ⟶ sm A B) b s ↔ s = Sum.inr b :=
  Iff.rfl
@[simp] theorem descR_inl (f : A ⟶ T) (g : B ⟶ T) (a : A) (t : T) :
    R (descR f g) (Sum.inl a) t ↔ R f a t := Iff.rfl
@[simp] theorem descR_inr (f : A ⟶ T) (g : B ⟶ T) (b : B) (t : T) :
    R (descR f g) (Sum.inr b) t ↔ R g b t := Iff.rfl

@[reassoc (attr := simp)] theorem inlR_descR (f : A ⟶ T) (g : B ⟶ T) :
    inlR ≫ descR f g = f := hom_ext fun _ _ => by simp
@[reassoc (attr := simp)] theorem inrR_descR (f : A ⟶ T) (g : B ⟶ T) :
    inrR ≫ descR f g = g := hom_ext fun _ _ => by simp

/-- `A ⊕ B` is a binary coproduct in `RelT`. -/
def sumIsColimit (A B : RelT) : IsColimit (BinaryCofan.mk (inlR : A ⟶ sm A B) inrR) :=
  BinaryCofan.IsColimit.mk _ (fun f g => descR f g) (fun _ _ => inlR_descR _ _)
    (fun _ _ => inrR_descR _ _) (fun f g m h1 h2 => hom_ext fun s t => by
      subst h1 h2; cases s <;> exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨_, e, h⟩ => e ▸ h⟩)

/-- The dependent sum `Σ j, F j` as an object of `RelT`. -/
abbrev sg {J : Type} (F : J → RelT) : RelT := ⟨Σ j, F j⟩

@[simp] theorem exists_sg {J : Type} {F : J → RelT} {p : sg F → Prop} :
    (∃ s, p s) ↔ ∃ j, ∃ x : F j, p ⟨j, x⟩ := Sigma.exists

/-- The `j`-th injection `F j ⟶ Σ F`. -/
def injR {J : Type} (F : J → RelT) (j : J) : F j ⟶ sg F := ofRel fun x s => s = ⟨j, x⟩

/-- The copairing `Σ F ⟶ T` of a family `F j ⟶ T`. -/
def sdescR {J : Type} {F : J → RelT} (h : ∀ j, F j ⟶ T) : sg F ⟶ T :=
  ofRel fun s t => R (h s.1) s.2 t

@[simp] theorem injR_apply {J : Type} (F : J → RelT) (j : J) (x : F j) (s : sg F) :
    R (injR F j) x s ↔ s = ⟨j, x⟩ := Iff.rfl
@[simp] theorem sdescR_apply {J : Type} {F : J → RelT} (h : ∀ j, F j ⟶ T) (j : J) (x : F j)
    (t : T) : R (sdescR h) ⟨j, x⟩ t ↔ R (h j) x t := Iff.rfl

@[reassoc (attr := simp)] theorem injR_sdescR {J : Type} {F : J → RelT} (h : ∀ j, F j ⟶ T)
    (j : J) : injR F j ≫ sdescR h = h j := hom_ext fun _ _ => by simp

/-- `Σ j, F j` is a coproduct in `RelT`. -/
def sigmaIsColimit {J : Type} (F : J → RelT) : IsColimit (Cofan.mk (sg F) (injR F)) :=
  Cofan.IsColimit.mk _ (fun t => sdescR t.inj) (fun t j => injR_sdescR _ _)
    (fun t m h => hom_ext fun ⟨j, x⟩ y => by
      rw [show R (sdescR t.inj) ⟨j, x⟩ y ↔ R (t.inj j) x y from Iff.rfl, ← h j]
      exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨_, e, h⟩ => e ▸ h⟩)

instance : HasCoproducts.{0} RelT :=
  hasCoproducts_of_colimit_cofans (fun F => Cofan.mk (sg F) (injR F)) sigmaIsColimit

instance : HasFiniteCoproducts RelT := hasFiniteCoproducts_of_hasCoproducts.{0} RelT

instance (A B : RelT) : HasColimit (pair A B) := inferInstance

/-- The chosen binary coproduct `A ⨿ B` is `A ⊕ B`. -/
noncomputable def sumIso (A B : RelT) [HasBinaryCoproduct A B] : A ⨿ B ≅ sm A B :=
  colimit.isoColimitCocone (⟨_, sumIsColimit A B⟩ : ColimitCocone (pair A B))

@[reassoc (attr := simp)] theorem inl_sumIso (A B : RelT) [HasBinaryCoproduct A B] :
    coprod.inl ≫ (sumIso A B).hom = inlR :=
  colimit.isoColimitCocone_ι_hom _ (⟨WalkingPair.left⟩ : Discrete _)
@[reassoc (attr := simp)] theorem inr_sumIso (A B : RelT) [HasBinaryCoproduct A B] :
    coprod.inr ≫ (sumIso A B).hom = inrR :=
  colimit.isoColimitCocone_ι_hom _ (⟨WalkingPair.right⟩ : Discrete _)

/-- Every map out of `A ⨿ B` is a copairing on `A ⊕ B`. -/
theorem coprod_eq [HasBinaryCoproduct A B] (m : A ⨿ B ⟶ T) :
    m = (sumIso A B).hom ≫ descR (coprod.inl ≫ m) (coprod.inr ≫ m) := by
  ext <;> simp

/-- The chosen coproduct `∐ F` is `Σ j, F j`. -/
noncomputable def sigmaIso {J : Type} (F : J → RelT) [HasCoproduct F] : ∐ F ≅ sg F :=
  colimit.isoColimitCocone
    (⟨_, sigmaIsColimit F⟩ : ColimitCocone (Discrete.functor F))

@[reassoc (attr := simp)] theorem ι_sigmaIso {J : Type} (F : J → RelT) [HasCoproduct F] (j : J) :
    Sigma.ι F j ≫ (sigmaIso F).hom = injR F j :=
  colimit.isoColimitCocone_ι_hom _ (⟨j⟩ : Discrete J)

@[reassoc (attr := simp)] theorem ι_sigmaIso' {J : Type} (F : J → RelT) {i1 i2 : HasCoproduct F}
    (j : J) : @Sigma.ι _ _ _ F i2 j ≫ (@sigmaIso J F i1).hom = injR F j := by
  obtain rfl : i1 = i2 := rfl
  exact ι_sigmaIso F j

/-- Every map out of `∐ F` is a copairing on `Σ j, F j`. -/
theorem sigma_eq {J : Type} {F : J → RelT} [HasCoproduct F] (m : ∐ F ⟶ T) :
    m = (sigmaIso F).hom ≫ sdescR (fun j => Sigma.ι F j ≫ m) := by
  ext; simp

/-- The iterate of `f : X ⟶ A ⊕ X`: `x` is related to `a` when a run `x → ⋯ → y` of `f` through
the right summand ends with `f y (inl a)`. -/
def iterS (f : X ⟶ sm A X) : X ⟶ A :=
  ofRel fun x a => ∃ y, ReflTransGen (fun y z => R f y (Sum.inr z)) x y ∧ R f y (Sum.inl a)

@[simp] theorem iterS_apply (f : X ⟶ sm A X) (x : X) (a : A) :
    R (iterS f) x a ↔
      ∃ y, ReflTransGen (fun y z => R f y (Sum.inr z)) x y ∧ R f y (Sum.inl a) := Iff.rfl

theorem iterS_nat {A' : RelT} (f : X ⟶ sm A X) (h : A ⟶ A') :
    iterS (f ≫ descR (h ≫ inlR) inrR) = iterS f ≫ h := hom_ext fun x a => by
  simp only [iterS_apply, comp_apply, Sum.exists, descR_inl, descR_inr, inlR_apply,
    inrR_apply, reduceCtorEq, and_false, exists_false, false_or, or_false, Sum.inr.injEq,
    Sum.inl.injEq, exists_eq_right']
  constructor
  · rintro ⟨y, hy, a', h1, h2⟩; exact ⟨a', ⟨y, hy, h1⟩, h2⟩
  · rintro ⟨a', ⟨y, hy, h1⟩, h2⟩; exact ⟨y, hy, a', h1, h2⟩

theorem iterS_iteration (f : X ⟶ sm A X) : iterS f = f ≫ descR (𝟙 A) (iterS f) :=
  hom_ext fun x a => by
  simp only [iterS_apply, comp_apply, Sum.exists, descR_inl, descR_inr, id_apply,
    exists_eq_right]
  constructor
  · rintro ⟨y, hy, h⟩
    rcases ReflTransGen.cases_head hy with rfl | ⟨x1, h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨x1, h1, y, h2, h⟩
  · rintro (h | ⟨x1, h1, y, h2, h⟩)
    · exact ⟨x, ReflTransGen.refl, h⟩
    · exact ⟨y, ReflTransGen.head h1 h2, h⟩

theorem iterS_dinat {Y : RelT} (f : X ⟶ sm A Y) (g : Y ⟶ X) :
    iterS (f ≫ descR inlR (g ≫ inrR)) = f ≫ descR (𝟙 A) (iterS (g ≫ f)) :=
  hom_ext fun x a => by
  simp only [iterS_apply, comp_apply, Sum.exists, descR_inl, descR_inr, inlR_apply,
    inrR_apply, id_apply, reduceCtorEq, and_false, exists_false, or_false, false_or,
    Sum.inr.injEq, Sum.inl.injEq, exists_eq_right, exists_eq_right']
  have fw : ∀ x1 x', ReflTransGen (fun y z => ∃ b, R f y (Sum.inr b) ∧ R g b z) x1 x' →
      ∀ y, R g y x1 → ∃ y', ReflTransGen (fun y z => ∃ b, R g y b ∧ R f b (Sum.inr z)) y y' ∧
        R g y' x' := by
    intro x1 x' h
    induction h with
    | refl => exact fun y hy => ⟨y, ReflTransGen.refl, hy⟩
    | tail _ hs ih =>
      obtain ⟨b, hb1, hb2⟩ := hs
      intro y hy
      obtain ⟨y', h1, h2⟩ := ih y hy
      exact ⟨b, h1.tail ⟨_, h2, hb1⟩, hb2⟩
  have bw : ∀ y y', ReflTransGen (fun y z => ∃ b, R g y b ∧ R f b (Sum.inr z)) y y' →
      R f x (Sum.inr y) → ∀ x'', R g y' x'' →
        ReflTransGen (fun y z => ∃ b, R f y (Sum.inr b) ∧ R g b z) x x'' := by
    intro y y' h hx
    induction h with
    | refl => exact fun x'' h => ReflTransGen.single ⟨_, hx, h⟩
    | tail _ hs ih =>
      obtain ⟨b, hb1, hb2⟩ := hs
      exact fun x'' h => (ih _ hb1).tail ⟨_, hb2, h⟩
  constructor
  · rintro ⟨x', hx', ha⟩
    rcases ReflTransGen.cases_head hx' with rfl | ⟨x1, ⟨y, hy1, hy2⟩, h2⟩
    · exact Or.inl ha
    · obtain ⟨y', h1, h3⟩ := fw x1 x' h2 y hy2
      exact Or.inr ⟨y, hy1, y', h1, x', h3, ha⟩
  · rintro (ha | ⟨y, hy, y', h1, x', h3, ha⟩)
    · exact ⟨x, ReflTransGen.refl, ha⟩
    · exact ⟨x', bw y y' h1 hy x' h3, ha⟩

theorem rtg_mono {α : Type} {r p : α → α → Prop} (h : ∀ a b, r a b → p a b) {a b : α}
    (hab : ReflTransGen r a b) : ReflTransGen p a b :=
  ReflTransGen.mono h _ _ hab

theorem iterS_diagonal (f : X ⟶ sm (sm A X) X) :
    iterS (iterS f) = iterS (f ≫ descR (𝟙 _) inrR) := hom_ext fun x a => by
  have hstep : ∀ y z, R (f ≫ descR (𝟙 _) inrR) y (Sum.inr z) ↔
      R f y (Sum.inl (Sum.inr z)) ∨ R f y (Sum.inr z) := by
    intro y z
    constructor
    · rintro ⟨(s | s), h1, h2⟩
      · exact Or.inl ((show s = Sum.inr z from h2) ▸ h1)
      · exact Or.inr (Sum.inr_injective (show Sum.inr z = Sum.inr s from h2) ▸ h1)
    · rintro (h | h)
      · exact ⟨_, h, (rfl : Sum.inr z = Sum.inr z)⟩
      · exact ⟨_, h, (rfl : Sum.inr z = Sum.inr z)⟩
  have hexit : ∀ y, R (f ≫ descR (𝟙 _) inrR) y (Sum.inl a) ↔ R f y (Sum.inl (Sum.inl a)) := by
    intro y
    constructor
    · rintro ⟨(s | s), h1, h2⟩
      · exact (show s = Sum.inl a from h2) ▸ h1
      · exact absurd (show Sum.inl a = Sum.inr s from h2) Sum.inl_ne_inr
    · intro h
      exact ⟨_, h, (rfl : Sum.inl a = Sum.inl a)⟩
  simp only [iterS_apply, hstep, hexit]
  constructor
  · rintro ⟨y, hy, w, hw, ha⟩
    have hout : ∀ y, ReflTransGen (fun y z => ∃ w, ReflTransGen (fun y z => R f y (Sum.inr z))
        y w ∧ R f w (Sum.inl (Sum.inr z))) x y → ReflTransGen (fun y z =>
          R f y (Sum.inl (Sum.inr z)) ∨ R f y (Sum.inr z)) x y := by
      intro y h
      induction h with
      | refl => exact ReflTransGen.refl
      | tail _ hs ih =>
        obtain ⟨w, h1, h2⟩ := hs
        exact (ih.trans (rtg_mono (fun _ _ h => Or.inr h) h1)).tail (Or.inl h2)
    exact ⟨w, (hout y hy).trans (rtg_mono (fun _ _ h => Or.inr h) hw), ha⟩
  · rintro ⟨y, hy, ha⟩
    have key : ∀ y, ReflTransGen (fun y z => R f y (Sum.inl (Sum.inr z)) ∨
        R f y (Sum.inr z)) x y → ∃ y', ReflTransGen (fun y z => ∃ w,
          ReflTransGen (fun y z => R f y (Sum.inr z)) y w ∧ R f w (Sum.inl (Sum.inr z))) x y' ∧
          ReflTransGen (fun y z => R f y (Sum.inr z)) y' y := by
      intro y h
      induction h with
      | refl => exact ⟨x, ReflTransGen.refl, ReflTransGen.refl⟩
      | tail _ hs ih =>
        obtain ⟨y', h1, h2⟩ := ih
        rcases hs with hs | hs
        · exact ⟨_, h1.tail ⟨_, h2, hs⟩, ReflTransGen.refl⟩
        · exact ⟨y', h1, h2.tail hs⟩
    obtain ⟨y', h1, h2⟩ := key y hy
    exact ⟨y', h1, y, h2, ha⟩

/-- Iteration is invariant under a change of state space along a split mono `u ≫ v = 𝟙`. -/
theorem iterS_conj {Y : RelT} (G : Y ⟶ sm A Y) (u : Y ⟶ Z) (v : Z ⟶ Y) (huv : u ≫ v = 𝟙 Y) :
    iterS G = u ≫ iterS (v ≫ G ≫ descR inlR (u ≫ inrR)) := by
  have h := iterS_dinat (v ≫ G) u
  rw [reassoc_of% huv, Category.assoc, Category.assoc, ← iterS_iteration] at h
  rw [h, reassoc_of% huv]

/-- The commutative identity on `Σ j, X`: iterating `f` with the summand index updated by `ρ`
is iterating `f` with the index forgotten. -/
theorem iterS_commutative {J : Type} (ρ : J → J → J) (f : X ⟶ sm A (sg fun _ : J => X)) :
    iterS (sdescR fun i =>
        f ≫ descR inlR (sdescR (fun j => injR (fun _ : J => X) (ρ i j)) ≫ inrR)) =
      sdescR (fun _ => 𝟙 X) ≫ iterS (f ≫ descR inlR (sdescR (fun _ => 𝟙 X) ≫ inrR)) :=
  hom_ext fun ⟨i, x⟩ a => by
  set G : sg (fun _ : J => X) ⟶ sm A (sg fun _ : J => X) :=
    sdescR fun i => f ≫ descR inlR (sdescR (fun j => injR (fun _ : J => X) (ρ i j)) ≫ inrR)
  set H : X ⟶ sm A X := f ≫ descR inlR (sdescR (fun _ => 𝟙 X) ≫ inrR)
  have hG_step : ∀ i x j y, R G ⟨i, x⟩ (Sum.inr ⟨j, y⟩) ↔
      ∃ k, R f x (Sum.inr ⟨k, y⟩) ∧ j = ρ i k := by
    intro i x j y
    constructor
    · rintro ⟨(a' | ⟨k, y'⟩), h1, h2⟩
      · exact absurd (show Sum.inr _ = Sum.inl a' from h2) Sum.inr_ne_inl
      · obtain ⟨s', hs', ht⟩ := h2
        have hs'' : s' = ⟨ρ i k, y'⟩ := hs'
        subst hs''
        have ht' : (⟨j, y⟩ : sg fun _ : J => X) = ⟨ρ i k, y'⟩ := Sum.inr_injective ht
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at ht'
        obtain ⟨rfl, rfl⟩ := ht'
        exact ⟨k, h1, rfl⟩
    · rintro ⟨k, h1, rfl⟩
      exact ⟨Sum.inr ⟨k, y⟩, h1, _, rfl, rfl⟩
  have hG_exit : ∀ i x, R G ⟨i, x⟩ (Sum.inl a) ↔ R f x (Sum.inl a) := by
    intro i x
    constructor
    · rintro ⟨(a' | ⟨k, y'⟩), h1, h2⟩
      · obtain rfl := Sum.inl_injective (show Sum.inl a = Sum.inl a' from h2)
        exact h1
      · obtain ⟨s', -, ht⟩ := h2
        exact absurd (show Sum.inl a = Sum.inr s' from ht) Sum.inl_ne_inr
    · intro h
      exact ⟨Sum.inl a, h, rfl⟩
  have hH_step : ∀ x y, R H x (Sum.inr y) ↔ ∃ k, R f x (Sum.inr ⟨k, y⟩) := by
    intro x y
    constructor
    · rintro ⟨(a' | ⟨k, y'⟩), h1, h2⟩
      · exact absurd (show Sum.inr y = Sum.inl a' from h2) Sum.inr_ne_inl
      · obtain ⟨s', hs', ht⟩ := h2
        have hs'' : y' = s' := hs'
        subst hs''
        obtain rfl := Sum.inr_injective (show Sum.inr y = Sum.inr y' from ht)
        exact ⟨k, h1⟩
    · rintro ⟨k, h1⟩
      exact ⟨Sum.inr ⟨k, y⟩, h1, y, rfl, rfl⟩
  have hH_exit : ∀ x, R H x (Sum.inl a) ↔ R f x (Sum.inl a) := by
    intro x
    constructor
    · rintro ⟨(a' | ⟨k, y'⟩), h1, h2⟩
      · obtain rfl := Sum.inl_injective (show Sum.inl a = Sum.inl a' from h2)
        exact h1
      · obtain ⟨s', -, ht⟩ := h2
        exact absurd (show Sum.inl a = Sum.inr s' from ht) Sum.inl_ne_inr
    · intro h
      exact ⟨Sum.inl a, h, rfl⟩
  simp only [iterS_apply, comp_apply]
  constructor
  · rintro ⟨⟨j, y⟩, hy, ha⟩
    have proj : ∀ s, ReflTransGen (fun y z => R G y (Sum.inr z)) ⟨i, x⟩ s →
        ReflTransGen (fun y z => R H y (Sum.inr z)) x s.2 := by
      intro s h
      induction h with
      | refl => exact ReflTransGen.refl
      | @tail s1 s2 _ hs ih =>
        obtain ⟨k1, y1⟩ := s1
        obtain ⟨k2, y2⟩ := s2
        obtain ⟨k, hk, -⟩ := (hG_step k1 y1 k2 y2).1 hs
        exact ih.tail ((hH_step y1 y2).2 ⟨k, hk⟩)
    exact ⟨x, rfl, y, proj _ hy, (hH_exit y).2 ((hG_exit j y).1 ha)⟩
  · rintro ⟨x', hx', y, hy, ha⟩
    have hx'' : x = x' := hx'
    subst hx''
    have lift : ∀ y, ReflTransGen (fun y z => R H y (Sum.inr z)) x y →
        ∃ j, ReflTransGen (fun y z => R G y (Sum.inr z)) ⟨i, x⟩ ⟨j, y⟩ := by
      intro y h
      induction h with
      | refl => exact ⟨i, ReflTransGen.refl⟩
      | @tail y1 y2 _ hs ih =>
        obtain ⟨j1, hj1⟩ := ih
        obtain ⟨k, hk⟩ := (hH_step y1 y2).1 hs
        exact ⟨ρ j1 k, hj1.tail ((hG_step j1 y1 _ y2).2 ⟨k, hk, rfl⟩)⟩
    obtain ⟨j, hj⟩ := lift y hy
    exact ⟨⟨j, y⟩, hj, (hG_exit j y).2 ((hH_exit y).1 ha)⟩

@[simp] theorem descR_comp (f : A ⟶ T) (g : B ⟶ T) (k : T ⟶ Z) :
    descR f g ≫ k = descR (f ≫ k) (g ≫ k) := hom_ext fun s t => by cases s <;> rfl

@[simp] theorem sdescR_comp {J : Type} {F : J → RelT} (h : ∀ j, F j ⟶ T) (k : T ⟶ Z) :
    sdescR h ≫ k = sdescR (fun j => h j ≫ k) := hom_ext fun _ _ => Iff.rfl

theorem map_sumIso {A' B' : RelT} [HasBinaryCoproduct A B] [HasBinaryCoproduct A' B']
    (h : A ⟶ A') (k : B ⟶ B') :
    coprod.map h k ≫ (sumIso A' B').hom = (sumIso A B).hom ≫ descR (h ≫ inlR) (k ≫ inrR) := by
  ext <;> simp

theorem desc_sumIso [HasBinaryCoproduct A B] (h : A ⟶ T) (k : B ⟶ T) :
    coprod.desc h k = (sumIso A B).hom ≫ descR h k := by
  ext
  · rw [coprod.inl_desc, inl_sumIso_assoc, inlR_descR]
  · rw [coprod.inr_desc, inr_sumIso_assoc, inrR_descR]

theorem desc_sigmaIso {J : Type} {F : J → RelT} [HasCoproduct F] (h : ∀ j, F j ⟶ T) :
    Sigma.desc h = (sigmaIso F).hom ≫ sdescR h := by
  ext; simp

/-- Iteration along a change of state space by an isomorphism. -/
theorem iterS_iso {Y : RelT} (K : Z ⟶ sm A Z) (u : Y ⟶ Z) (v : Z ⟶ Y) (hvu : v ≫ u = 𝟙 Z) :
    iterS (u ≫ K ≫ descR inlR (v ≫ inrR)) = u ≫ iterS K := by
  have h := iterS_dinat (u ≫ K) v
  rw [reassoc_of% hvu] at h
  simp only [Category.assoc] at h
  rw [h, ← iterS_iteration]

end RelT

open RelT

/-- **Iteration on relations** (Selinger, Remark 6.7, for relations instead of partial
functions): on `RelT` with its coproducts `⊕`, the iterate of `f : X ⟶ A ⨿ X` relates `x` to
`a` when a run `x → x₁ → ⋯ → xₙ` of `f` through the right summand exits at `a`. -/
noncomputable def relIteration : IterationOperator RelT where
  iter f := iterS (f ≫ (sumIso _ _).hom)
  naturality f h := by
    simp only [Category.assoc, map_sumIso, Category.id_comp]
    rw [← Category.assoc]
    exact iterS_nat _ _
  dinaturality {A X Y} f g := by
    simp only [Category.assoc, map_sumIso, desc_sumIso, Category.id_comp]
    simpa only [Category.assoc] using iterS_dinat (f ≫ (sumIso A Y).hom) g
  iteration f := by
    rw [desc_sumIso, ← Category.assoc]
    exact iterS_iteration _
  diagonal {A X} f := by
    have key : (sumIso (A ⨿ X) X).hom ≫ descR ((sumIso A X).hom ≫ inlR) inrR ≫
        descR (𝟙 _) inrR =
        (coprod.associator A X X).hom ≫ coprod.map (𝟙 A) (codiag X) ≫ (sumIso A X).hom := by
      ext <;> simp [coprod.inl_desc, coprod.inr_desc]
    rw [← iterS_nat, iterS_diagonal]
    simp only [Category.assoc, key]

/-- **Relations form an iteration theory**: `relIteration` satisfies the commutative identity
(Bloom–Ésik). Running `f` with the summand index updated by `ρ` and forgetting the index agree. -/
noncomputable def relIterationTheory : IterationTheory RelT where
  toIterationOperator := relIteration
  commutative {A X} n ρ f := by
    change iterS _ = _ ≫ iterS _
    have hK := iterS_commutative ρ
      (f ≫ (sumIso A _).hom ≫ descR inlR ((sigmaIso (fun _ : Fin n => X)).hom ≫ inrR))
    rw [iterS_conj _ (@sigmaIso _ (fun _ : Fin n => X) _).hom (@sigmaIso _ _ _).inv
      (Iso.hom_inv_id _), desc_sigmaIso, desc_sigmaIso]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, sdescR_comp, map_sumIso, descR_comp,
      inlR_descR, inrR_descR, Category.id_comp, desc_sigmaIso, ι_sigmaIso'_assoc] at hK ⊢
    exact congrArg _ hK

namespace RelT

variable {X Y Z A B T : RelT}

/-- The zero maps of `RelT` are the empty relations. -/
instance : HasZeroMorphisms RelT where
  zero _ _ := ⟨ofRel fun _ _ => False⟩
  comp_zero _ _ := hom_ext fun _ _ => ⟨fun ⟨_, _, h⟩ => h, False.elim⟩
  zero_comp _ _ _ _ := hom_ext fun _ _ => ⟨fun ⟨_, h, _⟩ => h, False.elim⟩

@[simp] theorem zero_apply (x : X) (y : Y) : R (0 : X ⟶ Y) x y ↔ False := Iff.rfl

/-- The projection `A ⊕ B ⟶ A` (the converse of `inlR`). -/
def fstR : sm A B ⟶ A := ofRel fun s a => s = Sum.inl a

/-- The projection `A ⊕ B ⟶ B` (the converse of `inrR`). -/
def sndR : sm A B ⟶ B := ofRel fun s b => s = Sum.inr b

/-- The pairing `T ⟶ A ⊕ B` of two relations. -/
def liftR (f : T ⟶ A) (g : T ⟶ B) : T ⟶ sm A B :=
  ofRel fun t s => Sum.elim (R f t) (R g t) s

@[simp] theorem fstR_apply (s : sm A B) (a : A) : R (fstR : sm A B ⟶ A) s a ↔ s = Sum.inl a :=
  Iff.rfl
@[simp] theorem sndR_apply (s : sm A B) (b : B) : R (sndR : sm A B ⟶ B) s b ↔ s = Sum.inr b :=
  Iff.rfl

theorem inlR_fstR : (inlR : A ⟶ sm A B) ≫ fstR = 𝟙 A := hom_ext fun _ _ => by simp
theorem inlR_sndR : (inlR : A ⟶ sm A B) ≫ sndR = 0 := hom_ext fun _ _ => by simp
theorem inrR_fstR : (inrR : B ⟶ sm A B) ≫ fstR = 0 := hom_ext fun _ _ => by simp
theorem inrR_sndR : (inrR : B ⟶ sm A B) ≫ sndR = 𝟙 B := hom_ext fun _ _ => by simp

theorem liftR_fstR (f : T ⟶ A) (g : T ⟶ B) : liftR f g ≫ fstR = f :=
  hom_ext fun _ a => ⟨fun ⟨_, h1, h2⟩ => by subst h2; exact h1, fun h => ⟨Sum.inl a, h, rfl⟩⟩
theorem liftR_sndR (f : T ⟶ A) (g : T ⟶ B) : liftR f g ≫ sndR = g :=
  hom_ext fun _ b => ⟨fun ⟨_, h1, h2⟩ => by subst h2; exact h1, fun h => ⟨Sum.inr b, h, rfl⟩⟩

/-- Maps into `A ⊕ B` are determined by their two components. -/
theorem ext_sm {m m' : T ⟶ sm A B} (h1 : m ≫ fstR = m' ≫ fstR) (h2 : m ≫ sndR = m' ≫ sndR) :
    m = m' := hom_ext fun t s => by
  cases s with
  | inl a =>
    have := congrArg (fun k => R k t a) h1
    exact Iff.of_eq (by simpa using this)
  | inr b =>
    have := congrArg (fun k => R k t b) h2
    exact Iff.of_eq (by simpa using this)

/-- `A ⊕ B` with injections and projections is a binary biproduct in `RelT`. -/
def biconeR (A B : RelT) : BinaryBicone A B where
  pt := sm A B
  fst := fstR
  snd := sndR
  inl := inlR
  inr := inrR
  inl_fst := inlR_fstR
  inl_snd := inlR_sndR
  inr_fst := inrR_fstR
  inr_snd := inrR_sndR

/-- `biconeR A B` is a bilimit. -/
def biconeR_isBilimit (A B : RelT) : (biconeR A B).IsBilimit where
  isLimit := BinaryFan.IsLimit.mk _ (fun f g => liftR f g) (fun f g => liftR_fstR f g)
    (fun f g => liftR_sndR f g) (fun f g _ h1 h2 => ext_sm
      ((h1.trans (liftR_fstR f g).symm)) ((h2.trans (liftR_sndR f g).symm)))
  isColimit := sumIsColimit A B

instance : HasBinaryBiproducts RelT :=
  ⟨fun A B => HasBinaryBiproduct.mk ⟨biconeR A B, biconeR_isBilimit A B⟩⟩

/-- The sum `f + g` of `SemiadditiveOfBinaryBiproducts.leftAdd` is the union of relations. -/
theorem leftAdd_apply (f g : A ⟶ B) (x : A) (y : B) :
    R (SemiadditiveOfBinaryBiproducts.leftAdd A B f g) x y ↔ R f x y ∨ R g x y := by
  have e1 : biprod.desc (inlR : B ⟶ sm B B) inrR ≫ fstR = biprod.fst :=
    biprod.hom_ext' _ _ (by rw [biprod.inl_desc_assoc, inlR_fstR, biprod.inl_fst])
      (by rw [biprod.inr_desc_assoc, inrR_fstR, biprod.inr_fst])
  have e2 : biprod.desc (inlR : B ⟶ sm B B) inrR ≫ sndR = biprod.snd :=
    biprod.hom_ext' _ _ (by rw [biprod.inl_desc_assoc, inlR_sndR, biprod.inl_snd])
      (by rw [biprod.inr_desc_assoc, inrR_sndR, biprod.inr_snd])
  have e3 : biprod.lift f g ≫ biprod.desc inlR inrR = liftR f g := ext_sm
    (by rw [Category.assoc, e1, biprod.lift_fst, liftR_fstR])
    (by rw [Category.assoc, e2, biprod.lift_snd, liftR_sndR])
  have e4 : (inlR : B ⟶ sm B B) ≫ biprod.lift fstR sndR = biprod.inl :=
    biprod.hom_ext _ _ (by rw [Category.assoc, biprod.lift_fst, inlR_fstR, biprod.inl_fst])
      (by rw [Category.assoc, biprod.lift_snd, inlR_sndR, biprod.inl_snd])
  have e5 : (inrR : B ⟶ sm B B) ≫ biprod.lift fstR sndR = biprod.inr :=
    biprod.hom_ext _ _ (by rw [Category.assoc, biprod.lift_fst, inrR_fstR, biprod.inr_fst])
      (by rw [Category.assoc, biprod.lift_snd, inrR_sndR, biprod.inr_snd])
  have e6 : biprod.lift (fstR : sm B B ⟶ B) sndR ≫ biprod.desc (𝟙 B) (𝟙 B) = descR (𝟙 B) (𝟙 B) :=
    hom_ext fun s y => by
      cases s with
      | inl b =>
        have := congrArg (fun k => R k b y)
          (show inlR ≫ biprod.lift fstR sndR ≫ biprod.desc (𝟙 B) (𝟙 B) = 𝟙 B by
            rw [reassoc_of% e4, biprod.inl_desc])
        exact Iff.of_eq (by simpa using this)
      | inr b =>
        have := congrArg (fun k => R k b y)
          (show inrR ≫ biprod.lift fstR sndR ≫ biprod.desc (𝟙 B) (𝟙 B) = 𝟙 B by
            rw [reassoc_of% e5, biprod.inr_desc])
        exact Iff.of_eq (by simpa using this)
  have hiso := (biprod.uniqueUpToIso B B (biconeR_isBilimit B B)).inv_hom_id
  simp only [biprod.uniqueUpToIso_inv, biprod.uniqueUpToIso_hom] at hiso
  have : SemiadditiveOfBinaryBiproducts.leftAdd A B f g = liftR f g ≫ descR (𝟙 B) (𝟙 B) := by
    rw [← e3, ← e6]
    change biprod.lift f g ≫ biprod.desc (𝟙 B) (𝟙 B) = _
    conv_lhs => rw [← Category.id_comp (biprod.desc (𝟙 B) (𝟙 B)), ← hiso]
    simp only [Category.assoc]
    rfl
  rw [this]
  constructor
  · rintro ⟨(b | b), h1, h2⟩
    · exact Or.inl ((show b = y from h2) ▸ h1)
    · exact Or.inr ((show b = y from h2) ▸ h1)
  · rintro (h | h)
    · exact ⟨Sum.inl y, h, rfl⟩
    · exact ⟨Sum.inr y, h, rfl⟩

/-- The Kleene star of a relation: its reflexive-transitive closure. -/
def starS (f : A ⟶ A) : A ⟶ A := ofRel (ReflTransGen (R f))

@[simp] theorem starS_apply (f : A ⟶ A) (x y : A) :
    R (starS f) x y ↔ ReflTransGen (R f) x y := Iff.rfl

end RelT

/-- **The Kleene star on relations** (Selinger, Proposition 6.11 and the example of `Rel`):
`f* = ⋃ₙ fⁿ`, the reflexive-transitive closure. -/
noncomputable def relRepetition : RepetitionOperator RelT where
  star f := starS f
  star_unfold f := hom_ext fun x y => by
    rw [leftAdd_apply, starS_apply, id_apply, ReflTransGen.cases_tail_iff, eq_comm]
    rfl
  star_add f g := hom_ext fun x y => by
    simp only [starS_apply, comp_apply]
    have hfg : R (SemiadditiveOfBinaryBiproducts.leftAdd _ _ f g) = fun x y => R f x y ∨ R g x y :=
      funext fun x => funext fun y => propext (leftAdd_apply f g x y)
    rw [hfg]
    constructor
    · intro h
      induction h with
      | refl => exact ⟨x, ReflTransGen.refl, ReflTransGen.refl⟩
      | @tail y z _ hs ih =>
        obtain ⟨a, ha, hy⟩ := ih
        rcases hs with hs | hs
        · rcases ReflTransGen.cases_tail hy with rfl | ⟨w, hw, v, hv1, hv2⟩
          · exact ⟨z, ha.tail hs, ReflTransGen.refl⟩
          · exact ⟨a, ha, hw.tail ⟨v, hv1, hv2.tail hs⟩⟩
        · exact ⟨a, ha, hy.tail ⟨z, hs, ReflTransGen.refl⟩⟩
    · rintro ⟨a, ha, hy⟩
      refine (rtg_mono (fun _ _ h => Or.inl h) ha).trans ?_
      clear ha
      induction hy with
      | refl => exact ReflTransGen.refl
      | tail _ hs ih =>
        obtain ⟨v, hv1, hv2⟩ := hs
        exact (ih.tail (Or.inr hv1)).trans (rtg_mono (fun _ _ h => Or.inl h) hv2)
  star_dinat f g := hom_ext fun b a => by
    simp only [starS_apply, comp_apply]
    constructor
    · rintro ⟨a0, h0, h⟩
      have key : ∀ a, ReflTransGen (fun x z => ∃ y, R g x y ∧ R f y z) a0 a →
          ∃ b', ReflTransGen (fun x z => ∃ y, R f x y ∧ R g y z) b b' ∧ R f b' a := by
        intro a h
        induction h with
        | refl => exact ⟨b, ReflTransGen.refl, h0⟩
        | tail _ hs ih =>
          obtain ⟨b', hb', hf⟩ := ih
          obtain ⟨y, hy1, hy2⟩ := hs
          exact ⟨y, hb'.tail ⟨_, hf, hy1⟩, hy2⟩
      exact key a h
    · rintro ⟨b', h, hf⟩
      have key : ∀ b', ReflTransGen (fun x z => ∃ y, R f x y ∧ R g y z) b b' →
          ∀ a, R f b' a → ∃ a0, R f b a0 ∧
            ReflTransGen (fun x z => ∃ y, R g x y ∧ R f y z) a0 a := by
        intro b' h
        induction h with
        | refl => exact fun a ha => ⟨a, ha, ReflTransGen.refl⟩
        | tail _ hs ih =>
          obtain ⟨y, hy1, hy2⟩ := hs
          intro a ha
          obtain ⟨a0, h0, hp⟩ := ih y hy1
          exact ⟨a0, h0, hp.tail ⟨_, hy2, ha⟩⟩
      exact key b' h a hf

namespace RelT

variable {X Y Z A B T : RelT}

/-- The `j`-th projection `Σ F ⟶ F j` (the converse of `injR`). -/
def projR {J : Type} (F : J → RelT) (j : J) : sg F ⟶ F j := ofRel fun s x => s = ⟨j, x⟩

/-- The pairing `T ⟶ Σ F` of a family `T ⟶ F j`. -/
def sliftR {J : Type} {F : J → RelT} (h : ∀ j, T ⟶ F j) : T ⟶ sg F :=
  ofRel fun t s => R (h s.1) t s.2

/-- `Σ j, F j` is a product in `RelT`. -/
def fanIsLimit {J : Type} (F : J → RelT) : IsLimit (Fan.mk (sg F) (projR F)) :=
  Fan.IsLimit.mk _ (fun t => sliftR t.proj)
    (fun t j => hom_ext fun _ _ =>
      ⟨fun ⟨_, h, e⟩ => by subst e; exact h, fun h => ⟨⟨j, _⟩, h, rfl⟩⟩)
    (fun t m h => hom_ext fun x ⟨j, y⟩ => by
      rw [show R (sliftR t.proj) x ⟨j, y⟩ ↔ R (t.proj j) x y from Iff.rfl, ← h j]
      exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, h, e⟩ => by subst e; exact h⟩)

instance : HasProducts.{0} RelT :=
  hasProducts_of_limit_fans (fun F => Fan.mk (sg F) (projR F)) fanIsLimit

instance : HasFiniteProducts RelT := hasFiniteProducts_of_hasProducts.{0} RelT

/-- The chosen binary product `A ⨯ B` is `A ⊕ B`. -/
noncomputable def prodIso (A B : RelT) [HasBinaryProduct A B] : A ⨯ B ≅ sm A B :=
  limit.isoLimitCone (⟨_, (biconeR_isBilimit A B).isLimit⟩ : LimitCone (pair A B))

@[reassoc (attr := simp)] theorem prodIso_fstR (A B : RelT) [HasBinaryProduct A B] :
    (prodIso A B).hom ≫ fstR = prod.fst :=
  limit.isoLimitCone_hom_π _ (⟨WalkingPair.left⟩ : Discrete _)
@[reassoc (attr := simp)] theorem prodIso_sndR (A B : RelT) [HasBinaryProduct A B] :
    (prodIso A B).hom ≫ sndR = prod.snd :=
  limit.isoLimitCone_hom_π _ (⟨WalkingPair.right⟩ : Discrete _)

@[reassoc (attr := simp)] theorem liftR_fstR' (f : T ⟶ A) (g : T ⟶ B) : liftR f g ≫ fstR = f :=
  liftR_fstR f g
@[reassoc (attr := simp)] theorem liftR_sndR' (f : T ⟶ A) (g : T ⟶ B) : liftR f g ≫ sndR = g :=
  liftR_sndR f g

@[reassoc (attr := simp)] theorem prodIso_inv_fst (A B : RelT) [HasBinaryProduct A B] :
    (prodIso A B).inv ≫ prod.fst = fstR := by
  rw [Iso.inv_comp_eq, prodIso_fstR]
@[reassoc (attr := simp)] theorem prodIso_inv_snd (A B : RelT) [HasBinaryProduct A B] :
    (prodIso A B).inv ≫ prod.snd = sndR := by
  rw [Iso.inv_comp_eq, prodIso_sndR]

theorem lift_inv [HasBinaryProduct A B] (f : T ⟶ A) (g : T ⟶ B) :
    liftR f g ≫ (prodIso A B).inv = prod.lift f g := by
  ext <;> simp [prod.lift_fst, prod.lift_snd]

@[reassoc] theorem map_prodIso {A' B' : RelT} [HasBinaryProduct A B] [HasBinaryProduct A' B']
    (h : A ⟶ A') (k : B ⟶ B') :
    (prodIso A B).inv ≫ prod.map h k = liftR (fstR ≫ h) (sndR ≫ k) ≫ (prodIso A' B').inv := by
  rw [Iso.inv_comp_eq]
  ext <;> simp

/-- The converse of a relation. -/
def conv (f : X ⟶ Y) : Y ⟶ X := ofRel fun y x => R f x y

@[simp] theorem conv_apply (f : X ⟶ Y) (y : Y) (x : X) : R (conv f) y x ↔ R f x y := Iff.rfl

theorem conv_comp (f : X ⟶ Y) (g : Y ⟶ Z) : conv (f ≫ g) = conv g ≫ conv f :=
  hom_ext fun _ _ => exists_congr fun _ => and_comm
@[simp] theorem conv_conv (f : X ⟶ Y) : conv (conv f) = f := hom_ext fun _ _ => Iff.rfl
theorem conv_id : conv (𝟙 X) = 𝟙 X := hom_ext fun _ _ => eq_comm
theorem conv_liftR (f : T ⟶ A) (g : T ⟶ B) : conv (liftR f g) = descR (conv f) (conv g) :=
  hom_ext fun s _ => by cases s <;> rfl
theorem conv_fstR : conv (fstR : sm A B ⟶ A) = inlR := hom_ext fun _ _ => Iff.rfl
theorem conv_sndR : conv (sndR : sm A B ⟶ B) = inrR := hom_ext fun _ _ => Iff.rfl
theorem conv_injective {f g : X ⟶ Y} (h : conv f = conv g) : f = g := by
  rw [← conv_conv f, h, conv_conv]

/-- The fixed point of `f : A ⊕ X ⟶ X` (product `⊕`): the converse of the iterate of the
converse. `a` is related to `x` when `f (inl a) x₀` and a run `x₀ → ⋯ → x` of `f ∘ inr`. -/
def fixS (f : sm A X ⟶ X) : A ⟶ X := conv (iterS (conv f))

theorem fixS_nat {A' : RelT} (f : sm A X ⟶ X) (h : A' ⟶ A) :
    fixS (liftR (fstR ≫ h) (sndR ≫ 𝟙 X) ≫ f) = h ≫ fixS f := by
  unfold fixS
  rw [conv_comp, conv_liftR, conv_comp, conv_comp, conv_fstR, conv_sndR, conv_id,
    Category.id_comp, iterS_nat, conv_comp, conv_conv]

theorem fixS_fixedPoint (f : sm A X ⟶ X) : fixS f = liftR (𝟙 A) (fixS f) ≫ f := by
  apply conv_injective
  unfold fixS
  rw [conv_comp, conv_liftR, conv_id, conv_conv]
  exact iterS_iteration _

theorem fixS_dinat (f : sm A Y ⟶ X) (g : X ⟶ Y) :
    fixS (liftR (fstR ≫ 𝟙 A) (sndR ≫ g) ≫ f) = liftR (𝟙 A) (fixS (f ≫ g)) ≫ f := by
  apply conv_injective
  unfold fixS
  rw [conv_comp, conv_liftR, conv_comp, conv_comp, conv_fstR, conv_sndR, conv_id,
    Category.id_comp, conv_conv, iterS_dinat, conv_comp, conv_comp, conv_liftR, conv_id,
    conv_conv]

theorem fixS_diagonal (f : sm (sm A X) X ⟶ X) :
    fixS (fixS f) = fixS (liftR (𝟙 _) sndR ≫ f) := by
  apply conv_injective
  unfold fixS
  rw [conv_conv, conv_conv, iterS_diagonal, conv_comp, conv_liftR, conv_id, conv_sndR,
    conv_conv]

end RelT

/-- **Fixed points on relations** (Selinger, Proposition 6.8, dual of `relIteration`): on
`RelT` with its products `⊕`, `fix f` relates `a` to every `x` reachable from `f (a, -)` by
feeding the output of `f` back into its second argument. -/
noncomputable def relFixedPoint : FixedPointOperator RelT where
  fix f := fixS ((prodIso _ _).inv ≫ f)
  naturality {A A' X} f h := by
    rw [map_prodIso_assoc]
    exact fixS_nat _ h
  dinaturality {A X Y} f g := by
    rw [map_prodIso_assoc, fixS_dinat, ← lift_inv]
    simp only [Category.assoc]
  fixedPoint {A X} f := by
    rw [← lift_inv, Category.assoc]
    exact fixS_fixedPoint _
  diagonal {A X} f := by
    have key : (liftR (𝟙 _) sndR ≫ liftR (fstR ≫ (prodIso A X).inv) (sndR ≫ 𝟙 X)) ≫
        (prodIso (A ⨯ X) X).inv =
        (prodIso A X).inv ≫ prod.map (𝟙 A) (diag X) ≫ (prod.associator A X X).inv := by
      rw [Iso.comp_inv_eq]
      apply ext_sm
      · ext <;> simp [prod.lift_fst, prod.lift_snd]
      · simp [prod.lift_fst, prod.lift_snd]
    rw [← fixS_nat, fixS_diagonal]
    congr 1
    rw [← Category.assoc, ← Category.assoc, key]
    simp only [Category.assoc]

/-- The cartesian center of `Type`: copy is the diagonal `x ↦ (x, x)`, erase the map to the
point. Catalogue: qt-def-cartesian-center. -/
def typeCartesianCenter : CartesianCenter (Type) where
  copy A := CartesianMonoidalCategory.lift (𝟙 A) (𝟙 A)
  erase A := CartesianMonoidalCategory.toUnit A
  counit _ := by
    apply CartesianMonoidalCategory.hom_ext
    · exact CartesianMonoidalCategory.toUnit_unique _ _
    · simp
  coassoc _ := by cat_disch
  comm _ := by cat_disch
  copy_tensor _ _ := by cat_disch
  erase_tensor _ _ := CartesianMonoidalCategory.toUnit_unique _ _
  copy_unit := by cat_disch
  erase_unit := CartesianMonoidalCategory.toUnit_unique _ _

end QT.Witnesses.CategoryTheory.Monoidal.Traced.Iteration
