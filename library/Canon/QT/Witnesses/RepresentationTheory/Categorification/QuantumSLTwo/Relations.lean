import Canon.RepresentationTheory.Categorification.QuantumSLTwo.Relations
import Canon.RepresentationTheory.Categorification.QuantumSLTwo.Relations.Sanity
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Ring.PUnit

noncomputable section

namespace QT.Witnesses.RepresentationTheory.Categorification.QuantumSLTwo.Relations

open _root_.CategoryTheory _root_.CategoryTheory.Bicategory _root_.CategoryTheory.Limits
  GradedPreadditive MonoidalCategory KhovanovLauda ZeroObject

universe w v u

section Trivial

variable (C : Type u) [Category.{v} C] [Preadditive C]

/-- Every morphism in degree `0`: the subgroup `⊤` in degree `0`, `⊥` elsewhere. -/
def trivialHomDeg (X Y : C) : ℤ → AddSubgroup (X ⟶ Y) :=
  fun s => if s = 0 then ⊤ else ⊥

variable {C}

theorem mem_trivialHomDeg {X Y : C} {s : ℤ} {f : X ⟶ Y} :
    f ∈ trivialHomDeg C X Y s ↔ s = 0 ∨ f = 0 := by
  unfold trivialHomDeg
  split_ifs with h <;> simp [h]

theorem mem_trivialHomDeg_zero {X Y : C} (f : X ⟶ Y) : f ∈ trivialHomDeg C X Y 0 :=
  mem_trivialHomDeg.2 (Or.inl rfl)

/-- The family `⊤` in degree `i₀`, `⊥` elsewhere, is an internal direct sum. -/
theorem isInternal_single (M : Type u) [AddCommGroup M] (i₀ : ℤ) :
    DirectSum.IsInternal (fun i : ℤ => if i = i₀ then (⊤ : AddSubgroup M) else ⊥) := by
  set A := fun i : ℤ => if i = i₀ then (⊤ : AddSubgroup M) else ⊥
  have key : ∀ x : DirectSum ℤ (fun i => A i), x = DirectSum.of (fun i => A i) i₀ (x i₀) := by
    intro x
    refine DFinsupp.ext fun i => ?_
    by_cases h : i = i₀
    · subst h; rw [DirectSum.of_eq_same]
    · have hx : ((x i : A i) : M) ∈ A i := (x i).2
      simp only [A, h, if_false, AddSubgroup.mem_bot] at hx
      rw [DirectSum.of_eq_of_ne i₀ i _ h]
      exact Subtype.ext hx
  refine ⟨fun x y hxy => ?_, fun m => ⟨DirectSum.of (fun i => A i) i₀ ⟨m, by simp [A]⟩, ?_⟩⟩
  · rw [key x, key y] at hxy ⊢
    simp only [DirectSum.coeAddMonoidHom_of] at hxy
    rw [Subtype.ext hxy]
  · rw [DirectSum.coeAddMonoidHom_of]

theorem isInternal_trivialHomDeg (X Y : C) : DirectSum.IsInternal (trivialHomDeg C X Y) :=
  isInternal_single (X ⟶ Y) 0

/-- Composition respects the trivial grading (`0 + 0 = 0`; a morphism of nonzero degree is `0`). -/
theorem comp_mem_trivialHomDeg {X Y Z : C} {s t : ℤ} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : f ∈ trivialHomDeg C X Y s) (hg : g ∈ trivialHomDeg C Y Z t) :
    f ≫ g ∈ trivialHomDeg C X Z (s + t) := by
  rw [mem_trivialHomDeg] at hf hg ⊢
  rcases hf with rfl | rfl
  · rcases hg with rfl | rfl
    · exact Or.inl (zero_add 0)
    · exact Or.inr Limits.comp_zero
  · exact Or.inr Limits.zero_comp

variable (C)

/-- The trivial grading as a graded preadditive structure: `Hom(X, Y) = Hom⁰(X, Y)`. -/
@[instance_reducible]
def trivialGradedPreadditive : GradedPreadditive C where
  homDeg := trivialHomDeg C
  isInternal := isInternal_trivialHomDeg
  id_mem X := mem_trivialHomDeg_zero (𝟙 X)
  comp_mem hf hg := comp_mem_trivialHomDeg hf hg

/-- With a zero object and binary biproducts the trivial grading is graded additive: the structure
maps of the biproducts have degree `0`, like every morphism. -/
@[instance_reducible]
def trivialGradedAdditive [HasZeroObject C] [HasBinaryBiproducts C] : GradedAdditive C where
  toGradedPreadditive := trivialGradedPreadditive C
  hasZeroObject := inferInstance
  exists_bicone X Y := ⟨BinaryBiproduct.bicone X Y, ⟨BinaryBiproduct.isBilimit X Y⟩,
    ⟨0, mem_trivialHomDeg_zero _⟩, ⟨0, mem_trivialHomDeg_zero _⟩, ⟨0, mem_trivialHomDeg_zero _⟩,
    ⟨0, mem_trivialHomDeg_zero _⟩⟩

end Trivial

/-- The objects of the carrier: `pt`, whose hom category is `ℚ-Mod`, and `zero`, a zero object
(every hom category involving it is the zero category). -/
inductive BQZ : Type
  | pt
  | zero
  deriving DecidableEq

namespace BQZ

/-- `ℚ-Mod`, the hom category of `pt`. -/
abbrev QMod : Type 1 := ModuleCat.{0} ℚ

/-- The coefficient ring of the hom category `a ⟶ b`: `ℚ` on `(pt, pt)`, the zero ring otherwise. -/
def R : BQZ → BQZ → Type
  | .pt, .pt => ℚ
  | _, _ => PUnit

instance : (a b : BQZ) → CommRing (R a b)
  | .pt, .pt => inferInstanceAs (CommRing ℚ)
  | .pt, .zero => inferInstanceAs (CommRing PUnit)
  | .zero, .pt => inferInstanceAs (CommRing PUnit)
  | .zero, .zero => inferInstanceAs (CommRing PUnit)

instance (b : BQZ) : Subsingleton (R .zero b) := by
  cases b <;> exact inferInstanceAs (Subsingleton PUnit)

instance (a : BQZ) : Subsingleton (R a .zero) := by
  cases a <;> exact inferInstanceAs (Subsingleton PUnit)

/-- The hom category `a ⟶ b`: modules over `R a b` (`ℚ-Mod` on `(pt, pt)`, the zero category
otherwise). -/
abbrev HomT (a b : BQZ) : Type 1 := ModuleCat.{0} (R a b)

/-- Every object of a hom category out of `zero` is a zero object. -/
theorem isZero_left {b : BQZ} (X : HomT .zero b) : IsZero X :=
  haveI : Subsingleton X := Module.subsingleton (R .zero b) X
  ModuleCat.isZero_of_subsingleton X

/-- Every object of a hom category into `zero` is a zero object. -/
theorem isZero_right {a : BQZ} (X : HomT a .zero) : IsZero X :=
  haveI : Subsingleton X := Module.subsingleton (R a .zero) X
  ModuleCat.isZero_of_subsingleton X

/-- In `ℚ-Mod`, tensoring a zero object on the left gives a zero object. -/
theorem isZero_tensor_left {X Y : QMod} (hX : IsZero X) : IsZero (X ⊗ Y) := by
  rw [IsZero.iff_id_eq_zero] at hX ⊢
  rw [← MonoidalCategory.id_whiskerRight, hX, MonoidalPreadditive.zero_whiskerRight]

/-- In `ℚ-Mod`, tensoring a zero object on the right gives a zero object. -/
theorem isZero_tensor_right {X Y : QMod} (hY : IsZero Y) : IsZero (X ⊗ Y) := by
  rw [IsZero.iff_id_eq_zero] at hY ⊢
  rw [← MonoidalCategory.whiskerLeft_id, hY, MonoidalPreadditive.whiskerLeft_zero]

/-- Identity 1-morphisms: the unit `ℚ` of `ℚ-Mod` on `pt`, the zero module on `zero`. -/
def idHom : (a : BQZ) → HomT a a
  | .pt => 𝟙_ QMod
  | .zero => 0

/-- Composition of 1-morphisms: `⊗_ℚ` on `pt`, the zero module whenever `zero` is involved. -/
def compHom : {a b c : BQZ} → HomT a b → HomT b c → HomT a c
  | .pt, .pt, .pt, X, Y => ((X : QMod) ⊗ (Y : QMod) : QMod)
  | _, _, _, _, _ => 0

theorem isZero_compHom_mid {a c : BQZ} (f : HomT a .zero) (g : HomT .zero c) :
    IsZero (compHom f g) := by
  cases a <;> cases c
  · exact isZero_zero _
  · exact isZero_right _
  · exact isZero_left _
  · exact isZero_left _

theorem isZero_compHom_left {a b c : BQZ} {f : HomT a b} (hf : IsZero f) (g : HomT b c) :
    IsZero (compHom f g) := by
  cases a <;> cases b <;> cases c
  · exact isZero_tensor_left hf
  all_goals first | exact isZero_left _ | exact isZero_right _ | exact isZero_zero _

theorem isZero_compHom_right {a b c : BQZ} (f : HomT a b) {g : HomT b c} (hg : IsZero g) :
    IsZero (compHom f g) := by
  cases a <;> cases b <;> cases c
  · exact isZero_tensor_right hg
  all_goals first | exact isZero_left _ | exact isZero_right _ | exact isZero_zero _

/-- Closes an equation between 2-morphisms whose source 1-morphism is a zero object. -/
macro "zcell" : tactic => `(tactic| (apply Limits.IsZero.eq_of_src; solve_by_elim
  [isZero_left, isZero_right, isZero_zero, isZero_compHom_mid, isZero_compHom_left,
    isZero_compHom_right]))

/-- Left whiskering: `X ◁ η` on `pt`, `0` whenever `zero` is involved. -/
def whiskerLeftHom : {a b c : BQZ} → (f : HomT a b) → {g h : HomT b c} → (g ⟶ h) →
    (compHom f g ⟶ compHom f h)
  | .pt, .pt, .pt, f, g, h, η => MonoidalCategory.whiskerLeft (f : QMod) (η : (g : QMod) ⟶ h)
  | _, _, _, _, _, _, _ => 0

/-- Right whiskering: `η ▷ Z` on `pt`, `0` whenever `zero` is involved. -/
def whiskerRightHom : {a b c : BQZ} → {f g : HomT a b} → (f ⟶ g) → (h : HomT b c) →
    (compHom f h ⟶ compHom g h)
  | .pt, .pt, .pt, f, g, η, h => MonoidalCategory.whiskerRight (η : (f : QMod) ⟶ g) (h : QMod)
  | _, _, _, _, _, _, _ => 0

/-- The associator: that of `ℚ-Mod` on `pt`, the unique isomorphism of zero objects otherwise. -/
def assocHom : {a b c d : BQZ} → (f : HomT a b) → (g : HomT b c) → (h : HomT c d) →
    (compHom (compHom f g) h ≅ compHom f (compHom g h))
  | .pt, .pt, .pt, .pt, f, g, h => MonoidalCategory.associator (f : QMod) (g : QMod) (h : QMod)
  | .zero, _, _, _, _, _, _ => IsZero.iso (isZero_left _) (isZero_left _)
  | _, _, _, .zero, _, _, _ => IsZero.iso (isZero_right _) (isZero_right _)
  | .pt, .pt, .zero, .pt, f, _, _ =>
    IsZero.iso (isZero_zero _) (isZero_tensor_right (X := (f : QMod)) (isZero_zero QMod))
  | .pt, .zero, .pt, .pt, _, _, h =>
    IsZero.iso (isZero_tensor_left (Y := (h : QMod)) (isZero_zero QMod)) (isZero_zero _)
  | .pt, .zero, .zero, .pt, _, _, _ => Iso.refl _

/-- The left unitor: that of `ℚ-Mod` on `pt`, the unique isomorphism of zero objects otherwise. -/
def lUnitorHom : {a b : BQZ} → (f : HomT a b) → (compHom (idHom a) f ≅ f)
  | .pt, .pt, f => MonoidalCategory.leftUnitor (f : QMod)
  | .pt, .zero, _ => IsZero.iso (isZero_right _) (isZero_right _)
  | .zero, _, _ => IsZero.iso (isZero_left _) (isZero_left _)

/-- The right unitor: that of `ℚ-Mod` on `pt`, the unique isomorphism of zero objects otherwise. -/
def rUnitorHom : {a b : BQZ} → (f : HomT a b) → (compHom f (idHom b) ≅ f)
  | .pt, .pt, f => MonoidalCategory.rightUnitor (f : QMod)
  | .pt, .zero, _ => IsZero.iso (isZero_right _) (isZero_right _)
  | .zero, _, _ => IsZero.iso (isZero_left _) (isZero_left _)

/-- `B(ℚ-Mod)` with a zero object adjoined, as a bicategory: the axioms hold in `ℚ-Mod` on
`pt` and between zero objects otherwise. -/
instance : Bicategory BQZ where
  Hom := HomT
  id := idHom
  comp := compHom
  homCategory a b := inferInstanceAs (Category (HomT a b))
  whiskerLeft := whiskerLeftHom
  whiskerRight := whiskerRightHom
  associator := assocHom
  leftUnitor := lUnitorHom
  rightUnitor := rUnitorHom
  whiskerLeft_id := by
    intro a b c f g
    cases a <;> cases b <;> cases c
    · exact MonoidalCategory.whiskerLeft_id (f : QMod) g
    all_goals zcell
  whiskerLeft_comp := by
    intro a b c f g h i η θ
    cases a <;> cases b <;> cases c
    · exact MonoidalCategory.whiskerLeft_comp (f : QMod) η θ
    all_goals zcell
  id_whiskerLeft := by
    intro a b f g η
    cases a <;> cases b
    · exact MonoidalCategory.id_whiskerLeft (C := QMod) η
    all_goals zcell
  comp_whiskerLeft := by
    intro a b c d f g h h' η
    cases a <;> cases b <;> cases c <;> cases d
    · exact MonoidalCategory.tensor_whiskerLeft (f : QMod) g η
    all_goals zcell
  id_whiskerRight := by
    intro a b c f g
    cases a <;> cases b <;> cases c
    · exact MonoidalCategory.id_whiskerRight (f : QMod) g
    all_goals zcell
  comp_whiskerRight := by
    intro a b c f g h η θ i
    cases a <;> cases b <;> cases c
    · exact MonoidalCategory.comp_whiskerRight (C := QMod) η θ i
    all_goals zcell
  whiskerRight_id := by
    intro a b f g η
    cases a <;> cases b
    · exact MonoidalCategory.whiskerRight_id (C := QMod) η
    all_goals zcell
  whiskerRight_comp := by
    intro a b c d f f' η g h
    cases a <;> cases b <;> cases c <;> cases d
    · exact MonoidalCategory.whiskerRight_tensor (C := QMod) η g h
    all_goals zcell
  whisker_assoc := by
    intro a b c d f g g' η h
    cases a <;> cases b <;> cases c <;> cases d
    · exact MonoidalCategory.whisker_assoc (f : QMod) η h
    all_goals zcell
  whisker_exchange := by
    intro a b c f g h i η θ
    cases a <;> cases b <;> cases c
    · exact MonoidalCategory.whisker_exchange (C := QMod) η θ
    all_goals zcell
  pentagon := by
    intro a b c d e f g h i
    cases a <;> cases b <;> cases c <;> cases d <;> cases e
    · exact MonoidalCategory.pentagon (f : QMod) g h i
    all_goals zcell
  triangle := by
    intro a b c f g
    cases a <;> cases b <;> cases c
    · exact MonoidalCategory.triangle (f : QMod) g
    all_goals zcell

theorem isZero_comp_mid {a c : BQZ} (f : a ⟶ .zero) (g : .zero ⟶ c) : IsZero (f ≫ g) :=
  isZero_compHom_mid f g

theorem isZero_comp_left {a b c : BQZ} {f : a ⟶ b} (hf : IsZero f) (g : b ⟶ c) :
    IsZero (f ≫ g) :=
  isZero_compHom_left hf g

theorem isZero_comp_right {a b c : BQZ} (f : a ⟶ b) {g : b ⟶ c} (hg : IsZero g) :
    IsZero (f ≫ g) :=
  isZero_compHom_right f hg

instance (a b : BQZ) : Preadditive (a ⟶ b) := inferInstanceAs (Preadditive (HomT a b))

instance (a b : BQZ) : HasZeroObject (a ⟶ b) := inferInstanceAs (HasZeroObject (HomT a b))

instance (a b : BQZ) : HasBinaryBiproducts (a ⟶ b) :=
  inferInstanceAs (HasBinaryBiproducts (HomT a b))

instance (a b : BQZ) : HasFiniteBiproducts (a ⟶ b) :=
  inferInstanceAs (HasFiniteBiproducts (HomT a b))

/-- Every hom category of `BQZ` is graded additive, with every 2-morphism in degree `0`. -/
instance (a b : BQZ) : GradedAdditive (a ⟶ b) := trivialGradedAdditive (HomT a b)

/-- In `BQZ` a 2-morphism has degree `s` iff `s = 0` or it is `0`. -/
theorem mem_homDeg_bqz {a b : BQZ} {f g : a ⟶ b} {η : f ⟶ g} {s : ℤ} :
    η ∈ homDeg f g s ↔ s = 0 ∨ η = 0 :=
  mem_trivialHomDeg

@[simp]
theorem whiskerLeft_zero' {a b c : BQZ} (f : a ⟶ b) {g h : b ⟶ c} : f ◁ (0 : g ⟶ h) = 0 := by
  cases a <;> cases b <;> cases c
  · exact MonoidalPreadditive.whiskerLeft_zero (C := QMod)
  all_goals zcell

@[simp]
theorem zero_whiskerRight' {a b c : BQZ} {f g : a ⟶ b} (h : b ⟶ c) : (0 : f ⟶ g) ▷ h = 0 := by
  cases a <;> cases b <;> cases c
  · exact MonoidalPreadditive.zero_whiskerRight (C := QMod)
  all_goals zcell

@[simp] theorem comp_zero' {a b : BQZ} {X Y Z : a ⟶ b} (f : X ⟶ Y) : f ≫ (0 : Y ⟶ Z) = 0 :=
  Limits.comp_zero

@[simp] theorem zero_comp' {a b : BQZ} {X Y Z : a ⟶ b} (g : Y ⟶ Z) : (0 : X ⟶ Y) ≫ g = 0 :=
  Limits.zero_comp

/-- `BQZ` is a graded additive 2-category: whiskering is additive and, like the coherence
2-cells, preserves the (trivial) degrees. -/
instance : IsGradedAdditive BQZ where
  homBiproducts _ _ := inferInstance
  whiskerLeft_add := by
    intro a b c f g h η θ
    cases a <;> cases b <;> cases c
    · exact MonoidalPreadditive.whiskerLeft_add (C := QMod) η θ
    all_goals zcell
  add_whiskerRight := by
    intro a b c f g η θ h
    cases a <;> cases b <;> cases c
    · exact MonoidalPreadditive.add_whiskerRight (C := QMod) η θ
    all_goals zcell
  whiskerLeft_mem := by
    intro a b c f g h η s hη
    rw [mem_homDeg_bqz] at hη ⊢
    rcases hη with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (whiskerLeft_zero' f)
  whiskerRight_mem := by
    intro a b c f g η h s hη
    rw [mem_homDeg_bqz] at hη ⊢
    rcases hη with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (zero_whiskerRight' h)
  associator_mem _ _ _ := mem_homDeg_bqz.2 (Or.inl rfl)
  leftUnitor_mem _ := mem_homDeg_bqz.2 (Or.inl rfl)
  rightUnitor_mem _ := mem_homDeg_bqz.2 (Or.inl rfl)

/-- Zero 2-morphisms are sent to zero by the mate correspondence of two adjunctions. -/
theorem conjugateEquiv_zero {a b : BQZ} {l₁ l₂ : a ⟶ b} {r₁ r₂ : b ⟶ a}
    (adj₁ : Bicategory.Adjunction l₁ r₁) (adj₂ : Bicategory.Adjunction l₂ r₂) :
    Bicategory.conjugateEquiv adj₁ adj₂ 0 = 0 := by
  rw [Bicategory.conjugateEquiv_apply']
  simp

/-- Zero 2-morphisms are sent to zero by the inverse mate correspondence. -/
theorem conjugateEquiv_symm_zero {a b : BQZ} {l₁ l₂ : a ⟶ b} {r₁ r₂ : b ⟶ a}
    (adj₁ : Bicategory.Adjunction l₁ r₁) (adj₂ : Bicategory.Adjunction l₂ r₂) :
    (Bicategory.conjugateEquiv adj₁ adj₂).symm 0 = 0 := by
  rw [Bicategory.conjugateEquiv_symm_apply']
  simp

/-- The weight `n` sits at `pt` for `n = ±1` and at the zero object otherwise (eq. (7.1) at
`N = 1`: `n ↦ H_k` for `n = 2k - 1`, `0` otherwise). -/
def obj (n : ℤ) : BQZ := if n = 1 ∨ n = -1 then .pt else .zero

theorem obj_eq_pt_iff {n : ℤ} : obj n = .pt ↔ n = 1 ∨ n = -1 := by
  unfold obj; split_ifs with h <;> simp [h]

theorem obj_eq_zero_iff {n : ℤ} : obj n = .zero ↔ ¬ (n = 1 ∨ n = -1) := by
  unfold obj; split_ifs with h <;> simp [h]

@[simp] theorem obj_neg_one : obj (-1) = .pt := by decide
@[simp] theorem obj_one : obj 1 = .pt := by decide
@[simp] theorem obj_neg_three : obj (-3) = .zero := by decide
@[simp] theorem obj_three : obj 3 = .zero := by decide
@[simp] theorem obj_five : obj 5 = .zero := by decide
@[simp] theorem obj_seven : obj 7 = .zero := by decide

/-- The four shapes of the pair `(obj n, obj (n + 2))`: `(pt, pt)` at `n = -1`, `(pt, zero)` at
`n = 1`, `(zero, pt)` at `n = -3`, `(zero, zero)` otherwise. -/
theorem weight_cases (n : ℤ) :
    n = -1 ∨ n = 1 ∨ n = -3 ∨ (obj n = .zero ∧ obj (n + 2) = .zero) := by
  by_cases h1 : n = -1
  · exact Or.inl h1
  by_cases h2 : n = 1
  · exact Or.inr (Or.inl h2)
  by_cases h3 : n = -3
  · exact Or.inr (Or.inr (Or.inl h3))
  refine Or.inr (Or.inr (Or.inr ⟨obj_eq_zero_iff.2 ?_, obj_eq_zero_iff.2 ?_⟩)) <;> omega

theorem isZero_of_left {n : ℤ} (h : obj n = .zero) {b : BQZ} (X : obj n ⟶ b) : IsZero X := by
  revert X; rw [h]; exact fun X => isZero_left X

theorem isZero_of_right {n : ℤ} (h : obj n = .zero) {a : BQZ} (X : a ⟶ obj n) : IsZero X := by
  revert X; rw [h]; exact fun X => isZero_right X

/-- Two parallel 2-morphisms between weights one of which is the zero object are equal. -/
theorem ext_of_left_or_right {n k : ℤ} (h : obj n = .zero ∨ obj k = .zero)
    {X Y : obj n ⟶ obj k} (f g : X ⟶ Y) : f = g := by
  rcases h with h | h
  · exact (isZero_of_left h X).eq_of_src f g
  · exact (isZero_of_right h X).eq_of_src f g

/-- The generating 1-morphism from `a` to `b`: the identity bimodule `H_{0,1} = ℚ` on `(pt, pt)`
(the identity 1-morphism of `pt`), the zero 1-morphism otherwise. -/
def gen1 : (a b : BQZ) → (a ⟶ b)
  | .pt, .pt => 𝟙 BQZ.pt
  | _, _ => 0

/-- The cup `1 ⇒ gen1 a b ≫ gen1 b a`: the inverse right unitor of `𝟙 pt` (the coevaluation of
the one-dimensional bimodule) on `(pt, pt)`, `0` otherwise. -/
def cup : (a b : BQZ) → (𝟙 a ⟶ gen1 a b ≫ gen1 b a)
  | .pt, .pt => (Bicategory.rightUnitor (𝟙 BQZ.pt)).inv
  | _, _ => 0

/-- The cap `gen1 a b ≫ gen1 b a ⇒ 1`: the right unitor of `𝟙 pt` (the evaluation) on
`(pt, pt)`, `0` otherwise. -/
def cap : (a b : BQZ) → (gen1 a b ≫ gen1 b a ⟶ 𝟙 a)
  | .pt, .pt => (Bicategory.rightUnitor (𝟙 BQZ.pt)).hom
  | _, _ => 0

@[simp] theorem gen1_pt_pt : gen1 .pt .pt = 𝟙 BQZ.pt := rfl
@[simp] theorem gen1_pt_zero : gen1 .pt .zero = 0 := rfl
@[simp] theorem gen1_zero_pt : gen1 .zero .pt = 0 := rfl
@[simp] theorem gen1_zero_zero : gen1 .zero .zero = 0 := rfl
@[simp] theorem cup_pt_pt : cup .pt .pt = (Bicategory.rightUnitor (𝟙 BQZ.pt)).inv := rfl
@[simp] theorem cup_pt_zero : cup .pt .zero = 0 := rfl
@[simp] theorem cup_zero_pt : cup .zero .pt = 0 := rfl
@[simp] theorem cup_zero_zero : cup .zero .zero = 0 := rfl
@[simp] theorem cap_pt_pt : cap .pt .pt = (Bicategory.rightUnitor (𝟙 BQZ.pt)).hom := rfl
@[simp] theorem cap_pt_zero : cap .pt .zero = 0 := rfl
@[simp] theorem cap_zero_pt : cap .zero .pt = 0 := rfl
@[simp] theorem cap_zero_zero : cap .zero .zero = 0 := rfl

/-- `gen1 a b ⊣ gen1 b a` with unit `cup a b` and counit `cap b a`: the identity adjunction on
`(pt, pt)`, an adjunction of zero 1-morphisms otherwise. -/
def adjGen : (a b : BQZ) → Bicategory.Adjunction (gen1 a b) (gen1 b a)
  | .pt, .pt => Bicategory.Adjunction.id BQZ.pt
  | .pt, .zero =>
    { unit := 0
      counit := 0
      left_triangle := (isZero_right _).eq_of_src _ _
      right_triangle := (isZero_left _).eq_of_src _ _ }
  | .zero, _ =>
    { unit := 0
      counit := 0
      left_triangle := (isZero_left _).eq_of_src _ _
      right_triangle := (isZero_right _).eq_of_src _ _ }

theorem adjGen_unit (a b : BQZ) : (adjGen a b).unit = cup a b := by
  cases a <;> cases b <;> rfl

theorem adjGen_counit (a b : BQZ) : (adjGen a b).counit = cap b a := by
  cases a <;> cases b <;> rfl

/-- Lauda's `Γ_1` on the generators of `U*` (§7.1, eq. (7.1)-(7.4) at `N = 1`): weights `±1` at
`pt`, `E1_{-1} = F1_{1} = H_{0,1} = ℚ` the identity 1-morphism of `pt`, every other `E`, `F`
zero; dots (the Chern class of `Gr(0, 1) = pt`) and crossings (on `E² = 0`) zero; cups and caps
the unitors of `𝟙 pt` at `n = -1` and `0` elsewhere. -/
abbrev gammaOneGen : Generators BQZ where
  obj := obj
  E n := gen1 (obj n) (obj (n + 2))
  F n := gen1 (obj (n + 2)) (obj n)
  dot _ := 0
  dotF _ := 0
  cross _ := 0
  crossF _ := 0
  cupEF n := cup (obj n) (obj (n + 2))
  capFE n := cap (obj (n + 2)) (obj n)
  cupFE n := cup (obj (n + 2)) (obj n)
  capEF n := cap (obj n) (obj (n + 2))

@[simp] theorem gammaOneGen_obj (n : ℤ) : gammaOneGen.obj n = obj n := rfl
@[simp] theorem gammaOneGen_E (n : ℤ) : gammaOneGen.E n = gen1 (obj n) (obj (n + 2)) := rfl
@[simp] theorem gammaOneGen_F (n : ℤ) : gammaOneGen.F n = gen1 (obj (n + 2)) (obj n) := rfl
@[simp] theorem gammaOneGen_dot (n : ℤ) : gammaOneGen.dot n = 0 := rfl
@[simp] theorem gammaOneGen_dotF (n : ℤ) : gammaOneGen.dotF n = 0 := rfl
@[simp] theorem gammaOneGen_cross (n : ℤ) : gammaOneGen.cross n = 0 := rfl
@[simp] theorem gammaOneGen_crossF (n : ℤ) : gammaOneGen.crossF n = 0 := rfl
@[simp] theorem gammaOneGen_cupEF (n : ℤ) : gammaOneGen.cupEF n = cup (obj n) (obj (n + 2)) := rfl
@[simp] theorem gammaOneGen_capFE (n : ℤ) : gammaOneGen.capFE n = cap (obj (n + 2)) (obj n) := rfl
@[simp] theorem gammaOneGen_cupFE (n : ℤ) : gammaOneGen.cupFE n = cup (obj (n + 2)) (obj n) := rfl
@[simp] theorem gammaOneGen_capEF (n : ℤ) : gammaOneGen.capEF n = cap (obj n) (obj (n + 2)) := rfl

theorem dots_zero (n : ℤ) : gammaOneGen.dots n 0 = 𝟙 _ := rfl

/-- A dotted strand is `0`: the dot is `0`. -/
theorem dots_succ (n : ℤ) (k : ℕ) : gammaOneGen.dots n (k + 1) = 0 := comp_zero' _

theorem ccwBubble_succ (n : ℤ) (k : ℕ) : gammaOneGen.ccwBubble n (k + 1) = 0 := by
  unfold Generators.ccwBubble
  rw [dots_succ, zero_whiskerRight', zero_comp']
  exact comp_zero' _

theorem cwBubble_succ (n : ℤ) (k : ℕ) : gammaOneGen.cwBubble n (k + 1) = 0 := by
  unfold Generators.cwBubble
  rw [dots_succ, whiskerLeft_zero', zero_comp']
  exact comp_zero' _

/-- The fake bubble `M_{-3}` with `n - 1 = -2` dots is `1` (Sanity: `cwBubbleExt_fake_zero_one`). -/
theorem cwBubbleExt_neg_three_neg_two : gammaOneGen.cwBubbleExt (-3) (-2) = 𝟙 _ :=
  (gammaOneGen.cwBubbleExt_fake_zero_one (-3) le_rfl).1

/-- The fake bubble `M_{-3}` with `-1` dots is `-Q_1 = 0`: `Q_1` carries a dot. -/
theorem cwBubbleExt_neg_three_neg_one : gammaOneGen.cwBubbleExt (-3) (-3 + 2) = 0 := by
  rw [(gammaOneGen.cwBubbleExt_fake_zero_one (-3) le_rfl).2,
    show (-(-3 + 2) : ℤ).toNat = 0 + 1 by decide, ccwBubble_succ]
  exact neg_zero

/-- The fake bubble `Q_{-1}` with `-n - 1 = -2` dots is `1` (Sanity:
`ccwBubbleExt_fake_zero_one`). -/
theorem ccwBubbleExt_neg_one_neg_two : gammaOneGen.ccwBubbleExt (-1) (-2) = 𝟙 _ :=
  (gammaOneGen.ccwBubbleExt_fake_zero_one (-1) le_rfl).1

/-- The fake bubble `Q_{-1}` with `-1` dots is `-M_1 = 0`: `M_1` carries a dot. -/
theorem ccwBubbleExt_neg_one_neg_one : gammaOneGen.ccwBubbleExt (-1) (-(-1 + 2)) = 0 := by
  rw [(gammaOneGen.ccwBubbleExt_fake_zero_one (-1) le_rfl).2,
    show ((-1 : ℤ) + 2).toNat = 0 + 1 by decide, cwBubble_succ]
  exact neg_zero

/-- Every curl vanishes: it contains the crossing, which is `0`. -/
theorem curlRight_eq_zero (m : ℤ) : gammaOneGen.curlRight m = 0 := by
  unfold Generators.curlRight
  rw [gammaOneGen_cross, whiskerLeft_zero', zero_comp', comp_zero', comp_zero']
  exact comp_zero' _

theorem curlLeft_eq_zero (m : ℤ) : gammaOneGen.curlLeft m = 0 := by
  unfold Generators.curlLeft
  rw [gammaOneGen_cross, zero_whiskerRight', zero_comp', comp_zero', comp_zero']
  exact comp_zero' _

/-- Every sideways crossing vanishes: it contains the crossing, which is `0`. -/
theorem crossEF_eq_zero (m : ℤ) : gammaOneGen.crossEF m = 0 := by
  unfold Generators.crossEF
  rw [gammaOneGen_cross, zero_whiskerRight', whiskerLeft_zero', zero_comp', comp_zero',
    comp_zero', comp_zero']
  exact comp_zero' _

theorem crossFE_eq_zero (m : ℤ) : gammaOneGen.crossFE m = 0 := by
  unfold Generators.crossFE
  rw [gammaOneGen_cross, zero_whiskerRight', whiskerLeft_zero', zero_comp', comp_zero',
    comp_zero', comp_zero']
  exact comp_zero' _

/-- Positivity of bubbles: a bubble with a dot is `0`; the undotted bubbles live in regions
where the bound is vacuous (`n = -1`), vanish through the zero weight, or sit in zero hom
categories. -/
theorem gammaOneGen_positivity : gammaOneGen.Positivity := by
  refine ⟨fun n m hm => ?_, fun n m hm => ?_⟩
  · cases m with
    | succ k => exact cwBubble_succ n k
    | zero =>
      rcases weight_cases n with rfl | rfl | rfl | ⟨h1, h2⟩
      · exact absurd hm (by norm_num)
      · exact ext_of_left_or_right (n := 1 + 2) (k := 1 + 2) (Or.inl (by decide)) _ _
      · exact zero_comp' _
      · exact ext_of_left_or_right (Or.inl h2) _ _
  · cases m with
    | succ k => exact ccwBubble_succ n k
    | zero =>
      rcases weight_cases n with rfl | rfl | rfl | ⟨h1, h2⟩
      · exact absurd hm (by norm_num)
      · exact zero_comp' _
      · exact ext_of_left_or_right (n := -3) (k := -3) (Or.inl (by decide)) _ _
      · exact ext_of_left_or_right (Or.inl h1) _ _

/-- The degree-`0` bubbles are the identity: at `n = ±1` they are `ρ⁻¹ ≫ ρ = 1` on `𝟙 pt` (the
bubble of the one-dimensional bimodule is its dimension `1`); elsewhere the weight is zero. -/
theorem gammaOneGen_degreeZeroBubble :
    (∀ m : ℤ, -1 ≤ m → gammaOneGen.cwBubble m (m + 1).toNat = 𝟙 _) ∧
      ∀ n : ℤ, n ≤ -1 → gammaOneGen.ccwBubble n (-n - 1).toNat = 𝟙 _ := by
  refine ⟨fun m hm => ?_, fun n hn => ?_⟩
  · rcases weight_cases m with rfl | rfl | rfl | ⟨h1, h2⟩
    · show (Bicategory.rightUnitor (𝟙 BQZ.pt)).inv ≫
          Bicategory.whiskerLeft (𝟙 BQZ.pt) (𝟙 (𝟙 BQZ.pt)) ≫
            (Bicategory.rightUnitor (𝟙 BQZ.pt)).hom = 𝟙 (𝟙 BQZ.pt)
      rw [Bicategory.whiskerLeft_id, Category.id_comp, Iso.inv_hom_id]
    · exact ext_of_left_or_right (n := 1 + 2) (k := 1 + 2) (Or.inl (by decide)) _ _
    · exact absurd hm (by norm_num)
    · exact ext_of_left_or_right (Or.inl h2) _ _
  · rcases weight_cases n with rfl | rfl | rfl | ⟨h1, h2⟩
    · show (Bicategory.rightUnitor (𝟙 BQZ.pt)).inv ≫
          Bicategory.whiskerRight (𝟙 (𝟙 BQZ.pt)) (𝟙 BQZ.pt) ≫
            (Bicategory.rightUnitor (𝟙 BQZ.pt)).hom = 𝟙 (𝟙 BQZ.pt)
      rw [Bicategory.id_whiskerRight, Category.id_comp, Iso.inv_hom_id]
    · exact absurd hn (by norm_num)
    · exact ext_of_left_or_right (n := -3) (k := -3) (Or.inl (by decide)) _ _
    · exact ext_of_left_or_right (Or.inl h1) _ _

/-- The nilHecke relations hold because `E² 1_n` always lands in a zero hom category. -/
theorem gammaOneGen_nilHecke : gammaOneGen.NilHecke := by
  intro n
  have h4 : obj n = .zero ∨ obj (n + 2 + 2) = .zero := by
    rcases weight_cases n with rfl | rfl | rfl | ⟨h1, _⟩
    · exact Or.inr (by decide)
    · exact Or.inr (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl h1
  have h6 : obj n = .zero ∨ obj (n + 2 + 2 + 2) = .zero := by
    rcases weight_cases n with rfl | rfl | rfl | ⟨h1, _⟩
    · exact Or.inr (by decide)
    · exact Or.inr (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl h1
  exact ⟨ext_of_left_or_right h4 _ _, ext_of_left_or_right h4 _ _, ext_of_left_or_right h4 _ _,
    ext_of_left_or_right h6 _ _⟩

/-- Reduction to bubbles (5.16)-(5.17): both curls are `0`; every summand on the right carries a
dot or the vanishing fake bubble `M_{-3,-1}` resp. `Q_{-1,-1}`. -/
theorem gammaOneGen_reductionToBubbles : gammaOneGen.ReductionToBubbles := by
  intro m
  refine ⟨?_, ?_⟩
  · rcases weight_cases m with rfl | rfl | rfl | ⟨h1, h2⟩
    · exact ext_of_left_or_right (n := -1 + 2) (k := -1 + 2 + 2) (Or.inr (by decide)) _ _
    · exact ext_of_left_or_right (n := 1 + 2) (k := 1 + 2 + 2) (Or.inl (by decide)) _ _
    · refine (curlRight_eq_zero (-3)).trans
        (neg_eq_zero.mpr (Finset.sum_eq_zero fun ℓ hℓ => ?_)).symm
      rw [Finset.mem_Icc] at hℓ
      obtain rfl | rfl : ℓ = 0 ∨ ℓ = 1 := by omega
      · rw [show (-(-3 + 2) - 0 : ℤ).toNat = 0 + 1 by decide, dots_succ]
        exact zero_comp' _
      · rw [show (-3 + 2 - 1 + 1 : ℤ) = -3 + 2 by decide, cwBubbleExt_neg_three_neg_one,
          zero_whiskerRight', zero_comp', comp_zero']
        exact comp_zero' _
    · exact ext_of_left_or_right (Or.inl h2) _ _
  · rcases weight_cases m with rfl | rfl | rfl | ⟨h1, h2⟩
    · refine (curlLeft_eq_zero (-1)).trans (Finset.sum_eq_zero fun j hj => ?_).symm
      rw [Finset.mem_Icc] at hj
      obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · rw [show (-1 + 2 - 0 : ℤ).toNat = 0 + 1 by decide, dots_succ, comp_zero', comp_zero']
        exact comp_zero' _
      · rw [show (-(-1 + 2) - 1 + 1 : ℤ) = -(-1 + 2) by decide, ccwBubbleExt_neg_one_neg_one,
          whiskerLeft_zero', zero_comp']
        exact comp_zero' _
    · exact ext_of_left_or_right (n := 1) (k := 1 + 2) (Or.inr (by decide)) _ _
    · exact ext_of_left_or_right (n := -3) (k := -3 + 2) (Or.inl (by decide)) _ _
    · exact ext_of_left_or_right (Or.inl h1) _ _

/-- Identity decomposition (5.18)-(5.19): the double sideways crossing is `0` and the single
summand at `n = ±1` is `cap ≫ 1 ≫ cup = ρ ≫ ρ⁻¹ = 1`; the other regions are zero. -/
theorem gammaOneGen_identityDecomposition : gammaOneGen.IdentityDecomposition := by
  intro m
  refine ⟨?_, ?_⟩
  · rcases weight_cases m with rfl | rfl | rfl | ⟨h1, h2⟩
    · have h0 : -(gammaOneGen.crossEF (-1) ≫ gammaOneGen.crossFE (-1)) = 0 := by
        rw [crossEF_eq_zero, zero_comp']
        exact neg_zero
      rw [h0, show Finset.Icc (0 : ℤ) (-1 + 2 - 1) = {0} by norm_num, Finset.sum_singleton,
        Finset.Icc_self, Finset.sum_singleton,
        show gammaOneGen.ccwBubbleExt (-1) (-(-1 + 2) - 1 + 0) = 𝟙 _ from
          ccwBubbleExt_neg_one_neg_two]
      refine ((zero_add _).trans ?_).symm
      show Bicategory.whiskerLeft (𝟙 BQZ.pt) (𝟙 (𝟙 BQZ.pt)) ≫
          (Bicategory.rightUnitor (𝟙 BQZ.pt)).hom ≫ 𝟙 (𝟙 BQZ.pt) ≫
            (Bicategory.rightUnitor (𝟙 BQZ.pt)).inv ≫
              Bicategory.whiskerLeft (𝟙 BQZ.pt) (𝟙 (𝟙 BQZ.pt)) = 𝟙 (𝟙 BQZ.pt ≫ 𝟙 BQZ.pt)
      simp
    · exact ext_of_left_or_right (n := 1 + 2) (k := 1 + 2) (Or.inl (by decide)) _ _
    · exact (isZero_comp_left (isZero_of_right (n := -3) (by decide) (gammaOneGen.F (-3)))
        _).eq_of_src _ _
    · exact ext_of_left_or_right (Or.inl h2) _ _
  · rcases weight_cases m with rfl | rfl | rfl | ⟨h1, h2⟩
    · exact (isZero_comp_left (isZero_of_right (n := -1 + 2 + 2) (by decide)
        (gammaOneGen.E (-1 + 2))) _).eq_of_src _ _
    · exact ext_of_left_or_right (n := 1 + 2) (k := 1 + 2) (Or.inl (by decide)) _ _
    · have h0 : -(gammaOneGen.crossFE (-3) ≫ gammaOneGen.crossEF (-3)) = 0 := by
        rw [crossFE_eq_zero, zero_comp']
        exact neg_zero
      rw [h0, show Finset.Icc (0 : ℤ) (-(-3 + 2) - 1) = {0} by norm_num, Finset.sum_singleton,
        Finset.Icc_self, Finset.sum_singleton,
        show gammaOneGen.cwBubbleExt (-3) (-3 + 2 - 1 + 0) = 𝟙 _ from
          cwBubbleExt_neg_three_neg_two]
      refine ((zero_add _).trans ?_).symm
      show Bicategory.whiskerRight (𝟙 (𝟙 BQZ.pt)) (𝟙 BQZ.pt) ≫
          (Bicategory.rightUnitor (𝟙 BQZ.pt)).hom ≫ 𝟙 (𝟙 BQZ.pt) ≫
            (Bicategory.rightUnitor (𝟙 BQZ.pt)).inv ≫
              Bicategory.whiskerRight (𝟙 (𝟙 BQZ.pt)) (𝟙 BQZ.pt) = 𝟙 (𝟙 BQZ.pt ≫ 𝟙 BQZ.pt)
      simp
    · exact ext_of_left_or_right (Or.inl h2) _ _

/-- `Γ_1` has Lauda's degrees: every generator is `0` except the cups and caps at `n = -1`,
which sit in degree `n + 1 = 1 - (n + 2) = 0`. -/
theorem gammaOneGen_hasDegrees : gammaOneGen.HasDegrees where
  dot_mem _ := mem_homDeg_bqz.2 (Or.inr rfl)
  dotF_mem _ := mem_homDeg_bqz.2 (Or.inr rfl)
  cross_mem _ := mem_homDeg_bqz.2 (Or.inr rfl)
  crossF_mem _ := mem_homDeg_bqz.2 (Or.inr rfl)
  cupEF_mem n := by
    rw [mem_homDeg_bqz]
    rcases weight_cases n with rfl | rfl | rfl | ⟨h1, h2⟩
    · exact Or.inl (by norm_num)
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inr ((isZero_of_left h1 _).eq_of_src _ _)
  capEF_mem n := by
    rw [mem_homDeg_bqz]
    rcases weight_cases n with rfl | rfl | rfl | ⟨h1, h2⟩
    · exact Or.inl (by norm_num)
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inr ((isZero_of_left h1 _).eq_of_src _ _)
  cupFE_mem n := by
    rw [mem_homDeg_bqz]
    rcases weight_cases n with rfl | rfl | rfl | ⟨h1, h2⟩
    · exact Or.inl (by norm_num)
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inr ((isZero_of_left h2 _).eq_of_src _ _)
  capFE_mem n := by
    rw [mem_homDeg_bqz]
    rcases weight_cases n with rfl | rfl | rfl | ⟨h1, h2⟩
    · exact Or.inl (by norm_num)
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inr ((isZero_of_left h2 _).eq_of_src _ _)

/-- Biadjointness: `adjGen` with the cups and caps as units and counits. -/
theorem gammaOneGen_biadjoint : gammaOneGen.Biadjoint := fun n =>
  ⟨⟨adjGen (obj n) (obj (n + 2)), adjGen_unit _ _, adjGen_counit _ _⟩,
    ⟨adjGen (obj (n + 2)) (obj n), adjGen_unit _ _, adjGen_counit _ _⟩⟩

/-- Cyclicity of the dot: both mates of `0` are `0`. -/
theorem gammaOneGen_isDotCyclic : gammaOneGen.IsDotCyclic :=
  ⟨gammaOneGen_biadjoint, fun _ => ⟨conjugateEquiv_zero _ _, conjugateEquiv_symm_zero _ _⟩⟩

/-- Cyclicity of the crossing: both mates of `0` are `0`. -/
theorem gammaOneGen_isCrossCyclic : gammaOneGen.IsCrossCyclic :=
  ⟨gammaOneGen_biadjoint, fun _ => ⟨conjugateEquiv_zero _ _, conjugateEquiv_symm_zero _ _⟩⟩

/-- Lauda's 2-representation `Γ_1` of `U*` (§5.3 Summary, p. 33; §7.1, eq. (7.1)-(7.4), p. 54,
at `N = 1`) in `BQZ`: the weights `±1` carry `ℚ-Mod`, `E1_{-1} = F1_1 = ℚ` is the identity
1-morphism of `pt`, all other generators are `0`, the degree-`0` bubbles are `1`. -/
def gammaOne : UStarRepresentation BQZ where
  gen := gammaOneGen
  hasDegrees := gammaOneGen_hasDegrees
  dotCyclic := gammaOneGen_isDotCyclic
  crossCyclic := gammaOneGen_isCrossCyclic
  positivity := gammaOneGen_positivity
  degreeZeroBubble := gammaOneGen_degreeZeroBubble
  nilHecke := gammaOneGen_nilHecke
  reductionToBubbles := gammaOneGen_reductionToBubbles
  identityDecomposition := gammaOneGen_identityDecomposition

/-- Nondegeneracy certificate: `E1_{-1}` is the identity 1-morphism of `pt`, i.e. `ℚ`. -/
theorem gammaOne_E_neg_one : gammaOne.gen.E (-1) = 𝟙 BQZ.pt := rfl

/-- Nondegeneracy certificate: `E1_{-1}` is not a zero 1-morphism (`ℚ` is nontrivial). -/
theorem gammaOne_E_neg_one_ne_zero : ¬ IsZero (gammaOne.gen.E (-1)) := by
  rw [gammaOne_E_neg_one]
  exact fun h => not_subsingleton ℚ (ModuleCat.subsingleton_of_isZero h)

/-- The weights `1` and `-1` sit at `pt`, the weight `3` at the zero object. -/
theorem gammaOne_obj : gammaOne.gen.obj 1 = BQZ.pt ∧ gammaOne.gen.obj (-1) = BQZ.pt ∧
    gammaOne.gen.obj 3 = BQZ.zero :=
  ⟨rfl, rfl, rfl⟩

/-- The zero 2-representation on the generators: every weight at the zero object, every
generator `0`. Degenerate. -/
def zeroGen : Generators BQZ where
  obj _ := .zero
  E _ := 0
  F _ := 0
  dot _ := 0
  dotF _ := 0
  cross _ := 0
  crossF _ := 0
  cupEF _ := 0
  capFE _ := 0
  cupFE _ := 0
  capEF _ := 0

/-- Any two parallel 2-morphisms of the zero hom category are equal. -/
theorem zext {X Y : (BQZ.zero ⟶ BQZ.zero)} (f g : X ⟶ Y) : f = g :=
  (isZero_left X).eq_of_src f g

/-- The adjunction `0 ⊣ 0` on the zero object. -/
def zeroAdj : Bicategory.Adjunction (0 : (BQZ.zero ⟶ BQZ.zero)) 0 where
  unit := 0
  counit := 0
  left_triangle := zext _ _
  right_triangle := zext _ _

theorem zeroGen_biadjoint : zeroGen.Biadjoint := fun _ =>
  ⟨⟨zeroAdj, rfl, rfl⟩, ⟨zeroAdj, rfl, rfl⟩⟩

/-- The zero 2-representation of `U*` on `BQZ`: every weight at the zero object. DEGENERATE — it
only records that the axioms of `U*` are jointly satisfiable. -/
def zeroRepresentation : UStarRepresentation BQZ where
  gen := zeroGen
  hasDegrees :=
    { dot_mem := fun _ => mem_homDeg_bqz.2 (Or.inr rfl)
      dotF_mem := fun _ => mem_homDeg_bqz.2 (Or.inr rfl)
      cross_mem := fun _ => mem_homDeg_bqz.2 (Or.inr rfl)
      crossF_mem := fun _ => mem_homDeg_bqz.2 (Or.inr rfl)
      cupEF_mem := fun _ => mem_homDeg_bqz.2 (Or.inr rfl)
      capEF_mem := fun _ => mem_homDeg_bqz.2 (Or.inr rfl)
      cupFE_mem := fun _ => mem_homDeg_bqz.2 (Or.inr rfl)
      capFE_mem := fun _ => mem_homDeg_bqz.2 (Or.inr rfl) }
  dotCyclic := ⟨zeroGen_biadjoint, fun _ => ⟨zext _ _, zext _ _⟩⟩
  crossCyclic := ⟨zeroGen_biadjoint, fun _ => ⟨zext _ _, zext _ _⟩⟩
  positivity := ⟨fun _ _ _ => zext _ _, fun _ _ _ => zext _ _⟩
  degreeZeroBubble := ⟨fun _ _ => zext _ _, fun _ _ => zext _ _⟩
  nilHecke := fun _ => ⟨zext _ _, zext _ _, zext _ _, zext _ _⟩
  reductionToBubbles := fun _ => ⟨zext _ _, zext _ _⟩
  identityDecomposition := fun _ => ⟨zext _ _, zext _ _⟩

end BQZ

end QT.Witnesses.RepresentationTheory.Categorification.QuantumSLTwo.Relations
