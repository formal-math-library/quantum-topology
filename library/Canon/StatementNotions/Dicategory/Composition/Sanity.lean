/-
Tests for composition in a dicategory object.
-/
import Canon.StatementNotions.Dicategory.Composition
import Canon.Lemmas.StatementNotions.Dicategory.Ordered
import Canon.Lemmas.StatementNotions.Dicategory.Weighted
import Canon.Lemmas.StatementNotions.Dicategory.Words
import Canon.FieldTheoryResults.Dicategory.Sanity
import Mathlib.GroupTheory.Perm.Basic

/-!
# Tests for composition in a dicategory object

Over a braided monoidal category, composition is the tensor product of objects and of morphisms, and
composites are compared by the braiding of the two inner factors. Among weighted arrows, weights and
labels add. The elements of an ordered monoid are multiplied, and for permutations the order of the
two factors matters. Among words, the left one comes first; the other order gives an isomorphic
composite. Composition with an identity 2-morphism is the whisker.
-/

noncomputable section

namespace StatementNotions.CompositionSanity

open CategoryTheory Bicategory MonoidalCategory FieldTheoryResults HomBicategory
open scoped CategoryTheory.Prod

/-! ### Braided monoidal categories -/

section Braided

open FieldTheoryResults.Dicategory.Sanity

variable (M : Type) [Category.{0} M] [MonoidalCategory M] [BraidedCategory M]

/-- The only 0-cell. -/
abbrev point : (braidedDicategory M).C₀.carrier := (⟨⟨⟩⟩ : Discrete PUnit)

/-- The only 1-morphism. -/
def loop : HomBicategory (braidedDicategory M) (point M) (point M) :=
  ⟨(⟨⟨⟩⟩ : Discrete PUnit), rfl, rfl⟩

/-- Composition of morphisms from the point to itself. -/
abbrev tensor := composition (braidedDicategory M) (point M) (point M) (point M)

variable {M}

/-- An object as a 2-morphism. -/
def ofObj (h : M) : loop M ⟶ loop M := ⟨h, rfl, rfl⟩

/-- A morphism as a 3-morphism. -/
def ofHom {h k : M} (f : h ⟶ k) : ofObj h ⟶ ofObj k :=
  ⟨f, BraidedDicategory.isEqToHom_point _, BraidedDicategory.isEqToHom_point _⟩

/-- **The composite of two objects is their tensor product.** -/
theorem map_ofObj (h k : M) : (tensor M).map (ofObj h ×ₘ ofObj k) = ofObj (h ⊗ k) := rfl

/-- **The composite of two morphisms is their tensor product.** -/
theorem map₂_ofHom {h h' k k' : M} (f : h ⟶ h') (g : k ⟶ k') :
    (tensor M).map₂ (f := ofObj h ×ₘ ofObj k) (g := ofObj h' ×ₘ ofObj k') (ofHom f ×ₘ ofHom g) =
      ofHom (f ⊗ₘ g) :=
  Subtype.ext (show (f ⊗ₘ 𝟙 k) ≫ (𝟙 h' ⊗ₘ g) = f ⊗ₘ g by
    rw [tensorHom_id, id_tensorHom, tensorHom_def])

/-- **Composites are compared by the braiding of the two inner factors.** -/
theorem mapComp_ofObj (h h' k k' : M) :
    ((tensor M).mapComp (ofObj h ×ₘ ofObj k) (ofObj h' ×ₘ ofObj k')).hom =
      ofHom (tensorμ h h' k k') := by
  refine Subtype.ext ?_
  change ((𝟙 (h ⊗ h') ≫ 𝟙 _ ≫ 𝟙 _) ⊗ₘ 𝟙 (k ⊗ k')) ≫
    (𝟙 (h ⊗ h') ⊗ₘ (𝟙 (k ⊗ k') ≫ 𝟙 _ ≫ 𝟙 _)) ≫ (𝟙 _ ≫ (α_ h h' (k ⊗ k')).hom ≫ 𝟙 _) ≫
      (𝟙 h ⊗ₘ (((𝟙 _ ≫ (α_ h' k k').inv) ≫ 𝟙 _) ≫ ((𝟙 _ ≫ (β_ h' k).hom ≫ 𝟙 _) ⊗ₘ 𝟙 k') ≫
        (𝟙 _ ≫ (α_ k h' k').hom ≫ 𝟙 _))) ≫ ((𝟙 _ ≫ (α_ h k (h' ⊗ k')).inv) ≫ 𝟙 _) =
    tensorμ h h' k k'
  simp [tensorμ]

/-- **The composite of the units is the unit.** -/
theorem mapId_loop : ((tensor M).mapId (loop M, loop M)).hom = ofHom (λ_ (𝟙_ M)).hom := by
  refine Subtype.ext ?_
  change ((𝟙 (𝟙_ M) ≫ 𝟙 _ ≫ 𝟙 _) ⊗ₘ 𝟙 (𝟙_ M)) ≫ (𝟙 _ ≫ (λ_ (𝟙_ M)).hom ≫ 𝟙 _) ≫
    (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) = (λ_ (𝟙_ M)).hom
  simp

end Braided

/-! ### Weighted arrows -/

section Weighted

open Weighted

/-- A point. -/
abbrev pt (a : Bool) : Weighted.dicategory.C₀.carrier := (⟨a⟩ : Discrete Bool)

/-- An arrow with a weight as a 1-morphism. -/
def arrow {a b : Bool} (h : a ≤ b) (n : ℕ) : HomBicategory Weighted.dicategory (pt a) (pt b) :=
  ⟨(⟨a, b, n, h⟩ : Discrete Arrow), rfl, rfl⟩

/-- **Weights add.** -/
theorem obj_arrow {a b c : Bool} (h : a ≤ b) (k : b ≤ c) (n m : ℕ) :
    (composition Weighted.dicategory (pt a) (pt b) (pt c)).obj (arrow h n, arrow k m) =
      arrow (h.trans k) (n + m) := rfl

/-- A labelled inequality of weights as a 2-morphism. -/
def labelled {a b : Bool} (h : a ≤ b) {n m : ℕ} (nm : n ≤ m) (l : ℕ) : arrow h n ⟶ arrow h m :=
  ⟨(⟨⟨a, b, n, h⟩, m, l, nm⟩ : Discrete Cell), rfl, rfl⟩

/-- **Labels add.** -/
theorem map_labelled {a b c : Bool} (h : a ≤ b) (k : b ≤ c) {n m n' m' : ℕ} (nm : n ≤ m)
    (nm' : n' ≤ m') (l l' : ℕ) :
    (composition Weighted.dicategory (pt a) (pt b) (pt c)).map
        (labelled h nm l ×ₘ labelled k nm' l') =
      labelled (h.trans k) (Nat.add_le_add nm nm') (l + l') := rfl

end Weighted

/-! ### Ordered monoids -/

section Ordered

open Ordered

/-- The only 0-cell. -/
abbrev only (M : Type) [Monoid M] [Preorder M] [MulLeftMono M] [MulRightMono M] :
    ZeroCell (Ordered.dicategory M) := (⟨⟨⟩⟩ : Discrete PUnit)

/-- **The composite of two elements is their product**, the left one first. -/
theorem obj_ofElement (M : Type) [Monoid M] [Preorder M] [MulLeftMono M] [MulRightMono M]
    (x y : M) : (composition (Ordered.dicategory M) (only M) (only M) (only M)).obj
      (ofElement _ _ x, ofElement _ _ y) = ofElement _ _ (x * y) := rfl

/-- **The order of the two factors matters.**  Two exchanges of neighbours among three points have
composites without any 2-morphism from the one to the other. -/
theorem exists_isEmpty_hom : ∃ (C : Dicategory ConcreteTwoCategory.cat.{0, 0}) (a : ZeroCell C)
    (D F : HomBicategory C a a),
    IsEmpty ((composition C a a a).obj (D, F) ⟶ (composition C a a a).obj (F, D)) := by
  let _ : Preorder (Equiv.Perm (Fin 3)) :=
    { le := (· = ·), le_refl := fun _ => rfl, le_trans := fun _ _ _ => Eq.trans }
  have : MulLeftMono (Equiv.Perm (Fin 3)) := ⟨fun a _ _ h => congrArg (a * ·) h⟩
  have : MulRightMono (Equiv.Perm (Fin 3)) := ⟨fun a _ _ h => congrArg (· * a) h⟩
  exact ⟨Ordered.dicategory (Equiv.Perm (Fin 3)), only _, ofElement _ _ (Equiv.swap 0 1),
    ofElement _ _ (Equiv.swap 1 2), ⟨fun h => absurd (le_of_hom h)
      (show ¬ Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 = Equiv.swap 1 2 * Equiv.swap 0 1 by
        decide)⟩⟩

end Ordered

/-! ### Words -/

section Words

open Words

/-- The only 0-cell. -/
abbrev base : Words.dicategory.C₀.carrier := (⟨⟨⟩⟩ : Discrete PUnit)

/-- The only 1-morphism. -/
def blank : HomBicategory Words.dicategory base base := ⟨(⟨⟨⟩⟩ : Discrete PUnit), rfl, rfl⟩

/-- A word as a 2-morphism. -/
def ofWord (w : List Bool) : blank ⟶ blank := ⟨(⟨w⟩ : Word), rfl, rfl⟩

/-- **Of two words side by side the left one comes first.** -/
theorem map_ofWord (v w : List Bool) :
    (composition Words.dicategory base base base).map (ofWord v ×ₘ ofWord w) = ofWord (v ++ w) :=
  rfl

end Words

/-! ### Whiskers -/

/-- **Composition with an identity 2-morphism on the right is the whisker**, of 3-morphisms too. -/
theorem exists_map_id_right_iso {K : ConcreteTwoCategory} (C : Dicategory K) {a b c : ZeroCell C}
    (D D' : HomBicategory C a b) (F : HomBicategory C b c) :
    ∃ e : ∀ h : D ⟶ D', (composition C a b c).map (h ×ₘ 𝟙 F) ≅ whiskerR h F,
      ∀ (h k : D ⟶ D') (f : h ⟶ k), (composition C a b c).map₂ (f := h ×ₘ 𝟙 F) (g := k ×ₘ 𝟙 F)
        (f ×ₘ 𝟙 (𝟙 F)) ≫ (e k).hom = (e h).hom ≫ whiskerRMap f F := by
  refine ⟨fun h => whiskerLeftIso (whiskerR h F) (expandL D' F) ≪≫ Bicategory.rightUnitor _,
    fun h k f => ?_⟩
  change (whiskerRMap f F ▷ whiskerL D' (𝟙 F) ≫ whiskerR k F ◁ whiskerLMap D' (𝟙 (𝟙 F))) ≫
    whiskerR k F ◁ (expandL D' F).hom ≫ (Bicategory.rightUnitor _).hom =
      (whiskerR h F ◁ (expandL D' F).hom ≫ (Bicategory.rightUnitor _).hom) ≫ whiskerRMap f F
  rw [whiskerLMap_id, Bicategory.whiskerLeft_id, Category.comp_id,
    ← Bicategory.whisker_exchange_assoc, Bicategory.rightUnitor_naturality, Category.assoc]

/-- **Composition with an identity 2-morphism on the left is the whisker**, of 3-morphisms too. -/
theorem exists_map_id_left_iso {K : ConcreteTwoCategory} (C : Dicategory K) {a b c : ZeroCell C}
    (D : HomBicategory C a b) (F F' : HomBicategory C b c) :
    ∃ e : ∀ k : F ⟶ F', (composition C a b c).map (𝟙 D ×ₘ k) ≅ whiskerL D k,
      ∀ (h k : F ⟶ F') (f : h ⟶ k), (composition C a b c).map₂ (f := 𝟙 D ×ₘ h) (g := 𝟙 D ×ₘ k)
        (𝟙 (𝟙 D) ×ₘ f) ≫ (e k).hom = (e h).hom ≫ whiskerLMap D f := by
  refine ⟨fun k => whiskerRightIso (expandR D F) (whiskerL D k) ≪≫ Bicategory.leftUnitor _,
    fun h k f => ?_⟩
  change (whiskerRMap (𝟙 (𝟙 D)) F ▷ whiskerL D h ≫ whiskerR (𝟙 D) F ◁ whiskerLMap D f) ≫
    (expandR D F).hom ▷ whiskerL D k ≫ (Bicategory.leftUnitor _).hom =
      ((expandR D F).hom ▷ whiskerL D h ≫ (Bicategory.leftUnitor _).hom) ≫ whiskerLMap D f
  rw [whiskerRMap_id, Bicategory.id_whiskerRight, Category.id_comp,
    Bicategory.whisker_exchange_assoc, Bicategory.leftUnitor_naturality, Category.assoc]

/-! ### The order -/

/-- **The order of the two factors is harmless**: with the right 2-morphism first, the composite is
isomorphic. -/
theorem nonempty_map_iso {K : ConcreteTwoCategory} (C : Dicategory K) {a b c : ZeroCell C}
    {D D' : HomBicategory C a b} {F F' : HomBicategory C b c} (h : D ⟶ D') (k : F ⟶ F') :
    Nonempty ((composition C a b c).map (h ×ₘ k) ≅ whiskerL D k ≫ whiskerR h F') :=
  ⟨switch h k⟩

end StatementNotions.CompositionSanity

end
