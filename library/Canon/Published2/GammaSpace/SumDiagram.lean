/-
The Γ-category and the Γ-space of a symmetric monoidal category.
-/
import Canon.HigherCat.Gamma
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Sum diagrams and the Γ-space of a symmetric monoidal category

Over the pointed set `⟨m⟩` a symmetric monoidal category `C` has sum diagrams: `m` objects together
with all their tensor products.  They form a functor from Segal's category `Γ` to categories, which
keeps the tensor product of `C` and its symmetry, and their nerves form a Γ-space.

## Main definitions

* `Published2.SumDiagram C m`: the sum diagrams in `C` over `⟨m⟩`.
* `Published2.SumDiagram.gammaCategory C`: the Γ-category of sum diagrams in `C`.
* `Published2.SumDiagram.gammaSpace C`: its nerve, the Γ-space of `C`.
-/

namespace Published2

open CategoryTheory MonoidalCategory HigherCat

universe v u

namespace SumDiagram

/-- A set of elements of the pointed set `⟨m⟩ = {0, …, m}` that does not contain the base point. -/
abbrev Index (m : ℕ) : Type := {S : Set (Fin (m + 1)) // 0 ∉ S}

namespace Index

/-- The empty set. -/
def empty {m : ℕ} : Index m := ⟨∅, Set.notMem_empty 0⟩

/-- The set `U` is the union of the disjoint sets `S` and `T`. -/
abbrev IsSum {m : ℕ} (S T U : Index m) : Prop := Disjoint S.1 T.1 ∧ S.1 ∪ T.1 = U.1

/-- The preimage of a set under a map of pointed sets. -/
def pre {m k : SegalGamma} (f : m ⟶ k) (S : Index k) : Index m :=
  ⟨f.hom.toFun ⁻¹' S.1, fun h => S.2 ((congrArg S.1 f.hom.map_point).mp h)⟩

/-- Preimages respect unions of disjoint sets. -/
theorem IsSum.pre {m k : SegalGamma} (f : m ⟶ k) {S T U : Index k} (h : S.IsSum T U) :
    (S.pre f).IsSum (T.pre f) (U.pre f) :=
  ⟨h.1.preimage _, congrArg (f.hom.toFun ⁻¹' ·) h.2⟩

end Index

end SumDiagram

open SumDiagram (Index)

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- A **sum diagram** in a symmetric monoidal category `C` over the pointed set `⟨m⟩`: an object for
each set of elements other than the base point, and isomorphisms from the tensor product of the
objects at two disjoint sets to the object at their union, which respect the unit, the exchange and
the associativity.

See more: schwede-symmetric-spectra p.164
Convention: the tensor product need not be strictly associative or have a strict unit; in a permutative category, as in the source, the associators and unitors are identities. -/
structure SumDiagram (m : ℕ) where
  /-- The object at a set. -/
  obj : Index m → C
  /-- The isomorphism from the tensor product of the objects at two disjoint sets to the object at
  their union. -/
  sum {S T U : Index m} : S.IsSum T U → (obj S ⊗ obj T ≅ obj U)
  /-- The object at the empty set is the unit. -/
  obj_empty : obj .empty = 𝟙_ C
  /-- The isomorphisms respect the unit. -/
  sum_empty {S : Index m} (h : S.IsSum .empty S) :
    (sum h).hom = obj S ◁ eqToHom obj_empty ≫ (ρ_ (obj S)).hom
  /-- The isomorphisms respect the exchange. -/
  sum_comm {S T U : Index m} (h : S.IsSum T U) (h' : T.IsSum S U) :
    (β_ (obj S) (obj T)).hom ≫ (sum h').hom = (sum h).hom
  /-- The isomorphisms respect the associativity. -/
  sum_assoc {S T U ST TU V : Index m} (h₁ : S.IsSum T ST) (h₂ : ST.IsSum U V)
    (h₃ : T.IsSum U TU) (h₄ : S.IsSum TU V) :
    (sum h₁).hom ▷ obj U ≫ (sum h₂).hom =
      (α_ (obj S) (obj T) (obj U)).hom ≫ obj S ◁ (sum h₃).hom ≫ (sum h₄).hom

namespace SumDiagram

variable {C}

/-- The category of sum diagrams in `C`: a morphism consists of morphisms of the objects at all sets
which are the identity at the empty set and respect the tensor products. -/
instance category (m : ℕ) : Category (SumDiagram C m) where
  Hom X Y := {f : ∀ S, X.obj S ⟶ Y.obj S //
    f .empty = eqToHom (X.obj_empty.trans Y.obj_empty.symm) ∧
      ∀ {S T U} (h : S.IsSum T U), (X.sum h).hom ≫ f U = (f S ⊗ₘ f T) ≫ (Y.sum h).hom}
  id X := ⟨fun _ => 𝟙 _, rfl, fun _ => by rw [Category.comp_id, id_tensorHom_id, Category.id_comp]⟩
  comp f g := ⟨fun S => f.1 S ≫ g.1 S,
    (congrArg₂ (· ≫ ·) f.2.1 g.2.1).trans (eqToHom_trans _ _), fun h => by
      rw [← tensorHom_comp_tensorHom, Category.assoc, ← g.2.2, ← Category.assoc, f.2.2,
        Category.assoc]⟩
  id_comp _ := Subtype.ext (funext fun _ => Category.id_comp _)
  comp_id _ := Subtype.ext (funext fun _ => Category.comp_id _)
  assoc _ _ _ := Subtype.ext (funext fun _ => Category.assoc _ _ _)

/-- The image of sum diagrams under a map of pointed sets: the object at a set becomes the one at
the preimage of the set. -/
def push {m k : SegalGamma} (f : m ⟶ k) : SumDiagram C m ⥤ SumDiagram C k where
  obj X :=
    { obj S := X.obj (S.pre f)
      sum h := X.sum (h.pre f)
      obj_empty := X.obj_empty
      sum_empty h := X.sum_empty (h.pre f)
      sum_comm h h' := X.sum_comm (h.pre f) (h'.pre f)
      sum_assoc h₁ h₂ h₃ h₄ := X.sum_assoc (h₁.pre f) (h₂.pre f) (h₃.pre f) (h₄.pre f) }
  map u := ⟨fun S => u.1 (S.pre f), u.2.1, fun h => u.2.2 (h.pre f)⟩

variable (C) in
/-- The **Γ-category** of a symmetric monoidal category: its value at `⟨m⟩` is the category of sum
diagrams.

See more: schwede-symmetric-spectra p.165
Convention: the values are at the finite pointed sets `⟨m⟩ = {0, …, m}` alone. -/
def gammaCategory : SegalGamma ⥤ Cat.{v, max u v} where
  obj m := Cat.of (SumDiagram C m)
  map f := (push f).toCatHom

variable (C) in
/-- The **Γ-space** of a symmetric monoidal category: the nerve of its Γ-category.

See more: schwede-symmetric-spectra p.165
Convention: the values are at the finite pointed sets `⟨m⟩ = {0, …, m}` alone. -/
def gammaSpace : SegalGamma ⥤ SSet.{max u v} :=
  gammaCategory C ⋙ nerveFunctor

end SumDiagram

end Published2
