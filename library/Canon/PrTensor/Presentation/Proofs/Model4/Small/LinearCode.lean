import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Braided.Transport
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Codes of small linear categories

A linear category with countably many objects up to isomorphism and finite-dimensional spaces of
morphisms is equivalent to one on the natural numbers whose spaces of morphisms are spaces of
tuples of scalars. These codes form a type in the universe of the field, and so do the codes with
a monoidal, or braided monoidal, structure.

## Main definitions and results

* `BraidedDualizability.BrTensModel.LinCode k`: a code, and `LinCode.Obj` its category.
* `BraidedDualizability.BrTensModel.LinCode.ofCover`: the code of a countable cover.
* `BraidedDualizability.BrTensModel.LinCode.equivalenceOfCover`: its equivalence.
-/

open CategoryTheory

universe v w u

namespace BraidedDualizability.BrTensModel

/-- A linear category on the natural numbers whose spaces of morphisms are spaces of tuples of
scalars. -/
structure LinCode (k : Type u) [Field k] : Type u where
  /-- The dimension of a space of morphisms. -/
  dim : ℕ → ℕ → ℕ
  /-- The identity of an object. -/
  id (a : ℕ) : Fin (dim a a) → k
  /-- Composition, bilinear, in diagrammatic order. -/
  comp (a b c : ℕ) : (Fin (dim a b) → k) →ₗ[k] (Fin (dim b c) → k) →ₗ[k] (Fin (dim a c) → k)
  /-- Identities are left units. -/
  id_comp (a b : ℕ) (f : Fin (dim a b) → k) : comp a a b (id a) f = f
  /-- Identities are right units. -/
  comp_id (a b : ℕ) (f : Fin (dim a b) → k) : comp a b b f (id b) = f
  /-- Composition is associative. -/
  assoc (a b c d : ℕ) (f : Fin (dim a b) → k) (g : Fin (dim b c) → k) (h : Fin (dim c d) → k) :
    comp a c d (comp a b c f g) h = comp a b d f (comp b c d g h)

namespace LinCode

variable {k : Type u} [Field k]

/-- The objects of the category of a code: natural numbers. -/
structure Obj (c : LinCode k) : Type u where
  /-- The number of the object. -/
  idx : ℕ

variable (c : LinCode k)

instance category : Category.{u} c.Obj where
  Hom x y := Fin (c.dim x.idx y.idx) → k
  id x := c.id x.idx
  comp f g := c.comp _ _ _ f g
  id_comp := c.id_comp _ _
  comp_id := c.comp_id _ _
  assoc := c.assoc _ _ _ _

instance homGroup (x y : c.Obj) : AddCommGroup (x ⟶ y) :=
  inferInstanceAs (AddCommGroup (Fin (c.dim x.idx y.idx) → k))

instance homModule (x y : c.Obj) : Module k (x ⟶ y) :=
  inferInstanceAs (Module k (Fin (c.dim x.idx y.idx) → k))

instance preadditive : Preadditive c.Obj where
  homGroup := c.homGroup
  add_comp x y z f f' g := LinearMap.map_add₂ (c.comp x.idx y.idx z.idx) f f' g
  comp_add x y z f g g' := map_add (c.comp x.idx y.idx z.idx f) g g'

instance linear : Linear k c.Obj where
  homModule := c.homModule
  smul_comp x y z r f g := LinearMap.map_smul₂ (c.comp x.idx y.idx z.idx) r f g
  comp_smul x y z f r g := map_smul (c.comp x.idx y.idx z.idx f) r g

section Cover

variable {C : Type w} [Category.{v} C] [Preadditive C] [Linear k C]
variable [∀ X Y : C, Module.Finite k (X ⟶ Y)] (r : ℕ → C)

/-- Coordinates on the morphisms between two objects of a cover. -/
noncomputable def coords (a b : ℕ) : (r a ⟶ r b) ≃ₗ[k] (Fin (Module.finrank k (r a ⟶ r b)) → k) :=
  (Module.finBasis k (r a ⟶ r b)).equivFun

/-- The code of a sequence of objects of a linear category with finite-dimensional spaces of
morphisms. -/
noncomputable def ofCover : LinCode k where
  dim a b := Module.finrank k (r a ⟶ r b)
  id a := coords r a a (𝟙 (r a))
  comp a b c := ((Linear.comp (S := k) (r a) (r b) (r c)).compl₁₂ (coords r a b).symm.toLinearMap
    (coords r b c).symm.toLinearMap).compr₂ (coords r a c).toLinearMap
  id_comp a b f := by simp
  comp_id a b f := by simp
  assoc a b c d f g h := by simp

/-- The category of the code of a sequence of objects, as a subcategory. -/
noncomputable def toCover : (ofCover (k := k) r).Obj ⥤ C where
  obj x := r x.idx
  map {x y} f := (coords r x.idx y.idx).symm f
  map_id x := (coords r x.idx x.idx).symm_apply_apply _
  map_comp {x _ z} _ _ := (coords r x.idx z.idx).symm_apply_apply _

instance additive_toCover : (toCover (k := k) r).Additive where
  map_add {x y} {f g} := map_add (coords r x.idx y.idx).symm f g

instance linear_toCover : (toCover (k := k) r).Linear k where
  map_smul {x y} f a := map_smul (coords r x.idx y.idx).symm a f

instance faithful_toCover : (toCover (k := k) r).Faithful where
  map_injective {x y} := (coords r x.idx y.idx).symm.injective

instance full_toCover : (toCover (k := k) r).Full where
  map_surjective {x y} := (coords r x.idx y.idx).symm.surjective

/-- A sequence of objects meeting every isomorphism class gives an equivalence from the category
of its code. -/
theorem isEquivalence_toCover (hr : ∀ X, ∃ a, Nonempty (r a ≅ X)) :
    (toCover (k := k) r).IsEquivalence where
  essSurj := ⟨fun X ↦
    let ⟨a, ⟨e⟩⟩ := hr X
    ⟨⟨a⟩, ⟨e⟩⟩⟩

/-- The equivalence from the category of the code of a cover. -/
noncomputable def equivalenceOfCover (hr : ∀ X, ∃ a, Nonempty (r a ≅ X)) :
    (ofCover (k := k) r).Obj ≌ C :=
  have := isEquivalence_toCover (k := k) r hr
  (toCover r).asEquivalence

end Cover

end LinCode

end BraidedDualizability.BrTensModel
