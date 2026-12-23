/-
Moduli spaces whose points are S-equivalence classes.
-/
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Mathlib.CategoryTheory.FiberedCategory.Cartesian
import Mathlib.CategoryTheory.Limits.IsLimit
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Moduli spaces up to S-equivalence

A stack over a scheme `B` is given by its category `Y` of families and the functor `π : Y ⥤ Over B`
to their base schemes.  A cocone over `π` is a scheme to which the base of every family is mapped,
compatibly with the arrows.  An object over a field `K` is a family `x` with an isomorphism from its
base to `Spec K`.  Semistable objects that are not stable can degenerate, so the points of their
moduli space are classes of objects that are joined by degenerations.

## Main definitions

* `StatementNotions.IsSEquivalent x y`: the objects `x` and `y` over a field are S-equivalent.
* `StatementNotions.IsModuliSpace c`: the cocone `c` is a moduli space.
-/

universe u v w

open CategoryTheory Limits AlgebraicGeometry

namespace StatementNotions

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {π : Y ⥤ Over B}

section SEquivalence

variable {K : Type u} [Field K] {b : Spec (CommRingCat.of K) ⟶ B}

/-- The object `y` over the field `K` is a **degeneration** of the object `x` over `K`: there is a
family `f` over an integral scheme over `K` whose restriction `u` to a non-empty open set is the
constant family with member `x`, while the member of `f` at some point with values in `K` is `y`.
The arrows are cartesian, so `u` is the inverse image of `f` and of `x`, and `y` is that of `f`. -/
def IsDegeneration (x y : CostructuredArrow π (Over.mk b)) : Prop :=
  IsIso x.hom ∧ IsIso y.hom ∧
    ∃ (f u : CostructuredArrow π (Over.mk b)) (i : u ⟶ f) (p : u ⟶ x) (j : y ⟶ f),
      π.IsStronglyCartesian (π.map i.left) i.left ∧ π.IsStronglyCartesian (π.map p.left) p.left ∧
      π.IsStronglyCartesian (π.map j.left) j.left ∧ IsIntegral (π.obj f.left).left ∧
      IsOpenImmersion (π.map i.left).left ∧ Nonempty (π.obj u.left).left

/-- Two objects over the field `K` are **S-equivalent** if they are joined by a chain of objects
over `K` in which one of any two neighbours is a degeneration of the other.

See more: standard notion (Seshadri; Ramanathan, Moduli for principal bundles over algebraic curves)
Convention: a semistable bundle degenerates to its associated polystable bundle, so semistable bundles are S-equivalent exactly if these polystable bundles are isomorphic. A pair whose map to the spectrum of `K` is no isomorphism is no object over `K`; it is related to itself only. -/
def IsSEquivalent : CostructuredArrow π (Over.mk b) → CostructuredArrow π (Over.mk b) → Prop :=
  Relation.EqvGen IsDegeneration

end SEquivalence

/-- The scheme `c.pt`, with the map that `c` gives from the base of every family, is a **moduli
space** of the stack `π`: it is universal among the schemes with such maps, every point of it in an
algebraically closed field comes from an object, and two objects over an algebraically closed field
have the same image exactly if they are S-equivalent.

Original citation: Huybrechts, Lehn, The geometry of moduli spaces of sheaves.
See more: standard notion (Álvarez-Cónsul, King, A functorial construction of moduli of sheaves,
arXiv:math/0602032, Definition 4.6; Theorem 6.4; Hoskins, Moduli problems and geometric invariant
theory, Definition 2.24)
Convention: as for semistable sheaves, the points over an algebraically closed field are S-equivalence classes of objects, not isomorphism classes as for a coarse moduli space; the two agree if degenerations of an object are isomorphic to it. The base may be any scheme. -/
structure IsModuliSpace (c : Cocone π) : Prop where
  /-- The space corepresents the stack. -/
  nonempty_isColimit : Nonempty (IsColimit c)
  /-- Every geometric point comes from an object. -/
  exists_lift : ∀ (K : Type u) [Field K] [IsAlgClosed K]
    (b : Spec (CommRingCat.of K) ⟶ B) (p : Over.mk b ⟶ c.pt),
    ∃ (y : Y) (e : π.obj y ≅ Over.mk b), e.hom ≫ p = c.ι.app y
  /-- The geometric points are S-equivalence classes. -/
  eq_iff : ∀ (K : Type u) [Field K] [IsAlgClosed K] (b : Spec (CommRingCat.of K) ⟶ B)
    (x y : CostructuredArrow π (Over.mk b)) [IsIso x.hom] [IsIso y.hom],
    inv x.hom ≫ c.ι.app x.left = inv y.hom ≫ c.ι.app y.left ↔ IsSEquivalent x y

end StatementNotions
