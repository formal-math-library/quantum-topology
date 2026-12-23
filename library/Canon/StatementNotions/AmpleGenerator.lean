/-
Ample generators of the group of line bundles on a stack.
-/
import Canon.ClassicalLanglands.StackLineBundle.Sections
import Canon.ClassicalLanglands.StackLineBundle.TensorPower
import Canon.StatementNotions.AmpleLineBundle
import Canon.StatementNotions.ModuliSpace

/-!
# Ample generators

On the stack of bundles of a simple simply connected group on a curve every line bundle is a power
of one of them, which is positive: its powers come from ample line bundles on the moduli space of
semistable bundles.

## Main definitions

* `StatementNotions.IsAmpleGenerator P L`: the line bundle `L` is an ample generator.
-/

universe u v w

open CategoryTheory Limits AlgebraicGeometry

namespace StatementNotions

variable {k : Type u} [Field k] {Y : Type w} [Category.{v} Y]
  {π : Y ⥤ Over (Spec (CommRingCat.of k))}

/-- Let the objects with the property `P`, the semistable ones, form a non-empty open part of the
stack `π`.  The line bundle `L` on `π` is an **ample generator** of the group of line bundles: every
line bundle is a power of `L` or the inverse of one, and some positive power of `L` has a non-zero
section and is, on semistable objects, the inverse image of an ample line bundle on their moduli
space.

The bundles of a simple simply connected group on a smooth projective complex curve have exactly one
ample generator, up to isomorphism
(`FurtherProofs.VerlindeRow.exists_ampleLineBundle_of_isComplexification`).  It is the positive
generator of the sources: it is the generator of which a positive power has a non-zero section
(`Supplements.isAmpleGenerator_iff_sections_ne_bot`), and the line bundle whose power by the
Dynkin index of every representation is inverse to the determinant of cohomology
(`Supplements.isAmpleGenerator_iff_isDeterminantRoot`).

See more: standard notion (Laszlo, Sorger, The line bundles on the moduli of parabolic G-bundles over curves
and their sections, arXiv:alg-geom/9507002, §1; Boysal, Kumar, Explicit determination of the Picard
group of moduli spaces of semistable G-bundles on curves, arXiv:math/0403141, Introduction and §1
(after Kumar–Narasimhan–Ramanathan, 1994))
Convention: a stack has no stability of its own, so `P` says which objects are semistable, for bundles on a curve the semistable bundles; only a power of `L` need come from the moduli space; where that is a point, as for bundles on the sphere, the section tells `L` from its inverse. -/
def IsAmpleGenerator (P : ObjectProperty Y) (L : StackModule π) : Prop :=
  L.IsLineBundle ∧
    (∀ L' : StackModule π, L'.IsLineBundle → ∃ m : ℕ, Nonempty (L' ≅ L.tensorPow m) ∨
      Nonempty (L'.tensor (L.tensorPow m) ≅ L.tensorPow 0)) ∧
    (∃ y, P y ∧ Nonempty (π.obj y).left) ∧
    (∀ y, ∃ U : (π.obj y).left.Opens, ∀ {z} (f : z ⟶ y), P z ↔ (π.map f).left ⁻¹ᵁ U = ⊤) ∧
    ∃ (M : Cocone (P.ι ⋙ π)) (m : ℕ) (N : M.pt.left.Modules), IsModuliSpace M ∧ 0 < m ∧
      (L.tensorPow m).sections ≠ ⊥ ∧ IsAmple N ∧
      Nonempty (StackModule.ofScheme M.ι.app M.w N ≅ (L.tensorPow m).pullback P.ι)

end StatementNotions
