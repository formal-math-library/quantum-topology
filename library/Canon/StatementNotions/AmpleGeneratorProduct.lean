/-
External products of ample generators over the simple factors of a group.
-/
import Canon.ClassicalLanglands.BunSemistable
import Canon.Lemmas.StatementNotions.InducedBundle.AffineGroup
import Canon.StatementNotions.AmpleGenerator
import Canon.StatementNotions.InducedBundle
import Mathlib.Algebra.Lie.Semisimple.Defs

/-!
# Products of ample generators

If a group `G` is a product of simple groups, then line bundles on the stacks of bundles of the
factors have an external product on the stack of `G`-bundles: the tensor product of their inverse
images along the maps that extend the structure group to the factors.

## Main definitions

* `StatementNotions.IsProductOfAmpleGenerators L`: the line bundle `L` on `Bun_G` is the external
  product of ample generators over the simple factors of `G`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands

namespace StatementNotions

variable {k : Type u} [Field k] {C : Over (Spec (CommRingCat.of k))}

attribute [local instance] isAffineHom_asOver flat_asOver locallyOfFinitePresentation_asOver

/-- The external product of modules on the stacks of bundles of the groups `Spec (A i)`, along
homomorphisms from `G` to these groups. -/
def externalProduct {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {r : ℕ} {A : Fin r → Type u}
    [∀ i, CommRing (A i)] [∀ i, HopfAlgebra k (A i)] [∀ i, Algebra.FiniteType k (A i)]
    (p : ∀ i, G ⟶ (Spec (CommRingCat.of (A i))).asOver (Spec (CommRingCat.of k)))
    [∀ i, IsMonHom (p i)] (N : ∀ i, StackModule (Bun.toBase (C := C)
      (G := (Spec (CommRingCat.of (A i))).asOver (Spec (CommRingCat.of k))))) :
    StackModule (Bun.toBase (C := C) (G := G)) :=
  (List.ofFn fun i => (N i).pullback (inducedBundle C (p i))).foldr StackModule.tensor
    (StackModule.const _ (Scheme.Modules.structureModule (Spec (CommRingCat.of k))))

/-- The group `G` is a product of simple groups, and the module `L` on the stack of `G`-bundles on
the curve `C` is the **external product of ample generators** over them: for each factor an ample
generator of the group of line bundles on the stack of its bundles.

See more: standard notion (Kumar–Narasimhan–Ramanathan; Beauville–Laszlo–Sorger, The Picard group of the moduli of G-bundles on a curve)
Convention: over an algebraically closed field of characteristic zero, a simple group is a connected one with simple Lie algebra; the trivial group is the empty product. -/
def IsProductOfAmpleGenerators [IsAlgClosed k] [CharZero k] {G : Over (Spec (CommRingCat.of k))}
    [GrpObj G] (L : StackModule (Bun.toBase (C := C) (G := G))) : Prop :=
  ∃ (r : ℕ) (A : Fin r → Type u) (_ : ∀ i, CommRing (A i)) (_ : ∀ i, HopfAlgebra k (A i))
    (_ : ∀ i, Algebra.FiniteType k (A i))
    (p : ∀ i, G ⟶ (Spec (CommRingCat.of (A i))).asOver (Spec (CommRingCat.of k)))
    (_ : ∀ i, IsMonHom (p i)) (N : ∀ i, StackModule (Bun.toBase (C := C)
      (G := (Spec (CommRingCat.of (A i))).asOver (Spec (CommRingCat.of k))))),
    Nonempty (IsLimit (Fan.mk G p)) ∧
    (∀ i, IsDomain (A i) ∧ LieAlgebra.IsSimple k (HopfAlgebra.PointDerivation k (A i)) ∧
      IsAmpleGenerator Bun.IsSemistable (N i)) ∧
    Nonempty (L ≅ externalProduct p N)

end StatementNotions

end
