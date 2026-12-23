import Canon.WFoam.Expansion

/-!
# Homomorphic expansions for a set of operations

An algebraic structure is a collection of objects with chosen operations, so every set `P` of
operations of the orientable w-tangled foams gives an algebraic structure on the same foams, with
its own powers of the augmentation ideal and its own associated graded structure. Its homomorphic
expansions with values in arrow diagrams are the expansions that enter the proof of Theorem 4.23
of Bar-Natan and Dancso, *Finite type invariants of w-knotted objects II*, where only some of the
operations are used.

## Main definitions

* `WFoamB.wTFoWith P`, `WFoamB.AswoWith K P`: orientable w-tangled foams and their arrow
  diagrams, with the operations in `P`.
* `WFoamB.IsHomomorphicExpansionWith K P Z`: `Z` is a homomorphic expansion of `wTFoWith P`
  with values in `AswoWith K P`.
-/

namespace WFoamB

open Diagram

/-- The signature of orientable w-tangled foams with the operations in `P` and no others. -/
def oSkeletonSigWith (P : Set oSkeletonSig.Op) : AlgSignature :=
  AlgSignature.mk oSkeletonSig.Kind P (fun β => oSkeletonSig.dom β.1)
    (fun β => oSkeletonSig.cod β.1)

/-- The orientable w-tangled foams with the operations in `P` and no others. -/
def wTFoWith (P : Set oSkeletonSig.Op) : AlgStructure (oSkeletonSigWith P) where
  Obj := wTFo.Obj
  op β a := wTFo.op β.1 a

variable (K : Type*) [Field K]

/-- The arrow diagrams on skeleta of orientable w-tangled foams with the operations in `P` and no
others. -/
noncomputable def AswoWith (P : Set oSkeletonSig.Op) : AlgStructure (oSkeletonSigWith P) where
  Obj := (Aswo K).Obj
  op β a := (Aswo K).op β.1 a

set_option maxSynthPendingDepth 5 in
set_option backward.isDefEq.respectTransparency false in
/-- A **homomorphic expansion of the algebraic structure of orientable w-tangled foams with the
operations in `P`**, with values in arrow diagrams: the objects are all the foams, the operations
are those in `P` only, and `Z` is a homomorphic `A`-expansion of this structure, for `A` the
arrow diagrams with the same operations. So the powers of the augmentation ideal and the
associated graded structure are those that these operations generate: a linear map `π` from
arrow diagrams onto this graded structure sends an arrow diagram to the class of its resolution,
in which each arrow is a positive crossing minus no crossing; `Z` respects the filtration and
`gr Z ∘ π` is the identity; and `Z` commutes with all the operations of the structure.

For the set of all operations these are the homomorphic expansions of orientable w-tangled
foams. Where `P` has every wiring diagram the powers are those of all operations, so then the
condition is that of an expansion of `wTFo` commuting with `P`; without operations there is no
such expansion over a field in which `2` is not zero.

See more: bar-natan-dancso-w-knotted-ii p.10
See more: bar-natan-dancso-w-knotted-ii p.11
See more: bar-natan-dancso-w-knotted-ii p.16
See more: bar-natan-dancso-w-knotted-ii p.47
Convention: Definitions 2.5 and 2.6 for the structure O with the foams as objects and P as its operations; the source's wTF^o is the case of all operations; π is the one of Definition 3.8, tail on the over strand; values are sequences by degree over a field K. -/
def IsHomomorphicExpansionWith (P : Set oSkeletonSig.Op)
    (Z : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m) : Prop :=
  (∃ π : ∀ m α, @LinearMap K K _ _ (RingHom.id K) (ArrowSpace K true α m)
        ((wTFoWith P).GradPiece K m α) (ArrowSpace.addCommGroup K true α m).toAddCommMonoid _
        (ArrowSpace.module K true α m) _,
      (∀ m α (g : IsHomomorphicExpansion.ArrowGen ORel ofoamAux
          (fun g => foamGen (Sum.inl g))
          m α.1) (hg : ArrowSpace.of K true g.1 ∈ ArrowSpace.part K true α m),
        ∃ h : IsHomomorphicExpansion.resolution ORel ofoamAux
            (fun g => foamGen (Sum.inl g)) K m α.1 g ∈
            (wTFoWith P).augSubmodule K m α,
          π m α (⟨ArrowSpace.of K true g.1, hg⟩ : ArrowSpace K true α m) =
            (wTFoWith P).gradMk K m α ⟨_, h⟩) ∧
      @AlgStructure.IsAExpansion _ (wTFoWith P) K _ (fun m α => ArrowSpace K true α m)
        (fun m α => ArrowSpace.addCommGroup K true α m)
        (fun m α => ArrowSpace.module K true α m)
        π Z) ∧
    AlgStructure.IsHom (wTFoWith P) (AswoWith K P) Z

end WFoamB
