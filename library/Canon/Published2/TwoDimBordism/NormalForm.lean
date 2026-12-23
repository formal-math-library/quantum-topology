/-
The normal form of the two-dimensional cobordisms.
-/
import Canon.Lemmas.Bordism.Handle

/-!
# The normal form of two-dimensional cobordisms

A connected oriented surface with `m` incoming and `n` outgoing circles and genus `g` is a composite
of three parts: the in-part joins the incoming circles to one circle, the middle part adds `g`
handles to it, and the out-part splits it into the outgoing circles.  A surface with several
components is a disjoint union of such composites, up to the order of its boundary circles.

The surfaces are morphisms of the bordism category of dimension two, and `n` circles are the tensor
power `BraidRep.tensorPow BordismB.circle n`.

## Main definitions

* `Published2.TwoDimBordism.inPart m`, `Published2.TwoDimBordism.outPart n`: the two outer parts.
* `Published2.TwoDimBordism.normalForm m g n`: the normal form of the connected surface with `m`
  incoming circles, genus `g` and `n` outgoing circles.
* `Published2.TwoDimBordism.HasNormalForm L f`: the cobordism `f` is the disjoint union of the
  normal forms listed in `L`, up to diffeomorphisms of its two ends.
-/

open CategoryTheory MonoidalCategory

open scoped Manifold ContDiff

noncomputable section

namespace Published2.TwoDimBordism

open BordismB

/-- The *in-part* of the normal form: the surface of genus zero with `m` incoming circles and one
outgoing circle, composed of pairs of pants.  The last two incoming circles are joined first, the
result is joined with the circle before them, and so on.  For `m = 1` there is nothing to join and
the surface is a cylinder; for `m = 0` it is the disc.

See more: kock-frobenius-algebras-2d-tqft-notes p.14
Convention: the circles are joined from the last to the first; every other order gives the same cobordism. -/
def inPart : (m : ℕ) → (BraidRep.tensorPow circle m ⟶ circle)
  | 0 => Hom.mk disc
  | 1 => (ρ_ circle).hom
  | m + 2 => (circle ◁ inPart (m + 1)) ≫ Hom.mk pants

/-- The *out-part* of the normal form: the surface of genus zero with one incoming circle and `n`
outgoing circles, composed of reversed pairs of pants.  The first outgoing circle is split off
first, then the second one, and so on.  For `n = 1` there is nothing to split off and the surface
is a cylinder; for `n = 0` it is the reversed disc.

See more: kock-frobenius-algebras-2d-tqft-notes p.14
Convention: the circles are split off from the first to the last; every other order gives the same cobordism. -/
def outPart : (n : ℕ) → (circle ⟶ BraidRep.tensorPow circle n)
  | 0 => Hom.mk cap
  | 1 => (ρ_ circle).inv
  | n + 2 => Hom.mk copants ≫ (circle ◁ outPart (n + 1))

/-- The *normal form* of the connected surface with `m` incoming circles, genus `g` and `n` outgoing
circles, as a cobordism from `m` circles to `n` circles: the in-part, followed by `g` handles,
followed by the out-part.  A handle is a reversed pair of pants followed by a pair of pants.

See more: kock-frobenius-algebras-2d-tqft-notes p.14 -/
def normalForm (m g n : ℕ) : BraidRep.tensorPow circle m ⟶ BraidRep.tensorPow circle n :=
  inPart m ≫ handlePow g ≫ outPart n

/-- The cobordism `f`, which may have any number of components, *has the normal form* `L`, where `L`
is a list of triples `(m, g, n)`: up to orientation-preserving diffeomorphisms of its incoming and
of its outgoing end, `f` is the disjoint union of the connected normal forms `normalForm m g n` with
`(m, g, n)` in `L`.  The empty list belongs to the empty surface.

The diffeomorphisms of the ends are needed because the circles of one component need not be
neighbours in the order of all circles.

See more: kock-frobenius-algebras-2d-tqft-notes p.15 ; kock-frobenius-algebras-2d-tqft-notes p.14
Convention: the ends are any closed oriented one-manifolds, identified with unions of circles by diffeomorphisms, which include the source's permutations of circles. -/
inductive HasNormalForm : List (ℕ × ℕ × ℕ) →
    ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) → Prop
  /-- The empty surface has the empty normal form. -/
  | empty : HasNormalForm [] (𝟙 (𝟙_ (ClosedOrientedManifold 1)))
  /-- One more component in normal form, next to the others. -/
  | union (m g n : ℕ) {L : List (ℕ × ℕ × ℕ)} {M N : ClosedOrientedManifold 1} {f : M ⟶ N} :
      HasNormalForm L f → HasNormalForm ((m, g, n) :: L) (normalForm m g n ⊗ₘ f)
  /-- Diffeomorphisms of the two ends do not change the normal form. -/
  | relabel {L : List (ℕ × ℕ × ℕ)} {M N M' N' : ClosedOrientedManifold 1} {f : M ⟶ N}
      (φ : M'.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ M.carrier) (hφ : M'.orientation.Preserves M.orientation φ)
      (ψ : N.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N'.carrier) (hψ : N.orientation.Preserves N'.orientation ψ) :
      HasNormalForm L f → HasNormalForm L ((Hom.ofDiffeo φ hφ ≫ f ≫ Hom.ofDiffeo ψ hψ : M' ⟶ N'))

end Published2.TwoDimBordism
