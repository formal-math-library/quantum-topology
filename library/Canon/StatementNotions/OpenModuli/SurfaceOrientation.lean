/-
Orientations of families of surfaces.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.Natural
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.PairGluing
import Canon.Lemmas.StatementNotions.OpenModuli.Pullback
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Orientations of families of surfaces

The chains on the moduli spaces of surfaces have coefficients in powers of a local system of lines,
the determinant of the cohomology of a surface relative to its outgoing boundaries.  An orientation
of a family of surfaces is a generator of this line.

## Main definitions

* `StatementNotions.OpenModuli.Orientation`: orientations of complexes.
* `StatementNotions.OpenModuli.SurfaceFamily.Orientation`: orientations of families of surfaces.
* `StatementNotions.OpenModuli.SurfaceFamily.degree`: the degree of the determinant line.
* `StatementNotions.OpenModuli.SurfaceFamily.Carries`: the action of isomorphisms.
* `StatementNotions.OpenModuli.SurfaceFamily.Glues`: the orientations of surfaces that consist of two
  pieces.
-/

open ChainFactorization Set DetCohomology

universe u

noncomputable section

namespace StatementNotions.OpenModuli

section Complexes

variable {M₀ M₁ N₀ N₁ : Type u} [AddCommGroup M₀] [AddCommGroup M₁] [AddCommGroup N₀]
  [AddCommGroup N₁] {d : M₀ →ₗ[ℤ] M₁} {d' : N₀ →ₗ[ℤ] N₁}

/-- An orientation of a complex `d` in degrees `0` and `1`: a generator of its determinant line. -/
@[ext]
structure Orientation (d : M₀ →ₗ[ℤ] M₁) where
  /-- The generator. -/
  toLine : detLine d
  exists_isUnit : ∃ a, IsUnit (toLine.1 a)

namespace Orientation

/-- The opposite orientation. -/
instance : Neg (Orientation d) := ⟨fun o => ⟨-o.toLine, o.exists_isUnit.imp fun _ h => h.neg⟩⟩

/-- The orientation of `d'` that a map from `d`, bijective on cohomology, makes of one of `d`. -/
def map {φ : Square d d'} (hφ : φ.IsQuis) (o : Orientation d) : Orientation d' where
  toLine := (detLineEquiv (o.exists_isUnit.choose.push hφ)).symm (o.toLine.1 o.exists_isUnit.choose)
  exists_isUnit := ⟨_, by
    rw [show ((detLineEquiv (o.exists_isUnit.choose.push hφ)).symm _).1 _ = _ from
      (detLineEquiv (o.exists_isUnit.choose.push hφ)).apply_symm_apply _]
    exact o.exists_isUnit.choose_spec⟩

/-- The orientation of an acyclic complex given by the zero complex. -/
def IsOne (o : Orientation d) : Prop :=
  ∃ h : (zeroApprox d).IsQuis, o.toLine.1 ⟨zeroApprox d, h⟩ = 1

end Orientation

end Complexes

namespace SurfaceFamily

variable {L : Type u} {α α' α'' β β' β'' : OpenClosedBoundary L} {m n : ℕ}

/-- The outgoing collars in the total space of a family of surfaces. -/
def outgoingPart (X : SurfaceFamily α β n) : Set (ExtendedSimplex n × X.carrier) :=
  {q | ∃ k z, X.outgoing k q.1 z = q.2}

/-- An orientation of a family of surfaces: a generator of the determinant line of the cohomology
of its total space relative to the outgoing collars. -/
abbrev Orientation (X : SurfaceFamily α β n) : Type :=
  OpenModuli.Orientation (relCoboundary X.outgoingPart)

/-- The degree of the determinant line: the Euler characteristic of the surfaces relative to their
outgoing boundaries. -/
def degree (X : SurfaceFamily α β n) : ℤ :=
  Module.finrank ℤ (LinearMap.ker (relCoboundary X.outgoingPart)) -
    Module.finrank ℤ (relCocycles X.outgoingPart ⧸ LinearMap.range (relCoboundary X.outgoingPart))

/-- The maps `φ` from the members of `X` to those of `Y` carry the orientation `o` to `o'`. -/
def Carries {X : SurfaceFamily α β n} {Y : SurfaceFamily α' β' n}
    (φ : ExtendedSimplex n → X.carrier → Y.carrier) (o : X.Orientation) (o' : Y.Orientation) :
    Prop :=
  ∃ (f : C(ExtendedSimplex n × X.carrier, ExtendedSimplex n × Y.carrier))
    (h : MapsTo f X.outgoingPart Y.outgoingPart) (hf : (relRestrict f h).IsQuis),
    (∀ q, f q = (q.1, φ q.1 q.2)) ∧ o'.map hf = o

/-- The orientation `o''` of `Z`, which consists of an earlier piece `X` and a later piece `Y`, is
glued from `o` and `o'`: it is their product along the exact sequence in which cochains of `X` are
extended by zero and those of `Z` are restricted to `Y`. -/
def Glues {X : SurfaceFamily α β n} {Y : SurfaceFamily α' β' n} {Z : SurfaceFamily α'' β'' n}
    (i : ExtendedSimplex n → X.carrier → Z.carrier) (j : ExtendedSimplex n → Y.carrier → Z.carrier)
    (o : X.Orientation) (o' : Y.Orientation) (o'' : Z.Orientation) : Prop :=
  ∃ (f : C(ExtendedSimplex n × X.carrier, ExtendedSimplex n × Z.carrier))
    (g : C(ExtendedSimplex n × Y.carrier, ExtendedSimplex n × Z.carrier))
    (h : IsPairGluing X.outgoingPart Y.outgoingPart Z.outgoingPart f g),
    (∀ q, f q = (q.1, i q.1 q.2)) ∧ (∀ q, g q = (q.1, j q.1 q.2)) ∧
      IsProduct h.extension (relRestrict g h.mapsTo_right) o.toLine o'.toLine o''.toLine

end SurfaceFamily

end StatementNotions.OpenModuli
