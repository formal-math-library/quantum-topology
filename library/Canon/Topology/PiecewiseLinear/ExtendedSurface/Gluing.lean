/-
Gluing of piecewise linear extended surfaces along boundary circles.
-/
import Canon.Topology.PiecewiseLinear.ExtendedSurface

/-!
# Gluing of extended surfaces

A gluing datum on `Y` is an involution `g` without fixed points of a closed one-dimensional
submanifold `Z` of the boundary, reflecting parameterisations.  Such a `Z` is a union of boundary
circles, and `g` takes no circle to itself, as the reflection of the circle has fixed points; so
the datum is an involution of the set of circles, and `Z` is made up of the circles it moves.

## Main definitions

* `PLExtendedSurface.GluingInvolution`: the datum `g`.
* `GluingInvolution.GluedSpace`, `GluingInvolution.gluedMap`,
  `GluingInvolution.gluedLagrangian`: `Y_g`, the quotient map `q` and `L_g = q_* L`.
* `GluingInvolution.IsGluing`: an extended surface is `(Y, L)_g` by means of a given map.
* `GluingInvolution.IsGluedMorphism`: `(f, n)_g = (q ∘ f ∘ q⁻¹, n)`.
-/

open Geometry Geometry.SimplicialComplex Set Topology

noncomputable section

namespace PLExtendedSurface

/-- A gluing datum `g` on an extended surface, given by the involution it induces on the boundary
circles.  On a circle `C` that is sent to another circle `C'`, the map is `φ_C' ∘ r ∘ φ_C⁻¹` for
the reflection `r` of the standard circle that fixes the vertex `0` and exchanges `1` and `2`. -/
def GluingInvolution (Y : PLExtendedSurface) : Type :=
  {τ : Equiv.Perm Y.boundaryIndex // Function.Involutive τ}

namespace GluingInvolution

/-- The permutation of the circles; those it fixes are not glued. -/
def perm {Y : PLExtendedSurface} (G : Y.GluingInvolution) : Equiv.Perm Y.boundaryIndex := G.1

/-- The reflection of the standard circle, on its vertices: it fixes `0` and exchanges `1` and
`2`. -/
def circleReflection : Equiv.Perm (Fin (2 + 1)) := Equiv.swap 1 2

/-- `h` is a homothety of the standard triangle into itself with positive ratio. -/
def IsShrinking (h : stdPLTriangle → stdPLTriangle) : Prop :=
  ∃ (p : stdPLTriangle) (s : ℝ), 0 < s ∧ s ≤ 1 ∧ ∀ x, (h x : Fin (2 + 1) → ℝ) =
    (1 - s) • (p : Fin (2 + 1) → ℝ) + s • (x : Fin (2 + 1) → ℝ)

variable {Y : PLExtendedSurface} (G : Y.GluingInvolution)

/-- `y = g x`: the points are matched by the reflection on two exchanged circles. -/
def Matches (x y : Y.carrier) : Prop :=
  ∃ i, G.perm i ≠ i ∧ ∃ s t : stdPLCircle,
    (t : Fin (2 + 1) →₀ ℝ) = Finsupp.equivMapDomain circleReflection (s : Fin (2 + 1) →₀ ℝ) ∧
    x = Y.param i s ∧ y = Y.param (G.perm i) t

/-- The glued space `Y_g`, in which every point `z` of `Z` is identified with `g z`. -/
abbrev GluedSpace : Type := Quot G.Matches

/-- The quotient map `q : Y → Y_g`. -/
def gluedMap : C(Y.carrier, G.GluedSpace) := ⟨Quot.mk _, continuous_quot_mk⟩

/-- The subspace `L_g = q_* L` of the first homology of `Y_g`. -/
def gluedLagrangian : Submodule ℝ (realH1 G.GluedSpace) := Y.lagrangian.map (realH1Map G.gluedMap)

/-- `c` is the restriction of a positive chart to a positively homothetic subtriangle. -/
def IsPositiveSubchart (c : C(stdPLTriangle, Y.carrier)) : Prop :=
  ∃ c₀, Y.IsPositiveChart c₀ ∧ ∃ h, IsShrinking h ∧ ∀ x, c x = c₀ (h x)

/-- The extended surface `W` is `(Y, L)_g` with quotient map `q`: the piecewise linear map `q` is
onto and identifies precisely each point of `Z` with its image under `g`; it respects orientation
where it is injective; the parameterised circles of `W` are those left unglued; and the
Lagrangian of `W` is `q_* L`.

See more: standard textbooks -/
def IsGluing (W : PLExtendedSurface) (q : C(Y.carrier, W.carrier)) : Prop :=
  IsPL Y W q ∧ Function.Surjective q ∧
    (∀ x y, q x = q y ↔ x = y ∨ G.Matches x y) ∧
    (∀ c, IsPositiveSubchart c → Function.Injective (fun x => q (c x)) →
      ∃ c', W.IsPositiveChart c' ∧
        Relation.ReflTransGen IsotopicThroughEmbeddings (q.comp c) c') ∧
    (∀ j, ∃ i, G.perm i = i ∧ ∀ s, W.param j s = q (Y.param i s)) ∧
    (∀ i, G.perm i = i → ∃ j, ∀ s, W.param j s = q (Y.param i s)) ∧
    W.lagrangian = Y.lagrangian.map (realH1Map q)

/-- `m'` is the glued morphism `(f, n)_g = (q ∘ f ∘ q⁻¹, n)` of the automorphism `m = (f, n)` of
`(Y, L)`: some representative `f` commutes with `g`, and some representative `f'` of the class
of `m'` satisfies `f' ∘ q = q ∘ f`; the integers are equal. -/
def IsGluedMorphism (W : PLExtendedSurface) (q : C(Y.carrier, W.carrier)) (m : Morphism Y Y)
    (m' : Morphism W W) : Prop :=
  G.IsGluing W q ∧ m'.framing = m.framing ∧
    ∃ (f : Homeo Y Y) (f' : Homeo W W),
      (Quot.mk _ f : MappingClass Y Y) = m.mappingClass ∧
      (Quot.mk _ f' : MappingClass W W) = m'.mappingClass ∧
      (∀ x y, G.Matches (f.toHomeomorph x) (f.toHomeomorph y) ↔ G.Matches x y) ∧
      ∀ y, f'.toHomeomorph (q y) = q (f.toHomeomorph y)

end GluingInvolution

end PLExtendedSurface
