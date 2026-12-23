/-
Gluing skeins of two oriented surfaces that may be equal.
-/
import Canon.Skein.GluedSkein

/-!
# Gluing of skeins

Two oriented surfaces `S₁` and `S₂` are glued along a boundary component of each into an
oriented surface `S`.  The two surfaces may be one and the same surface, of which two different
boundary components are then glued to each other.  In the first case a skein of `S₁` and a skein
of `S₂` whose ends over the glued components match are glued into a skein of `S`; in the second
case one skein of `S₁` is glued to itself.  Here both cases are one relation: the two surfaces
are two members `S₀ i₁` and `S₀ i₂` of a family of surfaces, and they are the same surface
exactly when `i₁ = i₂`.

## Main definitions

* `Skein.IsSkeinGluing j i₁ i₂ x₀ x`: the skein `x` of `S` is obtained by gluing the skeins
  `x₀ i₁` and `x₀ i₂` of the surfaces `S₀ i₁` and `S₀ i₂`.
-/

open scoped Manifold ContDiff

universe u

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type u} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {R : Type*} [CommRing R] {A : Rˣ}
  {ι : Type*} {S₀ : ι → Type u} [∀ i, TopologicalSpace (S₀ i)] [∀ i, ChartedSpace H (S₀ i)]
  [∀ i, IsManifold I ∞ (S₀ i)] {o₀ : ∀ i, Manifold.Orientation I (S₀ i)}

/-- The skein `x` of the oriented surface `S` is *obtained by gluing* the skeins `x₀ i₁` and
`x₀ i₂` of the oriented surfaces `S₁ = S₀ i₁` and `S₂ = S₀ i₂`, two members of a family of
surfaces that are the same surface exactly when `i₁ = i₂`.

If `i₁ ≠ i₂`, the maps `j i₁ : S₁ → S` and `j i₂ : S₂ → S` glue the two surfaces along a
boundary component `e₁` of `S₁` and a boundary component `e₂` of `S₂`, compatibly with the
orientations, and the skeins `x₀ i₁` and `x₀ i₂` are represented by framed links `K₁` of
`S₁ × ℝ` and `K₂` of `S₂ × ℝ` which match along `e₁ × ℝ = e₂ × ℝ` and join into a framed link
`K` of `S × ℝ` that represents `x` (`Skein.IsGluedSkein`).

If `i₁ = i₂` (self-gluing), the map `j i₁ : S₁ → S` glues two different boundary components
`e₁` and `e₂` of `S₁` to each other, compatibly with the orientations, and the one skein
`x₀ i₁` is represented by a framed link `K₁` of `S₁ × ℝ` whose ends over `e₁` match its ends
over `e₂`, so that it closes up into a framed link `K` of `S × ℝ` that represents `x`
(`Skein.IsSelfGluedSkein`).

The skeins are elements of the skein modules of framed links without states whose ends lie
over the boundary, with vertical upward framing there and distinct heights over each boundary
component; these modules underlie the skein algebras.

See more: bonahon-wong-representations-I p.15
See more: bonahon-wong-quantum-traces p.13
See more: bonahon-wong-representations-I p.15
Convention: the source's conditions on the surfaces are dropped: any oriented smooth manifolds with boundary modelled on `I`, not assumed punctured, compact or connected; a relation, for representatives that match as they stand; the two surfaces are members of a family, equal when `i₁ = i₂`; heights in `ℝ`. -/
def IsSkeinGluing (j : ∀ i, S₀ i → S) (i₁ i₂ : ι)
    (x₀ : ∀ i, TangleSkein (o₀ i) (I.boundary (S₀ i)) Unit R A)
    (x : TangleSkein o (I.boundary S) Unit R A) : Prop :=
  (i₁ ≠ i₂ ∧ IsGluedSkein (j i₁) (j i₂) (x₀ i₁) (x₀ i₂) x) ∨
    (i₁ = i₂ ∧ IsSelfGluedSkein (j i₁) (x₀ i₁) x)

end Skein
