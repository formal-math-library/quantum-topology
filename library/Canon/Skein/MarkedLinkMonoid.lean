/-
Stacking of links of a marked surface and the skein relations between them.
-/
import Canon.Skein.MarkedLink
import Canon.Skein.TangleRelations
import Canon.Lemmas.Skein.MarkedLinkStack

/-!
# Stacking links of a marked surface, and their skein relations

Two links of a marked surface `(F, B)` are stacked by pushing the first to the negative heights
and the second to the positive heights: the second link lies on top of the first.  Up to isotopy
this operation is associative and the empty link is a unit for it, so the isotopy classes of
links form a monoid.

For an oriented surface `F`, three links of `(F, B)` form a skein triple when they coincide
outside an oriented coordinate ball of the thickened surface and inside it are a crossing of two
flat bands and its two smoothings; a link can be enlarged by a trivial framed knot inside an
oriented coordinate ball that it does not meet.  The corresponding skein expressions
`L₊ - A L₀ - A⁻¹ L∞` and `L ⊔ O + (A² + A⁻²) L` generate the relations of the skein module of
the marked surface.

## Main definitions

* `Skein.MarkedLink.empty I B`: the empty link.
* `Skein.MarkedLink.stack L₁ L₂`: the link `L₂` placed on top of the link `L₁`.
* the instance `Monoid (Skein.MarkedLinkClass I B)`.
* `Skein.MarkedLink.IsSkeinTriple o L₊ L₀ L∞`, `Skein.MarkedLink.IsTrivialUnion o L L'`: the
  two kinds of skein relations between links of a marked surface.
* `Skein.markedSkeinRelators o B R A`: the Kauffman bracket skein relations, as elements of the
  free module on the isotopy classes.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] {B : Set F}

namespace MarkedLink

variable (I B) in
/-- The empty link of the marked surface `(F, B)`: no components. -/
def empty : MarkedLink I B :=
  ⟨∅, isMarkedLink_empty⟩

/-- The stack of two links of the marked surface `(F, B)`, the second on top of the first: the
link `L₁` is pushed to the negative heights by `(x, t) ↦ (x, -exp (-t))`, the link `L₂` to the
positive heights by `(x, t) ↦ (x, exp t)`, and the stack is the union of the two.  These changes
of height keep the points of the surface, so the ends of the stack still lie over the marked
points.

See more: przytycki-sikora-skein-algebras-surfaces p.2
Convention: as in the source, the first link is the lower one and the second lies on top of it; the thickened surface is `F × ℝ`, so `L₁` is put at the negative and `L₂` at the positive heights, where the source, with `F × (0, 1)`, uses the two halves of the interval. -/
def stack (L₁ L₂ : MarkedLink I B) : MarkedLink I B :=
  ⟨Prod.map id Height.up '' L₂.1 ∪ Prod.map id Height.down '' L₁.1, L₂.2.stack L₁.2⟩

/-- Isotopic links have isotopic stacks with a given link as second factor. -/
theorem stack_isotopic_left {L₁ L₁' : MarkedLink I B} (L₂ : MarkedLink I B)
    (h : L₁.IsotopicB L₁') : (stack L₁ L₂).IsotopicB (stack L₁' L₂) :=
  h.stack_right L₂

/-- Isotopic links have isotopic stacks with a given link as first factor. -/
theorem stack_isotopic_right (L₁ : MarkedLink I B) {L₂ L₂' : MarkedLink I B}
    (h : L₂.IsotopicB L₂') : (stack L₁ L₂).IsotopicB (stack L₁ L₂') :=
  h.stack_left L₁

/-- Stacking is associative up to isotopy. -/
theorem stack_assoc_isotopic (L₁ L₂ L₃ : MarkedLink I B) :
    (stack L₁ (stack L₂ L₃)).IsotopicB (stack (stack L₁ L₂) L₃) :=
  isotopic_stack_assoc L₃ L₂ L₁

/-- A link stacked with the empty link as second factor is isotopic to itself. -/
theorem stack_empty_isotopic (L : MarkedLink I B) : (stack L (empty I B)).IsotopicB L :=
  isotopic_stack_empty_left L

/-- A link stacked with the empty link as first factor is isotopic to itself. -/
theorem empty_stack_isotopic (L : MarkedLink I B) : (stack (empty I B) L).IsotopicB L :=
  isotopic_stack_empty_right L

end MarkedLink

/-- The monoid of isotopy classes of links of the marked surface `(F, B)`: the product of the
classes of `L₁` and `L₂` is the class of `L₂` stacked on top of `L₁`, and the unit is the class
of the empty link. -/
instance : Monoid (MarkedLinkClass I B) where
  mul := Quot.map₂ MarkedLink.stack (fun L₁ _ _ h => MarkedLink.stack_isotopic_right L₁ h)
    (fun _ _ L₂ h => MarkedLink.stack_isotopic_left L₂ h)
  one := MarkedLinkClass.mk (MarkedLink.empty I B)
  mul_assoc a b c := by
    induction a using Quot.ind with | _ a =>
    induction b using Quot.ind with | _ b =>
    induction c using Quot.ind with | _ c =>
    exact (Quot.sound (MarkedLink.stack_assoc_isotopic a b c)).symm
  one_mul a := by
    induction a using Quot.ind with | _ a =>
    exact Quot.sound (MarkedLink.empty_stack_isotopic a)
  mul_one a := by
    induction a using Quot.ind with | _ a =>
    exact Quot.sound (MarkedLink.stack_empty_isotopic a)

variable [FiniteDimensional ℝ E] [IsManifold I ∞ F]

/-- The links `Lp`, `L0`, `Li` of the marked surface `(F, B)` form a skein triple
`(L₊, L₀, L∞)`: there is an oriented coordinate ball `φ` of the thickened surface `F × ℝ`,
oriented by the orientation of `F` followed by the upward direction, such that the three links
coincide outside the image of the standard ball, and inside it they are the images of the
standard crossing of two flat bands, of its `0`-smoothing and of its `∞`-smoothing.  Moreover
the two bands of the crossing are pieces of bands of `L₊` run through lengthwise
(`Skein.IsCrossStrip` for a closed component, `Skein.IsArcCrossStrip` for a component with
ends): it is the link `L₊` itself which crosses inside the ball.  The ball lies in the interior
of `F × ℝ`, so the three links have the same ends. -/
def MarkedLink.IsSkeinTriple (o : Manifold.Orientation I F) (Lp L0 Li : MarkedLink I B) : Prop :=
  ∃ φ : EuclideanSpace ℝ (Fin 3) → F × ℝ, IsOrientedBall (thickenedOrientation o) φ ∧
    (∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → F × ℝ) (a : Fin m → ℝ × ℝ → F × ℝ),
      IsMarkedLinkParam I B c a ∧ Lp.1 = bandSystemSet c a ∧
      (IsCrossStrip c φ overStrip ∨ IsArcCrossStrip a φ overStrip) ∧
      (IsCrossStrip c φ underStrip ∨ IsArcCrossStrip a φ underStrip)) ∧
    Lp.1 ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall) ∧
    L0.1 ∩ φ '' standardBall = φ '' (zeroSmoothing ∩ standardBall) ∧
    Li.1 ∩ φ '' standardBall = φ '' (inftySmoothing ∩ standardBall) ∧
    Lp.1 \ φ '' standardBall = L0.1 \ φ '' standardBall ∧
    Lp.1 \ φ '' standardBall = Li.1 \ φ '' standardBall

/-- The link `L'` of the marked surface `(F, B)` is the disjoint union of the link `L` and a
trivial framed knot: there is an oriented coordinate ball `φ` of `F × ℝ` such that the image of
the standard ball misses `L`, and `L'` is the union of `L` and the image of the standard flat
annulus. -/
def MarkedLink.IsTrivialUnion (o : Manifold.Orientation I F) (L L' : MarkedLink I B) : Prop :=
  ∃ φ : EuclideanSpace ℝ (Fin 3) → F × ℝ, IsOrientedBall (thickenedOrientation o) φ ∧
    Disjoint (φ '' standardBall) L.1 ∧ L'.1 = L.1 ∪ φ '' standardAnnulus

/-- The Kauffman bracket skein relations of the marked surface `(F, B)`, with `F` oriented, over
the commutative ring `R` at the unit `A`, as elements of the free `R`-module on the isotopy
classes of links of `(F, B)`: the skein expressions `L₊ - A L₀ - A⁻¹ L∞`, one for each skein
triple of links (`Skein.MarkedLink.IsSkeinTriple`), and the expressions `L ⊔ O + (A² + A⁻²) L`,
one for each link `L` and each union `L ⊔ O` of `L` with a trivial framed knot
(`Skein.MarkedLink.IsTrivialUnion`).  The skein module is the quotient of the free module by
the submodule that they generate.

See more: przytycki-sikora-skein-algebras-surfaces p.2
See more: przytycki-sikora-skein-algebras-surfaces p.1
Convention: in the coordinate ball the two bands of the crossing are flat, the one along the first axis passing over the one along the second; the 0-smoothing, with coefficient A, joins each end of the upper strand to the end of the lower strand next clockwise, seen from above. -/
def markedSkeinRelators (o : Manifold.Orientation I F) (B : Set F) (R : Type*) [CommRing R]
    (A : Rˣ) : Set (MarkedLinkClass I B →₀ R) :=
  {x | ∃ Lp L0 Li : MarkedLink I B, MarkedLink.IsSkeinTriple o Lp L0 Li ∧
      x = Finsupp.single (MarkedLinkClass.mk Lp) 1 -
        (A : R) • Finsupp.single (MarkedLinkClass.mk L0) 1 -
        ((A⁻¹ : Rˣ) : R) • Finsupp.single (MarkedLinkClass.mk Li) 1} ∪
    {x | ∃ L L' : MarkedLink I B, MarkedLink.IsTrivialUnion o L L' ∧
      x = Finsupp.single (MarkedLinkClass.mk L') 1 +
        ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
          Finsupp.single (MarkedLinkClass.mk L) 1}

end Skein
