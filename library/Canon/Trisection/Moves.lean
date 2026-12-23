/-
Diffeomorphisms, isotopies, handle slides and stabilisations of trisection diagrams.
-/
import Canon.Manifold3.Handlebody
import Canon.Trisection.Diagram
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Moves on trisection diagrams

Diffeomorphisms of diagrams and isotopies of their curves are the basic relations; handle
slides, stabilisations and destabilisations are the three trisection moves.  Two trisection
diagrams present orientation-preservingly diffeomorphic 4-manifolds when they are related by
these.  An isotopy and a handle slide stay on one oriented surface.  All relations below only
use the images of the curves, one set for each of the three colours.

## Main definitions

* `Trisection.Diagram.system T c`: the union of the curves of colour `c`.
* `Trisection.IsDiffeomorphic`, `Trisection.IsIsotopic`: diffeomorphic and isotopic diagrams.
* `Trisection.IsHandleSlide T T'`: `T'` is `T` with one curve slid over another of its colour.
* `Trisection.IsStandardStabilising T`: `T` is the stabilising diagram of the 4-sphere.
* `Trisection.IsStabilisation T T'`: `T'` is a connected sum of `T` and a stabilising diagram.
* `Trisection.IsMove T T'`: one of the three moves leads from `T` to `T'`.
-/

open Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace Trisection

/-- The union of the curves of colour `c` of a trisection diagram. -/
def Diagram.system (T : Diagram) (c : Fin 3) : Set T.surface.carrier :=
  ⋃ i, range (T.curve c i)

/-- The union of the curves of colour `c` of a trisection diagram whose surface is `S`, as a set
of points of `S`. -/
def Diagram.systemOn (T : Diagram) {S : Manifold.OrientedManifold.{0} (𝓡 2)} (h : T.surface = S)
    (c : Fin 3) : Set S.carrier :=
  h ▸ T.system c

/-- The trisection diagrams `T` and `T'` are **diffeomorphic**: an orientation preserving
diffeomorphism of the surfaces carries the curves of each colour to those of the same colour. The
curves of a colour then correspond one by one (`Checks.Trisection.isDiffeomorphic_iff`).

See more: ccc-4-manifold-invariants p.27
Convention: the diffeomorphism preserves orientation, as it must for oriented diagrams; the curves of a colour are an unordered set of unoriented curves, so that it is enough to compare their unions. -/
def IsDiffeomorphic (T T' : Diagram) : Prop :=
  ∃ φ : T.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ T'.surface.carrier,
    T.surface.orientation.Preserves T'.surface.orientation φ ∧
      ∀ c, φ '' T.system c = T'.system c

/-- The trisection diagrams `T` and `T'` are **isotopic**: they have the same oriented surface,
and on it a smooth family of systems of embedded curves, disjoint in each colour at every time,
joins the curves of `T` to those of `T'`.

See more: ccc-4-manifold-invariants p.27
Convention: the surfaces are equal as oriented manifolds, and a diffeomorphism of diagrams is the separate relation `Trisection.IsDiffeomorphic`; the isotopy is smooth, and curves of different colours may meet in any way during it. -/
def IsIsotopic (T T' : Diagram) : Prop :=
  ∃ (h : T'.surface = T.surface) (F : Fin 3 → Fin T.genus → ℝ → Circle → T.surface.carrier),
    (∀ c i, ContMDiff (𝓘(ℝ).prod (𝓡 1)) (𝓡 2) ∞ fun p : ℝ × Circle => F c i p.1 p.2) ∧
    (∀ c i, ∀ t ∈ Icc (0 : ℝ) 1, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (F c i t)) ∧
    (∀ c, ∀ t ∈ Icc (0 : ℝ) 1, Pairwise fun i j => Disjoint (range (F c i t)) (range (F c j t))) ∧
    (∀ c, ⋃ i, range (F c i 0) = T.system c) ∧
    ∀ c, ⋃ i, range (F c i 1) = T'.systemOn h c

/-- The trisection diagram `T'` is obtained from `T` by a **handle slide**: it has the same
oriented surface and the same curves, except that the curve `i` of one colour `c` is replaced by a
curve which bounds, with it and with another curve `j` of that colour, a pair of pants that meets no
further curve of that colour.  So one colour changes by a handleslide of Heegaard diagrams and the
others stay: `ComplementaryLemmas.TrisectionMoves.isHandleSlide_iff`.  Such a pair of pants is the part of
a ribbon neighbourhood of the two curves and an arc between them that lies between the curves and
the band sum: `Trisection.isHandleSlide_iff_ribbon`.

See more: ccc-4-manifold-invariants p.29
Convention: any colour may be slid, as the source's `α` stands for any of them; the pair of pants is the image of the disc with two holes under a map that is a local diffeomorphism and injective on it, its holes going to the two old curves and its outer circle to the band sum. -/
def IsHandleSlide (T T' : Diagram) : Prop :=
  ∃ (h : T'.surface = T.surface) (c : Fin 3) (i j : Fin T.genus) (P : ℂ → T.surface.carrier),
    i ≠ j ∧ (∀ c', c' ≠ c → T'.systemOn h c' = T.system c') ∧
    IsLocalDiffeomorphOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ P (Manifold3.discWithHoles 2) ∧
    InjOn P (Manifold3.discWithHoles 2) ∧
    P '' sphere (0 : ℂ) (1 / 4) = range (T.curve c i) ∧
    P '' sphere (1 : ℂ) (1 / 4) = range (T.curve c j) ∧
    (∀ l, l ≠ i → l ≠ j → Disjoint (P '' Manifold3.discWithHoles 2) (range (T.curve c l))) ∧
    T'.systemOn h c = (⋃ (l) (_ : l ≠ i), range (T.curve c l)) ∪ P '' sphere (0 : ℂ) 3

/-- The trisection diagram `T` is a **standard stabilising diagram**: up to an orientation
preserving diffeomorphism it is the diagram of genus three of the 4-sphere drawn in the figure
(`isStandardStabilising_iff_exists_diffeomorph`, where the curves of the figure are written out).
Every colour has one curve in each of three blocks with disjoint curves.  In the block `b` the
curves of the colours `b + 1` and `b + 2` bound an annulus, and the curve of colour `b` meets this
annulus in one arc across it.

See more: ccc-4-manifold-invariants p.29
Convention: the figure is read up to diffeomorphism; the blocks are numbered by the colour of the curve that crosses the two parallel ones. -/
def IsStandardStabilising (T : Diagram) : Prop :=
  T.genus = 3 ∧ ∃ e : Fin 3 → (Fin 3 ≃ Fin T.genus),
    (∀ b b' c c', b ≠ b' →
      Disjoint (range (T.curve c (e c b))) (range (T.curve c' (e c' b')))) ∧
    ∀ b, ∃ A : Circle × ℝ → T.surface.carrier,
      IsLocalDiffeomorphOn ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) ∞ A (univ ×ˢ Icc (0 : ℝ) 1) ∧
      InjOn A (univ ×ˢ Icc (0 : ℝ) 1) ∧
      range (fun u => A (u, 0)) = range (T.curve (b + 1) (e (b + 1) b)) ∧
      range (fun u => A (u, 1)) = range (T.curve (b + 2) (e (b + 2) b)) ∧
      A '' (univ ×ˢ Icc (0 : ℝ) 1) ∩ range (T.curve b (e b b)) = A '' ({1} ×ˢ Icc (0 : ℝ) 1) ∧
      ∀ b' c, b' ≠ b → Disjoint (A '' (univ ×ˢ Icc (0 : ℝ) 1)) (range (T.curve c (e c b')))

/-- The trisection diagram `T'` is a **stabilisation** of `T`: the connected sum of `T` and a
standard stabilising diagram along discs that meet no curve.  The two surfaces without the
closed discs of radius `1 / 2` are glued by `z ↦ z⁻¹` on the annuli `1 / 2 < ‖z‖ < 2`.  This is the
connect sum along the boundary circles of two removed discs
(`Checks.Trisection.isStabilisation_iff`).

See more: ccc-4-manifold-invariants p.29
See more: ccc-4-manifold-invariants p.27
Convention: the connected sum is described up to diffeomorphism, by maps of the two punctured surfaces onto open parts of the new surface that respect the orientations; the discs are charts of the plane, the inversion of which preserves orientation. -/
def IsStabilisation (T T' : Diagram) : Prop :=
  ∃ (T₀ : Diagram) (e : ℂ → T.surface.carrier) (e₀ : ℂ → T₀.surface.carrier)
    (f : T.surface.carrier → T'.surface.carrier) (f₀ : T₀.surface.carrier → T'.surface.carrier),
    IsStandardStabilising T₀ ∧
    Topology.IsOpenEmbedding e ∧ IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ e ∧
    Topology.IsOpenEmbedding e₀ ∧ IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ e₀ ∧
    (∀ c, Disjoint (e '' closedBall 0 2) (T.system c)) ∧
    (∀ c, Disjoint (e₀ '' closedBall 0 2) (T₀.system c)) ∧
    IsLocalDiffeomorphOn (𝓡 2) (𝓡 2) ∞ f (e '' closedBall 0 (1 / 2))ᶜ ∧
    IsLocalDiffeomorphOn (𝓡 2) (𝓡 2) ∞ f₀ (e₀ '' closedBall 0 (1 / 2))ᶜ ∧
    (∀ x ∉ e '' closedBall 0 (1 / 2),
      T.surface.orientation.PreservesAt T'.surface.orientation f x) ∧
    (∀ x ∉ e₀ '' closedBall 0 (1 / 2),
      T₀.surface.orientation.PreservesAt T'.surface.orientation f₀ x) ∧
    InjOn f (e '' closedBall 0 (1 / 2))ᶜ ∧ InjOn f₀ (e₀ '' closedBall 0 (1 / 2))ᶜ ∧
    f '' (e '' closedBall 0 (1 / 2))ᶜ ∪ f₀ '' (e₀ '' closedBall 0 (1 / 2))ᶜ = univ ∧
    (∀ z : ℂ, 1 / 2 < ‖z‖ → ‖z‖ < 2 → f (e z) = f₀ (e₀ z⁻¹)) ∧
    (∀ x ∉ e '' closedBall 0 (1 / 2), ∀ y ∉ e₀ '' closedBall 0 (1 / 2), f x = f₀ y →
      ∃ z : ℂ, 1 / 2 < ‖z‖ ∧ ‖z‖ < 2 ∧ e z = x ∧ e₀ z⁻¹ = y) ∧
    ∀ c, T'.system c = f '' T.system c ∪ f₀ '' T₀.system c

/-- One **trisection move** leads from `T` to `T'`: a handle slide, a stabilisation or a
destabilisation, which is the inverse of a stabilisation.

See more: ccc-4-manifold-invariants p.29
Convention: diffeomorphisms and isotopies are no moves; a relation up to them names them beside `IsMove`. -/
def IsMove (T T' : Diagram) : Prop :=
  IsHandleSlide T T' ∨ IsStabilisation T T' ∨ IsStabilisation T' T

end Trisection
