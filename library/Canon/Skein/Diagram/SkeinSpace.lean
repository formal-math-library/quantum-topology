/-
The maps between the skein space of diagrams and the skein module of framed links.
-/
import Canon.Skein.BasicDiagrams
import Canon.Skein.DiagramSkeinSpace
import Canon.Skein.HalfFramed
import Canon.Skein.Realization

/-!
# Diagrams and framed links in an `I`-bundle

Let `p : M → F` be the projection of an oriented three-manifold which is an `I`-bundle over the
surface `F`.  Fix a unit `Ā` of the coefficients and put `A = -Ā²`.  Diagrams go to framed links
by the blackboard framing; framed links go back by a regular projection, weighted by the half
twists which their framing has beyond the blackboard framing of the projection.

## Main definitions

* `Kauffman.IsBlackboardLink o p D L`: `L` is a blackboard-framed link of the link diagram `D`.
* `Kauffman.IsDiagramRealization o p R Ā g`: the linear map `g` from `SD(F; R, A)` to the skein
  module of framed links sends every basic diagram to the class of its blackboard-framed link.
* `Kauffman.HalfTwists o n c c'`: `n` positive half twists turn the class `c` into `c'`.
* `Kauffman.InverseRealization o p`: a diagram and a number of half twists for each link class.
* `Kauffman.InverseRealization.toSkeinSpace`: the linear map `L ↦ (Ā³)ⁿ D_L`.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Kauffman

open Skein Skein.HalfSkeinModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The framed link `L` is a blackboard-framed link of the link diagram `D`: some parametrisation
`P` of `D`, with the same curves, the same vertices and the same marked pairs of corners, has
`L` as a framed link (`Diagram.MarkedDiagram.IsRealization`), so that the bands of `L` are
parallel to the surface and the marks say which branch is on top. -/
def IsBlackboardLink (o : Manifold.Orientation I M) (p : M → F)
    (D : SurfaceDiagram (∅ : Set F)) (L : HalfSkeinModule.Link I M) : Prop :=
  ∃ (n : ℕ) (P : Diagram.MarkedDiagram (𝓡∂ 2) F n),
    D.carrier = (⋃ k, Set.range (P k)) ∧
    D.crossings = {x | ∃ i j s t, P i s = x ∧ P j t = x ∧ ¬ Diagram.SameParam i j s t} ∧
    (∀ i j s t, P i s = P j t → ¬ Diagram.SameParam i j s t →
      ∃ e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)),
        SurfaceDiagram.IsSmoothChart (𝓡 2) e ∧ P i s ∈ e.source ∧
        D.mark (P i s) =
          ((fun q => 0 < e q 0 * e q 1 : F → Prop) : Filter.Germ (𝓝 (P i s)) Prop) ∧
        ∀ᶠ τ in 𝓝 (0 : ℝ), e (P i (s + P.aheadSign i s * τ)) = !₂[τ, 0] ∧
          e (P j (t + P.aheadSign j t * τ)) = !₂[0, τ]) ∧
    P.IsRealization o p (L : Set M)

/-- The linear map `g : SD(F; R, A) → S̄(M; R, Ā)` is the **blackboard-framing realization** of
diagrams: it sends the class of each basic diagram `γ`, one without vertices and without trivial
components, to the class of `γ^fr`, the curves of `γ` with the blackboard framing, whose bands
may be annuli or Möbius bands.  The classes of the basic diagrams form a basis of
`SD(F; R, A)`, and for an oriented `I`-bundle exactly one map has this property
(`Kauffman.existsUnique_isDiagramRealization`), the map `Kauffman.diagramRealization`.

See more: przytycki-skein-modules-handbook p.28
See more: przytycki-fundamentals-kbsm p.11
See more: przytycki-skein-modules-handbook p.28
See more: przytycki-fundamentals-kbsm p.11
Convention: the map is given by its values on the basic diagrams; `A = -Ā²`. If `p` is not the projection of an `I`-bundle with a zero section, no diagram has a framed link and every linear map has the property. -/
def IsDiagramRealization (o : Manifold.Orientation I M) (p : M → F) (R : Type*) [CommRing R]
    (Ab : Rˣ)
    (g : diagramSkeinSpace R (crossingUnit Ab) F →ₗ[R] HalfSkeinModule o R Ab) : Prop :=
  ∀ γ ∈ basicDiagrams F, ∀ L : HalfSkeinModule.Link I M, IsBlackboardLink o p γ L →
    g (diagramSkeinSpace.mk R (crossingUnit Ab) γ) = HalfSkeinModule.mk o R Ab L

/-- The class `c'` of framed links is reached from the class `c` by `n` positive half twists,
negative `n` meaning that half twists are removed. -/
inductive HalfTwists (o : Manifold.Orientation I M) : ℤ → HalfSkeinModule.LinkClass I M → HalfSkeinModule.LinkClass I M → Prop
  /-- No twist. -/
  | refl (c : HalfSkeinModule.LinkClass I M) : HalfTwists o 0 c c
  /-- One more half twist. -/
  | add {n : ℤ} {c : HalfSkeinModule.LinkClass I M} {L L' : HalfSkeinModule.Link I M} :
      HalfTwists o n c L.classOf → IsHalfTwist o L L' → HalfTwists o (n + 1) c L'.classOf
  /-- One half twist fewer. -/
  | remove {n : ℤ} {c : HalfSkeinModule.LinkClass I M} {L L' : HalfSkeinModule.Link I M} :
      HalfTwists o n c L.classOf → IsHalfTwist o L' L → HalfTwists o (n - 1) c L'.classOf

/-- The data of the map from framed links back to diagrams: for each isotopy class `c` of framed
links, the marked diagram `D_c` of a regular projection and the number `2 t(c)` of positive half
twists which must be added to the blackboard framing of `D_c` to obtain the framing of `c`.

See more: przytycki-skein-modules-handbook p.30
See more: przytycki-skein-modules-handbook p.30
Convention: a regular projection of a representative is recorded by its diagram: the blackboard-framed link of the diagram differs from the class by half twists only. -/
structure InverseRealization (o : Manifold.Orientation I M) (p : M → F) where
  /-- The diagram of a regular projection of a link class. -/
  diagram : HalfSkeinModule.LinkClass I M → SurfaceDiagram (∅ : Set F)
  /-- Twice the number of twists. -/
  halfTwists : HalfSkeinModule.LinkClass I M → ℤ
  /-- The link is the blackboard-framed link of its diagram with this many half twists added. -/
  exists_blackboard : ∀ c, ∃ L : HalfSkeinModule.Link I M, IsBlackboardLink o p (diagram c) L ∧
    HalfTwists o (halfTwists c) L.classOf c

/-- The linear map `ĥ : R L̄^fr → SD(F; R, A)`, `L ↦ (-A³)^{t(L)} D_L`: the unit `Ā³` is the
square root of `-A³` for `A = -Ā²`, and it is taken to the power of the number of half twists.

See more: przytycki-skein-modules-handbook p.30
See more: przytycki-skein-modules-handbook p.30
Convention: `(-A³)^{1/2} = Ā³`, which makes the half-twist relation `L_{1/2} = Ā³ L` hold. -/
def InverseRealization.toSkeinSpace {o : Manifold.Orientation I M} {p : M → F}
    (Φ : InverseRealization o p) (R : Type*) [CommRing R] (Ab : Rˣ) :
    (HalfSkeinModule.LinkClass I M →₀ R) →ₗ[R] diagramSkeinSpace R (crossingUnit Ab) F :=
  Finsupp.linearCombination R fun c =>
    (((Ab * Ab * Ab) ^ Φ.halfTwists c : Rˣ) : R) •
      diagramSkeinSpace.mk R (crossingUnit Ab) (Φ.diagram c)

end Kauffman
