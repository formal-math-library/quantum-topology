import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.Shadow
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.Window
import Canon.Other.Proofs.Lemmas.Skein.IsotopyFamily

/-!
# Moves of framed links inside one window of the surface

A window move is an isotopy through links over interior points that changes the link only at
parameters which stay over a compact part of one window. A regular shadow is a property of the set
of points of the link.
-/

noncomputable section

open Set Filter Function Bundle
open scoped Manifold ContDiff

namespace Canon.FramedLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]

variable {o : ManifoldOrientation J M} {p : M → F}

/-- The link `L'` comes from `L` by an isotopy over interior points of the surface which, at each
parameter, either rests or stays over a fixed compact part of the window `W`. -/
def IsWindowMoveWith (W : FibreWindow I o p) (L L' : FramedLink J M) : Prop :=
  ∃ (K : Set F) (Φ : Fin L.numComponents → ℝ × ℝ → TangentBundle J M)
    (e : Fin L.numComponents ≃ Fin L'.numComponents),
    IsCompact K ∧ K ⊆ range W.base ∧ IsSmoothFamily Φ ∧ (∀ i t, Φ i (0, t) = L.band i t) ∧
    (∀ i t, Φ i (1, t) = L'.band (e i) t) ∧ (∀ i a t, J.IsInteriorPoint (Φ i (a, t)).proj) ∧
    ∀ i t, (∀ a, Φ i (a, t) = L.band i t) ∨ ∀ a, p (Φ i (a, t)).proj ∈ K

variable (I) in
/-- A move inside some window. -/
def IsWindowMove (o : ManifoldOrientation J M) (p : M → F) (L L' : FramedLink J M) : Prop :=
  ∃ W : FibreWindow I o p, IsWindowMoveWith W L L'

variable {L L' : FramedLink J M}

omit [FiniteDimensional ℝ E'] in
/-- Regularity of the shadow only depends on the points of the link. -/
theorem IsRegularShadow.of_image_eq [T2Space M] (hp : ContMDiff J I ∞ p)
    (h : L.IsRegularShadow I p) (himg : L'.image = L.image) : L'.IsRegularShadow I p :=
  h.of_image_subset hp himg.subset

end Canon.FramedLink
