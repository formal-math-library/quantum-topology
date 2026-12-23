import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.DiscTangle
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.HalfTurns
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.Shadow

/-!
# Changes of a diagram inside disjoint discs

Two links differ by a change in some disjoint discs of windows when their diagrams agree outside
smaller discs and, over each disc, both have no crossing and join the points of the rim in the
same way, the second without circles. A function with the laws of the bracket changes under it by
a factor that depends on the circles and on the half turns alone.
-/

noncomputable section

open Set Filter Function Bundle Topology
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {o : ManifoldOrientation J M} {p : M → F}

namespace FibreWindow

/-- The points of the surface in the closed disc of radius `r` of a window. -/
def closedDisc (W : FibreWindow I o p) (r : ℝ) : Set F :=
  W.base '' {z | z.1 ^ 2 + z.2 ^ 2 ≤ r ^ 2}

/-- Over the window the link is two branches over the axes, the one over the first axis higher
at the centre. -/
def IsCrossingWindow (W : FibreWindow I o p) (L : FramedLink J M) : Prop :=
  ∃ h₁ h₂ : ℝ → ℝ, Continuous h₁ ∧ Continuous h₂ ∧ h₂ 0 < h₁ 0 ∧
    L.image ∩ p ⁻¹' range W.base =
      W.space '' ({q | q 1 = 0 ∧ q 2 = h₁ (q 0)} ∪ {q | q 0 = 0 ∧ q 2 = h₂ (q 1)})

/-- Over the unit disc of the window both links have no crossing and cross the rim transversally,
they join the points of the rim alike, and the second has no circle there. -/
structure IsTangleChange (W : FibreWindow I o p) (L L' : FramedLink J M) : Prop where
  simple : W.IsSimpleOverDisc L
  simple' : W.IsSimpleOverDisc L'
  transverse : W.IsTransverseToRim L
  transverse' : W.IsTransverseToRim L'
  pairing : ∀ y ∈ W.rim L, ∀ z ∈ W.rim L, ∀ y' ∈ W.rim L', ∀ z' ∈ W.rim L',
    p y = p y' → p z = p z' → (W.IsJoined L y z ↔ W.IsJoined L' y' z')
  circles : W.discCircles L' = 0

end FibreWindow

namespace FramedLink

/-- The second link comes from the first by changing its diagram inside disjoint discs, without
changing the pairings of the rims. -/
structure IsDiscChange {k : ℕ} (W : Fin k → FibreWindow I o p) (L L' : FramedLink J M) : Prop where
  disjoint : Pairwise (Disjoint on fun j => (W j).closedDisc 1)
  shadow : ∃ r : ℝ, r ^ 2 < 1 ∧ p '' L.image \ ⋃ j, (W j).closedDisc r =
    p '' L'.image \ ⋃ j, (W j).closedDisc r
  crossings : L.shadowCrossings p = L'.shadowCrossings p
  order : ∀ x ∈ L.shadowCrossings p, ∃ U : FibreWindow I o p,
    U.base 0 = x ∧ U.IsCrossingWindow L ∧ U.IsCrossingWindow L'
  tangle : ∀ j, (W j).IsTangleChange L L'

variable {R : Type*} [CommRing R]

variable (I) in
/-- The factor of a change in discs: one loop value for each circle and one framing value for each
full turn. -/
def changeFactor (A : Rˣ) (w : Skein.TurnForms o) {k : ℕ} (W : Fin k → FibreWindow I o p)
    (L L' : FramedLink J M) : R :=
  (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) ^ (∑ j, (W j).discCircles L) *
    ↑((-(A ^ 3)) ^ ((Skein.halfTurns I w p L - Skein.halfTurns I w p L') / 2) : Rˣ)

variable {G : Type*} [AddCommGroup G] [Module R G]

variable (I) in
/-- A function of crossingless links changes by the factor of each change in discs inside the
given set. -/
def IsBracketBaseOn (A : Rˣ) (w : Skein.TurnForms o) (p : M → F) (U : Set F)
    (b : FramedLink J M → G) : Prop :=
  ∀ ⦃k : ℕ⦄ (W : Fin k → FibreWindow I o p) (L L' : FramedLink J M),
    (∀ j, (W j).closedDisc 1 ⊆ U) →
    L.IsRegularShadow I p → L'.IsRegularShadow I p → L.shadowCrossings p = ∅ →
    IsDiscChange W L L' → b L = changeFactor I A w W L L' • b L'

variable (I) in
/-- A function of crossingless links changes by the factor of each change in discs. -/
abbrev IsBracketBase (A : Rˣ) (w : Skein.TurnForms o) (p : M → F) (b : FramedLink J M → G) :
    Prop :=
  IsBracketBaseOn I A w p Set.univ b

end FramedLink

end Canon
