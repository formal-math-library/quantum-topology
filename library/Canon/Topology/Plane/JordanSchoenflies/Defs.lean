import Canon.Topology.Plane.JordanCurve

/-!
# Statements on the way to the Schoenflies theorem

This file proves nothing. It formulates, as propositions, the intermediate results from which the
Jordan curve theorem and the Schoenflies theorem are assembled; the proofs are in the files that
import it.

* `LogCrit` and `Crossing`, a criterion by logarithms and a lemma on crossing paths, lead to the
  Jordan curve theorem `JCT`.
* `Theta` says how a crosscut divides the inside of a curve, and `Access` provides enough points
  of the curve at which polygonal crosscuts can end.
* `Cx` is a matching pair of cell decompositions, of the closed inside of a curve and of the closed
  square. `CutInd`, `SplitStep` and `Mesh` serve to make the cells small.
* `Schoen` is the result of passing to the limit: a homeomorphism from the curve to the boundary of
  the square extends to the closed insides.
-/

noncomputable section

open Set Topology Metric

namespace Schoenflies

/-! ### Polygonal sets and the model square -/

/-- `Q` is polygonal if it is the union of a finite family of segments. -/
def IsPoly (Q : Set ℂ) : Prop :=
  ∃ S : Finset (ℂ × ℂ), Q = ⋃ s ∈ S, segment ℝ s.1 s.2

/-- The model curve: all points whose coordinates have maximal absolute value `1`. It bounds the
square with corners `±1 ± i`. -/
def Sq : Set ℂ :=
  {z | max |z.re| |z.im| = 1}

/-- What is needed about the model curve: it is a Jordan curve, it is polygonal, and it has the
open square as its inside. -/
def SqFacts : Prop :=
  IsJordan Sq ∧ IsPoly Sq ∧ ins Sq = {z | max |z.re| |z.im| < 1}

/-! ### How curves separate the plane -/

/-- The logarithm criterion: for a compact set `X` and a point `z` outside it, `z` is not in the
inside of `X` if and only if `w ↦ w - z` has a continuous logarithm on `X`. -/
def LogCrit : Prop :=
  ∀ (X : Set ℂ) (z : ℂ), IsCompact X → z ∉ X →
    (z ∉ ins X ↔
      ∃ ℓ : ℂ → ℂ, ContinuousOn ℓ X ∧ ∀ x ∈ X, Complex.exp (ℓ x) = x - z)

/-- The crossing lemma: two paths in a rectangle, one joining the left side to the right and the
other the bottom to the top, have a point in common. -/
def Crossing : Prop :=
  ∀ (x₀ x₁ y₀ y₁ : ℝ) (f g : unitInterval → ℂ), Continuous f → Continuous g →
    (∀ r, (f r).re ∈ Icc x₀ x₁ ∧ (f r).im ∈ Icc y₀ y₁ ∧
      (g r).re ∈ Icc x₀ x₁ ∧ (g r).im ∈ Icc y₀ y₁) →
    (f 0).re = x₀ → (f 1).re = x₁ → (g 0).im = y₀ → (g 1).im = y₁ →
    ∃ r r', f r = g r'

/-- The Jordan curve theorem. The inside of a Jordan curve is open and connected, the outside is
connected, and both have the whole curve as frontier. -/
def JCT : Prop :=
  ∀ Γ, IsJordan Γ →
    IsOpen (ins Γ) ∧
      IsConnected (ins Γ) ∧
      IsConnected (Γᶜ \ ins Γ) ∧
      frontier (ins Γ) = Γ ∧
      frontier (Γᶜ \ ins Γ) = Γ

/-- The lemma on theta curves. Any two distinct points of a Jordan curve separate it into two arcs.
If a crosscut joins the points, then adding it to either arc gives a Jordan curve. These two curves
have disjoint insides, which together with the crosscut without its ends fill the inside of the
given curve. Moreover, a point of an arc other than its ends that is accessible for the given
curve is accessible for the new one. -/
def Theta : Prop :=
  (∀ Γ p q, IsJordan Γ → p ∈ Γ → q ∈ Γ → p ≠ q → ∃ U V, IsSplit Γ U V p q) ∧
    ∀ Γ T U V p q, IsJordan Γ → IsCrosscut Γ T p q → IsSplit Γ U V p q →
      IsJordan (U ∪ T) ∧
        IsJordan (V ∪ T) ∧
        Disjoint (ins (U ∪ T)) (ins (V ∪ T)) ∧
        ins Γ = ins (U ∪ T) ∪ ins (V ∪ T) ∪ (T \ {p, q}) ∧
        ∀ z ∈ U, z ≠ p → z ≠ q → Accessible Γ z → Accessible (U ∪ T) z

/-- Three facts on accessible points of a Jordan curve: they can be found near every point of the
curve while avoiding a given finite set; any two different ones are the ends of a polygonal
crosscut; and every point around which the curve lies in a polygonal set is one of them. -/
def Access : Prop :=
  ∀ Γ, IsJordan Γ →
    (∀ z ∈ Γ, ∀ η > 0, ∀ S : Finset ℂ,
      ∃ w ∈ Γ, dist w z < η ∧ w ∉ S ∧ Accessible Γ w) ∧
    (∀ p ∈ Γ, ∀ q ∈ Γ, p ≠ q → Accessible Γ p → Accessible Γ q →
      ∃ T, IsPoly T ∧ IsCrosscut Γ T p q) ∧
    ∀ z ∈ Γ, (∃ ρ > 0, ∃ R, IsPoly R ∧ Γ ∩ ball z ρ ⊆ R) → Accessible Γ z

/-! ### Cutting into small cells -/

/-- On the inside of `J` the function `f` is either bounded above by `δ` or bounded below by
`-δ`. -/
def OneSided (J : Set ℂ) (f : ℂ → ℝ) (δ : ℝ) : Prop :=
  (∀ w, w ∈ ins J → f w ≤ δ) ∨ (∀ w, w ∈ ins J → -δ ≤ f w)

/-- The induction behind cutting along a line. There is a measure of curves by natural numbers such
that every Jordan curve whose inside leaves the strip of half width `δ` about the line on both sides
has a crosscut within the line for which the measures of the two resulting curves add up to less
than that of the curve itself. -/
def CutInd : Prop :=
  ∀ (v : ℂ) (t η : ℝ), ‖v‖ = 1 → 0 < η →
    ∃ μ : Set ℂ → ℕ, ∀ Γ, IsJordan Γ → ¬ OneSided Γ (fun z => (v * z).re + t) η →
      ∃ p q, IsCrosscut Γ (segment ℝ p q) p q ∧
        (v * p).re + t = 0 ∧ (v * q).re + t = 0 ∧
        ∀ U V, IsSplit Γ U V p q →
          μ (U ∪ segment ℝ p q) + μ (V ∪ segment ℝ p q) < μ Γ

/-- Matching cell decompositions of the closed inside of `C` and of the closed square. Each cell is
recorded as a pair consisting of its boundary curve on the side of `C` and that on the side of the
square. The map `h` identifies the two systems of edges, taking every boundary curve to its partner
and `C` to the boundary of the square. All edges are polygonal except those on `C`. -/
structure Cx (C : Set ℂ) where
  /-- The cells, each given by its two boundary curves. -/
  faces : Set (Set ℂ × Set ℂ)
  /-- The number of cells is finite. -/
  finite : faces.Finite
  /-- The map from the edges on the side of `C` to those in the square. -/
  h : ℂ → ℂ
  /-- Both boundary curves of a cell are Jordan curves. -/
  jordan : ∀ D ∈ faces, IsJordan D.1 ∧ IsJordan D.2
  /-- The closed inside of `C` is the union of the closed cells on its side. -/
  cover : ins C ∪ C = ⋃ D ∈ faces, ins D.1 ∪ D.1
  /-- The closed square is the union of the closed cells on its side. -/
  cover' : ins Sq ∪ Sq = ⋃ D ∈ faces, ins D.2 ∪ D.2
  /-- On both sides, an open cell is disjoint from all closed cells but its own. -/
  disj : ∀ D ∈ faces, ∀ E ∈ faces, D ≠ E →
    Disjoint (ins D.1) (ins E.1 ∪ E.1) ∧ Disjoint (ins D.2) (ins E.2 ∪ E.2)
  /-- `h` is continuous on the union of the edges. -/
  cont : ContinuousOn h (⋃ D ∈ faces, D.1)
  /-- `h` is injective on the union of the edges. -/
  inj : InjOn h (⋃ D ∈ faces, D.1)
  /-- `h` takes the first boundary curve of a cell onto the second. -/
  image : ∀ D ∈ faces, h '' D.1 = D.2
  /-- `C` is contained in the union of the edges, and its image is the boundary of the square. -/
  bdry : C ⊆ (⋃ D ∈ faces, D.1) ∧ h '' C = Sq
  /-- Outside `C` the edges lie in a polygonal set that meets `C` only finitely often. -/
  poly : ∃ R, IsPoly R ∧ (R ∩ C).Finite ∧ (⋃ D ∈ faces, D.1) ⊆ C ∪ R
  /-- The edges on the side of the square lie in a polygonal set. -/
  poly' : ∃ R, IsPoly R ∧ (⋃ D ∈ faces, D.2) ⊆ R

/-- `K'` is a refinement of `K`: all edges of `K` are still present, the two maps agree on them, and
every cell of `K'` is contained, on both sides, in one cell of `K`. -/
def Cx.Refines {C : Set ℂ} (K' : Cx C) (K : Cx C) : Prop :=
  (⋃ D ∈ K.faces, D.1) ⊆ (⋃ D ∈ K'.faces, D.1) ∧
    EqOn K'.h K.h (⋃ D ∈ K.faces, D.1) ∧
    ∀ E ∈ K'.faces, ∃ D ∈ K.faces, ins E.1 ⊆ ins D.1 ∧ ins E.2 ⊆ ins D.2

/-- How complexes arise. Every homeomorphism from the curve to the boundary of the square is the
edge map, along the curve, of some complex. Given polygonal crosscuts of the two sides of a cell
whose ends match, the complex has a refinement in which just this cell is replaced by the two parts
into which the crosscuts divide it. -/
def SplitStep : Prop :=
  ∀ (Γ : Set ℂ), IsJordan Γ →
    (∀ φ : ℂ → ℂ, ContinuousOn φ Γ → BijOn φ Γ Sq → ∃ K : Cx Γ, EqOn K.h φ Γ) ∧
    ∀ (K : Cx Γ), ∀ D ∈ K.faces, ∀ T T' U V p q, IsPoly T → IsPoly T' →
      IsCrosscut D.1 T p q → IsCrosscut D.2 T' (K.h p) (K.h q) → IsSplit D.1 U V p q →
      IsSplit D.2 (K.h '' U) (K.h '' V) (K.h p) (K.h q) ∧
        ∃ L : Cx Γ, L.Refines K ∧
          L.faces = (K.faces \ {D}) ∪ {(U ∪ T, K.h '' U ∪ T'), (V ∪ T, K.h '' V ∪ T')}

/-- Any complex can be refined until all closed cells, on both sides, have diameter at most a
prescribed positive number. -/
def Mesh : Prop :=
  ∀ (Γ : Set ℂ), IsJordan Γ → ∀ (K : Cx Γ), ∀ η > 0,
    ∃ L : Cx Γ, L.Refines K ∧
      ∀ D ∈ L.faces, diam (ins D.1 ∪ D.1) ≤ η ∧ diam (ins D.2 ∪ D.2) ≤ η

/-- The relative Schoenflies theorem: every homeomorphism from a Jordan curve to the boundary of the
square is the restriction of a continuous bijection from the closed inside of the curve to the
closed square. -/
def Schoen : Prop :=
  ∀ (Γ : Set ℂ), IsJordan Γ → ∀ φ : ℂ → ℂ, ContinuousOn φ Γ → BijOn φ Γ Sq →
    ∃ Φ : ℂ → ℂ,
      ContinuousOn Φ (ins Γ ∪ Γ) ∧ BijOn Φ (ins Γ ∪ Γ) (ins Sq ∪ Sq) ∧ EqOn Φ φ Γ

end Schoenflies
