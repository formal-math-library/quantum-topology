/-
The branched double cover of a triangulated surface along the doubled oriented dual graph.
-/
import Canon.Surface.IdealTriangulation
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# The branched double cover carrying the doubled oriented dual graph

For a surface `S` with an ideal triangulation `T` this file constructs the surface `Ŝ`, its
projection to `S` and the covering involution.

Over one triangle `Ŝ` is a hexagon: the pairs `(x, u)` of a point of the triangle and a complex
number with `u ^ 2 = s x`, where `s` is twice the cube of the affine coordinate of the triangle
that vanishes at the barycentre.  So `u` is, up to a factor, the cube of a local coordinate at
the centre of the hexagon.  The six half-edges of the doubled dual graph in the hexagon are the
points where `u` is imaginary; they point away from the centre where `0 < u.im` and towards it
where `u.im < 0`.  Two hexagons are glued over two glued sides by `u ↦ conj u`, so that a
half-edge which leaves one centre enters the next one.

## Main definitions

* `Surface.IdealTriangulation.BranchedDoubleCover`: the surface `Ŝ`.
* `Surface.IdealTriangulation.BranchedDoubleCover.proj`: the projection `Ŝ → S`.
* `Surface.IdealTriangulation.BranchedDoubleCover.involution`: the involution `τ`.
* `Surface.IdealTriangulation.BranchedDoubleCover.outgoing`, `incoming`: the oriented half-edges
  of `Γ̂` at the centre of a hexagon.
-/

noncomputable section

open ComplexConjugate

namespace Surface

/-- Twice the cube of the affine coordinate `x 0 + ζ x 1 + ζ ^ 2 x 2` of the triangle, `ζ` the
primitive cube root of unity of positive imaginary part. -/
def hexagonSq (x : idealTriangle) : ℂ :=
  ⟨(3 * (x : Fin 3 → ℝ) 0 - 1) * (3 * (x : Fin 3 → ℝ) 1 - 1) * (3 * (x : Fin 3 → ℝ) 2 - 1),
    -(3 * √3) * (((x : Fin 3 → ℝ) 0 - (x : Fin 3 → ℝ) 1) *
      ((x : Fin 3 → ℝ) 1 - (x : Fin 3 → ℝ) 2) * ((x : Fin 3 → ℝ) 2 - (x : Fin 3 → ℝ) 0))⟩

/-- The hexagon over the ideal triangle: the pairs of a point and a square root of
`Surface.hexagonSq` there. -/
def hexagon : Set (idealTriangle × ℂ) :=
  {p | p.2 ^ 2 = hexagonSq p.1}

variable {F E : Type*}

/-- The relation which glues the hexagons: their points lie over glued points of the triangles
and their square roots are conjugate. -/
def HexagonGlued (side : F → Fin 3 → E) (p q : (_ : F) × hexagon) : Prop :=
  SideGlued side ⟨p.1, p.2.1.1⟩ ⟨q.1, q.2.1.1⟩ ∧ q.2.1.2 = conj p.2.1.2

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] (T : IdealTriangulation S F E)

/-- The **branched double cover** `Ŝ` of a surface `S` with an ideal triangulation `T` along
the dual graph `Γ`, as the thickening of the oriented graph `Γ̂` in which every edge of `Γ` is
replaced by two oppositely oriented edges.  It is glued from one hexagon for every face.  The
hexagon is the double cover of the triangle branched at the barycentre, and in it the six
half-edges of `Γ̂` point alternately away from the centre and towards it.  Hexagons are glued
over glued sides so that the orientations of the edges of `Γ̂` continue.

See more: bonahon-liu-quantum-teichmuller-representations p.7
See more: bonahon-liu-quantum-teichmuller-representations p.7
Convention: sides may stay unglued, as `Surface.IdealTriangulation` allows; the edges of `Γ` and `Γ̂` at such a side end on it. -/
def BranchedDoubleCover : Type _ :=
  Quot (HexagonGlued T.side)

namespace BranchedDoubleCover

variable {T}

instance : TopologicalSpace T.BranchedDoubleCover :=
  inferInstanceAs (TopologicalSpace (Quot (HexagonGlued T.side)))

variable (T) in
/-- The point of `Ŝ` given by a point of the hexagon over the face `f`. -/
def mk (f : F) (p : hexagon) : T.BranchedDoubleCover :=
  Quot.mk _ ⟨f, p⟩

variable (T) in
/-- The natural projection `p : Ŝ → S` of the branched double cover: it forgets the square
root.  It maps the half-edges of `Γ̂` onto those of `Γ`, two to one away from the centres.

See more: bonahon-liu-quantum-teichmuller-representations p.7
See more: bonahon-liu-quantum-teichmuller-representations p.7 -/
def proj : C(T.BranchedDoubleCover, S) :=
  ⟨Quot.lift (fun p : (_ : F) × hexagon => T.faceMap p.1 p.2.1.1)
      (fun _ _ h => congrArg T.toHomeomorph (Quot.sound h.1)),
    continuous_quot_lift _ <| continuous_sigma fun _ =>
      (T.toHomeomorph.continuous.comp (continuous_quot_mk.comp continuous_sigmaMk)).comp
        (continuous_fst.comp continuous_subtype_val : Continuous fun p : hexagon => p.1.1)⟩

/-- The change of sign of the square root on the hexagon. -/
def negRoot (p : hexagon) : hexagon :=
  ⟨(p.1.1, -p.1.2), show (-p.1.2) ^ 2 = hexagonSq p.1.1 by rw [neg_sq]; exact p.2⟩

variable (T) in
/-- The change of sign of the square root on the glued hexagons, as a continuous map. -/
def negMap : C(T.BranchedDoubleCover, T.BranchedDoubleCover) :=
  ⟨Quot.map (fun p => ⟨p.1, negRoot p.2⟩)
      (fun a _ h => ⟨h.1, (congrArg Neg.neg h.2).trans (map_neg conj a.2.1.2).symm⟩),
    continuous_quot_lift _ <| continuous_quot_mk.comp <| continuous_sigma fun _ =>
      continuous_sigmaMk.comp <| Continuous.subtype_mk
        ((continuous_fst.comp continuous_subtype_val).prodMk
          (continuous_snd.comp continuous_subtype_val).neg) _⟩

/-- Changing the sign twice is the identity. -/
theorem negMap_negMap (y : T.BranchedDoubleCover) : negMap T (negMap T y) = y :=
  Quot.inductionOn y fun p => congrArg (Quot.mk _)
    (Sigma.ext rfl (heq_of_eq (Subtype.ext (Prod.ext rfl (neg_neg p.2.1.2)))))

variable (T) in
/-- The covering involution `τ` of the branched double cover: it changes the sign of the square
root, so it fixes the centres of the hexagons and exchanges the two edges of `Γ̂` over an edge
of `Γ`.

See more: bonahon-liu-quantum-teichmuller-representations p.7
See more: bonahon-liu-quantum-teichmuller-representations p.7 -/
def involution : T.BranchedDoubleCover ≃ₜ T.BranchedDoubleCover where
  toFun := negMap T
  invFun := negMap T
  left_inv := negMap_negMap
  right_inv := negMap_negMap
  continuous_toFun := (negMap T).continuous
  continuous_invFun := (negMap T).continuous

variable (T) in
/-- The union of the three half-edges of `Γ̂` which leave the centre of the hexagon over `f`. -/
def outgoing (f : F) : Set T.BranchedDoubleCover :=
  mk T f '' {p | p.1.2.re = 0 ∧ 0 < p.1.2.im}

variable (T) in
/-- The union of the three half-edges of `Γ̂` which enter the centre of the hexagon over `f`. -/
def incoming (f : F) : Set T.BranchedDoubleCover :=
  mk T f '' {p | p.1.2.re = 0 ∧ p.1.2.im < 0}

end BranchedDoubleCover

end IdealTriangulation

end Surface
