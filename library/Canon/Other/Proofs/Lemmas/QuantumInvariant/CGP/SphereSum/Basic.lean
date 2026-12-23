import Canon.Other.Proofs.Lemmas.Manifold.SphereInversion
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Modification.MirroredBox
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.StraightRow
import Canon.Other.Proofs.QuantumInvariant.CGP.Triple

/-!
# Triples cut along a sphere

A triple cut along a separating sphere and capped by two balls gives two triples; cut along a
sphere that does not separate it gives one triple with two capped balls. The sphere is the sphere
of radius two in the chart of a capping ball, and the shell between the radii one and four is its
collar: the charts of the two balls differ there by the inversion in that sphere followed by the
mirror in height, which carries radial lines in the plane of the diagrams to such lines. The row
crosses the sphere below the centre in the chart of the first ball and above it in the second.

## Main definitions

* `Canon.sphereTurn`: the change of chart in the collar.
* `Canon.Skein.IsRadialRow`: a picture of strands on radial lines in the plane of the diagrams.
* `Canon.ColouredTriple.IsSphereSum`, `Canon.ColouredTriple.IsSelfSum`: a triple cut along a
  sphere.
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

open ModifiedStrand (mirror)

/-- The collar of the sphere of radius two: the shell between the radii one and four. -/
def collarShell : Set (EuclideanSpace ℝ (Fin 3)) := {v | 1 < ‖v‖ ∧ ‖v‖ < 4}

/-- The change of chart in the collar: the inversion in the sphere of radius two after the mirror
in height. -/
def sphereTurn (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (4 / ‖v‖ ^ 2) • mirror v

/-- The mirror in height keeps norms. -/
lemma norm_mirror (v : EuclideanSpace ℝ (Fin 3)) : ‖mirror v‖ = ‖v‖ := by
  simp [ModifiedStrand.mirror_apply_o, EuclideanSpace.norm_eq, Fin.sum_univ_three]

lemma norm_sphereTurn (v : EuclideanSpace ℝ (Fin 3)) : ‖sphereTurn v‖ = 4 / ‖v‖ := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [sphereTurn]
  · have := norm_ne_zero_iff.2 hv
    rw [sphereTurn, norm_smul, norm_mirror, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    field_simp

/-- The collar is carried to itself. -/
lemma sphereTurn_mem_collarShell {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ collarShell) :
    sphereTurn v ∈ collarShell := by
  have h0 : 0 < ‖v‖ := zero_lt_one.trans hv.1
  refine ⟨?_, ?_⟩ <;> rw [norm_sphereTurn]
  · rw [lt_div_iff₀ h0]; linarith [hv.2]
  · rw [div_lt_iff₀ h0]; linarith [hv.1]

/-- The change of chart is an involution. -/
lemma sphereTurn_sphereTurn (v : EuclideanSpace ℝ (Fin 3)) : sphereTurn (sphereTurn v) = v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [sphereTurn]
  · have := norm_ne_zero_iff.2 hv
    have hm : mirror (mirror v) = v := by
      simp only [ModifiedStrand.mirror_apply_o]
      ext i; fin_cases i <;> simp
    show (4 / ‖sphereTurn v‖ ^ 2) • mirror ((4 / ‖v‖ ^ 2) • mirror v) = v
    rw [norm_sphereTurn, map_smul, hm, smul_smul]
    convert one_smul ℝ v
    field_simp

namespace Skein

open RibbonTangle (IsEnd)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The ribbons of the picture are the segments in the collar of the rays through the points
`(x j, -1, 0)`, with the ends `t`, framed to the left in the plane. -/
structure IsRadialRow (P : SpacePicture κ Coupon) (t : List (TangleEnd κ))
    (x : Fin t.length → ℝ) : Prop where
  strictMono : StrictMono x
  abs_lt : ∀ j, |x j| < 1
  coupons : P.coupons = ∅
  covered : ∀ (j) (s : ℝ), 0 < s → s • !₂[x j, -1, 0] ∈ collarShell →
    s • !₂[x j, -1, 0] ∈ P.ribbonSet
  straight : ∀ d ∈ P.ribbons, d.framed.proj ∈ collarShell ∧ ∃ (j : _) (s c : ℝ), 0 < s ∧
    d.framed.proj = s • !₂[x j, -1, 0] ∧ IsFramedLeft d ∧ IsEnd d (t.get j) ∧
    (d.direction.2 : EuclideanSpace ℝ (Fin 3)) = c • !₂[x j, -1, 0]

end Skein

namespace ColouredTriple

open Skein UnrolledWeightModule

variable {r : ℕ} [r.AtLeastTwo]

/-- A positive chart of the triple about a capped ball: its centre lies on the graph, which is
star-shaped about it in the ball of radius four. -/
structure IsBallChart (Y : ColouredTriple r) (φ : E3 → Y.manifold.carrier) : Prop where
  isLocalDiffeomorph : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ
  injective : Injective φ
  positive : IsOrientationPreserving (standardOrientation 3) Y.manifold.orientation φ
  center_mem : φ 0 ∈ Y.graph.image
  star : ∀ v ∈ closedBall (0 : E3) 4, φ v ∈ Y.graph.image →
    ∀ s ∈ Icc (0 : ℝ) 1, φ (s • v) ∈ Y.graph.image

/-- The map `e` carries the part of `Y` outside `B` into `X`, by positive local diffeomorphisms,
with its graph and its class. -/
structure IsExteriorMap (X Y : ColouredTriple r) (B : Set Y.manifold.carrier)
    (e : Y.manifold.carrier → X.manifold.carrier) : Prop where
  isLocalDiffeomorphAt : ∀ p ∉ B, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ e p
  positive : ∀ p ∉ B, PreservesOrientationAt Y.manifold.orientation X.manifold.orientation e p
  picture : ((RibbonPicture.ofGraph Y.graph).restrict Bᶜ).map e =
    (RibbonPicture.ofGraph X.graph).restrict (e '' Bᶜ)
  omega : ∃ (f : C(↥(Y.graph.image ∪ B)ᶜ, ↥X.graph.imageᶜ))
      (j : C(↥(Y.graph.image ∪ B)ᶜ, ↥Y.graph.imageᶜ)),
    (∀ p, (f p : X.manifold.carrier) = e p) ∧ (∀ p, (j p : Y.manifold.carrier) = p) ∧
      ∀ z, X.omega (singularHomologyMap 1 f z) = Y.omega (singularHomologyMap 1 j z)

/-- In the collar of the ball of the chart `φ` the graph is a radial row with the ends `t` at the
places `x`. -/
def ShowsRowInCollar (Y : ColouredTriple r) (φ : E3 → Y.manifold.carrier)
    (t : List (TangleEnd (UnrolledWeightModule r))) (x : Fin t.length → ℝ) : Prop :=
  ∃ P : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)),
    IsRadialRow P t x ∧
      (RibbonPicture.ofGraph Y.graph).restrict (φ '' collarShell) = P.map φ

/-- `X` is the sum of `Y₁` and `Y₂` along a sphere crossed by the ends `t`: it is covered by the
two exteriors of the balls, which meet in the collar alone, where the charts differ by the
turn. -/
structure IsSphereSum (X Y₁ Y₂ : ColouredTriple r) (φ₁ : E3 → Y₁.manifold.carrier)
    (φ₂ : E3 → Y₂.manifold.carrier) (e₁ : Y₁.manifold.carrier → X.manifold.carrier)
    (e₂ : Y₂.manifold.carrier → X.manifold.carrier)
    (t : List (TangleEnd (UnrolledWeightModule r))) (x : Fin t.length → ℝ) : Prop where
  chart₁ : Y₁.IsBallChart φ₁
  chart₂ : Y₂.IsBallChart φ₂
  row : Y₁.ShowsRowInCollar φ₁ t x
  exterior₁ : IsExteriorMap X Y₁ (φ₁ '' closedBall 0 1) e₁
  exterior₂ : IsExteriorMap X Y₂ (φ₂ '' closedBall 0 1) e₂
  injOn₁ : InjOn e₁ (φ₁ '' closedBall 0 1)ᶜ
  injOn₂ : InjOn e₂ (φ₂ '' closedBall 0 1)ᶜ
  turn : ∀ v ∈ collarShell, e₁ (φ₁ v) = e₂ (φ₂ (sphereTurn v))
  cover : e₁ '' (φ₁ '' closedBall 0 1)ᶜ ∪ e₂ '' (φ₂ '' closedBall 0 1)ᶜ = univ
  overlap : e₁ '' (φ₁ '' closedBall 0 1)ᶜ ∩ e₂ '' (φ₂ '' closedBall 0 1)ᶜ ⊆
    e₁ '' (φ₁ '' collarShell)

/-- `X` is `Y` less two balls with the boundaries glued, along a sphere crossed by the ends `t`:
it is covered by the exterior of the balls, two points of which have one image only in the two
collars, by the turn. -/
structure IsSelfSum (X Y : ColouredTriple r) (φ₁ φ₂ : E3 → Y.manifold.carrier)
    (e : Y.manifold.carrier → X.manifold.carrier)
    (t : List (TangleEnd (UnrolledWeightModule r))) (x : Fin t.length → ℝ) : Prop where
  chart₁ : Y.IsBallChart φ₁
  chart₂ : Y.IsBallChart φ₂
  disjoint : Disjoint (φ₁ '' closedBall 0 4) (φ₂ '' closedBall 0 4)
  row : Y.ShowsRowInCollar φ₁ t x
  exterior : IsExteriorMap X Y (φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1) e
  turn : ∀ v ∈ collarShell, e (φ₁ v) = e (φ₂ (sphereTurn v))
  surjective : e '' (φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1)ᶜ = univ
  eq_iff : ∀ p ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1,
    ∀ q ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1, e p = e q →
      p = q ∨ ∃ v ∈ collarShell, (p = φ₁ v ∧ q = φ₂ (sphereTurn v)) ∨
        (q = φ₁ v ∧ p = φ₂ (sphereTurn v))

end ColouredTriple

end Canon

end
