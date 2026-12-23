import Canon.Topology.Knot.Khovanov.Mirror
import Canon.Lemmas.Khovanov.MirrorImage
import Canon.Lemmas.Khovanov.RaisedCircle
import Canon.Models.FigureEightCurl
import Canon.Topology.Knot.FiniteType.ForestScheme

/-!
# Tests of the mirror image of a link diagram

General laws (the plane curves, their parametrization and the crossings are kept, every crossing
is switched, the diagram is that of the reflected link), then three computed cases: the
figure-eight curl with its one crossing, the unit circle at height one, and the Hopf link.
-/

namespace Khovanov.PlaneDiagram.MirrorImageSanity

open Real Set FigureEightCurl

/-! ### General laws -/

/-- As parametrized, hence oriented, plane curves `D!` coincides with `D`: the projection of each
point is unchanged. The same curve run through backwards fails this. -/
theorem mirrorImage_proj (D : PlaneDiagram) (i : Fin D.n) (t : ℝ) :
    (D.mirrorImage.toFun i t).1 = (D.toFun i t).1 :=
  rfl

/-- `D!` has the components of `D`. -/
theorem mirrorImage_n (D : PlaneDiagram) : D.mirrorImage.n = D.n :=
  rfl

/-- The orientation is kept: the velocities of `D!` are those of `D`. -/
theorem mirrorImage_velocity (D : PlaneDiagram) (i : Fin D.n) (t : ℝ) :
    D.mirrorImage.velocity i t = D.velocity i t :=
  rfl

/-- `D!` and `D` have the same image in the plane. -/
theorem mirrorImage_image_eq (D : PlaneDiagram) : D.mirrorImage.image = D.image :=
  mirrorImage_image D

/-- The crossings of `D!` are exactly those of `D`. -/
theorem mirrorImage_crossings_eq (D : PlaneDiagram) : D.mirrorImage.crossings = D.crossings :=
  mirrorImage_crossings D

/-- `D!` has the finite set of crossings of `D`, hence as many crossings. -/
theorem mirrorImage_crossingFinset (D : PlaneDiagram) :
    D.mirrorImage.crossingFinset = D.crossingFinset ∧
      D.mirrorImage.crossingFinset.card = D.crossingFinset.card := by
  have h : D.mirrorImage.crossingFinset = D.crossingFinset := by
    ext x
    have h1 : x ∈ D.mirrorImage.crossingFinset ↔ x ∈ D.mirrorImage.crossings :=
      Set.Finite.mem_toFinset _
    have h2 : x ∈ D.crossingFinset ↔ x ∈ D.crossings := Set.Finite.mem_toFinset _
    rw [h1, h2, mirrorImage_crossings]
  exact ⟨h, congrArg Finset.card h⟩

/-- At every crossing the over and under branches are exchanged: the branch `(i, p)` is over the
branch `(j, q)` in `D` exactly when `(j, q)` is over `(i, p)` in `D!`. -/
theorem mirrorImage_isCrossing_iff (D : PlaneDiagram) (x : ℝ × ℝ) (i j : Fin D.n) (p q : ℝ) :
    D.mirrorImage.IsCrossing x j q i p ↔ D.IsCrossing x i p j q :=
  isCrossing_mirrorImage D

/-- A branch that is over in `D` is not over in `D!`. -/
theorem mirrorImage_not_isCrossing (D : PlaneDiagram) (x : ℝ × ℝ) (i j : Fin D.n) (p q : ℝ)
    (h : D.IsCrossing x i p j q) : ¬ D.mirrorImage.IsCrossing x i p j q := fun h' =>
  lt_asymm h.2.2 (neg_lt_neg_iff.1 h'.2.2)

/-- Every crossing changes its sign: read with its own over branch, a crossing of `D!` has the
opposite of the sign it has in `D`. -/
theorem mirrorImage_crossingSign_neg (D : PlaneDiagram) (i j : Fin D.n) (p q : ℝ) :
    D.mirrorImage.crossingSign j q i p = -D.crossingSign i p j q :=
  crossingSign_mirrorImage D i j p q

/-- Mirroring twice gives the diagram back. -/
theorem mirrorImage_involutive : Function.Involutive mirrorImage :=
  mirrorImage_mirrorImage

/-- A diagram is its own mirror image exactly when it lies in the projection plane. Taking `D!`
to be `D` fails this. -/
theorem mirrorImage_eq_self_iff (D : PlaneDiagram) :
    D.mirrorImage = D ↔ ∀ (i : Fin D.n) (t : ℝ), (D.toFun i t).2 = 0 := by
  obtain ⟨n, f, _, _, _, _, _, _, _⟩ := D
  constructor
  · intro h i t
    injection h with _ hf
    have h2 : -(f i t).2 = (f i t).2 := congrArg Prod.snd (congrFun (congrFun hf i) t)
    show (f i t).2 = 0
    linarith
  · intro h
    have hf : (fun i t => ((f i t).1, -(f i t).2)) = f := by
      funext i t
      exact Prod.ext rfl (by rw [show (f i t).2 = 0 from h i t, neg_zero])
    simp only [mirrorImage, hf]

/-- `D!` is the diagram of the reflected link: its points in space are the reflections, in the
projection plane `x₂ = 0`, of the points of `D`. -/
theorem mirrorImage_spacePoint (D : PlaneDiagram) (i : Fin D.n) (t : ℝ) :
    spacePoint (D.mirrorImage.toFun i t) = ParametrizedKnot.mirrorMap (spacePoint (D.toFun i t)) :=
  (mirrorMap_spacePoint _).symm

/-- If `D` is the projection of the link `L`, then `D!` is the projection of its mirror image
`L!`, the reflection of `L` in the projection plane. -/
theorem mirrorImage_traces (D : PlaneDiagram) (L : ParametrizedLink D.n) (hL : D.Traces L) :
    D.mirrorImage.Traces L.mirror :=
  Traces.mirrorImage D hL

/-- If `D` is a diagram of `L`, then `D!` is a diagram of `L!`. -/
theorem mirrorImage_presents (D : PlaneDiagram) (L : ParametrizedLink D.n) (hL : D.Presents L) :
    D.mirrorImage.Presents L.mirror :=
  Presents.mirrorImage D hL

/-! ### The figure-eight curl -/

/-- In the mirror image of the curl the branch `t = 1/2` is over the branch `t = 0` at the
origin; in the curl it is under. -/
theorem mirrorImage_curl_isCrossing :
    curl.mirrorImage.IsCrossing (0, 0) (0 : Fin 1) (1 / 2) (0 : Fin 1) 0 :=
  (isCrossing_mirrorImage curl).2 curl_isCrossing

/-- In the mirror image of the curl the branch `t = 0`, over in the curl, is no longer over. A
reflection in a vertical plane, or the identity, would keep it over. -/
theorem mirrorImage_curl_not_isCrossing :
    ¬ curl.mirrorImage.IsCrossing (0, 0) (0 : Fin 1) 0 (0 : Fin 1) (1 / 2) := by
  rintro ⟨-, -, h⟩
  change -cos (2 * π * (1 / 2)) < -cos (2 * π * 0) at h
  rw [angle_half, mul_zero, cos_zero, cos_pi] at h
  norm_num at h

/-- The mirror image of the curl has exactly one crossing, at the origin. -/
theorem mirrorImage_curl_crossings : curl.mirrorImage.crossings = {((0 : ℝ), (0 : ℝ))} := by
  rw [mirrorImage_crossings, curl_crossings]

/-- The velocity of the mirror image of the curl at `t = 0` is that of the curl, `(2π, 2π)`: the
curve is run through in the same direction. -/
theorem mirrorImage_curl_velocity_zero :
    curl.mirrorImage.velocity (0 : Fin 1) 0 = (2 * π, 2 * π) := by
  show deriv (fun t => (curlFun t).1) 0 = _
  rw [curl_velocity, mul_zero, sin_zero, cos_zero]
  norm_num

/-- At `t = 1/4` the mirror image of the curl is at the point `(0, 1)` of the plane, as the curl
is; run through backwards it would be at `(0, -1)`. -/
theorem mirrorImage_curl_toFun_quarter :
    curl.mirrorImage.toFun (0 : Fin 1) (1 / 4) = (((0 : ℝ), (1 : ℝ)), (0 : ℝ)) := by
  show ((curlFun (1 / 4)).1, -(curlFun (1 / 4)).2) = _
  rw [curlFun, show 2 * π * (1 / 4 : ℝ) = π / 2 by ring, sin_pi_div_two, cos_pi_div_two]
  norm_num

/-- The crossing of the mirror image of the curl, read with its own over branch `t = 1/2`, has
sign `+1`; the crossing of the curl has sign `-1`. -/
theorem mirrorImage_curl_crossingSign :
    curl.mirrorImage.crossingSign (0 : Fin 1) (1 / 2) (0 : Fin 1) 0 = 1 ∧
      curl.crossingSign (0 : Fin 1) 0 (0 : Fin 1) (1 / 2) = -1 := by
  refine ⟨?_, curl_crossingSign curl_isCrossing⟩
  exact (crossingSign_mirrorImage curl (0 : Fin 1) (0 : Fin 1) 0 (1 / 2)).trans
    ((congrArg (fun s : SignType => -s) (curl_crossingSign curl_isCrossing)).trans rfl)

/-- The mirror image of the curl is not the curl: the heights at `t = 0` are `-1` and `1`. -/
theorem mirrorImage_curl_ne : curl.mirrorImage ≠ curl := fun h => by
  have h0 := (mirrorImage_eq_self_iff curl).1 h (0 : Fin 1) 0
  have h1 : cos (2 * π * 0) = 0 := h0
  rw [mul_zero, cos_zero] at h1
  exact one_ne_zero h1

/-! ### The unit circle at height one -/

/-- The mirror image of the unit circle at height `1` is the same circle, run through in the same
direction, at height `-1`. -/
theorem mirrorImage_raisedCircle_toFun (i : Fin raisedCircle.n) (t : ℝ) :
    raisedCircle.mirrorImage.toFun i t = ((cos (2 * π * t), sin (2 * π * t)), -1) :=
  rfl

/-- The circle at height `1` is not its own mirror image, although the two have the same plane
curve and no crossing. -/
theorem mirrorImage_raisedCircle_ne : raisedCircle.mirrorImage ≠ raisedCircle := fun h => by
  have h0 : (1 : ℝ) = 0 := (mirrorImage_eq_self_iff raisedCircle).1 h (0 : Fin 1) 0
  exact one_ne_zero h0

/-! ### The Hopf link -/

/-- The second component of the mirror image of the Hopf link, the circle `(1 + cos t, 0, sin t)`,
is the circle `(1 + cos t, 0, -sin t)`: the height `x₂` negated, the plane coordinates kept. -/
theorem hopf_mirror_toFun_one (z : Circle) :
    ParametrizedLink.hopf.mirror.toFun (1, z) = !₂[1 + (z : ℂ).re, 0, -(z : ℂ).im] := by
  have hp : ParametrizedKnot.hopfPartner z = !₂[1 + (z : ℂ).re, 0, (z : ℂ).im] := rfl
  show ParametrizedKnot.mirrorMap (ParametrizedKnot.hopfPartner z) = _
  rw [hp]
  ext k
  fin_cases k
  · simp [ParametrizedKnot.mirrorMap]
  · simp [ParametrizedKnot.mirrorMap]
  · simp [ParametrizedKnot.mirrorMap]
    ring

/-- The first component of the Hopf link, the plane circle `(cos t, sin t, 0)`, lies in the mirror
`x₂ = 0` and is kept point for point. A rotation by `π` about the `x₀`-axis would send it to
`(cos t, -sin t, 0)`. -/
theorem hopf_mirror_toFun_zero (z : Circle) :
    ParametrizedLink.hopf.mirror.toFun (0, z) = !₂[(z : ℂ).re, (z : ℂ).im, 0] := by
  have hp : ParametrizedKnot.standardCircle z = !₂[(z : ℂ).re, (z : ℂ).im, 0] := rfl
  show ParametrizedKnot.mirrorMap (ParametrizedKnot.standardCircle z) = _
  rw [hp]
  ext k
  fin_cases k <;> simp [ParametrizedKnot.mirrorMap]

/-- The mirror image of the Hopf link is not the Hopf link itself, as parametrized links: at
`z = i` the second components are at heights `-1` and `1`. -/
theorem hopf_mirror_ne : ParametrizedLink.hopf.mirror ≠ ParametrizedLink.hopf := by
  intro h
  have h1 : ParametrizedLink.hopf.mirror.toFun (1, Circle.exp (π / 2)) =
      ParametrizedLink.hopf.toFun (1, Circle.exp (π / 2)) :=
    congrArg (fun L : ParametrizedLink 2 => L.toFun (1, Circle.exp (π / 2))) h
  rw [hopf_mirror_toFun_one] at h1
  have h1' : (!₂[1 + (Circle.exp (π / 2) : ℂ).re, 0, -(Circle.exp (π / 2) : ℂ).im] :
      EuclideanSpace ℝ (Fin 3)) =
      !₂[1 + (Circle.exp (π / 2) : ℂ).re, 0, (Circle.exp (π / 2) : ℂ).im] := h1
  have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h1'
  simp [Circle.coe_exp] at h2
  norm_num at h2

end Khovanov.PlaneDiagram.MirrorImageSanity
