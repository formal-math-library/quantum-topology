/-
Fenchel–Nielsen length and twist coordinates of a surface of finite type, and their two-form.
-/
import Canon.Surface.Basic
import Canon.Surface.Punctured
import Canon.Teichmuller.Decorated
import Canon.Teichmuller.IdealTriangle
import Canon.Teichmuller.TwistCoordinate.Orientation
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Connected.Basic

/-!
# Fenchel–Nielsen coordinates and Wolpert's two-form

A pants decomposition cuts a surface of finite type, closed or punctured, into spheres with three
holes or punctures.  For every metric the closed geodesics freely homotopic to its curves cut the
surface in the same way, and every pair of pants has seams: simple geodesic arcs meeting the
boundary geodesics at right angles, between two different ends.  Further curves cut the pairs of
pants into hexagons.  Where one of them crosses a curve of the decomposition, it has two halves,
which are given here by loops: each follows a half, goes round the end that it reaches and comes
back.  The deck transformation of such a loop fixes the lifted end, so it names one seam of the
metric and its foot.  The twist is the displacement along the geodesic from the foot on the right
to the foot on the left: one real number at every point of the Teichmüller space.  A twist angle
has, at each point, this number as the only value that the metrics of the point give, measured so
that a full turn along the closed geodesic is `2π`.  With the lengths of the curves these are the
Fenchel–Nielsen coordinates.  In the twists as lengths, `∑ dℓ ∧ dτ` is Wolpert's expression of the
Weil–Petersson form.

`IsTwistAngle` takes no orientation: it is the one in which the first loop is on the right of the
curve.  For a surface oriented by charts, `IsOrientedTwistFunction` asks that this is the
orientation of the surface.

## Main definitions

* `Teichmuller.IsPantsSystem c`: the finitely many curves `c i` cut the surface into pairs of pants.
* `Teichmuller.FurtherTheory.IsSeamSystem c A`: the curves with union `A` cut the pairs of pants
  into hexagons.
* `Teichmuller.IsTwistAngle ι c i aR aL θ`: `θ` is the Fenchel–Nielsen twist along `c i`, measured
  on the halves `aR`, `aL` of a seam curve.
* `Teichmuller.twistLength γ θ`: the twist `θ` along `γ` as a length.
* `Teichmuller.IsTwistFunction ι c i aR aL τ`: `τ` is the twist along `c i` as a length.
* `Teichmuller.IsOrientedTwistFunction ι o c i aR aL θ`: `θ` is the twist coordinate in the
  orientation given by the charts `o`.
* `Teichmuller.weilPeterssonPullback c τ X y`: `X^* (∑ dℓ ∧ dτ)` at `y`.
-/

open UpperHalfPlane Topology Filter
open scoped MatrixGroups

noncomputable section

namespace Teichmuller

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar]

/-- The point at signed distance `s` from the imaginary axis on the geodesic that meets it at right
angles at height `R`: positive `s` is to the right of the axis, directed upwards. -/
def radialPoint (R : {R : ℝ // 0 < R}) (s : ℝ) : ℍ :=
  UpperHalfPlane.mk ⟨R * (Real.sinh s / Real.cosh s), R / Real.cosh s⟩
    (div_pos R.2 (Real.cosh_pos s))

/-- The finite family `c` of closed curves is a pants decomposition of the surface `S`: `S` is a
connected orientable surface of finite type without boundary, the curves are simple and disjoint,
and each component of their complement is a pair of pants.

See more: standard textbooks
Convention: a pair of pants is open here, so its boundary curves count as punctures; a sphere with three punctures is cut by the empty family; the surface has no boundary, its ends are punctures. -/
def IsPantsSystem {κ : Type*} (c : κ → C(Circle, S)) : Prop :=
  (∀ i, IsEmbedding (c i)) ∧ (Pairwise fun i j => Disjoint (Set.range (c i)) (Set.range (c j))) ∧
    (∀ y ∈ (⋃ i, Set.range (c i))ᶜ,
      Surface.IsOfType (connectedComponentIn (⋃ i, Set.range (c i))ᶜ y) 0 0 3) ∧
    (∃ g n, Surface.IsOfType S g 0 n) ∧ Finite κ

/-- The closed set `A` is the union of a system of seam curves for the pants decomposition `c`: it
crosses the curves of `c` where it meets them, and together with them it cuts the surface into
hexagons, two in each pair of pants.  In the plane without `0` and `1` the two half-planes are
such hexagons: their sides are the three parts of the real axis, which are the seams, and the three
ends. -/
def FurtherTheory.IsSeamSystem {κ : Type*} (c : κ → C(Circle, S)) (A : Set S) : Prop :=
  IsClosed A ∧
    (∀ i, ∀ x ∈ A ∩ Set.range (c i), ∃ φ : ℝ × ℝ → S, IsOpenEmbedding φ ∧ φ (0, 0) = x ∧
      φ ⁻¹' A = {p | p.2 = 0} ∧ φ ⁻¹' Set.range (c i) = {p | p.1 = 0}) ∧
    ∀ y ∈ (⋃ i, Set.range (c i))ᶜ,
      ∃ e : ({0, 1}ᶜ : Set ℂ) ≃ₜ connectedComponentIn (⋃ i, Set.range (c i))ᶜ y,
        ∀ z, (e z : S) ∈ A ↔ (z : ℂ).im = 0

/-- The loop `a` gives a half of a seam curve at `c i 1`.  It starts there, where the seam curves
`A` cross `c i`, stays in the pair of pants on one side and meets the seam curves once more: on the
opposite seam, after going round the end that the seam from `c i 1` reaches.  A loop that meets one
of the other two seams instead goes round `c i` or round no end, and has no twist. -/
def FurtherTheory.IsHalfSeam {κ : Type*} (c : κ → C(Circle, S)) (i : κ) (A : Set S)
    (a : C(Circle, S)) : Prop :=
  a 1 = c i 1 ∧ c i 1 ∈ A ∧ (∀ j, ∀ z ≠ 1, a z ∉ Set.range (c j)) ∧ ∃! z, z ≠ 1 ∧ a z ∈ A

/-- In the coordinate of the projection `q`, whose imaginary axis covers a curve of the system
with union `U`, the height `R` is the foot of a seam on the side `ε`: the perpendicular geodesic
there leaves on that side, is simple and free of `U` up to its end, and ends either at a puncture
or, at right angles, on a curve of the system, without coming back to the same side of the curve
from which it left. -/
def IsSeamFoot (ι : S → Sbar) (q : ℍ → S) (U : Set S) (ε : ℝ) (R : {R : ℝ // 0 < R}) : Prop :=
  (Set.InjOn (fun s => q (radialPoint R (ε * s))) (Set.Ioi 0) ∧
    (∀ s : ℝ, 0 < s → q (radialPoint R (ε * s)) ∉ U) ∧
    ∃ v, v ∉ Set.range ι ∧ Tendsto (fun s => ι (q (radialPoint R (ε * s)))) atTop (𝓝 v)) ∨
  ∃ L : ℝ, 0 < L ∧ Set.InjOn (fun s => q (radialPoint R (ε * s))) (Set.Ioo 0 L) ∧
    (∀ s ∈ Set.Ioo 0 L, q (radialPoint R (ε * s)) ∉ U) ∧
    (∃ g : SL(2, ℝ), (∀ r, q (g • radialPoint r 0) ∈ U) ∧
      ∀ s, g • radialPoint ⟨1, one_pos⟩ s = radialPoint R (ε * (L + s))) ∧
    ¬ ∃ R' : {R : ℝ // 0 < R}, ∀ s ∈ Set.Icc 0 L,
      q (radialPoint R' (ε * s)) = q (radialPoint R (ε * (L - s)))

/-- The projection `p` preserves the orientation of the triangulation: the corners `0, 1, 2` of
every lifted face go to three points of the circle at infinity in counterclockwise order, that
is, to `0, ∞, -1` after a Möbius transformation. -/
def PreservesFaceOrder {F E : Type*} (T : Surface.IdealTriangulation S F E) (p : ℍ → S) : Prop :=
  ∀ f J, IsFaceLift T p f J → ∃ g : SL(2, ℝ),
    Tendsto (fun y => ((g • J y : ℍ) : ℂ))
      (comap (Subtype.val : Surface.idealTriangle → Fin 3 → ℝ) (𝓝 (Pi.single 0 1))) (𝓝 0) ∧
    Tendsto (fun y => (g • J y).im)
      (comap (Subtype.val : Surface.idealTriangle → Fin 3 → ℝ) (𝓝 (Pi.single 1 1))) atTop ∧
    Tendsto (fun y => ((g • J y : ℍ) : ℂ))
      (comap (Subtype.val : Surface.idealTriangle → Fin 3 → ℝ) (𝓝 (Pi.single 2 1))) (𝓝 (-1))

/-- For the metric of `p`, the curve `γ` is a closed geodesic freely homotopic to `c`: it is the
image of a geodesic line of `ℍ`, run at a constant positive speed `L`. -/
def IsGeodesicRepresentative (p : ℍ → S) (c γ : C(Circle, S)) : Prop :=
  γ.Homotopic c ∧ ∃ (g : SL(2, ℝ)) (L : ℝ), 0 < L ∧ ∀ s : ℝ,
    γ (Circle.exp (2 * Real.pi * s)) = p (g • radialPoint ⟨Real.exp (L * s), Real.exp_pos _⟩ 0)

/-- In the coordinate of the projection `q` the loop `d` has the deck transformation `δ` at
`z`: `q` does not see `δ`, and `d` has a lift from `z` to `δ • z`. -/
def IsDeckOfLoop (q : ℍ → S) (d : C(Circle, S)) (z : ℍ) (δ : SL(2, ℝ)) : Prop :=
  (∀ w, q (δ • w) = q w) ∧ ∃ l : C(ℝ, ℍ), l 0 = z ∧ l 1 = δ • z ∧
    ∀ s : ℝ, q (l s) = d (Circle.exp (2 * Real.pi * s))

/-- The fixed points at infinity of `δ`, two or one, lie on the side `ε` of the imaginary axis,
and the geodesic that they span, or the one ending there when it is one point, is met at right
angles by the geodesic perpendicular to the axis at the height `R`: the fixed points have product
`R²` and their sum has the sign of `ε`. -/
def IsFootOf (δ : SL(2, ℝ)) (ε : ℝ) (R : {R : ℝ // 0 < R}) : Prop :=
  δ 1 0 * (R : ℝ) ^ 2 = -δ 0 1 ∧ 0 < ε * (δ 1 0 * (δ 0 0 - δ 1 1))

/-- The twist along `c i` of the auxiliary loops `aR`, `aL` in the metric of `p`.  The closed
geodesics of the system are drawn, and the coordinate is along a lift of that of `c i`, directed
as the curve runs.  At a lift `z` of the point `c i 1` the loop `aR` has a deck transformation
fixing an end on the right, `aL` one fixing an end on the left, and the perpendiculars to these
ends are seams with the feet `Rr`, `Rl`, each seam being the perpendicular at its foot up to its
first arrival; the twist is the signed distance `log Rl - log Rr`. -/
def auxiliaryTwists {κ : Type*} (ι : S → Sbar) (p : ℍ → S) (c : κ → C(Circle, S)) (i : κ)
    (aR aL : C(Circle, S)) : Set ℝ :=
  {τ | ∃ γ : κ → C(Circle, S), (∀ j, IsGeodesicRepresentative p (c j) (γ j)) ∧
    ∃ (g : SL(2, ℝ)) (z : ℍ), (∀ r, p (g • radialPoint r 0) ∈ Set.range (γ i)) ∧
      (∃ (δ : SL(2, ℝ)) (L : ℝ), 0 < L ∧ IsDeckOfLoop (fun w => p (g • w)) (c i) z δ ∧
        ∀ w : ℍ, ((δ • w : ℍ) : ℂ) = (Real.exp L : ℂ) * w) ∧
      ∃ (δr δl : SL(2, ℝ)) (Rr Rl : {R : ℝ // 0 < R}),
        IsDeckOfLoop (fun w => p (g • w)) aR z δr ∧ IsFootOf δr 1 Rr ∧
        IsDeckOfLoop (fun w => p (g • w)) aL z δl ∧ IsFootOf δl (-1) Rl ∧
        IsSeamFoot ι (fun w => p (g • w)) (⋃ j, Set.range (γ j)) 1 Rr ∧
        IsSeamFoot ι (fun w => p (g • w)) (⋃ j, Set.range (γ j)) (-1) Rl ∧
        τ = Real.log Rl - Real.log Rr}

/-- The twist `θ` along the closed curve `γ` as a length: a full turn `2π` is the length of the
closed geodesic. -/
def twistLength (γ : C(Circle, S)) (θ : FiniteAreaSpace S → ℝ) (x : FiniteAreaSpace S) : ℝ :=
  FiniteAreaSpace.lengthFunction γ x * θ x / (2 * Real.pi)

/-- **The Fenchel–Nielsen twist coordinate** along the curve `c i` of a pants decomposition.  The
surface is any surface of finite type, closed or punctured, with its inclusion `ι` in the closed
surface.  Further curves, with union `A`, cut the pairs of pants into hexagons, and one of them
crosses `c i` at `c i 1`.  Its halves on the two sides of `c i` are given by the loops `aR` and
`aL`, each going out to another end of the pair of pants on its side, round it and back.  At a
point of the Teichmüller space the halves are straightened to the seams of their classes, which
moves their feet along the closed geodesic, and the twist is the difference of the two movements: a
real number and not only a class modulo full turns.  Over all metrics of the point and all lifts it
takes one value.  This value is given as the angle `θ x`, in which a full turn along the closed
geodesic is `2π`; as a length it is `twistLength (c i) θ x`.

See more: thurston-gt3m-notes p.102
See more: thurston-gt3m-notes p.103
Convention: the twist is Thurston's angle, with `2π` for a full turn, not a length; further curves as their union, halves as loops round their ends; `aR` is the right half, orienting the surface; right twists positive; one crossing, `c i 1`; curves and seams may run into punctures, missed by `ι`. -/
def IsTwistAngle {κ : Type*} (ι : S → Sbar) (c : κ → C(Circle, S)) (i : κ)
    (aR aL : C(Circle, S)) (θ : FiniteAreaSpace S → ℝ) : Prop :=
  IsPantsSystem c ∧ (∃ g n, Surface.IsPuncturedSurface ι g n) ∧
    (∃ A, FurtherTheory.IsSeamSystem c A ∧ FurtherTheory.IsHalfSeam c i A aR ∧
      FurtherTheory.IsHalfSeam c i A aL) ∧
    ∀ x, {t | ∃ p hp, FiniteAreaSpace.mk p hp = x ∧ t ∈ auxiliaryTwists ι p c i aR aL} =
      {twistLength (c i) θ x}

/-- **The Fenchel–Nielsen twist as a length**: at every point of the Teichmüller space `τ` is the
length of the arc of the closed geodesic that belongs to a twist angle along `c i`.  When the right
halves of all the curves orient the surface alike, the Weil–Petersson form is `∑ dℓ ∧ dτ` in these
twists and the lengths of the curves.

See more: thurston-gt3m-notes p.102
See more: thurston-gt3m-notes p.103
See more: goldman-invariant-functions p.24
Convention: the twist is the length `ℓ θ / 2π` for Thurston's angle `θ`, `ℓ` that of `c i`; further curves as their union, halves as loops round their ends; `aR` is the right half, orienting the surface; right twists positive; one crossing, `c i 1`; curves and seams may run into punctures, missed by `ι`. -/
def IsTwistFunction {κ : Type*} (ι : S → Sbar) (c : κ → C(Circle, S)) (i : κ)
    (aR aL : C(Circle, S)) (τ : FiniteAreaSpace S → ℝ) : Prop :=
  ∃ θ, IsTwistAngle ι c i aR aL θ ∧ τ = twistLength (c i) θ

/-- **The Fenchel–Nielsen twist coordinate of an oriented surface** along the curve `c i`.  The
surface is oriented by the charts `o`, and the orientation fixes the sign of the twist: at every
point of the Teichmüller space only the coverings by the upper half-plane that keep it are used.  In
them the half `aR` of the auxiliary curve leaves to the right of `c i`, `aL` to the left, and the
twist is positive to the right.  They give the one value `θ x`, measured as in `IsTwistAngle`, in an
angle with `2π` for a full turn.  In the opposite orientation `aL` is the right half, and the twist
is `-θ`.

See more: standard textbooks
See more: thurston-gt3m-notes p.103
Convention: the sign of `d - d'` needs an orientation: an atlas `o` whose changes have local degree one; `c i` runs as its parameter, upwards in the coordinate, its right the side of positive real part; `aR`, `aL` are halves as in `IsTwistAngle`, `aR` on the right; a full turn is `2π`, right twists positive. -/
def IsOrientedTwistFunction {κ : Type*} (ι : S → Sbar) (o : Set (OpenPartialHomeomorph S ℂ))
    (c : κ → C(Circle, S)) (i : κ) (aR aL : C(Circle, S)) (θ : FiniteAreaSpace S → ℝ) : Prop :=
  IsPantsSystem c ∧ (∃ g n, Surface.IsPuncturedSurface ι g n) ∧ FurtherTheory.IsOrientedAtlas o ∧
    (∃ A, FurtherTheory.IsSeamSystem c A ∧ FurtherTheory.IsHalfSeam c i A aR ∧
      FurtherTheory.IsHalfSeam c i A aL) ∧
    ∀ x, {t | ∃ p hp, FiniteAreaSpace.mk p hp = x ∧
      (∀ e ∈ o, ∀ z : ℍ, p z ∈ e.source → IsOrientationPreservingAt (e ∘ p ∘ ofComplex) z) ∧
      t ∈ auxiliaryTwists ι p c i aR aL} = {twistLength (c i) θ x}

/-- **Wolpert's expression `∑ dℓᵢ ∧ dτᵢ`** of the Weil–Petersson form in Fenchel–Nielsen
coordinates `(ℓᵢ, τᵢ)`, pulled back by a map `X` of a normed space into the Teichmüller space, on
two vectors `v`, `w` at `y`.  An orientation and a pants decomposition `c` fix each `τᵢ` up to a
constant multiple of `ℓᵢ`, whose differential drops out of the wedge, so the twists are given as
an argument and every such choice gives one value.  On a surface with punctures the value is `-1/2`
times the form that comes from the Petersson product of quadratic differentials: this is Wolpert's
theorem, `FurtherNotions.WeilPetersson.isForm_weilPeterssonPullback`.

See more: kashaev-quantization-teichmuller p.4
Convention: `τ` is an argument: in the domain the twists of `c` (`IsTwistFunction`, `IsPantsSystem`) for one orientation of the surface; at any other functions the same sum is a default; `(α ∧ β)(v, w) = α v β w - α w β v`; derivatives `0` where none exist. -/
def weilPeterssonPullback {κ V : Type*} [Fintype κ] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (c : κ → C(Circle, S)) (τ : κ → FiniteAreaSpace S → ℝ) (X : V → FiniteAreaSpace S)
    (y v w : V) : ℝ :=
  ∑ i, (fderiv ℝ (fun u => FiniteAreaSpace.lengthFunction (c i) (X u)) y v *
      fderiv ℝ (fun u => τ i (X u)) y w -
    fderiv ℝ (fun u => FiniteAreaSpace.lengthFunction (c i) (X u)) y w *
      fderiv ℝ (fun u => τ i (X u)) y v)

end Teichmuller
