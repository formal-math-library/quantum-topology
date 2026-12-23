/-
Two-forms on decorated Teichmüller space in lambda lengths.
-/
import Canon.Teichmuller.LambdaLength
import Canon.Teichmuller.TwistCoordinate

/-!
# Two-forms on decorated Teichmüller space

The lambda lengths of the arcs of an ideal triangulation are global coordinates on the decorated
Teichmüller space of a punctured surface, so a two-form on that space is given by its values at
the decorated points on pairs of coordinate vectors.  Two such forms are defined here: the one
that sums the wedges of the logarithmic differentials of the sides of the triangles, and the
pullback of the Weil–Petersson form along the map that forgets the horocycles.

## Main definitions

* `Teichmuller.triangleTwoForm T y`: the two-form of an ideal triangulation in edge coordinates.
* `FurtherTheory.IsDecoratedWeilPeterssonForm T ω`: `ω` is the pullback `φ^* ω_WP`.
-/

noncomputable section

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar]

namespace Teichmuller

/-- The wedge `d log y_a ∧ d log y_b` of the logarithmic differentials of two coordinates, at the
point `y` of `E → ℝ`, evaluated on the vectors `v` and `w`. -/
def dlogWedge {E : Type*} (y v w : E → ℝ) (a b : E) : ℝ :=
  v a / y a * (w b / y b) - w a / y a * (v b / y b)

/-- **The two-form `α` of an ideal triangulation** in edge coordinates: at the point `y`, on the
vectors `v` and `w`, the sum over the faces, with sides `a, b, c` in clockwise order, of
`d log y_a ∧ d log y_b + d log y_b ∧ d log y_c + d log y_c ∧ d log y_a`.  A side that occurs twice
in a face is taken twice.

See more: kashaev-quantization-teichmuller p.4
See more: penner-cell-decomposition-compactification p.8
Convention: meant for `y > 0`, zero coordinates give zero terms; `(α ∧ β)(v, w) = α v * β w - α w * β v`; the sources differ in the order of the sides: here it is Kashaev's, the clockwise one, `2, 1, 0` for `T`, which lists them counterclockwise and orients the surface (glued sides run oppositely); Penner's sum has them counterclockwise and is `-1` times this form; the sum is without the `-2` of the Weil–Petersson form, which is `2` times this form. -/
def triangleTwoForm {F E : Type*} [Fintype F] (T : Surface.IdealTriangulation S F E)
    (y v w : E → ℝ) : ℝ :=
  ∑ f, (dlogWedge y v w (T.side f 2) (T.side f 1) + dlogWedge y v w (T.side f 1) (T.side f 0) +
    dlogWedge y v w (T.side f 0) (T.side f 2))

end Teichmuller

namespace FurtherTheory

open Teichmuller

variable {ι : S → Sbar}

/-- **The Weil–Petersson form on decorated Teichmüller space**: `ω` is the pullback `φ^* ω_WP`
along the map `φ` that forgets the horocycles, for the surface oriented by `T`.  The value
`ω x v w` is taken at the decorated point `x` on two vectors of the coordinate space `E → ℝ` of the
global chart `Ψ`, whose coordinates are the lambda lengths of the arcs of `T`.  The form `ω_WP` is
the one that is `∑ dℓᵢ ∧ dτᵢ` in the Fenchel–Nielsen coordinates of every pants decomposition, with
the twists `τᵢ` as lengths (`Teichmuller.twistLength`): there are such coordinates, and in each of
them `ω` is the pullback of this sum along `φ`, which is `φ ∘ Ψ⁻¹` in the chart.  By Wolpert's
theorem this is the Kähler form of the metric that the Petersson product of quadratic differentials
gives by duality (`FurtherTheory.isDecoratedWeilPeterssonForm_iff_isForm`).

See more: kashaev-quantization-teichmuller p.4
Convention: the form itself, not its half; `T` gives global coordinates, the lambda lengths, and the orientation, kept by charts and coverings as local degree one, without derivatives; `ω_WP` is `∑ dℓᵢ ∧ dτᵢ` for the twist coordinates `τ` of any pants decomposition `c`; without them no `ω` qualifies. -/
def IsDecoratedWeilPeterssonForm {F E : Type*} [Fintype E] (T : Surface.IdealTriangulation S F E)
    (ω : DecoratedSpace ι → (E → ℝ) → (E → ℝ) → ℝ) : Prop :=
  ∃ Ψ : OpenPartialHomeomorph (DecoratedSpace ι) (E → ℝ), Ψ.source = Set.univ ∧
    (∀ x e, Ψ x e = x.lambdaLength (T.edgeSet e)) ∧
    (∃ (m : ℕ) (c : Fin m → C(Circle, S)), IsPantsSystem c) ∧
    ∀ (m : ℕ) (c : Fin m → C(Circle, S)), IsPantsSystem c →
      (∃ (aR aL : Fin m → C(Circle, S)) (τ : Fin m → FiniteAreaSpace S → ℝ),
        ∀ i, IsOrientedTwistFunction ι T c i (aR i) (aL i) (τ i)) ∧
      ∀ (aR aL : Fin m → C(Circle, S)) (τ : Fin m → FiniteAreaSpace S → ℝ),
        (∀ i, IsOrientedTwistFunction ι T c i (aR i) (aL i) (τ i)) → ∀ x : DecoratedSpace ι,
          (∀ i, DifferentiableAt ℝ
              (fun y => FiniteAreaSpace.lengthFunction (c i) (Ψ.symm y).forget) (Ψ x) ∧
            DifferentiableAt ℝ (fun y => twistLength (c i) (τ i) (Ψ.symm y).forget) (Ψ x)) ∧
          ∀ v w, ω x v w = weilPeterssonPullback c (fun i => twistLength (c i) (τ i))
            (fun y => (Ψ.symm y).forget) (Ψ x) v w

end FurtherTheory
