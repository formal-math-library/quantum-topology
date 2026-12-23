import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Mapping tori

The mapping torus of a homeomorphism `φ` of a topological space `X` is the space obtained from
the cylinder `X × [0, 1]` by gluing its two ends through `φ`.  It is realised here as the
quotient of `X × ℝ` by the action of the integers that translates the real coordinate by `n`
while applying `φ ^ n` to the point of `X`; the strip `X × [0, 1]` meets every orbit, and the
only identifications inside it are `(x, 0) ∼ (φ x, 1)`.

Mapping tori of surface homeomorphisms are the three-manifolds that fibre over the circle.

## Main definitions

* `MappingTorusB φ`: the mapping torus of `φ : X ≃ₜ X`, a topological space.
* `MappingTorusB.mk φ`: the quotient map `X × ℝ → MappingTorusB φ`.
* `MappingTorusB.proj φ`: the projection of the mapping torus onto the circle.

A space `M` is a mapping torus of `φ` when `Nonempty (MappingTorusB φ ≃ₜ M)`.
-/

open Real

universe u

variable {X : Type u} [TopologicalSpace X]

/-- The orbit relation on `X × ℝ` of the action of `ℤ` by `n • (x, t) = (φ ^ n x, t + n)`:
two points are related when the second is the image of the first under some integer `n`. -/
def MappingTorusB.setoid (φ : X ≃ₜ X) : Setoid (X × ℝ) where
  r a b := ∃ n : ℤ, b = ((φ ^ n) a.1, a.2 + n)
  iseqv :=
    { refl := fun a => ⟨0, by simp⟩
      symm := by
        rintro a b ⟨n, rfl⟩
        refine ⟨-n, ?_⟩
        ext
        · simp [zpow_neg]
        · simp
      trans := by
        rintro a b c ⟨n, rfl⟩ ⟨m, rfl⟩
        refine ⟨m + n, ?_⟩
        ext
        · simp [zpow_add]
        · simp only [Int.cast_add]
          ring }

/-- The **mapping torus** of a homeomorphism `φ` of a topological space `X`: the quotient of
`X × ℝ` by the action of the integers `n • (x, t) = (φ ^ n x, t + n)`, with the quotient
topology.  Every point has a representative `(x, t)` with `0 ≤ t ≤ 1`, and two such
representatives give the same point only if they are equal or are `(x, 0)` and `(φ x, 1)`, so
this is the cylinder `X × [0, 1]` with its end `X × {0}` glued to the end `X × {1}` by `φ`.
Gluing `(x, 1)` to `(φ x, 0)` instead gives the mapping torus of the inverse of `φ` in this
sense, a homeomorphic space. -/
def MappingTorusB (φ : X ≃ₜ X) : Type u :=
  Quotient (MappingTorusB.setoid φ)

namespace MappingTorusB

instance instTopologicalSpace (φ : X ≃ₜ X) : TopologicalSpace (MappingTorusB φ) :=
  inferInstanceAs (TopologicalSpace (Quotient (setoid φ)))

/-- The quotient map from `X × ℝ` onto the mapping torus of `φ`: it sends a point to its orbit
under the action `n • (x, t) = (φ ^ n x, t + n)` of the integers.  The inclusion of `X` as the
fibre at height zero is `x ↦ mk φ (x, 0)`. -/
def mk (φ : X ≃ₜ X) (a : X × ℝ) : MappingTorusB φ :=
  Quotient.mk (setoid φ) a

/-- The projection of the mapping torus of `φ` onto the circle: the class of `(x, t)` is sent to
`exp (2πit)`.  Its fibres are copies of `X`, and going once around the circle in the positive
direction carries a point `x` of the fibre to `φ⁻¹ x`, since `(x, t + 1)` and `(φ⁻¹ x, t)` have
the same class.

See more: standard textbooks
Convention: the circle is Mathlib's `Circle`, the unit circle of the complex plane, and the real coordinate `t` is sent to `Circle.exp (2 * π * t)`. -/
noncomputable def proj (φ : X ≃ₜ X) : C(MappingTorusB φ, Circle) where
  toFun := Quotient.lift (fun a : X × ℝ => Circle.exp (2 * π * a.2)) (by
    rintro a b ⟨n, rfl⟩
    have h : 2 * π * (a.2 + n) = 2 * π * a.2 + n * (2 * π) := by ring
    simp only [h, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one])
  continuous_toFun := Continuous.quotient_lift (by fun_prop) _

end MappingTorusB
