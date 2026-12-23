/-
Circle actions on the solid torus and on the 3-sphere, their orbits and their orbit spaces.
-/
import Canon.Lemmas.Manifold3.SeifertFibred.Sphere
import Canon.Manifold3.SeifertFibred

/-!
# Circle actions with Seifert fibres for orbits

The solid torus is `D² × S¹`, with `D²` the closed unit disc of `ℂ` and `S¹` the unit circle
`Circle`.  The 3-sphere is the unit sphere of `ℝ⁴ = ℂ²`: a point `x = (x₀, x₁, x₂, x₃)` has the
complex coordinates `u = x₀ + i x₁` and `v = x₂ + i x₃`.

## Main definitions

* `Published3.Seifert.solidTorusAction p q`: the circle action `θ • (z, w) = (θ ^ p z, θ ^ q w)`
  on the solid torus.
* `Published3.Seifert.sphereFibres a b`: the partition of the 3-sphere into the orbits of the
  circle action `θ • (u, v) = (θ ^ a u, θ ^ b v)`.
* `Published3.Seifert.sphereFibration a b`: the Seifert fibration of the 3-sphere of type
  `(a, b)`, with these orbits for fibres.
-/

noncomputable section

namespace Published3.Seifert

open Manifold3 Metric

/-- The **circle action of type `(p, q)` on the solid torus** `D² × S¹`: the element `θ` of the
circle sends the point `(z, w)` to `(θ ^ p * z, θ ^ q * w)`.  For `q ≠ 0` its orbits are the fibres
of the fibred solid torus of type `(p, q)`.

See more: standard textbooks -/
abbrev solidTorusAction (p q : ℤ) : MulAction Circle (closedBall (0 : ℂ) 1 × Circle) where
  smul θ x := (⟨(θ ^ p : Circle) * (x.1 : ℂ), by
    simpa [Circle.norm_coe] using mem_closedBall_zero_iff.mp x.1.2⟩, θ ^ q * x.2)
  one_smul x := Prod.ext (Subtype.ext (by simp [HSMul.hSMul])) (by simp [HSMul.hSMul])
  mul_smul θ η x := Prod.ext (Subtype.ext (by simp [HSMul.hSMul, mul_zpow, mul_assoc]))
    (by simp [HSMul.hSMul, mul_zpow, mul_assoc])

/-- The **fibres of type `(a, b)` of the 3-sphere**: the partition of the sphere into the orbits
of the circle action `θ • (u, v) = (θ ^ a * u, θ ^ b * v)`.  For coprime `a` and `b`, both non-zero,
they are the fibres of a Seifert fibration; for `a = b = 1` they are those of the Hopf fibration.

See more: purcell-hyperbolic-knot-theory p.167
Convention: the fibres of the source's two solid tori are given as the orbits of one circle action on the sphere; the solid torus around the circle `u = 0` is of type `(a, b)`, the one around `v = 0` of type `(b, a)`; the formula is kept for all integers. -/
def sphereFibres (a b : ℤ) : Setoid (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) where
  r x y := ∃ θ : Circle, (⟨y.1 0, y.1 1⟩ : ℂ) = (θ ^ a : Circle) * (⟨x.1 0, x.1 1⟩ : ℂ) ∧
    (⟨y.1 2, y.1 3⟩ : ℂ) = (θ ^ b : Circle) * (⟨x.1 2, x.1 3⟩ : ℂ)
  iseqv :=
    { refl := fun x => ⟨1, by simp⟩
      symm := by
        rintro x y ⟨θ, h₁, h₂⟩
        refine ⟨θ⁻¹, ?_, ?_⟩
        · rw [h₁, ← mul_assoc, ← Circle.coe_mul, inv_zpow, inv_mul_cancel, Circle.coe_one, one_mul]
        · rw [h₂, ← mul_assoc, ← Circle.coe_mul, inv_zpow, inv_mul_cancel, Circle.coe_one, one_mul]
      trans := by
        rintro x y z ⟨θ, h₁, h₂⟩ ⟨η, h₃, h₄⟩
        refine ⟨η * θ, ?_, ?_⟩
        · rw [h₃, h₁, ← mul_assoc, ← Circle.coe_mul, mul_zpow]
        · rw [h₄, h₂, ← mul_assoc, ← Circle.coe_mul, mul_zpow] }

/-- The **Seifert fibration of type `(a, b)` of the 3-sphere**, for coprime non-zero integers `a`
and `b`: its fibres are the orbits of the circle action `θ • (u, v) = (θ ^ a * u, θ ^ b * v)`.  For
`a = b = 1` it is the Hopf fibration.

See more: purcell-hyperbolic-knot-theory p.167
Convention: the solid torus around the circle `u = 0` is of type `(a, b)`, the one around `v = 0` of type `(b, a)`. -/
def sphereFibration (a b : ℤ) (hab : IsCoprime a b) (ha : a ≠ 0) (hb : b ≠ 0) :
    SeifertFibration (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) where
  isOrientableManifold := isOrientableManifold_sphere
  fibres := sphereFibres a b
  isCircle := by
    obtain ⟨S, hS⟩ := exists_seifertFibration_sphere hab ha hb
    exact (Setoid.ext hS : S.fibres = sphereFibres a b) ▸ S.isCircle
  exists_fibredSolidTorus := by
    obtain ⟨S, hS⟩ := exists_seifertFibration_sphere hab ha hb
    exact (Setoid.ext hS : S.fibres = sphereFibres a b) ▸ S.exists_fibredSolidTorus

end Published3.Seifert
