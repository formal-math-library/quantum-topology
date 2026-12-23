/-
The space of fibres of a Seifert fibration.
-/
import Canon.Manifold3.SeifertFibred
import Canon.TopManifold.Boundary

/-!
# The base of a Seifert fibration

The base of a Seifert fibration `S` of a 3-manifold `M` is the space `Quotient S.fibres` of its
fibres.  For a fibred solid torus it is a disc.

## Main definitions

* `Published3.Seifert.orbitMap p q`: the map from the fibred solid torus of type `(p, q)` onto its
  disc of fibres.
* `Published3.Seifert.regularPoints S`: the points of the base that are regular fibres.
* `Published3.Seifert.exceptionalPoints S`: the points of the base that are exceptional fibres.
* `Published3.Seifert.baseInterior S`: the points of the base that are fibres without boundary
  points of `M`.
-/

open Manifold3 Metric Topology

namespace Published3.Seifert

/-- The projection of the **fibred solid torus of type `(p, q)`**, with `p` and `q` coprime and
`q > 0`, onto its space of fibres, which is a disc: the map `(z, w) ↦ z ^ q * w ^ (-p)` from
`D² × S¹` to `D²`.  It takes one value on each fibre `{(θ ^ p * z, θ ^ q * w) | θ ∈ S¹}` and
different values on different fibres.  The core goes to the centre of the disc, a cone point of
order `q`.

Convention: `q` is the multiplicity of the core, as in `Manifold3.fibredSolidTorus`; the quotient by the fibres is identified with `D²`, on the meridian disc `w = 1` by `z ↦ z ^ q`; the formula is kept for `q = 0` and for `p`, `q` not coprime, which are no types of fibred solid tori.

See more: wilkes-profinite-rigidity-seifert p.23
See more: cmmn-complexity-non-orientable p.4 -/
noncomputable def orbitMap (p : ℤ) (q : ℕ) (x : closedBall (0 : ℂ) 1 × Circle) :
    closedBall (0 : ℂ) 1 :=
  ⟨(x.1 : ℂ) ^ q * (x.2 ^ (-p) : Circle), by
    rw [mem_closedBall_zero_iff, norm_mul, norm_pow, Circle.norm_coe, mul_one]
    exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp x.1.2)⟩

variable {M : Type*} [TopologicalSpace M]

/-- The **regular points** of the base of a Seifert fibration: the fibres with a neighbourhood `N`,
a union of fibres, that some homeomorphism carries onto `D² × S¹` and its fibres to the circles
`{z} × S¹`.

The fibre need not be the core of `N`.  It may lie on the boundary of `M`, and then `N` is what the
source calls a half solid torus.

See more: cmmn-complexity-non-orientable p.5 -/
def regularPoints (S : SeifertFibration M) : Set (Quotient S.fibres) :=
  {b | ∃ (N : Set M) (e : N ≃ₜ closedBall (0 : ℂ) 1 × Circle),
    N ∈ 𝓝ˢ (Quotient.mk S.fibres ⁻¹' {b}) ∧ (∀ x y, S.fibres x y → x ∈ N → y ∈ N) ∧
      Setoid.comap Subtype.val S.fibres = Setoid.comap e (fibredSolidTorus 0 1)}

/-- The **exceptional points** of the base of a Seifert fibration: the fibres that are not regular.
They are the points of the base over no neighbourhood of which the projection of the 3-manifold is
a trivial circle bundle.

See more: cmmn-complexity-non-orientable p.5 -/
def exceptionalPoints (S : SeifertFibration M) : Set (Quotient S.fibres) :=
  (regularPoints S)ᶜ

/-- The **interior of the base** of a Seifert fibration of a 3-manifold `M`, which may have a
boundary: the fibres that contain no boundary point of `M`.  The base is a surface with boundary,
and this is its interior; the other fibres make up the boundary of `M`.

See more: standard textbooks -/
def baseInterior (S : SeifertFibration M) : Set (Quotient S.fibres) :=
  (Quotient.mk S.fibres '' TopManifold.boundary 3 M)ᶜ

end Published3.Seifert
