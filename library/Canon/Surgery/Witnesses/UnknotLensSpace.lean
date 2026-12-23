/-
Surgery on the unknot with coefficient `p/q` gives a lens space.
-/
import Canon.Manifold3.LensSpace
import Canon.Manifold3.DehnSurgery
import Canon.Lemmas.Manifold3.LensSpace.Homeomorph
import Canon.Lemmas.Manifold3.DehnSurgery
import Canon.Lemmas.Manifold3.DehnSurgeryUnique
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Lemmas.Surgery.SolidTorusLensSpace
import Canon.Lemmas.Surgery.UnknotSurgery
import Canon.Surgery.Witnesses.UnknotTwist
import Canon.Surgery.Witnesses.UnknotSolidTorus

/-!
# Surgery on the unknot and lens spaces

The unknot of `S³` is the great circle `x₂ = x₃ = 0` with its standard tube
`Knot.SphereTube.tube 0`. Its exterior is a solid torus, and the surgery with coefficient `p/q`
is the filling of this solid torus along the curve `u ↦ (u ^ q, u ^ p)` of its boundary
(`Surgery.Unknot.isDehnSurgery_tube_zero_iff`). On the other hand the lens space `L(p, q)` is the
solid torus filled along `u ↦ (u ^ (-q), u ^ p)`
(`Surgery.Unknot.isDehnFilling_solidTorus_lensSpace`), and the fillings of the solid torus along
these curves are known (`Canon.Lemmas.Surgery.SolidTorusLensSpace`).

* `Surgery.Unknot.isDehnSurgery_tube_zero_lensSpace_neg`,
  `Surgery.Unknot.isDehnSurgery_tube_zero_lensSpace`: for `p ≥ 1` and `q` coprime to `p`, the
  surgery on the unknot with coefficient `p/q` gives `L(p, -q)`, which is homeomorphic to
  `L(p, q)`.
* `Surgery.Unknot.isDehnSurgery_tube_zero_lensSpace_iff`: the spaces obtained by this surgery are
  exactly the spaces homeomorphic to `L(p, q)`.
* `Surgery.Unknot.nonempty_homeomorph_circle_prod_sphere_of_isDehnSurgery`: a surgery with
  coefficient `0/q` gives `S¹ × S²`.
* `Surgery.Unknot.nonempty_fundamentalGroup_mulEquiv_of_isDehnSurgery`,
  `Surgery.Unknot.nonempty_homologyOne_linearEquiv_of_isDehnSurgery`: for all integers `p`, `q`
  the fundamental group and the first integral homology group of the result of the surgery with
  coefficient `p/q` are cyclic of order `|p|`, infinite cyclic for `p = 0`.
* `Surgery.Unknot.isDehnSurgery_tube_zero_sphere_iff`: the surgery with coefficient `p/q` on the
  unknot gives back the 3-sphere exactly when `p = ± 1`.
-/

universe u

open Metric Real

namespace Surgery.Unknot

/-- The surgery on the 3-sphere along the standard tube of the great circle with coefficient
`p/q`, for `p ≥ 1` and `q` coprime to `p`, gives the lens space `L(p, -q)`. -/
theorem isDehnSurgery_tube_zero_lensSpace_neg (p : ℕ) (hp : 0 < p) (q : ℤ)
    (hpq : IsCoprime (p : ℤ) q) :
    Manifold3.IsDehnSurgery (Knot.SphereTube.tube 0) (fun _ => (p : ℤ)) (fun _ => q)
      (Manifold3.LensSpace p (-q)) := by
  refine (isDehnSurgery_tube_zero_iff (p : ℤ) q _).2 ?_
  have h := isDehnFilling_solidTorus_lensSpace p hp (-q) hpq.neg_right
  simp only [neg_neg] at h
  exact h

/-- The surgery on the 3-sphere along the standard tube of the great circle with coefficient
`p/q`, for `p ≥ 1` and `q` coprime to `p`, gives the lens space `L(p, q)`: it gives `L(p, -q)`,
and the conjugation of the second coordinate is a homeomorphism of `L(p, -q)` onto `L(p, q)`. -/
theorem isDehnSurgery_tube_zero_lensSpace (p : ℕ) (hp : 0 < p) (q : ℤ)
    (hpq : IsCoprime (p : ℤ) q) :
    Manifold3.IsDehnSurgery (Knot.SphereTube.tube 0) (fun _ => (p : ℤ)) (fun _ => q)
      (Manifold3.LensSpace p q) := by
  obtain ⟨e, -⟩ := Manifold3.ComplexSphere.exists_homeomorph_of_modEq_neg
    (f := Manifold3.LensSpace.mk p (-q)) (g := Manifold3.LensSpace.mk p q)
    isQuotientMap_quotient_mk' isQuotientMap_quotient_mk' (Circle.exp_two_pi_div_pow_self p)
    (fun _ _ => Quotient.eq (r := Manifold3.lensSetoid p (-q)))
    (fun _ _ => Quotient.eq (r := Manifold3.lensSetoid p q)) (by rw [neg_neg])
  exact (isDehnSurgery_tube_zero_lensSpace_neg p hp q hpq).of_homeomorph e

variable {W : Type u} [TopologicalSpace W]

/-- The spaces obtained from the 3-sphere by the surgery along the standard tube of the great
circle with coefficient `p/q`, for `p ≥ 1` and `q` coprime to `p`, are the spaces homeomorphic
to the lens space `L(p, q)`. -/
theorem isDehnSurgery_tube_zero_lensSpace_iff (p : ℕ) (hp : 0 < p) (q : ℤ)
    (hpq : IsCoprime (p : ℤ) q) :
    Manifold3.IsDehnSurgery (Knot.SphereTube.tube 0) (fun _ => (p : ℤ)) (fun _ => q) W ↔
      Nonempty (Manifold3.LensSpace p q ≃ₜ W) :=
  ⟨fun h => (isDehnSurgery_tube_zero_lensSpace p hp q hpq).nonempty_homeomorph h,
    fun ⟨e⟩ => (isDehnSurgery_tube_zero_lensSpace p hp q hpq).of_homeomorph e⟩

/-- Every space obtained from the 3-sphere by the surgery along the standard tube of the great
circle with coefficient `0/q` is homeomorphic to `S¹ × S²`. -/
theorem nonempty_homeomorph_circle_prod_sphere_of_isDehnSurgery (q : ℤ)
    (h : Manifold3.IsDehnSurgery (Knot.SphereTube.tube 0) (fun _ => (0 : ℤ)) (fun _ => q) W) :
    Nonempty (W ≃ₜ Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  rcases Int.isUnit_iff.1 (isCoprime_zero_left.1 (h.isCoprime 0)) with rfl | rfl
  · exact h.nonempty_homeomorph isDehnSurgery_tube_zero
  · exact (h.of_neg (p' := fun _ => 0) (q' := fun _ => 1)
      fun _ => Or.inr ⟨by simp, by simp⟩).nonempty_homeomorph isDehnSurgery_tube_zero

/-- A space obtained from the 3-sphere by the surgery along the standard tube of the great circle
with coefficient `p/q` is path connected, and its fundamental group is cyclic of order `|p|`,
infinite cyclic for `p = 0`, at every base point. -/
theorem pathConnectedSpace_and_nonempty_fundamentalGroup_mulEquiv {p q : ℤ}
    (h : Manifold3.IsDehnSurgery (Knot.SphereTube.tube 0) (fun _ => p) (fun _ => q) W) :
    PathConnectedSpace W ∧
      ∀ x : W, Nonempty (FundamentalGroup W x ≃* Multiplicative (ZMod p.natAbs)) :=
  pathConnectedSpace_and_nonempty_fundamentalGroup_mulEquiv_of_isDehnFilling
    ((isDehnSurgery_tube_zero_iff p q W).1 h)

/-- The fundamental group of a space obtained from the 3-sphere by the surgery along the standard
tube of the great circle with coefficient `p/q` is cyclic of order `|p|`, infinite cyclic for
`p = 0`, at every base point. -/
theorem nonempty_fundamentalGroup_mulEquiv_of_isDehnSurgery {p q : ℤ}
    (h : Manifold3.IsDehnSurgery (Knot.SphereTube.tube 0) (fun _ => p) (fun _ => q) W) (x : W) :
    Nonempty (FundamentalGroup W x ≃* Multiplicative (ZMod p.natAbs)) :=
  (pathConnectedSpace_and_nonempty_fundamentalGroup_mulEquiv h).2 x

/-- The first integral homology group of a space obtained from the 3-sphere by the surgery along
the standard tube of the great circle with coefficient `p/q` is cyclic of order `|p|`, infinite
cyclic for `p = 0`. The homology is the singular homology of Mathlib with coefficients in a
module `B₀` isomorphic to `ℤ`. -/
theorem nonempty_homologyOne_linearEquiv_of_isDehnSurgery {p q : ℤ}
    (h : Manifold3.IsDehnSurgery (Knot.SphereTube.tube 0) (fun _ => p) (fun _ => q) W)
    {B₀ : ModuleCat.{u} ℤ} (ψ : B₀ ≃ₗ[ℤ] ℤ) :
    Nonempty ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj B₀).obj
      (TopCat.of W)) ≃ₗ[ℤ] ZMod p.natAbs) := by
  obtain ⟨hW, hπ⟩ := pathConnectedSpace_and_nonempty_fundamentalGroup_mulEquiv h
  obtain ⟨x⟩ : Nonempty W := inferInstance
  obtain ⟨e⟩ := hπ x
  exact ⟨(Hurewicz.homologyOneEquivOfMulEquiv ψ x e).trans (TensorProduct.lid ℤ (ZMod p.natAbs))⟩

/-- The surgery on the 3-sphere along the standard tube of the great circle with coefficient
`p/q` gives the 3-sphere exactly when `p = ± 1`. -/
theorem isDehnSurgery_tube_zero_sphere_iff (p q : ℤ) :
    Manifold3.IsDehnSurgery (Knot.SphereTube.tube 0) (fun _ => p) (fun _ => q)
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ↔ p = 1 ∨ p = -1 :=
  (isDehnSurgery_tube_zero_iff p q _).trans (isDehnFilling_solidTorus_sphere_iff q p)

end Surgery.Unknot
