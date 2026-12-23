/-
Tests for the exterior of the unknot and its homeomorphism with the solid torus.
-/
import Canon.Published5.UnknotExterior
import Canon.Knot.Exterior.Sanity
import Canon.Knot.SphereUnknot
import Canon.Manifold3.SolidTorusCore
import Canon.Lemmas.Knot.SphereTrefoil

/-!
# Tests for the exterior of the unknot

## The exterior

* `isExterior_unknotExterior`: the set is an exterior of the unknot, the complement of an open
  tubular neighbourhood.
* `exists_homeomorph_image_unknotExterior`: the exchange of the two complex coordinates carries it
  onto the closed tube that was removed, so that the 3-sphere is a union of two solid tori that
  meet in their boundary tori.

## The homeomorphism onto the solid torus

* `unknotExteriorHomeomorph_value`, `unknotExteriorHomeomorph_boundary`: its values at a point
  inside and at the points of the boundary torus.  On the boundary torus a meridian of the unknot
  goes to a curve `{a} × S¹`, and a parallel of the unknot to a curve `∂D² × {b}`, which bounds a
  disc in the solid torus.
* `norm_fst_unknotExteriorHomeomorph_eq_one_iff`: the boundary torus goes to `∂D² × S¹`.
* `isSolidTorusCore_unknotExterior`: the great circle `z = 0` goes to the core `{0} × S¹`.

## A non-example

* `isEmpty_homeomorph_of_isExterior_trefoil`: no exterior of the trefoil is a solid torus.
-/

namespace Published5

open Metric Set
open scoped ContinuousMap

/-- The number `|w|²` is the sum of the squares of the last two coordinates. -/
theorem norm_wCoord_sq (x : EuclideanSpace ℝ (Fin 4)) : ‖wCoord x‖ ^ 2 = x 2 ^ 2 + x 3 ^ 2 := by
  rw [wCoord, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]

/-- Property. The set `unknotExterior` is an exterior of the unknot: the complement of an open
tubular neighbourhood of the great circle `w = 0`. -/
theorem isExterior_unknotExterior : Knot.IsExterior Knot.sphereUnknot unknotExterior := by
  have h : unknotExterior = {x | 1 / 2 ≤ x.1 2 ^ 2 + x.1 3 ^ 2} := by
    ext x
    change ¬ ‖wCoord x‖ ^ 2 < 1 / 2 ↔ 1 / 2 ≤ x.1 2 ^ 2 + x.1 3 ^ 2
    rw [norm_wCoord_sq, not_lt]
  rw [h]
  exact Knot.isExterior_greatCircle

/-- Property. A homeomorphism of the 3-sphere, the exchange of the two complex coordinates, carries
the exterior of the unknot onto the closed tube around the unknot. -/
theorem exists_homeomorph_image_unknotExterior :
    ∃ f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      f '' unknotExterior =
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | ‖wCoord x‖ ^ 2 ≤ 1 / 2} := by
  let A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.addRight (2 : Fin 4))
  let f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    A.toHomeomorph.subtype (fun x => by simp)
  refine ⟨f, ?_⟩
  rw [Homeomorph.image_eq_preimage_symm]
  ext x
  have hz : wCoord (f.symm x) = zCoord x := by
    simp [f, A, wCoord, zCoord]
  have h1 := norm_sq_add_norm_sq x
  change ¬ ‖wCoord (f.symm x)‖ ^ 2 < 1 / 2 ↔ ‖wCoord x‖ ^ 2 ≤ 1 / 2
  rw [hz, not_lt]
  constructor <;> intro h <;> linarith

/-- Value. The point `(0, 3/5, 0, -4/5)`, with the complex coordinates `3i/5` and `-4i/5`, goes to
`(3i/4, -i)`. -/
theorem unknotExteriorHomeomorph_value (x : unknotExterior)
    (hx : (x.1 : EuclideanSpace ℝ (Fin 4)) = !₂[0, 3 / 5, 0, -4 / 5]) :
    ((unknotExteriorHomeomorph x).1 : ℂ) = 3 / 4 * Complex.I ∧
      ((unknotExteriorHomeomorph x).2 : ℂ) = -Complex.I := by
  have hw : ‖wCoord x.1‖ = 4 / 5 := by
    rw [hx]
    simp [wCoord]
  constructor
  · change zCoord x.1 / (‖wCoord x.1‖ : ℂ) = _
    rw [hw, hx]
    simp [zCoord]
    ring
  · change wCoord x.1 / (‖wCoord x.1‖ : ℂ) = _
    rw [hw, hx]
    simp [wCoord]
    ring

/-- Value. The point `(a, b) / √2` of the boundary torus, where `a` and `b` lie on the unit circle,
goes to `(a, b)`.  So the meridian `b ↦ (a, b) / √2` of the unknot goes to the curve `{a} × S¹`,
and the parallel `a ↦ (a, b) / √2` of the unknot to the meridian `∂D² × {b}` of the solid torus. -/
theorem unknotExteriorHomeomorph_boundary (a b : Circle) :
    ∃ x : unknotExterior, zCoord x.1 = a / √2 ∧ wCoord x.1 = b / √2 ∧
      ((unknotExteriorHomeomorph x).1 : ℂ) = a ∧ (unknotExteriorHomeomorph x).2 = b := by
  have ha : (a : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (Circle.norm_coe a).le
  have h2 : √(1 + ‖(a : ℂ)‖ ^ 2) = √2 := by
    rw [Circle.norm_coe]
    norm_num
  have h := unknotExteriorHomeomorph.apply_symm_apply (⟨a, ha⟩, b)
  refine ⟨unknotExteriorHomeomorph.symm (⟨a, ha⟩, b), ?_, ?_, ?_, ?_⟩
  · change zCoord (rayPoint a b) = _
    rw [zCoord_rayPoint, h2, Complex.ofReal_inv, inv_mul_eq_div]
  · change wCoord (rayPoint a b) = _
    rw [wCoord_rayPoint, h2, Complex.ofReal_inv, inv_mul_eq_div]
  · rw [h]
  · rw [h]

/-- Property. The boundary torus `|w|² = 1 / 2` of the tube goes to the boundary `∂D² × S¹` of the
solid torus. -/
theorem norm_fst_unknotExteriorHomeomorph_eq_one_iff (x : unknotExterior) :
    ‖((unknotExteriorHomeomorph x).1 : ℂ)‖ = 1 ↔ ‖wCoord x.1‖ ^ 2 = 1 / 2 := by
  have h1 := norm_sq_add_norm_sq x.1
  change ‖zCoord x.1 / (‖wCoord x.1‖ : ℂ)‖ = 1 ↔ _
  rw [norm_div, Complex.norm_real, norm_norm, div_eq_one_iff_eq (norm_wCoord_pos x).ne',
    ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  constructor <;> intro h <;> linarith

/-- Property. The great circle `z = 0` is a core of the solid torus `unknotExterior`. -/
theorem isSolidTorusCore_unknotExterior :
    Manifold3.IsSolidTorusCore unknotExterior {x | zCoord x = 0} := by
  refine ⟨unknotExteriorHomeomorph, ?_⟩
  have key : ∀ x : unknotExterior,
      ((unknotExteriorHomeomorph x).1 : ℂ) = 0 ↔ zCoord x.1 = 0 := fun x => by
    change zCoord x.1 / (‖wCoord x.1‖ : ℂ) = 0 ↔ _
    rw [div_eq_zero_iff, or_iff_left (Complex.ofReal_ne_zero.2 (norm_wCoord_pos x).ne')]
  ext x
  constructor
  · intro hx
    have hx' : zCoord x = 0 := hx
    have hm : x ∈ unknotExterior :=
      mem_unknotExterior.2 (by rw [hx', norm_zero]; exact norm_nonneg _)
    exact ⟨⟨x, hm⟩, (key ⟨x, hm⟩).2 hx', rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact (key y).1 hy

/-- If the fundamental groups of a space are commutative, so are those of a homotopy equivalent
space. -/
theorem mul_comm_fundamentalGroup_of_homotopyEquiv {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₕ Y)
    (h : ∀ (y : Y) (p q : FundamentalGroup Y y), p * q = q * p) (x : X)
    (p q : FundamentalGroup X x) : p * q = q * p := by
  apply (FundamentalGroupoidFunctor.equivOfHomotopyEquiv e).functor.map_injective
  exact ((FundamentalGroupoidFunctor.equivOfHomotopyEquiv e).functor.map_comp q p).trans
    ((h _ _ _).trans
      ((FundamentalGroupoidFunctor.equivOfHomotopyEquiv e).functor.map_comp p q).symm)

/-- An exterior of a knot is homotopy equivalent to the complement of the knot. -/
theorem nonempty_homotopyEquiv_of_isExterior {K E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h : Knot.IsExterior K E) : Nonempty (↥Kᶜ ≃ₕ ↥E) := by
  obtain ⟨H, hH, h0, h1, hE⟩ := h.exists_deformationRetraction
  refine ⟨⟨⟨fun x => ⟨(H (x, 1)).1, h1 x⟩, by fun_prop⟩,
    ⟨fun x => ⟨x.1, disjoint_right.1 h.disjoint x.2⟩, by fun_prop⟩, ⟨?_⟩, ⟨?_⟩⟩⟩
  · exact (ContinuousMap.Homotopy.symm ⟨⟨fun q => H (q.2, q.1), by fun_prop⟩, h0, fun _ => rfl⟩)
  · have h2 : ∀ x : E, (H (⟨x.1, disjoint_right.1 h.disjoint x.2⟩, 1)).1 = x.1 := fun x =>
      congrArg Subtype.val (hE _ 1 x.2)
    exact (ContinuousMap.Homotopy.refl _).cast rfl
      (ContinuousMap.ext fun x => Subtype.ext (h2 x))

/-- Non-example. No exterior of the trefoil is a solid torus: the fundamental group of the
complement of the trefoil is not commutative. -/
theorem isEmpty_homeomorph_of_isExterior_trefoil
    {E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h : Knot.IsExterior (range Knot.SphereTrefoil.curve) E) :
    IsEmpty (E ≃ₜ closedBall (0 : ℂ) 1 × Circle) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨x, p, q, hpq⟩ :=
    Knot.SphereTrefoil.exists_mul_ne_mul_fundamentalGroup_compl_range_curve
  obtain ⟨e₁⟩ := nonempty_homotopyEquiv_of_isExterior h
  obtain ⟨e₂⟩ := nonempty_homotopyEquiv_of_isExterior isExterior_unknotExterior
  exact hpq (mul_comm_fundamentalGroup_of_homotopyEquiv
    (e₁.trans ((e.trans unknotExteriorHomeomorph.symm).toHomotopyEquiv.trans e₂.symm))
    Knot.SphereTrefoil.mul_comm_fundamentalGroup_compl_greatCircle x p q)

end Published5
