import Canon.Topology.Isotopy
import Canon.Topology.Surface.MarkedSurface.Triangulation
import Mathlib.Geometry.Manifold.Instances.Sphere

noncomputable section

namespace PuncturedTorusExample

open Set

/-- The torus `S¹ × S¹`, the product of two unit circles in `ℂ`.
Catalogue: qt-def-the-set-s-of-indexed-ideal-triangulations. -/
abbrev Torus : Type := Circle × Circle

/-- The model of the torus: the product of two copies of the boundaryless model `ℝ¹` of the
circle, so the model space is `ℝ¹ × ℝ¹`, of dimension two.
Catalogue: qt-def-the-set-s-of-indexed-ideal-triangulations. -/
abbrev torusModel : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
    (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))) :=
  (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 1))).prod
    (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 1)))

/-- The once-punctured torus: the compact Hausdorff surface `S¹ × S¹`, without boundary, with
the one puncture `(1, 1)`.
Catalogue: qt-def-the-set-s-of-indexed-ideal-triangulations. -/
def puncturedTorus : PuncturedSurface torusModel Torus where
  punctures := {(1, 1)}
  meets_boundary x hx := by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact hx.elim
  finrank_eq := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin]
  compactSpace := inferInstance
  t2Space := inferInstance

/-- The torus has no boundary: the condition that every boundary component meets a puncture is
met because there is no boundary at all.
Catalogue: qt-def-the-set-s-of-indexed-ideal-triangulations. -/
theorem boundary_torus : torusModel.boundary Torus = ∅ :=
  ModelWithCorners.Boundaryless.boundary_eq_empty

/-- A point of the torus lies on the punctured torus exactly when it is not the puncture `(1, 1)`.
Catalogue: qt-def-the-set-s-of-indexed-ideal-triangulations. -/
theorem mem_carrier (p : Torus) : p ∈ puncturedTorus.carrier ↔ p ≠ (1, 1) := by
  simp [PuncturedSurface.carrier, puncturedTorus]

/-- The shear of the torus at time `s`: `(z, w) ↦ (z · e^{i π s (Im w)²}, w)`.
Catalogue: qt-def-the-set-s-of-indexed-ideal-triangulations. -/
def shearFun (s : ℝ) (p : Torus) : Torus :=
  (p.1 * Circle.exp (Real.pi * s * ((p.2 : ℂ).im) ^ 2), p.2)

/-- The shear depends continuously on the time and the point jointly.
Catalogue: qt-def-the-set-s-of-indexed-ideal-triangulations. -/
theorem continuous_shearFun : Continuous fun q : ℝ × Torus => shearFun q.1 q.2 := by
  have him : Continuous fun q : ℝ × Torus => ((q.2.2 : ℂ).im) :=
    Complex.continuous_im.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
  refine Continuous.prodMk ?_ (continuous_snd.comp continuous_snd)
  exact (continuous_fst.comp continuous_snd).mul
    (Circle.exp.continuous.comp ((continuous_const.mul continuous_fst).mul (him.pow 2)))

/-- The shear at time `-s` undoes the shear at time `s`.
Catalogue: qt-def-the-set-s-of-indexed-ideal-triangulations. -/
theorem shearFun_neg_shearFun (s : ℝ) (p : Torus) : shearFun (-s) (shearFun s p) = p := by
  refine Prod.ext ?_ rfl
  change p.1 * Circle.exp (Real.pi * s * ((p.2 : ℂ).im) ^ 2) *
    Circle.exp (Real.pi * -s * ((p.2 : ℂ).im) ^ 2) = p.1
  rw [mul_assoc, ← Circle.exp_add,
    show Real.pi * s * ((p.2 : ℂ).im) ^ 2 + Real.pi * -s * ((p.2 : ℂ).im) ^ 2 = 0 by ring,
    Circle.exp_zero, mul_one]

/-- The shear of the torus at time `s`, a homeomorphism with inverse the shear at time `-s`.
Catalogue: qt-def-the-set-s-of-indexed-ideal-triangulations. -/
def shear (s : ℝ) : Torus ≃ₜ Torus where
  toFun := shearFun s
  invFun := shearFun (-s)
  left_inv := shearFun_neg_shearFun s
  right_inv p := by simpa using shearFun_neg_shearFun (-s) p
  continuous_toFun := continuous_shearFun.comp (continuous_const.prodMk continuous_id)
  continuous_invFun := continuous_shearFun.comp (continuous_const.prodMk continuous_id)

/-- The shear fixes the puncture and moves no other point onto it: it fixes the circle `w = 1`.
Catalogue: qt-def-the-set-s-of-indexed-ideal-triangulations. -/
theorem shearFun_eq_one_iff (s : ℝ) (p : Torus) : shearFun s p = (1, 1) ↔ p = (1, 1) := by
  constructor
  · intro h
    have h2 : p.2 = 1 := congrArg Prod.snd h
    have h1 := congrArg Prod.fst h
    change p.1 * Circle.exp (Real.pi * s * ((p.2 : ℂ).im) ^ 2) = 1 at h1
    rw [h2] at h1
    simp only [Circle.coe_one, Complex.one_im, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, Circle.exp_zero, mul_one] at h1
    exact Prod.ext h1 h2
  · rintro rfl
    refine Prod.ext ?_ rfl
    change (1 : Circle) * Circle.exp (Real.pi * s * (((1 : Circle) : ℂ).im) ^ 2) = 1
    simp

/-- The shear at time `s`, restricted to the punctured torus: a homeomorphism of it.
Catalogue: qt-def-the-set-s-of-indexed-ideal-triangulations. -/
def shearCarrier (s : ℝ) : puncturedTorus.carrier ≃ₜ puncturedTorus.carrier :=
  (shear s).subtype fun p => by
    rw [mem_carrier, mem_carrier]
    exact (shearFun_eq_one_iff s p).not.symm

/-- The point `(1, i)` of the punctured torus.
Catalogue: qt-def-the-set-s-of-indexed-ideal-triangulations. -/
def pointI : puncturedTorus.carrier :=
  ⟨(1, Circle.exp (Real.pi / 2)), by
    rw [mem_carrier]
    intro h
    have h2 := congrArg (fun p : Torus => ((p.2 : ℂ)).im) h
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_two,
      Circle.coe_one, Complex.one_im] at h2
    exact one_ne_zero h2⟩

/-- The imaginary part of `i = e^{i π / 2}` is `1`.
Catalogue: qt-def-the-set-s-of-indexed-ideal-triangulations. -/
theorem im_exp_pi_div_two : ((Circle.exp (Real.pi / 2) : Circle) : ℂ).im = 1 := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_two]

/-- The shear at time `1` sends `(1, i)` to `(e^{iπ}, i) = (-1, i)`.
Catalogue: qt-def-the-set-s-of-indexed-ideal-triangulations. -/
theorem shearCarrier_one_pointI :
    (shearCarrier 1 pointI).1 = (Circle.exp Real.pi, Circle.exp (Real.pi / 2)) := by
  refine Prod.ext ?_ rfl
  change (1 : Circle) * Circle.exp (Real.pi * 1 * ((Circle.exp (Real.pi / 2) : ℂ).im) ^ 2) =
    Circle.exp Real.pi
  rw [im_exp_pi_div_two]
  simp

/-- The shear at time `1` is not the identity of the punctured torus: it moves `(1, i)`.
Catalogue: qt-def-the-set-s-of-indexed-ideal-triangulations. -/
theorem shearCarrier_one_ne_refl : shearCarrier 1 ≠ Homeomorph.refl _ := by
  intro h
  have h1 := congrArg (fun g : puncturedTorus.carrier ≃ₜ puncturedTorus.carrier =>
    (g pointI).1.1) h
  change (shearCarrier 1 pointI).1.1 = 1 at h1
  rw [shearCarrier_one_pointI] at h1
  exact Circle.exp_pi_ne_one h1

/-- The shear at time `1` is isotopic to the identity of the punctured torus, through the shears
at times `t ∈ [0, 1]`.
Catalogue: qt-def-the-set-s-of-indexed-ideal-triangulations. -/
theorem isotopic_shearCarrier_one : (Homeomorph.refl _).IsotopicB (shearCarrier 1) :=
  ⟨{ toFun := fun q => shearCarrier q.1 q.2
     continuous_toFun := by
       refine Continuous.subtype_mk ?_ _
       exact continuous_shearFun.comp ((continuous_subtype_val.comp continuous_fst).prodMk
         (continuous_subtype_val.comp continuous_snd))
     map_zero_left := fun x => by
       refine Subtype.ext (Prod.ext ?_ rfl)
       change x.1.1 * Circle.exp (Real.pi * ((0 : unitInterval) : ℝ) * ((x.1.2 : ℂ).im) ^ 2) =
         x.1.1
       simp
     map_one_left := fun x => by
       change shearCarrier ((1 : unitInterval) : ℝ) x = shearCarrier 1 x
       rw [Set.Icc.coe_one] },
    fun t => (shearCarrier t).isHomeomorph⟩

end PuncturedTorusExample
