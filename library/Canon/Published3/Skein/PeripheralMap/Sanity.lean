/-
Tests for the map of skein modules from a boundary torus.
-/
import Canon.Published3.Skein.PeripheralMap
import Canon.Lemmas.Skein.CollarAction
import Canon.Lemmas.Skein.PeripheralAction.Existence
import Canon.Lemmas.Skein.UnknotComplement.Meridian
import Canon.Lemmas.Surface.TorusOrientation
import Canon.Lemmas.Torus.Automorphism
import Canon.Skein.GluingEpimorphism

/-!
# Tests for `Published3.peripheralMap`

* A framed link of the thickened torus goes to its image under the collar.
* The map is linear over the skein algebra of the torus, so its kernel is a left ideal.
* For the solid torus it is the gluing epimorphism, for the thickened torus itself the identity.
* For a knot of the 3-sphere there is a collar taking the first circle of the torus to a longitude
  and the second one to a meridian, and the map is the same for all these collars.
-/

namespace Published3

namespace PeripheralMapSanity

open Skein Metric
open scoped Manifold ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] [T2Space X] {o : Manifold.Orientation I X} {e : (Circle × Circle) × ℝ → X}
  (h : IsCollarOfEnd Surface.torusOrientation o e) (R : Type*) [CommRing R] (A : Rˣ)

/-- The map is induced by the collar. -/
theorem peripheralMap_eq_map : peripheralMap h R A =
    SkeinModule.map (thickenedOrientation Surface.torusOrientation) o R A e :=
  LinearMap.ext fun x => h.collarAction_mk_empty R A x

/-- A framed link of the thickened torus goes to its image under the collar. -/
theorem peripheralMap_mk
    (L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ)) :
    peripheralMap h R A (SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A L) =
      SkeinModule.mk o R A (L.map e) := by
  rw [peripheralMap_eq_map]
  exact SkeinModule.map_mk h.1.contMDiff h.2.1 h.2.2.1 L

/-- The unit, the class of the empty link, goes to the class of the empty link. -/
theorem peripheralMap_one : peripheralMap h R A 1 = SkeinModule.mk o R A ∅ := by
  show collarAction h R A 1 _ = _
  rw [map_one, Module.End.one_apply]

/-- The map is linear over the skein algebra of the torus. -/
theorem peripheralMap_mul (x y : SkeinAlgebra Surface.torusOrientation R A) :
    peripheralMap h R A (x * y) = collarAction h R A x (peripheralMap h R A y) := by
  show collarAction h R A (x * y) _ = collarAction h R A x (collarAction h R A y _)
  rw [map_mul, Module.End.mul_apply]

end General

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- For the solid torus, in which the circles of slope `(0, 1)` bound discs, the map is the gluing
epimorphism of Frohman and Gelca. -/
theorem peripheralMap_solidTorus :
    peripheralMap Lens.isCollarOfEnd_shell R A = gluingEpimorphism R A :=
  peripheralMap_eq_map _ R A

/-- For the thickened torus with the collar of its upper end the map is the identity. -/
theorem peripheralMap_thickenedTorus :
    peripheralMap (isCollarOfEnd_id Surface.torusOrientation) R A = LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  exact (collarAction_id Surface.torusOrientation R A x 1).trans (mul_one x)

/-! ### Knots -/

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The rotation `(l, m) ↦ (m⁻¹, l)` of the torus. -/
noncomputable def rotation : (Circle × Circle) ≃ₘ^∞⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯
    (Circle × Circle) where
  toFun := Torus.linMap 0 (-1) 1 0
  invFun := Torus.linMap 0 1 (-1) 0
  left_inv := Torus.linMap_inverse_left (by norm_num)
  right_inv := Torus.linMap_inverse_right (by norm_num)
  contMDiff_toFun := Torus.contMDiff_linMap _ _ _ _
  contMDiff_invFun := Torus.contMDiff_linMap _ _ _ _

theorem preserves_rotation :
    Surface.torusOrientation.Preserves Surface.torusOrientation rotation :=
  Surface.preserves_torusOrientation_linMap (by norm_num)

/-- The collar `((l, m), t) ↦ T (l, e⁻ᵗ m)` of the complement of a knot, given by a tube `T`: the
first circle runs along the knot and the second one around it. -/
def IsLongitudeCollar (T : Knot.Tube K) (e : (Circle × Circle) × ℝ → K.complement) : Prop :=
  ∀ l m t, (e ((l, m), t) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
    T 0 (Complex.arg (l : ℂ), (Real.exp (-t) : ℂ) * (m : ℂ))

/-- The collar of a tube after the rotation of the torus. -/
theorem tubeCollar_rotation (T : Knot.Tube K) (l m : Circle) (t : ℝ) :
    (tubeCollar T (Prod.map rotation (id : ℝ → ℝ) ((l, m), t)) :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T.conj 0 (Complex.arg (l : ℂ), (Real.exp (-t) : ℂ) * (m : ℂ)) := by
  rw [coe_tubeCollar, Knot.Tube.conj_apply, map_mul, Complex.conj_ofReal, ← Circle.coe_inv_eq_conj]
  show T 0 (Complex.arg ((l ^ (1 : ℤ) * m ^ (0 : ℤ) : Circle) : ℂ),
    (Real.exp (-t) : ℂ) * ((l ^ (0 : ℤ) * m ^ (-1 : ℤ) : Circle) : ℂ)) = _
  rw [zpow_one, zpow_zero, mul_one, zpow_zero, one_mul, zpow_neg_one]

/-- The collar is the one of the conjugate tube, after the rotation of the torus. -/
theorem IsLongitudeCollar.eq {T : Knot.Tube K} {e : (Circle × Circle) × ℝ → K.complement}
    (he : IsLongitudeCollar T e) : e = tubeCollar T.conj ∘ Prod.map rotation (id : ℝ → ℝ) := by
  funext ⟨⟨l, m⟩, t⟩
  refine Subtype.ext ((he l m t).trans ?_)
  rw [Function.comp_apply, tubeCollar_rotation, Knot.Tube.conj_conj_apply]

/-- For every knot of the 3-sphere some zero-framed tube gives an end collar whose first circle is
a longitude and whose second circle is a meridian. -/
theorem exists_isLongitudeCollar (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ (T : Knot.Tube K) (e : (Circle × Circle) × ℝ → K.complement), T.IsZeroFramed ∧
      IsLongitudeCollar T e ∧ IsCollarOfEnd Surface.torusOrientation
        ((Manifold.sphereOrientation 3).restrictOpens K.complement) e := by
  obtain ⟨-, T, hT, h, -⟩ := exists_isKnotPeripheralAction K ℤ 1
  exact ⟨T.conj, tubeCollar T ∘ Prod.map rotation (id : ℝ → ℝ),
    (Knot.Tube.isZeroFramed_conj_iff T).2 hT, tubeCollar_rotation T,
    h.comp_prodMap rotation preserves_rotation⟩

/-- The action along such a collar is the one along the collar of the conjugate tube. -/
theorem IsLongitudeCollar.collarAction_eq {T : Knot.Tube K}
    {o : Manifold.Orientation (𝓡 3) K.complement} {e : (Circle × Circle) × ℝ → K.complement}
    (he : IsLongitudeCollar T e) (h : IsCollarOfEnd Surface.torusOrientation o e) :
    ∃ h₁ : IsCollarOfEnd Surface.torusOrientation o (tubeCollar T.conj), ∀ x,
      collarAction h R A x =
        collarAction h₁ R A (SkeinAlgebra.mapAlgEquiv rotation preserves_rotation x) := by
  obtain rfl := he.eq
  have h₁ := h.comp_prodMap rotation.symm
    (Surface.preserves_torusOrientation_linMap (a := 0) (b := 1) (c := -1) (d := 0) (by norm_num))
  have heq : (tubeCollar T.conj ∘ Prod.map rotation (id : ℝ → ℝ)) ∘
      Prod.map rotation.symm (id : ℝ → ℝ) = tubeCollar T.conj :=
    funext fun x => congrArg (tubeCollar T.conj)
      (Prod.ext (rotation.apply_symm_apply x.1) rfl)
  rw [heq] at h₁
  exact ⟨h₁, h₁.collarAction_comp_prodMap R A rotation preserves_rotation⟩

/-- The map of the complement of a knot depends on the knot alone: it is the same for all collars
given by zero-framed tubes, with the longitude first. -/
theorem peripheralMap_eq_of_isLongitudeCollar {T T' : Knot.Tube K} (hT : T.IsZeroFramed)
    (hT' : T'.IsZeroFramed) {o : Manifold.Orientation (𝓡 3) K.complement}
    {e e' : (Circle × Circle) × ℝ → K.complement} (he : IsLongitudeCollar T e)
    (he' : IsLongitudeCollar T' e') (h : IsCollarOfEnd Surface.torusOrientation o e)
    (h' : IsCollarOfEnd Surface.torusOrientation o e') :
    peripheralMap h R A = peripheralMap h' R A := by
  obtain ⟨h₁, H⟩ := he.collarAction_eq R A h
  obtain ⟨h₂, H'⟩ := he'.collarAction_eq R A h'
  refine LinearMap.ext fun x => ?_
  show collarAction h R A x _ = collarAction h' R A x _
  rw [H, H', collarAction_eq_of_isZeroFramed ((Knot.Tube.isZeroFramed_conj_iff T).2 hT)
    ((Knot.Tube.isZeroFramed_conj_iff T').2 hT') h₁ h₂]

end PeripheralMapSanity

end Published3
