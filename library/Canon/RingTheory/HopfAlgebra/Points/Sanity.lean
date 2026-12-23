import Canon.RingTheory.HopfAlgebra.Points
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Data.Real.Basic

noncomputable section

open WithConv

namespace HopfAlgebra

/-- The coordinate ring `ℚ[t, t⁻¹] = ℚ[ℤ]` of the multiplicative group `G_m` over `ℚ`. -/
abbrev GmRing : Type := MonoidAlgebra ℚ (Multiplicative ℤ)

/-- The coordinate function `t` on `G_m`. -/
abbrev gmCoord : GmRing := MonoidAlgebra.single (Multiplicative.ofAdd 1) 1

/-- The algebra map `ℚ[t, t⁻¹] → ℚ` sending `t` to the unit `u`. -/
def gmAlgHom (u : ℚˣ) : GmRing →ₐ[ℚ] ℚ :=
  MonoidAlgebra.lift ℚ ℚ (Multiplicative ℤ) ((Units.coeHom ℚ).comp (zpowersHom ℚˣ u))

/-- The point `u ∈ G_m(ℚ)`. -/
def gmPoint (u : ℚˣ) : Points ℚ GmRing ℚ := Points.ofAlgHom ℚ GmRing (gmAlgHom u)

theorem gmAlgHom_coord (u : ℚˣ) : gmAlgHom u gmCoord = u := by
  simp [gmAlgHom, gmCoord, MonoidAlgebra.lift_single]

variable (k : Type*) [CommRing k] (H : Type*) [CommRing H] [HopfAlgebra k H]

/-- The universal point of `G(H)` is the identity of `H`. Catches a universal point taken to be
the unit `1` of `G(H)` (the counit point) or the antipode (the inverse convention).
Catalogue: qt-def-points-of-an-affine-group-scheme. -/
theorem universalPoint_val :
    ((universalPoint k H : Points k H H) : WithConv (H →ₐ[k] H)).ofConv = AlgHom.id k H := by
  rfl

/-- The inverse of the universal point is the antipode. Catches a universal point equal to the
counit point (whose inverse is itself) or to the antipode (whose inverse is `S ∘ S`).
Catalogue: qt-def-points-of-an-affine-group-scheme. -/
theorem universalPoint_inv_val :
    (((universalPoint k H)⁻¹ : Points k H H) : WithConv (H →ₐ[k] H)).ofConv =
      antipodeAlgHom k H := by
  ext x
  rfl

/-- The point given by an algebra map `f : H → R` has underlying map `f`. Catches an
`ofAlgHom` (or a universal point) that twists by the antipode, inverts, or forgets `f`.
Catalogue: qt-def-points-of-an-affine-group-scheme. -/
theorem Points.ofAlgHom_val {R : Type*} [CommRing R] [Algebra k R] (f : H →ₐ[k] R) :
    ((Points.ofAlgHom k H f : Points k H R) : WithConv (H →ₐ[k] R)).ofConv = f := by
  ext x
  rfl

/-- `Points.ofAlgHom` is a bijection from `k`-algebra maps `H → R` onto
`G(R)`. Catches a universal point or a functoriality map that collapses points (e.g. the
counit point, or the trivial homomorphism). Catalogue: qt-def-points-of-an-affine-group-scheme. -/
theorem Points.ofAlgHom_bijective (R : Type*) [CommRing R] [Algebra k R] :
    Function.Bijective (Points.ofAlgHom k H (R := R)) := by
  refine ⟨fun f g h => ?_, fun u => ⟨(u : WithConv (H →ₐ[k] R)).ofConv, ?_⟩⟩
  · have := congrArg (fun u : Points k H R => (u : WithConv (H →ₐ[k] R)).ofConv) h
    simpa only [Points.ofAlgHom_val] using this
  · exact Units.ext (WithConv.ext (Points.ofAlgHom_val k H _))

/-- Functoriality along the identity algebra map is `Units.map` of the identity, i.e. the
identity of `G(R)`. Catches a `pointsMap` that is the trivial homomorphism or ignores `φ`.
Catalogue: qt-def-points-of-an-affine-group-scheme. -/
theorem pointsMap_id (R : Type*) [CommRing R] [Algebra k R] :
    pointsMap k H (AlgHom.id k R) = Units.map (MonoidHom.id (WithConv (H →ₐ[k] R))) := by
  ext u x
  rfl

/-- `G_m(ℚ)` is not the trivial group: the point `2` is not the unit. Catches a carrier that
collapses to a point. Catalogue: qt-def-points-of-an-affine-group-scheme. -/
theorem points_gm_ne_one : gmPoint (Units.mk0 2 two_ne_zero) ≠ 1 := by
  intro h
  have := congrArg
    (fun u : Points ℚ GmRing ℚ => (u : WithConv (GmRing →ₐ[ℚ] ℚ)).ofConv gmCoord) h
  simp only [gmPoint, Points.ofAlgHom_val, gmAlgHom_coord, Units.val_one] at this
  norm_num [AlgHom.convOne_apply] at this

/-- The point `2 ∈ G_m(ℚ)` evaluates the coordinate `t` to `2`. Catches an `ofAlgHom` or a
universal point twisted by the antipode (value `1/2`) or trivial (value `1`).
Catalogue: qt-def-points-of-an-affine-group-scheme. -/
theorem ofAlgHom_gm_coord :
    ((gmPoint (Units.mk0 2 two_ne_zero) : Points ℚ GmRing ℚ) :
      WithConv (GmRing →ₐ[ℚ] ℚ)).ofConv gmCoord = 2 := by
  rw [gmPoint, Points.ofAlgHom_val, gmAlgHom_coord]
  rfl

/-- The point `2 ∈ G_m(ℚ)` maps to the point `2 ∈ G_m(ℝ)`. Catches a `pointsMap` that is the
trivial homomorphism (value `1`). Catalogue: qt-def-points-of-an-affine-group-scheme. -/
theorem pointsMap_gm_coord :
    ((pointsMap ℚ GmRing (Algebra.ofId ℚ ℝ) (gmPoint (Units.mk0 2 two_ne_zero)) :
      Points ℚ GmRing ℝ) : WithConv (GmRing →ₐ[ℚ] ℝ)).ofConv gmCoord = 2 := by
  change Algebra.ofId ℚ ℝ (((gmPoint (Units.mk0 2 two_ne_zero) : Points ℚ GmRing ℚ) :
    WithConv (GmRing →ₐ[ℚ] ℚ)).ofConv gmCoord) = 2
  rw [ofAlgHom_gm_coord]
  norm_num

/-- The universal point of `G_m` evaluates `t` to `t` (the counit point gives `1`, the antipode
`t⁻¹`). Catalogue: qt-def-points-of-an-affine-group-scheme. -/
theorem universalPoint_gm_coord :
    ((universalPoint ℚ GmRing : Points ℚ GmRing GmRing) :
      WithConv (GmRing →ₐ[ℚ] GmRing)).ofConv gmCoord = gmCoord := by
  rfl

/-- The group law of `G_m(ℚ)` is multiplication of units: `2 · 3 = 6`. Catches a
convolution taken in the wrong monoid or points twisted by the antipode (value `1/6`).
Catalogue: qt-def-points-of-an-affine-group-scheme. -/
theorem gm_mul_coord :
    ((gmPoint (Units.mk0 2 two_ne_zero) * gmPoint (Units.mk0 3 three_ne_zero) :
      Points ℚ GmRing ℚ) : WithConv (GmRing →ₐ[ℚ] ℚ)).ofConv gmCoord = 6 := by
  simp only [Units.val_mul, gmPoint]
  rw [AlgHom.convMul_apply]
  simp [Points.ofAlgHom_val, gmAlgHom_coord]
  norm_num

/-- The universal point of `G_m = Spec ℚ[ℤ]` evaluates the coordinate `t` to `t`. Catches a
universal point taken to be the counit point (value `1`) or the antipode (value `t⁻¹`).
Catalogue: qt-def-points-of-an-affine-group-scheme. -/
theorem universalPoint_single :
    ((universalPoint ℚ (MonoidAlgebra ℚ (Multiplicative ℤ)) :
      Points ℚ (MonoidAlgebra ℚ (Multiplicative ℤ)) (MonoidAlgebra ℚ (Multiplicative ℤ))) :
      WithConv (MonoidAlgebra ℚ (Multiplicative ℤ) →ₐ[ℚ]
        MonoidAlgebra ℚ (Multiplicative ℤ))).ofConv
      (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) (1 : ℚ)) =
      MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) (1 : ℚ) := by
  rfl

/-- Functoriality of `G_m` along the identity of `ℚ[ℤ]` fixes the universal point: `t ↦ t`.
Catches a `pointsMap` that is the trivial homomorphism (value `1`).
Catalogue: qt-def-points-of-an-affine-group-scheme. -/
theorem pointsMap_id_universalPoint_single :
    ((pointsMap ℚ (MonoidAlgebra ℚ (Multiplicative ℤ))
        (AlgHom.id ℚ (MonoidAlgebra ℚ (Multiplicative ℤ)))
        (universalPoint ℚ (MonoidAlgebra ℚ (Multiplicative ℤ))) :
      Points ℚ (MonoidAlgebra ℚ (Multiplicative ℤ)) (MonoidAlgebra ℚ (Multiplicative ℤ))) :
      WithConv (MonoidAlgebra ℚ (Multiplicative ℤ) →ₐ[ℚ]
        MonoidAlgebra ℚ (Multiplicative ℤ))).ofConv
      (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) (1 : ℚ)) =
      MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) (1 : ℚ) := by
  rfl

/-- The point of `G_m(ℚ[ℤ])` given by the identity algebra map evaluates `t` to `t`. Catches an
`ofAlgHom` that inverts the point (value `t⁻¹`). Catalogue: qt-def-points-of-an-affine-group-scheme.
-/
theorem ofAlgHom_id_single :
    ((Points.ofAlgHom ℚ (MonoidAlgebra ℚ (Multiplicative ℤ))
        (AlgHom.id ℚ (MonoidAlgebra ℚ (Multiplicative ℤ))) :
      Points ℚ (MonoidAlgebra ℚ (Multiplicative ℤ)) (MonoidAlgebra ℚ (Multiplicative ℤ))) :
      WithConv (MonoidAlgebra ℚ (Multiplicative ℤ) →ₐ[ℚ]
        MonoidAlgebra ℚ (Multiplicative ℤ))).ofConv
      (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) (1 : ℚ)) =
      MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) (1 : ℚ) := by
  rfl

end HopfAlgebra

