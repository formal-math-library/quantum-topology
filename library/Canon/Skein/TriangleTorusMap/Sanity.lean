/-
Tests for the map of Costantino and Lê.
-/
import Canon.Skein.TriangleTorusMap
import Canon.Lemmas.Skein.TriangleTorusMap
import Canon.Lemmas.Skein.QuantumTorusLattice
import Canon.Skein.Splitting.Sanity
import Mathlib.Tactic.NormNum
import Mathlib.Data.Rat.Cast.CharZero

/-!
# Tests for `Skein.IsTriangleTorusMap`

* The reduced stated skein algebra of the ideal triangle is the quantum torus, by an isomorphism
  with the corner values (Theorem 7.11), over the rationals at `q = 4` and over every ring.
* The relations (134) and (135) of the source hold for such an isomorphism: `α(++)` is inverse to
  `α(--)`, `β(++) α(++) = q α(++) β(++)`, and `α(+-) γ(++) = q^(-1/2) β(++)`.
* For one triangle the map is the isomorphism itself, a bijection; it exists.
* For the square cut by its diagonal the map exists, is unique, and sends the arc around a corner
  of one face to the generator of that corner in the factor of the face.
* With the orientation reversed there is no map.
-/

namespace Skein.TriangleTorusMapSanity

open Skein Surface Surface.IdealTriangulation IsTriangleTorusMap
open scoped Manifold ContDiff TensorProduct

universe u

noncomputable section

/-! ### The isomorphism of the triangle -/

section Iso

variable {R : Type*} [CommRing R] {r : Rˣ}

/-- **Theorem 7.11.**  Over every ring the reduced stated skein algebra of the model triangle is
isomorphic to the quantum torus with the values of the corner arcs. -/
theorem exists_isTriangleIso (R : Type*) [CommRing R] (r : Rˣ) :
    ∃ ι : ReducedStatedSkein ModelTriangle.orientation.{0} R r ≃ₐ[R]
        TriangleQuantumTorus R (r ^ 2),
      IsTriangleIso ModelTriangle.triangulation.{0} ι :=
  IsTriangleTorusMap.exists_isTriangleIso R r

/-- Theorem 7.11 over the rationals at `q^(1/2) = 2`. -/
theorem exists_isTriangleIso_rat :
    ∃ ι : ReducedStatedSkein ModelTriangle.orientation.{0} ℚ (Units.mk0 (2 : ℚ) two_ne_zero) ≃ₐ[ℚ]
        TriangleQuantumTorus ℚ (Units.mk0 (2 : ℚ) two_ne_zero ^ 2),
      IsTriangleIso ModelTriangle.triangulation.{0} ι :=
  exists_isTriangleIso ℚ _

variable {D : Type*} [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
  [IsManifold (𝓡∂ 2) ∞ D] {o' : Manifold.Orientation (𝓡∂ 2) D}
  {τ : IdealTriangulation D Unit (Fin 3)}
  {ι : ReducedStatedSkein o' R r ≃ₐ[R] TriangleQuantumTorus R (r ^ 2)}
  {K L M : StatedSurfaceTangle (𝓡∂ 2) D} {p₁ p₂ q₁ q₂ m₁ m₂ : D × ℝ} {i : Fin 3}

/-- The class of a stated tangle in the reduced stated skein algebra of the triangle, in the
quantum torus. -/
abbrev value (ι : ReducedStatedSkein o' R r ≃ₐ[R] TriangleQuantumTorus R (r ^ 2))
    (K : StatedSurfaceTangle (𝓡∂ 2) D) : TriangleQuantumTorus R (r ^ 2) :=
  ι (ReducedStatedSkein.ofStatedSkein o' R r (StatedSkein.mk o' R r K))

/-- Value, the first identity (134): `α(++) α(--) = 1`. -/
theorem pos_pos_mul_neg_neg (h : IsTriangleIso τ ι) (hK : K.IsVerticalArc p₁ p₂ 1 1)
    (hL : L.IsVerticalArc q₁ q₂ (-1) (-1)) (hp₁ : p₁.1 ∈ τ.edgeSet (τ.side () (i + 2)))
    (hp₂ : p₂.1 ∈ τ.edgeSet (τ.side () (i + 1))) (hq₁ : q₁.1 ∈ τ.edgeSet (τ.side () (i + 2)))
    (hq₂ : q₂.1 ∈ τ.edgeSet (τ.side () (i + 1))) :
    value ι K * value ι L = 1 := by
  rw [value, value, h i 1 1 K p₁ p₂ hK hp₁ hp₂, h i _ _ L q₁ q₂ hL hq₁ hq₂, cornerValue_pos_pos,
    cornerValue_neg_neg]
  exact Units.mul_inv _

/-- Value, the second identity (134): `β(++) α(++) = q α(++) β(++)`. -/
theorem pos_pos_commute (h : IsTriangleIso τ ι) (hK : K.IsVerticalArc p₁ p₂ 1 1)
    (hM : M.IsVerticalArc m₁ m₂ 1 1) (hp₁ : p₁.1 ∈ τ.edgeSet (τ.side () (i + 2)))
    (hp₂ : p₂.1 ∈ τ.edgeSet (τ.side () (i + 1))) (hm₁ : m₁.1 ∈ τ.edgeSet (τ.side () (i + 1 + 2)))
    (hm₂ : m₂.1 ∈ τ.edgeSet (τ.side () (i + 1 + 1))) :
    value ι M * value ι K = ((r ^ 2 : Rˣ) : R) • (value ι K * value ι M) := by
  rw [value, value, h i 1 1 K p₁ p₂ hK hp₁ hp₂, h (i + 1) 1 1 M m₁ m₂ hM hm₁ hm₂,
    cornerValue_pos_pos, cornerValue_pos_pos]
  exact (TriangleQuantumTorus.smul_e_single_mul_e_single i).symm

/-- Value, identity (135): `α(+-) γ(++) = q^(-1/2) β(++)`. -/
theorem pos_neg_mul_pos_pos (h : IsTriangleIso τ ι) (hK : K.IsVerticalArc p₁ p₂ 1 (-1))
    (hL : L.IsVerticalArc q₁ q₂ 1 1) (hM : M.IsVerticalArc m₁ m₂ 1 1)
    (hp₁ : p₁.1 ∈ τ.edgeSet (τ.side () (i + 2))) (hp₂ : p₂.1 ∈ τ.edgeSet (τ.side () (i + 1)))
    (hq₁ : q₁.1 ∈ τ.edgeSet (τ.side () (i + 2 + 2)))
    (hq₂ : q₂.1 ∈ τ.edgeSet (τ.side () (i + 2 + 1)))
    (hm₁ : m₁.1 ∈ τ.edgeSet (τ.side () (i + 1 + 2)))
    (hm₂ : m₂.1 ∈ τ.edgeSet (τ.side () (i + 1 + 1))) :
    value ι K * value ι L = ((r⁻¹ : Rˣ) : R) • value ι M := by
  rw [value, value, value, h i _ _ K p₁ p₂ hK hp₁ hp₂, h (i + 2) 1 1 L q₁ q₂ hL hq₁ hq₂,
    h (i + 1) 1 1 M m₁ m₂ hM hm₁ hm₂, cornerValue_pos_neg, cornerValue_pos_pos,
    cornerValue_pos_pos, smul_mul_assoc, mul_assoc, Units.inv_mul, mul_one]

/-- Property. At most one isomorphism has the corner values. -/
theorem isTriangleIso_eq (hτ : τ.IsSmooth (𝓡∂ 2) o')
    {ι' : ReducedStatedSkein o' R r ≃ₐ[R] TriangleQuantumTorus R (r ^ 2)}
    (h : IsTriangleIso τ ι) (h' : IsTriangleIso τ ι') : ι = ι' :=
  IsTriangleIso.eq hτ h h'

end Iso

/-! ### The map -/

section Map

variable {R : Type*} [CommRing R] {r : Rˣ} {S D : Type u} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace D]
  [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
  {o : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation (𝓡∂ 2) D} {F E : Type*}
  {Δ : IdealTriangulation S F E} {τ : IdealTriangulation D Unit (Fin 3)}

/-- Property. A triangulation and a triangle have at most one such map: the decomposition and
the isomorphism are not choices. -/
theorem eq_of_isTriangleTorusMap
    {Θ Θ' : ReducedStatedSkein o R r →ₐ[R] ⨂[R] _ : F, TriangleQuantumTorus R (r ^ 2)}
    (h : IsTriangleTorusMap o' Δ τ Θ) (h' : IsTriangleTorusMap o' Δ τ Θ') : Θ = Θ' :=
  IsTriangleTorusMap.eq h h'

/-- Property. The faces are positively oriented: the triangulations are smooth for the given
orientations. -/
theorem isSmooth_of_isTriangleTorusMap
    {Θ : ReducedStatedSkein o R r →ₐ[R] ⨂[R] _ : F, TriangleQuantumTorus R (r ^ 2)}
    (h : IsTriangleTorusMap o' Δ τ Θ) : Δ.IsSmooth (𝓡∂ 2) o ∧ τ.IsSmooth (𝓡∂ 2) o' := by
  obtain ⟨ρ, ι, hρ, -, -⟩ := h
  exact ⟨hρ.1, hρ.2.1⟩

/-- Non-example. With the orientation of the surface reversed there is no such map. -/
theorem not_isTriangleTorusMap_neg [Nonempty F] (h : Δ.IsSmooth (𝓡∂ 2) o)
    (Θ : ReducedStatedSkein (-o) R r →ₐ[R] ⨂[R] _ : F, TriangleQuantumTorus R (r ^ 2)) :
    ¬ IsTriangleTorusMap o' Δ τ Θ := fun hΘ =>
  IdealTriangulationSmoothSanity.not_isSmooth_neg h (isSmooth_of_isTriangleTorusMap hΘ).1

/-- **One triangle.**  For a triangle read on itself nothing is cut: the map is the isomorphism
of the triangle, followed by the identification with the one-fold tensor power. -/
theorem isTriangleTorusMap_self (hτ : τ.IsSmooth (𝓡∂ 2) o')
    {ι : ReducedStatedSkein o' R r ≃ₐ[R] TriangleQuantumTorus R (r ^ 2)}
    (hι : IsTriangleIso τ ι) :
    IsTriangleTorusMap o' τ τ ((PiTensorProduct.singleAlgHom (R := R)
      (A := fun _ : Unit => TriangleQuantumTorus R (r ^ 2)) ()).comp ι.toAlgHom) := by
  refine ⟨PiTensorProduct.singleAlgHom (R := R) (A := fun _ : Unit => StatedSkein o' R r) (), ι,
    (SplittingSanity.isTriangularDecomposition_self_iff hτ _).2 rfl, hι, fun x => ?_⟩
  rw [AlgHom.comp_apply, PiTensorProduct.singleAlgHom_apply, PiTensorProduct.singleAlgHom_apply,
    SplittingSanity.mulSingle_unit, SplittingSanity.mulSingle_unit, PiTensorProduct.map_tprod]
  rfl

/-- For a triangle read on itself the map is a bijection. -/
theorem bijective_of_isTriangleTorusMap_self
    {Θ : ReducedStatedSkein o' R r →ₐ[R] ⨂[R] _ : Unit, TriangleQuantumTorus R (r ^ 2)}
    (h : IsTriangleTorusMap o' τ τ Θ) : Function.Bijective Θ := by
  obtain ⟨ρ, ι, hρ, hι, -⟩ := id h
  rw [eq_of_isTriangleTorusMap h (isTriangleTorusMap_self hρ.2.1 hι)]
  have e : ∀ y : TriangleQuantumTorus R (r ^ 2),
      PiTensorProduct.singleAlgHom (R := R)
        (A := fun _ : Unit => TriangleQuantumTorus R (r ^ 2)) () y =
      (PiTensorProduct.subsingletonEquiv (R := R)
        (s := fun _ : Unit => TriangleQuantumTorus R (r ^ 2)) ()).symm y := fun y => by
    rw [LinearEquiv.eq_symm_apply, PiTensorProduct.singleAlgHom_apply,
      SplittingSanity.mulSingle_unit, PiTensorProduct.subsingletonEquiv_apply_tprod]
  have hb : Function.Bijective fun y => PiTensorProduct.singleAlgHom (R := R)
      (A := fun _ : Unit => TriangleQuantumTorus R (r ^ 2)) () y := by
    simp only [e]
    exact (PiTensorProduct.subsingletonEquiv (R := R)
      (s := fun _ : Unit => TriangleQuantumTorus R (r ^ 2)) ()).symm.bijective
  exact hb.comp ι.bijective

end Map

/-! ### Real examples -/

section Examples

open QuantumTraceSanity SplittingSanity SquareCut
open GluingSanity (squareSide square)

variable {R : Type*} [CommRing R] {r : Rˣ}

/-- The ideal triangle with its charts is the model triangle. -/
theorem triangle_eq : triangle = ModelTriangle.triangulation.{0} := by
  unfold triangle ModelTriangle.triangulation
  congr 1
  refine Homeomorph.ext fun z => ?_
  induction z using Quot.ind with
  | mk p => rfl

/-- **A real example: the ideal triangle.** -/
theorem exists_isTriangleTorusMap_triangle (R : Type*) [CommRing R] (r : Rˣ) :
    ∃ Θ : ReducedStatedSkein ModelTriangle.orientation.{0} R r →ₐ[R]
        ⨂[R] _ : Unit, TriangleQuantumTorus R (r ^ 2),
      IsTriangleTorusMap ModelTriangle.orientation.{0} ModelTriangle.triangulation.{0}
        ModelTriangle.triangulation.{0} Θ ∧ Function.Bijective Θ := by
  obtain ⟨ι, hι⟩ := exists_isTriangleIso R r
  have h := isTriangleTorusMap_self ModelTriangle.isSmooth_triangulation hι
  exact ⟨_, h, bijective_of_isTriangleTorusMap_self h⟩

/-- Property. The triangle read on itself has at most one such map, over every ring. -/
theorem eq_of_isTriangleTorusMap_triangle :
    ∀ (R : Type) [CommRing R] (r : Rˣ)
      (Θ Θ' : ReducedStatedSkein ModelTriangle.orientation.{0} R r →ₐ[R]
        ⨂[R] _ : Unit, TriangleQuantumTorus R (r ^ 2)),
      IsTriangleTorusMap ModelTriangle.orientation.{0} ModelTriangle.triangulation.{0}
        ModelTriangle.triangulation.{0} Θ →
      IsTriangleTorusMap ModelTriangle.orientation.{0} ModelTriangle.triangulation.{0}
        ModelTriangle.triangulation.{0} Θ' → Θ = Θ' :=
  fun _ _ _ _ _ h h' => eq_of_isTriangleTorusMap h h'

/-- **A real example with glued faces: the square cut by its diagonal.** -/
theorem exists_isTriangleTorusMap_square (R : Type*) [CommRing R] (r : Rˣ) :
    ∃ Θ : ReducedStatedSkein (IdealRealization.orientation (side := squareSide)) R r →ₐ[R]
        ⨂[R] _ : Fin 2, TriangleQuantumTorus R (r ^ 2),
      IsTriangleTorusMap (IdealRealization.orientation (side := triangleSide)) square triangle
        Θ := by
  have hs : Fact (SideLeTwo squareSide) := ⟨square.side_le_two⟩
  obtain ⟨Θ, hΘ⟩ := exists_ofSide (R := R) (r := r) (side := squareSide) square.side_surjective
  rw [triangle_eq]
  exact ⟨Θ, hΘ⟩

/-- Value. In the square the arc around a corner of the face `0` with the states `+`, `+` goes to
the generator `α` of that corner in the factor of the face `0`, and to `1` in the other; with
the states `-`, `+` it goes to `0`. -/
theorem apply_squareCornerArc
    {Θ : ReducedStatedSkein (IdealRealization.orientation (side := squareSide)) R r →ₐ[R]
      ⨂[R] _ : Fin 2, TriangleQuantumTorus R (r ^ 2)}
    (h : IsTriangleTorusMap (IdealRealization.orientation (side := triangleSide)) square triangle
      Θ) :
    Θ (ReducedStatedSkein.ofStatedSkein _ R r
        (StatedSkein.mk _ R r (squareCornerArc 1 1))) =
      PiTensorProduct.tprod R ![TriangleQuantumTorus.gen (r ^ 2) 0, 1] ∧
    Θ (ReducedStatedSkein.ofStatedSkein _ R r
        (StatedSkein.mk _ R r (squareCornerArc (-1) 1))) = 0 := by
  obtain ⟨ρ, ι, hρ, hι, hΘ⟩ := h
  constructor
  · obtain ⟨p₁, p₂, hK, h₁, h₂⟩ := SquareCut.cornerArc_isVerticalArc 1 1
    rw [hΘ, apply_mk_squareCornerArc_of_isTriangularDecomposition hρ, PiTensorProduct.map_tprod]
    refine congrArg _ (funext fun f => ?_)
    fin_cases f
    · have e := hι 0 1 1 _ p₁ p₂ hK h₁ h₂
      rw [IsTriangleTorusMap.cornerValue_pos_pos, TriangleQuantumTorus.coe_genUnit] at e
      exact e
    · exact (congrArg ι (map_one (ReducedStatedSkein.ofStatedSkein _ R r))).trans (map_one ι)
  · obtain ⟨p₁, p₂, hK, h₁, h₂⟩ := SquareCut.cornerArc_isVerticalArc (-1) 1
    rw [hΘ, apply_mk_squareCornerArc_of_isTriangularDecomposition hρ, PiTensorProduct.map_tprod]
    refine MultilinearMap.map_coord_zero _ 0 ?_
    exact (hι 0 (-1) 1 _ p₁ p₂ hK h₁ h₂).trans (IsTriangleTorusMap.cornerValue_neg_pos 0)

/-- Property. The square has exactly one such map. -/
theorem existsUnique_isTriangleTorusMap_square (R : Type*) [CommRing R] (r : Rˣ) :
    ∃! Θ : ReducedStatedSkein (IdealRealization.orientation (side := squareSide)) R r →ₐ[R]
        ⨂[R] _ : Fin 2, TriangleQuantumTorus R (r ^ 2),
      IsTriangleTorusMap (IdealRealization.orientation (side := triangleSide)) square triangle
        Θ := by
  obtain ⟨Θ, hΘ⟩ := exists_isTriangleTorusMap_square R r
  exact ⟨Θ, hΘ, fun Θ' h' => eq_of_isTriangleTorusMap h' hΘ⟩

end Examples

end

end Skein.TriangleTorusMapSanity
