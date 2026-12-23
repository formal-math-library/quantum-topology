/-
Tests for the circle as a monoid and as a comonoid in the oriented bordism category of dimension
two.
-/
import Canon.Bordism.TwoDim.CircleAlgebra
import Canon.CategoryTheory.Monoidal.Frobenius
import Canon.Lemmas.Bordism.CirclePairing
import Canon.Lemmas.Bordism.PantsFrobenius
import Canon.Published2.TwoDimBordism.CircleObject
import Mathlib.CategoryTheory.Monoidal.CommMon_

/-!
# Tests for `Canon.Published2.TwoDimBordism.CircleObject`

The product is commutative, the coproduct is cocommutative and the Frobenius relation holds: with
the two structures the circle is a commutative Frobenius object.  Reversal of bordisms exchanges
the product with the coproduct and the unit with the counit.

A two-dimensional field theory carries the two structures to the product, the unit, the coproduct
and the counit of its value on the circle.

The coproduct followed by the product is the cylinder with a handle and not the identity, and the
unit followed by the counit is the sphere and not the identity.
-/

namespace Published2.TwoDimBordism.CircleObjectSanity

open CategoryTheory MonoidalCategory MonObj ComonObj BordismB

attribute [local instance] circleMonObj circleComonObj

/-- The product of the circle is commutative. -/
theorem isCommMonObj_circle : IsCommMonObj circle where
  mul_comm := braiding_hom_comp_mk_pants

/-- The coproduct of the circle is cocommutative. -/
theorem comul_comp_braiding : Δ[circle] ≫ (β_ circle circle).hom = Δ[circle] :=
  mk_copants_comp_braiding_hom

/-- The two structures make the circle a Frobenius object: the product followed by the coproduct
is the coproduct of either factor followed by the product with the other one. -/
theorem exists_frobeniusObj_circle : ∃ h : FrobeniusObj circle,
    h.toMonObj = circleMonObj ∧ h.toComonObj = circleComonObj :=
  ⟨{ toMonObj := circleMonObj
     toComonObj := circleComonObj
     mul_comul := mk_pants_comp_mk_copants_eq_whiskerRight
     mul_comul' := mk_pants_comp_mk_copants }, rfl, rfl⟩

/-- Reversal of bordisms exchanges the product with the coproduct and the unit with the
counit. -/
theorem reverse_mul_and_reverse_one :
    Hom.reverse μ[circle] = Δ[circle] ∧ Hom.reverse η[circle] = ε[circle] :=
  ⟨reverse_mk_pants, reverse_mk_disc⟩

universe u

variable {k : Type u} [CommRing k] (Z : TQFT 1 (ModuleCat.{u} k))

/-- A field theory carries the product and the unit of the circle to the product and the unit of
its value on the circle. -/
theorem map_mul_and_map_one :
    (Functor.LaxMonoidal.μ Z.toFunctor circle circle ≫ Z.map μ[circle]).hom = Z.circleMul ∧
      (Functor.LaxMonoidal.ε Z.toFunctor ≫ Z.map η[circle]).hom = Z.circleUnit :=
  ⟨rfl, rfl⟩

/-- A field theory carries the coproduct and the counit of the circle to the coproduct and the
counit of its value on the circle. -/
theorem map_comul_and_map_counit :
    (Z.map Δ[circle] ≫ Functor.OplaxMonoidal.δ Z.toFunctor circle circle).hom = Z.circleComul ∧
      (Z.map ε[circle] ≫ Functor.OplaxMonoidal.η Z.toFunctor).hom = Z.circleCounit :=
  ⟨rfl, rfl⟩

/-- The coproduct followed by the product, the cylinder with a handle, is not the identity of the
circle. -/
theorem comul_comp_mul_ne_id : Δ[circle] ≫ μ[circle] ≠ 𝟙 circle := by
  intro h
  obtain ⟨Z, φ, hmul, -, -, hcomul⟩ := TQFT.exists_basis_weighted ℚ (ι := Fin 1)
    fun _ => Units.mk0 2 two_ne_zero
  have h₁ : (Z.map Δ[circle] ≫ Functor.OplaxMonoidal.δ Z.toFunctor circle circle) ≫
      (Functor.LaxMonoidal.μ Z.toFunctor circle circle ≫ Z.map μ[circle]) = 𝟙 _ := by
    rw [Category.assoc, Functor.Monoidal.δ_μ_assoc, ← Functor.map_comp, h,
      CategoryTheory.Functor.map_id]
  have h₂ : Z.circleMul (Z.circleComul (φ 0)) = φ 0 :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h₁) (φ 0)
  rw [hcomul, map_smul, hmul, if_pos rfl] at h₂
  have h₃ := congrArg (fun v => φ.repr v 0) h₂
  simp at h₃

/-- The unit followed by the counit, the sphere, is not the identity of the empty manifold. -/
theorem one_comp_counit_ne_id : η[circle] ≫ ε[circle] ≠ 𝟙 (𝟙_ (ClosedOrientedManifold 1)) := by
  intro h
  obtain ⟨Z, φ, -, hunit, hcounit, -⟩ := TQFT.exists_basis_weighted ℚ (ι := Fin 1)
    fun _ => Units.mk0 2 two_ne_zero
  have h₁ : (Functor.LaxMonoidal.ε Z.toFunctor ≫ Z.map η[circle]) ≫
      (Z.map ε[circle] ≫ Functor.OplaxMonoidal.η Z.toFunctor) = 𝟙 _ := by
    rw [Category.assoc, ← Functor.map_comp_assoc, h, CategoryTheory.Functor.map_id,
      Category.id_comp, Functor.Monoidal.ε_η]
  have h₂ : Z.circleCounit (Z.circleUnit 1) = 1 :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h₁) (1 : ℚ)
  rw [hunit, Fin.sum_univ_one, hcounit] at h₂
  norm_num at h₂

end Published2.TwoDimBordism.CircleObjectSanity
