import Canon.AlgebraicGeometry.CharacterVariety.Rigid
import Mathlib.GroupTheory.SemidirectProduct

open CategoryTheory

namespace RT.Witnesses.AlgebraicGeometry.CharacterVariety.Rigid

open _root_.AlgebraicGeometry.Space

/-- The action of `ℤˣ = {±1}` on a commutative group by `u · a = a ^ u` (`-1` acts by inversion). -/
def signPow (A : Type*) [CommGroup A] : ℤˣ →* MulAut A where
  toFun u :=
    { toFun := fun a => a ^ (u : ℤ)
      invFun := fun a => a ^ (u : ℤ)
      left_inv := fun a => by simp [← zpow_mul, ← Units.val_mul, Int.units_mul_self]
      right_inv := fun a => by simp [← zpow_mul, ← Units.val_mul, Int.units_mul_self]
      map_mul' := fun a b => mul_zpow a b _ }
  map_one' := MulEquiv.ext fun a => by simp
  map_mul' u v := MulEquiv.ext fun a => by simp [mul_comm (u : ℤ), zpow_mul]

/-- `signPow` commutes with group homomorphisms. -/
theorem signPow_natural {A B : Type*} [CommGroup A] [CommGroup B] (f : A →* B) (u : ℤˣ) :
    f.comp (signPow A u).toMonoidHom = (signPow B (MonoidHom.id ℤˣ u)).toMonoidHom.comp f :=
  MonoidHom.ext fun a => by simp [signPow]

/-- The group functor `O₂ = 𝔾_m ⋊ ℤ/2 : A ↦ Aˣ ⋊ {±1}` (over `ℂ` this is the orthogonal group
`O(2)`, with `𝔾_m = SO(2)`). -/
noncomputable def orthogonalTwo : CommAlgCat.{0} (CommRingCat.of ℂ) ⥤ GrpCat.{0} where
  obj A := GrpCat.of (Aˣ ⋊[signPow Aˣ] ℤˣ)
  map f := GrpCat.ofHom (SemidirectProduct.map (Units.map f.hom.toMonoidHom) (MonoidHom.id _)
    (signPow_natural _))
  map_id _ := GrpCat.hom_ext (MonoidHom.ext fun x => by ext <;> simp)
  map_comp _ _ := GrpCat.hom_ext (MonoidHom.ext fun x => by ext <;> simp)

/-- The projection `π : O₂ → ℤ/2` to the constant group functor `ℤˣ`, with kernel `𝔾_m`. -/
noncomputable def orthogonalTwoSign :
    orthogonalTwo ⟶ (Functor.const _).obj (GrpCat.of ℤˣ) where
  app _ := GrpCat.ofHom SemidirectProduct.rightHom
  naturality _ _ _ := GrpCat.hom_ext (MonoidHom.ext fun _ => rfl)

/-- The sign `n ↦ (-1)ⁿ : ℤ → {±1}`. -/
def sgn : Multiplicative ℤ →* ℤˣ := zpowersHom ℤˣ (-1)

/-- The Klein bottle group `π₁(K) = ℤ ⋊ ℤ`: `a = (1, 0)`, `b = (0, 1)`, `b a b⁻¹ = a⁻¹`. -/
abbrev KleinBottleGroup : Type := Multiplicative ℤ ⋊[(signPow _).comp sgn] Multiplicative ℤ

/-- The orientation character `w : π₁(K) → ℤ/2` of the Klein bottle, `w(a) = 1`, `w(b) = -1`
(the monodromy of the orientation double cover `T² → K`). -/
def kleinOrientation : KleinBottleGroup →* ℤˣ := sgn.comp SemidirectProduct.rightHom

/-- The `O₂`-local system on the Klein bottle with `ρ(a) = (t, 1)`, `ρ(b) = (1, -1)`. -/
def kleinRep {A : Type*} [CommRing A] (t : Aˣ) : KleinBottleGroup →* Aˣ ⋊[signPow Aˣ] ℤˣ :=
  SemidirectProduct.map (zpowersHom Aˣ t) sgn fun g => MonoidHom.ext fun n => by
    simp [signPow, ← zpow_mul, mul_comm]

/-- The Klein bottle `K` (`Γ = π₁(K) = ℤ ⋊ ℤ`, `w` its orientation character) with
`G^L = O₂ = 𝔾_m ⋊ ℤ/2`, `π : O₂ → ℤ/2` the projection: the local system
`ρ(a) = (2, 1) ∈ ℂˣ ⋊ {±1}`, `ρ(b) = (1, -1)`, with `z = 1` (`π ∘ ρ = w`), is an object of the
twisted character prestack `Loc_{O₂,or}(K)`; its `𝔾_m`-monodromy `2` has infinite order. -/
noncomputable def kleinBottleTwistedO2 :
    TwistedCharacterStack.{0} (k := CommRingCat.of ℂ) KleinBottleGroup orthogonalTwoSign
      kleinOrientation :=
  ⟨⟨CommAlgCat.of ℂ ℂ, kleinRep (A := ℂ) (Units.mk0 2 two_ne_zero)⟩, 1, fun γ => by
    rw [inv_one, one_mul, mul_one]; rfl⟩

end RT.Witnesses.AlgebraicGeometry.CharacterVariety.Rigid
