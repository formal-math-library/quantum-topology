import Canon.Lemmas.TensorCat.VecG.SuperModels
import Canon.Published3.PointedCategory.SignBicharacter

/-!
# Tests of the sign bicharacters

* All values over the integers.
* `superSign` is the braiding of the model of super vector spaces, and `threeFermionSign` that of
  the model of the three-fermion category.
* `doubleSuperSign` is the Koszul sign on each factor and trivial between the factors, and
  has a boson.
* The double braiding is trivial for `doubleSuperSign` and nondegenerate for `threeFermionSign`.
-/

namespace Published3.SignBicharacter.Sanity

universe u

open Multiplicative TensorCat

/-! ### Values -/

/-- The value is `-1` exactly for two odd elements. -/
theorem superSign_apply : ∀ x y : ZMod 2,
    superSign ℤ (ofAdd x) (ofAdd y) = if x = 1 ∧ y = 1 then -1 else 1 := by
  decide

/-- The elements `ψ₁`, `ψ₂`, `ψ₃` of `ℤ/2 × ℤ/2`. -/
def psi : Fin 3 → Multiplicative (ZMod 2 × ZMod 2) :=
  ![ofAdd (1, 0), ofAdd (0, 1), ofAdd (1, 1)]

/-- The exchange of two equal fermions is `-1`. -/
theorem threeFermionSign_self : ∀ i, threeFermionSign ℤ (psi i) (psi i) = -1 := by
  decide

/-- The exchange of `ψ₁` and `ψ₂`, of `ψ₂` and `ψ₃`, and of `ψ₃` and `ψ₁` is `-1`. -/
theorem threeFermionSign_succ : ∀ i, threeFermionSign ℤ (psi i) (psi (i + 1)) = -1 := by
  decide

/-- The exchange of two different fermions in the other order has the other sign. -/
theorem threeFermionSign_swap : ∀ i j, i ≠ j →
    threeFermionSign ℤ (psi i) (psi j) = -threeFermionSign ℤ (psi j) (psi i) := by
  decide

/-- Two copies of super vector spaces have two fermions and one boson. -/
theorem doubleSuperSign_self :
    (List.finRange 3).map (fun i => doubleSuperSign ℤ (psi i) (psi i)) = [-1, -1, 1] := by
  decide

/-! ### The models in graded vector spaces -/

variable (k : Type u) [CommRing k]

/-- The sign of the model of super vector spaces. -/
theorem zsign_eq (x : ZMod 2) :
    VecG.zsign k x = Units.map (Int.castRingHom k) ((-1 : ℤˣ) ^ x) := by
  have h : x = 0 ∨ x = 1 := by
    revert x
    decide
  rcases h with rfl | rfl
  · rw [VecG.zsign_zero, uzpow_zero, map_one]
  · rw [VecG.zsign_one, uzpow_one]
    exact Units.ext (by simp)

/-- The Koszul sign is the braiding of the model of super vector spaces. -/
theorem superSign_eq (x y : Multiplicative (ZMod 2)) :
    superSign k x y = (VecG.sVecCocycle k).1.2 x y :=
  (zsign_eq k _).symm

/-- The third bicharacter is the braiding of the model of the three-fermion category. -/
theorem threeFermionSign_eq (x y : Multiplicative (ZMod 2 × ZMod 2)) :
    threeFermionSign k x y = (VecG.threeFermionCocycle k).1.2 x y :=
  (zsign_eq k _).symm

/-! ### The double braiding -/

/-- When `2` is not zero, only the unit has trivial double braiding with all elements. -/
theorem eq_one_of_threeFermionSign (h2 : (2 : k) ≠ 0) (x : Multiplicative (ZMod 2 × ZMod 2))
    (h : ∀ y, threeFermionSign k x y * threeFermionSign k y x = 1) : x = 1 :=
  VecG.threeFermionCocycle_nondegenerate h2 x fun y => by
    rw [← threeFermionSign_eq, ← threeFermionSign_eq, h]

/-! ### The two factors -/

/-- On `ℤ/2 × ℤ/2` the second bicharacter is the product of the Koszul signs of the two
coordinates. -/
theorem doubleSuperSign_apply (x y : ZMod 2 × ZMod 2) :
    doubleSuperSign k (ofAdd x) (ofAdd y) =
      superSign k (ofAdd x.1) (ofAdd y.1) * superSign k (ofAdd x.2) (ofAdd y.2) := by
  change Units.map _ _ = Units.map _ _ * Units.map _ _
  rw [← map_mul, ← uzpow_add]
  rfl

/-- The braiding of the product of two copies of super vector spaces is symmetric. -/
theorem doubleSuperSign_mul_swap (x y : ZMod 2 × ZMod 2) :
    doubleSuperSign k (ofAdd x) (ofAdd y) * doubleSuperSign k (ofAdd y) (ofAdd x) = 1 := by
  rw [doubleSuperSign_apply, doubleSuperSign_apply, mul_mul_mul_comm, superSign_mul_superSign,
    superSign_mul_superSign, one_mul]

end Published3.SignBicharacter.Sanity
