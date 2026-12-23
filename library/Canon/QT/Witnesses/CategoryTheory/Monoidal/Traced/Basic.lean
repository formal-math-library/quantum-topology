import Canon.CategoryTheory.Monoidal.Traced.Basic
import Canon.CategoryTheory.Monoidal.Traced.Basic.Sanity
import Mathlib.Data.Int.Order.Units
import Mathlib.Algebra.Ring.Units

open CategoryTheory MonoidalCategory

namespace QT.Witnesses.CategoryTheory.Monoidal.Traced.Basic

/-- The sign character `ℤˣ →* ℤ`, `±1 ↦ ±1` (super-dimension of the even / odd line). -/
def sdim : ℤˣ →* ℤ := Units.coeHom ℤ

lemma sdim_inv (a : ℤˣ) : sdim a⁻¹ = sdim a := by rw [Int.units_inv_eq_self]

/-- The super-dimension right trace on super lines: `Tr^X_R f = sc f · sdim X`. -/
def superRightTrace : RightTrace (CharModel ℤ ℤˣ) := charRightTrace sdim

/-- The super-dimension left trace on super lines: `Tr^X_L f = sc f · sdim X`. -/
def superLeftTrace : LeftTrace (CharModel ℤ ℤˣ) := charLeftTrace sdim

/-- The planar traced structure on super lines: right and left super-dimension traces
(`sdim a⁻¹ = sdim a`, so left and right pivoting hold). -/
def superPlanarTrace : PlanarTrace (CharModel ℤ ℤˣ) :=
  charPlanarTrace sdim sdim fun a => (sdim_inv a).symm

/-- The spacial (and spherical) traced structure on super lines, extending `superPlanarTrace`. -/
def superSpacialTrace : SpacialTrace (CharModel ℤ ℤˣ) :=
  charSpacialTrace sdim sdim (fun a => (sdim_inv a).symm) sdim_inv

/-- Non-degeneracy: the right trace of the identity of the odd line is `-1`, not `1`. -/
theorem sc_superRightTrace_odd :
    sc (superRightTrace.trace (charObj (-1 : ℤˣ)) (𝟙 (𝟙_ _ ⊗ charObj (-1 : ℤˣ)))) = -1 := rfl

/-- Non-degeneracy: the left trace of the identity of the odd line is `-1`, not `1`. -/
theorem sc_superLeftTrace_odd :
    sc (superLeftTrace.trace (charObj (-1 : ℤˣ)) (𝟙 (charObj (-1 : ℤˣ) ⊗ 𝟙_ _))) = -1 := rfl

end QT.Witnesses.CategoryTheory.Monoidal.Traced.Basic
