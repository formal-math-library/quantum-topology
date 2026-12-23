import Canon.RepresentationTheory.QuantumGroup.SlTwo.IntegralForm
import Canon.CategoryTheory.Monoidal.Basic
import Mathlib.CategoryTheory.Monoidal.Hopf_
import Mathlib.RingTheory.AdicCompletion.Basic


noncomputable section

open PowerSeries CategoryTheory MonoidalCategory MonObj ComonObj HopfObj

universe u

namespace QuantumSl2

variable {n : ℕ}

def cartanWord (i j : Fin n) (s : ℚ) : (Words n)⟦X⟧ :=
  mk fun k => (s ^ k / k.factorial : ℚ) •
    (FreeAlgebra.ι ℚ (i, Generator.H) * FreeAlgebra.ι ℚ (j, Generator.H)) ^ k

/-- The coefficient of `F ^ m ⊗ E ^ m` in the quasi `R`-matrix.

See more: habiro-unified-wrt p.11 -/
def thetaCoeff (m : ℕ) : ℚ⟦X⟧ :=
  ((vUnit ^ m.choose 2 : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) * vDiff ^ m * (balancedFactorial vUnit m)⁻¹

def thetaInvCoeff (m : ℕ) : ℚ⟦X⟧ :=
  (-1) ^ m * ((vUnit⁻¹ ^ m.choose 2 : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) * vDiff ^ m * (balancedFactorial vUnit m)⁻¹

def thetaWord (c : ℕ → ℚ⟦X⟧) (i j : Fin n) : (Words n)⟦X⟧ :=
  mk fun k => ∑ m ∈ Finset.range (k + 1), coeff k (c m) •
    (FreeAlgebra.ι ℚ (i, Generator.F) ^ m * FreeAlgebra.ι ℚ (j, Generator.E) ^ m)

def rMatrixWord (i j : Fin n) : (Words n)⟦X⟧ := cartanWord i j (1 / 4) * thetaWord thetaCoeff i j

def rMatrixInvWord (i j : Fin n) : (Words n)⟦X⟧ :=
  thetaWord thetaInvCoeff i j * cartanWord i j (-1 / 4)

/-- The universal `R`-matrix placed in the factors `i` and `j` of `U_h^{⊗̂ n}`.

See more: habiro-unified-wrt p.11
Convention: stated for any pair of factors of `U_h^{⊗̂ n}`; `n = 2, (i, j) = (0, 1)` gives the source's `R`; at `i = j` the same formula is a default outside the source's domain, which is `i ≠ j`. -/
def rMatrix (i j : Fin n) : TensorPower n := RingQuot.mkAlgHom ℚ⟦X⟧ _ (rMatrixWord i j)

/-- The formula for the inverse of the universal `R`-matrix, placed in the factors `i` and `j`.

See more: habiro-unified-wrt p.11
Convention: stated for any pair of factors of `U_h^{⊗̂ n}`; `n = 2, (i, j) = (0, 1)` gives the source's `R⁻¹`; at `i = j` the same formula is a default outside the source's domain, where no inverse is claimed. -/
def rMatrixInv (i j : Fin n) : TensorPower n := RingQuot.mkAlgHom ℚ⟦X⟧ _ (rMatrixInvWord i j)

/-- The ribbon element `∑ β K S(α)`.

See more: habiro-unified-wrt p.11
See more: habiro-unified-wrt p.12
Convention: `S` is the structure maps of `U_h` as an argument; such maps exist and are unique, so this is one element. -/
def HopfStructure.ribbonElement (S : HopfStructure) : Uh := S.bimod (rMatrix 1 0) (K 0)

def HopfStructure.ribbonElementInv (S : HopfStructure) : Uh := S.bimod (rMatrixInv 0 1) (K 0)

/-- The group-like element `κ = ∑ S(β) α r⁻¹`, written as `S(∑ α S(β)) r⁻¹`.

See more: habiro-unified-wrt p.11
See more: habiro-unified-wrt p.12
Convention: `S` is the structure maps of `U_h` as an argument; they exist and are unique, so this is one element; `S(∑ α S(β)) = ∑ S(β) α` as `(S ⊗ S) R = R`. -/
def HopfStructure.ribbonGrouplike (S : HopfStructure) : Uh :=
  (S.antipode (S.bimod (rMatrix 0 1) 1)).unop * S.ribbonElementInv

structure CompleteModule where
  carrier : Type u
  [isAddCommGroup : AddCommGroup carrier]
  [isModuleH : Module ℚ⟦X⟧ carrier]
  [isModule : Module Uh carrier]
  [isScalarTower : IsScalarTower ℚ⟦X⟧ Uh carrier]
  isAdicComplete : IsAdicComplete (Ideal.span {X} : Ideal ℚ⟦X⟧) carrier

attribute [instance] CompleteModule.isAddCommGroup CompleteModule.isModuleH
  CompleteModule.isModule CompleteModule.isScalarTower

instance : CoeSort CompleteModule.{u} (Type u) := ⟨CompleteModule.carrier⟩

instance : Category CompleteModule.{u} where
  Hom V W := V →ₗ[Uh] W
  id V := LinearMap.id
  comp f g := g.comp f

abbrev CompleteModule.hom {V W : CompleteModule.{u}} (f : V ⟶ W) : V →ₗ[Uh] W := f

def HopfStructure.twistedAntipode (S : HopfStructure) (x : Uh) : Uh :=
  S.bimod (rMatrix 1 0) (S.bimod (rMatrixInv 1 0) 1 * (S.antipode x).unop)

end QuantumSl2

end
