import Canon.Skein.QuantumTrace.ChekhovFock
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Notation


noncomputable section

open Matrix

variable {E H : Type*} {S : Type*}

def QuantumTwoTorus.form : LinearMap.BilinForm ℤ (Fin 2 → ℤ) := Matrix.toBilin' !![0, 1; 0, 0]

abbrev QuantumTwoTorus (R : Type*) [CommRing R] (q : Rˣ) : Type _ :=
  LinearMap.BilinForm.QuantumTorus R q QuantumTwoTorus.form

namespace QuantumTwoTorus

variable (R : Type*) [CommRing R] (q : Rˣ)

def X : QuantumTwoTorus R q := LinearMap.BilinForm.QuantumTorus.monomial R q _ (Pi.single 0 1)

def Y : QuantumTwoTorus R q := LinearMap.BilinForm.QuantumTorus.monomial R q _ (Pi.single 1 1)

end QuantumTwoTorus

abbrev ClusterAlgebra.nondegenerateQuantumTorus {I : Type*} [Fintype I] [DecidableEq I]
    (R : Type*) [CommRing R] (ω : Rˣ) (ε : Matrix I I ℤ) (_hε : ε.det ≠ 0) : Type _ :=
  LinearMap.BilinForm.QuantumTorus R ω (Matrix.toBilin' ε.adjugate)
