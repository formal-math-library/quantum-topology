import Canon.Skein.QuantumTrace.ChekhovFock
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Pi


noncomputable section

open Set

namespace LinearMap.BilinForm.QuantumTorus
variable (R : Type*) [CommRing R]

def rankTwoForm : LinearMap.BilinForm ℤ (Fin 2 → ℤ) :=
  (LinearMap.mul ℤ ℤ).compl₁₂ (LinearMap.proj 0) (LinearMap.proj 1)

abbrev RankTwo (q : Rˣ) : Type _ := QuantumTorus R q rankTwoForm

def rankTwoInvolution (q : Rˣ) : RankTwo R q →ₐ[R] RankTwo R q :=
  map (-AddMonoidHom.id _) fun a b => by
    simp only [AddMonoidHom.neg_apply, AddMonoidHom.id_apply, map_neg, LinearMap.neg_apply,
      neg_neg]

def rankTwoEven (q : Rˣ) : Submodule R (RankTwo R q) :=
  LinearMap.ker ((rankTwoInvolution R q).toLinearMap - LinearMap.id)

def rankTwoOdd (q : Rˣ) : Submodule R (RankTwo R q) :=
  LinearMap.ker ((rankTwoInvolution R q).toLinearMap + LinearMap.id)

end LinearMap.BilinForm.QuantumTorus
