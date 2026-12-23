import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic

namespace TemperleyLieb

variable {R : Type*} [CommRing R]


def twoColoredQuantumInt : R → R → ℕ → R
  | _, _, 0 => 0
  | _, _, 1 => 1
  | x, y, k + 2 => x * twoColoredQuantumInt y x (k + 1) - twoColoredQuantumInt x y k
































@[simp] lemma twoColoredQuantumInt_zero (x y : R) : twoColoredQuantumInt x y 0 = 0 := rfl

@[simp] lemma twoColoredQuantumInt_one (x y : R) : twoColoredQuantumInt x y 1 = 1 := rfl

@[simp] lemma twoColoredQuantumInt_add_two (x y : R) (k : ℕ) :
    twoColoredQuantumInt x y (k + 2) =
      x * twoColoredQuantumInt y x (k + 1) - twoColoredQuantumInt x y k := rfl

end TemperleyLieb
