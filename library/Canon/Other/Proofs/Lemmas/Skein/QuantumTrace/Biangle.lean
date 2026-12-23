import Canon.Other.Proofs.Lemmas.DiagramAlgebra.BracketTransfer
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The biangle weights of the quantum trace

The values of Bonahon and Wong on the elementary pieces of a biangle at `A = ω⁻²`, as a vertex
model on two signs. The strip is read with one edge at the top and the other at the bottom and
with the ends on each edge ordered from left to right by increasing height, so a minimum is an arc
at the top edge and a maximum one at the bottom edge.

The relations proved here are those of regular isotopy, the value `-(A² + A⁻²)` of a circle, the
value `-A^(±3)` of a curl and the resolution of a crossing.
-/

noncomputable section

namespace Canon.QuantumTrace

open Finset

variable {R : Type*} [CommRing R] (ω : Rˣ)

/-- The value of an arc at the top edge with sign `p` at its lower and `q` at its higher end:
`-ω⁻⁵` for `(-, +)` and `ω⁻¹` for `(+, -)`. -/
def cupWeight (p q : ℤˣ) : R :=
  if p = q then 0 else if q = 1 then -((ω ^ (-5 : ℤ) : Rˣ) : R) else ((ω⁻¹ : Rˣ) : R)

/-- The value of an arc at the bottom edge with sign `p` at its lower and `q` at its higher end:
`ω` for `(-, +)` and `-ω⁵` for `(+, -)`. -/
def capWeight (p q : ℤˣ) : R :=
  if p = q then 0 else if q = 1 then (ω : R) else -((ω : R) ^ 5)

/-- The skein parameter `A = ω⁻²` of a crossing whose strand from the lower left is on top, and
`A⁻¹` for the other crossing. -/
def smoothingWeight (o : Bool) : Rˣ := if o then (ω ^ 2)⁻¹ else ω ^ 2

/-- The value of a crossing with signs `a`, `b` at the bottom and `p`, `q` at the top: the
smoothing into two vertical strands weighted by `smoothingWeight`, that into a maximum and a
minimum by its inverse. -/
def crossWeight (o : Bool) (p q a b : ℤˣ) : R :=
  (smoothingWeight ω o : R) * (if p = a ∧ q = b then 1 else 0) +
    ((smoothingWeight ω o)⁻¹ : Rˣ) * (cupWeight ω p q * capWeight ω a b)

/-- The biangle weights as a vertex model on signs. -/
def biangleModel : VertexModel R ℤˣ where
  cup := cupWeight ω
  cap :=
    { toFun f := ∑ a, ∑ b, capWeight ω a b * f a b
      map_add' f g := by simp [mul_add, sum_add_distrib]
      map_smul' c f := by simp; ring }
  cross o :=
    { toFun f p q := ∑ a, ∑ b, crossWeight ω o p q a b * f a b
      map_add' f g := by funext p q; simp [mul_add, sum_add_distrib]
      map_smul' c f := by funext p q; simp; ring }

/-- Arcs at either edge with equal signs vanish. -/
@[simp] theorem cupWeight_self (p : ℤˣ) : cupWeight ω p p = 0 := if_pos rfl

/-- Arcs at either edge with equal signs vanish. -/
@[simp] theorem capWeight_self (p : ℤˣ) : capWeight ω p p = 0 := if_pos rfl

/-- The two arcs differ by a curl: the one at the bottom is `-ω⁶` times the one at the top. -/
theorem capWeight_eq_mul_cupWeight (p q : ℤˣ) :
    capWeight ω p q = -((ω : R) ^ 6) * cupWeight ω p q := by
  have h := ω.mul_inv
  rcases Int.units_eq_one_or p with rfl | rfl <;> rcases Int.units_eq_one_or q with rfl | rfl <;>
    simp [capWeight, cupWeight] <;> grind

set_option maxHeartbeats 1000000 in
/-- The biangle model obeys the moves of regular isotopy. -/
theorem biangleModel_isRegular : (biangleModel ω).IsRegular := by
  have h := ω.mul_inv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g x
    rcases Int.units_eq_one_or x with rfl | rfl
    all_goals simp [biangleModel, cupWeight, capWeight]
    all_goals grind
  · intro g x
    rcases Int.units_eq_one_or x with rfl | rfl
    all_goals simp [biangleModel, cupWeight, capWeight]
    all_goals grind
  · intro o f
    funext p q
    cases o <;> rcases Int.units_eq_one_or p with rfl | rfl <;>
      rcases Int.units_eq_one_or q with rfl | rfl <;>
      simp [biangleModel, cupWeight, capWeight, crossWeight, smoothingWeight] <;> grind
  · intro o g p q s
    cases o <;> rcases Int.units_eq_one_or p with rfl | rfl <;>
      rcases Int.units_eq_one_or q with rfl | rfl <;>
      rcases Int.units_eq_one_or s with rfl | rfl <;>
      simp [biangleModel, cupWeight, capWeight, crossWeight, smoothingWeight] <;> grind
  · intro o f x
    cases o <;> rcases Int.units_eq_one_or x with rfl | rfl <;>
      simp [biangleModel, cupWeight, capWeight, crossWeight, smoothingWeight] <;> grind
  · intro f p q s
    rcases Int.units_eq_one_or p with rfl | rfl <;>
      rcases Int.units_eq_one_or q with rfl | rfl <;>
      rcases Int.units_eq_one_or s with rfl | rfl <;>
      simp [biangleModel, cupWeight, capWeight, crossWeight, smoothingWeight] <;> grind
  · intro o g x
    cases o <;> rcases Int.units_eq_one_or x with rfl | rfl <;>
      simp [biangleModel, cupWeight, capWeight, crossWeight, smoothingWeight] <;> grind

/-- A circle has the value `-(A² + A⁻²)` at `A = ω⁻²`. -/
theorem sum_capWeight_mul_cupWeight :
    ∑ a, ∑ b, capWeight ω a b * cupWeight ω a b =
      -((ω : R) ^ 4 + ((ω⁻¹ : Rˣ) : R) ^ 4) := by
  have h := ω.mul_inv
  simp [cupWeight, capWeight]
  grind

/-- A crossing is the combination of its two smoothings. -/
theorem sum_crossWeight_mul (o : Bool) (f : ℤˣ → ℤˣ → R) (p q : ℤˣ) :
    ∑ a, ∑ b, crossWeight ω o p q a b * f a b =
      (smoothingWeight ω o : R) * f p q +
        ((smoothingWeight ω o)⁻¹ : Rˣ) *
          (cupWeight ω p q * ∑ a, ∑ b, capWeight ω a b * f a b) := by
  rcases Int.units_eq_one_or p with rfl | rfl <;> rcases Int.units_eq_one_or q with rfl | rfl <;>
    simp [crossWeight] <;> ring

end Canon.QuantumTrace
