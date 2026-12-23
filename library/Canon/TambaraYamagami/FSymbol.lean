/-
The fusion rules and the F-symbols (associativity constraints in the standard bases) of the
Tambara–Yamagami categories, in the conventions of `Canon.Lemmas.FSymbol.Basic`.
Labels: `Option A`, with `some a` the invertible simple object `a` and `none` the object `m`.
-/
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Units.Hom
import Canon.Lemmas.FSymbol.Basic

namespace TambaraYamagami

variable {A : Type*} {k : Type*}

/-- The Tambara–Yamagami fusion rules on the labels `Option A`: `fusion s t u` says that `u`
occurs in `s ⊗ t`, where `a ⊗ b = ab`, `a ⊗ m = m = m ⊗ a` and `m ⊗ m` is the sum of all `a`. -/
def fusion [Mul A] : Option A → Option A → Option A → Prop
  | some a, some b, u => u = some (a * b)
  | some _, none, u => u = none
  | none, some _, u => u = none
  | none, none, u => u ≠ none

instance fusion.decidable [Mul A] [DecidableEq A] (s t u : Option A) :
    Decidable (fusion s t u) := by
  rcases s with _ | a <;> rcases t with _ | b <;> unfold fusion <;> infer_instance

/-- The F-symbols of `TY(A, χ, τ)`: `fSymbol χ τ s t u v x y` is the coefficient `F^{stu}_v(x, y)`
of the associator `(s ⊗ t) ⊗ u ⟶ s ⊗ (t ⊗ u)` on the summand `v`, from the channel `x` of `s ⊗ t`
to the channel `y` of `t ⊗ u`.  All are `1` on admissible labels, except
`F^{amb}_m = χ(a, b)`, `F^{mam}_c = χ(a, c)` and `F^{mmm}_m(a, b) = τ χ(a, b)⁻¹`. -/
def fSymbol [Mul A] [DecidableEq A] [Field k] (χ : A → A → kˣ) (τ : k) :
    Option A → Option A → Option A → Option A → Option A → Option A → k
  | some a, some b, some c, some d, some x, some y =>
      if x = a * b ∧ y = b * c ∧ d = a * b * c then 1 else 0
  | some a, some b, none, none, some x, none => if x = a * b then 1 else 0
  | none, some a, some b, none, none, some y => if y = a * b then 1 else 0
  | some a, none, some b, none, none, none => χ a b
  | some a, none, none, some c, none, some y => if c = a * y then 1 else 0
  | none, none, some a, some c, some x, none => if c = x * a then 1 else 0
  | none, some a, none, some c, none, none => χ a c
  | none, none, none, none, some a, some b => τ * ((χ a b)⁻¹ : kˣ)
  | _, _, _, _, _, _ => 0

/-- The F-symbols of the inverse associators of `TY(A, χ, τ)`:
`fSymbolInv χ τ s t u v y x` is the coefficient from the channel `y` of `t ⊗ u` to the channel
`x` of `s ⊗ t`. -/
def fSymbolInv [Mul A] [DecidableEq A] [Field k] (χ : A → A → kˣ) (τ : k) :
    Option A → Option A → Option A → Option A → Option A → Option A → k
  | some a, some b, some c, some d, some y, some x =>
      if x = a * b ∧ y = b * c ∧ d = a * b * c then 1 else 0
  | some a, some b, none, none, none, some x => if x = a * b then 1 else 0
  | none, some a, some b, none, some y, none => if y = a * b then 1 else 0
  | some a, none, some b, none, none, none => ((χ a b)⁻¹ : kˣ)
  | some a, none, none, some c, some y, none => if c = a * y then 1 else 0
  | none, none, some a, some c, none, some x => if c = x * a then 1 else 0
  | none, some a, none, some c, none, none => ((χ a c)⁻¹ : kˣ)
  | none, none, none, none, some b, some a => τ * χ b a
  | _, _, _, _, _, _ => 0

end TambaraYamagami
