import Canon.Published.Computability.Store
import Mathlib.Logic.Function.Basic

/-!
# Tests for stores

A store assigns an integer to every variable and to every entry of an array, and these values can be
chosen freely.  Without arrays a store is a function on the set of variables.  An assignment changes
the value of one variable.
-/

namespace Published.Computability.StoreSanity

variable {V A : Type*}

/-- The values of the variables and the entries of the arrays can be chosen freely, and they
determine the store. -/
theorem values_bijective :
    Function.Bijective fun s : Store V A => (Sum.elim s.var fun i => s.arr i.1 i.2 : V ⊕ A × ℕ → ℤ) :=
  ⟨fun _ _ h => Store.ext (funext fun x => congrFun h (.inl x))
    (funext fun a => funext fun n => congrFun h (.inr (a, n))),
    fun f => ⟨⟨fun x => f (.inl x), fun a n => f (.inr (a, n))⟩, funext fun c => by cases c <;> rfl⟩⟩

/-- Without arrays a store is a function on the set of variables. -/
theorem var_bijective : Function.Bijective (Store.var : Store V Empty → V → ℤ) :=
  ⟨fun _ _ h => Store.ext h (funext fun a => a.elim), fun f => ⟨⟨f, fun a => a.elim⟩, rfl⟩⟩

/-- Example. The assignment `x := x + y` changes the store with `x = 5` and `y = 7` into the one with
`x = 12` and `y = 7`; the array stays the same. -/
theorem assign_add (a : ℕ → ℤ) :
    let s : Store Bool Unit := ⟨fun b => cond b 5 7, fun _ => a⟩
    { s with var := Function.update s.var true (s.var true + s.var false) } =
      (⟨fun b => cond b 12 7, fun _ => a⟩ : Store Bool Unit) := by
  intro s
  ext b
  · cases b <;> rfl
  · rfl

end Published.Computability.StoreSanity
