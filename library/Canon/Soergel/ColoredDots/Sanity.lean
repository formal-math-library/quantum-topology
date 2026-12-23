import Canon.Soergel.ColoredDots
import Canon.RingTheory.BottSamelsonExpression
import Mathlib.GroupTheory.Coxeter.Basic

/-!
# Tests for coloured-dot pictures

The row has one dot for each letter, in the order of the letters, keeps repeated letters and
determines the expression, hence its Bott–Samelson bimodule; rows are put side by side when
expressions are concatenated. The example is the expression `s t t` of the Coxeter system of
type `A₂`, with its two simple reflections coloured `1` and `0`.
-/

namespace Soergel.ColoredDotsSanity

variable {B Colour : Type*} (colour : B ↪ Colour)

/-- There are as many dots as letters. -/
theorem length_coloredDots {m : ℕ} (x : Fin m → B) : (coloredDots colour x).length = m :=
  List.length_ofFn

/-- The `i`-th dot from the left has the colour of the `i`-th letter. -/
theorem getElem_coloredDots {m : ℕ} (x : Fin m → B) (i : ℕ) (h : i < m) :
    (coloredDots colour x)[i]'(by rw [length_coloredDots]; exact h) = colour (x ⟨i, h⟩) := by
  simp [coloredDots]

/-- The empty expression has no dot. -/
theorem coloredDots_empty (x : Fin 0 → B) : coloredDots colour x = [] :=
  List.ofFn_zero

/-- Two expressions with the same row are the same, of the same length. -/
theorem coloredDots_inj {m n : ℕ} (x : Fin m → B) (y : Fin n → B)
    (h : coloredDots colour x = coloredDots colour y) :
    (⟨m, x⟩ : Σ m, Fin m → B) = ⟨n, y⟩ := by
  obtain rfl : m = n := by simpa [coloredDots] using congrArg List.length h
  obtain rfl : x = y := funext fun i => colour.injective (congrFun (List.ofFn_inj.1 h) i)
  rfl

/-- A row determines the Bott–Samelson bimodule of its expression. -/
theorem expression_eq_of_coloredDots_eq {R : Type*} [CommRing R] (s : B → R →+* R) {m n : ℕ}
    (x : Fin m → B) (y : Fin n → B) (h : coloredDots colour x = coloredDots colour y) :
    BottSamelsonBimodule.Expression s x = BottSamelsonBimodule.Expression s y :=
  congrArg (fun z : Σ m, Fin m → B => BottSamelsonBimodule.Expression s z.2)
    (coloredDots_inj colour x y h)

/-- The row of a concatenation is the two rows side by side. -/
theorem coloredDots_append {m n : ℕ} (x : Fin m → B) (y : Fin n → B) :
    coloredDots colour (Fin.append x y) = coloredDots colour x ++ coloredDots colour y := by
  rw [coloredDots, coloredDots, coloredDots, ← List.ofFn_fin_append]
  congr 1
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

/-- The two simple reflections of type `A₂` coloured `1` and `0`. -/
def swapColour : Fin 2 ↪ ℕ where
  toFun i := 1 - i.val
  inj' := by decide

/-- The expression `s t t` in type `A₂` gives the row `1, 0, 0`. -/
theorem coloredDots_stt :
    coloredDots swapColour (![0, 1, 1] : Fin 3 → Fin 2) = [1, 0, 0] := by decide

/-- The expressions `s t` and `t s` of type `A₂` have different rows, although both have one dot
of each colour. -/
theorem coloredDots_st_ne_ts :
    coloredDots swapColour (![0, 1] : Fin 2 → Fin 2) ≠ coloredDots swapColour ![1, 0] := by decide

/-- For any Coxeter system of type `A₂` the rows of equal expressions multiply to equal elements,
and the row `1, 0, 0` names the element `s t t`. -/
theorem wordProd_of_coloredDots {W : Type*} [Group W] (cs : CoxeterSystem (CoxeterMatrix.A 2) W)
    {m : ℕ} (x : Fin m → Fin 2) (h : coloredDots swapColour x = [1, 0, 0]) :
    cs.wordProd (List.ofFn x) = cs.simple 0 := by
  rw [← coloredDots_stt] at h
  have := coloredDots_inj swapColour x _ h
  obtain rfl : m = 3 := congrArg Sigma.fst this
  obtain rfl := eq_of_heq (Sigma.mk.inj this).2
  simp [CoxeterSystem.wordProd]

end Soergel.ColoredDotsSanity
