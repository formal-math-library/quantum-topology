import Canon.Lemmas.Links2.CharacterValuation.Valuation
import Canon.Published2.CharacterValuation.Basic
import Canon.Published2.CharacterValuation.Order.Sanity

/-!
# Tests for the valuation of a real character

The values form a valuation that extends the character; the field of Laurent series is an example.
-/

namespace Published2.CharacterValuationTests

open Published2.CharacterValuation Published2.HughesFree

section General

variable {K G D : Type*} [DivisionRing K] [Group G] [DivisionRing D]
  {f : MonoidAlgebra K G →+* D} {φ : G →* Multiplicative ℝ}

/-- The values form a valuation on the division closure of the group ring. -/
theorem exists_addValuation (hf : IsStronglyHughesFree f) :
    ∃ v : AddValuation (divisionClosure f ⊤) (WithTop ℝ), ∀ x, v x = valuation f φ x :=
  CharacterValuation.exists_addValuation hf φ

/-- The value of an element of the group ring is the smallest value of `φ` on its support. -/
theorem valuation_map (hf : IsStronglyHughesFree f) {x : MonoidAlgebra K G} {g : G}
    (hg : x.coeff g ≠ 0) (h : ∀ g', x.coeff g' ≠ 0 → φ g ≤ φ g') :
    valuation f φ (f x) = (φ g).toAdd := by
  have := valuation_eq hf (hasOrder_map hf hg h) (hasOrder_single f φ 1) (x := f x)
    (by rw [← MonoidAlgebra.one_def, map_one, one_mul])
  simpa using this

/-- The elements outside the division closure of the group ring have the value `⊤`. -/
theorem valuation_of_notMem (hf : IsStronglyHughesFree f) {x : D} (hx : x ∉ divisionClosure f ⊤) :
    valuation f φ x = ⊤ :=
  CharacterValuation.valuation_of_notMem hf hx

end General

/-- The variable `t` of the field of Laurent series has the value `1`. -/
theorem valuation_variable : valuation laurent (Int.castAddHom ℝ).toMultiplicative
    (laurent (.single (.ofAdd 1) 1)) = 1 :=
  (valuation_single isStronglyHughesFree_laurent _).trans (congrArg _ Int.cast_one)

/-- Zero has the value `⊤`. -/
theorem valuation_zero : valuation laurent (Int.castAddHom ℝ).toMultiplicative 0 = ⊤ :=
  CharacterValuation.valuation_zero isStronglyHughesFree_laurent

end Published2.CharacterValuationTests
