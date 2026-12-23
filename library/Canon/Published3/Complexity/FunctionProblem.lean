/-
The problem of computing a function.
-/
import Canon.Published3.Complexity.SearchProblem

/-!
# The problem of computing a function

The problem of computing a function is the search problem in which the value of the function is the
only valid answer.

## Main definitions

* `Published3.SearchProblem.ofFun f`: the problem of computing the function `f` of words.
* `Published3.SearchProblem.ofEncoded enc out f`: the problem of computing the function `f` of
  objects that are written as words.
-/

namespace Published3.SearchProblem

variable {Γ Γ' : Type*}

/-- The **function problem** of a function `f` of words, as a search problem: every word is
promised, and the only valid answer on `x` is `f x`.

See more: standard textbooks -/
def ofFun (f : List Γ → List Γ') : SearchProblem Γ Γ' where
  promise := Set.univ
  IsAnswer x y := y = f x
  exists_isAnswer x _ := ⟨f x, rfl⟩

/-- The problem of computing a **function of encoded objects**: an object `a` is written as the word
`enc a` and the value `f a` as the word `out (f a)`.  The promise is that the input is the code of
an object `a`, and the valid answer is the code of `f a`.

See more: standard textbooks
Convention: codes are meant to be injective; for other codes the code of `f a` is valid for each of the objects `a` that the input stands for. -/
def ofEncoded {α β : Type*} (enc : α → List Γ) (out : β → List Γ') (f : α → β) :
    SearchProblem Γ Γ' where
  promise := Set.range enc
  IsAnswer x y := ∃ a, enc a = x ∧ out (f a) = y
  exists_isAnswer := by
    rintro _ ⟨a, rfl⟩
    exact ⟨_, a, rfl, rfl⟩

end Published3.SearchProblem
