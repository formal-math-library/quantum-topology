import Canon.Published3.Coxeter.EulerForm

/-!
# The skew-symmetric form of a Coxeter element

The Euler form `E` of a Coxeter element `c` splits the invariant symmetric form of the Coxeter
group, `⟨x, y⟩ = E (x, y) + E (y, x)`. The difference of the two summands is a skew-symmetric form,
which depends on `c`.

## Main definition

* `Published3.Coxeter.skewForm M l`: the skew-symmetric form of the Coxeter element with the word
  `l`.
-/

namespace Published3.Coxeter

variable {B : Type*} [Fintype B] [DecidableEq B]

/-- The **skew-symmetric form** `ω_c` of the Coxeter element `c = s₁ ⋯ s_n`, for the order
`l = [s₁, …, s_n]` of the simple reflections: the difference `ω_c (x, y) = E (x, y) - E (y, x)` of
the two halves of the invariant form `⟨x, y⟩ = E (x, y) + E (y, x)`, for the Euler form `E` of `c`.
Its value at two simple roots `e_s` and `e_t` is `-⟨e_s, e_t⟩ = 2 cos (π / m_st)` if `s` comes
before `t`, and `⟨e_s, e_t⟩` if `s` comes after `t`.

Convention: for any other list `l` a repeated letter counts where it first occurs, and the letters that are missing in `l` come after all others, with the value `0` between two of them.

See more: standard notion (N. Reading and D. Speyer, Sortable elements in infinite Coxeter groups) -/
noncomputable def skewForm (M : CoxeterMatrix B) (l : List B) : LinearMap.BilinForm ℝ (B → ℝ) :=
  eulerForm M l - (eulerForm M l).flip

end Published3.Coxeter
