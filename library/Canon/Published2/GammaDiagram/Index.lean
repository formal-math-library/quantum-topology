import Canon.HigherCat.Gamma

/-!
# The index category of `Γ`-objects in `n`-uple simplicial spaces

A `Γ`-object in `n`-uple simplicial spaces takes two arguments: an object of Segal's category `Γ`
and a multi-index.  So it is a diagram of simplicial sets on the product of `Γ` with the `n`-th
power of the opposite of the simplex category.

## Main definitions

* `Published2.GammaDiagram.Index n`: the category `Γ × (Δ^op)^n`.
-/

open CategoryTheory

namespace Published2.GammaDiagram

/-- The category `Γ × (Δ^op)^n`: the product of Segal's category `Γ` of the finite pointed sets
`⟨m⟩` with the opposite of the `n`-th power of the simplex category.  Functors from it to
simplicial sets are the `Γ`-objects in `n`-uple simplicial spaces, among them the symmetric
monoidal `n`-fold Segal spaces.

See more: grady-pavlov-extended-field-theories-local p.12
See more: grady-pavlov-geometric-cobordism-hypothesis p.7
Convention: the sources take presheaves on Γ × Δ^{×d}, where Γ is the opposite of the category of finite pointed sets; this is the opposite of their category, so that their presheaves are functors out of it. -/
@[implicit_reducible]
def Index (n : ℕ) : Type :=
  HigherCat.SegalGamma × (Fin n → SimplexCategory)ᵒᵖ
deriving Category

end Published2.GammaDiagram
