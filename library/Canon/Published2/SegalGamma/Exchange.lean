import Canon.HigherCat.Gamma

/-!
# The exchange of the two points of `⟨2⟩` in Segal's category

In a symmetric monoidal structure given by a functor from Segal's category `Γ`, the exchange of the
two points of `⟨2⟩ = {0, 1, 2}` induces the braiding.

## Main definitions

* `Published2.SegalGamma.exchange`: the morphism `⟨2⟩ ⟶ ⟨2⟩` of `Γ` with `1 ↦ 2` and `2 ↦ 1`.
-/

namespace Published2.SegalGamma

open CategoryTheory HigherCat

/-- The morphism `c : ⟨2⟩ ⟶ ⟨2⟩` of Segal's category `Γ` that exchanges the two points of
`⟨2⟩ = {0, 1, 2}` other than the base point `0`: it sends `1` to `2` and `2` to `1`.

See more: calaque-scheimbauer-infinity-n-cobordisms p.22 -/
def exchange : @Quiver.Hom SegalGamma _ (2 : ℕ) (2 : ℕ) :=
  InducedCategory.homMk { toFun := (![0, 2, 1] : Fin 3 → Fin 3), map_point := rfl }

end Published2.SegalGamma
