import Canon.AlgebraicTopology.Quasicategory.Presentable.EnCenter
import Canon.AlgebraicTopology.Quasicategory.Presentable.EnCenter.Sanity

open CategoryTheory

local notation "Fin∗" => InducedCategory Pointed fun n : ℕ => Pointed.of (none : Option (Fin n))

namespace RT.Witnesses.AlgebraicTopology.Quasicategory.Presentable.EnCenter

/-- The doubly based finite set `{∗, 1, 2}` with second base point `+ = 2`, i.e. `{1}_∗ ⊔ +`:
the card is `2` and `+` is the element `1 : Fin 2`.
See more: Ben-Zvi–Francis–Nadler, Integral transforms and Drinfeld centers, §5.3, unnumbered. -/
abbrev onePlus : FinDoublyBased := ⟨2, some 1⟩

/-- The doubly based finite set `{∗, +}`, i.e. `∅_∗ ⊔ +`.
See more: Ben-Zvi–Francis–Nadler, Integral transforms and Drinfeld centers, §5.3, unnumbered. -/
abbrev emptyPlus : FinDoublyBased := ⟨1, some 0⟩

/-- The based map `{∗, 1, +} → {∗, +}`, `∗ ↦ ∗`, `1 ↦ ∗`, `+ ↦ +`. -/
def collapseFun : Option (Fin 2) → Option (Fin 1)
  | some 1 => some 0
  | _ => none

/-- The morphism `{1}_∗ ⊔ + → ∅_∗ ⊔ +` of `Fin₊` collapsing `1` to `∗` and keeping `+`: a based
map with `α(+) = +` and `+ ∈ α⁻¹(+)`.
See more: Ben-Zvi–Francis–Nadler, Integral transforms and Drinfeld centers, §5.3, unnumbered. -/
def collapseHom : FinDoublyBased.Hom onePlus emptyPlus where
  toHom := InducedCategory.homMk ⟨collapseFun, rfl⟩
  map_plus p hp := by
    obtain rfl : p = 1 := (Option.some_injective _ hp).symm
    exact Or.inr rfl
  plus_mem q hq := by
    obtain rfl : q = 0 := (Option.some_injective _ hq).symm
    exact ⟨1, rfl, rfl⟩

end RT.Witnesses.AlgebraicTopology.Quasicategory.Presentable.EnCenter

