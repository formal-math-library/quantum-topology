import Canon.Topology.MappingClassGroup.Presentation

open Set Topology

universe u v

noncomputable section

set_option quotPrecheck false in
local notation "⟪" ψ "⟫" => fun z : (univ : Set (UnitAddCircle × ℝ)) => ψ (z : UnitAddCircle × ℝ)

namespace MappingClassGroup

/-- The crossing pattern of the Humphries curves, indexed by `ℕ`: `cᵢ` and `cⱼ` (`i` first) cross
once exactly when `1 ≤ i` and `j = i + 1` (the chain `c₁, …, c_{2g}`) or `i = 0` and `j = 4`;
every other pair of distinct curves is disjoint. It is read on `0, …, 2g`.
See more: bdsv-extended-3d-bordism-modular-objects, Figure 3 caption / §5.4, cited from [11].
Catalogue: qt-def-humphries-generators. -/
def humphriesCrossing (i j : ℕ) : Bool :=
  (1 ≤ i && j == i + 1) || (i == 0 && j == 4)

end MappingClassGroup

section Surfaces

open scoped Manifold

namespace LabeledSurface

variable {C : Type v}

/-- A Humphries system on `Σ`: `Σ` is closed, connected, of genus `g` (type `Σ_{g,0}`), and
`c₀, …, c_{2g}` are positive annuli such that `cᵢ`, `cⱼ` cross once whenever
`humphriesCrossing i j` (`c₁, …, c_{2g}` a chain, `c₀` crossing `c₄`) and are disjoint whenever
`i ≠ j` and neither `humphriesCrossing i j` nor `humphriesCrossing j i`.
See more: bdsv-extended-3d-bordism-modular-objects, Figure 3 caption / §5.4, cited from [11].
Catalogue: qt-def-humphries-generators. -/
def IsHumphriesSystem (S : LabeledSurface.{u} C) {g : ℕ}
    (c : Fin (2 * g + 1) → UnitAddCircle × ℝ → S) : Prop :=
  S.IsOfType g 0 ∧ (∀ i, S.IsPositiveChart
      ⟨fun p => ((((p.2 : ℝ) / 2 : ℝ) : UnitAddCircle), (p.1 : ℝ)), by fun_prop⟩ ⟪c i⟫) ∧
    ∀ i j : Fin (2 * g + 1),
      (MappingClassGroup.humphriesCrossing i j → S.CrossOnce (c i) (c j)) ∧
      (i ≠ j → MappingClassGroup.humphriesCrossing i j = false →
        MappingClassGroup.humphriesCrossing j i = false → Disjoint (range (c i)) (range (c j)))

/-- The Humphries generators `aᵢ` of `Γ(Σ_g) = MCG(Σ)`: the positive Dehn twists (the twist
`Homeomorph.annulusTwist` of the model annulus, transported along `cᵢ`) about the curves of a
Humphries system, `i = 0, …, 2g`, except `a₀` when `g ≤ 1` (in genus `1` Wajnryb's generators
are `a₁, a₂`; in genus `0` the set is empty).
See more: bdsv-extended-3d-bordism-modular-objects, Figure 3 caption / §5.4, cited from [11].
Catalogue: qt-def-humphries-generators. -/
def humphriesGenerators (S : LabeledSurface.{u} C) {g : ℕ}
    (c : Fin (2 * g + 1) → UnitAddCircle × ℝ → S) : Set (MappingClassGroup S) :=
  {x | ∃ i : Fin (2 * g + 1), ((i : ℕ) ≠ 0 ∨ 2 ≤ g) ∧
    S.IsChartClass ⟪c i⟫ Homeomorph.annulusTwist x}

end LabeledSurface

end Surfaces
