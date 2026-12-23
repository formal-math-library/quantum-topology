import Canon.Topology.MappingClassGroup.Humphries

open Set Topology
open scoped Manifold

noncomputable section

universe u v

local notation "𝔼" m:max => EuclideanSpace ℝ (Fin m)

namespace MappingClassGroup

/-- `c₀` crosses `c₄`.
Catalogue: qt-def-humphries-generators. -/
theorem humphriesCrossing_zero_four : humphriesCrossing 0 4 = true := by decide

/-- Non-instance: `c₀` crosses none of `c₀, c₁, c₂, c₃` (it is not a link of the chain).
Catalogue: qt-def-humphries-generators. -/
theorem humphriesCrossing_zero_lt_four : ∀ j < 4, humphriesCrossing 0 j = false := by decide

/-- In genus `3` the crossing graph on `c₀, …, c₆` has `2g = 6` edges (a tree).
Catalogue: qt-def-humphries-generators. -/
theorem humphriesCrossing_card_genus_three :
    ((List.range 7).flatMap fun i => (List.range 7).filter fun j => humphriesCrossing i j).length
      = 6 := by decide

end MappingClassGroup

namespace LabeledSurface

variable {C : Type v} {S : LabeledSurface.{u} C} {g : ℕ}
  {c : Fin (2 * g + 1) → UnitAddCircle × ℝ → S}

/-- A Humphries system lives on a closed surface: `Σ` has no boundary circles.
Catalogue: qt-def-humphries-generators. -/
theorem IsHumphriesSystem.card_boundary (hc : S.IsHumphriesSystem c) :
    Nat.card (ConnectedComponents ((𝓡∂ 2).boundary S)) = 0 :=
  hc.1.2.2.1

/-- Each curve of a Humphries system is an annulus (an open embedding of `S¹ × ℝ`), so its
Dehn twist is defined.
Catalogue: qt-def-humphries-generators. -/
theorem IsHumphriesSystem.isOpenEmbedding (hc : S.IsHumphriesSystem c) (i : Fin (2 * g + 1)) :
    IsOpenEmbedding fun z : (univ : Set (UnitAddCircle × ℝ)) => c i z :=
  (hc.2.1 i).fst

/-- `c₁` and `c₂` cross once (so `a₁ a₂ a₁ = a₂ a₁ a₂`), for `g ≥ 1`.
Catalogue: qt-def-humphries-generators. -/
theorem IsHumphriesSystem.crossOnce_one_two (hc : S.IsHumphriesSystem c) (hg : 1 ≤ g) :
    S.CrossOnce (c ⟨1, by omega⟩) (c ⟨2, by omega⟩) :=
  (hc.2.2 ⟨1, by omega⟩ ⟨2, by omega⟩).1 rfl

/-- `c₀` and `c₄` cross once, for `g ≥ 2`.
Catalogue: qt-def-humphries-generators. -/
theorem IsHumphriesSystem.crossOnce_zero_four (hc : S.IsHumphriesSystem c) (hg : 2 ≤ g) :
    S.CrossOnce (c ⟨0, by omega⟩) (c ⟨4, by omega⟩) :=
  (hc.2.2 ⟨0, by omega⟩ ⟨4, by omega⟩).1 rfl

/-- `c₀` and `c₁` are disjoint (`c₀` is not the first link of the chain), for `g ≥ 1`.
Catalogue: qt-def-humphries-generators. -/
theorem IsHumphriesSystem.disjoint_zero_one (hc : S.IsHumphriesSystem c) (hg : 1 ≤ g) :
    Disjoint (range (c ⟨0, by omega⟩)) (range (c ⟨1, by omega⟩)) :=
  (hc.2.2 ⟨0, by omega⟩ ⟨1, by omega⟩).2 (fun h => by simp at h) rfl rfl

/-- Degenerate case `g = 0`: there are no Humphries generators (`Γ(S²)` is trivial).
Catalogue: qt-def-humphries-generators. -/
theorem humphriesGenerators_genus_zero (c : Fin (2 * 0 + 1) → UnitAddCircle × ℝ → S) :
    S.humphriesGenerators c = ∅ := by
  refine eq_empty_of_forall_notMem fun x ⟨i, hi, _⟩ => ?_
  have : (i : ℕ) = 0 := by omega
  omega

/-- Genus `1`: every generator is a twist about `c₁` or `c₂` (Wajnryb's `a₁`, `a₂`).
Catalogue: qt-def-humphries-generators. -/
theorem mem_humphriesGenerators_genus_one {c : Fin (2 * 1 + 1) → UnitAddCircle × ℝ → S}
    {x : MappingClassGroup S} (hx : x ∈ S.humphriesGenerators c) :
    ∃ i : Fin 3, (i : ℕ) ≠ 0 ∧ S.IsChartClass
      (fun z : (univ : Set (UnitAddCircle × ℝ)) => c i z) Homeomorph.annulusTwist x := by
  obtain ⟨i, hi, hx⟩ := hx
  exact ⟨i, hi.resolve_right (by omega), hx⟩

/-- The generators are positive twists: a representative of each moves `cᵢ(0, ¼)` to
`cᵢ(¼, ¼)`, a quarter turn forward (the inverse twist would give `cᵢ(-¼, ¼)`).
Catalogue: qt-def-humphries-generators. -/
theorem humphriesGenerators.exists_apply {x : MappingClassGroup S}
    (hx : x ∈ S.humphriesGenerators c) :
    ∃ i : Fin (2 * g + 1), ∃ f : S ⟶ S, toSurf.map f = x.hom ∧
      f.toHomeomorph (c i ((0 : UnitAddCircle), (1 / 4 : ℝ))) =
        c i (((1 / 4 : ℝ) : UnitAddCircle), (1 / 4 : ℝ)) := by
  obtain ⟨i, -, f, hf, -, hmap⟩ := hx
  refine ⟨i, f, hf, hmap ⟨((0 : UnitAddCircle), (1 / 4 : ℝ)), mem_univ _⟩
    ⟨(((1 / 4 : ℝ) : UnitAddCircle), (1 / 4 : ℝ)), mem_univ _⟩ ?_⟩
  show _ = ((0 : UnitAddCircle) + ((max 0 (min (1 / 4 : ℝ) 1) : ℝ) : UnitAddCircle), (1 / 4 : ℝ))
  rw [min_eq_left (by norm_num), max_eq_right (by norm_num), zero_add]

end LabeledSurface
