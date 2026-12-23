import Canon.Topology.Category.GSpace.Basic
import Mathlib.Topology.Instances.Real.Lemmas

namespace CoinducedWidening

/-- The discrete topology on the group `Equiv.Perm ℝ` of all bijections of `ℝ`.
See more: Greenlees–May, Equivariant stable homotopy theory, §1, Induced and coinduced spaces,
unnumbered (pdf p. 6).
Catalogue: ht-con-coinduced-space. -/
local instance permTopology : TopologicalSpace (Equiv.Perm ℝ) := ⊥

/-- The topology `permTopology` is discrete.
See more: Greenlees–May, Equivariant stable homotopy theory, §1, Induced and coinduced spaces,
unnumbered (pdf p. 6).
Catalogue: ht-con-coinduced-space. -/
local instance permDiscrete : DiscreteTopology (Equiv.Perm ℝ) := ⟨rfl⟩

/-- For `a ≠ b`, the swap of `a` and `b`, acting on `ℝ` through `Equiv.Perm ℝ`, is not continuous.
See more: Greenlees–May, Equivariant stable homotopy theory, §1, Induced and coinduced spaces,
unnumbered (pdf p. 6).
Catalogue: ht-con-coinduced-space. -/
theorem not_continuous_swap_smul {a b : ℝ} (hab : a ≠ b) :
    ¬ Continuous fun x : ℝ => Equiv.swap a b • x := by
  intro hf
  have hS : IsClosed ({x : ℝ | Equiv.swap a b • x = x} ∪ {b}) :=
    (isClosed_eq hf continuous_id).union isClosed_singleton
  have hsub : ({a}ᶜ : Set ℝ) ⊆ {x : ℝ | Equiv.swap a b • x = x} ∪ {b} := by
    intro x hxa
    by_cases hxb : x = b
    · exact Or.inr hxb
    · exact Or.inl (Equiv.swap_apply_of_ne_of_ne hxa hxb)
  have ha : a ∈ {x : ℝ | Equiv.swap a b • x = x} ∪ {b} :=
    hS.closure_subset_iff.2 hsub ((dense_compl_singleton a).closure_eq ▸ Set.mem_univ a)
  rcases ha with ha | ha
  · have h : Equiv.swap a b a = a := ha
    rw [Equiv.swap_apply_left] at h
    exact hab h.symm
  · exact hab (Set.mem_singleton_iff.1 ha)

/-- The point `g ↦ g⁻¹ 0` of `map_H(G, ℝ)`, for `G = H = Equiv.Perm ℝ`.
See more: Greenlees–May, Equivariant stable homotopy theory, §1, Induced and coinduced spaces,
unnumbered (pdf p. 6).
Catalogue: ht-con-coinduced-space. -/
def evalInvZero : CoinducedSpace (Equiv.Perm ℝ) ⊤ ℝ :=
  Subtype.mk ⟨fun g => g⁻¹ • (0 : ℝ), continuous_of_discreteTopology⟩ fun h g => by
    change (g * (h : Equiv.Perm ℝ)⁻¹)⁻¹ • (0 : ℝ) = (h : Equiv.Perm ℝ) • g⁻¹ • (0 : ℝ)
    rw [mul_inv_rev, inv_inv, mul_smul]

/-- Witness that `CoinducedSpace` is wider than its source: for `G = H = Equiv.Perm ℝ` (discrete)
and `Y = ℝ`, the point `g ↦ g⁻¹ 0` of `map_H(G, Y)` takes the value `1` at the swap of `0` and
`1`, and the swap of `0` and `1` moves it (the declaration and its `G`-action, evaluated); and the
action of `H` on `ℝ` is not continuous, not even one element at a time, so the source's
assumption (`Y` an `H`-space) fails of it.
See more: Greenlees–May, Equivariant stable homotopy theory, §1, Induced and coinduced spaces,
unnumbered (pdf p. 6).
Catalogue: ht-con-coinduced-space. -/
theorem coinduced_perm_real_and_not_hSpace :
    evalInvZero.1 (Equiv.swap 0 1) = 1 ∧ Equiv.swap (0 : ℝ) 1 • evalInvZero ≠ evalInvZero ∧
      ¬ ContinuousConstSMul (⊤ : Subgroup (Equiv.Perm ℝ)) ℝ := by
  have hval : evalInvZero.1 (Equiv.swap 0 1) = 1 := by
    change (Equiv.swap (0 : ℝ) 1)⁻¹ (0 : ℝ) = 1
    rw [Equiv.swap_inv, Equiv.swap_apply_left]
  refine ⟨hval, fun h => ?_, fun _ => ?_⟩
  · have h1 := congrArg (fun f : CoinducedSpace (Equiv.Perm ℝ) ⊤ ℝ => f.1 1) h
    change evalInvZero.1 ((Equiv.swap (0 : ℝ) 1)⁻¹ * 1) = evalInvZero.1 1 at h1
    rw [Equiv.swap_inv, mul_one, hval] at h1
    change (1 : ℝ) = (1 : Equiv.Perm ℝ)⁻¹ (0 : ℝ) at h1
    rw [inv_one, Equiv.Perm.one_apply] at h1
    exact one_ne_zero h1
  · have hc : Continuous fun x : ℝ =>
        (⟨Equiv.swap (0 : ℝ) 1, Subgroup.mem_top _⟩ : (⊤ : Subgroup (Equiv.Perm ℝ))) • x :=
      continuous_const_smul _
    simp only [Subgroup.smul_def] at hc
    exact not_continuous_swap_smul (a := 0) (b := 1) one_ne_zero.symm hc

end CoinducedWidening
