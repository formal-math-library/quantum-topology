import Canon.RepresentationTheory.Hecke.Constructible.TypeB

namespace Finset.Sanity

open Equiv Finset

/-- If `M = r`, the identity is the unique `r`-admissible involution of `Z`.
Catalogue: rt-def-r-admissible-involution-totally-ordered-finite-set. -/
theorem admissibleInvolutions_of_card_eq {α : Type*} [LinearOrder α] (Z : Finset α) (r : ℕ)
    (hZ : Z.card = r) : Z.admissibleInvolutions r = {1} := by
  have key : ∀ {Y : Finset α} {ι : Perm α}, Y.IsAdmissibleInvolution r ι → r ≤ Y.card := by
    intro Y ι h
    induction h with
    | base hY => exact hY.ge
    | step hz hz' hlt _ _ _ _ ih =>
      have h1 := Finset.card_erase_of_mem hz
      have h2 := Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hlt.ne', hz'⟩)
      omega
  ext ι
  rw [mem_admissibleInvolutions, Set.mem_singleton_iff]
  constructor
  · intro h
    cases h with
    | base _ => rfl
    | @step _ _ z z' hz hz' hlt _ _ _ h' =>
      have h0 := key h'
      have h1 := Finset.card_erase_of_mem hz
      have hm : z' ∈ Z.erase z := Finset.mem_erase.2 ⟨hlt.ne', hz'⟩
      have h2 := Finset.card_erase_of_mem hm
      have h3 : 0 < (Z.erase z).card := Finset.card_pos.2 ⟨z', hm⟩
      omega
  · rintro rfl
    exact .base hZ

/-- Non-instance: the transposition `(0 2)` of `{0, 1, 2}` (one fixed point) is not
`1`-admissible, because `0` and `2` are not consecutive.
Catalogue: rt-def-r-admissible-involution-totally-ordered-finite-set. -/
theorem not_isAdmissibleInvolution_swap_zero_two :
    ¬ ({0, 1, 2} : Finset ℕ).IsAdmissibleInvolution 1 (swap 0 2) := by
  intro h
  generalize hZ : ({0, 1, 2} : Finset ℕ) = Z at h
  generalize hσ : swap (0 : ℕ) 2 = σ at h
  cases h with
  | base hc => subst hZ; exact absurd hc (by decide)
  | @step _ _ z z' hz hz' hlt hcons hιz _ _ =>
    subst hZ hσ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz hz'
    rcases hz with rfl | rfl | rfl <;> rcases hz' with rfl | rfl | rfl
    all_goals first
      | omega
      | exact hcons 1 (by decide) ⟨by omega, by omega⟩
      | simp [Equiv.swap_apply_def] at hιz

/-- Instance: on `{0, 1, 2, 3}` the nested involution `(0 3)(1 2)` is `0`-admissible (remove
`{1, 2}`, then `{0, 3}`, which are consecutive in `{0, 3}`).
Catalogue: rt-def-r-admissible-involution-totally-ordered-finite-set. -/
theorem isAdmissibleInvolution_nested :
    ({0, 1, 2, 3} : Finset ℕ).IsAdmissibleInvolution 0 (swap 0 3 * swap 1 2) := by
  refine .step (z := 1) (z' := 2) (by decide) (by decide) (by decide) (by decide)
    (by simp [Equiv.swap_apply_def]) (by simp [Equiv.swap_apply_def]) ?_
  rw [show (({0, 1, 2, 3} : Finset ℕ).erase 1).erase 2 = {0, 3} by decide, mul_assoc,
    swap_mul_self, mul_one]
  refine .step (z := 0) (z' := 3) (by decide) (by decide) (by decide) (by decide)
    (by simp) (by simp) ?_
  rw [show (({0, 3} : Finset ℕ).erase 0).erase 3 = ∅ by decide, swap_mul_self]
  exact .base rfl

/-- `Z^r` for `Z = {0, 1, 2}`: empty for `r = 0` (wrong parity), the singletons for `r = 1`.
Catalogue: rt-def-r-admissible-involution-totally-ordered-finite-set. -/
theorem corankSubsets_example :
    ({0, 1, 2} : Finset ℕ).corankSubsets 0 = ∅ ∧
      ({0, 1, 2} : Finset ℕ).corankSubsets 1 = {{0}, {1}, {2}} := by
  decide

/-- `S_ι` for `ι = (0 1)` on `{0, 1, 2}` is `{{0}, {1}}` (the fixed point `2` is never in `Y`).
Catalogue: rt-con-subset-s-iota-z-r-attached-r-admissible-involution. -/
theorem involutionSections_swap :
    ({0, 1, 2} : Finset ℕ).involutionSections (swap 0 1) = {{0}, {1}} := by
  decide

/-- `|S_ι| = 2^{p₀}` in the instance `Z = {0, 1, 2, 3}`, `ι = (0 1)(2 3)`, `p₀ = 2`.
Catalogue: rt-con-subset-s-iota-z-r-attached-r-admissible-involution. -/
theorem card_involutionSections_example :
    (({0, 1, 2, 3} : Finset ℕ).involutionSections (swap 0 1 * swap 2 3)).card = 2 ^ 2 := by
  decide

/-- In the graph on `{0, 1, 2}^1`, `{0}` and `{1}` are joined (through `(0 1) ∈ Inv_1`).
Catalogue: rt-con-graph-z-r-joining-subsets-sharing-admissible-involution. -/
theorem admissibleInvolutionGraph_adj :
    (({0, 1, 2} : Finset ℕ).admissibleInvolutionGraph 1).Adj ⟨{0}, by decide⟩
      ⟨{1}, by decide⟩ := by
  refine ⟨by decide, swap 0 1, ?_, by decide, by decide⟩
  rw [mem_admissibleInvolutions]
  refine .step (z := 0) (z' := 1) (by decide) (by decide) (by decide) (by decide)
    (by simp) (by simp) ?_
  rw [show (({0, 1, 2} : Finset ℕ).erase 0).erase 1 = {2} by decide, swap_mul_self]
  exact .base rfl

/-- Non-instance: in the graph on `{0, 1, 2}^1`, `{0}` and `{2}` are not joined (the only
involution with `{0}, {2} ∈ S_ι` is `(0 2)`, which is not admissible).
Catalogue: rt-con-graph-z-r-joining-subsets-sharing-admissible-involution. -/
theorem not_admissibleInvolutionGraph_adj :
    ¬ (({0, 1, 2} : Finset ℕ).admissibleInvolutionGraph 1).Adj ⟨{0}, by decide⟩
      ⟨{2}, by decide⟩ := by
  rintro ⟨-, ι, hι, h0, h2⟩
  rw [mem_admissibleInvolutions] at hι
  generalize hZ : ({0, 1, 2} : Finset ℕ) = Z at hι
  cases hι with
  | base hc => subst hZ; exact absurd hc (by decide)
  | @step _ _ z z' hz hz' hlt hcons hιz _ _ =>
    subst hZ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz hz'
    rcases hz with rfl | rfl | rfl <;> rcases hz' with rfl | rfl | rfl
    all_goals first
      | omega
      | exact hcons 1 (by decide) ⟨by omega, by omega⟩
      | skip
    · have := ((Finset.mem_filter.1 h2).2 0 (by decide)).2
      rw [hιz] at this
      simp at this
    · have := ((Finset.mem_filter.1 h0).2 1 (by decide)).2
      rw [hιz] at this
      simp at this

/-- Degenerate case `M = r`: for `Z = {0}`, `r = 1` the vertex set `Z^r` is `{∅}` and the graph
has no edge.
Catalogue: rt-con-graph-z-r-joining-subsets-sharing-admissible-involution. -/
theorem admissibleInvolutionGraph_card_eq :
    ({0} : Finset ℕ).corankSubsets 1 = {∅} ∧
      ∀ Y Y', ¬ (({0} : Finset ℕ).admissibleInvolutionGraph 1).Adj Y Y' := by
  have hS : ({0} : Finset ℕ).corankSubsets 1 = {∅} := by decide
  refine ⟨hS, fun Y Y' h ↦ h.1 (Subtype.ext ?_)⟩
  have hY : (Y : Finset ℕ) ∈ ({∅} : Finset (Finset ℕ)) := by rw [← hS]; exact Y.2
  have hY' : (Y' : Finset ℕ) ∈ ({∅} : Finset (Finset ℕ)) := by rw [← hS]; exact Y'.2
  rw [Finset.mem_singleton.1 hY, Finset.mem_singleton.1 hY']

end Finset.Sanity

namespace LusztigSymbol.Sanity

open Equiv LusztigSymbol

/-- For `Z̃ = {0, 1, 2}` (all singles) and `ι = (0 1)`: `c(Z̃, ι) = [(1, 2 / 0)] + [(0, 2 / 1)]`,
the symbols `Λ_{{0}}`, `Λ_{{1}}` with `Z - Y` on top and `Y` at the bottom.
Catalogue: rt-con-representation-c-attached-admissible-involution. -/
theorem constructibleOfInvolution_example {W : Type} [Group W]
    (simpleOf : LusztigSymbol → FDRep.Irr W) :
    constructibleOfInvolution simpleOf {0, 1, 2} (swap 0 1) =
      Finsupp.single (simpleOf ⟨{1, 2}, {0}⟩) 1 + Finsupp.single (simpleOf ⟨{0, 2}, {1}⟩) 1 := by
  have hS : (singles ({0, 1, 2} : Multiset ℕ)).involutionSections (swap 0 1) = {{0}, {1}} := by
    decide
  have h0 : ofSingles ({0, 1, 2} : Multiset ℕ) {0} = ⟨{1, 2}, {0}⟩ :=
    LusztigSymbol.ext (by decide) (by decide)
  have h1 : ofSingles ({0, 1, 2} : Multiset ℕ) {1} = ⟨{0, 2}, {1}⟩ :=
    LusztigSymbol.ext (by decide) (by decide)
  rw [constructibleOfInvolution, hS, Finset.sum_pair (by decide), h0, h1]

/-- Degenerate case: for `Z̃ = {0, 0}` (no singles) and `ι = 1`, `S_ι = {∅}` and `c(Z̃, ι)` is the
single class `[(0 / 0)]`.
Catalogue: rt-con-representation-c-attached-admissible-involution. -/
theorem constructibleOfInvolution_no_singles {W : Type} [Group W]
    (simpleOf : LusztigSymbol → FDRep.Irr W) :
    constructibleOfInvolution simpleOf {0, 0} 1 = Finsupp.single (simpleOf ⟨{0}, {0}⟩) 1 := by
  have hS : (singles ({0, 0} : Multiset ℕ)).involutionSections 1 = {∅} := by decide
  have h0 : ofSingles ({0, 0} : Multiset ℕ) ∅ = ⟨{0}, {0}⟩ :=
    LusztigSymbol.ext (by decide) (by decide)
  rw [constructibleOfInvolution, hS, Finset.sum_singleton, h0]

/-- The source's defining equation: `c(Z̃, ι) ⊕ c(Z̃, ι) = ⊕_{Y ∈ S_ι} [Λ_Y]|_{W'}`.
Catalogue: rt-con-representation-c-kernel-subgroup-setting. -/
theorem constructibleOfInvolutionKernel_add_self {W W' : Type} [Group W] [Group W']
    (φ : W' →* W) (simpleOf : LusztigSymbol → FDRep.Irr W) (Z : Multiset ℕ) (ι : Perm ℕ) :
    constructibleOfInvolutionKernel φ simpleOf Z ι + constructibleOfInvolutionKernel φ simpleOf Z ι
      = ∑ Y ∈ (singles Z).involutionSections ι,
          FDRep.classOf ((Action.res _ φ).obj (simpleOf (ofSingles Z Y)).rep) := by
  rw [constructibleOfInvolutionKernel, ← two_smul ℂ, smul_smul]
  norm_num

/-- For `Z̃ = {0, 1}` and `ι = (0 1)`: `c(Z̃, ι) = ½([(1 / 0)]|_{W'} + [(0 / 1)]|_{W'})`.
Catalogue: rt-con-representation-c-kernel-subgroup-setting. -/
theorem constructibleOfInvolutionKernel_example {W W' : Type} [Group W] [Group W']
    (φ : W' →* W) (simpleOf : LusztigSymbol → FDRep.Irr W) :
    constructibleOfInvolutionKernel φ simpleOf {0, 1} (swap 0 1) = (1 / 2 : ℂ) •
      (FDRep.classOf ((Action.res _ φ).obj (simpleOf ⟨{1}, {0}⟩).rep) +
        FDRep.classOf ((Action.res _ φ).obj (simpleOf ⟨{0}, {1}⟩).rep)) := by
  have hS : (singles ({0, 1} : Multiset ℕ)).involutionSections (swap 0 1) = {{0}, {1}} := by
    decide
  have h0 : ofSingles ({0, 1} : Multiset ℕ) {0} = ⟨{1}, {0}⟩ :=
    LusztigSymbol.ext (by decide) (by decide)
  have h1 : ofSingles ({0, 1} : Multiset ℕ) {1} = ⟨{0}, {1}⟩ :=
    LusztigSymbol.ext (by decide) (by decide)
  rw [constructibleOfInvolutionKernel, hS, Finset.sum_pair (by decide), h0, h1]

/-- Degenerate case `Z = ∅` (outside the realised case `Z ≠ ∅`): for `Z̃ = {0, 0}` and `ι = 1`,
`S_ι = {∅}` and the definition returns `½[(0 / 0)]|_{W'}`, half the restriction of `[Λ]` with
`Λ = Λ^tr`, not the source's pair `[ᴵΛ]`, `[ᴵᴵΛ]`.
Catalogue: rt-con-representation-c-kernel-subgroup-setting. -/
theorem constructibleOfInvolutionKernel_no_singles {W W' : Type} [Group W] [Group W']
    (φ : W' →* W) (simpleOf : LusztigSymbol → FDRep.Irr W) :
    constructibleOfInvolutionKernel φ simpleOf {0, 0} 1 = (1 / 2 : ℂ) •
      FDRep.classOf ((Action.res _ φ).obj (simpleOf ⟨{0}, {0}⟩).rep) := by
  have hS : (singles ({0, 0} : Multiset ℕ)).involutionSections 1 = {∅} := by decide
  have h0 : ofSingles ({0, 0} : Multiset ℕ) ∅ = ⟨{0}, {0}⟩ :=
    LusztigSymbol.ext (by decide) (by decide)
  rw [constructibleOfInvolutionKernel, hS, Finset.sum_singleton, h0]

end LusztigSymbol.Sanity
