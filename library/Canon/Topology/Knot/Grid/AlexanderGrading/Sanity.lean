import Canon.Topology.Knot.Grid.AlexanderGrading
import Canon.Grid.Grading
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith

namespace GridDiagram.AlexanderGrading.Sanity

/-- `(0 1 2 3 4; 2 3 4 0 1)`. -/
def trefoil5 : GridDiagram 5 :=
  ⟨⟨![0, 1, 2, 3, 4], ![0, 1, 2, 3, 4], by decide, by decide⟩,
    ⟨![2, 3, 4, 0, 1], ![3, 4, 0, 1, 2], by decide, by decide⟩, by decide⟩

/-- `(0 1; 1 0)`. -/
def unknot2 : GridDiagram 2 :=
  ⟨⟨![0, 1], ![0, 1], by decide, by decide⟩, ⟨![1, 0], ![1, 0], by decide, by decide⟩, by decide⟩

/-- `(0 2 1; 1 0 2)`. -/
def unknot3 : GridDiagram 3 :=
  ⟨⟨![0, 2, 1], ![0, 2, 1], by decide, by decide⟩,
    ⟨![1, 0, 2], ![1, 0, 2], by decide, by decide⟩, by decide⟩

/-- `(0 1 2 3; 2 3 0 1)`, two components: the columns `{0, 2}` and `{1, 3}`. -/
def link4 : GridDiagram 4 :=
  ⟨⟨![0, 1, 2, 3], ![0, 1, 2, 3], by decide, by decide⟩,
    ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩, by decide⟩

/-- `(0 1 3 4 2; 1 0 4 2 3)`, two components with different numbers of columns: `{0, 1}` (two)
and `{2, 3, 4}` (three), in a grid of number `5`. -/
abbrev link5 : GridDiagram 5 :=
  ⟨⟨![0, 1, 3, 4, 2], ![0, 1, 4, 2, 3], by intro i; fin_cases i <;> rfl,
      by intro i; fin_cases i <;> rfl⟩,
    ⟨![1, 0, 4, 2, 3], ![1, 0, 3, 4, 2], by intro i; fin_cases i <;> rfl,
      by intro i; fin_cases i <;> rfl⟩,
    by intro i; fin_cases i <;> simp⟩

/-- `(1 2 0; 2 0 1)`: `O` and `X` are both `3`-cycles, so neither is an involution (on the other
diagrams here `O` is one, and reading `O` or `X` backwards goes unseen). Reducible, with no
`decide` in its body, as `link5`. -/
abbrev cycle3 : GridDiagram 3 :=
  ⟨⟨![1, 2, 0], ![2, 0, 1], by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ⟨![2, 0, 1], ![1, 2, 0], by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    by intro i; fin_cases i <;> simp⟩

/-- The state `c ↦ v c` of grid number `n`, for an injective `v` (test helper). -/
noncomputable def st {n : ℕ} (v : Fin n → Fin n) (hv : Function.Injective v := by decide) :
    Equiv.Perm (Fin n) :=
  Equiv.ofBijective v (Finite.injective_iff_bijective.mp hv)

/-- The `X` of column `0` of `unknot2` stands at the centre `(1/2, 3/2)` of its square, not at its
lower left corner `(0, 1)`. -/
theorem xPoint_unknot2 : unknot2.xPoint 0 = (1 / 2, 3 / 2) ∧ unknot2.xPoint 1 = (3 / 2, 1 / 2) := by
  decide +kernel

/-- The `O` of column `1` of `unknot3` stands at the centre `(3/2, 5/2)` of its square. -/
theorem oPoint_unknot3 : unknot3.oPoint 1 = (3 / 2, 5 / 2) := by
  decide +kernel

/-- `oPoint` places the `O`'s one column at a time, as `Grid.oPoints` does. -/
theorem oPoints_eq_image {n : ℕ} (G : GridDiagram n) :
    Grid.oPoints G = Finset.univ.image G.oPoint :=
  rfl

/-- The `X`'s of columns `0` and `1` of `cycle3` stand at `(1/2, 5/2)` and `(3/2, 1/2)`: the `X` of
column `i` is in row `X i`, not in row `X⁻¹ i` (the two differ, `X` being a `3`-cycle). -/
theorem xPoint_cycle3 : cycle3.xPoint 0 = (1 / 2, 5 / 2) ∧ cycle3.xPoint 1 = (3 / 2, 1 / 2) := by
  decide +kernel

/-- The `O`'s of columns `0` and `1` of `cycle3` stand at `(1/2, 3/2)` and `(3/2, 5/2)`: the `O` of
column `i` is in row `O i`, not in row `O⁻¹ i` (the two differ, `O` being a `3`-cycle). -/
theorem oPoint_cycle3 : cycle3.oPoint 0 = (1 / 2, 3 / 2) ∧ cycle3.oPoint 1 = (3 / 2, 5 / 2) := by
  decide +kernel

/-- The top state of `trefoil5` has Alexander grading `1`. -/
theorem alexanderGrading_trefoil5_top :
    trefoil5.alexanderGrading (st ![2, 3, 4, 0, 1]) ⟨trefoil5.componentOf 0, 0, rfl⟩ = 1 := by
  decide +kernel

/-- No state of `trefoil5` has Alexander grading above `1`. -/
theorem alexanderGrading_trefoil5_le :
    ∀ x, trefoil5.alexanderGrading x ⟨trefoil5.componentOf 0, 0, rfl⟩ ≤ 1 := by
  decide +kernel

/-- The state at the lower left corners of the `O`'s of `trefoil5` has grading `−5`. -/
theorem alexanderGrading_trefoil5_one :
    trefoil5.alexanderGrading (st ![0, 1, 2, 3, 4]) ⟨trefoil5.componentOf 0, 0, rfl⟩ = -5 := by
  decide +kernel

/-- The unknot `2 × 2`, the state at the lower left corners of the `O`'s, has grading `−1`. -/
theorem alexanderGrading_unknot2_one :
    unknot2.alexanderGrading (st ![0, 1]) ⟨unknot2.componentOf 0, 0, rfl⟩ = -1 := by
  decide +kernel

/-- The other state of the unknot `2 × 2` has grading `0`. -/
theorem alexanderGrading_unknot2_swap :
    unknot2.alexanderGrading (st ![1, 0]) ⟨unknot2.componentOf 0, 0, rfl⟩ = 0 := by
  decide +kernel

/-- On `unknot3`, where `I(O, X) ≠ I(X, O)`, the state `(0, 1, 2)` has grading `−1`. -/
theorem alexanderGrading_unknot3_one :
    unknot3.alexanderGrading (st ![0, 1, 2]) ⟨unknot3.componentOf 0, 0, rfl⟩ = -1 := by
  decide +kernel

/-- T7: the state `(2, 3, 0, 1)` of `link4` has grading `1/2` at both components. -/
theorem alexanderGrading_link4_top :
    link4.alexanderGrading (st ![2, 3, 0, 1]) ⟨link4.componentOf 0, 0, rfl⟩ = 1 / 2 ∧
      link4.alexanderGrading (st ![2, 3, 0, 1]) ⟨link4.componentOf 1, 1, rfl⟩ = 1 / 2 := by
  decide +kernel

/-- The state `(1, 0, 3, 2)` of `link4` has gradings `1/2` and `−3/2`. -/
theorem alexanderGrading_link4_swaps :
    link4.alexanderGrading (st ![1, 0, 3, 2]) ⟨link4.componentOf 0, 0, rfl⟩ = 1 / 2 ∧
      link4.alexanderGrading (st ![1, 0, 3, 2]) ⟨link4.componentOf 1, 1, rfl⟩ = -3 / 2 := by
  decide +kernel

/-- For links the gradings may be half-integral: a value on `link4` that is no integer. -/
theorem alexanderGrading_link4_not_int :
    ¬ ∃ m : ℤ, link4.alexanderGrading (st ![2, 3, 0, 1]) ⟨link4.componentOf 0, 0, rfl⟩ = (m : ℚ) := by
  rintro ⟨m, hm⟩
  rw [alexanderGrading_link4_top.1] at hm
  have h : ((1 : ℤ) : ℚ) = ((2 * m : ℤ) : ℚ) := by
    push_cast
    linarith
  have h' : (1 : ℤ) = 2 * m := by exact_mod_cast h
  omega

/-- every value of the Alexander grading on `link4` is an odd multiple of `1/2`. -/
theorem alexanderGrading_link4_half_odd :
    ∀ x k, ∃ m : ℤ, 2 * link4.alexanderGrading x k = 2 * (m : ℚ) + 1 := by
  have h : ∀ (c : Fin 4) (x : Equiv.Perm (Fin 4)),
      2 * link4.alexanderGrading x ⟨link4.componentOf c, c, rfl⟩ =
        2 * ((⌊link4.alexanderGrading x ⟨link4.componentOf c, c, rfl⟩⌋ : ℤ) : ℚ) + 1 := by
    decide +kernel
  rintro x ⟨k, c, rfl⟩
  exact ⟨_, h c x⟩

/-- On `link5`, whose components have `2` and `3` columns in a grid of number `5`, the state
`X` (each point `(i, X i)`) has grading `0` at both components. -/
theorem alexanderGrading_link5_X :
    link5.alexanderGrading link5.X ⟨link5.componentOf 0, 0, rfl⟩ = 0 ∧
      link5.alexanderGrading link5.X ⟨link5.componentOf 2, 2, rfl⟩ = 0 := by
  decide +kernel

/-- on `link5`, the state `O` (each point `(i, O i)`) has gradings `−1` and `−2`: the shifts
`(n_k − 1)/2` of the two components are `1/2` and `1`. -/
theorem alexanderGrading_link5_O :
    link5.alexanderGrading link5.O ⟨link5.componentOf 0, 0, rfl⟩ = -1 ∧
      link5.alexanderGrading link5.O ⟨link5.componentOf 2, 2, rfl⟩ = -2 := by
  decide +kernel

/-- `(0 2 1 3; 2 0 3 1)`, two components: the columns `{0, 1}` and `{2, 3}`, with their `X`'s in the
rows `{0, 2}` and `{1, 3}`, so that the `X`'s of a component do not lie in the rows that carry the
numbers of its columns. Reducible, as `link5`. -/
abbrev split4 : GridDiagram 4 :=
  ⟨⟨![0, 2, 1, 3], ![0, 2, 1, 3], by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ⟨![2, 0, 3, 1], ![1, 3, 0, 2], by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    by intro i; fin_cases i <;> simp⟩

/-- On `split4` the state `(3, 0, 1, 2)` has gradings `0` and `−1`. Here `X_k` is the set of
the `X`'s in the columns of the component `k`; the `X`'s in the rows with the numbers of those
columns would give `1` and `−2`. -/
theorem alexanderGrading_split4_cycle :
    split4.alexanderGrading (st ![3, 0, 1, 2]) ⟨split4.componentOf 0, 0, rfl⟩ = 0 ∧
      split4.alexanderGrading (st ![3, 0, 1, 2]) ⟨split4.componentOf 2, 2, rfl⟩ = -1 := by
  decide +kernel

/-- On `cycle3` the `X`'s of the columns `0` and `1` stand at `(1/2, 5/2)` and `(3/2, 1/2)`,
the `O`'s at `(1/2, 3/2)` and `(3/2, 5/2)` — the centres of their squares, column by column — and
with them there the states `X`, `O` and `(0, 1, 2)` have gradings `0`, `−2` and `−1`. -/
theorem alexanderGrading_cycle3_placing :
    cycle3.xPoint 0 = (1 / 2, 5 / 2) ∧ cycle3.xPoint 1 = (3 / 2, 1 / 2) ∧
      cycle3.oPoint 0 = (1 / 2, 3 / 2) ∧ cycle3.oPoint 1 = (3 / 2, 5 / 2) ∧
      cycle3.alexanderGrading cycle3.X ⟨cycle3.componentOf 0, 0, rfl⟩ = 0 ∧
      cycle3.alexanderGrading cycle3.O ⟨cycle3.componentOf 0, 0, rfl⟩ = -2 ∧
      cycle3.alexanderGrading (st ![0, 1, 2]) ⟨cycle3.componentOf 0, 0, rfl⟩ = -1 := by
  decide +kernel

/-! ### The Alexander function of `Canon.Grid.Grading` -/

section NewLibrary

variable {n : ℕ}

/-- A point with doubled natural coordinates, as a point of the rational plane: both coordinates
are halved (test helper). -/
def halve (p : ℕ × ℕ) : ℚ × ℚ := ((p.1 : ℚ) / 2, (p.2 : ℚ) / 2)

/-- Halving the coordinates loses nothing. -/
theorem halve_injective : Function.Injective halve := by
  intro p q h
  simp only [halve, Prod.mk.injEq] at h
  have h1 : (p.1 : ℚ) = q.1 := by linarith [h.1]
  have h2 : (p.2 : ℚ) = q.2 := by linarith [h.2]
  exact Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2)

/-- The count `I(A, B)` does not see the doubling of the coordinates: on the halved points it is
the count `Grid.pairCount` of the doubled ones. -/
theorem countI_image_halve (A B : Finset (ℕ × ℕ)) :
    Grid.countI (A.image halve) (B.image halve) = Grid.pairCount A B := by
  unfold Grid.countI Grid.pairCount
  refine (Finset.card_bij (fun p _ => (halve p.1, halve p.2)) ?_ ?_ ?_).symm
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image]
    refine ⟨⟨⟨_, hp.1.1, rfl⟩, ⟨_, hp.1.2, rfl⟩⟩, ?_, ?_⟩
    · have : (p.1.1 : ℚ) < p.2.1 := by exact_mod_cast hp.2.1
      simp only [halve]
      linarith
    · have : (p.1.2 : ℚ) < p.2.2 := by exact_mod_cast hp.2.2
      simp only [halve]
      linarith
  · intro p _ q _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (halve_injective h.1) (halve_injective h.2)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hq
    obtain ⟨⟨⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩⟩, h1, h2⟩ := hq
    refine ⟨(a, b), ?_, Prod.ext ha' hb'⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    rw [← ha', ← hb'] at h1 h2
    simp only [halve] at h1 h2
    refine ⟨⟨ha, hb⟩, ?_, ?_⟩
    · have : (a.1 : ℚ) < b.1 := by linarith
      exact_mod_cast this
    · have : (a.2 : ℚ) < b.2 := by linarith
      exact_mod_cast this

/-- The symmetrised count `J(A, B)` on the halved points is half of `Grid.symPairCount`. -/
theorem countJ_image_halve (A B : Finset (ℕ × ℕ)) :
    Grid.countJ (A.image halve) (B.image halve) = (Grid.symPairCount A B : ℚ) / 2 := by
  rw [Grid.countJ, countI_image_halve, countI_image_halve, Grid.symPairCount]
  push_cast
  rfl

/-- The points of a state are the halved points of `Grid.statePointsB`. -/
theorem statePoints_eq_image_halve (x : Equiv.Perm (Fin n)) :
    Grid.statePoints x = (Grid.statePointsB x).image halve := by
  rw [Grid.statePoints, Grid.statePointsB, Finset.image_image]
  refine Finset.image_congr fun i _ => ?_
  simp [halve]

/-- The decorations of the columns `s`, placed at the centres of their squares, are the halved
points of `Grid.markPoints`. -/
theorem image_markPoint_eq_image_halve (σ : Equiv.Perm (Fin n)) (s : Finset (Fin n)) :
    s.image (fun i : Fin n => (((i : ℕ) : ℚ) + 1 / 2, ((σ i : ℕ) : ℚ) + 1 / 2)) =
      (Grid.markPoints σ s).image halve := by
  rw [Grid.markPoints, Finset.image_image]
  refine Finset.image_congr fun i _ => ?_
  simp only [halve, Function.comp_apply, Prod.mk.injEq]
  constructor <;> · push_cast; ring

/-- The two parts of the library agree on the Alexander grading: for the grid diagram with the same `O`s and
`X`s, the grading of a state at the component through the column `i` is the value of
`Grid.Diagram.alexander` at the component of the column `i`. -/
theorem alexanderGrading_eq_alexander (G : GridDiagram n) (x : Equiv.Perm (Fin n)) (i : Fin n) :
    G.alexanderGrading x ⟨G.componentOf i, i, rfl⟩ =
      (⟨G.O, G.X, G.ne⟩ : Grid.Diagram n).alexander x
        ((⟨G.O, G.X, G.ne⟩ : Grid.Diagram n).comp i) := by
  have hC : (Finset.univ.filter fun c => G.componentOf c = G.componentOf i) =
      (⟨G.O, G.X, G.ne⟩ : Grid.Diagram n).columns ((⟨G.O, G.X, G.ne⟩ : Grid.Diagram n).comp i) :=
    Finset.filter_congr fun c _ => Iff.rfl
  have hX : ∀ s : Finset (Fin n), s.image G.xPoint = (Grid.markPoints G.X s).image halve :=
    fun s => image_markPoint_eq_image_halve G.X s
  have hO : ∀ s : Finset (Fin n), s.image G.oPoint = (Grid.markPoints G.O s).image halve :=
    fun s => image_markPoint_eq_image_halve G.O s
  have hOs : Grid.oPoints G = (Grid.markPoints G.O Finset.univ).image halve :=
    image_markPoint_eq_image_halve G.O Finset.univ
  simp only [GridDiagram.alexanderGrading, Grid.Diagram.alexander, Grid.Diagram.numO]
  rw [hC, hX, hO, hX, hOs, statePoints_eq_image_halve]
  simp only [countJ_image_halve]
  rw [Rat.mkRat_eq_div]
  push_cast
  ring

end NewLibrary

end GridDiagram.AlexanderGrading.Sanity
