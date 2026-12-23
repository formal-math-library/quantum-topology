import Canon.Lemmas.Bordism.Higher.BoxImage
import Canon.Lemmas.Bordism.Higher.IntGap
import Canon.Lemmas.HigherCat.CellBoundary
import Canon.TangleGeneral.Generation.Proofs.Slots

/-!
# The slot of a point between intervals

A point of `ℝ^N` which lies outside the intervals of a multi-index in every direction determines,
by its sides of the intervals, a map into the cell with one interval in each direction.  The map is
off the boundary when the point lies in the box, it commutes with selecting intervals, and it does
not change while the point moves continuously outside the intervals.

## Main definitions

* `TangleGeneral.Generation.IsBetween`, `side`: the sides of a number.
* `TangleGeneral.Generation.slotAt`: the slot of a point.

## Main results

* `TangleGeneral.Generation.mem_boxFamily_reindex_iff`: the boxes which contain the point.
* `TangleGeneral.Generation.slotAt_eq_of_continuous`: slots do not change in continuous families.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord

noncomputable section

namespace TangleGeneral.Generation

/-! ### Sides of a number relative to ordered intervals -/

section Side

variable {K K' l : ℕ} (I : IntSimplex K l) (s : ExtSimplex l) (t : ℝ)

/-- A number outside all the intervals at a parameter. -/
def IsBetween : Prop :=
  ∀ j, ¬ (I.a j s ≤ t ∧ t ≤ I.b j s)

open Classical in
/-- The sides of the intervals: those below a number go to the start, the others to the end. -/
def side : Fin (K + 1) →o Fin 2 where
  toFun j := if I.b j s < t then 0 else 1
  monotone' i j hij := by
    by_cases hj : I.b j s < t
    · simp [hj, (I.b_mono i j hij s).trans_lt hj]
    · simp only [hj, if_false]
      split_ifs <;> decide

variable {I s t}

/-- An interval is on the first side exactly when it starts below the number. -/
theorem side_eq_zero_iff (h : IsBetween I s t) (j : Fin (K + 1)) :
    side I s t j = 0 ↔ I.a j s < t := by
  change (if I.b j s < t then (0 : Fin 2) else 1) = 0 ↔ _
  refine ⟨fun hj ↦ ?_, fun hj ↦ if_pos ?_⟩
  · split_ifs at hj with hb
    · exact (I.lt j s).trans hb
    · exact absurd hj (by decide)
  · exact not_le.1 fun hb ↦ h j ⟨hj.le, hb⟩

/-- An interval is on the last side exactly when it ends above the number. -/
theorem side_eq_one_iff (h : IsBetween I s t) (j : Fin (K + 1)) :
    side I s t j = 1 ↔ t < I.b j s := by
  change (if I.b j s < t then (0 : Fin 2) else 1) = 1 ↔ _
  refine ⟨fun hj ↦ ?_, fun hj ↦ if_neg hj.not_gt⟩
  split_ifs at hj with hb
  · exact absurd hj (by decide)
  · refine (not_lt.1 hb).lt_of_ne fun e ↦ h j ⟨e ▸ (I.lt j s).le, e.le⟩

/-- The sides of a number moving outside the intervals do not change. -/
theorem side_eq_of_continuous {t : ExtSimplex l → ℝ} (ht : Continuous t)
    (h : ∀ s, IsBetween I s (t s)) (s s' : ExtSimplex l) : side I s (t s) = side I s' (t s') := by
  refine OrderHom.ext _ _ (funext fun j ↦ ?_)
  have hU : IsClopen {s | I.b j s < t s} := by
    refine ⟨⟨?_⟩, isOpen_lt (IntSimplex.continuous_b I j) ht⟩
    rw [show {s | I.b j s < t s}ᶜ = {s | t s < I.a j s} from Set.ext fun s ↦
      ⟨fun hs ↦ not_le.1 fun ha ↦ h s j ⟨ha, not_lt.1 hs⟩,
        fun hs ↦ ((hs.trans (I.lt j s)).not_gt)⟩]
    exact isOpen_lt ht (IntSimplex.continuous_a I j)
  have := ExtSimplex.preconnectedSpace l
  rcases isClopen_iff.1 hU with h' | h'
  · have key : ∀ s, ¬ I.b j s < t s := fun s ↦ Set.eq_empty_iff_forall_notMem.1 h' s
    exact (if_neg (key s)).trans (if_neg (key s')).symm
  · have key : ∀ s, I.b j s < t s := fun s ↦ Set.eq_univ_iff_forall.1 h' s
    exact (if_pos (key s)).trans (if_pos (key s')).symm

end Side

/-! ### Slots -/

variable {N : ℕ}

/-- The edges of the cell have two vertices. -/
theorem two_eq_len (i : Fin N) : 2 = (HigherCat.cellIndex N N i).len + 1 := by
  simp [HigherCat.cellIndex, i.isLt]

variable {K K' : (Fin N → SimplexCategory)ᵒᵖ} {l : ℕ}

/-- The slot of a point: in each direction, its sides of the intervals. -/
def slotAt (I : ∀ i, IntSimplex (K.unop i).len l) (s : ExtSimplex l) (y : Fin N → ℝ) :
    K.unop ⟶ HigherCat.cellIndex N N := fun i ↦
  SimplexCategory.Hom.mk
    ((Fin.castOrderIso (two_eq_len i) : Fin 2 →o _).comp (side (I i) s (y i)))

variable {I : ∀ i, IntSimplex (K.unop i).len l} {s : ExtSimplex l} {y : Fin N → ℝ}

/-- The slot in selected intervals is the selection followed by the slot. -/
theorem slotAt_reindex (g : K ⟶ K') :
    slotAt (fun i ↦ (I i).reindex (g.unop i).toOrderHom) s y = g.unop ≫ slotAt I s y :=
  rfl

/-- A point between intervals lies in the box of selected ones exactly when its slot there is off
the boundary. -/
theorem mem_boxFamily_reindex_iff (h : ∀ i, IsBetween (I i) s (y i)) (g : K ⟶ K') :
    (y, s) ∈ boxFamily (fun i ↦ (I i).reindex (g.unop i).toOrderHom) ↔
      ¬ IsOnBoundary _ (g.unop ≫ slotAt I s y) := by
  rw [IsOnBoundary, HigherCat.mem_representableBoundaryPresheaf_iff, not_exists]
  refine forall_congr' fun i ↦ Iff.trans ?_ not_not.symm
  set φ : Fin ((K'.unop i).len + 1) →o Fin 2 := (side (I i) s (y i)).comp (g.unop i).toOrderHom
    with hφ
  have hsurj : Function.Surjective φ ↔
      Function.Surjective ((g.unop ≫ slotAt I s y) i).toOrderHom :=
    (Function.Surjective.of_comp_iff' (Fin.castOrderIso (two_eq_len i)).bijective φ).symm
  refine Iff.trans ?_ hsurj
  change (I i).a ((g.unop i).toOrderHom 0) s < y i ∧
    y i < (I i).b ((g.unop i).toOrderHom (Fin.last _)) s ↔ _
  rw [← side_eq_zero_iff (h i), ← side_eq_one_iff (h i)]
  refine ⟨fun hg j ↦ ?_, fun hs ↦ ⟨?_, ?_⟩⟩
  · rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with rfl | rfl
    exacts [⟨0, hg.1⟩, ⟨Fin.last _, hg.2⟩]
  · obtain ⟨x, hx⟩ := hs 0
    exact le_antisymm ((φ.monotone (Fin.zero_le x)).trans hx.le) (Fin.zero_le _)
  · obtain ⟨x, hx⟩ := hs 1
    exact le_antisymm (Fin.le_last (n := 1) _) (hx.ge.trans (φ.monotone (Fin.le_last x)))

/-- The slot of a point of the box between the intervals is off the boundary. -/
theorem slotAt_not_isOnBoundary (h : ∀ i, IsBetween (I i) s (y i)) (hy : (y, s) ∈ boxFamily I) :
    ¬ IsOnBoundary _ (slotAt I s y) :=
  Category.id_comp (slotAt I s y) ▸ (mem_boxFamily_reindex_iff h (𝟙 K)).1 hy

/-- In the cell itself the slot is the identity. -/
theorem slotAt_cell {I : ∀ i, IntSimplex (HigherCat.cellIndex N N i).len l}
    (h : ∀ i, IsBetween (I i) s (y i)) (hy : (y, s) ∈ boxFamily I) :
    slotAt (K := op (HigherCat.cellIndex N N)) I s y = 𝟙 _ := by
  funext i
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j ↦ Fin.ext ?_))
  change (side (I i) s (y i) j : ℕ) = j
  have hj := j.isLt
  rcases Nat.eq_zero_or_pos (j : ℕ) with h0 | h0
  · rw [show j = 0 from Fin.ext h0, (side_eq_zero_iff (h i) _).2 (hy i).1]
    rfl
  · have hl := two_eq_len i
    have hj' : j = Fin.last _ := Fin.ext
      (show (j : ℕ) = (HigherCat.cellIndex N N i).len by
      have : (j : ℕ) < (HigherCat.cellIndex N N i).len + 1 := j.isLt
      omega)
    rw [hj', (side_eq_one_iff (h i) _).2 (hy i).2]
    change 1 = (HigherCat.cellIndex N N i).len
    omega

/-- Along a continuously moving point between the intervals the slot does not change. -/
theorem slotAt_eq_of_continuous {c : ExtSimplex l → Fin N → ℝ} (hc : Continuous c)
    (h : ∀ s i, IsBetween (I i) s (c s i)) (s s' : ExtSimplex l) :
    slotAt I s (c s) = slotAt I s' (c s') :=
  funext fun i ↦ congrArg (fun f : _ →o Fin 2 ↦ SimplexCategory.Hom.mk
      ((Fin.castOrderIso (two_eq_len i) :
        Fin 2 →o Fin ((HigherCat.cellIndex N N i).len + 1)).comp f))
    (side_eq_of_continuous (t := fun s ↦ c s i) ((continuous_apply i).comp hc) (fun s ↦ h s i) s s')

end TangleGeneral.Generation
