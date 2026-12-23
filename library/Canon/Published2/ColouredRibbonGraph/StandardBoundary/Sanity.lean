/-
Tests for standard boundaries of coloured ribbon graphs.
-/
import Canon.Published2.ColouredRibbonGraph.StandardBoundary
import Canon.Lemmas.Links2.RibbonSlices.Rows

/-!
# Tests for standard boundaries

* The points of the boundary, explicitly; the boundary of one entry and of the empty sequence.
* A horizontal plane cuts the vertical ribbons over the standard boundary of `η` in the row `η`, so
  the boundary determines the sequence.
* The standard boundary is the object that the sequence gives in the category of coloured ribbon
  graphs between sequences.
-/

namespace Published2.ColouredRibbonGraph.StandardBoundarySanity

open CategoryTheory MonoidalCategory RibbonGraphB Set

universe w v u

/-- Value. The entry `i` of a sequence of `n` entries stands at `(1 / 2, (2 i + 1) / (2 n))`, where
entries are counted from `0`, with the framing vector `(1, 0)`. -/
theorem mem_pts_iff {C : Type u} (η : List (C × Bool)) (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) :
    a ∈ (standardBoundary η).pts ↔ ∃ i : Fin η.length,
      a = ((1 / 2, (2 * (i : ℕ) + 1 : ℝ) / (2 * η.length)), (1, 0), η[i].1, η[i].2) :=
  ⟨fun ⟨i, hi⟩ => ⟨i, hi.symm⟩, fun ⟨i, hi⟩ => ⟨i, hi.symm⟩⟩

/-- Example. The boundary of one entry is one point, in the centre of the square. -/
theorem pts_singleton {C : Type u} (V : C) (ε : Bool) :
    (standardBoundary [(V, ε)]).pts = {((1 / 2, 1 / 2), (1, 0), V, ε)} := by
  ext a
  rw [mem_pts_iff]
  constructor
  · rintro ⟨i, rfl⟩
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    simp
  · rintro rfl
    exact ⟨(0 : Fin 1), by simp⟩

/-- Example. The boundary of the empty sequence has no point. -/
theorem standardBoundary_nil {C : Type u} :
    (standardBoundary ([] : List (C × Bool))).pts = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨i, _⟩ => i.elim0

/-- Example. Of two entries the first stands on the left. -/
theorem pts_pair {C : Type u} (x y : C × Bool) :
    (standardBoundary [x, y]).pts =
      {((1 / 2, 1 / 4), (1, 0), x.1, x.2), ((1 / 2, 3 / 4), (1, 0), y.1, y.2)} := by
  ext a
  rw [mem_pts_iff]
  constructor
  · rintro ⟨i, rfl⟩
    revert i
    show ∀ i : Fin 2, _
    intro i
    fin_cases i
    · left; norm_num
    · right; norm_num
  · rintro (rfl | rfl)
    · exact ⟨(0 : Fin 2), by norm_num⟩
    · exact ⟨(1 : Fin 2), by norm_num⟩

/-- Test. Every horizontal plane of height between `0` and `1` cuts the vertical ribbons over the
standard boundary of `η` in the row `η`. -/
theorem isRowAt_cylinder {C : Type u} [Category.{v} C] (η : List (C × Bool)) {h : ℝ}
    (hh : h ∈ Icc (0 : ℝ) 1) :
    Published2.RibbonSlices.IsRowAt (standardBoundary η).cylinder h η := by
  refine Published2.RibbonSlices.isRowAt_iff_exists.2 ⟨⟨?_, fun κ hκ => hκ.elim⟩,
    List.ofFn fun i : Fin η.length => ((1 / 2, (2 * (i : ℕ) + 1 : ℝ) / (2 * η.length)), η.get i),
    ?_, ?_, fun p X ε => ?_⟩
  · rintro z ⟨a, -, t, -, x, hx, y, -, w, rfl⟩ -
    exact mul_ne_zero hx.ne' (by cases a.2.2.2 <;> simp [outward])
  · rw [List.map_ofFn]
    exact List.ofFn_get η
  · rw [List.pairwise_ofFn]
    intro i j hij
    have hn : (0 : ℝ) < 2 * η.length := by
      have := i.pos
      positivity
    have hlt : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := by exact_mod_cast hij
    exact (div_lt_div_iff_of_pos_right hn).2 (by linarith)
  · rw [List.mem_ofFn]
    constructor
    · rintro ⟨i, hi⟩
      have h1 : p = (1 / 2, (2 * (i : ℕ) + 1 : ℝ) / (2 * η.length)) := (congrArg Prod.fst hi).symm
      have h2 : η.get i = (X, ε) := congrArg Prod.snd hi
      refine ⟨(0, 0, outward ε), (1, 0, 0), ⟨_, ⟨i, rfl⟩, h, hh, 1, one_pos, 1, one_pos, 0, ?_⟩, ?_⟩
      · simp [RibCat.rowPt, h1, h2, -List.get_eq_getElem]
      · cases ε <;> simp [outward]
    · rintro ⟨τ, n, ⟨a, ⟨i, rfl⟩, t, -, x, hx, y, -, w, hz⟩, hτ⟩
      simp only [Prod.mk.injEq] at hz
      obtain ⟨⟨h1, h2, -⟩, rfl, -, h3⟩ := hz
      refine ⟨i, Prod.ext (Prod.ext h1.symm h2.symm) (Prod.ext h3.symm ?_)⟩
      have h4 : 0 < outward ε * (x * outward (η.get i).2) := hτ
      show (η.get i).2 = ε
      cases ε <;> cases hε : (η.get i).2 <;> simp_all [outward] <;> linarith

/-- Test. The standard boundary determines the sequence: the order of its entries, their colours
and their signs. -/
theorem standardBoundary_injective {C : Type u} [Category.{v} C] :
    Function.Injective (standardBoundary : List (C × Bool) → Boundary C) := fun η η' h =>
  (isRowAt_cylinder η ⟨zero_le_one, le_rfl⟩).unique (by
    rw [h]
    exact isRowAt_cylinder η' ⟨zero_le_one, le_rfl⟩)

/-- Test. In the category of coloured ribbon graphs between sequences, the morphisms from `η` to
`η'` are the linear combinations of classes of diagrams from the standard boundary of `η` to that
of `η'`. -/
theorem rowObj_eq (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] (η : List (C × Bool)) :
    RibCat.rowObj k η = standardBoundary η :=
  rfl

end Published2.ColouredRibbonGraph.StandardBoundarySanity
