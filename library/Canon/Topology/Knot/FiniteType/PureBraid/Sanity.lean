import Canon.Topology.Knot.FiniteType.PureBraid
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Tactic.Ring

/-!
# Tests of combed diagrams

Values on one, two and three strands, and products of chords told apart by their permutations.
-/

noncomputable section

namespace HorizontalChordAlgebra

open ChordDiagram
open ChordDiagram.HorizontalChordAlgebra (diagram)

theorem diagram_nil {n : ℕ} : diagram ℂ ([] : List (Chord n)) = 1 := rfl

theorem diagram_append {n : ℕ} (v w : List (Chord n)) :
    diagram ℂ (v ++ w) = diagram ℂ v * diagram ℂ w := by
  show ((v ++ w).map (HorizontalAlgebra.ι ℂ)).prod = _
  rw [List.map_append, List.prod_append]
  rfl

/-- `D_2 = t_{02}`, `D_1 = t_{01}` give the combed diagram with the chord `02` on top of `01`. -/
theorem combedDiagram_three :
    combedDiagram 3 (fun k => if h : (k : ℕ) = 0 then 1 else FreeMonoid.of ⟨0, by omega⟩) =
      diagram ℂ [Chord.mk 0 2 (by decide)] * diagram ℂ [Chord.mk 0 1 (by decide)] := by
  simp [combedDiagram, show List.finRange 3 = [0, 1, 2] from rfl, diagram_nil, ← diagram_append, pow_two]

/-- The image of a chord `ij` in the group algebra of the permutations of the strands: the
transposition of `i` and `j`. -/
def transposition (c : Chord 3) : MonoidAlgebra ℂ (Equiv.Perm (Fin 3)) :=
  MonoidAlgebra.of ℂ _ (Sym2.lift ⟨fun i j => Equiv.swap i j, Equiv.swap_comm⟩ c.1)

theorem transposition_fourTerm :
    ∀ i j l : Fin 3, i ≠ j → i ≠ l → j ≠ l →
      Equiv.swap i j * Equiv.swap i l = Equiv.swap j l * Equiv.swap i j ∧
        Equiv.swap i j * Equiv.swap j l = Equiv.swap i l * Equiv.swap i j := by
  decide

/-- The algebra map that sends each chord to the transposition of its two strands. -/
def toPerm : HorizontalAlgebra ℂ 3 →ₐ[ℂ] MonoidAlgebra ℂ (Equiv.Perm (Fin 3)) :=
  HorizontalAlgebra.lift transposition
    (fun i j l hij hil hjl => by
      obtain ⟨h1, h2⟩ := transposition_fourTerm i j l hij hil hjl
      simp only [transposition, Chord.mk, Sym2.lift_mk, mul_add, add_mul, ← map_mul, h1, h2]
      exact add_comm _ _)
    (fun i j l m hij hlm h1 h2 h3 h4 => by
      exfalso
      omega)

/-- Products of two chords on three strands whose products of transpositions differ are
different. -/
theorem diagram_mul_ne {c c' d d' : Chord 3}
    (hne : transposition c * transposition c' ≠ transposition d * transposition d') :
    diagram ℂ [c] * diagram ℂ [c'] ≠ diagram ℂ [d] * diagram ℂ [d'] := fun h => by
  refine hne ?_
  have hι : ∀ e : Chord 3, toPerm (HorizontalAlgebra.ofWord ℂ [e]) = transposition e := fun e => by
    show toPerm (HorizontalAlgebra.ι ℂ e * 1) = transposition e
    rw [mul_one]
    show RingQuot.liftAlgHom ℂ _ (RingQuot.mkAlgHom ℂ _ (FreeAlgebra.ι ℂ e)) = _
    rw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
  have h' := congrArg toPerm
    (show HorizontalAlgebra.ofWord ℂ [c] * HorizontalAlgebra.ofWord ℂ [c'] =
      HorizontalAlgebra.ofWord ℂ [d] * HorizontalAlgebra.ofWord ℂ [d'] from h)
  rwa [map_mul, map_mul, hι, hι, hι, hι] at h'

/-- The order of the factors matters: the combed diagram `D_2 D_1 = t_{02} t_{01}` is not the
product `t_{01} t_{02}` in the other order, because the two chords do not commute. -/
theorem combedDiagram_three_ne :
    combedDiagram 3 (fun k => if h : (k : ℕ) = 0 then 1 else FreeMonoid.of ⟨0, by omega⟩) ≠
      diagram ℂ [Chord.mk 0 1 (by decide)] * diagram ℂ [Chord.mk 0 2 (by decide)] := by
  rw [combedDiagram_three]
  refine diagram_mul_ne fun h => ?_
  simp only [transposition, Chord.mk, Sym2.lift_mk, ← map_mul] at h
  exact absurd (MonoidAlgebra.of_injective h) (by decide)

/-- A word with two different letters: `D_2 = t_{02} t_{12}` (the letters `0`, `1` of the word give
the chords from strands `0` and `1` to strand `2`, in the order of the word) and `D_1 = 1` give the
combed diagram `t_{02} t_{12}`. -/
theorem combedDiagram_three_two_letters :
    combedDiagram 3 (fun k => if h : (k : ℕ) = 2 then
      FreeMonoid.of ⟨0, by omega⟩ * FreeMonoid.of ⟨1, by omega⟩ else 1) =
      diagram ℂ [Chord.mk 0 2 (by decide)] * diagram ℂ [Chord.mk 1 2 (by decide)] := by
  simp [combedDiagram, show List.finRange 3 = [0, 1, 2] from rfl, diagram_nil, ← diagram_append, pow_two]

/-- The letter of a word is the strand at the left end of its chord: the combed diagram of the
word `0 1` is not `t_{02} ^ 2`, the combed diagram of the word `0 0`. -/
theorem combedDiagram_three_two_letters_ne_sq :
    combedDiagram 3 (fun k => if h : (k : ℕ) = 2 then
      FreeMonoid.of ⟨0, by omega⟩ * FreeMonoid.of ⟨1, by omega⟩ else 1) ≠
      diagram ℂ [Chord.mk 0 2 (by decide)] * diagram ℂ [Chord.mk 0 2 (by decide)] := by
  rw [combedDiagram_three_two_letters]
  refine diagram_mul_ne fun h => ?_
  simp only [transposition, Chord.mk, Sym2.lift_mk, ← map_mul] at h
  exact absurd (MonoidAlgebra.of_injective h) (by decide)

/-- The chords of one factor are multiplied in the order of the word: the combed diagram of the
word `0 1` is not `t_{12} t_{02}`, the combed diagram of the word `1 0`. -/
theorem combedDiagram_three_two_letters_ne_swap :
    combedDiagram 3 (fun k => if h : (k : ℕ) = 2 then
      FreeMonoid.of ⟨0, by omega⟩ * FreeMonoid.of ⟨1, by omega⟩ else 1) ≠
      diagram ℂ [Chord.mk 1 2 (by decide)] * diagram ℂ [Chord.mk 0 2 (by decide)] := by
  rw [combedDiagram_three_two_letters]
  refine diagram_mul_ne fun h => ?_
  simp only [transposition, Chord.mk, Sym2.lift_mk, ← map_mul] at h
  exact absurd (MonoidAlgebra.of_injective h) (by decide)

/-- On two strands a combed diagram is a power of the one chord `t_{01}`: the word with two
letters gives `t_{01} ^ 2`. -/
theorem combedDiagram_two :
    combedDiagram 2 (fun k => if h : (k : ℕ) = 0 then 1 else
      FreeMonoid.of ⟨0, by omega⟩ * FreeMonoid.of ⟨0, by omega⟩) =
      diagram ℂ [Chord.mk 0 1 (by decide)] ^ 2 := by
  simp [combedDiagram, show List.finRange 2 = [0, 1] from rfl, diagram_nil, ← diagram_append, pow_two]

/-- On one strand there is no chord: the only combed diagram is `1`. -/
theorem combedDiagram_one_strand (w : ∀ k : Fin 1, FreeMonoid (Fin k)) : combedDiagram 1 w = 1 := by
  have hw : (w 0).toList = [] := by
    refine List.eq_nil_of_length_eq_zero ?_
    by_contra hne
    obtain ⟨x, -⟩ := List.exists_mem_of_length_pos (Nat.pos_of_ne_zero hne)
    exact x.elim0
  simp [combedDiagram, show List.finRange 1 = [0] from rfl, hw, diagram_nil]

/-- Degenerate: empty words give the diagram without chords, `1`. -/
theorem combedDiagram_one (m : ℕ) : combedDiagram m (fun _ => 1) = 1 := by
  simp [combedDiagram, diagram_nil]

end HorizontalChordAlgebra
