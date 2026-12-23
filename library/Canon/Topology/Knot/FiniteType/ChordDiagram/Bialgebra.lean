import Canon.Topology.Knot.FiniteType.Vassiliev
import Canon.Topology.Knot.FiniteType.ChordDiagram.Algebra
import Mathlib.Data.Nat.Nth


noncomputable section

open scoped TensorProduct

namespace LinearChordDiagram

/-- The set `[D]` of the chords of a linear chord diagram `D`, one number for each chord: the
smaller of its two endpoints. It is the set of the endpoints `i < 2n` with `i < pair i`.

Convention: the source's diagram on the circle is given cut at a point, as a linear chord diagram; a chord is named by its smaller endpoint.

See more: cdm-vassiliev-book p.108 -/
def chords (D : LinearChordDiagram) : Finset ℕ :=
  (Finset.range (2 * D.degree)).filter fun i => i < D.pair i

/-- The endpoint `i` of the linear chord diagram `D` lies on a chord of `J`: it is one of the
`2n` endpoints of `D`, and the name of the chord through it, the smaller of `i` and `pair i`, is
in `J`. These are the endpoints that stay in the diagram `D_J`.

Convention: the source's diagram on the circle is given cut at a point, as a linear chord diagram; a chord is named by its smaller endpoint; `J` may be any finite set of numbers, of which only the chords of `D` count.

See more: cdm-vassiliev-book p.108 -/
abbrev IsKept (D : LinearChordDiagram) (J : Finset ℕ) (i : ℕ) : Prop :=
  i < 2 * D.degree ∧ min i (D.pair i) ∈ J

/-- The diagram `D_J` of a linear chord diagram `D` and a set `J` of its chords: the chords of
`D` in `J` stay, with their endpoints renumbered in the order in which they lie on the line.
Closing the line into the circle, this is the diagram `D_J` of the chord diagram on the circle
that `D` closes up to: cutting the circle at another point gives a linear diagram that closes up
to the same one.

Convention: the source's diagram on the circle is given cut at a point, as a linear chord diagram (the class of `D_J` on the circle does not depend on the cut); a chord is named by its smaller endpoint; for a finite `J` not within `D.chords` the value is that of `J ∩ D.chords`.

See more: cdm-vassiliev-book p.108 -/
def restrict (D : LinearChordDiagram) (J : Finset ℕ) : LinearChordDiagram :=
  have hlt : ∀ i < 2 * D.degree, D.pair i < 2 * D.degree := fun i hi => by_contra fun h => absurd
    ((D.pair_eq_self i).1 (((D.pair_eq_self _).2 (not_lt.1 h)).symm.trans (D.pair_pair i)))
    (not_le.2 hi)
  have hp : ∀ i, D.IsKept J i → D.IsKept J (D.pair i) := fun i hi =>
    ⟨hlt i hi.1, by rw [D.pair_pair, min_comm]; exact hi.2⟩
  have hn : ∀ k < Nat.count (D.IsKept J) (2 * D.degree), D.IsKept J (Nat.nth (D.IsKept J) k) ∧
      Nat.count (D.IsKept J) (Nat.nth (D.IsKept J) k) = k := fun k hk =>
    ⟨Nat.nth_mem k fun hf => hk.trans_le (Nat.count_le_card hf _),
      Nat.count_nth fun hf => hk.trans_le (Nat.count_le_card hf _)⟩
  { degree := ((Finset.range (2 * D.degree)).filter fun i => D.IsKept J i ∧ i < D.pair i).card
    pair := fun k => if k < Nat.count (D.IsKept J) (2 * D.degree) then
      Nat.count (D.IsKept J) (D.pair (Nat.nth (D.IsKept J) k)) else k
    pair_pair := fun k => by
      by_cases hk : k < Nat.count (D.IsKept J) (2 * D.degree)
      · obtain ⟨hx, hxk⟩ := hn k hk
        rw [if_pos hk, if_pos (Nat.count_strict_mono (hp _ hx) (hp _ hx).1),
          Nat.nth_count (hp _ hx), D.pair_pair, hxk]
      · rw [if_neg hk, if_neg hk]
    pair_eq_self := fun k => by
      have h1 := Finset.card_filter_add_card_filter_not
        (s := (Finset.range (2 * D.degree)).filter (D.IsKept J)) (fun i => i < D.pair i)
      have h2 := Finset.card_nbij' (s := ((Finset.range (2 * D.degree)).filter (D.IsKept J)).filter
          fun i => ¬ i < D.pair i) (t := ((Finset.range (2 * D.degree)).filter (D.IsKept J)).filter
          fun i => i < D.pair i) D.pair D.pair ?_ ?_ (fun i _ => D.pair_pair i)
        (fun i _ => D.pair_pair i)
      · have hc : Nat.count (D.IsKept J) (2 * D.degree) = 2 * ((Finset.range (2 * D.degree)).filter
            fun i => D.IsKept J i ∧ i < D.pair i).card := by
          rw [Nat.count_eq_card_filter_range, ← h1, h2, Finset.filter_filter, ← two_mul]
        by_cases hk : k < Nat.count (D.IsKept J) (2 * D.degree)
        · obtain ⟨hx, hxk⟩ := hn k hk
          rw [if_pos hk]
          exact ⟨fun h => absurd ((D.pair_eq_self _).1 (Nat.count_injective (hp _ hx) hx
            (h.trans hxk.symm))) (not_le.2 hx.1), fun h => by omega⟩
        · rw [if_neg hk]
          exact ⟨fun _ => by omega, fun _ => rfl⟩
      all_goals intro i hi
      all_goals simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi ⊢
      all_goals have := (D.pair_eq_self i).not.2 (not_le.2 hi.1.1)
      all_goals refine ⟨⟨hlt i hi.1.1, hp i hi.1.2⟩, ?_⟩; rw [D.pair_pair]; omega }

/-- The power `Θᵏ` of the diagram `Θ` with one chord, cut at a point between two factors: `k`
chords `{0, 1}, {2, 3}, …` next to one another on the line, none of which meets another.

Convention: the source's diagrams on the circle are given cut at a point, as linear chord diagrams; the product is then concatenation, and `Θ⁰` is the diagram without chords.

See more: cdm-vassiliev-book p.110 -/
def isolatedChords (k : ℕ) : LinearChordDiagram where
  degree := k
  pair i := if i < 2 * k then (if i % 2 = 0 then i + 1 else i - 1) else i
  pair_pair i := by split_ifs <;> omega
  pair_eq_self i := by split_ifs <;> omega

end LinearChordDiagram

namespace ChordDiagram

variable (R : Type*) [CommRing R]

def fourTermRelators (n : ℕ) : Submodule R ({C : ChordDiagram // C.degree = n} →₀ R) :=
  Submodule.span R {x | ∃ (D : Fin 4 → LinearChordDiagram) (h : ∀ i, (D i).degree = n),
    LinearChordDiagram.IsFourTerm (D 0) (D 1) (D 2) (D 3) ∧
      x = .single ⟨.mk (D 1), h 1⟩ 1 - .single ⟨.mk (D 0), h 0⟩ 1 +
        .single ⟨.mk (D 3), h 3⟩ 1 - .single ⟨.mk (D 2), h 2⟩ 1}

abbrev FramedModule (n : ℕ) : Type _ :=
  ({C : ChordDiagram // C.degree = n} →₀ R) ⧸ fourTermRelators R n

/-- The function `I_n` on the chord diagrams, with values in a commutative ring `R`: one on the
chord diagrams with `n` chords and zero on all others. For `n = 0` it is the unit `I₀` of the
bialgebra of framed weight systems, the weight system that takes the value one on the chord
diagram without chords and vanishes on every other chord diagram.

Convention: the unit I₀ of the passage is the value at n = 0; the values at n > 0, the functions I_n that are one on the chord diagrams with n chords and zero on the others, lie outside the passage; the ring of values is any commutative ring, the field ℝ of the source being a case.

See more: cdm-vassiliev-book p.110
See more: cdm-vassiliev-book p.105 -/
def degreeIndicator (n : ℕ) : ChordDiagram → R := fun C => if C.degree = n then 1 else 0

def indicatorSum : ChordDiagram → R := fun _ => 1

variable {R}

/-- The product of framed weight systems: at a chord diagram `C` it is `(w₁ ⊗ w₂)(δ(C))`, the
sum over all sets `J` of chords of a cut of `C` of the value of `w₁` on the chords in `J` times
that of `w₂` on the others. The sum is the same for every cut, and the product of two functions
that satisfy the four-term relations satisfies them.

Convention: weight systems are functions on the chord diagrams on a circle, with values in any commutative ring; on functions that do not satisfy the four-term relations, outside the source's domain, the same formula is used, and no finite support in the degree is asked.

See more: cdm-vassiliev-book p.110
See more: cdm-vassiliev-book p.105 -/
def convolution (w₁ w₂ : ChordDiagram → R) : ChordDiagram → R := fun C =>
  ∑ J ∈ (Quot.out C).chords.powerset, w₁ (.mk ((Quot.out C).restrict J)) *
    w₂ (.mk ((Quot.out C).restrict ((Quot.out C).chords \ J)))

def convolutionPow (w : ChordDiagram → R) (k : ℕ) : ChordDiagram → R :=
  (convolution · w)^[k] (degreeIndicator R 0)

def weightExp [Algebra ℚ R] (w : ChordDiagram → R) (_h : w (.mk .empty) = 0) :
    ChordDiagram → R := fun C =>
  ∑ k ∈ Finset.range (C.degree + 1), (k.factorial : ℚ)⁻¹ • convolutionPow w k C

/-- The deframing operator `p*`: `p*(w)` is the weight `w` after the deframing projector. Its
value at a chord diagram `C` with `n` chords is the sum over all sets `J` of chords of
`(-1) ^ (n - |J|)` times the value of `w` at `Θ ^ (n - |J|) · D_J`, where `D` is a cut of `C`. When
`w` satisfies the four-term relations, as every framed weight system does, every cut gives the
same value.

Convention: weight systems are functions on the chord diagrams on a circle that satisfy the four-term relations, with values in any commutative ring; on other functions, outside the source's domain, the default value is this sum at the chosen cut `Quot.out C`, which may depend on that choice.

See more: cdm-vassiliev-book p.113 -/
def deframeWeight (w : ChordDiagram → R) : ChordDiagram → R := fun C =>
  ∑ J ∈ (Quot.out C).chords.powerset, (-1) ^ ((Quot.out C).degree - J.card) *
    w (.mk ((LinearChordDiagram.isolatedChords ((Quot.out C).degree - J.card)).concat
      ((Quot.out C).restrict J)))

end ChordDiagram

namespace ChordDiagramAlgebra

variable (R : Type*) [CommRing R]

def mk (D : LinearChordDiagram) : ChordDiagramAlgebra R :=
  RingQuot.mkAlgHom R (LinearChordDiagram.circleRel R) (MonoidAlgebra.of R LinearChordDiagram D)

def diagramComul (D : LinearChordDiagram) : ChordDiagramAlgebra R ⊗[R] ChordDiagramAlgebra R :=
  ∑ J ∈ D.chords.powerset, mk R (D.restrict J) ⊗ₜ mk R (D.restrict (D.chords \ J))

def counit : ChordDiagramAlgebra R →ₐ[R] R :=
  RingQuot.liftAlgHom R ⟨LinearChordDiagram.liftMul R (fun D => if D.degree = 0 then 1 else 0)
      (by simp [LinearChordDiagram.empty]) fun D E => by
        simp only [LinearChordDiagram.concat]
        by_cases h1 : D.degree = 0 <;> by_cases h2 : E.degree = 0 <;> simp [h1, h2],
    fun _ _ h => h.map_eq _
      (fun _ _ _ _ h => by
        simp only [LinearChordDiagram.liftMul_of, h.1, h.2.1, h.2.2.1])
      fun _ _ h => by simp only [LinearChordDiagram.liftMul_of, h.1]⟩

end ChordDiagramAlgebra
