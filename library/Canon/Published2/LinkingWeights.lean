import Canon.Lemmas.StrandChord.BraidWeight
import Canon.Lemmas.StrandChord.Lines
import Canon.StrandChord.Cabling

/-!
# The weight systems of the linking number and of the triple linking number

A weight system of degree `n` for string links on `m` strands is a linear function on the space of
chord diagrams of degree `n` on the strands. An invariant of finite type gives one, its symbol. The
linking number of two strands has degree one, and the triple linking number of Milnor, a number for
three strands, has degree two.

## Main definitions

* `Published2.LinkingWeights.linkingWeight R i j`: the symbol of the linking number of the strands
  `i` and `j`.
* `Published2.LinkingWeights.tripleLinkingWeight R i j k`: the symbol of the triple linking number
  of the strands `i`, `j` and `k`.
-/

namespace Published2.LinkingWeights

open StrandChord

variable (R : Type*) [CommRing R] {m : ℕ}

/-- The **weight system of the linking number** of the strands `i` and `j` of a string link on `m`
strands: the linear function on the chord diagrams with one chord that is `1` on the diagram whose
chord joins `i` and `j`, and `0` on all others. For `i = j` it belongs to the self-linking number of
the strand `i`, which depends on the framing.

See more: cdm-vassiliev-book p.94 ; cdm-vassiliev-book p.155 ; cdm-vassiliev-book p.83
Convention: for `i = j` the value `1` is that of the third page; the self-linking number changes by `2` when the strand crosses itself, so its symbol is twice this function. -/
noncomputable def linkingWeight (i j : Fin m) : ChordAlgebra.degreePart R (Fin m) 1 →ₗ[R] R :=
  ChordAlgebra.liftLinear R (fun D => if D = Diagram.chord i j then 1 else 0) (fun T hT => by
    obtain ⟨D, p, q, r, hpq, rfl⟩ := hT.exists_eq_fourTerm
    have h : ∀ a, D.fourTerm p q r a ≠ Diagram.chord i j := fun a ha => by
      have h1 := congrArg Diagram.degree ha
      rw [Diagram.degree_fourTerm, Diagram.degree_chord] at h1
      exact absurd (Finset.card_pos.2 ⟨_, hpq⟩) (by unfold Diagram.degree at h1; omega)
    rw [if_neg (h 0), if_neg (h 1), if_neg (h 2), if_neg (h 3)]) ∘ₗ
      (ChordAlgebra.degreePart R (Fin m) 1).subtype

open Diagram in
/-- The **weight system of Milnor's triple linking number** `μ(ij;k)` of three strands `i`, `j` and
`k` of a string link on `m` strands. It is a linear function on the chord diagrams with two chords.
A diagram with an end of a chord on a fourth strand has the value `0`. Otherwise the diagram is read
on the strands `0 = k`, `1 = i` and `2 = j`, and its value is

* `1` if it is the chord from `k` to `i` stacked on the chord from `i` to `j`;
* `-1` if it is the chord from `k` to `j` stacked on the chord from `i` to `j`;
* `1` if it is the chord from `k` to `j` stacked on the chord from `k` to `i`;
* `0` for all other diagrams, and so for each diagram with a chord that has both ends on one strand.

See more: moffatt-aarhus-integral-mu p.6 ; cdm-vassiliev-book p.155 ; ohtsuki-problems-invariants p.36
Convention: the number is the coefficient of `XᵢXⱼ` in the Magnus expansion of the longitude of the strand `k`, read upwards, in the meridians at the bottom. -/
noncomputable def tripleLinkingWeight (i j k : Fin m) :
    ChordAlgebra.degreePart R (Fin m) 2 →ₗ[R] R :=
  ChordAlgebra.liftLinear R (fun D : Diagram (Fin 3) =>
    if D = chord 0 1 * chord 1 2 then 1
    else if D = chord 0 2 * chord 1 2 then -1
    else if D = chord 0 2 * chord 0 1 then 1 else 0) (fun T hT => by
      obtain ⟨D, p, q, r, hpq, rfl⟩ := hT.exists_eq_fourTerm
      have h := congrArg (Int.cast : ℤ → R) (braidWeight_mul_fourTerm_mul 1 1 hpq r)
      simp only [one_mul, mul_one, Int.cast_add, braidWeight, apply_ite (Int.cast : ℤ → R),
        Int.cast_one, Int.cast_neg, Int.cast_zero] at h
      exact h) ∘ₗ
    (ChordAlgebra.pull R ![some k, some i, some j]).toLinearMap ∘ₗ
      (ChordAlgebra.degreePart R (Fin m) 2).subtype

end Published2.LinkingWeights
