import Canon.Published2.StrandJoin
import Canon.StrandChord.SignChange
import Canon.Lemmas.StrandChord.GluePull
import Canon.Lemmas.StrandChord.GlueSupport
import Canon.Lemmas.StrandChord.TurnLine

/-!
# Tests for joining strands

* Stacking: if each strand of one diagram is joined to the same strand of another diagram below it,
  the result is the product of the two in the algebra of chord diagrams.
* A strand that is a single piece: nothing changes, or its direction is reversed.
* Values: a chord between two strands becomes a chord with both ends on one strand, with the sign
  `-1` if one of the two is run through downwards. Two parallel chords become two crossing chords,
  or two parallel ones if one of the strands is run through downwards.
-/

namespace Published2.StrandJoin.Sanity

open StrandChord

variable (R : Type) [CommRing R] {ι : Type} [DecidableEq ι]

/-- The pieces for stacking: the strand `i` of the lower diagram is followed by the strand `i` of
the upper one. -/
def stackPieces : ι ⊕ ι ↪ ι × ℕ where
  toFun := Sum.elim (fun i => (i, 0)) fun i => (i, 1)
  inj' := by
    rintro (i | i) (j | j) h <;> simp_all

/-- **Stacking** is joining: the lower diagram `y` on one copy of the strands and the upper diagram
`x` on another copy give the product `x * y` when the strands are joined. -/
theorem join_stackPieces [Fintype ι] (x y : ChordAlgebra R ι) :
    join R stackPieces (fun _ => false)
      (ChordAlgebra.pull R (Sum.elim (fun _ => none) some : ι ⊕ ι → Option ι) x *
        ChordAlgebra.pull R (Sum.elim some (fun _ => none) : ι ⊕ ι → Option ι) y) = x * y := by
  have h := (stackPieces (ι := ι)).injective
  rw [join, ChordAlgebra.glue_mul_of_supportedOn h ?_ (ChordAlgebra.pull_mem_supportedOn _ x)
    (ChordAlgebra.pull_mem_supportedOn _ y),
    ChordAlgebra.glue_pull_of_injective (e := Sum.inr) ?_ h,
    ChordAlgebra.glue_pull_of_injective (e := Sum.inl) ?_ h]
  · exact congrArg₂ _ (ChordAlgebra.glue_self R (fun _ => 1) x)
      (ChordAlgebra.glue_self R (fun _ => 0) y)
  · rintro (k | k) i <;> simp [eq_comm]
  · rintro (k | k) i <;> simp [eq_comm]
  · rintro (a | a) ha (b | b) hb -
    · exact absurd rfl ha
    · exact absurd rfl ha
    · exact .inl Nat.one_pos
    · exact absurd rfl hb

/-- A strand that is the only piece of a new strand, run through upwards, is not changed. -/
theorem join_self (x : ChordAlgebra R ι) :
    join R (⟨fun i => (i, 0), fun _ _ h => (Prod.mk.inj h).1⟩ : ι ↪ ι × ℕ) (fun _ => false) x = x :=
  ChordAlgebra.glue_self R (fun _ => 0) x

/-- A line that is the only piece of a new line, run through downwards, is reversed, with the sign
`-1` for each end of a chord on it. -/
theorem join_eq_signChange (p : ℕ) (i : Fin p) :
    join R (⟨fun s => (s, 0), fun _ _ h => (Prod.mk.inj h).1⟩ : Fin p ↪ Fin p × ℕ)
      (fun s => decide (s = i)) = signChange R p i :=
  (ChordAlgebra.liftLinear_turnLine R i).symm

/-- Two strands, the second one on top of the first one. -/
def twoPieces : Fin 2 ↪ Fin 1 × ℕ := ⟨fun i => (0, i), by decide⟩

/-- The class of a diagram. -/
noncomputable abbrev cls {n : ℕ} (D : Diagram (Fin n)) : ChordAlgebra ℤ (Fin n) :=
  ChordAlgebra.of ℤ (Fin n) D

/-- Value. A chord between two strands becomes a chord with both ends on one strand. -/
theorem join_chord : join ℤ twoPieces (fun _ => false) (cls (.chord 0 1)) = cls (.chord 0 0) := by
  rw [join, ChordAlgebra.glue_of ℤ twoPieces.injective,
    show (Diagram.chord (0 : Fin 2) 1).glueSign (fun _ => false) = 1 by decide, one_smul,
    show (Diagram.chord (0 : Fin 2) 1).glue twoPieces (fun _ => false) = .chord 0 0 by decide]

/-- Value. If the upper strand is run through downwards, the sign changes. -/
theorem join_chord_turned :
    join ℤ twoPieces ![false, true] (cls (.chord 0 1)) = -cls (.chord 0 0) := by
  rw [join, ChordAlgebra.glue_of ℤ twoPieces.injective,
    show (Diagram.chord (0 : Fin 2) 1).glueSign ![false, true] = -1 by decide, neg_one_smul,
    show (Diagram.chord (0 : Fin 2) 1).glue twoPieces ![false, true] = .chord 0 0 by decide]

/-- Two crossing chords on one strand. -/
def crossing : Diagram (Fin 1) := .ofRaw {s((0, 0), (0, 2)), s((0, 1), (0, 3))}

/-- Two chords on one strand, one inside the other. -/
def nested : Diagram (Fin 1) := .ofRaw {s((0, 0), (0, 3)), s((0, 1), (0, 2))}

/-- Value. Two parallel chords between two strands cross when the strands are joined. -/
theorem join_chord_mul_chord : join ℤ twoPieces (fun _ => false)
    (cls (.chord 0 1 * .chord 0 1)) = cls crossing := by
  rw [join, ChordAlgebra.glue_of ℤ twoPieces.injective,
    show (Diagram.chord (0 : Fin 2) 1 * .chord 0 1).glueSign (fun _ => false) = 1 by decide, one_smul,
    show (Diagram.chord (0 : Fin 2) 1 * .chord 0 1).glue twoPieces (fun _ => false) = crossing by
      decide]

/-- Value. They do not cross when one of the strands is run through downwards. -/
theorem join_chord_mul_chord_turned : join ℤ twoPieces ![false, true]
    (cls (.chord 0 1 * .chord 0 1)) = cls nested := by
  rw [join, ChordAlgebra.glue_of ℤ twoPieces.injective,
    show (Diagram.chord (0 : Fin 2) 1 * .chord 0 1).glueSign ![false, true] = 1 by decide, one_smul,
    show (Diagram.chord (0 : Fin 2) 1 * .chord 0 1).glue twoPieces ![false, true] = nested by decide]

end Published2.StrandJoin.Sanity
