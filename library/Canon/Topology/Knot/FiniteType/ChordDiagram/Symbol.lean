import Canon.Topology.Knot.FiniteType.ChordDiagram.Bialgebra


noncomputable section

structure LinearFramedChordDiagram where
  chords : ℕ
  dots : ℕ
  pair : ℕ → ℕ
  pair_pair : ∀ i, pair (pair i) = i
  pair_of_le : ∀ i, 2 * chords + dots ≤ i → pair i = i
  card_fixed : ((Finset.range (2 * chords + dots)).filter fun i => pair i = i).card = dots

namespace LinearFramedChordDiagram

def IsRotation (D E : LinearFramedChordDiagram) : Prop :=
  E.chords = D.chords ∧ E.dots = D.dots ∧ ∀ i < 2 * D.chords + D.dots,
    E.pair i = (D.pair ((i + 1) % (2 * D.chords + D.dots)) + (2 * D.chords + D.dots - 1)) %
      (2 * D.chords + D.dots)

def ofLinear (D : LinearChordDiagram) : LinearFramedChordDiagram where
  chords := D.degree
  dots := 0
  pair := D.pair
  pair_pair := D.pair_pair
  pair_of_le i h := (D.pair_eq_self i).2 (by omega)
  card_fixed := Finset.card_eq_zero.2 <| Finset.filter_eq_empty_iff.2 fun i hi =>
    (D.pair_eq_self i).not.2 (by simp only [Finset.mem_range] at hi; omega)

end LinearFramedChordDiagram

def FramedChordDiagram : Type := Quot LinearFramedChordDiagram.IsRotation

namespace FramedChordDiagram

def mk (D : LinearFramedChordDiagram) : FramedChordDiagram := Quot.mk _ D

def degree : FramedChordDiagram → ℕ :=
  Quot.lift (fun D => D.chords + D.dots) fun _ _ h => by rw [h.1, h.2.1]

def ofChordDiagram : ChordDiagram → FramedChordDiagram :=
  Quot.map LinearFramedChordDiagram.ofLinear fun _ _ h =>
    ⟨h.1, rfl, fun i hi => by
      simp only [LinearFramedChordDiagram.ofLinear, add_zero] at hi ⊢; exact h.2 i hi⟩

end FramedChordDiagram

namespace LinearChordDiagram

abbrev State (D : LinearChordDiagram) : Type := {S : Finset ℕ // S ⊆ D.chords}

def resolutionStep (D : LinearChordDiagram) (S : Finset ℕ) (k : ℕ) : ℕ :=
  if k < 2 * D.degree then (if min k (D.pair k) ∈ S then D.pair k + 1 else k + 1) else 0

def resolutionComponents (D : LinearChordDiagram) (s : D.State) : ℕ :=
  ((Finset.range (2 * D.degree + 1)).filter fun k =>
    ∀ j < 2 * D.degree + 1, k ≤ (D.resolutionStep s.1)^[j] k).card

end LinearChordDiagram

namespace ChordDiagram

def horizontalFourTerm (R : Type*) [CommRing R] (o : Fin 3 → Bool) :
    FreeAlgebra R (Sym2 (Fin 3)) :=
  let t : Fin 3 → Fin 3 → FreeAlgebra R (Sym2 (Fin 3)) := fun a b => FreeAlgebra.ι R s(a, b)
  let ε : List (Fin 3) → R := fun l => (-1) ^ l.countP o
  ε [0, 1, 1, 2] • (t 0 1 * t 1 2) - ε [1, 2, 0, 1] • (t 1 2 * t 0 1) +
    ε [0, 2, 1, 2] • (t 0 2 * t 1 2) - ε [1, 2, 0, 2] • (t 1 2 * t 0 2)

end ChordDiagram
