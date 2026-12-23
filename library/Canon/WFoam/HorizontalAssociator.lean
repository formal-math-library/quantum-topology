import Canon.KashiwaraVergne.Associator
import Canon.ChordDiagram.Horizontal

/-!
# Horizontal chord associators

An associator all of whose chords are horizontal is an element of the completed algebra of
horizontal chord diagrams on three strands. The theorem of Bar-Natan and Dancso on compatible
expansions asks this of the value on the right associator of an expansion of knotted trivalent
graphs. Here a series in the three chords stands for the element that it represents.

## Main definitions

* `WFoamB.IsHorizontalChordAssociator Φ`: modulo the relations of horizontal chords, the series
  `Φ` in the chords `t¹²`, `t¹³`, `t²³` is `Ψ(t¹², t²³)` for a Drinfeld associator `Ψ`.
-/

namespace WFoamB

open GradedCompletion (component)
open FreeAlgebra (gradedPart)
open ChordDiagram.HorizontalAlgebra (chord)

/-- The series `Φ` in the three letters `t¹²`, `t¹³`, `t²³` represents a **horizontal chord
associator**: in the completed algebra of horizontal chord diagrams on three strands, where the
letters are the chords and the infinitesimal braid relations hold, it is `Ψ(t¹², t²³)` for a
Drinfeld associator `Ψ`, a group-like series in two letters with the inversion relation, the
pentagon and the two hexagons. The inversion says that reversing the three strands inverts `Φ`
(mirror skew-symmetry), and with group-likeness the equations force `Φ` to become `1` when a
strand is deleted (non-degeneracy), so that all properties of a Drinfeld associator hold. The
condition is on the class of `Φ` modulo the relations, degree by degree, and not on the series
itself. It says that the value of `Φ` in the algebra of all chord diagrams satisfies the equations
of an associator, with some `R = 1 + c / 2 + …` on two strands:
`RefinedNotions.isHorizontalChordAssociator_iff_isAssociatorPair`.

See more: bar-natan-dancso-w-knotted-ii p.50
Convention: letters 0, 1, 2 are t¹², t¹³, t²³; Φ = Ψ(t¹², t²³), as t₃ is its centre plus the free Lie algebra on t¹², t²³; mirror skew-symmetry is the inversion Ψ(B, A) Ψ(A, B) = 1, and non-degeneracy follows from group-likeness and the equations; hexagons have R = e^{c/2}, which the source says is forced; the equations and the order of their factors are those of Alekseev and Torossian, as in the source's equation (19), so Φ begins with 1 - [t¹², t²³]/24; Drinfeld's own, with factors in the same order, hold for the inverse. -/
def IsHorizontalChordAssociator {K : Type*} [Field K] [CharZero K]
    (Φ : KV.Ass K (Fin 3)) : Prop :=
  ∃ Ψ : KV.Ass K (Fin 2), KV.IsDrinfeldAssociator Ψ ∧ ∀ d,
    FreeAlgebra.lift K ![chord K (0 : Fin 3) 1 (by decide), chord K (0 : Fin 3) 2 (by decide),
        chord K (1 : Fin 3) 2 (by decide)] (component (gradedPart K (Fin 3)) d Φ) =
      FreeAlgebra.lift K ![chord K (0 : Fin 3) 1 (by decide), chord K (1 : Fin 3) 2 (by decide)]
        (component (gradedPart K (Fin 2)) d Ψ)

end WFoamB
