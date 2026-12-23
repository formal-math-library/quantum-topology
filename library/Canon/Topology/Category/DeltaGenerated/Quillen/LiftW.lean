import Canon.Topology.Category.DeltaGenerated.Quillen.PiW
import Canon.Topology.Category.DeltaGenerated.Quillen.Lift

universe u

open CategoryTheory HomotopicalAlgebra Topology unitInterval MorphismProperty

namespace DeltaGeneratedQuillen

open DeltaGenerated

/-- H2, half `⊆`: every `I`-injective is a weak homotopy equivalence and a Serre fibration. -/
def H2_sub : Prop := Igen.{u}.rlp ≤ weakHomotopyEquivalences.{u} ⊓ serreFibrations.{u}

/-- H2, half `⊇`: every weak homotopy equivalence that is a Serre fibration is `I`-injective. -/
def H2_sup : Prop := weakHomotopyEquivalences.{u} ⊓ serreFibrations.{u} ≤ Igen.{u}.rlp

/-- H2, half `⊆`, proved: lifting cubes rel boundary gives the homotopy lifting property and
bijections on `π₀` and on every `πₙ`. -/
theorem h2_sub : H2_sub.{u} := by
  intro X Y p hp
  obtain ⟨hs, h0, hn⟩ := igen_rlp_serre_and_bijective hp
  exact ⟨(weakHomotopyEquivalences_iff p).2 ⟨h0, hn⟩, (serreFibrations_iff p).2 hs⟩

/-- The header's `H2_rlp_I` follows from the half `⊇` alone. -/
theorem h2_of_sup (h : H2_sup.{u}) : H2_rlp_I.{u} :=
  le_antisymm h2_sub h

end DeltaGeneratedQuillen
