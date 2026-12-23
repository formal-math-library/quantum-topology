import Canon.RepresentationTheory.Categorification.TwoKacMoody.QuiverHecke.Structure
import Canon.RepresentationTheory.Categorification.TwoKacMoody.QuiverHecke.Structure.Sanity

noncomputable section

namespace QT.Witnesses.RepresentationTheory.Categorification.TwoKacMoody.QuiverHecke.Structure

/-- The vertices of the `A_2` quiver. -/
def A2 : Type := Fin 2

/-- The `A_2` quiver: one arrow `0 → 1`. -/
instance : Quiver A2 := ⟨fun i j => PLift ((i : Fin 2).val = 0 ∧ (j : Fin 2).val = 1)⟩

/-- The colour sequence `ν = (0, 1)` of two strands. -/
def a2Seq : Fin 2 → A2 := ![(0 : Fin 2), (1 : Fin 2)]

/-- The object `ν = (0, 1)` of the category `H_2(Q)`, `Q = Quiver.klrQ ℚ A2` the KLR matrix of
the `A_2` quiver over `ℚ` (`Q_{00} = Q_{11} = 0`, `Q_{01} = -(u - v)`, `Q_{10} = u - v`). -/
def a2Object : QuiverHecke.Cat (Quiver.klrQ ℚ A2) 2 := ⟨a2Seq⟩

/-- The object's colours are the two distinct vertices. -/
theorem a2Object_seq_ne : a2Object.seq 0 ≠ a2Object.seq 1 := by
  show (0 : Fin 2) ≠ 1
  decide

end QT.Witnesses.RepresentationTheory.Categorification.TwoKacMoody.QuiverHecke.Structure

