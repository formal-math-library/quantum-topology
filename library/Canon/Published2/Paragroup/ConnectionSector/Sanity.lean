import Canon.Lemmas.Links2.Paragroup.ConnectionSector
import Canon.Published2.Paragroup.ConnectionSector

/-!
# Tests of the sector of a connection

The sector is an injective homomorphism that commutes with the star. It is not unital: the unit goes
to the diagonal matrix of the projections onto the strings from the lower ends of the vertical
edges.
-/

namespace Published2.Paragroup.BiunitaryConnection.SectorSanity

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] [Nonempty V]
  [Nonempty W] {K : WeightedGraph V} {L : WeightedGraph W}

/-- The diagonal entries of the sector at the unit are the projections onto the strings from the
lower ends of the vertical edges. -/
theorem sector_one_self (α : BiunitaryConnection K L) (s : α.SectorIndex) :
    α.sector 1 s s = (L.strings L.even).ofLevel 0 ((L.strings L.even).startProj 0 s.1) :=
  α.sector_one_self s

/-- The other entries of the sector at the unit are zero. -/
theorem sector_one_of_ne (α : BiunitaryConnection K L) {s t : α.SectorIndex} (h : s ≠ t) :
    α.sector 1 s t = 0 :=
  α.sector_one_of_ne h

/-- The sector commutes with the star. -/
theorem star_sector (α : BiunitaryConnection K L) (x : (K.strings K.even).Alg) :
    α.sector (star x) = star (α.sector x) :=
  α.star_sector x

/-- The sector is injective. -/
theorem injective_sector (α : BiunitaryConnection K L) : Function.Injective α.sector :=
  α.injective_sector

omit [Nonempty W] in
/-- The number of rows of the matrices is the number of vertical edges from `V₀` to `V₂`. -/
theorem card_sectorIndex (α : BiunitaryConnection K L) : Nat.card α.SectorIndex =
    ∑ v, if K.graph.side v = false then ∑ w, Fintype.card (α.Edge v w) else 0 := by
  have h1 (v : V) : Fintype.card (PLift (K.graph.side v = false)) =
      if K.graph.side v = false then 1 else 0 := by
    split_ifs with h
    · have : Unique (PLift (K.graph.side v = false)) := ⟨⟨⟨h⟩⟩, fun _ => rfl⟩
      exact Fintype.card_unique
    · have : IsEmpty (PLift (K.graph.side v = false)) := ⟨fun e => h e.down⟩
      exact Fintype.card_eq_zero
  have h2 : Nat.card α.SectorIndex =
      Nat.card (Σ w, Σ v, PLift (K.graph.side v = false) × α.Edge v w) := rfl
  rw [h2, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_sigma, Fintype.card_prod, h1, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs
  · rfl
  · exact Finset.sum_const_zero

/-- The amplified endomorphism of a connection is injective. -/
theorem injective_amplifiedEnd (α : BiunitaryConnection K K) :
    Function.Injective α.amplifiedEnd.toHom :=
  α.injective_sector

end Published2.Paragroup.BiunitaryConnection.SectorSanity
