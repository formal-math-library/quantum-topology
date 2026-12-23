import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabBraidPieces
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.CutValue

/-!
# The value of an exchange on top of a straight band

A thin exchange on top of a straight band multiplies its value by that of the exchanging strands.

## Main results

* `Canon.QuantumTrace.eventually_slabValue_topBraid`
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Canon.QuantumTrace

open UnorientedVirtualTangleDiagram

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {R : Type*} [CommRing R] (ω : Rˣ)

/-- An exchange on top of a straight band, thin and pushed far, multiplies its value by that of
the exchanging strands. -/
theorem eventually_slabValue_topBraid {a l n m : ℕ} {e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m}
    {γ V : Fin a ⊕ Fin l → ℝ → E} (π : Equiv.Perm (Fin m)) (flag : Fin a × Fin 2 → Bool)
    (h : IsStraightBand e γ V) (hex : IsExchange π fun j => flag (e.symm (.inr j))) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ᶠ K in atTop,
      slabValue ω (e.trans ((Equiv.refl _).sumCongr π))
        (topBraidCurve e η
            (fun p => tangleBoundaryPoint (e.trans ((Equiv.refl _).sumCongr π) p) 0)
            (pushSigns K flag) γ,
          topBraidField e η
            (fun p => tangleBoundaryPoint (e.trans ((Equiv.refl _).sumCongr π) p) 0)
            (pushSigns K flag) γ V) =
        slabValue ω e (γ, V) * slabValue ω (permEnds π)
          (strandCurve (braidStrandX π) (braidStrandY K fun j => flag (e.symm (.inr j))),
            fun _ _ => sightVector) := by
  filter_upwards [h.eventually_pieces_topBraid π flag hex, eventually_mem_nhdsWithin] with η hη hη0
  filter_upwards [hη] with K ⟨hη1, hA, hX, γ₀, V₀, hT, hom⟩
  rw [slabValue_eq_of_homotopic ω hom]
  exact slabValue_eq_mul_of_pieces ω ⟨sub_pos.2 hη1, sub_lt_self _ hη0⟩ hA.toIsSlabBand hT hX

end Canon.QuantumTrace
