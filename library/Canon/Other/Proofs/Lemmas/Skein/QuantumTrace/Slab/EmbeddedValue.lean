import Canon.Other.Proofs.Lemmas.Knot.Tangle.ProjectionExamples
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabField
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.FramedValue

/-!
# Slab bands with embedded projection

A straight band of arcs whose front projection has no double points has the weights of the arcs of
its matching times the curl factor to the power of its turns.

## Main results

* `Canon.QuantumTrace.slabValue_eq_weightMatrix`
-/

noncomputable section

namespace Canon.QuantumTrace

open Tangle UnorientedVirtualTangleDiagram

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {n m a : ℕ} {R : Type*} [CommRing R] (ω : Rˣ) {e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m}
  {γ W : Fin a ⊕ Fin 0 → ℝ → E}

/-- A straight band of arcs with embedded projection has the weights of its matching. -/
theorem slabValue_eq_weightMatrix (h : IsStraightBand e γ W) (hgen : h.tangle.IsGeneric)
    (hinj : ∀ p q, p.2 ∈ h.tangle.domain p.1 → q.2 ∈ h.tangle.domain q.1 →
      h.tangle.Meets p q → p = q) (P : PlanarMatching n m)
    (hP : ∀ i, P.partner (e (i, 0)) = e (i, 1)) {F : ℤ}
    (hF : HasTurns (T := h.tangle) γ W F) :
    slabValue ω e (γ, W) = ((curlFactor ω ^ F : Rˣ) : R) •
      PlanarMatching.weightMatrix (cupWeight ω) (capWeight ω) P := by
  have hP' : ∀ x, P.partner x = e ((e.symm x).1, (e.symm x).2.rev) := by
    intro x
    obtain ⟨⟨i, b⟩, rfl⟩ := e.surjective x
    simp only [Equiv.symm_apply_apply]
    fin_cases b
    · exact hP i
    · exact ((congrArg P.partner (hP i)).symm.trans (P.partner_partner _))
  have hbp : ∀ j, h.tangle.boundaryParam j =
      (Sum.inl (e.symm ((stripBoundaryEquiv n m).symm j)).1,
        (((e.symm ((stripBoundaryEquiv n m).symm j)).2 : ℕ) : ℝ)) := fun j => rfl
  have hpart : ∀ j, e.symm ((stripBoundaryEquiv n m).symm ((toEndPairing P).1 j)) =
      ((e.symm ((stripBoundaryEquiv n m).symm j)).1,
        (e.symm ((stripBoundaryEquiv n m).symm j)).2.rev) := fun j => by
    simp [toEndPairing, hP']
  let D : VirtualTangleDiagram (n + m) :=
    { ofMatching P with
      isPositive := fun c => c.elim0
      isInward := fun j => decide ((e.symm ((stripBoundaryEquiv n m).symm j)).2 = 0)
      edge_outgoing := by
        rintro (y | j)
        · exact y.1.elim0
        · show decide ((e.symm ((stripBoundaryEquiv n m).symm ((toEndPairing P).1 j))).2 = 0) = _
          rw [hpart]
          show _ = !decide ((e.symm ((stripBoundaryEquiv n m).symm j)).2 = 0)
          generalize (e.symm ((stripBoundaryEquiv n m).symm j)).2 = b
          fin_cases b <;> rfl }
  have hD : D.IsProjectionOf h.tangle := by
    refine isProjectionOf_of_injOn _ D hgen hinj rfl rfl rfl (fun j => ?_) fun j hj => ?_
    · rw [hbp]
      show decide ((e.symm ((stripBoundaryEquiv n m).symm j)).2 = 0) = true ↔ _
      generalize (e.symm ((stripBoundaryEquiv n m).symm j)).2 = b
      fin_cases b <;> simp
    · simp only [D, decide_eq_true_eq] at hj
      refine ⟨(toEndPairing P).1 j, rfl, ?_, ?_⟩ <;> rw [hbp, hpart]
      · rw [hbp]
      · simp [hj]
  rw [IsSlabCode.slabValue_eq ω (x := (D, F))
      ⟨γ, W, h, SlabHomotopic.refl (p := (γ, W)) h.toIsSlabBand, hD, hF⟩]
  show _ • biangleMatrix ω (ofMatching P) = _
  rw [biangleMatrix_ofMatching]

end Canon.QuantumTrace
