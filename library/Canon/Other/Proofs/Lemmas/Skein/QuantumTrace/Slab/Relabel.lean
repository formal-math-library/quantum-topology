import Canon.Other.Proofs.Lemmas.Knot.Tangle.ProjectionReversal
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabFramedPoints
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabRelabelTangle
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.FramedValue

/-!
# The value of a renumbered or reversed slab band

Slab bands carry no orientation and no order of their components: their biangle values are kept
when the components are renumbered and reversed, the ends being renumbered along. So the value
depends only on the framed points.
-/

noncomputable section

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

namespace QuantumTrace

variable {n m a l a' l' : ℕ} {R : Type*} [CommRing R] (ω : Rˣ)
  {σ : Fin a ≃ Fin a'} {τ : Fin l ≃ Fin l'} {r : Fin a → Bool} {r' : Fin l → Bool}
  {e : Fin a' × Fin 2 ≃ Fin n ⊕ Fin m}

/-- A renumbered and reversed band has a code with the same crossings and turns. -/
theorem IsSlabCode.exists_relabel
    {p : (Fin a' ⊕ Fin l' → ℝ → E) × (Fin a' ⊕ Fin l' → ℝ → E)}
    {x : VirtualTangleDiagram (n + m) × ℤ} (hx : IsSlabCode e p x) :
    ∃ D', IsSlabCode ((relabelEnd σ r).trans e)
        (relabelCurve σ τ r r' p.1, relabelCurve σ τ r r' p.2) (D', x.2) ∧
      x.1.toUnorientedVirtualTangleDiagram.IsIso D'.toUnorientedVirtualTangleDiagram := by
  obtain ⟨γ, W, h, hp, hD, hF⟩ := hx
  have hi : (h.relabel (σ := σ) (τ := τ) (r := r) (r' := r')).tangle.image = h.tangle.image :=
    h.image_tangle_relabel
  obtain ⟨D', hD'⟩ := (hD.1.of_image_eq hi.symm).exists_isProjectionOf
  exact ⟨D', ⟨_, _, h.relabel, hp.relabel, hD', Tangle.HasTurns.relabel
    (T := (h.relabel (σ := σ) (τ := τ) (r := r) (r' := r')).tangle) (T' := h.tangle)
    σ τ r r' hF⟩, hD.isIso_of_image_eq hD' hi.symm⟩

/-- Renumbering and reversing the components keeps the value of a slab band. -/
theorem slabValue_relabel {γ W : Fin a' ⊕ Fin l' → ℝ → E} (h : IsSlabBand e γ W) :
    slabValue ω ((relabelEnd σ r).trans e)
        (relabelCurve σ τ r r' γ, relabelCurve σ τ r r' W) = slabValue ω e (γ, W) := by
  obtain ⟨x, hx⟩ := h.exists_isSlabCode
  obtain ⟨D', hD', hi⟩ := hx.exists_relabel (σ := σ) (τ := τ) (r := r) (r' := r')
  rw [hD'.slabValue_eq ω, hx.slabValue_eq ω, biangleMatrix_eq_of_isIso ω hi]

/-- The value of a slab band depends only on its framed points. -/
theorem slabValue_eq_of_framedPoints_eq {γ W : Fin a' ⊕ Fin l' → ℝ → E} (h : IsSlabBand e γ W)
    {e' : Fin a × Fin 2 ≃ Fin n ⊕ Fin m} {γ' W' : Fin a ⊕ Fin l → ℝ → E}
    (h' : IsSlabBand e' γ' W') (hpts : slabFramedPoints γ W = slabFramedPoints γ' W') :
    slabValue ω e (γ, W) = slabValue ω e' (γ', W') := by
  obtain ⟨σ, τ, r, r', rfl, hh⟩ := h.exists_relabel_of_framedPoints_eq h' hpts
  rw [← slabValue_relabel ω (σ := σ) (τ := τ) (r := r) (r' := r') h,
    slabValue_eq_of_homotopic ω hh]

end QuantumTrace

end Canon
