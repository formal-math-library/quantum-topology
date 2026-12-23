import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.KeyInequality
import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.StateExponents.StatePlaces
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.LeadingTerm.CornerGeneration
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.LeadingTerm.StateSum
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.LeadingTerm.StateWeight

/-!
# The exponents of the trace of a normal diagram

A state of the pieces of a diagram in normal position with all signs `+` that has a non-zero
value has, face by face, at least the positions of a state without bad arcs with as many negative
ends on each side. So the exponents of the trace of the diagram are its crossing numbers less
twice the numbers of negative places of dominated signings, to which the key inequality applies.

## Main results

* `Canon.SurfaceGluing.IsNormal.exists_isDominatedSigning_of_repr_ne_zero`
-/

noncomputable section

open scoped TensorProduct Manifold

namespace Canon

open Skein BasedQuantumTorus MulOpposite TriangleGluing IdealTriangulation Finset

namespace SurfaceGluing

variable {S : MarkedSurface} {G : SurfaceGluing S} {T : IdealTriangulation S}
  {Tp : ∀ k, IdealTriangulation (G.piece k)} {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges}
  {R : Type*} [CommRing R] {ω : Rˣ}
  {g : ∀ k, StatedSkeinAlgebra (G.piece k).puncturedOrientation ω⁻¹ →ₐ[R]
    ((Tp k).gluing.ChekhovFockAlgebra ω)ᵐᵒᵖ}
  {α : StatedTangle S.punctured} {β : ∀ k, Skein.Tangle (G.piece k).punctured}
  {c : Fin T.numFaces × Fin 3 → ℕ}

open scoped Classical in
/-- **The exponents of a normal diagram come from dominated signings**: an exponent of the trace
with non-zero coefficient is the crossing numbers less twice the numbers of negative places of a
dominated signing. -/
theorem IsNormal.exists_isDominatedSigning_of_repr_ne_zero (hn : G.IsNormal Tp α.toTangle β)
    (htri : ∀ k, (G.piece k).IsIdealTriangle) (hG : G.IsCompatible T Tp π)
    (hcorner : ∀ k, (Tp k).HasCornerValues ω fun γ =>
      unop (g k (StatedSkeinAlgebra.mk (G.piece k).puncturedOrientation ω⁻¹ γ)))
    (hα : α.IsPlus) (hc : T.IsNormalWithColour α.toTangle c)
    {x : T.gluing.ChekhovFockAlgebra ω}
    (hx : gluingMapPi ω T.gluing.skewAdjacency ω (fun k => (Tp k).gluing.skewAdjacency) π x =
      ∑ s ∈ G.compatibleStates α β, PiTensorProduct.tprod R fun k =>
        unop (g k (StatedSkeinAlgebra.mk (G.piece k).puncturedOrientation ω⁻¹ ⟨β k, s k⟩)))
    {a : Fin T.numEdges → ℤ} (ha : (basis ω T.gluing.skewAdjacency).repr x a ≠ 0) :
    ∃ (M M' : Fin T.numFaces × Fin 3 → ℕ → Prop) (k : Fin T.numEdges → ℕ),
      T.gluing.IsDominatedSigning c M M' ∧
      (∀ h, k (T.gluing.side h.1 h.2) = ((range (sideCount c h)).filter (M h)).card) ∧
      a = fun e => T.gluing.edgeSum (fun l => (c l : ℤ)) e - 2 * k e := by
  obtain ⟨P⟩ := hn.nonempty_sideCoordinates htri hG hc
  have hcd := hc.isCornerData
  have hβd : ∀ j, (β j).IsEmbeddedDiagram :=
    SurfaceGluing.IsPreimage.isEmbeddedDiagram hn.isPreimage hn.isEmbeddedDiagram
  choose b hb using fun k i =>
    exists_side_succ_of_ne (htri k) (Tp k) ((Tp k).endEdge (β k)) (hn.endEdge_ne k i)
  choose v hv using fun (s : ∀ k, (β k).End → ℤˣ) k => exists_value_eq_smul_monomial_endEdge
    (htri k) (Tp k) (g k) (hcorner k) ⟨β k, s k⟩
  obtain ⟨s, hs, hne, hey⟩ := exists_of_repr_ne_zero_of_sum ω π hG.2.1
    (G.compatibleStates α β) _ hx v (fun s k => signSum ((Tp k).endEdge (β k)) (s k))
    (fun s _ k => hv s k) ha
  have hs := (Finset.mem_filter.1 hs).2
  have hval : ∀ k,
      unop (g k (StatedSkeinAlgebra.mk (G.piece k).puncturedOrientation ω⁻¹ ⟨β k, s k⟩)) ≠ 0 :=
    fun k h => hne k <| by
      have e := congrArg (fun y => (basis ω (Tp k).gluing.skewAdjacency).repr y
        (signSum ((Tp k).endEdge (β k)) (s k))) ((hv s k).symm.trans h)
      simpa [map_smul, basis_repr_monomial] using e
  choose s' hgood hdom using fun k => IdealTriangulation.exists_dominating_state_of_value_ne_zero
    (htri k) (Tp k) ω (g k) (hcorner k) (β k) (hβd k) (hn.numLoops_eq k) (b k) (hb k)
    (fun p => (P.placeIndex ⟨k, p⟩ : ℤ))
    (fun p q he h => Int.ofNat_lt.2 (P.placeIndex_lt htri he h)) (s k) (hval k)
  set M := P.negativePlaces s with hMdef
  set M' := P.negativePlaces s' with hM'def
  have hD : T.gluing.IsDominatedSigning c M M' :=
    { glue := P.negativePlaces_glue s hn hs hcd
      boundary := fun l hl p _ => P.not_negativePlaces_of_isBoundarySide s hn hG hα hs l hl p
      out_of_in := fun l j hj ⟨hq, hin⟩ => by
        have hp : j < sideCount c l := by rw [sideCount]; omega
        obtain ⟨e₁, e₂⟩ := place_nextSide_eq P.place b hb P.exists_shift P.opp ⟨j, hp⟩ ⟨_, hq⟩ hj
          (by simp only; have := TriangleGluing.sideCount_nextSide (c := c) l; omega)
        dsimp only at hin
        rw [e₂] at hin
        refine ⟨hp, (Int.units_eq_one_or _).resolve_left fun h1 => hgood _ _ ⟨hin, ?_⟩⟩
        rw [e₁] at h1
        exact h1
      card_eq := fun l => by
        rw [hMdef, hM'def, P.card_negativePlaces, P.card_negativePlaces]
        exact (hdom _ (P.edge l.1 l.2)).1
      sum_le := fun l => by
        rw [hMdef, hM'def, P.sum_negativePlaces s l fun q => q,
          P.sum_negativePlaces s' l fun q => q]
        exact Int.ofNat_le.1 (by push_cast; exact (hdom _ (P.edge l.1 l.2)).2.1)
      eq_of_sum_eq := fun l h q hq => by
        rw [hMdef, hM'def, P.sum_negativePlaces s l fun q => q,
          P.sum_negativePlaces s' l fun q => q] at h
        have e := (hdom _ (P.edge l.1 l.2)).2.2 (by exact_mod_cast h) (P.place l ⟨q, hq⟩).1
          (P.place l ⟨q, hq⟩).2
        rw [hMdef, hM'def, P.negativePlaces_iff s l ⟨q, hq⟩, P.negativePlaces_iff s' l ⟨q, hq⟩, e] }
  refine ⟨M, M', fun e => ((range (sideCount c (T.gluing.exists_side_eq e).choose)).filter
    (M (T.gluing.exists_side_eq e).choose)).card, hD, fun h => ?_, funext fun e => ?_⟩
  · exact hD.card_negative_eq_of_side_eq hcd (T.gluing.exists_side_eq _).choose_spec.symm
  · set h := (T.gluing.exists_side_eq e).choose
    have he : T.gluing.side h.1 h.2 = e := (T.gluing.exists_side_eq e).choose_spec
    have e₁ := P.exponent_eq s hey h
    have e₂ : T.gluing.edgeSum (fun l => (c l : ℤ)) (T.gluing.side h.1 h.2) = sideCount c h := by
      rw [edgeSum_side hcd h, sideCount]
      exact (Nat.cast_add _ _).symm
    rw [he] at e₁ e₂
    rw [e₁, e₂]

end SurfaceGluing

end Canon

end
