import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.FaceCorrespondence
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.FaceTensor
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.LeadingTerm.StateSum
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.StateValue
import Canon.Other.Proofs.Lemmas.Skein.StatedCharacter.GluedSigns
import Canon.Other.Proofs.Skein.QuantumTrace.Axioms

/-!
# State sums are balanced

Compatible states give the two edges over an edge of the surface the same sum of signs. So state
sums of values that are multiples of the balanced monomials of these sums come from the balanced
algebra.
-/

noncomputable section

open Set
open scoped Manifold TensorProduct

namespace Canon

open Skein BasedQuantumTorus

namespace SurfaceGluing

variable {S : MarkedSurface} {G : SurfaceGluing S} {T : IdealTriangulation S}
  {Tp : ∀ k, IdealTriangulation (G.piece k)} {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges}

/-- Two different edges of the pieces over one edge have over each of its points one point each,
on the boundary. -/
lemma IsCompatible.exists_point_over (hG : G.IsCompatible T Tp π) {k k' : Fin G.numPieces}
    {e : Fin (Tp k).numEdges} {e' : Fin (Tp k').numEdges}
    (hne : (⟨k, e⟩ : Σ j, Fin (Tp j).numEdges) ≠ ⟨k', e'⟩) (he : π k e = π k' e')
    {z : (G.piece k).punctured} (hz : (z : (G.piece k).carrier) ∈ ((Tp k).edge e).inner) :
    ∃ w : (G.piece k').punctured, (w : (G.piece k').carrier) ∈ ((Tp k').edge e').inner ∧
      G.proj k' w = G.proj k z ∧ (𝓡∂ 2).IsBoundaryPoint w ∧
      ∀ w' : (G.piece k').punctured, (w' : (G.piece k').carrier) ∈ ((Tp k').edge e').inner →
        G.proj k' w' = G.proj k z → w' = w := by
  have hy : (G.proj k z : S.carrier) ∈ (T.edge (π k' e')).inner :=
    he ▸ (hG.1 k e).subset ⟨z, hz, rfl⟩
  obtain ⟨w, hw, hwz⟩ := (hG.1 k' e').symm.subset hy
  have hwz' : G.proj k' w = G.proj k z := Subtype.ext hwz
  have hdiff : ∀ w' : (G.piece k').punctured,
      (w' : (G.piece k').carrier) ∈ ((Tp k').edge e').inner →
      (⟨k', w'⟩ : Σ j, (G.piece j).punctured) ≠ ⟨k, z⟩ := by
    intro w' hw' h
    obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 h
    obtain rfl := eq_of_heq h'
    refine ((Tp k').edge_disjoint fun h => hne ?_).notMem_of_mem_left hz hw'
    rw [h]
  have hc : ∃ c, (G.proj k z : S.carrier) ∈ (G.cutArc c).inner := by
    by_contra hn
    push Not at hn
    exact hdiff w hw (G.injective_off_cut ⟨k', w⟩ ⟨k, z⟩ hwz' (by rw [hwz']; exact hn))
  obtain ⟨h2, hbd⟩ := G.fibre_cut _ hc
  refine ⟨w, hw, hwz', ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.2
    (hbd ⟨k', w⟩ hwz'), fun w' hw' hwz'' => ?_⟩
  obtain ⟨a, b, -, hab⟩ := Set.ncard_eq_two.1 h2
  have hmem : ∀ x : Σ j, (G.piece j).punctured, G.proj x.1 x.2 = G.proj k z → x = a ∨ x = b :=
    fun x hx => hab.subset hx
  by_contra hn
  have hww : (⟨k', w'⟩ : Σ j, (G.piece j).punctured) ≠ ⟨k', w⟩ := fun h =>
    hn (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
  rcases hmem ⟨k, z⟩ rfl with h₀ | h₀ <;> rcases hmem ⟨k', w⟩ hwz' with h₁ | h₁ <;>
    rcases hmem ⟨k', w'⟩ hwz'' with h₂ | h₂ <;>
    first
    | exact hdiff w hw (h₁.trans h₀.symm)
    | exact hdiff w' hw' (h₂.trans h₀.symm)
    | exact hww (h₂.trans h₁.symm)

/-- Compatible states give edges over the same edge the same sum of signs. -/
theorem IsCompatible.signSum_eq (hG : G.IsCompatible T Tp π) {α : StatedTangle S.punctured}
    {β : ∀ k, Tangle (G.piece k).punctured} (hβ : G.IsPreimage α.toTangle β)
    {s : ∀ k, (β k).End → ℤˣ} (hs : G.IsCompatibleState α β s) {k k' : Fin G.numPieces}
    {onEdge : ∀ j, (β j).End → Fin (Tp j).numEdges}
    (hon : ∀ j p i, (Tp j).EndOnEdge (β j) p i ↔ onEdge j p = i)
    {e : Fin (Tp k).numEdges} {e' : Fin (Tp k').numEdges} (he : π k e = π k' e') :
    signSum (onEdge k) (s k) e = signSum (onEdge k') (s k') e' := by
  classical
  by_cases hne : (⟨k, e⟩ : Σ j, Fin (Tp j).numEdges) = ⟨k', e'⟩
  · obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 hne
    rw [eq_of_heq h]
  have partner : ∀ {k k' : Fin G.numPieces} {e : Fin (Tp k).numEdges}
      {e' : Fin (Tp k').numEdges}, (⟨k, e⟩ : Σ j, Fin (Tp j).numEdges) ≠ ⟨k', e'⟩ →
      π k e = π k' e' → ∀ p : (β k).End, (Tp k).EndOnEdge (β k) p e →
      ∃ q : (β k').End, (Tp k').EndOnEdge (β k') q e' ∧
        G.thickProj k' ((β k').endPoint q).proj = G.thickProj k ((β k).endPoint p).proj := by
    intro k k' e e' hne he p hp
    obtain ⟨w, hw, hwp, hwb, -⟩ := hG.exists_point_over hne he hp
    obtain ⟨x, hx1, hx⟩ := exists_framedProj_eq_over (G.framedProj k ((β k).endPoint p)) k' w
      (show G.proj k' w = (G.framedProj k ((β k).endPoint p)).proj.1 from hwp)
    have hxw : x.proj.1 = w := congrArg Prod.fst hx1
    have hmem : x ∈ (β k').support := by
      rw [hβ k', mem_preimage, hx]
      exact (hβ k).subset ((β k).endPoint_mem_support p)
    obtain ⟨q, hq⟩ := (β k').exists_endPoint_of_mem_support hmem (hxw.symm ▸ hwb)
    refine ⟨q, ?_, ?_⟩
    · show (((β k').endPoint q).proj.1 : (G.piece k').carrier) ∈ _
      rw [hq, hxw]
      exact hw
    · rw [hq]
      exact congrArg (·.proj) hx
  have unique : ∀ {k k' : Fin G.numPieces} {e : Fin (Tp k).numEdges}
      {e' : Fin (Tp k').numEdges}, (⟨k, e⟩ : Σ j, Fin (Tp j).numEdges) ≠ ⟨k', e'⟩ →
      π k e = π k' e' → ∀ p : (β k).End, (Tp k).EndOnEdge (β k) p e → ∀ q q' : (β k').End,
      (Tp k').EndOnEdge (β k') q e' → (Tp k').EndOnEdge (β k') q' e' →
      G.thickProj k' ((β k').endPoint q).proj = G.thickProj k ((β k).endPoint p).proj →
      G.thickProj k' ((β k').endPoint q').proj = G.thickProj k ((β k).endPoint p).proj →
      q = q' := by
    intro k k' e e' hne he p hp q q' hq hq' h h'
    obtain ⟨w, -, -, -, hu⟩ := hG.exists_point_over hne he hp
    exact (β k').endPoint_injective (Prod.ext
      ((hu _ hq (congrArg Prod.fst h)).trans (hu _ hq' (congrArg Prod.fst h')).symm)
      ((congrArg (fun y : S.punctured × ℝ => y.2) (h.trans h'.symm))))
  choose f hf hfp using partner hne he
  refine Finset.sum_bij (fun p hp => f p ((hon _ _ _).2 (Finset.mem_filter.1 hp).2))
    (fun p hp => Finset.mem_filter.2 ⟨Finset.mem_univ _, (hon _ _ _).1 (hf _ _)⟩)
    (fun p hp p' hp' h => ?_) (fun q hq => ?_) (fun p hp => ?_)
  · refine unique (Ne.symm hne) he.symm _ (hf p ((hon _ _ _).2 (Finset.mem_filter.1 hp).2)) p p'
      ((hon _ _ _).2 (Finset.mem_filter.1 hp).2) ((hon _ _ _).2 (Finset.mem_filter.1 hp').2)
        (hfp _ _).symm ?_
    rw [h]
    exact (hfp _ _).symm
  · obtain ⟨p, hp, hpq⟩ :=
      partner (Ne.symm hne) he.symm q ((hon _ _ _).2 (Finset.mem_filter.1 hq).2)
    exact ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ _, (hon _ _ _).1 hp⟩,
        unique hne he p hp _ q (hf _ _)
      ((hon _ _ _).2 (Finset.mem_filter.1 hq).2) (hfp _ _) hpq.symm⟩
  · exact congrArg Units.val (hs.1 k p k' _ (hfp _ _).symm)

/-- State sums of multiples of the balanced monomials of the sums of signs come from the balanced
algebra. -/
theorem IsCompatible.stateValue_mem_map_balancedAlgebra {R : Type*} [CommRing R] {ω : Rˣ}
    (hG : G.IsCompatible T Tp π)
    {v : ∀ k, StatedTangle (G.piece k).punctured → (Tp k).gluing.ChekhovFockAlgebra ω}
    (onEdge : ∀ k (a : Tangle (G.piece k).punctured), a.End → Fin (Tp k).numEdges)
    (hon : ∀ k a p i, (Tp k).EndOnEdge a p i ↔ onEdge k a p = i)
    (hv : ∀ k a, v k a = 0 ∨
      (Tp k).gluing.IsBalanced (signSum (onEdge k a.toTangle) a.state) ∧
      v k a ∈ Submodule.span R {monomial ω (Tp k).gluing.skewAdjacency
        (signSum (onEdge k a.toTangle) a.state)})
    {α : StatedTangle S.punctured} {β : ∀ k, Tangle (G.piece k).punctured}
    (hβ : G.IsPreimage α.toTangle β) :
    G.stateValue R v α β ∈ (T.gluing.balancedAlgebra ω).toSubmodule.map
      (gluingMapPi ω T.gluing.skewAdjacency ω (fun k => (Tp k).gluing.skewAdjacency) π) := by
  classical
  obtain ⟨φ, hφ⟩ := hG.exists_face_equiv
  refine Submodule.sum_mem _ fun s hs => ?_
  simp only [compatibleStates, Finset.mem_filter, Finset.mem_univ, true_and] at hs
  by_cases h0 : ∃ k, v k ⟨β k, s k⟩ = 0
  · obtain ⟨k, hk⟩ := h0
    rw [(PiTensorProduct.tprod R).map_coord_zero k hk]
    exact Submodule.zero_mem _
  push Not at h0
  exact T.gluing.tprod_mem_map_balancedAlgebra ω φ (fun k f => (hφ k f).2)
    (fun k k' e e' he => hG.signSum_eq hβ hs (fun j => hon j (β j)) he)
    (fun k => ((hv k _).resolve_left (h0 k)).1) fun k => ((hv k _).resolve_left (h0 k)).2

end SurfaceGluing

end Canon

end
