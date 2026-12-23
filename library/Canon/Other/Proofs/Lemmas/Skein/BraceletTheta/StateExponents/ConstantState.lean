import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.FanArcs
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.PlaceSigns
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.LeadingTerm.CornerGeneration
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.LeadingTerm.NormalTrace
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.LeadingTerm.StateSum

/-!
# The constant states of a normal diagram

Only the constant state reaches the crossing numbers of a diagram in normal position, or their
negatives. When all ends of the diagram carry that sign the coefficient there is a power of the
parameter. For a diagram without arcs this holds for both signs.

## Main results

* `Canon.SurfaceGluing.IsNormal.exists_repr_eq_zpow_of_forall_state_eq`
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

/-- **The coefficient of a constant state**: if all ends of a normal diagram have the sign `ε`,
the coefficient of the trace at `ε` times the crossing numbers is a power of the parameter. -/
theorem IsNormal.exists_repr_eq_zpow_of_forall_state_eq (hn : G.IsNormal Tp α.toTangle β)
    (htri : ∀ k, (G.piece k).IsIdealTriangle) (hG : G.IsCompatible T Tp π)
    (hcorner : ∀ k, (Tp k).HasCornerValues ω fun γ =>
      unop (g k (StatedSkeinAlgebra.mk (G.piece k).puncturedOrientation ω⁻¹ γ)))
    {ε : ℤˣ} (hε : ∀ q, α.state q = ε) (hc : T.IsNormalWithColour α.toTangle c)
    {x : T.gluing.ChekhovFockAlgebra ω}
    (hx : gluingMapPi ω T.gluing.skewAdjacency ω (fun k => (Tp k).gluing.skewAdjacency) π x =
      ∑ s ∈ G.compatibleStates α β, PiTensorProduct.tprod R fun k =>
        unop (g k (StatedSkeinAlgebra.mk (G.piece k).puncturedOrientation ω⁻¹ ⟨β k, s k⟩))) :
    ∃ z : ℤ, (basis ω T.gluing.skewAdjacency).repr x
      (fun e => (ε : ℤ) * T.gluing.edgeSum (fun l => (c l : ℤ)) e) = ((ω ^ z : Rˣ) : R) := by
  classical
  obtain ⟨P⟩ := hn.nonempty_sideCoordinates htri hG hc
  have hcd := hc.isCornerData
  have hβd : ∀ j, (β j).IsEmbeddedDiagram :=
    SurfaceGluing.IsPreimage.isEmbeddedDiagram hn.isPreimage hn.isEmbeddedDiagram
  choose z hz using fun k => exists_value_const_eq_zpow_smul_monomial (htri k) (Tp k) ω (g k)
    (hcorner k) (β k) (hβd k) (hn.numLoops_eq k) (hn.endEdge_ne k) (ε := ε)
    fun u hu p q hpq hlt hgap hu' => by
      have := (G.piece k).secondCountableTopology_carrier
      have : LocallyCompactSpace (G.piece k).punctured :=
        (G.piece k).punctured.isOpen.locallyCompactSpace
      obtain ⟨z, hz⟩ := StatedTangle.exists_zpow_mk_withEndHeights_swap_of_eq (R := R)
        (o := (G.piece k).puncturedOrientation) (A := ω⁻¹)
        (⟨β k, fun _ => ε⟩ : StatedTangle _) (hβd k) hu hpq hlt hgap hu' rfl
      exact ⟨-z, by rw [zpow_neg, ← inv_zpow]; exact hz⟩
  choose v hv using fun (s : ∀ k, (β k).End → ℤˣ) k => exists_value_eq_smul_monomial_endEdge
    (htri k) (Tp k) (g k) (hcorner k) ⟨β k, s k⟩
  let s₀ : ∀ k, (β k).End → ℤˣ := fun _ _ => ε
  have hs₀ : s₀ ∈ G.compatibleStates α β :=
    mem_filter.2 ⟨mem_univ _, fun _ _ _ _ _ => rfl, fun _ _ q _ => (hε q).symm⟩
  -- over a side of a face stand the ends on its edge
  have hcount : ∀ l, ∀ s : ∀ k, (β k).End → ℤˣ,
      signSum ((Tp (P.piece l.1)).endEdge (β (P.piece l.1))) (s (P.piece l.1)) (P.edge l.1 l.2) =
        ∑ i, ((s (P.piece l.1) (P.place l i).1 : ℤˣ) : ℤ) := fun l s => by
    rw [signSum, Finset.sum_subtype _ (p := fun p =>
      (Tp (P.piece l.1)).endEdge (β (P.piece l.1)) p = P.edge l.1 l.2) (fun p => by simp),
      ← Equiv.sum_comp (P.place l)]
  have hside : ∀ l, T.gluing.edgeSum (fun a => (c a : ℤ)) (π _ (P.edge l.1 l.2)) =
      sideCount c l := fun l => by
    rw [P.π_edge]
    exact (edgeSum_side hcd l).trans (by rw [sideCount]; push_cast; rfl)
  have hex₀ : ∀ k, signSum ((Tp k).endEdge (β k)) (s₀ k) =
      (fun e => (ε : ℤ) * T.gluing.edgeSum (fun a => (c a : ℤ)) e) ∘ π k := fun k =>
        funext fun e => by
    obtain ⟨f, rfl⟩ := P.piece.surjective k
    obtain ⟨n, rfl⟩ := (P.edge f).surjective e
    rw [hcount (f, n), Function.comp_apply, hside (f, n)]
    simp [s₀, mul_comm]
  refine ⟨∑ k, z k, ?_⟩
  rw [repr_eq_sum_ite_of_sum ω π hG.2.1 (G.compatibleStates α β) _ hx v
      (fun s k => signSum ((Tp k).endEdge (β k)) (s k)) (fun s _ k => hv s k),
    sum_eq_single_of_mem s₀ hs₀ (fun s hs hne => if_neg fun hey => hne ?_), if_pos hex₀]
  · have hpow : ∀ u : Finset (Fin G.numPieces), ω ^ (∑ k ∈ u, z k) = ∏ k ∈ u, ω ^ z k := fun u => by
      induction u using Finset.induction with
      | empty => simp
      | insert a u ha ih => rw [sum_insert ha, prod_insert ha, zpow_add, ih]
    rw [hpow, Units.coe_prod]
    refine prod_congr rfl fun k _ => ?_
    have e := congrArg (fun y => (basis ω (Tp k).gluing.skewAdjacency).repr y
      (signSum ((Tp k).endEdge (β k)) (s₀ k))) ((hv s₀ k).symm.trans (hz k))
    simpa [map_smul, basis_repr_monomial, s₀] using e
  · funext k p
    obtain ⟨l, i, hi⟩ := exists_place P.place k p
    obtain ⟨rfl, hp⟩ := Sigma.mk.inj hi
    obtain rfl := eq_of_heq hp
    have h := congrFun (hey (P.piece l.1)) (P.edge l.1 l.2)
    rw [hcount l, Function.comp_apply, hside l] at h
    by_contra hp
    have hlt : (∑ j, (ε : ℤ) * ((s (P.piece l.1) (P.place l j).1 : ℤˣ) : ℤ)) <
        ∑ _j : Fin (sideCount c l), (1 : ℤ) := by
      refine sum_lt_sum (fun j _ => ?_) ⟨i, mem_univ i, ?_⟩
      · rcases Int.units_eq_one_or ε with e | e <;>
          rcases Int.units_eq_one_or (s (P.piece l.1) (P.place l j).1) with e' | e' <;>
            simp [e, e']
      · rcases Int.units_eq_one_or ε with e | e <;>
          rcases Int.units_eq_one_or (s (P.piece l.1) (P.place l i).1) with e' | e' <;>
            simp [s₀, e, e'] at hp ⊢
    rw [← mul_sum, h, ← mul_assoc] at hlt
    simp [← Units.val_mul, Int.units_mul_self] at hlt

end SurfaceGluing

end Canon

end
