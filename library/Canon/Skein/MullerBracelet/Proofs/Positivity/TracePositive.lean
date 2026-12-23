/-
The trace of stacked strands has positive coefficients.
-/
import Canon.Skein.MullerBracelet.Proofs.Positivity.ArcStack
import Canon.Skein.MullerBracelet.Proofs.Positivity.LoopStack

/-!
# Positive coefficients of the trace of stacked strands

The state sum of a diagram in normal position whose strands pass one above the other in every
triangle has coefficients in every subsemiring with the powers of the parameter.

## Main results

* `FurtherProofs.repr_mem_of_isBelow`
* `FurtherProofs.exists_positiveTrace`
-/

noncomputable section

open Set Function Canon Canon.Skein Canon.TriangleGluing Canon.BasedQuantumTorus
  Canon.IdealTriangulation MulOpposite
open scoped Manifold TensorProduct

namespace FurtherProofs

variable {S : Canon.MarkedSurface} {G : SurfaceGluing S} {T : IdealTriangulation S}
  {Tp : ∀ k, IdealTriangulation (G.piece k)} {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges}

/-- **The trace of stacked strands.** Its coefficients lie in every subsemiring with the powers of
the parameter. -/
theorem repr_mem_of_isBelow {R : Type*} [CommRing R] {ω : Rˣ} {N : Subsemiring R}
    (hN : ∀ z : ℤ, ((ω ^ z : Rˣ) : R) ∈ N)
    {g : ∀ k, StatedSkeinAlgebra (G.piece k).puncturedOrientation ω⁻¹ →ₐ[R]
      ((Tp k).gluing.ChekhovFockAlgebra ω)ᵐᵒᵖ}
    {α : Canon.Skein.StatedTangle S.punctured}
    {β : ∀ k, Canon.Skein.Tangle (G.piece k).punctured}
    (hn : G.IsNormal Tp α.toTangle β) (htri : ∀ k, (G.piece k).IsIdealTriangle)
    (hG : G.IsCompatible T Tp π)
    (hcorner : ∀ k, (Tp k).HasCornerValues ω fun γ =>
      unop (g k (StatedSkeinAlgebra.mk (G.piece k).puncturedOrientation ω⁻¹ γ)))
    {r : ∀ k, Fin (β k).numArcs → ℤ} (hr : ∀ k, Injective (r k))
    (hsep : ∀ k i j, r k i < r k j → (β k).IsBelow i j)
    {x : T.gluing.ChekhovFockAlgebra ω}
    (hx : gluingMapPi ω T.gluing.skewAdjacency ω (fun k => (Tp k).gluing.skewAdjacency) π x =
      ∑ s ∈ G.compatibleStates α β, PiTensorProduct.tprod R fun k =>
        unop (g k (StatedSkeinAlgebra.mk (G.piece k).puncturedOrientation ω⁻¹ ⟨β k, s k⟩)))
    (a : Fin T.numEdges → ℤ) : (basis ω T.gluing.skewAdjacency).repr x a ∈ N := by
  classical
  have hd : ∀ k, (β k).IsEmbeddedDiagram := hn.isPreimage.isEmbeddedDiagram hn.isEmbeddedDiagram
  choose b hb using fun k i => exists_side_succ_of_ne (htri k) (Tp k) ((Tp k).endEdge (β k))
    (hn.endEdge_ne k i)
  let val := fun k (s : (β k).End → ℤˣ) =>
    unop (g k (StatedSkeinAlgebra.mk (G.piece k).puncturedOrientation ω⁻¹ ⟨β k, s⟩))
  -- in a triangle the strands are a product of corner arcs: a power of the parameter or zero
  have hval : ∀ k s, ∃ c ∈ N, val k s = c • monomial ω _ (signSum ((Tp k).endEdge (β k)) s) := by
    intro k s
    have hvert := fun i => (hd k).2.1 i
    have hinj : ∀ i, InjOn (fun t => ((β k).arc i t).proj.1) (Icc 0 1) := fun i _ h _ h' e =>
      ((hd k).2.2.2.2 i i _ h _ h' e).2
    obtain ⟨z, hz⟩ := exists_value_eq_zpow_smul_monomial (htri k) (Tp k) ω (g k) (hcorner k)
      ⟨β k, s⟩ (hn.numLoops_eq k) hinj hvert _ ((Tp k).endOnEdge_endEdge (β k)) _ (hb k) _ (hr k)
      (hsep k)
    refine ⟨_, N.mul_mem (hN z) (N.prod_mem fun i _ => ?_), hz⟩
    split_ifs
    exacts [N.zero_mem, N.one_mem]
  choose c hcN hc using hval
  rw [repr_eq_sum_ite_of_sum ω π hG.2.1 _ _ hx (fun s k => c k (s k)) _ fun s _ k => hc k (s k)]
  refine N.sum_mem fun s _ => ?_
  split_ifs
  exacts [N.prod_mem fun k _ => hcN k _, N.zero_mem]

open MarkedSurface in
/-- **The trace with positive coefficients.** The trace of a triangulation sends the links of each
edge to a power of `v` times the monomial of the shifted edge. On a coloured diagram made of arcs,
or of one curve, its coefficients lie in every subsemiring with the powers of `v`. -/
theorem exists_positiveTrace (B : ShiftBoxes S) (T : IdealTriangulation S) {k : Type} [CommRing k]
    [Nontrivial k] (v : kˣ) :
    ∃ μ : MullerAlgebra S k v →ₐ[k] (T.gluing.ChekhovFockAlgebra v⁻¹)ᵐᵒᵖ,
      Injective μ ∧ (∀ x, unop (μ x) ∈ T.gluing.balancedAlgebra v⁻¹) ∧
      (∀ i, ∃ z : ℤ, ∀ L, T.IsEdgeLink i L → μ (MullerAlgebra.mk k v L) =
        op (((v ^ z : kˣ) : k) •
          monomial v⁻¹ T.gluing.skewAdjacency (T.gluing.edgeVector i))) ∧
      ∀ N : Subsemiring k, (∀ z : ℤ, ((v ^ z : kˣ) : k) ∈ N) →
        ∀ (D : CurveDiagram S) (hD : D.IsCrossingless) c, B.HasNormalColour T D c →
          (D.numCurves = 1 ∨ ∀ i, D.isArc i = true) → ∀ a,
            (basis v⁻¹ T.gluing.skewAdjacency).repr
              (unop (μ (MullerAlgebra.mk k v hD.flatLink))) a ∈ N := by
  obtain ⟨f, hf⟩ := QuantumTrace.exists_isQuantumTrace (ω := v⁻¹) T
  have htrace := MullerAlgebra.exists_balancedTrace B T (B.shiftHom v) (fun _ _ _ H => by
    rw [B.shiftHom_mk, B.shiftValue_eq_smul_mk_of_order v H]
    exact ⟨_, rfl⟩) hf (fun _ => hf.apply_badArc_eq_zero)
      fun _ => exists_value_eq_smul_monomial_endEdge
  obtain ⟨G, Tp, π, g, φ, μ, htri, hG, hcorner, hsum, hinj, hbal, hval⟩ := htrace
  refine ⟨μ, hinj, hbal, fun i => ?_, fun N hN D hD c hc hone a => ?_⟩
  · -- an edge is an arc, whose coefficient at the lead is a power of `v`
    obtain ⟨u, hu⟩ := MullerAlgebra.exists_value_of_isEdgeLink B htri hG μ
      (fun α => φ (StatedSkeinAlgebra.mk S.puncturedOrientation (v⁻¹)⁻¹ α))
      (fun α α' h => by rw [StatedSkeinAlgebra.mk_eq_of_isIsotopic h])
      (fun D hD h H => let ⟨z, e⟩ := hval D hD h H; ⟨_, Units.isUnit (v ^ z), e⟩)
      (fun α β hp hn hloop j hj τ hτ =>
        hn.exists_isUnit_eq_smul_monomial_of_turnsTwice htri hG hcorner hsum hp hloop hj hτ) i
    by_cases hex : ∃ L, T.IsEdgeLink i L
    swap
    · exact ⟨0, fun L hL => absurd ⟨L, hL⟩ hex⟩
    obtain ⟨L, hL⟩ := hex
    obtain ⟨⟨hone, hirr, hends⟩, -⟩ := id hL
    obtain ⟨c, hD, h, H, α, hi, hp, hc⟩ := ShiftBoxes.exists_hasNormalColour (B := B) (T := T) hirr
    obtain ⟨G', Tp', π', β', htri', hG', hn'⟩ := hc.exists_isNormal
    obtain ⟨β, hn⟩ := hn'.exists_isNormal_of_isCompatible htri' hG' htri hG
    obtain ⟨z, hz⟩ := hval _ hD h H
    obtain ⟨y, hy⟩ := hn.exists_repr_eq_zpow_of_forall_state_eq (g := g) htri hG hcorner hp hc
      (hsum α β hn.isPreimage)
    have key := congrArg (fun x => (basis v⁻¹ T.gluing.skewAdjacency).repr (unop x)
      fun e => ((1 : ℤˣ) : ℤ) * T.gluing.edgeSum (fun l => (c l : ℤ)) e) (hu L hL)
    simp only [Link.mk_eq_mk_flatLink hone hirr.1 hends, hz,
      StatedSkeinAlgebra.mk_eq_of_isIsotopic hi, MulOpposite.unop_op, map_smul,
      Finsupp.smul_apply, hy, basis_repr_monomial, smul_eq_mul, Finsupp.single_apply, inv_zpow',
      ← Units.val_mul, ← zpow_add] at key
    split_ifs at key with he
    · exact ⟨z - y, fun L' hL' => by rw [hu L' hL', sub_eq_add_neg, key, mul_one]⟩
    · exact absurd (key.trans (mul_zero _)) (Units.ne_zero _)
  · obtain ⟨hD', h, H, α, hi, hp, hc⟩ := hc
    obtain ⟨G', Tp', π', β', htri', hG', hn'⟩ := hc.exists_isNormal
    obtain ⟨β, hn⟩ := hn'.exists_isNormal_of_isCompatible htri' hG' htri hG
    obtain ⟨z, hz⟩ := hval D hD h H
    have hω : ∀ z : ℤ, (((v⁻¹) ^ z : kˣ) : k) ∈ N := fun z => by
      rw [inv_zpow']
      exact hN _
    have hloops : Fintype.card (ShiftBoxes.LoopIndex hD'.flatLink) = α.numLoops := hi.numLoops_eq
    have harcs : Fintype.card (ShiftBoxes.ArcIndex hD'.flatLink) = α.numArcs := numArcs_eq hi
    rw [hz, StatedSkeinAlgebra.mk_eq_of_isIsotopic hi, map_smul, Finsupp.smul_apply, smul_eq_mul]
    refine N.mul_mem (hN z) ?_
    by_cases harc : ∀ i, D.isArc i = true
    · have : IsEmpty (ShiftBoxes.LoopIndex hD'.flatLink) :=
        ⟨fun i => Bool.false_ne_true (i.2.symm.trans (harc i.1))⟩
      obtain ⟨α', β', r, y, hy, hn', hr, hsep⟩ := exists_isBelow_of_arcs (v⁻¹)⁻¹ hp hn htri hG
        (hloops.symm.trans (Fintype.card_eq_zero))
      rw [hy, map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
      exact N.mul_mem (by rw [inv_inv]; exact hN y)
        (repr_mem_of_isBelow (g := g) hω hn' htri hG hcorner hr hsep (hsum α' β' hn'.isPreimage) a)
    · have hone' := hone.resolve_right harc
      have : Subsingleton (Fin hD'.flatLink.numCurves) :=
        Fin.subsingleton_iff_le_one.2 hone'.le
      push Not at harc
      obtain ⟨i, hi⟩ := harc
      obtain ⟨α', β', r, hα', hn', hr, hsep⟩ := exists_isBelow_of_loop hn htri hG hc
        (harcs.symm.trans (Fintype.card_eq_zero_iff.2 ⟨fun j =>
          hi (Subsingleton.elim j.1 i ▸ j.2)⟩))
        (hloops.symm.trans (Fintype.card_eq_one_iff.2 ⟨⟨i, eq_false_of_ne_true hi⟩, fun j =>
          Subtype.ext (Subsingleton.elim j.1 i)⟩))
      rw [StatedSkeinAlgebra.mk_eq_of_isIsotopic hα']
      exact repr_mem_of_isBelow (g := g) hω hn' htri hG hcorner hr hsep
        (hsum α' β' hn'.isPreimage) a

end FurtherProofs

end
