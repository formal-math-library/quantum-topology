import Canon.Other.Proofs.Lemmas.Skein.HeightExchange.EndHeights
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.EdgeLinkValue.TurnsTwiceState
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.LeadingTerm.SignedLead
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.LeadingTerm.SignedStateSum

/-!
# The trace of an arc that turns twice

An arc with positive ends in normal position that turns twice is, up to a unit, the arc raised
with monotone height. Its segments then lie one above the other and have one state without bad
arcs, so the trace is a unit multiple of the monomial of the crossing numbers.

## Main results

* `Canon.SurfaceGluing.IsNormal.exists_isUnit_eq_smul_monomial_of_turnsTwice`
-/

noncomputable section

open Set Function
open scoped TensorProduct Manifold

namespace Canon.SurfaceGluing

open Skein BasedQuantumTorus MulOpposite IdealTriangulation

variable {S : MarkedSurface} {G : SurfaceGluing S} {T : IdealTriangulation S}
  {Tp : ∀ k, IdealTriangulation (G.piece k)} {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges}
  {R : Type*} [CommRing R] {ω : Rˣ}
  {g : ∀ k, StatedSkeinAlgebra (G.piece k).puncturedOrientation ω⁻¹ →ₐ[R]
    ((Tp k).gluing.ChekhovFockAlgebra ω)ᵐᵒᵖ}

/-- The segments of an arc of injective height share no height inside. -/
lemma IsPreimage.height_ne_of_injOn {α : Tangle S.punctured}
    {β : ∀ k, Tangle (G.piece k).punctured} (h : G.IsPreimage α β) (hloop : α.numLoops = 0)
    {i : Fin α.numArcs} (hone : ∀ i', i' = i)
    (hinj : InjOn (fun t => (α.arc i t).proj.2) (Icc 0 1)) (k : Fin G.numPieces)
    {j j' : Fin (β k).numArcs} (hne : j ≠ j') {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hv : v ∈ Ioo (0 : ℝ) 1) : ((β k).arc j u).proj.2 ≠ ((β k).arc j' v).proj.2 := by
  intro e
  have hover : ∀ j, ∀ u ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1,
      (α.arc i t).proj.1 = G.proj k ((β k).arc j u).proj.1 ∧
        (α.arc i t).proj.2 = ((β k).arc j u).proj.2 := fun j u hu => by
    rcases (h k).subset (show (β k).arc j u ∈ (β k).support from
      .inr (mem_iUnion.2 ⟨j, mem_image_of_mem _ (Ioo_subset_Icc_self hu)⟩)) with hw | hw
    · obtain ⟨l, -⟩ := mem_iUnion.1 hw
      exact (Fin.cast hloop l).elim0
    · obtain ⟨i', t, ht, et⟩ := mem_iUnion.1 hw
      obtain rfl := hone i'
      exact ⟨t, ht, congrArg (fun z : FramedPoint S.punctured => z.proj.1) et,
        congrArg (fun z : FramedPoint S.punctured => z.proj.2) et⟩
  obtain ⟨s, hs, es, es'⟩ := hover j u hu
  obtain ⟨t, ht, et, et'⟩ := hover j' v hv
  obtain rfl := hinj hs ht (es'.trans (e.trans et'.symm))
  exact hne ((β k).isTangleBand.injective j j' u (Ioo_subset_Icc_self hu) v (Ioo_subset_Icc_self hv)
    (Prod.ext (eq_of_proj_eq_same (es.symm.trans et)
      (G.proj_mem_offCut_of_isInteriorPoint ((β k).isTangleBand.arc_interior j u hu))) e)).1

/-- **The value on an arc that turns twice**: the trace of a normal arc with positive ends that
turns twice is a unit multiple of the monomial of its crossing numbers. -/
theorem IsNormal.exists_isUnit_eq_smul_monomial_of_turnsTwice
    (hpiece : ∀ k, (G.piece k).IsIdealTriangle) (hG : G.IsCompatible T Tp π)
    (hcorner : ∀ k, (Tp k).HasCornerValues ω fun α =>
      unop (g k (StatedSkeinAlgebra.mk (G.piece k).puncturedOrientation ω⁻¹ α)))
    {φ : StatedSkeinAlgebra S.puncturedOrientation ω⁻¹ →ₗ[R] T.gluing.ChekhovFockAlgebra ω}
    (hsum : ∀ (γ : StatedTangle S.punctured) (β : ∀ k, Tangle (G.piece k).punctured),
      G.IsPreimage γ.toTangle β →
        gluingMapPi ω T.gluing.skewAdjacency ω (fun k => (Tp k).gluing.skewAdjacency) π
            (φ (StatedSkeinAlgebra.mk S.puncturedOrientation ω⁻¹ γ)) =
          ∑ s ∈ G.compatibleStates γ β, PiTensorProduct.tprod R fun k =>
            unop (g k (StatedSkeinAlgebra.mk (G.piece k).puncturedOrientation ω⁻¹ ⟨β k, s k⟩)))
    {α : StatedTangle S.punctured} {β : ∀ k, Tangle (G.piece k).punctured}
    (hn : G.IsNormal Tp α.toTangle β) (hplus : α.IsPlus) (hloop : α.numLoops = 0)
    {i : Fin α.numArcs} (hone : ∀ i', i' = i) {τ : ℝ}
    (hturn : T.TurnsTwice (α.toTangle.arcShadow i) τ) :
    ∃ c : R, IsUnit c ∧ φ (StatedSkeinAlgebra.mk S.puncturedOrientation ω⁻¹ α) =
      c • monomial ω T.gluing.skewAdjacency fun e => (T.crossingCount α.toTangle e : ℤ) := by
  classical
  have := S.secondCountableTopology_carrier
  have : LocallyCompactSpace S.punctured := S.punctured.isOpen.locallyCompactSpace
  set hT := hn.isEmbeddedDiagram
  set raised : Fin α.numArcs → Bool := fun _ => true
  obtain ⟨c₀, hc₀, hmk⟩ := α.rel_raisedTangle hT raised
    (r := fun a b => ∃ c : R, IsUnit c ∧ StatedSkeinAlgebra.mk S.puncturedOrientation ω⁻¹ a =
      c • StatedSkeinAlgebra.mk S.puncturedOrientation ω⁻¹ b)
    (fun h => ⟨1, isUnit_one, by rw [one_smul, StatedSkeinAlgebra.mk_eq_of_isIsotopic h]⟩)
    (fun ⟨a, ha, h₁⟩ ⟨b, hb, h₂⟩ => ⟨a * b, ha.mul hb, by rw [h₁, h₂, smul_smul]⟩)
    fun u hu p q hpq hlt hgap _ _ hu' => α.exists_mk_withEndHeights_swap_of_eq hT hu hpq hlt hgap
      hu' ((hplus p).trans (hplus q).symm)
  set α₁ : StatedTangle S.punctured := ⟨hT.raisedTangle raised, α.state⟩
  obtain ⟨β₁, hn₁⟩ := hn.exists_raised hG raised
  have hemb : ∀ k, (β₁ k).IsEmbeddedDiagram := fun k =>
    hn₁.isPreimage.isEmbeddedDiagram hn₁.isEmbeddedDiagram k
  choose r hr hsep using fun k => (hemb k).exists_rank_isBelow fun j j' hne u hu v hv =>
    hn₁.isPreimage.height_ne_of_injOn (i := i) hloop hone
      (hT.injOn_height_raisedTangle raised (i := i) rfl) k hne hu hv
  choose b hb using fun k j => exists_side_succ_of_ne (hpiece k) (Tp k) ((Tp k).endEdge (β₁ k))
    (hn₁.endEdge_ne k j)
  have hturn₁ : T.TurnsTwice (α₁.toTangle.arcShadow i) τ := by
    have : α₁.toTangle.arcShadow i = α.toTangle.arcShadow i := funext fun t =>
      congrArg Subtype.val (congrArg Prod.fst (hT.proj_arc_raisedTangle raised i t) :)
    rwa [this]
  have hm : ∀ k e, (T.crossingCount α.toTangle (π k e) : ℤ) =
      signSum ((Tp k).endEdge (β₁ k)) (fun _ => 1) e := fun k e => by
    have hsh : Prod.fst '' α₁.toTangle.image = Prod.fst '' α.toTangle.image := by
      rw [← Tangle.range_shadow, ← Tangle.range_shadow]
      refine congrArg range (funext fun x => ?_)
      rcases x with ⟨l, t⟩ | ⟨l, t⟩
      · exact (congrArg Prod.fst (hT.proj_loop_raisedTangle raised l t) :)
      · exact (congrArg Prod.fst (hT.proj_arc_raisedTangle raised l t) :)
    rw [← crossingCount_congr T hsh, hn₁.crossingCount_eq_card
      (fun k e => (Tp k).isBoundary_of_isIdealTriangle (hpiece k) e) hG k e]
    simp [signSum]
  obtain ⟨c, hc, he⟩ := exists_eq_smul_monomial_of_signedStateSum T ω G Tp π g hG.2.1 hpiece
    hcorner β₁ (hsum α₁ β₁ hn₁.isPreimage) hn₁.numLoops_eq
    (fun k j u hu t ht e => ((hemb k).2.2.2.2 j j u hu t ht e).2) (fun k => (hemb k).2.1)
    _ (fun k p => (Tp k).endOnEdge_endEdge (β₁ k) p) b hb r hr hsep (s₀ := fun _ _ => 1)
    ⟨fun _ _ _ _ _ => rfl, fun _ _ q _ => (hplus q).symm⟩
    (fun k j h => (show (1 : ℤˣ) ≠ -1 by decide) h.1)
    (fun s hs hbad => funext fun k => funext fun p =>
      hn₁.eq_one_of_turnsTwice (α := α₁) (i := i) hpiece hG hplus hloop hone hturn₁ hb hs hbad k p)
    (fun e => (T.crossingCount α.toTangle e : ℤ)) hm
  exact ⟨c₀ * c, hc₀.mul hc, by rw [hmk, map_smul, he, smul_smul]⟩

end Canon.SurfaceGluing

end
