import Canon.Other.Proofs.Lemmas.Skein.Bigon.Iso.Flip
import Canon.Other.Proofs.Lemmas.Skein.Bigon.Iso.LeftCaps
import Canon.Other.Proofs.Lemmas.Skein.PlaneLoops
import Canon.Other.Proofs.Lemmas.Skein.StatedSpanning.EndOrder
import Canon.Other.Proofs.Lemmas.Skein.StatedSpanning.Positioned

/-!
# Tangles of the bigon without ends on the right edge

The class of a stated tangle of the bigon with all ends on the left edge is a scalar: the tangle
is a combination of diagrams without double points, whose loops are trivial and whose innermost
arcs are factors. So the four arcs generate the stated skein algebra of the bigon.

## Main results

* `Canon.Skein.BigonSkeinAlgebra.mk_mem_range_of_endsOn_right_eq_zero`
* `Canon.Skein.BigonSkeinAlgebra.surjective_fromEntries`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein

namespace Bigon

/-- The bigon without its two edges, as the image of the plane. -/
def openStrip (z : ℂ) : bigon.punctured := stripPoint ((arctanRamp z.re + 1) / 2) z.im

/-- The values of the ramp are above `-1`. -/
lemma neg_one_lt_arctanRamp (s : ℝ) : -1 < arctanRamp s := by
  have := Real.neg_pi_div_two_lt_arctan s
  rw [arctanRamp, div_mul_eq_mul_div, lt_div_iff₀ Real.pi_pos]
  linarith

/-- The plane is embedded in the bigon as the complement of the two edges. -/
lemma isEmbedding_openStrip : Topology.IsEmbedding openStrip := by
  have hmono : StrictMono fun s => (arctanRamp s + 1) / 2 := fun _ _ h => by
    have := strictMono_arctanRamp h
    simp only
    linarith
  have he : Topology.IsEmbedding fun z : ℂ => ((arctanRamp z.re + 1) / 2, z.im) :=
    ((hmono.isEmbedding_of_ordConnected (isPreconnected_range
      ((contDiff_arctanRamp.continuous.add continuous_const).div_const 2)).ordConnected).prodMap
        Topology.IsEmbedding.id).comp Complex.equivRealProdCLM.toHomeomorph.isEmbedding
  refine (isOpenEmbedding_stripPoint_comp (g := fun z : ℂ => ((arctanRamp z.re + 1) / 2, z.im))
    (O := {q : ℝ × ℝ | q.1 ∈ Ioo 0 1}) he (fun z => ?_) (isOpen_Ioo.preimage continuous_fst)
    fun q hq => ⟨?_, fun h => ?_⟩).isEmbedding
  · have := neg_one_lt_arctanRamp z.re
    have := arctanRamp_lt_one z.re
    constructor <;> linarith
  · rintro ⟨z, rfl⟩
    have := neg_one_lt_arctanRamp z.re
    have := arctanRamp_lt_one z.re
    constructor <;> linarith
  · refine ⟨⟨Real.tan (Real.pi / 2 * (2 * q.1 - 1)), q.2⟩, Prod.ext ?_ rfl⟩
    have h1 : (arctanRamp (Real.tan (Real.pi / 2 * (2 * q.1 - 1))) + 1) / 2 = q.1 := by
      rw [arctanRamp, Real.arctan_tan (by nlinarith [Real.pi_pos, h.1])
        (by nlinarith [Real.pi_pos, h.2])]
      field_simp
      ring
    exact h1

/-- A loop of an embedded diagram on the bigon is trivial. -/
lemma isTrivialLoop {T : Tangle bigon.punctured} (hT : T.IsEmbeddedDiagram) (i : Fin T.numLoops) :
    T.IsTrivialLoop i := by
  refine Tangle.isTrivialLoop_of_isEmbedding isEmbedding_openStrip hT i fun t => ?_
  obtain ⟨h0, h1⟩ := isInteriorPoint_iff (q := (T.loop i t).proj).1
    (T.isTangleBand.loop_interior i t)
  change 0 < (stripInv (T.loop i t).proj.1).1 at h0
  change (stripInv (T.loop i t).proj.1).1 < 1 at h1
  refine ⟨⟨Real.tan (Real.pi / 2 * (2 * (stripInv (T.loop i t).proj.1).1 - 1)),
    (stripInv (T.loop i t).proj.1).2⟩, ?_⟩
  rw [openStrip, arctanRamp, Real.arctan_tan (by nlinarith [Real.pi_pos])
    (by nlinarith [Real.pi_pos])]
  convert stripPoint_stripInv _ using 2
  field_simp
  ring

end Bigon

namespace BigonSkeinAlgebra

open Bigon StatedSkeinAlgebra

variable {R : Type*} [CommRing R] {u : Rˣ}

/-- An embedded diagram without loops, in positive order, with all ends on the left edge is a
scalar. -/
lemma mk_mem_bot_of_left {α : StatedTangle bigon.punctured}
    (hd : α.toTangle.IsEmbeddedDiagram) (hp : α.toTangle.IsPositivelyOrdered)
    (h0 : α.numLoops = 0) (hl : ∀ p : α.End, (stripInv (α.endPoint p).proj.1).1 = 0) :
    mk bigon.puncturedOrientation u α ∈ (⊥ : Subalgebra R (BigonSkeinAlgebra u)) := by
  induction hn : α.numArcs using Nat.strong_induction_on generalizing α with
  | _ n ih =>
  rcases Nat.eq_zero_or_pos α.numArcs with ha | ha
  · have hiso : α.IsIsotopic (StatedTangle.empty bigon.punctured) := by
      have hk : ∀ k : Fin α.numArcs, False := fun k => (ha ▸ k : Fin 0).elim0
      have hl : ∀ k : Fin α.numLoops, False := fun k => (h0 ▸ k : Fin 0).elim0
      refine StatedTangle.isIsotopic_of_statedEnds_eq ?_ ?_
      · ext z
        simp only [Tangle.support, mem_union, mem_iUnion]
        exact ⟨fun h => (h.elim (fun ⟨k, _⟩ => hl k) fun ⟨k, _⟩ => hk k).elim,
          fun h => h.elim (fun ⟨k, _⟩ => k.elim0) fun ⟨k, _⟩ => k.elim0⟩
      · ext z
        exact ⟨fun ⟨p, _⟩ => (hk p.1).elim, fun ⟨p, _⟩ => p.1.elim0⟩
    have e : mk bigon.puncturedOrientation u (StatedTangle.empty bigon.punctured) = 1 :=
      map_one (Ideal.Quotient.mk _)
    rw [mk_congr hiso, e]
    exact one_mem _
  · obtain ⟨β, c, hβd, hβp, hβ0, hβl, hlt, hmk⟩ := exists_smul_of_left (u := u) hd hp h0 hl ha
    rw [hmk]
    exact Subalgebra.smul_mem _ (ih _ (hn ▸ hlt) hβd hβp hβ0 hβl rfl) c

/-- A stated tangle without ends on the right edge is a polynomial in the four arcs. -/
theorem mk_mem_range_of_endsOn_right_eq_zero (α : StatedTangle bigon.punctured)
    {x : bigon.punctured} (hx : (stripInv x).1 = 1) (h : α.endsOn x = 0) :
    mk bigon.puncturedOrientation u α ∈ (fromEntries u).range := by
  rw [endsOn_right α.toTangle hx, Nat.card_eq_zero] at h
  have hl : ∀ p : α.End, (stripInv (α.endPoint p).proj.1).1 = 0 := fun p =>
    (isBoundaryPoint_iff (q := (α.endPoint p).proj).1
      (α.isTangleBand.end_boundary p.1 p.2)).resolve_right fun e =>
        h.elim (fun h => h.false ⟨p, e⟩) fun h => h.not_finite inferInstance
  obtain ⟨α₁, hiso, hp, -, hmem⟩ := exists_positioned_mem_span_loopFreeClasses (R := R) u
    exists_marked_mem_connectedComponentIn α
  obtain ⟨f, hf, -⟩ := (StatedTangle.IsIsotopic.toTangle hiso).exists_endEquiv_isAbove
  have hl₁ : ∀ p : α₁.End, (stripInv (α₁.endPoint p).proj.1).1 = 0 := fun p => by
    have e := stripInv_eq_of_sameBoundaryEdge (hf (f.symm p))
    rw [f.apply_symm_apply] at e
    exact e.symm.trans (hl _)
  refine (bot_le : (⊥ : Subalgebra R (BigonSkeinAlgebra u)) ≤ _) ?_
  rw [← Subalgebra.mem_toSubmodule]
  refine Submodule.span_le.2 ?_ hmem
  rintro _ ⟨β, hd, hnt, hE, rfl⟩
  refine mk_mem_bot_of_left hd (MarkedSurface.isPositivelyOrdered_of_statedEnds_eq hp hE) ?_
    fun p => ?_
  · exact Nat.eq_zero_of_not_pos fun hn => hnt ⟨0, hn⟩ (Bigon.isTrivialLoop hd _)
  · obtain ⟨q, hq⟩ := hE.subset ⟨p, rfl⟩
    rw [← show (α₁.endPoint q).proj = (β.endPoint p).proj from (Prod.ext_iff.1 hq).1]
    exact hl₁ q

/-- The four arcs generate the stated skein algebra of the bigon. -/
theorem surjective_fromEntries :
    Surjective (fromEntries u : CoordinateSL2 (u ^ 4) →ₐ[R] BigonSkeinAlgebra u) :=
  surjective_fromEntries_of_base (x := stripPoint 1 0)
    (by rw [stripInv_stripPoint (right_mem_Icc.2 zero_le_one)])
    fun α h => mk_mem_range_of_endsOn_right_eq_zero α
      (by rw [stripInv_stripPoint (right_mem_Icc.2 zero_le_one)]) h

end BigonSkeinAlgebra

end Canon.Skein

end
