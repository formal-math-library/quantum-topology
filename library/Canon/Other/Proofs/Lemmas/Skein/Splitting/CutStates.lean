import Canon.Other.Proofs.Lemmas.Skein.Stated.ClassSum
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Lift.StepStates
import Canon.Other.Proofs.Lemmas.Skein.StatedCharacter.GluedWeight

/-!
# State sums as sums over signs at the points of a cut

The compatible states of an inverse image are given by signs at the points of the tangle over the
cuts. So the state sum of classes is a sum over these signs, in which any of the points may be
summed first.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff TensorProduct

namespace Canon.SurfaceGluing

open Skein

variable {S : MarkedSurface} {G : SurfaceGluing S} {R : Type*} [CommRing R] {u : Rˣ}

/-- The sign at a position: that of the end of the tangle there, or else the chosen one. -/
def endSign (α : StatedTangle S.punctured) (σ : S.punctured × ℝ → ℤˣ) :
    S.punctured × ℝ → ℤˣ :=
  extend (fun q => (α.endPoint q).proj) α.state σ

/-- Only the stated ends of the tangle matter for the signs. -/
lemma endSign_congr {α α' : StatedTangle S.punctured} (h : α.statedEnds = α'.statedEnds)
    (σ : S.punctured × ℝ → ℤˣ) : endSign α σ = endSign α' σ := by
  funext y
  have hi : ∀ T : StatedTangle S.punctured, Injective fun q => (T.endPoint q).proj :=
    fun T q q' e => T.endPoint_proj_inj e
  by_cases hy : ∃ q, (α.endPoint q).proj = y
  · obtain ⟨q, rfl⟩ := hy
    obtain ⟨q', hq'⟩ := h.subset ⟨q, rfl⟩
    rw [endSign, endSign, (hi α).extend_apply, ← show (α'.endPoint q').proj = (α.endPoint q).proj
      from congrArg Prod.fst hq', (hi α').extend_apply]
    exact (congrArg Prod.snd hq').symm
  · rw [endSign, endSign, extend_apply' _ _ _ hy, extend_apply' _ _ _ fun ⟨q', hq'⟩ => hy
      ((h.symm.subset ⟨q', rfl⟩).imp fun q hq => (congrArg Prod.fst hq).trans hq')]

/-- The pieces of an inverse image with the sign of their position at every end. -/
def signLift (α : StatedTangle S.punctured) (β : ∀ k, Tangle (G.piece k).punctured)
    (σ : S.punctured × ℝ → ℤˣ) (k : Fin G.numPieces) : StatedTangle (G.piece k).punctured :=
  ⟨β k, fun p => endSign α σ (G.thickProj k ((β k).endPoint p).proj)⟩

variable (G u) in
/-- The tensor product of the classes of the pieces with signs by position. -/
def signValue (α : StatedTangle S.punctured) (β : ∀ k, Tangle (G.piece k).punctured)
    (σ : S.punctured × ℝ → ℤˣ) :
    ⨂[R] k, StatedSkeinAlgebra (G.piece k).puncturedOrientation u :=
  PiTensorProduct.tprod R fun k =>
    StatedSkeinAlgebra.mk (G.piece k).puncturedOrientation u (signLift α β σ k)

variable {α : StatedTangle S.punctured} {β : ∀ k, Tangle (G.piece k).punctured}

open scoped Classical in
/-- The crossings of an inverse image are the points of the tangle over the cuts. -/
lemma mem_crossings_iff (h : G.IsPreimage α.toTangle β) {y : S.punctured × ℝ} :
    y ∈ crossings α β ↔ (∃ q ∈ α.support, q.proj = y) ∧ y.1 ∉ G.offCut := by
  constructor
  · intro hy
    obtain ⟨he, hn⟩ := Finset.mem_filter.1 hy
    obtain ⟨⟨k, p⟩, -, rfl⟩ := Finset.mem_image.1 he
    have hmem : G.framedProj k ((β k).endPoint p) ∈ α.support :=
      (h k).subset ((β k).endPoint_mem_support p)
    refine ⟨⟨_, hmem, rfl⟩, fun hoff => hn ?_⟩
    rcases G.boundaryOverCutOrBoundary k _ ((β k).isTangleBand.end_boundary p.1 p.2) with
      hb | ⟨c, hc⟩
    · obtain ⟨q, hq⟩ := α.exists_endPoint_of_mem_support hmem hb
      exact ⟨q, congrArg (·.proj) hq⟩
    · exact absurd hc (hoff c)
  · rintro ⟨⟨w, hw, rfl⟩, hoff⟩
    obtain ⟨c, hc⟩ : ∃ c, (w.proj.1 : S.carrier) ∈ (G.cutArc c).inner := by
      simpa [offCut] using hoff
    obtain ⟨hcard, hbd⟩ := G.fibre_cut _ ⟨c, hc⟩
    obtain ⟨z, hz⟩ := nonempty_of_ncard_ne_zero (hcard ▸ two_ne_zero : _ ≠ 0)
    obtain ⟨q, hq, hqw⟩ := exists_framedProj_eq_over w z.1 z.2 hz
    have hqs : q ∈ (β z.1).support := by rw [h z.1, mem_preimage, hqw]; exact hw
    obtain ⟨p, rfl⟩ := (β z.1).exists_endPoint_of_mem_support hqs (by
      rw [hq]
      exact (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2 (hbd z hz))
    refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨⟨z.1, p⟩, Finset.mem_univ _, ?_⟩, ?_⟩
    · exact congrArg (fun q : FramedPoint S.punctured => q.proj) hqw
    · rintro ⟨e, he⟩
      exact (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left (G.cutArc_isInterior c hc)
        ((congrArg Prod.fst he) ▸ ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val).1
          (α.isTangleBand.end_boundary e.1 e.2))

open scoped Classical in
/-- The state sum of classes is the sum over the signs at the points over the cuts. -/
theorem classSum_eq_sum_signValue (h : G.IsPreimage α.toTangle β)
    {C : Finset (S.punctured × ℝ)}
    (hC : ∀ y, y ∈ C ↔ (∃ q ∈ α.support, q.proj = y) ∧ y.1 ∉ G.offCut) :
    G.classSum u α β =
      ∑ f : C → ℤˣ, (G.signValue u α β (extend Subtype.val f 1) :
        ⨂[R] k, StatedSkeinAlgebra (G.piece k).puncturedOrientation u) := by
  obtain rfl : C = crossings α β :=
    Finset.ext fun y => (hC y).trans (mem_crossings_iff h).symm
  have hG := G.boundaryOverCutOrBoundary
  have hi : Injective fun q => (α.endPoint q).proj := fun q q' e => α.endPoint_proj_inj e
  have hsum := sum_compatibleStates h hG fun s => PiTensorProduct.tprod R fun k =>
    StatedSkeinAlgebra.mk (G.piece k).puncturedOrientation u ⟨β k, s k⟩
  refine (show G.classSum u α β = _ from hsum).trans (Finset.sum_congr rfl fun f _ => ?_)
  refine congrArg _ (funext fun k => congrArg _ ?_)
  refine congrArg (StatedTangle.mk (β k)) (funext fun p => ?_)
  obtain ⟨z, hz⟩ := (endEquiv h hG).surjective ⟨k, p⟩
  show Sum.elim _ _ ((endEquiv h hG).symm ⟨k, p⟩) = endSign α _ (endPosition β ⟨k, p⟩)
  rw [← hz, Equiv.symm_apply_apply]
  rcases z with q | ⟨x, j⟩
  · show α.state q = endSign α _ (endPosition β (endOver h q))
    rw [endPosition_endOver, endSign, hi.extend_apply]
  · show f x = endSign α _ (endPosition β (crossingEnd h hG x j))
    rw [endPosition_crossingEnd, endSign,
      extend_apply' _ _ _ fun ⟨q, hq⟩ => (Finset.mem_filter.1 x.2).2 ⟨q, hq⟩,
      Subtype.val_injective.extend_apply]

/-- One of the points may be summed first. -/
lemma sum_insert_sign {X : Type*} [DecidableEq X] {V : Type*} [AddCommMonoid V] {C : Finset X}
    {y : X}
    (hy : y ∉ C) (F : (X → ℤˣ) → V) :
    ∑ f : ↥(insert y C) → ℤˣ, F (extend Subtype.val f 1) =
      ∑ g : C → ℤˣ, ∑ a : ℤˣ, F (update (extend Subtype.val g 1) y a) := by
  rw [← Fintype.sum_prod_type' (f := fun g a => F (update (extend Subtype.val g 1) y a))]
  let Φ : (↥(insert y C) → ℤˣ) → (C → ℤˣ) × ℤˣ := fun f =>
    (fun x => f ⟨x, Finset.mem_insert_of_mem x.2⟩, f ⟨y, Finset.mem_insert_self y C⟩)
  refine Fintype.sum_bijective Φ ⟨fun f f' e => ?_, fun ⟨g, a⟩ => ?_⟩ _ _ fun f => ?_
  · funext ⟨x, hx⟩
    rcases Finset.mem_insert.1 hx with rfl | hx'
    exacts [congrArg Prod.snd e, congrFun (congrArg Prod.fst e) ⟨x, hx'⟩]
  · refine ⟨fun x => update (extend Subtype.val g 1) y a x.1, Prod.ext (funext fun x => ?_) ?_⟩
    swap
    · show update (extend Subtype.val g 1) y a y = a
      exact update_self ..
    show update (extend Subtype.val g 1) y a x.1 = g x
    rw [update_of_ne fun e : x.1 = y => hy (e ▸ x.2), Subtype.val_injective.extend_apply]
  · refine congrArg F (funext fun x => ?_)
    rcases eq_or_ne x y with rfl | hxy
    · rw [update_self]
      exact Subtype.val_injective.extend_apply f 1 ⟨x, Finset.mem_insert_self x C⟩
    rw [update_of_ne hxy]
    by_cases hx : x ∈ C
    · rw [show x = (⟨x, hx⟩ : C).1 from rfl, Subtype.val_injective.extend_apply]
      exact Subtype.val_injective.extend_apply f 1 ⟨x, Finset.mem_insert_of_mem hx⟩
    · have h1 : ¬∃ z : ↥(insert y C), z.1 = x := fun ⟨z, hz⟩ =>
        (Finset.mem_insert.1 (hz ▸ z.2 : x ∈ insert y C)).elim hxy hx
      have h2 : ¬∃ z : C, z.1 = x := fun ⟨z, hz⟩ => hx (hz ▸ z.2)
      rw [extend_apply' _ _ _ h1, extend_apply' _ _ _ h2]

end Canon.SurfaceGluing

end
