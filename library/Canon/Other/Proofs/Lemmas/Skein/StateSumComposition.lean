import Canon.Other.Proofs.Lemmas.Skein.StateSumEmpty
import Canon.Other.Proofs.Lemmas.Skein.TangleSupport

/-!
# State sums of successive cuts

When a surface is cut into one piece and that piece again, the compatible states of the two steps
amount to the states on the last inverse images that agree over each point of the first surface and
extend the given state.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.SurfaceGluing

open Skein

variable {S T : MarkedSurface}

open scoped Classical in
/-- The states of a tangle over a surface that agree over each point below and extend the state
below. -/
def statesOver (g : T.punctured → S.punctured) (α : StatedTangle S.punctured)
    (γ : Tangle T.punctured) : Finset (γ.End → ℤˣ) :=
  Finset.univ.filter fun t =>
    (∀ p p', (g (γ.endPoint p).proj.1, (γ.endPoint p).proj.2) =
        (g (γ.endPoint p').proj.1, (γ.endPoint p').proj.2) → t p = t p') ∧
      ∀ p q, (g (γ.endPoint p).proj.1, (γ.endPoint p).proj.2) = (α.endPoint q).proj →
        t p = α.state q

variable (G : SurfaceGluing S)

/-- The projection of a piece carries interior points to interior points. -/
lemma isInteriorPoint_proj {k : Fin G.numPieces} {x : (G.piece k).punctured}
    (hx : (𝓡∂ 2).IsInteriorPoint x) : (𝓡∂ 2).IsInteriorPoint (G.proj k x) :=
  ((G.proj_contMDiff k).mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv
    (G.proj_orientation k x).bijective.surjective hx

variable {G}

/-- Over each end of a tangle lies an end of an inverse image. -/
lemma exists_end_over {α : Tangle S.punctured} {β : ∀ k, Tangle (G.piece k).punctured}
    (h : G.IsPreimage α β) (q : α.End) :
    ∃ k p, G.thickProj k ((β k).endPoint p).proj = (α.endPoint q).proj := by
  obtain ⟨k, z, hz⟩ := G.exists_framedProj_eq (α.endPoint q)
  have hmem : z ∈ (β k).support := by
    rw [h k, mem_preimage, hz]
    exact α.endPoint_mem_support q
  have hb : (𝓡∂ 2).IsBoundaryPoint z.proj.1 := by
    by_contra hn
    have := G.isInteriorPoint_proj (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 hn)
    rw [show G.proj k z.proj.1 = (α.endPoint q).proj.1 from
      congrArg (fun w => w.proj.1) hz] at this
    exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 this
      (α.isTangleBand.end_boundary q.1 q.2)
  obtain ⟨p, rfl⟩ := (β k).exists_endPoint_of_mem_support hmem hb
  exact ⟨k, p, congrArg (·.proj) hz⟩

open scoped Classical in
/-- The states of tangles in surfaces over a surface that agree over each point below and extend the
state below. -/
def statesOverPieces {n : ℕ} {P : Fin n → MarkedSurface}
    (g : ∀ j, (P j).punctured → S.punctured) (α : StatedTangle S.punctured)
    (γ : ∀ j, Tangle (P j).punctured) : Finset (∀ j, (γ j).End → ℤˣ) :=
  Finset.univ.filter fun t =>
    (∀ j p j' p', (g j ((γ j).endPoint p).proj.1, ((γ j).endPoint p).proj.2) =
        (g j' ((γ j').endPoint p').proj.1, ((γ j').endPoint p').proj.2) → t j p = t j' p') ∧
      ∀ j p q, (g j ((γ j).endPoint p).proj.1, ((γ j).endPoint p).proj.2) = (α.endPoint q).proj →
        t j p = α.state q

/-- The compatible states are the states over the surface. -/
lemma compatibleStates_eq_statesOverPieces (α : StatedTangle S.punctured)
    (β : ∀ k, Tangle (G.piece k).punctured) :
    G.compatibleStates α β = statesOverPieces G.proj α β := by
  classical
  ext s
  simp only [compatibleStates, statesOverPieces, Finset.mem_filter]
  rfl

/-- Summing over the compatible states of a cut into one piece and a cut of that piece is summing
over the states of the last pieces over the first surface. -/
theorem sum_sum_compatibleStates_pieces {k : Fin G.numPieces} (hk : ∀ j, j = k)
    {H : SurfaceGluing (G.piece k)}
    {α : StatedTangle S.punctured} {β : ∀ j, Tangle (G.piece j).punctured}
    {γ : ∀ j, Tangle (H.piece j).punctured}
    (hγ : H.IsPreimage (β k) γ) {M : Type*} [AddCommMonoid M]
    (f : (∀ j, (γ j).End → ℤˣ) → M) :
    ∑ s ∈ G.compatibleStates α β, ∑ t ∈ H.compatibleStates ⟨β k, s k⟩ γ, f t =
      ∑ t ∈ statesOverPieces (fun j x => G.proj k (H.proj j x)) α γ, f t := by
  classical
  have hover : ∀ j (p : (γ j).End), (𝓡∂ 2).IsBoundaryPoint (H.proj j ((γ j).endPoint p).proj.1) →
      ∃ r, ((β k).endPoint r).proj = H.thickProj j ((γ j).endPoint p).proj := fun j p hp => by
    have hm : H.framedProj j ((γ j).endPoint p) ∈ (β k).support :=
      (hγ j).subset ((γ j).endPoint_mem_support p)
    obtain ⟨r, hr⟩ := (β k).exists_endPoint_of_mem_support hm hp
    exact ⟨r, congrArg (·.proj) hr⟩
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ => x.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨s, t⟩ hst
    simp only [Finset.mem_sigma, compatibleStates, Finset.mem_filter, Finset.mem_univ,
      true_and] at hst
    obtain ⟨⟨hs, hsα⟩, ht, htβ⟩ := hst
    simp only [statesOverPieces, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun j p j' p' e => ?_, fun j p q e => ?_⟩
    · by_cases heq : H.thickProj j ((γ j).endPoint p).proj =
          H.thickProj j' ((γ j').endPoint p').proj
      · exact ht j p j' p' heq
      have e1 : G.proj k (H.proj j ((γ j).endPoint p).proj.1) =
          G.proj k (H.proj j' ((γ j').endPoint p').proj.1) := congrArg Prod.fst e
      have e2 : ((γ j).endPoint p).proj.2 = ((γ j').endPoint p').proj.2 :=
        congrArg (fun z : S.punctured × ℝ => z.2) e
      have hc : ∃ c, (G.proj k (H.proj j ((γ j).endPoint p).proj.1) : S.carrier) ∈
          (G.cutArc c).inner := by
        by_contra hn
        push Not at hn
        have := G.injective_off_cut ⟨k, _⟩ ⟨k, _⟩ e1 hn
        exact heq (Prod.ext (eq_of_heq (Sigma.mk.inj this).2) e2)
      have hb := (G.fibre_cut _ hc).2
      obtain ⟨r, hr⟩ := hover j p ((ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val).2
        (hb ⟨k, _⟩ rfl))
      obtain ⟨r', hr'⟩ := hover j' p' ((ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val).2
        (hb ⟨k, _⟩ e1.symm))
      rw [htβ j p r hr.symm, htβ j' p' r' hr'.symm]
      exact hs k r k r' (by rw [hr, hr']; exact e)
    · have hb : (𝓡∂ 2).IsBoundaryPoint (H.proj j ((γ j).endPoint p).proj.1) := by
        by_contra hn
        have := G.isInteriorPoint_proj (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 hn)
        rw [show G.proj k _ = (α.endPoint q).proj.1 from congrArg Prod.fst e] at this
        exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 this
          (α.isTangleBand.end_boundary q.1 q.2)
      obtain ⟨r, hr⟩ := hover j p hb
      rw [htβ j p r hr.symm]
      exact hsα k r q (by rw [hr]; exact e)
  · rintro ⟨s, t⟩ hst ⟨s', t'⟩ hst' (rfl : t = t')
    simp only [Finset.mem_sigma, compatibleStates, Finset.mem_filter, Finset.mem_univ,
      true_and] at hst hst'
    obtain rfl : s = s' := funext fun j => by
      obtain rfl := hk j
      refine funext fun r => ?_
      obtain ⟨j', p, hp⟩ := exists_end_over hγ r
      exact (hst.2.2 j' p r hp).symm.trans (hst'.2.2 j' p r hp)
    rfl
  · intro t ht
    simp only [statesOverPieces, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    choose c d hcd using exists_end_over hγ
    have hG : ∀ r, G.thickProj k ((β k).endPoint r).proj =
        (G.proj k (H.proj (c r) ((γ (c r)).endPoint (d r)).proj.1),
          ((γ (c r)).endPoint (d r)).proj.2) :=
      fun r => by rw [← hcd r]; rfl
    refine ⟨⟨fun j r => t (c (hk j ▸ r)) (d (hk j ▸ r)), t⟩, ?_, rfl⟩
    simp only [Finset.mem_sigma, compatibleStates, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨⟨fun j r j' r' e => ?_, fun j r q e => ?_⟩, fun j p j' p' e => ?_, fun j p r e => ?_⟩
    · obtain rfl := hk j
      obtain rfl := hk j'
      exact ht.1 _ _ _ _ ((hG r).symm.trans (e.trans (hG r')))
    · obtain rfl := hk j
      exact ht.2 _ _ q ((hG r).symm.trans e)
    · exact ht.1 j p j' p' (congrArg (G.thickProj k) e)
    · exact ht.1 j p _ _ ((congrArg (G.thickProj k) e).trans (hG r))

/-- Summing over the compatible states of two steps is summing over the states over the first
surface. -/
theorem sum_sum_compatibleStates {k : Fin G.numPieces} (hk : ∀ j, j = k)
    {H : SurfaceGluing (G.piece k)} {l : Fin H.numPieces} (hl : ∀ j, j = l)
    {α : StatedTangle S.punctured} {β : ∀ j, Tangle (G.piece j).punctured}
    {γ : ∀ j, Tangle (H.piece j).punctured}
    (hγ : H.IsPreimage (β k) γ) {M : Type*} [AddCommMonoid M]
    (f : ((γ l).End → ℤˣ) → M) :
    ∑ s ∈ G.compatibleStates α β, ∑ t ∈ H.compatibleStates ⟨β k, s k⟩ γ, f (t l) =
      ∑ t ∈ statesOver (fun x => G.proj k (H.proj l x)) α (γ l), f t := by
  refine (sum_sum_compatibleStates_pieces hk hγ fun t => f (t l)).trans ?_
  refine Finset.sum_nbij' (fun t => t l) (fun t j p => t (hl j ▸ p)) (fun t ht => ?_)
    (fun t ht => ?_) (fun t _ => ?_) (fun t _ => rfl) fun t _ => rfl
  · simp only [statesOverPieces, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    simp only [statesOver, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun p p' => ht.1 l p l p', ht.2 l⟩
  · simp only [statesOver, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    simp only [statesOverPieces, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun j p j' p' e => ?_, fun j p q e => ?_⟩
    · obtain rfl := hl j
      obtain rfl := hl j'
      exact ht.1 p p' e
    · obtain rfl := hl j
      exact ht.2 p q e
  · refine funext fun j => ?_
    obtain rfl := hl j
    rfl

end Canon.SurfaceGluing

end
