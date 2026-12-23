import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.LocalRelations.Column
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.StateValue
import Canon.Other.Proofs.Lemmas.Skein.TangleSupport

/-!
# States of tangles that differ in a column off the cuts

Let two stated tangles agree outside a column off the cuts, the first with no end in it. Then the
compatible states of their inverse images correspond: they agree at the common ends, and the second
has the given signs at its ends in the column. So the state sum of the second runs over the states
of the first, with one factor changed.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff TensorProduct

namespace Canon.SurfaceGluing

open Skein

variable {S : MarkedSurface} {G : SurfaceGluing S} {R : Type*} [CommRing R]
  {B : Fin G.numPieces → Type*} [∀ k, AddCommMonoid (B k)] [∀ k, Module R (B k)]
  {v : ∀ k, StatedTangle (G.piece k).punctured → B k}

variable {π : EuclideanSpace ℝ (Fin 3) → S.punctured} {k₀ : Fin G.numPieces}
  {π' : EuclideanSpace ℝ (Fin 3) → (G.piece k₀).punctured}
  {box S₀ Sm : Set (EuclideanSpace ℝ (Fin 3))} {c r : ℝ} {K : Set (FramedPoint S.punctured)}
  {E : Set ((S.punctured × ℝ) × ℤˣ)} {e : Set (EuclideanSpace ℝ (Fin 3) × ℤˣ)}
  {α₀ α : StatedTangle S.punctured} {β₀ β : ∀ k, Tangle (G.piece k).punctured}

/-- An inverse image of a tangle without ends in a column has its ends outside the column. -/
lemma framedProj_endPoint_mem
    (hoff : ∀ p, π p ∈ G.offCut) (hint : ∀ p ∈ S₀ ∩ box, (𝓡∂ 2).IsInteriorPoint (π p))
    (h₀ : AgreesInColumn π box c r K E S₀ ∅ α₀) (hβ₀ : G.IsPreimage α₀.toTangle β₀)
    (k : Fin G.numPieces) (p : (β₀ k).End) : G.framedProj k ((β₀ k).endPoint p) ∈ K := by
  have hm := (hβ₀ k).subset ((β₀ k).endPoint_mem_support p)
  rw [mem_preimage, h₀.1] at hm
  refine hm.resolve_right fun hc => ?_
  obtain ⟨q, hq, hqe⟩ := hc
  have hpos : G.proj k ((β₀ k).endPoint p).proj.1 = π q :=
    (congrArg (fun w : FramedPoint S.punctured => w.proj.1) hqe).symm
  exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hint q hq)
    (hpos ▸ isBoundaryPoint_proj ((β₀ k).isTangleBand.end_boundary p.1 p.2) (hpos ▸ hoff q))

/-- The state sum of a tangle over the states of one without ends in a column off the cuts. -/
theorem exists_stateValue_eq_sum
    (hv : ∀ k a b, StatedTangle.IsIsotopic a b → v k a = v k b)
    (hπ : ∀ p, G.proj k₀ (π' p) = π p) (hoff : ∀ p, π p ∈ G.offCut) (hcol : IsColumn π box c r K)
    (hint : ∀ p ∈ S₀ ∩ box, (𝓡∂ 2).IsInteriorPoint (π p)) (he : ∀ q ∈ e, q.1 ∈ box)
    (h₀ : AgreesInColumn π box c r K E S₀ ∅ α₀) (hα : AgreesInColumn π box c r K E Sm e α)
    (hβ₀ : G.IsPreimage α₀.toTangle β₀) (hβ : G.IsPreimage α.toTangle β) :
    ∃ t : (∀ k, (β₀ k).End → ℤˣ) → ((β k₀).End → ℤˣ),
      (∀ s ∈ G.compatibleStates α₀ β₀, AgreesInColumn π' box c r (G.framedProj k₀ ⁻¹' K)
        (StatedTangle.statedEnds ⟨β₀ k₀, s k₀⟩) Sm e ⟨β k₀, t s⟩) ∧
      G.stateValue R v α β = ∑ s ∈ G.compatibleStates α₀ β₀, PiTensorProduct.tprod R
        (update (fun k => v k ⟨β₀ k, s k⟩) k₀ (v k₀ ⟨β k₀, t s⟩)) := by
  classical
  have hdis : ∀ w ∈ K, w.proj ∉ column π c r '' box := fun w hw =>
    disjoint_left.1 hcol.2.2.2 ⟨w, hw, rfl⟩
  have hsupp : ∀ k, (β k).support =
      G.framedProj k ⁻¹' K ∪ G.framedProj k ⁻¹' columnPiece π c r (Sm ∩ box) := fun k => by
    rw [hβ k, hα.1, preimage_union]
  -- the ends outside the column are common
  have hK₀ := framedProj_endPoint_mem hoff hint h₀ hβ₀
  have hex : ∀ k (p₀ : (β₀ k).End), ∃ p, (β k).endPoint p = (β₀ k).endPoint p₀ := fun k p₀ =>
    (β k).exists_endPoint_of_mem_support (by rw [hsupp]; exact .inl (hK₀ k p₀))
      ((β₀ k).isTangleBand.end_boundary p₀.1 p₀.2)
  choose ι hι using hex
  have hinj : ∀ k, Injective (ι k) := fun k p q h =>
    (β₀ k).endPoint_injective (by rw [← hι, ← hι, h])
  -- the other ends lie in the column, off the cuts
  have hcolend : ∀ k (p : (β k).End), p ∉ range (ι k) →
      ∃ q ∈ Sm ∩ box, G.thickProj k ((β k).endPoint p).proj = column π c r q := by
    intro k p hp
    rcases (hsupp k).subset ((β k).endPoint_mem_support p) with hK | hC
    · obtain ⟨p₀, hp₀⟩ := (β₀ k).exists_endPoint_of_mem_support
        (x := (β k).endPoint p) (by rw [hβ₀ k, mem_preimage, h₀.1]; exact .inl hK)
        ((β k).isTangleBand.end_boundary p.1 p.2)
      exact absurd ⟨p₀, (β k).endPoint_injective (by rw [hι, hp₀])⟩ hp
    · obtain ⟨q, hq, hqe⟩ := hC
      exact ⟨q, hq, (congrArg (fun w : FramedPoint S.punctured => w.proj) hqe).symm⟩
  have hoff' : ∀ k (p : (β k).End), p ∉ range (ι k) →
      G.proj k ((β k).endPoint p).proj.1 ∈ G.offCut := fun k p hp => by
    obtain ⟨q, -, hq⟩ := hcolend k p hp
    rw [show G.proj k ((β k).endPoint p).proj.1 = π q from congrArg Prod.fst hq]
    exact hoff q
  have huniq : ∀ k p k' p', p ∉ range (ι k) →
      G.thickProj k ((β k).endPoint p).proj = G.thickProj k' ((β k').endPoint p').proj →
      (⟨k, p⟩ : Σ j, (β j).End) = ⟨k', p'⟩ := by
    intro k p k' p' hp hpp
    have hz := G.eq_of_proj_eq (x := ⟨k, ((β k).endPoint p).proj.1⟩)
      (y := ⟨k', ((β k').endPoint p').proj.1⟩) (congrArg Prod.fst hpp) (hoff' k p hp)
    obtain rfl : k = k' := congrArg Sigma.fst hz
    exact congrArg (Sigma.mk k) ((β k).endPoint_injective
      (Prod.ext (by simpa using hz) (congrArg (fun w : S.punctured × ℝ => w.2) hpp :)))
  have hover : ∀ k (p : (β k).End), p ∉ range (ι k) →
      ∃ q, G.thickProj k ((β k).endPoint p).proj = (α.endPoint q).proj := fun k p hp => by
    obtain ⟨q, hq⟩ := α.exists_endPoint_of_mem_support
      (x := G.framedProj k ((β k).endPoint p)) ((hβ k).subset ((β k).endPoint_mem_support p))
      (isBoundaryPoint_proj ((β k).isTangleBand.end_boundary p.1 p.2) (hoff' k p hp))
    exact ⟨q, (congrArg (fun w : FramedPoint S.punctured => w.proj) hq).symm⟩
  let ext : ∀ k, (β k).End → ℤˣ := fun k p =>
    if h : ∃ q, G.thickProj k ((β k).endPoint p).proj = (α.endPoint q).proj
    then α.state h.choose else 1
  have hext : ∀ k p q, G.thickProj k ((β k).endPoint p).proj = (α.endPoint q).proj →
      ext k p = α.state q := fun k p q hq => by
    have h : ∃ q, G.thickProj k ((β k).endPoint p).proj = (α.endPoint q).proj := ⟨q, hq⟩
    simp only [ext, dif_pos h]
    exact congrArg α.state (α.endPoint_injective (h.choose_spec.symm.trans hq))
  let Φ : (∀ k, (β₀ k).End → ℤˣ) → ∀ k, (β k).End → ℤˣ := fun s k =>
    Function.extend (ι k) (s k) (ext k)
  have hΦι : ∀ s k p₀, Φ s k (ι k p₀) = s k p₀ := fun s k p₀ => (hinj k).extend_apply _ _ _
  have hΦn : ∀ s k p, p ∉ range (ι k) → Φ s k p = ext k p := fun s k p hp =>
    extend_apply' _ _ _ hp
  have hιpos : ∀ k p₀, G.thickProj k ((β k).endPoint (ι k p₀)).proj =
      G.thickProj k ((β₀ k).endPoint p₀).proj := fun k p₀ => by rw [hι]
  -- the common ends carry the same signs
  have hE : ∀ k p₀ q, G.thickProj k ((β₀ k).endPoint p₀).proj = (α.endPoint q).proj →
      ((α.endPoint q).proj, α.state q) ∈ α₀.statedEnds := fun k p₀ q hq => by
    rw [h₀.2]
    refine .inl ((hα.2.subset ⟨q, rfl⟩).resolve_right fun ⟨d, hd, hde⟩ => ?_)
    exact hdis _ (hK₀ k p₀) ⟨d.1, he d hd, (congrArg Prod.fst hde).trans hq.symm⟩
  have hE₀ : ∀ q₀, ∃ q, (α.endPoint q).proj = (α₀.endPoint q₀).proj ∧ α.state q = α₀.state q₀ := by
    intro q₀
    have hm : ((α₀.endPoint q₀).proj, α₀.state q₀) ∈ α.statedEnds := by
      rw [hα.2]
      refine .inl ((h₀.2.subset ⟨q₀, rfl⟩).resolve_right fun hh => ?_)
      simp [columnEnds] at hh
    obtain ⟨q, hq⟩ := hm
    exact ⟨q, congrArg Prod.fst hq, congrArg Prod.snd hq⟩
  have hΦmem : ∀ s ∈ G.compatibleStates α₀ β₀, Φ s ∈ G.compatibleStates α β := by
    intro s hs
    simp only [compatibleStates, IsCompatibleState, Finset.mem_filter, Finset.mem_univ,
      true_and] at hs ⊢
    refine ⟨fun k p k' p' hpp => ?_, fun k p q hq => ?_⟩
    · by_cases hp : p ∈ range (ι k)
      · by_cases hp' : p' ∈ range (ι k')
        · obtain ⟨p₀, rfl⟩ := hp
          obtain ⟨p₀', rfl⟩ := hp'
          rw [hΦι, hΦι]
          exact hs.1 _ _ _ _ (by rwa [← hιpos, ← hιpos])
        · cases huniq k' p' k p hp' hpp.symm
          rfl
      · cases huniq k p k' p' hp hpp
        rfl
    · by_cases hp : p ∈ range (ι k)
      · obtain ⟨p₀, rfl⟩ := hp
        rw [hΦι]
        rw [hιpos] at hq
        obtain ⟨q₀, hq₀⟩ := hE k p₀ q hq
        exact (hs.2 k p₀ q₀ (hq.trans (congrArg Prod.fst hq₀).symm)).trans (congrArg Prod.snd hq₀)
      · rw [hΦn _ _ _ hp, hext k p q hq]
  refine ⟨fun s => Φ s k₀, fun s hs => ?_, ?_⟩
  · have hs' := hΦmem s hs
    simp only [compatibleStates, IsCompatibleState, Finset.mem_filter, Finset.mem_univ,
      true_and] at hs hs'
    refine ⟨?_, Subset.antisymm ?_ ?_⟩
    · show (β k₀).support = _
      rw [hsupp, preimage_columnPiece hπ hoff]
    · rintro _ ⟨p, rfl⟩
      by_cases hp : p ∈ range (ι k₀)
      · obtain ⟨p₀, rfl⟩ := hp
        exact .inl ⟨p₀, Prod.ext (congrArg (·.proj) (hι k₀ p₀).symm) (hΦι s k₀ p₀).symm⟩
      · obtain ⟨q, hq⟩ := hover k₀ p hp
        obtain ⟨qm, hqm, hqm'⟩ := hcolend k₀ p hp
        rcases hα.2.subset ⟨q, rfl⟩ with hEq | ⟨d, hd, hde⟩
        · obtain ⟨q₀, hq₀⟩ := (h₀.2.superset (.inl hEq) :
            ((α.endPoint q).proj, α.state q) ∈ α₀.statedEnds)
          have hq₀' : (α₀.endPoint q₀).proj = (α.endPoint q).proj := congrArg Prod.fst hq₀
          rcases h₀.1.subset (α₀.endPoint_mem_support q₀) with hK | ⟨a, ha, hae⟩
          · exact absurd ⟨qm, hqm.2, hqm'.symm.trans (hq.trans hq₀'.symm)⟩ (hdis _ hK)
          · have hb : (𝓡∂ 2).IsBoundaryPoint (α₀.endPoint q₀).proj.1 :=
              α₀.isTangleBand.end_boundary q₀.1 q₀.2
            have e0 : (α₀.endPoint q₀).proj.1 = π a :=
              (congrArg (fun w : FramedPoint S.punctured => w.proj.1) hae).symm
            rw [e0] at hb
            exact absurd hb (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hint a ha))
        · refine .inr ⟨d, hd, Prod.ext ?_ ?_⟩
          · have e1 : column π c r d.1 = G.thickProj k₀ ((β k₀).endPoint p).proj :=
              (congrArg Prod.fst hde).trans hq.symm
            refine Prod.ext ?_ (congrArg (fun w : S.punctured × ℝ => w.2) e1 :)
            refine G.eq_of_proj_eq_same ?_
              (show G.proj k₀ (π' d.1) ∈ G.offCut by rw [hπ]; exact hoff _)
            exact (hπ _).trans (congrArg Prod.fst e1 :)
          · exact (congrArg Prod.snd hde).trans ((hΦn s k₀ p hp).trans (hext k₀ p q hq)).symm
    · rintro x (⟨p₀, rfl⟩ | ⟨d, hd, rfl⟩)
      · exact ⟨ι k₀ p₀, Prod.ext (congrArg (·.proj) (hι k₀ p₀)) (hΦι s k₀ p₀)⟩
      · obtain ⟨q, hq⟩ : (column π c r d.1, d.2) ∈ α.statedEnds := by
          rw [hα.2]; exact .inr ⟨d, hd, rfl⟩
        have hqp : (α.endPoint q).proj = column π c r d.1 := congrArg Prod.fst hq
        rcases hα.1.subset (α.endPoint_mem_support q) with hK | ⟨a, ha, hae⟩
        · exact absurd ⟨d.1, he d hd, hqp.symm⟩ (hdis _ hK)
        · have hb : (𝓡∂ 2).IsBoundaryPoint (π' a) := by
            by_contra hn
            have hi := G.isInteriorPoint_proj
              (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 hn)
            rw [hπ, show π a = (α.endPoint q).proj.1 from
              congrArg (fun w : FramedPoint S.punctured => w.proj.1) hae] at hi
            exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 hi
              (α.isTangleBand.end_boundary q.1 q.2)
          have hw : (⟨column π' c r a, ((0 : EuclideanSpace ℝ (Fin 2)), r)⟩ :
              FramedPoint (G.piece k₀).punctured) ∈ (β k₀).support := by
            rw [hsupp, preimage_columnPiece hπ hoff]
            exact .inr ⟨a, ha, rfl⟩
          obtain ⟨p, hp⟩ := (β k₀).exists_endPoint_of_mem_support hw hb
          have e1 : column π c r a = column π c r d.1 :=
            (congrArg (fun w : FramedPoint S.punctured => w.proj) hae).trans hqp
          have hpos : ((β k₀).endPoint p).proj = column π' c r d.1 := by
            rw [hp]
            refine Prod.ext ?_ (congrArg (fun w : S.punctured × ℝ => w.2) e1 :)
            exact G.eq_of_proj_eq_same
              (show G.proj k₀ (π' a) = G.proj k₀ (π' d.1) by
                rw [hπ, hπ]; exact (congrArg Prod.fst e1 :))
              (show G.proj k₀ (π' a) ∈ G.offCut by rw [hπ]; exact hoff _)
          refine ⟨p, Prod.ext hpos ?_⟩
          show Φ s k₀ p = d.2
          rw [← (congrArg Prod.snd hq : α.state q = d.2)]
          exact hs'.2 k₀ p q (by rw [hpos, hqp]; exact Prod.ext (hπ _) rfl)
  · rw [stateValue]
    symm
    refine Finset.sum_nbij' Φ (fun t k p₀ => t k (ι k p₀)) hΦmem (fun t ht => ?_)
      (fun s _ => funext fun k => funext fun p₀ => hΦι s k p₀) (fun t ht => ?_) fun s hs => ?_
    · simp only [compatibleStates, IsCompatibleState, Finset.mem_filter, Finset.mem_univ,
        true_and] at ht ⊢
      refine ⟨fun k p k' p' hpp => ht.1 _ _ _ _ (by rwa [hιpos, hιpos]), fun k p q₀ hpq => ?_⟩
      obtain ⟨q, hq, hqs⟩ := hE₀ q₀
      rw [← hqs]
      exact ht.2 _ _ _ (by rw [hιpos, hq]; exact hpq)
    · simp only [compatibleStates, IsCompatibleState, Finset.mem_filter, Finset.mem_univ,
        true_and] at ht
      refine funext fun k => funext fun p => ?_
      by_cases hp : p ∈ range (ι k)
      · obtain ⟨p₀, rfl⟩ := hp
        exact hΦι (fun k p₀ => t k (ι k p₀)) k p₀
      · obtain ⟨q, hq⟩ := hover k p hp
        exact ((hΦn (fun k p₀ => t k (ι k p₀)) k p hp).trans (hext k p q hq)).trans
          (ht.2 k p q hq).symm
    · refine congrArg (PiTensorProduct.tprod R) (funext fun k => ?_)
      rcases eq_or_ne k k₀ with rfl | hk
      · rw [update_self]
      · rw [update_of_ne hk]
        refine hv k _ _ (StatedTangle.isIsotopic_of_support_eq ?_ fun p₀ p hpp => ?_)
        · show (β₀ k).support = (β k).support
          rw [hsupp, hβ₀ k, h₀.1, preimage_union, preimage_columnPiece_of_ne hπ hoff _ _ _ hk,
            preimage_columnPiece_of_ne hπ hoff _ _ _ hk]
        · have hp : p = ι k p₀ := (β k).endPoint_injective (by rw [hι]; exact hpp.symm)
          subst hp
          exact hΦι s k p₀

end Canon.SurfaceGluing

end
