import Canon.Other.Proofs.Lemmas.Skein.BandModel.CrossingParity
import Canon.Other.Proofs.Lemmas.Skein.LeadTerm.ConnectedParts
import Canon.Other.Proofs.Lemmas.Skein.QuarterTwist.OffsetExistence

/-!
# Diagrams of winding class zero have offsets

A diagram whose band counts have winding class zero crosses every connected crossingless diagram
beside it an even number of times, so its ports have an offset of the discs.
-/

noncomputable section

open Canon.ChordCalculus
open scoped Manifold ContDiff

namespace Canon.Skein.BandModel

open BandData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Fact (Module.finrank ℝ E = 2)]
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace E F] [IsManifold 𝓘(ℝ, E) ∞ F]
  {o : ManifoldOrientation 𝓘(ℝ, E) F} {G : BandData F}
  {l : List (Port (Fin G.numEdges) × Port (Fin G.numEdges))}

open Classical in
/-- A diagram of winding class zero has an offset. -/
theorem IsBandGraph.exists_isOffset_of_windingCharacter_eq_zero (hG : IsBandGraph o G)
    {W : (Fin G.numEdges → ZMod 2) →+
      (CompactCircleMap 𝓘(ℝ, E) F → ZMod 2)}
    (hW : ∀ p l, IsState G.sideDisc l → ∀ Λ, G.IsAdmissible Λ l →
      ∀ L : FramedLink (𝓘(ℝ, E).prod 𝓘(ℝ)) (F × openUnitInterval),
        L.support = G.supportSet 𝓘(ℝ, E) Λ l → L.windingSign (fun x => p.1 x.1) = (-1) ^
          (W (fun e => (((ends l).countP fun u => side u = (e, false) : ℕ) : ZMod 2)) p).val)
    (hl : IsState G.sideDisc l)
    (h : W (fun e => (((ends l).countP fun u => side u = (e, false) : ℕ) : ZMod 2)) = 0) :
    ∃ c, IsOffset G.sidePos G.sideDisc c (ends l) := by
  refine ChordCalculus.exists_isOffset hG.sidePos_injective (fun _ _ => G.sideDisc_mono) hl.nodup
    hl.partner_mem fun k hk hkc hout => ?_
  obtain ⟨L, hL, hperm⟩ := hk.exists_isConnected_parts
  rw [← ((ends_perm hperm).map _).sum_eq]
  have hflat : ∀ Q : List (List (Port (Fin G.numEdges) × Port (Fin G.numEdges))),
      (∀ q ∈ Q, q ∈ L) → ((ends Q.flatten).map fun t =>
        (numBelow ((ends l).map (key G.sidePos)) (key G.sidePos t) : ZMod 2)).sum = 0 := by
    intro Q
    induction Q with
    | nil => simp
    | cons q Q ih =>
      intro hQ
      rw [List.flatten_cons, ends_append, List.map_append, List.sum_append,
        ih fun r hr => hQ r (by simp [hr]), add_zero]
      have hqk : ∀ x ∈ q, x ∈ k := fun x hx =>
        hperm.mem_iff.1 (List.mem_flatten.2 ⟨q, hQ q (by simp), hx⟩)
      have hqe : ∀ p ∈ ends q, p ∉ ends l := fun p hp => hout p (by
        obtain ⟨x, hx, hpx⟩ := List.mem_flatMap.1 hp
        exact List.mem_flatMap.2 ⟨x, hqk x hx, hpx⟩)
      obtain ⟨hqs, hqc⟩ := hL q (hQ q (by simp))
      have hql : IsState G.sideDisc (q ++ l) := by
        refine ⟨?_, fun p hp => ?_, fun x hx => ?_⟩
        · rw [ends_append]
          exact List.nodup_append.2 ⟨hqs.nodup, hl.nodup, fun p hp p' hp' e => hqe p hp (e ▸ hp')⟩
        · rw [ends_append, List.mem_append] at hp ⊢
          exact hp.imp (hqs.partner_mem p) (hl.partner_mem p)
        · rcases List.mem_append.1 hx with hx | hx
          exacts [hqs.disc_eq x hx, hl.disc_eq x hx]
      have heven := hG.even_crossings_of_windingCharacter_eq_zero hW hqs hqc
        (fun x hx y hy => hkc x (hqk x hx) y (hqk y hy)) hl hql (.inl h)
      rw [← ZMod.natCast_eq_zero_iff_even] at heven
      rw [← heven]
      have hsum : ∀ q' : List (Port (Fin G.numEdges) × Port (Fin G.numEdges)),
          (∀ p ∈ ends q', p ∉ ends l) →
          ((ends q').map fun t =>
              (numBelow ((ends l).map (key G.sidePos)) (key G.sidePos t) : ZMod 2)).sum =
            (((q' ×ˢ l).countP fun z => Cross G.sidePos z.1 z.2 : ℕ) : ZMod 2) := by
        intro q'
        induction q' with
        | nil => simp
        | cons x r ih' =>
          intro hout'
          rw [ends_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
            ih' fun p hp => hout' p (by simp [hp]), List.product_cons, List.countP_append,
            List.countP_map, Nat.cast_add, ← add_assoc,
            ← sum_cross_eq hG.sidePos_injective (hout' x.1 (by simp)) (hout' x.2 (by simp))]
          rfl
      exact hsum q hqe
  exact hflat L fun _ hq => hq

end Canon.Skein.BandModel

end
