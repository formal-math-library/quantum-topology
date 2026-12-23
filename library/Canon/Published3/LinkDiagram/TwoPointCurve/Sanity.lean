import Canon.Published3.LinkDiagram.TwoPointCurve
import Canon.Published3.LinkDiagram.Region
import Canon.Diagram.Prime
import Canon.Lemmas.Diagram.ArcPairCut
import Canon.Lemmas.Diagram.ConnectSum
import Canon.Lemmas.Diagram.Pieces
import Canon.Lemmas.Homfly.Examples

/-!
# Tests of the parts of a link diagram with two ends

* Examples: a diagram cut open at an arc, and each of the two summands of a knot sum.
* The two ends lie between the same two regions of the diagram, so that there is a closed curve that
  meets the diagram in these two arcs only.
* The part on the other side of the curve.
* A diagram in one piece is prime exactly when each of its parts with two ends is the whole diagram,
  cut open at an arc.
* Non-example: two of the three crossings of the trefoil.
-/

namespace Published3.LinkDiagram

open Diagram PD

variable {D : PD} {S : Finset D.Crossing} {u v : D.Dart}

/-- Example. A link diagram cut open at one of its arcs is a part with two ends. -/
theorem isTwoEndedPart_univ (d : D.Dart) : IsTwoEndedPart D Finset.univ d (D.edge d) :=
  ⟨⟨Finset.mem_univ _, Finset.mem_univ _⟩, Or.inr ⟨rfl, fun _ _ => Finset.mem_univ _⟩⟩

/-- Property. The two ends of a part play the same role. -/
theorem IsTwoEndedPart.symm (h : IsTwoEndedPart D S u v) : IsTwoEndedPart D S v u :=
  ⟨h.1.symm, h.2.imp (fun h d hd => (h d hd).trans or_comm) fun h =>
    ⟨by rw [← h.1, D.edge_edge], h.2⟩⟩

/-- Example. The first summand of a knot sum is a part with two ends. -/
theorem isTwoEndedPart_connectSum {D₁ D₂ : PD} (a : D₁.Dart) (b : D₂.Dart) :
    IsTwoEndedPart (D₁.connectSum a D₂ b) (Finset.univ.image (Fin.castAdd D₂.numCrossings))
      (sumInl a b a) (sumInl a b (D₁.edge a)) := by
  have hl : ∀ d : D₁.Dart, (sumInl a b d).1 ∈ Finset.univ.image (Fin.castAdd D₂.numCrossings) :=
    fun d => Finset.mem_image_of_mem _ (Finset.mem_univ d.1)
  have hr : ∀ d : D₂.Dart, (sumInr a b d).1 ∉ Finset.univ.image (Fin.castAdd D₂.numCrossings) := by
    intro d hd
    obtain ⟨c, -, hc⟩ := Finset.mem_image.1 hd
    have hv : c.val = D₁.numCrossings + d.1.val := congrArg Fin.val hc
    have := c.isLt
    omega
  refine ⟨⟨hl _, hl _⟩, Or.inl fun d hd => ?_⟩
  obtain ⟨d, rfl⟩ | ⟨d, rfl⟩ := exists_sumInl_or_sumInr d
  · have hinj := sumInl_injective (a := a) (b := b)
    rw [hinj.eq_iff, hinj.eq_iff]
    by_cases h1 : d = a
    · rw [h1, connectSum_edge_sumInl_self]
      exact iff_of_true (hr _) (Or.inl rfl)
    by_cases h2 : d = D₁.edge a
    · rw [h2, connectSum_edge_sumInl_edge]
      exact iff_of_true (hr _) (Or.inr rfl)
    rw [connectSum_edge_sumInl_of_ne h1 h2]
    exact iff_of_false (not_not_intro (hl _)) (not_or_intro h1 h2)
  · exact absurd hd (hr d)

/-- Property. The two ends lie between the same two regions of the diagram: the region on the right
of the one, followed out of the part, is the region on the left of the other. -/
theorem IsTwoEndedPart.regionAt_eq (h : IsTwoEndedPart D S u v) :
    regionAt D u = regionAt D (D.edge v) ∧ regionAt D v = regionAt D (D.edge u) := by
  have key : ∀ u v : D.Dart, IsTwoEndedPart D S u v → regionAt D u = regionAt D (D.edge v) := by
    rintro u v ⟨⟨hu, -⟩, h | h⟩
    · rw [regionAt_eq_iff]
      by_contra hn
      have hout : ∀ k : ℕ, ((D.nextCorner ^ (k + 1)) u).1 ∉ S := by
        intro k
        induction k with
        | zero => exact (h u hu).2 (Or.inl rfl)
        | succ k ih =>
          intro hk
          have hx : D.nextCorner.SameCycle u ((D.nextCorner ^ (k + 1)) u) :=
            ⟨(k + 1 : ℕ), by rw [zpow_natCast]⟩
          rw [pow_succ', Equiv.Perm.mul_apply] at hk
          generalize (D.nextCorner ^ (k + 1)) u = x at ih hk hx
          rcases (h (D.edge x) hk).1 (by rwa [D.edge_edge]) with e | e
          · exact D.not_sameCycle_nextCorner_edge u
              ((congrArg D.edge e).symm.trans (D.edge_edge x) ▸ hx)
          · exact hn ((congrArg D.edge e).symm.trans (D.edge_edge x) ▸ hx)
      have h1 := hout (orderOf D.nextCorner - 1)
      rw [Nat.sub_add_cancel (orderOf_pos _), pow_orderOf_eq_one] at h1
      exact h1 hu
    · rw [← h.1, D.edge_edge]
  exact ⟨key u v h, key v u h.symm⟩

/-- Property. The two ends are different darts. -/
theorem IsTwoEndedPart.ne (h : IsTwoEndedPart D S u v) : u ≠ v := by
  rintro rfl
  exact D.not_sameCycle_nextCorner_edge u (regionAt_eq_iff.1 h.regionAt_eq.1)

/-- Property. If two different arcs are the ends of a part, the rest of the diagram is a part with
the same ends. -/
theorem IsTwoEndedPart.compl (h : IsTwoEndedPart D S u v) (hne : D.edge u ≠ v) :
    IsTwoEndedPart D Sᶜ (D.edge u) (D.edge v) := by
  obtain ⟨⟨hu, hv⟩, h | h⟩ := h
  · have hu' := (h u hu).2 (Or.inl rfl)
    have hv' := (h v hv).2 (Or.inr rfl)
    refine ⟨⟨Finset.mem_compl.2 hu', Finset.mem_compl.2 hv'⟩, Or.inl fun d hd => ?_⟩
    rw [Finset.mem_compl] at hd ⊢
    rw [not_not]
    refine ⟨fun hd' => ?_, ?_⟩
    · exact ((h _ hd').1 (by rwa [D.edge_edge])).imp (fun e => by rw [← e, D.edge_edge]) fun e => by
        rw [← e, D.edge_edge]
    · rintro (rfl | rfl) <;> rwa [D.edge_edge]
  · exact absurd h.1 hne

/-- Property. A link diagram in one piece is prime exactly when each of its parts with two ends is
the diagram cut open at one arc. -/
theorem isPrime_iff (hD : D.numPieces = 1) :
    D.IsPrime ↔ ∀ S u v, IsTwoEndedPart D S u v → D.edge u = v := by
  refine ⟨fun hp S u v h => ?_, fun hp => ⟨hD.le, fun x y hr hl => ?_⟩⟩
  · have h1 := h.regionAt_eq
    rw [regionAt_eq_iff, regionAt_eq_iff] at h1
    rw [← hp.2 u (D.edge v) h1.1 (by rw [D.edge_edge]; exact h1.2.symm), D.edge_edge]
  · by_contra hne
    have h : D.IsArcPair x y := ⟨Ne.symm hne, hr, hl⟩
    have hcut := (h.cutRaw_isPlanar (D.reachable_of_numPieces_eq_one hD x.1)).2
    have step : ∀ d : D.Dart, Relation.ReflTransGen h.cutRaw.Adj x.1 d.1 →
        Relation.ReflTransGen h.cutRaw.Adj x.1 (D.pairCutPerm x y d).1 := fun d hd =>
      hd.tail ⟨d.2, rfl⟩
    have hy : ¬ Relation.ReflTransGen h.cutRaw.Adj x.1 (D.edge x).1 := fun hx =>
      hcut (by simpa [h.pairCutPerm_edge_fst] using step _ hx)
    have hy' : Relation.ReflTransGen h.cutRaw.Adj x.1 (D.edge y).1 := by
      simpa [h.pairCutPerm_fst] using step x Relation.ReflTransGen.refl
    classical
    refine h.ne ?_
    rw [← D.edge_edge x, ← D.edge_edge y]
    refine congrArg D.edge (hp (Finset.univ.filter (Relation.ReflTransGen h.cutRaw.Adj x.1)) x
      (D.edge y) ⟨⟨?_, ?_⟩, Or.inl fun d hd => ?_⟩)
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hy'⟩
    · rw [Finset.mem_filter] at hd
      have hd := hd.2
      rw [Finset.mem_filter, not_and]
      refine ⟨fun hn => ?_, ?_⟩
      · by_contra hne
        rw [not_or] at hne
        refine hn (Finset.mem_univ _) ?_
        have := step d hd
        rwa [pairCutPerm_of_ne hne.1 ?_ ?_ hne.2] at this
        · rintro rfl
          exact hcut hd
        · rintro rfl
          exact hy hd
      · rintro (rfl | rfl) -
        · exact hy
        · rw [D.edge_edge]
          exact hcut

/-- Non-example. Four arcs lead out of two of the three crossings of the trefoil, so that these are
no part with two ends. -/
theorem not_isTwoEndedPart_trefoil (u v : LinkPoly.HomflyExample.trefoilLeft.Dart) :
    ¬ IsTwoEndedPart _ (Finset.univ.filter fun c => c.val < 2) u v := by
  revert u v
  decide +kernel

end Published3.LinkDiagram
