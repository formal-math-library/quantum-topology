import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.FanWalk
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.CornerParallelTurns
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.LeadingTerm.TurnForced

/-!
# The states of an arc that turns twice

An arc with two positive ends whose segments turn one way up to a time and the other way after it
has one compatible state without bad arcs: all signs are positive.

## Main results

* `Canon.IdealTriangulation.CrossesAlong.exists_turnsAcross`
* `Canon.SurfaceGluing.IsNormal.eq_one_of_turnsTwice`
-/

noncomputable section

open Set Filter Function
open scoped Topology

namespace Canon

variable {S : MarkedSurface}

/-- Off the edges a path through the faces is running across a face. -/
lemma IdealTriangulation.CrossesAlong.exists_turnsAcross {T : IdealTriangulation S}
    {γ : ℝ → S.carrier} {c : Fin T.numFaces × Fin 3 → ℕ} {a e : ℝ}
    {s t : Fin T.numFaces × Fin 3} {H : List (Fin T.numFaces × Fin 3)}
    (h : T.CrossesAlong γ c a s H e t) {u : ℝ} (hu : u ∈ Ioo a e) (hus : γ u ∉ T.skeleton) :
    ∃ a' b' s₁ s₂, u ∈ Ioo a' b' ∧ T.TurnsAcross γ a' b' s₁ s₂ := by
  induction h with
  | last hr => exact ⟨_, _, _, _, hu, hr⟩
  | @cross a b e s h s' H t hr _ _ _ _ ih =>
    rcases lt_trichotomy u b with hub | rfl | hub
    · exact ⟨a, b, _, _, ⟨hu.1, hub⟩, hr⟩
    · exact absurd (.inr (mem_iUnion.2 ⟨_, hr.right_mem⟩)) hus
    · exact ih ⟨hub, hu.2⟩

namespace SurfaceGluing

open Skein IdealTriangulation

variable {G : SurfaceGluing S} {T : IdealTriangulation S}
  {Tp : ∀ k, IdealTriangulation (G.piece k)} {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges}
  {α : StatedTangle S.punctured} {β : ∀ k, Tangle (G.piece k).punctured}

/-- **One state counts for an arc that turns twice**: if all signs of a diagram of one arc are
positive and it turns twice, a compatible state without bad arcs is positive. -/
theorem IsNormal.eq_one_of_turnsTwice (hn : G.IsNormal Tp α.toTangle β)
    (hpiece : ∀ k, (G.piece k).IsIdealTriangle) (hG : G.IsCompatible T Tp π) (hα : α.IsPlus)
    (hloop : α.numLoops = 0) {i : Fin α.numArcs} (hone : ∀ i', i' = i) {τ : ℝ}
    (hturn : T.TurnsTwice (α.toTangle.arcShadow i) τ) {b : ∀ k, Fin (β k).numArcs → Bool}
    (hb : ∀ k j, ∃ f n, (Tp k).side f (n + 1) = (Tp k).endEdge (β k) (j, b k j) ∧
      (Tp k).side f n = (Tp k).endEdge (β k) (j, !b k j))
    {s : ∀ k, (β k).End → ℤˣ} (hs : G.IsCompatibleState α β s) (hbad : HasNoBadArc b s)
    (k : Fin G.numPieces) (p : (β k).End) : s k p = 1 := by
  classical
  obtain ⟨col, hcol⟩ := hn.exists_isNormalWithColour hpiece hG
  obtain ⟨s₀, H, t₀, hc⟩ := hcol.exists_crossesAlong i
  obtain ⟨-, hτs, hrule⟩ := hturn
  -- with all signs changed and the other ends chosen all ends are forced
  set α' : StatedTangle S.punctured := ⟨α.toTangle, fun _ => -1⟩
  have hs' : G.IsCompatibleState α' β fun k p => -s k p :=
    ⟨fun k p k' p' e => congrArg Neg.neg (hs.1 k p k' p' e), fun k p q e =>
      congrArg Neg.neg ((hs.2 k p q e).trans (hα q))⟩
  have hbad' : HasNoBadArc (fun k j => !b k j) fun k p => -s k p := fun k j h => hbad k j
    ⟨neg_eq_iff_eq_neg.1 (by simpa using h.2), by simpa using h.1⟩
  suffices hf : G.IsForcedMinus α' β (fun k j => !b k j) k p from
    neg_inj.1 (hs'.eq_neg_one_of_isForcedMinus hbad' hf)
  obtain ⟨t, ht, e⟩ : ∃ t ∈ Icc (0 : ℝ) 1,
      (α.arc i t).proj.1 = G.proj k ((β k).endPoint p).proj.1 := by
    rcases (hn.isPreimage k).subset ((β k).endPoint_mem_support p) with h | h
    · obtain ⟨l, -⟩ := mem_iUnion.1 h
      exact (Fin.cast hloop l).elim0
    · obtain ⟨i', t, ht, e⟩ := mem_iUnion.1 h
      obtain rfl := hone i'
      exact ⟨t, ht, congrArg (fun z : FramedPoint S.punctured => z.proj.1) e⟩
  -- the later end of a segment is chosen before the time, the earlier one after it
  have key : ∀ k (j : Fin (β k).numArcs) (c : Bool) (t t' : ℝ),
      t ∈ Icc (0 : ℝ) 1 → t' ∈ Icc (0 : ℝ) 1 →
      (α.arc i t).proj.1 = G.proj k ((β k).endPoint (j, c)).proj.1 →
      (α.arc i t').proj.1 = G.proj k ((β k).endPoint (j, !c)).proj.1 → t' < t →
      (t ≤ τ → b k j = c) ∧ (τ ≤ t' → b k j = !c) := by
    intro k j c t t' ht ht' e e' hlt
    obtain ⟨⟨hl, hr', hoff⟩, hseg⟩ :=
      hn.exists_endEdge_of_turnsAcross hpiece hG ht ht' e e' hlt
    obtain ⟨v, hv⟩ : (Ioo t' t).Nonempty := nonempty_Ioo.2 hlt
    obtain ⟨ta, tb, r₁, r₂, hvI, hr⟩ :=
      hc.exists_turnsAcross ⟨ht'.1.trans_lt hv.1, hv.2.trans_le ht.2⟩ (hoff v hv)
    obtain ⟨rfl, rfl, f, d, e₁, e₂⟩ := hseg hr hvI hv
    obtain ⟨hbefore, hafter⟩ :=
      hrule ht'.1 hlt ht.2 hl hr' hoff hr.left_sector hr.right_sector
    refine ⟨fun h => eq_of_side_succ (hpiece k) (Tp k) _ (hb k j) ⟨f, r₁.2 + d, ?_, e₁⟩,
      fun h => eq_of_side_succ (hpiece k) (Tp k) _ (hb k j) ⟨f, r₂.2 + d, ?_, ?_⟩⟩
    · rw [← e₂, congrArg Prod.snd (hbefore h)]
      exact congrArg _ (by simp only [cornerExit, if_true]; abel)
    · rw [← e₁, congrArg Prod.snd (hafter h)]
      exact congrArg _ (by
        simp only [cornerExit, Bool.false_eq_true, if_false]
        exact (show ∀ a c : Fin 3, a + 2 + c + 1 = a + c by decide) _ _)
    · rw [Bool.not_not]
      exact e₂
  have hτ : ∀ {k} {j : Fin (β k).numArcs} {c : Bool} {t t' : ℝ},
      t ∈ Icc (0 : ℝ) 1 → t' ∈ Icc (0 : ℝ) 1 →
      (α.arc i t).proj.1 = G.proj k ((β k).endPoint (j, c)).proj.1 →
      (α.arc i t').proj.1 = G.proj k ((β k).endPoint (j, !c)).proj.1 → t' < t →
      t ≤ τ ∨ τ ≤ t' := fun ht ht' e e' hlt => by
    by_contra h
    push Not at h
    exact (hn.exists_endEdge_of_turnsAcross hpiece hG ht ht' e e' hlt).1.2.2 τ ⟨h.2, h.1⟩ hτs
  rcases le_total t τ with h | h
  · refine hn.isForcedMinus_of_chosen (α := α') (d := false) (θ := τ) rfl _ ?_ k p ht e
      (by simpa using h)
    intro k j c t t' ht ht' e e' hc
    simp only [Bool.false_eq_true, if_false] at hc
    have := (key k j (!c) t' t ht' ht e' (by rw [Bool.not_not]; exact e) hc.1).1 hc.2
    show (!b k j) = c
    rw [this, Bool.not_not]
  · refine hn.isForcedMinus_of_chosen (α := α') (d := true) (θ := τ) rfl _ ?_ k p ht e
      (by simpa using h)
    intro k j c t t' ht ht' e e' hc
    simp only [if_true] at hc
    show (!b k j) = c
    rw [(key k j c t t' ht ht' e e' hc.1).2 hc.2, Bool.not_not]

end SurfaceGluing

end Canon

end
