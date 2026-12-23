/-
A normal closed curve at heights that stack its strands in every triangle.
-/
import Canon.Bridge.Proofs.Skein.Marked.OreFactor
import Canon.Skein.MullerBracelet.Proofs.Positivity.StrandOrder

/-!
# A closed curve with its strands stacked

A simple closed curve in normal position is isotopic, over the same shadow, to one whose strands
pass one above the other in every triangle: its heights at the edges follow an order of the strands
that is the same on both sides of each edge.

## Main results

* `FurtherProofs.exists_isBelow_of_loop`: the closed curve with stacked strands.
-/

noncomputable section

open Set Function Canon Canon.Skein Canon.TriangleGluing
open scoped Manifold

namespace FurtherProofs

variable {S : Canon.MarkedSurface} {G : SurfaceGluing S} {T : IdealTriangulation S}
  {Tp : ∀ k, IdealTriangulation (G.piece k)} {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges}

/-- Levels of the points of a normal diagram on the edges, in the order of given ranks of the
strands. -/
theorem exists_levels_of_strandRank {α : Canon.Skein.Tangle S.punctured}
    {β : ∀ k, Canon.Skein.Tangle (G.piece k).punctured} {c : Fin T.numFaces × Fin 3 → ℕ}
    (hn : G.IsNormal Tp α β) (htri : ∀ k, (G.piece k).IsIdealTriangle) (hG : G.IsCompatible T Tp π)
    (hc : T.gluing.IsCornerData fun l => (c l : ℤ))
    (P : SurfaceGluing.SideCoordinates G T Tp π β c) {R : Spot c → ℕ}
    (hR : ∀ p q, p.1 = q.1 → R p < R q → R (glueSpot hc p) < R (glueSpot hc q)) :
    ∃ lev : S.punctured → ℝ, (∀ q, lev (P.spotPoint q) ∈ Ioo (0 : ℝ) (1 / 2)) ∧
      ∀ p q, p.1 = q.1 → R p < R q → lev (P.spotPoint p) < lev (P.spotPoint q) := by
  classical
  let val : Spot c → ℕ := fun q => (Finset.univ.filter fun p => p.1 = q.1 ∧ R p < R q).card
  have hglue : ∀ q, val (glueSpot hc q) = val q := fun q => by
    have key : ∀ q, ∀ p ∈ Finset.univ.filter fun p => p.1 = q.1 ∧ R p < R q,
        glueSpot hc p ∈ Finset.univ.filter fun p =>
          p.1 = (glueSpot hc q).1 ∧ R p < R (glueSpot hc q) := fun q p hp => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨by rw [glueSpot_fst, glueSpot_fst, hp.1], hR p q hp.1 hp.2⟩
    refine Finset.card_nbij' (glueSpot hc) (glueSpot hc) (fun p hp => ?_) (key q)
      (fun p _ => involutive_glueSpot hc p) fun p _ => involutive_glueSpot hc p
    simpa [involutive_glueSpot hc q] using key _ p hp
  set D : ℝ := 2 * (Fintype.card (Spot c) + 2) with hD
  have hD0 : 0 < D := by positivity
  let lev : S.punctured → ℝ := fun x => if h : ∃ q, P.spotPoint q = x then
    ((val h.choose : ℝ) + 1) / D else 0
  have hlev : ∀ q, lev (P.spotPoint q) = ((val q : ℝ) + 1) / D := fun q => by
    have h : ∃ q', P.spotPoint q' = P.spotPoint q := ⟨q, rfl⟩
    simp only [lev, dif_pos h]
    rcases P.eq_or_eq_glueSpot_of_spotPoint_eq hG hc hn htri h.choose_spec with e | e
    · rw [e]
    · rw [e, hglue]
  refine ⟨lev, fun q => ?_, fun p q hpq h => ?_⟩
  · have hle : (val q : ℝ) ≤ Fintype.card (Spot c) := by exact_mod_cast Finset.card_le_univ _
    rw [hlev]
    refine ⟨by positivity, ?_⟩
    rw [div_lt_iff₀ hD0, hD]
    linarith
  · have hlt : val p < val q := Finset.card_lt_card <|
      (Finset.ssubset_iff_of_subset fun r hr => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        exact ⟨hr.1.trans hpq, hr.2.trans h⟩).2 ⟨p, by simp [hpq, h], by simp⟩
    rw [hlev, hlev, div_lt_div_iff_of_pos_right hD0]
    exact_mod_cast Nat.succ_lt_succ hlt

/-- Closed curves whose height avoids one half and tells apart the points above it stay below. -/
theorem lt_half_of_injOn {α : Canon.Skein.Tangle S.punctured} (harc : α.numArcs = 0)
    (hhalf : ∀ z ∈ α.image, z.2 ≠ 1 / 2) (htop : {z ∈ α.image | 1 / 2 < z.2}.InjOn Prod.snd) :
    ∀ z ∈ α.image, z.2 < 1 / 2 := by
  rintro _ ⟨w, hw, rfl⟩
  rcases hw with hw | hw
  swap
  · obtain ⟨i, -⟩ := mem_iUnion.1 hw
    exact (Fin.cast harc i).elim0
  obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hw
  have hmem : ∀ u, (α.loop i u).proj ∈ α.image := fun u =>
    ⟨_, .inl (mem_iUnion.2 ⟨i, mem_range_self u⟩), rfl⟩
  let τ : ℝ → ℝ := fun u => (α.loop i u).height
  have hτ : Continuous τ := (contMDiff_height.comp (α.isTangleBand.loops.smooth i)).continuous
  have hper : τ.Periodic 1 := fun u => by
    simp only [τ, α.isTangleBand.loops.periodic i u]
  obtain ⟨s, s', e, hs⟩ := exists_eq_of_periodic hτ hper
  have hlow : τ s < 1 / 2 := lt_of_le_of_ne (not_lt.1 fun h => by
    obtain ⟨-, k, hk⟩ := α.isTangleBand.loops.injective i i s s'
      (htop ⟨hmem s, h⟩ ⟨hmem s', h.trans_eq e⟩ e)
    exact hs k hk) (hhalf _ (hmem s))
  refine lt_of_le_of_ne (not_lt.1 fun h => ?_) (hhalf _ (hmem t))
  obtain ⟨u, -, hu⟩ := intermediate_value_uIcc (a := s) (b := t) hτ.continuousOn
    (show (1 / 2 : ℝ) ∈ uIcc (τ s) (τ t) from Icc_subset_uIcc ⟨hlow.le, le_of_lt h⟩)
  exact hhalf _ (hmem u) hu

/-- Spots whose ends lie over one edge of a piece are on one side. -/
theorem fst_eq_of_endEdge_eq {β : ∀ k, Canon.Skein.Tangle (G.piece k).punctured}
    {c : Fin T.numFaces × Fin 3 → ℕ} (P : SurfaceGluing.SideCoordinates G T Tp π β c)
    {q r : Spot c} {k : Fin G.numPieces} {v w : (β k).End} (hq : P.spotEnd q = ⟨k, v⟩)
    (hr : P.spotEnd r = ⟨k, w⟩) (h : (Tp k).endEdge (β k) v = (Tp k).endEdge (β k) w) :
    q.1 = r.1 := by
  let f : (Σ k, (β k).End) → Σ k, Fin (Tp k).numEdges := fun e =>
    ⟨e.1, (Tp e.1).endEdge (β e.1) e.2⟩
  have hf : ∀ q, f (P.spotEnd q) = ⟨P.piece q.1.1, P.edge q.1.1 q.1.2⟩ := fun q =>
    congrArg (Sigma.mk _) (P.place q.1 _).2
  have e : (⟨P.piece q.1.1, P.edge q.1.1 q.1.2⟩ : Σ k, Fin (Tp k).numEdges) =
      ⟨P.piece r.1.1, P.edge r.1.1 r.1.2⟩ := by
    rw [← hf, ← hf, hq, hr]
    exact congrArg (Sigma.mk k) h
  obtain ⟨⟨a, m⟩, i⟩ := q
  obtain ⟨⟨b, n⟩, j⟩ := r
  simp only at e ⊢
  obtain rfl : a = b := P.piece.injective (congrArg Sigma.fst e)
  rw [(P.edge a).injective (eq_of_heq (Sigma.mk.inj e).2)]

/-- **A closed curve with stacked strands.** A simple closed curve in normal position is isotopic to
one in normal position whose strands pass one above the other in every triangle. -/
theorem exists_isBelow_of_loop {α : Canon.Skein.StatedTangle S.punctured}
    {β : ∀ k, Canon.Skein.Tangle (G.piece k).punctured} {c : Fin T.numFaces × Fin 3 → ℕ}
    (hn : G.IsNormal Tp α.toTangle β) (htri : ∀ k, (G.piece k).IsIdealTriangle)
    (hG : G.IsCompatible T Tp π) (hc : T.IsNormalWithColour α.toTangle c) (harc : α.numArcs = 0)
    (hloop : α.numLoops = 1) :
    ∃ (α' : Canon.Skein.StatedTangle S.punctured)
      (β' : ∀ k, Canon.Skein.Tangle (G.piece k).punctured) (r : ∀ k, Fin (β' k).numArcs → ℤ),
      α.IsIsotopic α' ∧ G.IsNormal Tp α'.toTangle β' ∧ (∀ k, Injective (r k)) ∧
      ∀ k i j, r k i < r k j → (β' k).IsBelow i j := by
  classical
  have hcd := hc.isCornerData
  obtain ⟨P⟩ := hn.nonempty_sideCoordinates htri hG hc
  obtain ⟨lab, -, -, htrans, hbd, -, -, -⟩ := hn.exists_strandLabel htri hG hc
  have hsub : Subsingleton (Fin α.numLoops ⊕ Fin α.numArcs) :=
    Fintype.card_le_one_iff_subsingleton.1 (by simp [hloop, harc])
  obtain ⟨R, hR₁, hR₂, hR₃⟩ := exists_strandRank hcd
    (fun q hq => by
      have h := hbd q hq
      rcases hl : lab q with i | i
      · rw [hl] at h
        exact Bool.false_ne_true h
      · exact (Fin.cast harc i).elim0)
    fun p q => htrans (IsAlongStrand hcd p) (fun _ => isAlongStrand_otherEnd_iff hcd)
      (fun _ => isAlongStrand_glueSpot_iff hcd) p q (Subsingleton.elim _ _) ⟨0, .inl rfl⟩
  obtain ⟨lev, hlev, hlt⟩ := exists_levels_of_strandRank hn htri hG hcd P hR₂
  -- the curve at these levels
  have := S.secondCountableTopology_carrier
  have : LocallyCompactSpace S.punctured := S.punctured.isOpen.locallyCompactSpace
  obtain ⟨α', hiso, hd', -, hsh, -, hhalf, htop, htr, hatX⟩ :=
    α.exists_levelled hn.isEmbeddedDiagram (X := range P.spotPoint) (finite_range _) lev
      (by rintro _ ⟨q, rfl⟩; exact hlev q) (r := fun a b => a.IsIsotopic b) id
      (fun h h' => .trans _ _ _ h h') fun u hu p => (Fin.cast harc p.1).elim0
  have harc' : α'.numArcs = 0 := (Canon.MarkedSurface.numArcs_eq hiso).symm.trans harc
  have hlow := lt_half_of_injOn harc' hhalf fun z hz z' hz' => htop z hz.1 z' hz'.1 hz.2
  -- a crossing has a spot, and its height is the level of the spot
  have hspot : ∀ z ∈ α'.image, ∀ e, (z.1 : S.carrier) ∈ (T.edge e).inner →
      ∃ q, P.spotPoint q = z.1 := fun z hz e he =>
    P.exists_spotPoint_eq hG hn htri he (hsh ▸ mem_image_of_mem _ hz)
  have hheight : ∀ z ∈ α'.image, ∀ q, P.spotPoint q = z.1 → z.2 = lev (P.spotPoint q) :=
    fun z hz q hq => by
      rw [hq]
      exact hatX z hz (hlow z hz) ⟨q, hq⟩
  -- spots over one edge can be put on one side of it
  have hinj : ∀ p q, T.side p.1.1 p.1.2 = T.side q.1.1 q.1.2 →
      lev (P.spotPoint p) = lev (P.spotPoint q) → P.spotPoint p = P.spotPoint q := by
    have key : ∀ p q, p.1 = q.1 → lev (P.spotPoint p) = lev (P.spotPoint q) → p = q :=
      fun p q h e => by
        rcases lt_trichotomy (R p) (R q) with h' | h' | h'
        · exact absurd e (hlt p q h h').ne
        · rcases hR₃ p q h' with h'' | h''
          · exact h''.symm
          · exact absurd (h.trans (congrArg Sigma.fst h'')).symm (otherEnd_fst_ne p)
        · exact absurd e (hlt q p h.symm h').ne'
    intro p q h e
    by_cases hpq : p.1 = q.1
    · rw [key p q hpq e]
    · rw [← P.spotPoint_glueSpot hcd q] at e ⊢
      rw [key p _ (by rw [glueSpot_fst, glueSide_eq_of_side_eq hpq h]) e]
  obtain ⟨β', hn'⟩ := hn.exists_isNormal_of_heights hG hd' hsh htr fun e _ z hz z' hz' hzz => by
    obtain ⟨q, hq⟩ := hspot z hz.1 e hz.2
    obtain ⟨q', hq'⟩ := hspot z' hz'.1 e hz'.2
    have hside : ∀ q z, P.spotPoint q = z → (z : S.carrier) ∈ (T.edge e).inner →
        T.side q.1.1 q.1.2 = e := fun q z hq hz => by
      by_contra hne
      exact Set.disjoint_left.1 (T.edge_disjoint hne) (P.spotPoint_mem_edge hG q) (hq ▸ hz)
    refine hd'.injOn_fst hz.1 hz'.1 ?_
    rw [← hq, ← hq']
    refine hinj q q' ((hside q _ hq hz.2).trans (hside q' _ hq' hz'.2).symm) ?_
    rw [← hheight z hz.1 q hq, ← hheight z' hz'.1 q' hq', hzz]
  have hd'' : ∀ k, (β' k).IsEmbeddedDiagram := hn'.isPreimage.isEmbeddedDiagram hd'
  -- the spots of the ends
  have hex : ∀ k (i : Fin (β' k).numArcs), ∃ (q : Spot c) (v : (β k).End), P.spotEnd q = ⟨k, v⟩ ∧
      ((β k).endPoint v).proj.1 = ((β' k).endPoint (i, false)).proj.1 ∧
      ((β k).endPoint (v.1, !v.2)).proj.1 = ((β' k).endPoint (i, true)).proj.1 := fun k i => by
    obtain ⟨v, h₁, h₂⟩ := hn.exists_arc_ends hsh hd' hn'.isPreimage k (i, false)
    obtain ⟨q, hq⟩ := P.spotEnd_surjective ⟨k, v⟩
    exact ⟨q, v, hq, h₁, h₂⟩
  choose q v hq hv hv' using hex
  have hend : ∀ k (a : (β' k).End), ∃ (p : Spot c) (w : (β k).End), R p = R (q k a.1) ∧
      P.spotEnd p = ⟨k, w⟩ ∧ ((β k).endPoint w).proj.1 = ((β' k).endPoint a).proj.1 := by
    rintro k ⟨i, _ | _⟩
    · exact ⟨q k i, v k i, rfl, hq k i, hv k i⟩
    · exact ⟨otherEnd c (q k i), _, hR₁ _, by rw [P.spotEnd_otherEnd, hq]; rfl, hv' k i⟩
  choose p w hp hpw hw using hend
  have hlev' : ∀ k (a : (β' k).End), ((β' k).endPoint a).height = lev (P.spotPoint (p k a)) :=
    fun k a => hheight (G.thickProj k ((β' k).endPoint a).proj)
      ⟨_, (hn'.isPreimage k).subset ((β' k).endPoint_mem_support a), rfl⟩ _ <| by
        rw [SurfaceGluing.SideCoordinates.spotPoint, hpw]
        exact congrArg (G.proj k) (hw k a)
  have hedge : ∀ k (a : (β' k).End), (Tp k).endEdge (β k) (w k a) = (Tp k).endEdge (β' k) a :=
    fun k a => (Tp k).endEdge_eq_iff.2 <| by
      show (((β k).endPoint (w k a)).proj.1 : (G.piece k).carrier) ∈ _
      rw [hw]
      exact (Tp k).endOnEdge_endEdge (β' k) a
  refine ⟨α', β', fun k i => R (q k i), hiso, hn', fun k i j h => ?_, fun k i j hij =>
    ⟨fun s hs t ht e => ?_, fun x y hxy => ?_⟩⟩
  · have hsame : ∀ b, ((β' k).endPoint (j, false)).proj.1 = ((β' k).endPoint (i, b)).proj.1 →
        i = j := fun b e =>
      ((hd'' k).2.2.2.2 j i _ (endTime_mem false) _ (endTime_mem b) e).1.symm
    rcases hR₃ _ _ (Nat.cast_injective (R := ℤ) h) with e | e
    · have e' := hq k j
      rw [e, hq] at e'
      exact hsame false (by rw [← hv, ← hv, eq_of_heq (Sigma.mk.inj e').2])
    · have e' := hq k j
      rw [e, P.spotEnd_otherEnd, hq] at e'
      exact hsame true (by rw [← hv, ← hv', ← eq_of_heq (Sigma.mk.inj e').2])
  · obtain ⟨rfl, -⟩ := (hd'' k).2.2.2.2 i j s hs t ht e
    exact absurd hij (lt_irrefl _)
  · have hside : (p k (i, x)).1 = (p k (j, y)).1 := by
      refine fst_eq_of_endEdge_eq P (hpw k _) (hpw k _) ?_
      rw [hedge, hedge]
      have hmem := fun a => (Tp k).endOnEdge_endEdge (β' k) a
      refine hxy.elim (fun h => .symm ?_) fun h => ?_ <;>
        exact (Tp k).endEdge_eq_iff.2 ((Tp k).mem_edge_of_sameBoundaryEdge h (hmem _))
    rw [hlev', hlev']
    refine hlt _ _ hside ?_
    rw [hp, hp]
    exact Nat.cast_lt.1 hij

end FurtherProofs

end
