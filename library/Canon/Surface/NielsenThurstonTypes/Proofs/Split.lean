/-
Splits of representatives reduce the mapping class.
-/
import Canon.Lemmas.Surface.FatGraph.LoopConjugation
import Canon.Lemmas.Surface.FatGraph.Splitting.ClassWalk
import Canon.Lemmas.Surface.FatGraph.Splitting.Paired
import Canon.Surface.NielsenThurstonTypes.Proofs.Reducible

/-!
# Splits

A representative which carries a system of chords that does not fill into itself gives a proper
subgraph of an expansion of its graph which the mapping class preserves.  When the representative
is irreducible and grows, this subgraph branches, so the class is reducible.

* `Surface.FatGraph.loopHomotopic_homeomorph_walkLoop`: an induced map and its homeomorphism agree
  on loops.
* `Surface.FatGraph.Represents.isReducibleClass_of_isSplit`: a split reduces the class.
-/

noncomputable section

open Set Function
open scoped Manifold

namespace Surface

namespace FatGraph

/-- A homeomorphism carries the loop of a closed path to the loop of its image under a map it
induces. -/
theorem loopHomotopic_homeomorph_walkLoop {X Y : FatGraph} {w : WalkMap X Y}
    {Φ : X.Thickening ≃ₜ Y.Thickening} (h : w.IsInducedBy Φ) {u : X.Dart} {l : List X.Dart}
    (hl : X.IsWalk u l u) :
    LoopHomotopic (Φ ∘ X.walkLoop u l) (Y.walkLoop (w.base u) (w.wordImage l)) := by
  obtain ⟨F, hF, hh⟩ := h
  exact loopHomotopic_walkLoop_wordImage hF hh hl

theorem walkLoop_congr {X : FatGraph} {u v : X.Dart} {l : List X.Dart} (h : X.IsWalk v l v)
    (hu : X.SameVertex u v) : X.walkLoop u l = X.walkLoop v l :=
  funext fun _ => congrArg X.toThickening (h.pathPoint_congr hu _)

variable {G : FatGraph} {E : Set (G.Dart × ℕ)}

namespace Cut

variable {C : G.Cut}

/-- An edge path which lifts to an expansion is one of the collapsed graph. -/
theorem isWalk_of_isLiftWalk {X : C.graph.Expansion} {u v : C.graph.Dart}
    {l : List C.graph.Dart} (h : X.IsLiftWalk u l v) : C.graph.IsWalk u l v := by
  have hbase : ∀ a, C.graph.SameVertex a (X.map.base (X.lift a)) := fun a => by
    have ha := X.map.isWalk (X.lift a)
    rw [X.word_lift] at ha
    exact ha.1.symm
  have hw := X.map.isWalk_wordImage h
  have he : X.map.wordImage (l.map X.lift) = l := by
    simp [WalkMap.wordImage, List.flatMap_map, X.word_lift]
  rw [he] at hw
  exact (hw.congr_start (hbase u)).congr_end (hbase v).symm

/-- The homeomorphism of an expansion carries the loop of a lifted path to that of the path. -/
theorem loopHomotopic_homeo_walkLoop {X : C.graph.Expansion} {u : C.graph.Dart}
    {l : List C.graph.Dart} (h : X.IsLiftWalk u l u) :
    LoopHomotopic (X.homeo ∘ X.graph.walkLoop (X.lift u) (l.map X.lift))
      (C.graph.walkLoop u l) := by
  have hh := loopHomotopic_homeomorph_walkLoop X.isInducedBy h
  rw [show X.map.wordImage (l.map X.lift) = l by
    simp [WalkMap.wordImage, List.flatMap_map, X.word_lift]] at hh
  have ha := X.map.isWalk (X.lift u)
  rw [X.word_lift] at ha
  rwa [walkLoop_congr (isWalk_of_isLiftWalk h) ha.1] at hh

end Cut

variable {S Sbar : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) 1 S] [TopologicalSpace Sbar] {ι : S → Sbar} {γ n : ℕ}
  {o : Manifold.Orientation (𝓡 2) S} {f : HomeoMod o (∅ : Set S)} {g : FatMap G G}

/-- **Splits.**  An irreducible growing representative with a split makes the class reducible. -/
theorem Represents.isReducibleClass_of_isSplit (hS : IsPuncturedSurface ι γ n)
    (hg : Represents g f) (hirr : g.IsIrreducible) (hgrowth : 1 < g.growth) (hs : g.IsSplit E) :
    IsReducibleClass f := by
  classical
  have hE := hs.isChordSystem
  obtain ⟨C, hC, hcov⟩ := hE.exists_cut
  obtain ⟨p₀, q₀, hpq, hnr⟩ := Cut.IsGood.exists_not_related (C := C) hE hcov fun h => by
    by_contra hn'
    simp only [not_exists, not_and, not_not] at hn'
    exact hs.not_isFilling ⟨h, hn'⟩
  obtain ⟨X, hX, hleaf, x₀, hx₀⟩ := exists_expansion (Cut.IsGood.isVertexPartition hE)
    (hC.exists_ne_related hE) hpq hnr
  have hR := (Cut.IsGood.isVertexPartition (C := C) hE).equivalence
  obtain ⟨θ, φ, gb, F, rfl, hw, hb, hF, hh⟩ := hg
  obtain ⟨Φ, hΦ⟩ := C.exists_isInducedBy
  let θX : X.graph.Thickening ≃ₜ S := (X.homeo.trans Φ.symm).trans θ
  by_cases hthree : ∃ a b c, C.Related E a b ∧ C.Related E a c ∧ a ≠ b ∧ c ≠ a ∧ c ≠ b
  swap
  · -- every class is a pair
    exfalso
    have hpair : ∀ {a b c}, C.Related E a b → C.Related E a c → b ≠ a → c ≠ a → b = c :=
      fun h h' hb hc => by_contra fun hne =>
        hthree ⟨_, _, _, h, h', hb.symm, hc, Ne.symm hne⟩
    have hinl : ∀ {a : G.Dart} {rb}, ¬ C.Related E (.inl a) (.inr rb) := fun {a rb} h => by
      have e := hpair h (hR.trans h (Cut.IsGood.related_loop rb.1 rb.2))
        Sum.inr_ne_inl Sum.inr_ne_inl
      have := congrArg Prod.snd (Sum.inr.inj e)
      revert this
      cases rb.2 <;> simp
    have hex : ∀ a : G.Dart, ∃ b, C.Related E (.inl a) (.inl b) ∧ b ≠ a := fun a => by
      obtain ⟨q, hq, hqa⟩ := hC.exists_ne_related hE (.inl a)
      rcases q with b | rb
      · exact ⟨b, hq, fun e => hqa (congrArg Sum.inl e)⟩
      · exact absurd hq hinl
    choose μ hμr hμ using hex
    have hμu : ∀ {a b : G.Dart}, C.Related E (.inl a) (.inl b) → b ≠ a → b = μ a :=
      fun {a b} h hb => Sum.inl.inj (hpair h (hμr a) (fun e => hb (Sum.inl.inj e))
        fun e => hμ a (Sum.inl.inj e))
    refine hs.false_of_paired hirr hgrowth μ hμ
      (fun a => (hμu (hR.symm (hμr a)) (Ne.symm (hμ a))).symm)
      (fun a => C.sameVertex_iff.1 ((Cut.IsGood.isVertexPartition hE).sameVertex (hμr a)))
      (fun a r har => hμu (hC.related_mateDart hE har) fun e => ?_) fun a b hab => ?_
    · obtain ⟨rb, hrb⟩ := hC.exists_related_inr hE har e
      exact hinl hrb
    · have hB := isCyclicOrder_btw G
      obtain ⟨hne₁, hne₂, hne₃⟩ := hab.ne
      have hμb : μ b ≠ a := fun e => hne₂ (by
        rw [← e]
        exact hμu (hR.symm (hμr b)) (Ne.symm (hμ b)))
      have hμb' : μ b ≠ μ a := fun e => hne₁ (by
        have h₁ := hμu (hR.symm (hμr a)) (Ne.symm (hμ a))
        have h₂ := hμu (hR.symm (hμr b)) (Ne.symm (hμ b))
        rw [h₁, h₂, e])
      refine (hB.total (hab.1.trans (C.sameVertex_iff.1
        ((Cut.IsGood.isVertexPartition hE).sameVertex (hμr b))))
        hab.2.1 hμb.symm hμb' hne₃).resolve_right fun h => ?_
      have hr := (Cut.IsGood.isVertexPartition hE).noncrossing (hμr a) (hμr b) (C.btw_inl hab)
        (C.btw_inl h)
      exact hne₂ (hμu hr hne₁.symm)
  -- the lifts of the darts span a preserved subgraph with a branch
  obtain ⟨a, b, c, hab, hac, hne, hca, hcb⟩ := hthree
  have hA : X.graph.IsSubgraph (range X.lift) := by
    rintro _ ⟨d, rfl⟩
    exact ⟨C.graph.τ d, X.lift_τ d⟩
  refine isReducibleClass_of_branch hS θX hleaf hA (fun e => hx₀ (e ▸ mem_univ x₀)) φ
    (fun u l hl hlA => ?_) ?_ (mem_range_self a) (mem_range_self b) (mem_range_self c)
    ((hX a b).2 hab) ((hX a c).2 hac) (fun e => hne (X.injective_lift e))
    (fun e => hca (X.injective_lift e)) fun e => hcb (X.injective_lift e)
  swap
  · rintro _ ⟨d, rfl⟩
    obtain ⟨q, hq, hqd⟩ := hC.exists_ne_related hE (C.graph.τ d)
    rw [← X.lift_τ]
    exact ⟨X.lift q, mem_range_self q, (hX _ _).2 hq, fun e => hqd (X.injective_lift e)⟩
  obtain ⟨l, rfl⟩ : ∃ l' : List C.graph.Dart, l = l'.map X.lift := by
    clear hl
    induction l with
    | nil => exact ⟨[], rfl⟩
    | cons z l ih =>
      obtain ⟨d, rfl⟩ := hlA z List.mem_cons_self
      obtain ⟨l', rfl⟩ := ih fun x hx => hlA x (List.mem_cons_of_mem _ hx)
      exact ⟨d :: l', rfl⟩
  rcases l with _ | ⟨d, l⟩
  · -- a constant loop
    set z := θX.symm (φ.1 (θX (X.graph.toThickening (Space.mk u 0)))) with hz
    obtain ⟨v, hv⟩ := exists_loopHomotopic_walkLoop_nil z
    refine ⟨v, [], isWalk_refl v, fun x hx => absurd hx List.not_mem_nil, ?_⟩
    refine Eq.subst (motive := fun c => LoopHomotopic c _) (funext fun t => ?_)
      (hv.comp θX.continuous)
    show θX z = _
    rw [hz, Homeomorph.apply_symm_apply, comp_apply, comp_apply, walkLoop, List.map_nil,
      pathPoint_nil]
  -- the start may be moved to the first dart
  have hld : X.IsLiftWalk d (d :: l) d := by
    have hlu : X.graph.SameVertex u (X.lift d) := hl.1
    exact (hl.congr_start hlu.symm).congr_end hlu
  have hloop : X.graph.walkLoop u ((d :: l).map X.lift) =
      X.graph.walkLoop (X.lift d) ((d :: l).map X.lift) := walkLoop_congr hld hl.1
  obtain ⟨P, m, hP, hPl, hm, hPm⟩ := hs.exists_liftWalk hC hcov hX hw hld
  refine ⟨X.lift (g.classDart C E d), m.map X.lift, hm, fun x hx => ?_, ?_⟩
  · obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact mem_range_self y
  rw [hloop]
  have hY := Cut.isWalk_of_isLiftWalk hld
  have hmY := Cut.isWalk_of_isLiftWalk hm
  have hsv := C.sameVertex_collapse_above d
  -- the loop of the lift is that of the path above it
  have h₁ : LoopHomotopic (θX ∘ X.graph.walkLoop (X.lift d) ((d :: l).map X.lift))
      (θ ∘ G.blowUp.walkLoop (C.above d) P) := by
    have hwY := C.collapse.isWalk_wordImage hP
    have h := (loopHomotopic_homeomorph_walkLoop hΦ hP).trans
      (loopHomotopic_walkLoop_of_pathEquiv hwY
        ((hY.congr_start hsv).congr_end hsv.symm) hPl)
    rw [walkLoop_congr hY hsv] at h
    have h' := ((Cut.loopHomotopic_homeo_walkLoop hld).trans h.symm).comp
      (θ.continuous.comp Φ.symm.continuous)
    simp only [comp_def, θX, Homeomorph.trans_apply, Homeomorph.symm_apply_apply] at h' ⊢
    exact h'
  -- the image of that path gives the lifted path again
  have h₂ : LoopHomotopic (θ ∘ G.blowUp.walkLoop (gb.base (C.above d)) (gb.wordImage P))
      (θX ∘ X.graph.walkLoop (X.lift (g.classDart C E d)) (m.map X.lift)) := by
    have hgP := gb.isWalk_wordImage hP
    have hwY := C.collapse.isWalk_wordImage hgP
    have htail := FatMap.isWalk_classTail (g := g) (C := C) (E := E) d
    rw [← hb] at htail
    have hW := htail.revWalk.append (hmY.append htail)
    have hc := loopHomotopic_walkLoop_conj htail.revWalk hmY
    rw [revWalk_revWalk] at hc
    rw [List.append_assoc] at hPm
    have h := ((loopHomotopic_homeomorph_walkLoop hΦ hgP).trans
      (loopHomotopic_walkLoop_of_pathEquiv hwY hW hPm)).trans
        (hc.trans (Cut.loopHomotopic_homeo_walkLoop hm).symm)
    have h' := h.comp (θ.continuous.comp Φ.symm.continuous)
    simp only [comp_def, θX, Homeomorph.trans_apply, Homeomorph.symm_apply_apply] at h' ⊢
    exact h'
  -- in between the homeomorphism follows the representative
  have h₃ : LoopHomotopic (φ.1 ∘ θ ∘ G.blowUp.walkLoop (C.above d) P)
      (θ ∘ G.blowUp.walkLoop (gb.base (C.above d)) (gb.wordImage P)) :=
    loopHomotopic_walkLoop_wordImage hF hh hP
  exact (h₁.comp φ.1.continuous).trans (h₃.trans h₂)

end FatGraph

end Surface

end
