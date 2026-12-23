import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.GlueSides

/-!
# Gluing two ribbon graphs along a set

Let two ribbon graphs reach an open set only at finitely many points of its boundary, show the
same near these points, and have their coupons and free ends away from them. Then the first outside
the set and the second inside make a ribbon graph, which is closed when the first is and the second
has no free end inside.

## Main results

* `Canon.Skein.RibbonPicture.exists_glue_graph`, `Canon.Skein.RibbonPicture.exists_glue`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace RibbonArrangement

/-- The pieces of `A` outside `U` and those of `B` inside. -/
def glue (A B : RibbonArrangement κ Coupon I M) (U : Set M) : RibbonArrangement κ Coupon I M where
  Loop := {i // ¬A.LoopIn U i} ⊕ {i // B.LoopIn U i}
  Arc := {k // ¬A.ArcIn U k} ⊕ {k // B.ArcIn U k}
  Square := {c // ¬A.SquareIn U c} ⊕ {c // B.SquareIn U c}
  finite_loop := inferInstance
  finite_arc := inferInstance
  finite_square := inferInstance
  loop := Sum.elim (fun i => A.loop i.1) fun i => B.loop i.1
  arc := Sum.elim (fun k => A.arc k.1) fun k => B.arc k.1
  square := Sum.elim (fun c => A.square c.1) fun c => B.square c.1
  loopColour := Sum.elim (fun i => A.loopColour i.1) fun i => B.loopColour i.1
  arcColour := Sum.elim (fun k => A.arcColour k.1) fun k => B.arcColour k.1
  label := Sum.elim (fun c => A.label c.1) fun c => B.label c.1

variable {A B : RibbonArrangement κ Coupon I M} {U X : Set M}
  (hA : A.IsJoinable) (hB : B.IsJoinable) (hAc : A.IsCutAlong U X) (hBc : B.IsCutAlong U X)
  (hag : ∀ x ∈ X, ∃ V, IsOpen V ∧ x ∈ V ∧ ∀ d : RibbonPoint κ I M,
    d.framed.proj ∈ V → (d ∈ A.picture.ribbons ↔ d ∈ B.picture.ribbons))

omit [IsManifold I ∞ M] in
/-- A point of an arc is a point of the picture. -/
lemma arc_mem_ribbonSet (k : A.Arc) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (A.arc k t).proj ∈ A.picture.ribbonSet :=
  ⟨_, .inr (mem_iUnion.2 ⟨k, mem_framedPoints ht⟩), rfl⟩

include hA in
/-- The arcs at a junction are the only ones at its point. -/
lemma eq_of_endPoint_eq {k l m : A.Arc} (hj : A.IsJunction k l) {b : Fin 2}
    (h : A.endPoint (m, b) = A.endPoint (k, 1)) : (m = k ∧ b = 1) ∨ (m = l ∧ b = 0) := by
  have h' : (A.arc m ((b : ℕ) : ℝ)).proj = (A.arc k 1).proj := by simpa [endPoint] using h
  rcases hA.arc_meet m k _ (arcEnd_mem_Icc b) 1 (right_mem_Icc.2 zero_le_one) h' with
    ⟨hm, hb⟩ | ⟨-, he, -⟩ | ⟨hb, -, hj'⟩
  · exact .inl ⟨hm, Fin.ext (Nat.cast_injective (R := ℝ) (by simpa using hb))⟩
  · exact absurd he one_ne_zero
  · exact .inr ⟨hA.junction_right_unique hj' hj,
      Fin.ext (Nat.cast_injective (R := ℝ) (by simpa using hb))⟩

include hAc in
/-- An end of an outer arc is off the set. -/
lemma endPoint_notMem {k : A.Arc} (h : ¬A.ArcIn U k) (b : Fin 2) : A.endPoint (k, b) ∉ U :=
  hAc.arc_out k h _ (arcEnd_mem_Icc b)

include hA hB hAc hBc hag in
/-- Where an outer end of one arrangement is an inner end of the other, the arcs go on. -/
lemma junction_of_meet [T2Space M] {k : A.Arc} (hk : ¬A.ArcIn U k) {m : B.Arc}
    (hm : B.ArcIn U m) {b b' : Fin 2} (h : A.endPoint (k, b) = B.endPoint (m, b')) :
    (b = 1 ∧ b' = 0 ∧ (A.glue B U).IsJunction (.inl ⟨k, hk⟩) (.inr ⟨m, hm⟩)) ∨
      (b = 0 ∧ b' = 1 ∧ (A.glue B U).IsJunction (.inr ⟨m, hm⟩) (.inl ⟨k, hk⟩)) := by
  have hX : A.endPoint (k, b) ∈ X :=
    (h ▸ hBc.end_in m hm b').resolve_left (endPoint_notMem hAc hk b)
  obtain ⟨V, hV, hxV, hagree⟩ := hag _ hX
  obtain ⟨k₀, l₀, k₁, l₁, hj, hj', hk₀, hk₁, he₁, he₀, hcol⟩ :=
    exists_matching_junctions hA hAc hBc hX (arc_mem_ribbonSet k (arcEnd_mem_Icc b)) hV hxV hagree
  rcases eq_of_endPoint_eq hA hj hk₀.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases eq_of_endPoint_eq hB hj' (h.symm.trans hk₁.symm) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact absurd ((he₁.arcIn_iff hAc hBc).1 hm) hk
  · exact .inl ⟨rfl, rfl, hj.of_hasEndAs (HasEndAs.refl _ _) he₀ rfl
      (hj'.colour_eq.symm.trans (hcol.symm.trans hj.colour_eq))⟩
  · exact .inr ⟨rfl, rfl, hj.of_hasEndAs he₁ (HasEndAs.refl _ _) hcol.symm rfl⟩
  · exact absurd ((he₀.arcIn_iff hAc hBc).1 hm) hk

include hAc hBc in
/-- An outer end of the glued arrangement is attached exactly as before. -/
lemma isAttached_inl_iff (k : {k // ¬A.ArcIn U k}) (b : Fin 2) :
    (A.glue B U).IsAttached (.inl k, b) ↔ A.IsAttached (k.1, b) := by
  constructor
  · rintro ⟨⟨c | c, p⟩, h⟩
    · exact ⟨⟨c.1, p⟩, h⟩
    · have h' : A.endPoint (k.1, b) = B.portAt ⟨c.1, p⟩ := h
      exact absurd (h'.symm ▸
        (hBc.square_in _ c.2 _ ((B.label c.1).portPoint_mem p) : B.portAt ⟨c.1, p⟩ ∈ U))
        (endPoint_notMem hAc k.2 b)
  · rintro ⟨⟨c, p⟩, h⟩
    refine ⟨⟨.inl ⟨c, fun hc => endPoint_notMem hAc k.2 b ?_⟩, p⟩, h⟩
    exact h.symm ▸ hAc.square_in c hc _ ((A.label c).portPoint_mem p)

include hAc hBc in
/-- An inner end of the glued arrangement is attached exactly as before. -/
lemma isAttached_inr_iff (k : {k // B.ArcIn U k}) (b : Fin 2) :
    (A.glue B U).IsAttached (.inr k, b) ↔ B.IsAttached (k.1, b) := by
  constructor
  · rintro ⟨⟨c | c, p⟩, h⟩
    · exact absurd (hBc.end_in _ k.2 b) (show B.endPoint (k.1, b) ∉ U ∪ X from
        h.symm ▸ hAc.square_out _ c.2 _ ((A.label c.1).portPoint_mem p))
    · exact ⟨⟨c.1, p⟩, h⟩
  · rintro ⟨⟨c, p⟩, h⟩
    refine ⟨⟨.inr ⟨c, ?_⟩, p⟩, h⟩
    by_contra hc
    exact (h ▸ hBc.square_out c hc _ ((B.label c).portPoint_mem p) : B.endPoint (k.1, b) ∉ U ∪ X)
      (hBc.end_in _ k.2 b)

include hA hB hAc hBc hag in
/-- The glued arrangement is joinable. -/
theorem isJoinable_glue [T2Space M] : (A.glue B U).IsJoinable := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hcross : ∀ (k : {k // ¬A.ArcIn U k}) (m : {k // B.ArcIn U k}), ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ t ∈ Icc (0 : ℝ) 1, (A.arc k.1 s).proj = (B.arc m.1 t).proj →
      (s = 1 ∧ t = 0 ∧ (A.glue B U).IsJunction (.inl k) (.inr m)) ∨
        (s = 0 ∧ t = 1 ∧ (A.glue B U).IsJunction (.inr m) (.inl k)) := by
    intro k m s hs t ht h
    have hnU := hAc.arc_out _ k.2 s hs
    obtain ⟨b', rfl⟩ : ∃ b' : Fin 2, t = ((b' : ℕ) : ℝ) := by
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | hi
      exacts [⟨0, by simp⟩, ⟨1, by simp⟩, absurd (h ▸ hBc.arc_in _ m.2 t hi) hnU]
    have hin : (B.arc m.1 ((b' : ℕ) : ℝ)).proj ∈ U ∪ X := hBc.end_in _ m.2 b'
    have hX : (A.arc k.1 s).proj ∈ X := (h ▸ hin).resolve_left hnU
    obtain ⟨b, rfl⟩ : ∃ b : Fin 2, s = ((b : ℕ) : ℝ) := by
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hi
      exacts [⟨0, by simp⟩, ⟨1, by simp⟩, absurd hX fun hX => disjoint_left.1 hAc.inner_notMem
        (.inr (mem_iUnion.2 ⟨k.1, s, hi, rfl⟩)) hX]
    rcases junction_of_meet hA hB hAc hBc hag k.2 m.2 h with ⟨rfl, rfl, hj⟩ | ⟨rfl, rfl, hj⟩
    exacts [.inl ⟨by simp, by simp, hj⟩, .inr ⟨by simp, by simp, hj⟩]
  exact
    { loop_regular := fun i => by rcases i with i | i; exacts [hA.loop_regular _, hB.loop_regular _]
      loop_periodic := fun i => by
        rcases i with i | i; exacts [hA.loop_periodic _, hB.loop_periodic _]
      loop_injective := fun i j s t h => by
        rcases i with i | i <;> rcases j with j | j
        · obtain ⟨e, hk⟩ := hA.loop_injective _ _ s t h
          exact ⟨congrArg Sum.inl (Subtype.ext e), hk⟩
        · exact absurd (h ▸ hBc.loop_in _ j.2 t) (hAc.loop_out _ i.2 s)
        · exact absurd (h.symm ▸ hBc.loop_in _ i.2 s) (hAc.loop_out _ j.2 t)
        · obtain ⟨e, hk⟩ := hB.loop_injective _ _ s t h
          exact ⟨congrArg Sum.inr (Subtype.ext e), hk⟩
      arc_regular := fun k => by rcases k with k | k; exacts [hA.arc_regular _, hB.arc_regular _]
      arc_meet := fun k l s hs t ht h => by
        rcases k with k | k <;> rcases l with l | l
        · rcases hA.arc_meet _ _ s hs t ht h with ⟨e, e'⟩ | ⟨e, e', hj⟩ | ⟨e, e', hj⟩
          exacts [.inl ⟨congrArg Sum.inl (Subtype.ext e), e'⟩,
            .inr (.inl ⟨e, e', hj.of_hasEndAs (HasEndAs.refl _ _) (HasEndAs.refl _ _) rfl rfl⟩),
            .inr (.inr ⟨e, e', hj.of_hasEndAs (HasEndAs.refl _ _) (HasEndAs.refl _ _) rfl rfl⟩)]
        · exact .inr (hcross k l s hs t ht h)
        · rcases hcross l k t ht s hs h.symm with ⟨e, e', hj⟩ | ⟨e, e', hj⟩
          exacts [.inr (.inr ⟨e', e, hj⟩), .inr (.inl ⟨e', e, hj⟩)]
        · rcases hB.arc_meet _ _ s hs t ht h with ⟨e, e'⟩ | ⟨e, e', hj⟩ | ⟨e, e', hj⟩
          exacts [.inl ⟨congrArg Sum.inr (Subtype.ext e), e'⟩,
            .inr (.inl ⟨e, e', hj.of_hasEndAs (HasEndAs.refl _ _) (HasEndAs.refl _ _) rfl rfl⟩),
            .inr (.inr ⟨e, e', hj.of_hasEndAs (HasEndAs.refl _ _) (HasEndAs.refl _ _) rfl rfl⟩)]
      loop_ne_arc := fun i k s t ht h => by
        rcases i with i | i <;> rcases k with k | k
        · exact hA.loop_ne_arc _ _ s t ht h
        · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | hi
          · have h' : B.endPoint (k.1, 0) = (A.loop i.1 s).proj := by
              simpa [endPoint, glue] using h.symm
            exact (h' ▸ hBc.end_in _ k.2 0).elim (hAc.loop_out _ i.2 s) fun hX =>
              disjoint_left.1 hAc.inner_notMem (.inl (mem_iUnion.2 ⟨i.1, s, rfl⟩)) hX
          · have h' : B.endPoint (k.1, 1) = (A.loop i.1 s).proj := by
              simpa [endPoint, glue] using h.symm
            exact (h' ▸ hBc.end_in _ k.2 1).elim (hAc.loop_out _ i.2 s) fun hX =>
              disjoint_left.1 hAc.inner_notMem (.inl (mem_iUnion.2 ⟨i.1, s, rfl⟩)) hX
          · exact hAc.loop_out _ i.2 s (h ▸ hBc.arc_in _ k.2 t hi)
        · exact hAc.arc_out _ k.2 t ht (h ▸ hBc.loop_in _ i.2 s)
        · exact hB.loop_ne_arc _ _ s t ht h
      smooth_square := fun c => by
        rcases c with c | c; exacts [hA.smooth_square _, hB.smooth_square _]
      immersed_square := fun c => by
        rcases c with c | c; exacts [hA.immersed_square _, hB.immersed_square _]
      injOn_square := fun c d p hp q hq h => by
        rcases c with c | c <;> rcases d with d | d
        · obtain ⟨e, e'⟩ := hA.injOn_square _ _ p hp q hq h
          exact ⟨congrArg Sum.inl (Subtype.ext e), e'⟩
        · exact absurd (.inl (h ▸ hBc.square_in _ d.2 q hq)) (hAc.square_out _ c.2 p hp)
        · exact absurd (.inl (h.symm ▸ hBc.square_in _ c.2 p hp)) (hAc.square_out _ d.2 q hq)
        · obtain ⟨e, e'⟩ := hB.injOn_square _ _ p hp q hq h
          exact ⟨congrArg Sum.inr (Subtype.ext e), e'⟩
      loop_notMem_square := fun i s c => by
        rcases i with i | i <;> rcases c with c | c
        · exact hA.loop_notMem_square _ s _
        · rintro ⟨p, hp, h⟩
          exact hAc.loop_out _ i.2 s (h ▸ hBc.square_in _ c.2 p hp)
        · rintro ⟨p, hp, h⟩
          exact hAc.square_out _ c.2 p hp (.inl (h.symm ▸ hBc.loop_in _ i.2 s))
        · exact hB.loop_notMem_square _ s _
      arc_notMem_square := fun k t ht c => by
        rcases k with k | k <;> rcases c with c | c
        · exact hA.arc_notMem_square _ t ht _
        · rintro ⟨p, hp, h⟩
          exact hAc.arc_out _ k.2 t (Ioo_subset_Icc_self ht) (h ▸ hBc.square_in _ c.2 p hp)
        · rintro ⟨p, hp, h⟩
          exact hAc.square_out _ c.2 p hp (.inl (h.symm ▸ hBc.arc_in _ k.2 t ht))
        · exact hB.arc_notMem_square _ t ht _
      end_notMem_square := fun q hq c => by
        obtain ⟨k | k, b⟩ := q <;> rcases c with c | c
        · exact hA.end_notMem_square (k.1, b) (mt (isAttached_inl_iff hAc hBc k b).2 hq) _
        · rintro ⟨p, hp, h⟩
          exact endPoint_notMem hAc k.2 b (show A.endPoint (k.1, b) ∈ U from
            (h ▸ hBc.square_in _ c.2 p hp : A.endPoint (k.1, b) ∈ U))
        · rintro ⟨p, hp, h⟩
          exact hAc.square_out _ c.2 p hp (h.symm ▸ hBc.end_in _ k.2 b)
        · exact hB.end_notMem_square (k.1, b) (mt (isAttached_inr_iff hAc hBc k b).2 hq) _
      port_used := fun ⟨c, p⟩ => by
        rcases c with c | c
        · obtain ⟨⟨k, b⟩, hq⟩ := hA.port_used ⟨c.1, p⟩
          refine ⟨(.inl ⟨k, fun hk => ?_⟩, b), hq⟩
          exact (show A.portAt ⟨c.1, p⟩ ∉ U ∪ X from hAc.square_out _ c.2 _
            ((A.label c.1).portPoint_mem p)) (hq ▸ hAc.end_in k hk b)
        · obtain ⟨⟨k, b⟩, hq⟩ := hB.port_used ⟨c.1, p⟩
          refine ⟨(.inr ⟨k, ?_⟩, b), hq⟩
          by_contra hk
          exact endPoint_notMem hBc hk b
            (hq.symm ▸ hBc.square_in _ c.2 _ ((B.label c.1).portPoint_mem p))
      attached := fun k b c p h => by
        rcases k with k | k <;> rcases c with c | c
        · exact hA.attached _ b _ p h
        · exact absurd (show A.endPoint (k.1, b) ∈ U from
            h.symm ▸ hBc.square_in _ c.2 _ ((B.label c.1).portPoint_mem p))
            (endPoint_notMem hAc k.2 b)
        · have h' : B.endPoint (k.1, b) = A.portAt ⟨c.1, p⟩ := h
          exact absurd (h' ▸ hBc.end_in _ k.2 b) (show A.portAt ⟨c.1, p⟩ ∉ U ∪ X from
            hAc.square_out _ c.2 _ ((A.label c.1).portPoint_mem p))
        · exact hB.attached _ b _ p h }

include hA hB hAc hBc hag in
/-- The unattached ends of the glued arrangement in a set are at junctions, when those of the
outer one outside `U` and those of the inner one in `U ∪ X` are. -/
theorem isPairedIn_glue [T2Space M] {S : Set M} (hp : A.IsPairedIn (S \ U))
    (hq : B.IsPairedIn (S ∩ (U ∪ X))) : (A.glue B U).IsPairedIn S := by
  rintro (k | k)
  · constructor <;> intro hn hm
    · obtain ⟨l, hj⟩ := (hp k.1).1 (mt (isAttached_inl_iff hAc hBc k 1).2 hn)
        ⟨hm, endPoint_notMem hAc k.2 1⟩
      by_cases hl : A.ArcIn U l
      · have hX : A.endPoint (k.1, 1) ∈ X :=
          (hj.endPoint_eq ▸ hAc.end_in l hl 0).resolve_left (endPoint_notMem hAc k.2 1)
        obtain ⟨V, hV, hxV, hagree⟩ := hag _ hX
        obtain ⟨k₀, l₀, k₁, l₁, hj₀, hj₁, hk₀, -, -, he₀, hcol⟩ := exists_matching_junctions hA hAc
          hBc hX (arc_mem_ribbonSet k.1 (arcEnd_mem_Icc 1)) hV hxV hagree
        rcases eq_of_endPoint_eq hA hj₀ hk₀.symm with ⟨rfl, -⟩ | ⟨-, h⟩
        · obtain rfl := hA.junction_right_unique hj hj₀
          exact ⟨.inr ⟨l₁, (he₀.arcIn_iff hAc hBc).2 hl⟩, hj.of_hasEndAs (HasEndAs.refl _ _) he₀
            rfl (hj₁.colour_eq.symm.trans (hcol.symm.trans hj.colour_eq))⟩
        · exact absurd h one_ne_zero
      · exact ⟨.inl ⟨l, hl⟩, hj.of_hasEndAs (HasEndAs.refl _ _) (HasEndAs.refl _ _) rfl rfl⟩
    · obtain ⟨l, hj⟩ := (hp k.1).2 (mt (isAttached_inl_iff hAc hBc k 0).2 hn)
        ⟨hm, endPoint_notMem hAc k.2 0⟩
      by_cases hl : A.ArcIn U l
      · have hX : A.endPoint (k.1, 0) ∈ X :=
          (hj.endPoint_eq ▸ hAc.end_in l hl 1).resolve_left (endPoint_notMem hAc k.2 0)
        obtain ⟨V, hV, hxV, hagree⟩ := hag _ hX
        obtain ⟨k₀, l₀, k₁, l₁, hj₀, -, hk₀, -, he₁, -, hcol⟩ := exists_matching_junctions hA hAc
          hBc hX (arc_mem_ribbonSet k.1 (arcEnd_mem_Icc 0)) hV hxV hagree
        rcases eq_of_endPoint_eq hA hj₀ hk₀.symm with ⟨-, h⟩ | ⟨rfl, -⟩
        · exact absurd h zero_ne_one
        · obtain rfl := hA.junction_left_unique hj hj₀
          exact ⟨.inr ⟨k₁, (he₁.arcIn_iff hAc hBc).2 hl⟩,
            hj.of_hasEndAs he₁ (HasEndAs.refl _ _) hcol.symm rfl⟩
      · exact ⟨.inl ⟨l, hl⟩, hj.of_hasEndAs (HasEndAs.refl _ _) (HasEndAs.refl _ _) rfl rfl⟩
  · constructor <;> intro hn hm
    · obtain ⟨l, hj⟩ := (hq k.1).1 (mt (isAttached_inr_iff hAc hBc k 1).2 hn)
        ⟨hm, hBc.end_in _ k.2 1⟩
      by_cases hl : B.ArcIn U l
      · exact ⟨.inr ⟨l, hl⟩, hj.of_hasEndAs (HasEndAs.refl _ _) (HasEndAs.refl _ _) rfl rfl⟩
      · have hX : B.endPoint (k.1, 1) ∈ X :=
          (hBc.end_in _ k.2 1).resolve_left (hj.endPoint_eq ▸ endPoint_notMem hBc hl 0)
        obtain ⟨V, hV, hxV, hagree⟩ := hag _ hX
        obtain ⟨d, hd, hdx⟩ : B.endPoint (k.1, 1) ∈ B.picture.ribbonSet :=
          arc_mem_ribbonSet k.1 (arcEnd_mem_Icc 1)
        obtain ⟨k₀, l₀, k₁, l₁, hj₀, hj₁, -, hk₁, he₁, he₀, hcol⟩ := exists_matching_junctions hA
          hAc hBc hX ⟨d, (hagree d (by rw [← hdx] at hxV; exact hxV)).2 hd, hdx⟩ hV hxV hagree
        rcases eq_of_endPoint_eq hB hj₁ hk₁.symm with ⟨rfl, -⟩ | ⟨-, h⟩
        · obtain rfl := hB.junction_right_unique hj hj₁
          exact ⟨.inl ⟨l₀, fun h => hl ((he₀.arcIn_iff hAc hBc).2 h)⟩,
            hj₀.of_hasEndAs he₁ (HasEndAs.refl _ _) hcol.symm rfl⟩
        · exact absurd h one_ne_zero
    · obtain ⟨l, hj⟩ := (hq k.1).2 (mt (isAttached_inr_iff hAc hBc k 0).2 hn)
        ⟨hm, hBc.end_in _ k.2 0⟩
      by_cases hl : B.ArcIn U l
      · exact ⟨.inr ⟨l, hl⟩, hj.of_hasEndAs (HasEndAs.refl _ _) (HasEndAs.refl _ _) rfl rfl⟩
      · have hX : B.endPoint (k.1, 0) ∈ X :=
          (hBc.end_in _ k.2 0).resolve_left (hj.endPoint_eq ▸ endPoint_notMem hBc hl 1)
        obtain ⟨V, hV, hxV, hagree⟩ := hag _ hX
        obtain ⟨d, hd, hdx⟩ : B.endPoint (k.1, 0) ∈ B.picture.ribbonSet :=
          arc_mem_ribbonSet k.1 (arcEnd_mem_Icc 0)
        obtain ⟨k₀, l₀, k₁, l₁, hj₀, hj₁, -, hk₁, he₁, he₀, hcol⟩ := exists_matching_junctions hA
          hAc hBc hX ⟨d, (hagree d (by rw [← hdx] at hxV; exact hxV)).2 hd, hdx⟩ hV hxV hagree
        rcases eq_of_endPoint_eq hB hj₁ hk₁.symm with ⟨-, h⟩ | ⟨rfl, -⟩
        · exact absurd h zero_ne_one
        · obtain rfl := hB.junction_left_unique hj hj₁
          exact ⟨.inl ⟨k₀, fun h => hl ((he₁.arcIn_iff hAc hBc).2 h)⟩,
            hj₀.of_hasEndAs (HasEndAs.refl _ _) he₀ rfl
              (hj₁.colour_eq.symm.trans (hcol.symm.trans hj₀.colour_eq))⟩

include hA hB hAc hBc hag in
/-- The picture of the glued arrangement is that of the outer one outside and of the inner one
inside. -/
theorem picture_glue [T2Space M] :
    (A.glue B U).picture = (A.picture.restrict Uᶜ).union (B.picture.restrict U) := by
  refine Prod.ext (Set.ext fun d => ⟨?_, ?_⟩) (Set.ext fun c => ⟨?_, ?_⟩)
  · rintro (h | h) <;> obtain ⟨i | i, hi⟩ := mem_iUnion.1 h
    · obtain ⟨t, -, e⟩ := exists_of_mem_framedPoints hi
      exact .inl ⟨.inl (mem_iUnion.2 ⟨i.1, hi⟩), e ▸ hAc.loop_out _ i.2 t⟩
    · obtain ⟨t, -, e⟩ := exists_of_mem_framedPoints hi
      exact .inr ⟨.inl (mem_iUnion.2 ⟨i.1, hi⟩), e ▸ hBc.loop_in _ i.2 t⟩
    · obtain ⟨t, ht, e⟩ := exists_of_mem_framedPoints hi
      exact .inl ⟨.inr (mem_iUnion.2 ⟨i.1, hi⟩), e ▸ hAc.arc_out _ i.2 t ht⟩
    · obtain ⟨t, ht, e⟩ := exists_of_mem_framedPoints hi
      by_cases hU : d.framed.proj ∈ U
      · exact .inr ⟨.inr (mem_iUnion.2 ⟨i.1, hi⟩), hU⟩
      obtain ⟨b, rfl⟩ : ∃ b : Fin 2, t = ((b : ℕ) : ℝ) := by
        rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | hi'
        exacts [⟨0, by simp⟩, ⟨1, by simp⟩, absurd (e ▸ hBc.arc_in _ i.2 t hi') hU]
      have e' : B.endPoint (i.1, b) = d.framed.proj := e
      obtain ⟨V, hV, hxV, hagree⟩ := hag _ ((e' ▸ hBc.end_in _ i.2 b).resolve_left hU)
      exact .inl ⟨(hagree d hxV).2 (.inr (mem_iUnion.2 ⟨i.1, hi⟩)), hU⟩
  · rintro (⟨h | h, hU⟩ | ⟨h | h, hU⟩) <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h
    · obtain ⟨t, -, e⟩ := exists_of_mem_framedPoints hi
      exact .inl (mem_iUnion.2 ⟨.inl ⟨i, fun h => hU (e ▸ hAc.loop_in i h t)⟩, hi⟩)
    · by_cases hin : A.ArcIn U i
      swap
      · exact .inr (mem_iUnion.2 ⟨.inl ⟨i, hin⟩, hi⟩)
      obtain ⟨t, ht, e⟩ := exists_of_mem_framedPoints hi
      obtain ⟨b, rfl⟩ : ∃ b : Fin 2, t = ((b : ℕ) : ℝ) := by
        rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | hi'
        exacts [⟨0, by simp⟩, ⟨1, by simp⟩, absurd (e ▸ hAc.arc_in _ hin t hi') hU]
      have e' : A.endPoint (i, b) = d.framed.proj := e
      have hX : d.framed.proj ∈ X := (e' ▸ hAc.end_in _ hin b).resolve_left hU
      obtain ⟨V, hV, hxV, hagree⟩ := hag _ hX
      obtain ⟨k₀, l₀, k₁, l₁, hj₀, hj₁, hk₀, hk₁, he₁, he₀, hcol⟩ := exists_matching_junctions hA
        hAc hBc hX ⟨d, .inr (mem_iUnion.2 ⟨i, hi⟩), rfl⟩ hV hxV hagree
      have hB' : d ∈ B.picture.ribbons := (hagree d hxV).1 (.inr (mem_iUnion.2 ⟨i, hi⟩))
      have hkey : ∀ m, d ∈ framedPoints (B.arc m) (B.arcColour m) (Icc 0 1) → B.ArcIn U m →
          d ∈ (A.glue B U).picture.ribbons := fun m hm hin' =>
        .inr (mem_iUnion.2 ⟨.inr ⟨m, hin'⟩, hm⟩)
      obtain ⟨g, α, β, hg⟩ := hj₁
      have hdg : d.framed.proj = (g 0).proj := by
        rw [← hg.left_apply, ← hk₁]
        simp [endPoint]
      have hend : d ∈ framedPoints (B.arc k₁) (B.arcColour k₁) (Icc 0 1) ∧
          d ∈ framedPoints (B.arc l₁) (B.arcColour l₁) (Icc 0 1) := by
        have hiff := hg.mem_framedPoints_iff hB hdg
        rcases hB' with hB' | hB' <;> obtain ⟨m, hm⟩ := mem_iUnion.1 hB'
        · obtain ⟨t', -, e''⟩ := exists_of_mem_framedPoints hm
          exact absurd hX (disjoint_left.1 hBc.inner_notMem (.inl (mem_iUnion.2 ⟨m, t', e''⟩)))
        · obtain ⟨t', ht', e''⟩ := exists_of_mem_framedPoints hm
          obtain ⟨b₁, rfl⟩ : ∃ b₁ : Fin 2, t' = ((b₁ : ℕ) : ℝ) := by
            rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht' with rfl | rfl | hi'
            exacts [⟨0, by simp⟩, ⟨1, by simp⟩, absurd hX (disjoint_left.1 hBc.inner_notMem
              (.inr (mem_iUnion.2 ⟨m, t', hi', e''⟩)))]
          rcases eq_of_endPoint_eq hB ⟨g, α, β, hg⟩ (e''.trans hk₁.symm) with ⟨rfl, -⟩ | ⟨rfl, -⟩
          exacts [⟨hm, hiff.1 hm⟩, ⟨hiff.2 hm, hm⟩]
      rcases eq_of_endPoint_eq hA hj₀ (e.trans hk₀.symm) with ⟨rfl, -⟩ | ⟨rfl, -⟩
      exacts [hkey _ hend.1 ((he₁.arcIn_iff hAc hBc).2 hin),
        hkey _ hend.2 ((he₀.arcIn_iff hAc hBc).2 hin)]
    · obtain ⟨t, -, e⟩ := exists_of_mem_framedPoints hi
      exact .inl (mem_iUnion.2 ⟨.inr ⟨i, not_not.1 fun h => hBc.loop_out i h t (e ▸ hU)⟩, hi⟩)
    · obtain ⟨t, ht, e⟩ := exists_of_mem_framedPoints hi
      exact .inr (mem_iUnion.2 ⟨.inr ⟨i, not_not.1 fun h => hBc.arc_out i h t ht (e ▸ hU)⟩, hi⟩)
  · rintro ⟨c | c, rfl⟩
    · exact .inl ⟨⟨c.1, rfl⟩, ⟨0, left_mem_Icc.2 zero_le_one⟩, c.2⟩
    · exact .inr ⟨⟨c.1, rfl⟩, ⟨0, left_mem_Icc.2 zero_le_one⟩, c.2⟩
  · rintro (⟨⟨c, rfl⟩, p, hp⟩ | ⟨⟨c, rfl⟩, p, hp⟩)
    · exact ⟨.inl ⟨c, fun h => hp (hAc.square_in c h p p.2)⟩, rfl⟩
    · exact ⟨.inr ⟨c, not_not.1 fun h => hBc.square_out c h p p.2 (.inl hp)⟩, rfl⟩

end RibbonArrangement

namespace RibbonPicture

/-- A graph outside an open set and a graph inside make a graph, when both reach the set only at
finitely many points of its boundary, show the same near these, and have every coupon on one side
and every free end and coupon away from them. Its free ends avoid every set that has none of the
free ends of the first outside and none of those of the second inside. -/
theorem exists_glue_graph [T2Space M] (T S : EmbeddedRibbonGraph κ Coupon I M) {U : Set M}
    (hU : IsOpen U) (X : Finset M) (hX : Disjoint (X : Set M) U)
    (hTc : closure ((ofGraph T).ribbonSet ∩ U) ∩ (ofGraph T).ribbonSet ⊆ U ∪ X)
    (hSc : closure ((ofGraph S).ribbonSet ∩ U) ∩ (ofGraph S).ribbonSet ⊆ U ∪ X)
    (hTk : ∀ c, (∀ p ∈ Icc (0 : ℝ × ℝ) 1, T.coupon c p ∈ U) ∨
      ∀ p ∈ Icc (0 : ℝ × ℝ) 1, T.coupon c p ∉ U ∪ X)
    (hSk : ∀ c, (∀ p ∈ Icc (0 : ℝ × ℝ) 1, S.coupon c p ∈ U) ∨
      ∀ p ∈ Icc (0 : ℝ × ℝ) 1, S.coupon c p ∉ U ∪ X)
    (hTf : ∀ i b k, T.endpoint (i, b) = Sum.inr k → (T.edge i ((b : ℕ) : ℝ)).proj ∉ (X : Set M))
    (hSf : ∀ i b k, S.endpoint (i, b) = Sum.inr k → (S.edge i ((b : ℕ) : ℝ)).proj ∉ (X : Set M))
    (hag : ∀ x ∈ X, ∃ V, IsOpen V ∧ x ∈ V ∧ ∀ d : RibbonPoint κ I M,
      d.framed.proj ∈ V → (d ∈ (ofGraph T).ribbons ↔ d ∈ (ofGraph S).ribbons))
    {R : Set M} (hTR : ∀ i b k, T.endpoint (i, b) = Sum.inr k →
      (T.edge i ((b : ℕ) : ℝ)).proj ∉ R \ U)
    (hSR : ∀ i b k, S.endpoint (i, b) = Sum.inr k →
      (S.edge i ((b : ℕ) : ℝ)).proj ∉ R ∩ (U ∪ X)) :
    ∃ T' : EmbeddedRibbonGraph κ Coupon I M,
      ofGraph T' = ((ofGraph T).restrict Uᶜ).union ((ofGraph S).restrict U) ∧
        ∀ i b k, T'.endpoint (i, b) = Sum.inr k → (T'.edge i ((b : ℕ) : ℝ)).proj ∉ R := by
  obtain ⟨A, hA, hAp, hApair, hAc⟩ := T.isJoinable_arrangement.exists_isCutAlong hU X hX
    (by rw [T.picture_arrangement]; exact hTc) hTk (T.isPairedIn_arrangement hTf)
  obtain ⟨B, hB, hBp, hBpair, hBc⟩ := S.isJoinable_arrangement.exists_isCutAlong hU X hX
    (by rw [S.picture_arrangement]; exact hSc) hSk (S.isPairedIn_arrangement hSf)
  rw [T.picture_arrangement] at hAp
  rw [S.picture_arrangement] at hBp
  rw [← hAp, ← hBp] at hag ⊢
  obtain ⟨T', hT', hfree⟩ := (RibbonArrangement.isJoinable_glue hA hB hAc hBc hag).exists_graph
    (RibbonArrangement.isPairedIn_glue hA hB hAc hBc hag
      (hApair _ (T.isPairedIn_arrangement hTR)) (hBpair _ (S.isPairedIn_arrangement hSR)))
  exact ⟨T', hT'.trans (RibbonArrangement.picture_glue hA hB hAc hBc hag), hfree⟩

/-- A closed graph outside an open set and a graph inside make a closed graph, when both reach the
set only at finitely many points of its boundary, show the same near these, have every coupon on
one side and away from them, and the inner graph has no free end there. -/
theorem exists_glue [T2Space M] (T : ClosedEmbeddedRibbonGraph κ Coupon I M)
    (S : EmbeddedRibbonGraph κ Coupon I M) {U : Set M} (hU : IsOpen U) (X : Finset M)
    (hX : Disjoint (X : Set M) U)
    (hTc : closure ((ofGraph T.1).ribbonSet ∩ U) ∩ (ofGraph T.1).ribbonSet ⊆ U ∪ X)
    (hSc : closure ((ofGraph S).ribbonSet ∩ U) ∩ (ofGraph S).ribbonSet ⊆ U ∪ X)
    (hTk : ∀ c, (∀ p ∈ Icc (0 : ℝ × ℝ) 1, T.1.coupon c p ∈ U) ∨
      ∀ p ∈ Icc (0 : ℝ × ℝ) 1, T.1.coupon c p ∉ U ∪ X)
    (hSk : ∀ c, (∀ p ∈ Icc (0 : ℝ × ℝ) 1, S.coupon c p ∈ U) ∨
      ∀ p ∈ Icc (0 : ℝ × ℝ) 1, S.coupon c p ∉ U ∪ X)
    (hSf : ∀ i b k, S.endpoint (i, b) = Sum.inr k →
      (S.edge i ((b : ℕ) : ℝ)).proj ∉ U ∪ X)
    (hag : ∀ x ∈ X, ∃ V, IsOpen V ∧ x ∈ V ∧ ∀ d : RibbonPoint κ I M,
      d.framed.proj ∈ V → (d ∈ (ofGraph T.1).ribbons ↔ d ∈ (ofGraph S).ribbons)) :
    ∃ T' : ClosedEmbeddedRibbonGraph κ Coupon I M,
      ofGraph T'.1 = ((ofGraph T.1).restrict Uᶜ).union ((ofGraph S).restrict U) := by
  have hTf : ∀ {R : Set M}, ∀ i b k, T.1.endpoint (i, b) = Sum.inr k →
      (T.1.edge i ((b : ℕ) : ℝ)).proj ∉ R := fun i b k _ => (Fin.cast T.2 k).elim0
  obtain ⟨T', hT', hfree⟩ := exists_glue_graph T.1 S hU X hX hTc hSc hTk hSk hTf
    (fun i b k hk h => hSf i b k hk (.inr h)) hag (R := univ) hTf
    (fun i b k hk h => hSf i b k hk h.2)
  refine ⟨⟨T', by_contra fun h => ?_⟩, hT'⟩
  let e : Fin T'.numEnds := ⟨0, Nat.pos_of_ne_zero h⟩
  exact hfree _ _ e (T'.endpoint.apply_symm_apply (Sum.inr e)) (mem_univ _)

end RibbonPicture

end Canon.Skein

end
