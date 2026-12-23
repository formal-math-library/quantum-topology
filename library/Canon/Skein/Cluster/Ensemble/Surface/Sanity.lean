import Canon.Skein.Cluster.Ensemble.Surface

namespace CombinatorialTriangulation.SurfaceSanity

open ComplementaryLemmas.TriangulationFlip

section General

variable {Δ : CombinatorialTriangulation} {m : ℕ}

theorem side_baseSide (e : Δ.Edge) : Δ.side (Δ.baseSide e).1 (Δ.baseSide e).2 = e := by
  unfold baseSide
  exact (Classical.choice _ : {p : Δ.Face × Fin 3 // Δ.side p.1 p.2 = e}).2

open Classical in
theorem sidePoint_eq_some {f : Δ.Face} {k : Fin 3} {t t' : ℕ} {e : Δ.Edge} (he : Δ.side f k = e)
    (ht : t' = if (f, k) = Δ.baseSide e then t else m - t) (hi : Δ.IsInteriorEdge e)
    (h0 : 0 < t') (hm : t' < m) :
    Δ.sidePoint m f k t = some (.inl (⟨e, hi⟩, ⟨t' - 1, by omega⟩)) := by
  subst he ht
  exact dif_pos ⟨hi, h0, hm⟩

open Classical in
theorem sidePoint_eq_none {f : Δ.Face} {k : Fin 3} {t : ℕ}
    (h : Δ.IsInteriorEdge (Δ.side f k) → t = 0 ∨ m ≤ t) : Δ.sidePoint m f k t = none := by
  refine dif_neg fun h' => ?_
  have := h h'.1
  have h2 := h'.2
  split_ifs at h2 <;> omega

theorem eq_of_side_eq {e : Δ.Edge} (h : Δ.IsInteriorEdge e) {p q r : Δ.Face × Fin 3}
    (hp : Δ.side p.1 p.2 = e) (hq : Δ.side q.1 q.2 = e) (hr : Δ.side r.1 r.2 = e) (hpq : p ≠ q)
    (hpr : p ≠ r) : q = r := by
  by_contra hqr
  have h3 : Nat.card {p : Δ.Face × Fin 3 // Δ.side p.1 p.2 = e} = 2 := h
  classical
  rw [Nat.card_eq_fintype_card] at h3
  exact h3.not_gt (Fintype.two_lt_card_iff.2 ⟨⟨p, hp⟩, ⟨q, hq⟩, ⟨r, hr⟩,
    fun h => hpq (Subtype.ext_iff.1 h), fun h => hpr (Subtype.ext_iff.1 h),
    fun h => hqr (Subtype.ext_iff.1 h)⟩)

variable [DecidableEq Δ.Face] {f g : Δ.Face} {i j : Fin 3}

theorem flipIndexEquiv_apply (hfg : f ≠ g) (he : Δ.side f i = Δ.side g j)
    (x : Δ.FockGoncharovIndex m) :
    Δ.flipIndexEquiv m f g i j x = index m Δ hfg he x := by
  unfold flipIndexEquiv
  rw [dif_pos ⟨hfg, he⟩]
  rfl

theorem index_edge (hfg : f ≠ g) (he : Δ.side f i = Δ.side g j) {e} {t t' : Fin (m - 1)}
    (h : e.1 ≠ Δ.side f i) (ht : (Δ.flipSides f g i j ((Δ.flip f g i j).baseSide e.1) =
      Δ.baseSide e.1 ∧ t = t') ∨ (Δ.flipSides f g i j ((Δ.flip f g i j).baseSide e.1) ≠
      Δ.baseSide e.1 ∧ (t : ℕ) + t' + 2 = m)) :
    index m Δ hfg he (.inl (e, t)) =
      .inl (⟨e.1, (isInteriorEdge_flip_iff Δ f g i j _).1 e.2⟩, t') := by
  simp only [index, if_neg h]
  refine congrArg Sum.inl (Prod.ext rfl ?_)
  obtain ⟨h1, rfl⟩ | ⟨h1, h2⟩ := ht
  · rw [if_pos h1]; rfl
  · rw [if_neg h1]
    refine Fin.ext ?_
    rw [Fin.revPerm_apply, Fin.val_rev]
    dsimp only
    omega

/-- A flip leaves the points of every edge but the diagonal where they are. -/
theorem map_flipIndexEquiv_sidePoint (hfg : f ≠ g) (he : Δ.side f i = Δ.side g j)
    (p : Δ.Face × Fin 3) (hp : (Δ.flip f g i j).side p.1 p.2 ≠ Δ.side f i) (t : ℕ) :
    (Δ.sidePoint m (Δ.flipSides f g i j p).1 (Δ.flipSides f g i j p).2 t).map
      (Δ.flipIndexEquiv m f g i j) = (Δ.flip f g i j).sidePoint m p.1 p.2 t := by
  have hii := isInteriorEdge_flip_iff Δ f g i j ((Δ.flip f g i j).side p.1 p.2)
  have hs : Δ.side (Δ.flipSides f g i j p).1 (Δ.flipSides f g i j p).2 =
    (Δ.flip f g i j).side p.1 p.2 := rfl
  by_cases hi : Δ.IsInteriorEdge ((Δ.flip f g i j).side p.1 p.2) ∧ 0 < t ∧ t < m
  swap
  · have h1 : Δ.sidePoint m (Δ.flipSides f g i j p).1 (Δ.flipSides f g i j p).2 t = none :=
      sidePoint_eq_none fun h => by by_contra h'; exact hi ⟨h, by omega, by omega⟩
    have h2 : (Δ.flip f g i j).sidePoint m p.1 p.2 t = none :=
      sidePoint_eq_none fun h => by by_contra h'; exact hi ⟨hii.2 h, by omega, by omega⟩
    exact (congrArg _ h1).trans h2.symm
  obtain ⟨hi, h0, hm⟩ := hi
  revert hs hp hii hi
  generalize hedef : (Δ.flip f g i j).side p.1 p.2 = e
  intro hp hii hs hi
  have hb := side_baseSide (Δ := Δ) e
  have hb' : Δ.side (Δ.flipSides f g i j ((Δ.flip f g i j).baseSide e)).1
    (Δ.flipSides f g i j ((Δ.flip f g i j).baseSide e)).2 = e :=
    side_baseSide (Δ := Δ.flip f g i j) e
  suffices h : ∃ t₁ t₂ : Fin (m - 1),
      Δ.sidePoint m (Δ.flipSides f g i j p).1 (Δ.flipSides f g i j p).2 t =
        some (.inl (⟨e, hi⟩, t₁)) ∧
      (Δ.flip f g i j).sidePoint m p.1 p.2 t = some (.inl (⟨e, hii.1 hi⟩, t₂)) ∧
      ((Δ.flipSides f g i j ((Δ.flip f g i j).baseSide e) = Δ.baseSide e ∧ t₁ = t₂) ∨
        (Δ.flipSides f g i j ((Δ.flip f g i j).baseSide e) ≠ Δ.baseSide e ∧
          (t₁ : ℕ) + t₂ + 2 = m)) by
    obtain ⟨t₁, t₂, h1, h2, h3⟩ := h
    exact (congrArg _ h1).trans ((congrArg some ((flipIndexEquiv_apply hfg he _).trans
      (index_edge hfg he hp h3))).trans h2.symm)
  by_cases h1 : Δ.flipSides f g i j p = Δ.baseSide e <;>
    by_cases h2 : p = (Δ.flip f g i j).baseSide e
  · exact ⟨⟨t - 1, by omega⟩, ⟨t - 1, by omega⟩, sidePoint_eq_some hs (if_pos h1).symm hi h0 hm,
      sidePoint_eq_some hedef (if_pos h2).symm (hii.1 hi) h0 hm, .inl ⟨by rw [← h2, h1], rfl⟩⟩
  · refine ⟨⟨t - 1, by omega⟩, ⟨m - t - 1, by omega⟩,
      sidePoint_eq_some hs (if_pos h1).symm hi h0 hm,
      sidePoint_eq_some hedef (if_neg h2).symm (hii.1 hi) (by omega) (by omega),
      .inr ⟨fun h3 => h2 ((Δ.flipSides f g i j).injective (h1.trans h3.symm)), ?_⟩⟩
    dsimp only
    omega
  · refine ⟨⟨m - t - 1, by omega⟩, ⟨t - 1, by omega⟩,
      sidePoint_eq_some hs (if_neg h1).symm hi (by omega) (by omega),
      sidePoint_eq_some hedef (if_pos h2).symm (hii.1 hi) h0 hm, .inr ⟨by rwa [← h2], ?_⟩⟩
    dsimp only
    omega
  · refine ⟨⟨m - t - 1, by omega⟩, ⟨m - t - 1, by omega⟩,
      sidePoint_eq_some hs (if_neg h1).symm hi (by omega) (by omega),
      sidePoint_eq_some hedef (if_neg h2).symm (hii.1 hi) (by omega) (by omega), .inl ⟨?_, rfl⟩⟩
    by_contra h3
    exact h2 ((Δ.flipSides f g i j).injective
      (eq_of_side_eq hi hb hs hb' (Ne.symm h1) (Ne.symm h3)))

/-- A flip leaves the points of every triangle away from the diagonal where they are. -/
theorem map_flipIndexEquiv_pointLabel (hfg : f ≠ g) (he : Δ.side f i = Δ.side g j) {h : Δ.Face}
    (hf : h ≠ f) (hg : h ≠ g) (p : SubdivisionPoint m) :
    (Δ.pointLabel m h p).map (Δ.flipIndexEquiv m f g i j) =
      (Δ.flip f g i j).pointLabel m h p := by
  have hh (k : Fin 3) : Δ.flipSides f g i j (h, k) = (h, k) := by
    have h1 (l : Fin 3) : (h, k) ≠ (f, l) := fun e => hf (Prod.ext_iff.1 e).1
    have h2 (l : Fin 3) : (h, k) ≠ (g, l) := fun e => hg (Prod.ext_iff.1 e).1
    simp only [flipSides, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (h1 _) (h1 _),
      Equiv.swap_apply_of_ne_of_ne (h1 _) (h2 _)]
  have hs (k : Fin 3) (t : ℕ) : (Δ.sidePoint m h k t).map (Δ.flipIndexEquiv m f g i j) =
      (Δ.flip f g i j).sidePoint m h k t := by
    have := map_flipIndexEquiv_sidePoint (m := m) hfg he (h, k) (fun e => ?_) t
    · rwa [hh] at this
    · have e' : Δ.side h k = Δ.side f i := by
        rw [← e]
        change _ = Δ.side (Δ.flipSides f g i j (h, k)).1 (Δ.flipSides f g i j (h, k)).2
        rw [hh]
      exact hg (Prod.ext_iff.1 (eq_of_side_eq (isInteriorEdge_side Δ hfg he) (p := (f, i))
        (q := (h, k)) (r := (g, j)) rfl e' he.symm (fun e => hf (Prod.ext_iff.1 e).1.symm)
        fun e => hfg (Prod.ext_iff.1 e).1)).1
  unfold pointLabel
  split_ifs with h0 h1 h2 h3
  · exact hs 0 _
  · exact hs 1 _
  · exact hs 2 _
  · rw [Option.map_some, flipIndexEquiv_apply hfg he]
    simp only [index, if_neg hf, if_neg hg]
  · rfl

theorem any_beq_iff {α β : Type*} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (o : Option (α ⊕ β)) (a : α ⊕ β) : o.any (· == a) = true ↔ o = some a := by
  have h (x : α ⊕ β) : (x == a) = true ↔ x = a := by
    obtain x | x := x <;> obtain a | a := a
    · exact (beq_iff_eq (a := x)).trans Sum.inl_injective.eq_iff.symm
    · exact ⟨fun h => absurd h Bool.false_ne_true, fun h => absurd h Sum.inl_ne_inr⟩
    · exact ⟨fun h => absurd h Bool.false_ne_true, fun h => absurd h Sum.inr_ne_inl⟩
    · exact (beq_iff_eq (a := x)).trans Sum.inr_injective.eq_iff.symm
  cases o <;> simp [h]

omit [DecidableEq Δ.Face] in
theorem eq_of_pointLabel {h h' : Δ.Face} {p : SubdivisionPoint m} {q}
    (e : Δ.pointLabel m h p = some (.inr (h', q))) : h = h' := by
  have hs (k : Fin 3) (t : ℕ) : Δ.sidePoint m h k t ≠ some (.inr (h', q)) := by
    unfold sidePoint
    dsimp only
    split_ifs <;> simp
  unfold pointLabel at e
  split_ifs at e
  · exact absurd e (hs _ _)
  · exact absurd e (hs _ _)
  · exact absurd e (hs _ _)
  · exact (Prod.ext_iff.1 (Sum.inr_injective (Option.some_injective _ e))).1

/-- A flip changes no exchange number at an interior point of another triangle. -/
theorem flipFeed_inr (hfg : f ≠ g) (he : Δ.side f i = Δ.side g j) {h : Δ.Face} (hf : h ≠ f)
    (hg : h ≠ g) (p : {p : SubdivisionPoint m // ∀ k, p.coord k ≠ 0})
    (x : Δ.FockGoncharovIndex m) :
    (Δ.flipFeed m f g i j).ε (.inr (h, p)) x = (Δ.fockGoncharovFeed m).ε (.inr (h, p)) x := by
  have hp : Δ.flipIndexEquiv m f g i j (.inr (h, p)) = .inr (h, p) := by
    rw [flipIndexEquiv_apply hfg he]
    simp only [index, if_neg hf, if_neg hg]
  have hx (q : SubdivisionPoint m) (y : Δ.FockGoncharovIndex m) :
      (Δ.flip f g i j).pointLabel m h q = some (Δ.flipIndexEquiv m f g i j y) ↔
        Δ.pointLabel m h q = some y := by
    rw [← map_flipIndexEquiv_pointLabel hfg he hf hg]
    cases Δ.pointLabel m h q <;> simp
  have hh {h' : Δ.Face} (hh : h' ≠ h) (q : SubdivisionPoint m) :
      (Δ.flip f g i j).pointLabel m h' q ≠ some (Δ.flipIndexEquiv m f g i j (.inr (h, p))) ∧
        Δ.pointLabel m h' q ≠ some (.inr (h, p)) :=
    ⟨fun e => hh (eq_of_pointLabel (Δ := Δ.flip f g i j) (e.trans (congrArg some hp))),
      fun e => hh (eq_of_pointLabel e)⟩
  have h1 : (Δ.flip f g i j).fgArrowCount m (Δ.flipIndexEquiv m f g i j (.inr (h, p)))
      (Δ.flipIndexEquiv m f g i j x) = Δ.fgArrowCount m (.inr (h, p)) x := by
    refine Finset.sum_congr rfl fun (h' : Δ.Face) _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => if_congr
        (and_congr_right' (and_congr_right' (and_congr_right' (and_congr_right'
          (((any_beq_iff _ _).and (any_beq_iff _ _)).trans (Iff.trans ?_
            ((any_beq_iff _ _).and (any_beq_iff _ _)).symm)))))) rfl rfl
    by_cases h2 : h' = h
    · subst h2
      exact (hx _ _).and (hx _ _)
    · exact ⟨fun e => absurd e.1 (hh h2 q).1, fun e => absurd e.1 (hh h2 q).2⟩
  have h2 : (Δ.flip f g i j).fgArrowCount m (Δ.flipIndexEquiv m f g i j x)
      (Δ.flipIndexEquiv m f g i j (.inr (h, p))) = Δ.fgArrowCount m x (.inr (h, p)) := by
    refine Finset.sum_congr rfl fun (h' : Δ.Face) _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => if_congr
        (and_congr_right' (and_congr_right' (and_congr_right' (and_congr_right'
          (((any_beq_iff _ _).and (any_beq_iff _ _)).trans (Iff.trans ?_
            ((any_beq_iff _ _).and (any_beq_iff _ _)).symm)))))) rfl rfl
    by_cases h2 : h' = h
    · subst h2
      exact (hx _ _).and (hx _ _)
    · exact ⟨fun e => absurd e.2 (hh h2 r).1, fun e => absurd e.2 (hh h2 r).2⟩
  change ((Δ.flip f g i j).fgArrowCount m _ _ : ℤ) - (Δ.flip f g i j).fgArrowCount m _ _ = _
  rw [h1, h2]
  rfl

end General

/-- Two triangles glued along one side. -/
abbrev square : CombinatorialTriangulation where
  Edge := Fin 5
  Face := Fin 2
  side := ![![0, 1, 2], ![0, 3, 4]]
  card_side e := by rw [Nat.card_eq_fintype_card]; revert e; decide

theorem interior_square (e : Fin 5) : square.IsInteriorEdge e ↔ e = 0 := by
  unfold IsInteriorEdge
  rw [Nat.card_eq_fintype_card]; revert e; decide

abbrev diagonal : {e // square.IsInteriorEdge e} := ⟨(0 : Fin 5), (interior_square 0).2 rfl⟩

/-- One of the two triangles has the side from which the points of the diagonal are counted. -/
theorem exists_baseSide : ∃ β : Fin 2, square.baseSide (0 : Fin 5) = (β, 0) := by
  have h := side_baseSide (Δ := square) (0 : Fin 5)
  revert h
  generalize square.baseSide (0 : Fin 5) = p
  revert p
  decide

theorem sidePoint_square {β : Fin 2} (hβ : square.baseSide (0 : Fin 5) = (β, 0)) (f : Fin 2)
    (k : Fin 3) (t : ℕ) : square.sidePoint 3 f k t = if h : k = 0 ∧ 0 < t ∧ t < 3 then
      some (.inl (diagonal, if f = β then ⟨t - 1, by omega⟩ else ⟨2 - t, by omega⟩)) else none := by
  have hs : square.side f k = (0 : Fin 5) ↔ k = 0 := by revert f k; decide
  split_ifs with h h'
  · rw [sidePoint_eq_some (t' := t) (hs.2 h.1) (by rw [hβ, h', h.1, if_pos rfl])
      ((interior_square 0).2 rfl) h.2.1 h.2.2]
  · rw [sidePoint_eq_some (t' := 3 - t) (hs.2 h.1) (by
      rw [hβ, h.1, if_neg fun h => h' (Prod.ext_iff.1 h).1])
      ((interior_square 0).2 rfl) (by omega) (by omega)]
    refine congrArg some (congrArg Sum.inl (Prod.ext rfl (Fin.ext ?_)))
    change 3 - t - 1 = 2 - t
    omega
  · refine sidePoint_eq_none fun hi => ?_
    have := hs.1 ((interior_square _).1 hi)
    omega


/-- The square with the other diagonal. -/
abbrev flipped : CombinatorialTriangulation where
  Edge := Fin 5
  Face := Fin 2
  side h k := square.side (square.flipSides (0 : Fin 2) (1 : Fin 2) 0 0 (h, k)).1
    (square.flipSides (0 : Fin 2) (1 : Fin 2) 0 0 (h, k)).2
  card_side := (square.flip (0 : Fin 2) (1 : Fin 2) 0 0).card_side

theorem flip_square : square.flip (0 : Fin 2) (1 : Fin 2) 0 0 = flipped := rfl

theorem interior_flipped (e : Fin 5) : flipped.IsInteriorEdge e ↔ e = 0 :=
  (ComplementaryLemmas.TriangulationFlip.isInteriorEdge_flip_iff square _ _ _ _ e).symm.trans
    (interior_square e)

theorem exists_baseSide_flipped : ∃ β : Fin 2, flipped.baseSide (0 : Fin 5) = (β, 0) := by
  have h := side_baseSide (Δ := flipped) (0 : Fin 5)
  revert h
  generalize flipped.baseSide (0 : Fin 5) = p
  revert p
  decide

theorem sidePoint_flipped {β : Fin 2} (hβ : flipped.baseSide (0 : Fin 5) = (β, 0)) (f : Fin 2)
    (k : Fin 3) (t : ℕ) : flipped.sidePoint 3 f k t = if h : k = 0 ∧ 0 < t ∧ t < 3 then
      some (.inl (⟨(0 : Fin 5), (interior_flipped 0).2 rfl⟩,
        if f = β then ⟨t - 1, by omega⟩ else ⟨2 - t, by omega⟩)) else none := by
  have hs : flipped.side f k = (0 : Fin 5) ↔ k = 0 := by revert f k; decide
  split_ifs with h h'
  · rw [sidePoint_eq_some (t' := t) (hs.2 h.1) (by rw [hβ, h', h.1, if_pos rfl])
      ((interior_flipped 0).2 rfl) h.2.1 h.2.2]
  · rw [sidePoint_eq_some (t' := 3 - t) (hs.2 h.1) (by
      rw [hβ, h.1, if_neg fun h => h' (Prod.ext_iff.1 h).1])
      ((interior_flipped 0).2 rfl) (by omega) (by omega)]
    refine congrArg some (congrArg Sum.inl (Prod.ext rfl (Fin.ext ?_)))
    change 3 - t - 1 = 2 - t
    omega
  · refine sidePoint_eq_none fun hi => ?_
    have := hs.1 ((interior_flipped _).1 hi)
    omega

/-- The place of a point in the cyclic quiver of the square. -/
def cyc (β : Fin 2) : {e // square.IsInteriorEdge e} × Fin 2 ⊕
    Fin 2 × {p : SubdivisionPoint 3 // ∀ k, p.coord k ≠ 0} → Fin 4
  | .inl (_, t) => if (t : ℕ) = β then 2 else 0
  | .inr (f, _) => if f = 0 then 1 else 3

theorem feed_square {β : Fin 2} (hβ : square.baseSide (0 : Fin 5) = (β, 0))
    (a b : square.FockGoncharovIndex 3) : (square.fockGoncharovFeed 3).ε a b =
      if cyc β b = cyc β a + 1 then 1 else if cyc β a = cyc β b + 1 then -1 else 0 := by
  simp only [fockGoncharovFeed, Matrix.of_apply, fgArrowCount, pointLabel, sidePoint_square hβ]
  clear hβ
  revert β a b
  decide +kernel

theorem feed_flipped {β : Fin 2} (hβ : flipped.baseSide (0 : Fin 5) = (β, 0))
    (a b : flipped.FockGoncharovIndex 3) : (flipped.fockGoncharovFeed 3).ε a b =
      if cyc β (Sum.map (fun a => (diagonal, a.2)) id b) =
        cyc β (Sum.map (fun a => (diagonal, a.2)) id a) + 1 then 1 else
      if cyc β (Sum.map (fun a => (diagonal, a.2)) id a) =
        cyc β (Sum.map (fun a => (diagonal, a.2)) id b) + 1 then -1 else 0 := by
  simp only [fockGoncharovFeed, Matrix.of_apply, fgArrowCount, pointLabel, sidePoint_flipped hβ]
  clear hβ
  revert β a b
  decide +kernel

/-- The place of a point in the cyclic quiver of the square with the other diagonal. -/
def cycFlip (β : Fin 2) (x : (square.flip (0 : Fin 2) (1 : Fin 2) 0 0).FockGoncharovIndex 3) :
    Fin 4 := cyc β (Sum.map (fun a => (diagonal, a.2)) id x)

theorem feed_flip {β : Fin 2} (hβ : flipped.baseSide (0 : Fin 5) = (β, 0)) (a b) :
    ((square.flip (0 : Fin 2) (1 : Fin 2) 0 0).fockGoncharovFeed 3).ε a b =
      if cycFlip β b = cycFlip β a + 1 then 1 else if cycFlip β a = cycFlip β b + 1 then -1
        else 0 :=
  feed_flipped hβ a b

section Values

open ComplementaryLemmas.TriangulationFlip

variable {Δ : CombinatorialTriangulation} {m : ℕ} [DecidableEq Δ.Face] {f g : Δ.Face} {i j : Fin 3}
  (hfg : f ≠ g) (he : Δ.side f i = Δ.side g j)

theorem index_diagonal {e} {t : Fin (m - 1)} (h : e.1 = Δ.side f i) {a c : ℕ}
    (hc : ((f, i) = Δ.baseSide (Δ.side f i) ∧ a = m - (t + 1) ∧ c = t + 1) ∨
      ((f, i) ≠ Δ.baseSide (Δ.side f i) ∧ a = t + 1 ∧ c = m - (t + 1))) :
    index m Δ hfg he (.inl (e, t)) = place m Δ f g i j (isInteriorEdge_side Δ hfg he) a 0 c 0
      (by omega) (by omega) (by omega) := by
  simp only [index, if_pos h]
  obtain ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ := hc
  · rw [if_pos h1]
  · rw [if_neg h1]

theorem index_left {p} : index m Δ hfg he (.inr (f, p)) =
    place m Δ f g i j (isInteriorEdge_side Δ hfg he) (p.1.coord i) (p.1.coord (i + 2))
      (p.1.coord (i + 1)) 0 (by have := sum_coord p.1 i; omega)
      (Nat.pos_of_ne_zero (p.2 _)) (Nat.pos_of_ne_zero (p.2 _)) :=
  if_pos rfl

theorem index_right {p} : index m Δ hfg he (.inr (g, p)) =
    place m Δ f g i j (isInteriorEdge_side Δ hfg he) (p.1.coord (j + 1)) 0 (p.1.coord j)
      (p.1.coord (j + 2)) (by have := sum_coord p.1 j; omega)
      (Nat.pos_of_ne_zero (p.2 _)) (Nat.pos_of_ne_zero (p.2 _)) :=
  (if_neg hfg.symm).trans (if_pos rfl)

variable {hE : Δ.IsInteriorEdge (Δ.side f i)} {a b c d : ℕ} {h : a + b + c + d = m}
    {ha : 0 < a} {hc : 0 < c}

theorem place_of_lt (hca : c < a) : ∃ p, place m Δ f g i j hE a b c d h ha hc = .inr (f, p) :=
  ⟨_, dif_pos hca⟩

theorem place_of_gt (hac : a < c) : ∃ p, place m Δ f g i j hE a b c d h ha hc = .inr (g, p) :=
  ⟨_, (dif_neg hac.not_gt).trans (dif_pos hac)⟩

theorem place_of_eq (hac : a = c) {t : Fin (m - 1)}
    (ht : ((f, i) = (Δ.flip f g i j).baseSide (Δ.side f i) ∧ (t : ℕ) + 1 = b + a) ∨
      ((f, i) ≠ (Δ.flip f g i j).baseSide (Δ.side f i) ∧ (t : ℕ) + 1 = d + a)) :
    place m Δ f g i j hE a b c d h ha hc =
      .inl (⟨Δ.side f i, (isInteriorEdge_flip_iff Δ f g i j _).1 hE⟩, t) := by
  subst hac
  refine (dif_neg (lt_irrefl _)).trans ((dif_neg (lt_irrefl _)).trans ?_)
  refine congrArg Sum.inl (Prod.ext rfl (Fin.ext ?_))
  dsimp only
  obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := ht
  · rw [if_pos h1]; omega
  · rw [if_neg h1]; omega

end Values


open ComplementaryLemmas.TriangulationFlip in
theorem cyc_place {β' : Fin 2} (hβ' : flipped.baseSide (0 : Fin 5) = (β', 0)) (hE) {a b c d : ℕ}
    (h : a + b + c + d = 3) (ha : 0 < a) (hc : 0 < c) :
    cycFlip β' (place 3 square (0 : Fin 2) (1 : Fin 2) 0 0 hE a b c d h ha hc) =
      if c < a then 1 else if a < c then 3 else if b = 0 then 2 else 0 := by
  have hb : (square.flip (0 : Fin 2) (1 : Fin 2) 0 0).baseSide (square.side (0 : Fin 2) 0) =
    (β', 0) := hβ'
  obtain hca | rfl | hac := lt_trichotomy c a
  · obtain ⟨p, hp⟩ := place_of_lt (Δ := square) (f := (0 : Fin 2)) (g := (1 : Fin 2)) (i := 0)
      (j := 0) (hE := hE) (h := h) (ha := ha) (hc := hc) hca
    rw [hp, if_pos hca]
    rfl
  · obtain rfl : c = 1 := by omega
    rw [if_neg (by omega), if_neg (by omega)]
    have h1 : b ≤ 1 := by omega
    obtain rfl : d = 1 - b := by omega
    have h2 : β' = 0 ∨ β' = 1 := by clear hb hβ'; revert β'; decide
    obtain h3 | h3 : b = 0 ∨ b = 1 := by omega
    all_goals subst h3; obtain rfl | rfl := h2
    · rw [place_of_eq (b := 0) (d := 1 - 0) (t := (0 : Fin 2)) rfl (.inl ⟨by rw [hb], rfl⟩)]; rfl
    · rw [place_of_eq (b := 0) (d := 1 - 0) (t := (1 : Fin 2)) rfl
        (.inr ⟨by rw [hb]; decide, rfl⟩)]; rfl
    · rw [place_of_eq (b := 1) (d := 1 - 1) (t := (1 : Fin 2)) rfl (.inl ⟨by rw [hb], rfl⟩)]; rfl
    · rw [place_of_eq (b := 1) (d := 1 - 1) (t := (0 : Fin 2)) rfl
        (.inr ⟨by rw [hb]; decide, rfl⟩)]; rfl
  · obtain ⟨p, hp⟩ := place_of_gt (Δ := square) (f := (0 : Fin 2)) (g := (1 : Fin 2)) (i := 0)
      (j := 0) (hE := hE) (h := h) (ha := ha) (hc := hc) hac
    rw [hp, if_neg hac.not_gt, if_pos hac]
    rfl

/-- The flip moves every point of the square by one place. -/
theorem cyc_flip {β β' : Fin 2} (hβ : square.baseSide (0 : Fin 5) = (β, 0))
    (hβ' : flipped.baseSide (0 : Fin 5) = (β', 0)) (x : square.FockGoncharovIndex 3) :
    cycFlip β' (square.flipIndexEquiv 3 (0 : Fin 2) (1 : Fin 2) 0 0 x) = cyc β x - 1 := by
  have hfg : (0 : Fin 2) ≠ 1 := by decide
  have he : square.side (0 : Fin 2) 0 = square.side (1 : Fin 2) 0 := by decide
  rw [flipIndexEquiv_apply hfg he]
  have hb : square.baseSide (square.side (0 : Fin 2) 0) = (β, 0) := hβ
  obtain ⟨⟨e, h⟩, t⟩ | ⟨h, p⟩ := x
  · obtain rfl := (interior_square e).1 h
    have hβ2 : β = 0 ∨ β = 1 := by clear hβ hb; revert β; decide
    obtain rfl | rfl := hβ2
    · rw [index_diagonal hfg he rfl (.inl ⟨by rw [hb], rfl, rfl⟩), cyc_place hβ']
      change _ = cyc 0 (.inl (diagonal, t)) - 1
      clear h; revert t; decide
    · rw [index_diagonal hfg he rfl (.inr ⟨by rw [hb]; decide, rfl, rfl⟩), cyc_place hβ']
      change _ = cyc 1 (.inl (diagonal, t)) - 1
      clear h; revert t; decide
  · have hp : ∀ (p : {p : SubdivisionPoint 3 // ∀ k, p.coord k ≠ 0}) k, p.1.coord k = 1 := by
      decide
    obtain rfl | rfl : h = (0 : Fin 2) ∨ h = (1 : Fin 2) := by revert h; decide
    · rw [index_left, cyc_place hβ', hp, hp, hp]
      rfl
    · rw [index_right hfg, cyc_place hβ', hp, hp]
      rfl

theorem flipFeed_apply (Δ : CombinatorialTriangulation) (m : ℕ) [DecidableEq Δ.Face]
    (f g : Δ.Face) (i j : Fin 3) (a b : Δ.FockGoncharovIndex m) :
    (Δ.flipFeed m f g i j).ε a b = ((Δ.flip f g i j).fockGoncharovFeed m).ε
      (Δ.flipIndexEquiv m f g i j a) (Δ.flipIndexEquiv m f g i j b) := rfl

theorem flipFeed_square (a b : square.FockGoncharovIndex 3) :
    (square.flipFeed 3 (0 : Fin 2) (1 : Fin 2) 0 0).ε a b = (square.fockGoncharovFeed 3).ε a b := by
  obtain ⟨β, hβ⟩ := exists_baseSide
  obtain ⟨β', hβ'⟩ := exists_baseSide_flipped
  rw [flipFeed_apply, feed_flip hβ', feed_square hβ, cyc_flip hβ hβ', cyc_flip hβ hβ']
  generalize cyc β a = x
  generalize cyc β b = y
  revert x y
  decide

/-- The mutation of a matrix of integers. -/
def mutated (M : Fin 4 → Fin 4 → ℤ) (k : Fin 4) : Fin 4 → Fin 4 → ℤ := fun a b =>
  if a = k ∨ b = k then -M a b else
    M a b + max (M a k) 0 * max (M k b) 0 - max (-M a k) 0 * max (-M k b) 0

theorem mutate_eq {I : Type} [Fintype I] [DecidableEq I] {F : ClusterAlgebra.Feed I}
    {e : I → Fin 4} (he : Function.Injective e) {M : Fin 4 → Fin 4 → ℤ}
    (h : ∀ a b, F.ε a b = M (e a) (e b)) (k a b : I) :
    (F.mutate k).ε a b = mutated M (e k) (e a) (e b) := by
  simp only [ClusterAlgebra.Feed.mutate, Matrix.of_apply, mutated, h, he.eq_iff]

theorem cyc_injective (β : Fin 2) : Function.Injective (cyc β) := by
  have hp : ∀ p q : {p : SubdivisionPoint 3 // ∀ k, p.coord k ≠ 0}, p = q := by decide
  rintro (⟨⟨e, h⟩, t⟩ | ⟨f, p⟩) (⟨⟨e', h'⟩, t'⟩ | ⟨f', p'⟩) hab
  · obtain rfl := (interior_square e).1 h
    obtain rfl := (interior_square e').1 h'
    have ht : ∀ β t t' : Fin 2, (if (t : ℕ) = β then (2 : Fin 4) else 0) =
      (if (t' : ℕ) = β then 2 else 0) → t = t' := by decide
    rw [ht β t t' hab]
  · have ht : ∀ β t f : Fin 2, (if (t : ℕ) = β then (2 : Fin 4) else 0) ≠
      if f = 0 then 1 else 3 := by decide
    exact absurd hab (ht β t f')
  · have ht : ∀ β t f : Fin 2, (if (t : ℕ) = β then (2 : Fin 4) else 0) ≠
      if f = 0 then 1 else 3 := by decide
    exact absurd hab.symm (ht β t' f)
  · have hf : ∀ f f' : Fin 2, (if f = 0 then (1 : Fin 4) else 3) = (if f' = 0 then 1 else 3) →
      f = f' := by decide
    rw [hf f f' hab, hp p p']

/-- The point in the middle of a triangle. -/
abbrev centre : {p : SubdivisionPoint 3 // ∀ k, p.coord k ≠ 0} := ⟨⟨(1, 1), by decide⟩, by decide⟩

theorem nonempty_flip_square :
    Nonempty (square.FlipMutationSequence 3 (0 : Fin 2) (1 : Fin 2) 0 0) :=
  ⟨{ hfg := by decide
     he := by decide
     dirs := [.inl (diagonal, 0), .inl (diagonal, 1), .inr ((0 : Fin 2), centre),
       .inr ((1 : Fin 2), centre)]
     dirs_fg := by
       refine ⟨![[.inl (diagonal, 0), .inl (diagonal, 1)], [.inr ((0 : Fin 2), centre),
         .inr ((1 : Fin 2), centre)]], rfl, ?_⟩
       have hc : ∀ (p : {p : SubdivisionPoint 3 // ∀ k, p.coord k ≠ 0}) k, p.1.coord k = 1 := by
         decide
       have hp : ∀ p : {p : SubdivisionPoint 3 // ∀ k, p.coord k ≠ 0}, p = centre := by decide
       intro k
       have h : (k : Fin 2) = 0 ∨ (k : Fin 2) = 1 := by revert k; decide
       obtain rfl | rfl := h
       · refine ⟨by decide, ?_⟩
         rintro (⟨⟨e, h⟩, t⟩ | ⟨f, p⟩)
         · obtain rfl := (interior_square e).1 h
           have ht : (t : Fin 2) = 0 ∨ (t : Fin 2) = 1 := by revert t; decide
           obtain rfl | rfl := ht
           · simp [flipStepPoint]
           · simp [flipStepPoint]
         · simp [flipStepPoint, hc]
       · refine ⟨by decide, ?_⟩
         rintro (⟨⟨e, h⟩, t⟩ | ⟨f, p⟩)
         · simp [flipStepPoint]
         · obtain rfl := hp p
           have hf : f = (0 : Fin 2) ∨ f = (1 : Fin 2) := by revert f; decide
           obtain rfl | rfl := hf
           · simp [flipStepPoint]
             decide
           · simp [flipStepPoint]
             decide
     eq := by
       obtain ⟨β, hβ⟩ := exists_baseSide
       refine ClusterAlgebra.Feed.ext (funext₂ fun a b => ?_) rfl
       rw [flipFeed_square, feed_square hβ]
       have h := feed_square hβ
       have hi := cyc_injective β
       refine (mutate_eq hi (mutate_eq hi (mutate_eq hi (mutate_eq hi
         (M := fun x y => if y = x + 1 then 1 else if x = y + 1 then -1 else 0) h _) _) _) _ a b).trans ?_
       generalize cyc β a = x
       generalize cyc β b = y
       clear h hi hβ
       revert x y β
       decide +kernel }⟩

/-- For `m = 3` the mutations at the four points of a square flip its diagonal. -/
theorem nonempty_flipMutationSequence_square :
    ∀ h : ∀ e : Fin 5, Nat.card {p : Fin 2 × Fin 3 // (![![0, 1, 2], ![0, 3, 4]] :
      Fin 2 → Fin 3 → Fin 5) p.1 p.2 = e} ∈ [1, 2],
    Nonempty (FlipMutationSequence ⟨Fin 5, Fin 2, ![![0, 1, 2], ![0, 3, 4]], h⟩ 3 0 1 0 0) :=
  fun _ => nonempty_flip_square

section SelfFolded

/-- A self-folded triangle, the triangle around it, and a third one. -/
abbrev folded : CombinatorialTriangulation where
  Edge := Fin 5
  Face := Fin 3
  side := ![![0, 1, 1], ![0, 2, 3], ![2, 3, 4]]
  card_side e := by rw [Nat.card_eq_fintype_card]; revert e; decide

/-- The triangulation `folded` with the edge around the self-folded triangle flipped. -/
abbrev unfolded : CombinatorialTriangulation where
  Edge := Fin 5
  Face := Fin 3
  side h k := folded.side (folded.flipSides (0 : Fin 3) (1 : Fin 3) 0 0 (h, k)).1
    (folded.flipSides (0 : Fin 3) (1 : Fin 3) 0 0 (h, k)).2
  card_side := (folded.flip (0 : Fin 3) (1 : Fin 3) 0 0).card_side

theorem sidePoint_two (Δ : CombinatorialTriangulation) (f : Δ.Face) (k : Fin 3) (t : ℕ) :
    Δ.sidePoint 2 f k t = if h : Δ.IsInteriorEdge (Δ.side f k) ∧ t = 1 then
      some (.inl (⟨Δ.side f k, h.1⟩, 0)) else none := by
  classical
  split_ifs with h
  · exact (sidePoint_eq_some (t' := 1) rfl (by rw [h.2]; split_ifs <;> rfl) h.1 one_pos
      one_lt_two).trans rfl
  · exact sidePoint_eq_none fun hi => by by_contra h'; exact h ⟨hi, by omega⟩

theorem interior_folded (e : Fin 5) : folded.IsInteriorEdge e ↔ e ≠ 4 := by
  unfold IsInteriorEdge
  rw [Nat.card_eq_fintype_card]; revert e; decide

/-- The point of an edge for `m = 2`. -/
abbrev foldedPoint (e : Fin 5) (he : e ≠ 4) : folded.FockGoncharovIndex 2 :=
  .inl (⟨e, (interior_folded e).2 he⟩, 0)

theorem feed_folded : (folded.fockGoncharovFeed 2).ε (foldedPoint 1 (by decide))
    (foldedPoint 2 (by decide)) = 0 ∧ (folded.fockGoncharovFeed 2).ε (foldedPoint 1 (by decide))
    (foldedPoint 0 (by decide)) = 0 := by
  simp only [fockGoncharovFeed, Matrix.of_apply, fgArrowCount, pointLabel, sidePoint_two]
  decide +kernel

theorem feed_unfolded : (unfolded.fockGoncharovFeed 2).ε
    (.inl (⟨(1 : Fin 5), (isInteriorEdge_flip_iff folded _ _ _ _ _).1
      ((interior_folded 1).2 (by decide))⟩, 0))
    (.inl (⟨(2 : Fin 5), (isInteriorEdge_flip_iff folded _ _ _ _ _).1
      ((interior_folded 2).2 (by decide))⟩, 0)) = -1 := by
  simp only [fockGoncharovFeed, Matrix.of_apply, fgArrowCount, pointLabel, sidePoint_two]
  decide +kernel

theorem flipIndexEquiv_folded (e : Fin 5) (he : e ≠ 4) (h0 : e ≠ 0) :
    folded.flipIndexEquiv 2 (0 : Fin 3) (1 : Fin 3) 0 0 (foldedPoint e he) =
      .inl (⟨e, (isInteriorEdge_flip_iff folded _ _ _ _ _).1 ((interior_folded e).2 he)⟩, 0) := by
  rw [flipIndexEquiv_apply (by decide) (by decide)]
  refine index_edge _ _ h0 ?_
  by_cases h : folded.flipSides (0 : Fin 3) (1 : Fin 3) 0 0
      ((folded.flip (0 : Fin 3) (1 : Fin 3) 0 0).baseSide e) = folded.baseSide e
  · exact .inl ⟨h, rfl⟩
  · exact .inr ⟨h, rfl⟩

/-- The edge around a self-folded triangle cannot be flipped by mutations. -/
theorem isEmpty_flip_folded :
    IsEmpty (folded.FlipMutationSequence 2 (0 : Fin 3) (1 : Fin 3) 0 0) := by
  refine ⟨fun c => ?_⟩
  obtain ⟨l, hl, hl'⟩ := c.dirs_fg
  obtain ⟨h1, h2⟩ := hl' 0
  have h3 : l 0 = [foldedPoint 0 (by decide)] := by
    refine List.perm_singleton.1 ((List.perm_ext_iff_of_nodup h1 (List.nodup_singleton _)).2 ?_)
    intro x
    rw [h2, List.mem_singleton]
    obtain ⟨⟨e, h⟩, t⟩ | ⟨f, p⟩ := x
    · obtain rfl : t = 0 := Subsingleton.elim (α := Fin 1) t 0
      refine ⟨fun hx => ?_, fun hx => ?_⟩
      · exact congrArg (fun e => Sum.inl (e, 0)) (Subtype.ext hx.1)
      · have he : e = (0 : Fin 5) :=
          congrArg (fun z : {e // folded.IsInteriorEdge e} => z.1)
            (Prod.ext_iff.1 (Sum.inl_injective hx)).1
        exact ⟨he, rfl, by decide, by decide⟩
    · exact absurd p.2 (by revert p; decide)
  have h4 : c.dirs = [foldedPoint 0 (by decide)] := by rw [hl, ← h3]; simp
  have h5 := congrArg (fun F => F.ε (foldedPoint 1 (by decide)) (foldedPoint 2 (by decide))) c.eq
  rw [h4, flipFeed_apply, flipIndexEquiv_folded 1 (by decide) (by decide),
    flipIndexEquiv_folded 2 (by decide) (by decide)] at h5
  have h6 : ((folded.fockGoncharovFeed 2).mutate (foldedPoint 0 (by decide))).ε
      (foldedPoint 1 (by decide)) (foldedPoint 2 (by decide)) = -1 := h5.trans feed_unfolded
  have h7 : ¬(foldedPoint 1 (by decide) = foldedPoint 0 (by decide) ∨
    foldedPoint 2 (by decide) = foldedPoint 0 (by decide)) := by decide
  simp only [ClusterAlgebra.Feed.mutate, Matrix.of_apply, if_neg h7, feed_folded.1,
    feed_folded.2] at h6
  simp at h6

end SelfFolded

end CombinatorialTriangulation.SurfaceSanity
