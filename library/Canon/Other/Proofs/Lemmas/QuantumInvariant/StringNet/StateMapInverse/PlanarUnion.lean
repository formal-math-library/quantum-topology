import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.StateMapInverse.PlanarWords

/-!
# Planar collections put together

The union of planar collections without a common edge is planar, so is the image under an
injective renaming of the edges, and so is the collection in which a vertex is split into two
joined by a new edge.

## Main results

* `Canon.StringNet.PlanarWords.IsPlanar.append`, `IsPlanar.map`, `IsPlanar.split`.
-/

namespace Canon.StringNet.PlanarWords

universe w w'

variable {κ : Type w} {μ : Type w'}

/-- The colours along a word depend only on those of its half-edges. -/
theorem follows_congr_colour {E : κ → Bool} {c c' : TangleEnd κ → Bool} (x y : Bool)
    {w : List (TangleEnd κ)} (h : ∀ a ∈ w, c a = c' a) :
    Follows E c x w y ↔ Follows E c' x w y := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    simp only [Follows, ← h a List.mem_cons_self, ih (c a) fun b hb =>
        h b (List.mem_cons_of_mem _ hb)]

namespace IsPlanar

/-- No words at all are planar. -/
theorem nil : IsPlanar ([] : List (List (TangleEnd κ))) :=
  ⟨List.nodup_nil, fun a ha => absurd ha List.not_mem_nil, fun _ _ =>
    ⟨fun _ => true, fun a ha => absurd ha List.not_mem_nil, fun w hw => absurd hw List.not_mem_nil⟩⟩

open scoped Classical in
/-- Two planar collections without a common half-edge are planar together. -/
theorem append {W W' : List (List (TangleEnd κ))} (h : IsPlanar W) (h' : IsPlanar W')
    (hd : ∀ a ∈ W.flatten, a ∉ W'.flatten) : IsPlanar (W ++ W') := by
  refine ⟨?_, fun a ha => ?_, fun E hE => ?_⟩
  · rw [List.flatten_append, List.nodup_append]
    exact ⟨h.nodup, h'.nodup, fun a ha b hb e => hd a ha (e ▸ hb)⟩
  · rw [List.flatten_append, List.mem_append] at ha ⊢
    exact ha.imp (h.flip_mem a) (h'.flip_mem a)
  obtain ⟨c, h1, h2⟩ := h.exists_colour E fun w hw => hE w (List.mem_append_left _ hw)
  obtain ⟨c', h1', h2'⟩ := h'.exists_colour E fun w hw => hE w (List.mem_append_right _ hw)
  refine ⟨fun a => if a ∈ W.flatten then c a else c' a, fun a ha => ?_, fun w hw => ?_⟩
  · rw [List.flatten_append, List.mem_append] at ha
    show (if a.flip ∈ W.flatten then c a.flip else c' a.flip) = _
    rcases ha with ha | ha
    · rw [if_pos (h.flip_mem a ha)]
      simp only [if_pos ha]
      exact h1 a ha
    · rw [if_neg fun e => hd _ e (h'.flip_mem a ha)]
      simp only [if_neg fun e => hd _ e ha]
      exact h1' a ha
  rcases List.mem_append.1 hw with hw | hw
  · obtain ⟨x, hx⟩ := h2 w hw
    exact ⟨x, (follows_congr_colour x x fun a ha => by
      rw [if_pos (List.mem_flatten.2 ⟨w, hw, ha⟩)]).2 hx⟩
  · obtain ⟨x, hx⟩ := h2' w hw
    exact ⟨x, (follows_congr_colour x x fun a ha => by
      rw [if_neg fun e => hd a e (List.mem_flatten.2 ⟨w, hw, ha⟩)]).2 hx⟩

/-- A planar collection stays planar when the edges are renamed injectively. -/
theorem map {W : List (List (TangleEnd κ))} (h : IsPlanar W) {f : κ → μ}
    (hf : Function.Injective f) :
    IsPlanar (W.map fun w => w.map fun a => (f a.1, a.2)) := by
  classical
  let g : TangleEnd κ → TangleEnd μ := fun a => (f a.1, a.2)
  have hg : Function.Injective g := fun a b e =>
    Prod.ext (hf (congrArg Prod.fst e)) (congrArg (fun p : μ × Bool => p.2) e)
  have hflat : (W.map (List.map g)).flatten = W.flatten.map g := List.map_flatten.symm
  show IsPlanar (W.map (List.map g))
  refine ⟨?_, fun a ha => ?_, fun E hE => ?_⟩
  · rw [hflat]; exact h.nodup.map hg
  · rw [hflat, List.mem_map] at ha ⊢
    obtain ⟨b, hb, rfl⟩ := ha
    exact ⟨b.flip, h.flip_mem b hb, rfl⟩
  have hpar : ∀ w : List (TangleEnd κ), parity E (w.map g) = parity (E ∘ f) w := fun w => by
    simp only [parity, List.map_map]; rfl
  obtain ⟨c, h1, h2⟩ := h.exists_colour (E ∘ f) fun w hw => by
    rw [← hpar]; exact hE _ (List.mem_map.2 ⟨w, hw, rfl⟩)
  let c' : TangleEnd μ → Bool := fun a => if ha : ∃ b, g b = a then c ha.choose else true
  have hc : ∀ b, c' (g b) = c b := fun b => by
    have hb : ∃ b', g b' = g b := ⟨b, rfl⟩
    simp only [c', dif_pos hb]
    rw [hg hb.choose_spec]
  have hfol : ∀ (w : List (TangleEnd κ)) (x y : Bool),
      Follows (E ∘ f) c x w y → Follows E c' x (w.map g) y := by
    intro w
    induction w with
    | nil => exact fun x y hxy => hxy
    | cons a w ih =>
      intro x y hxy
      refine ⟨(hc a).trans hxy.1, ?_⟩
      rw [hc a]
      exact ih _ _ hxy.2
  refine ⟨c', fun a ha => ?_, fun w hw => ?_⟩
  · rw [hflat, List.mem_map] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    exact (hc b.flip).trans ((h1 b hb).trans (by rw [hc]; rfl))
  · obtain ⟨w, hw', rfl⟩ := List.mem_map.1 hw
    obtain ⟨x, hx⟩ := h2 w hw'
    exact ⟨x, hfol w x x hx⟩

open scoped Classical in
/-- A vertex split into two, joined by a new edge, leaves a planar collection. -/
theorem split {u : List (TangleEnd κ)} {a : TangleEnd κ} {w : List (TangleEnd κ)}
    {R : List (List (TangleEnd κ))} (h : IsPlanar ((u ++ w) :: R))
    (hnew : ∀ b ∈ ((u ++ w) :: R).flatten, b.1 ≠ a.1) :
    IsPlanar ((u ++ [a]) :: (a.flip :: w) :: R) := by
  have hp : ((u ++ [a]) :: (a.flip :: w) :: R).flatten.Perm
      (a :: a.flip :: ((u ++ w) :: R).flatten) := by
    simpa using (List.perm_middle (a := a) (l₁ := u) (l₂ := a.flip :: (w ++ R.flatten))).trans
      ((List.perm_middle (a := a.flip) (l₁ := u) (l₂ := w ++ R.flatten)).cons a)
  refine ⟨hp.nodup_iff.2 (List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨fun e => hnew _ e rfl,
      h.nodup⟩⟩),
    fun b hb => ?_, fun E hE => ?_⟩
  · exact fun e => (List.mem_cons.1 e).elim (fun e => flip_ne a e.symm) fun e => hnew _ e rfl
  · refine hp.mem_iff.2 ?_
    rcases List.mem_cons.1 (hp.mem_iff.1 hb) with rfl | hb
    · simp
    rcases List.mem_cons.1 hb with rfl | hb
    · simp
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (h.flip_mem b hb))
  have hu : parity E (u ++ [a]) = false := hE _ List.mem_cons_self
  have hw : parity E (a.flip :: w) = false := hE _ (List.mem_cons_of_mem _ List.mem_cons_self)
  rw [parity_append] at hu
  rw [← List.singleton_append, parity_append] at hw
  obtain ⟨c, h1, h2⟩ := h.exists_colour E fun r hr => by
    rcases List.mem_cons.1 hr with rfl | hr
    · revert hu hw
      simp only [parity_append]
      simp [parity, TangleEnd.flip]
      exact fun h1 h2 => h1.trans h2
    · exact hE r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
  obtain ⟨x, hx⟩ := h2 _ List.mem_cons_self
  obtain ⟨y, hxy, hyx⟩ := (follows_append x x u w).1 hx
  let c' : TangleEnd κ → Bool := fun b => if b = a then x else if b = a.flip then y else c b
  have hc' : ∀ b ∈ ((u ++ w) :: R).flatten, c' b = c b := fun b hb => by
    have e1 : b ≠ a := fun e => hnew b hb (congrArg Prod.fst e)
    have e2 : b ≠ a.flip := fun e => hnew b hb (by rw [e]; rfl)
    simp only [c', if_neg e1, if_neg e2]
  have hyE : y = xor x (parity E u) := by
    clear hx hyx hu hw hp hnew h h1 h2 hc' c' hE
    induction u generalizing x with
    | nil => simpa [Follows, parity] using hxy.symm
    | cons b u ih =>
      obtain ⟨hb, hxy⟩ := hxy
      rw [ih (c b) hxy, hb, Bool.xor_assoc]
      rfl
  have hae : parity E u = E a.1 := by
    revert hu; simp [parity]
  have hca : c' a = x := if_pos rfl
  have hca' : c' a.flip = y := by
    simp only [c', if_neg (flip_ne a), if_true]
  refine ⟨c', fun b hb => ?_, fun r hr => ?_⟩
  · rcases List.mem_cons.1 (hp.mem_iff.1 hb) with rfl | hb
    · rw [hca, hca', hyE, hae]
    rcases List.mem_cons.1 hb with rfl | hb
    · rw [TangleEnd.flip_flip, hca, hca', hyE, hae, show a.flip.1 = a.1 from rfl, Bool.xor_assoc,
        Bool.xor_self, Bool.xor_false]
    rw [hc' b hb, hc' _ (h.flip_mem b hb)]
    exact h1 b hb
  rcases List.mem_cons.1 hr with rfl | hr
  · refine ⟨x, (follows_append _ _ u [a]).2 ⟨y,
      (follows_congr_colour _ _ fun b hb => hc' b (by simp [hb])).2 hxy, ?_, hca⟩⟩
    rw [hca, hyE, hae, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  rcases List.mem_cons.1 hr with rfl | hr
  · refine ⟨x, ?_, ?_⟩
    · rw [hca', hyE, hae]; rfl
    · rw [hca']
      exact (follows_congr_colour _ _ fun b hb => hc' b (by simp [hb])).2 hyx
  · obtain ⟨z, hz⟩ := h2 r (List.mem_cons_of_mem _ hr)
    exact ⟨z, (follows_congr_colour _ _ fun b hb =>
      hc' b (List.mem_flatten.2 ⟨r, List.mem_cons_of_mem _ hr, hb⟩)).2 hz⟩

end IsPlanar

end Canon.StringNet.PlanarWords
