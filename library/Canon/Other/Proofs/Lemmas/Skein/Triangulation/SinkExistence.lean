import Canon.Other.Proofs.Lemmas.Skein.Triangulation.Mirror
import Canon.Other.Proofs.Lemmas.Skein.Triangulation.Sink

/-!
# Relatively prime pairs in triangulations

This is the combinatorial content of Muller's proof that quantum cluster algebras of surfaces with
two marked points on each component equal their upper algebras. The surface is given by a gluing
without corner cycles, cut along the edges outside a set `M`, with two boundary segments in each
part; equivalently each part has two marked points.

## Main results

* `Canon.TriangleGluing.exists_sink_or_source`: exchanges make some edge a sink or a source next
  to another such that cutting along either stays in this class.
-/

namespace Canon.TriangleGluing

variable {E F : Type*} [Fintype F] {M : Set E} {G G' : TriangleGluing E F}

/-- A side followed by a wall on both of its faces is a sink among the edges of `M`, next to the
third side of its face. -/
theorem skewAdjacency_sink {a b : F × Fin 3} (hab : G.Glued M a b)
    (ha : G.side (nextSide a).1 (nextSide a).2 ∉ M)
    (hb : G.side (nextSide b).1 (nextSide b).2 ∉ M)
    (hx : G.side (nextSide (nextSide a)).1 (nextSide (nextSide a)).2 ∈ M) :
    0 < G.skewAdjacency (G.side a.1 a.2)
        (G.side (nextSide (nextSide a)).1 (nextSide (nextSide a)).2) ∧
      ∀ g ∈ M, 0 ≤ G.skewAdjacency (G.side a.1 a.2) g := by
  have hzero : ∀ g ∈ M, G.cornerCount g (G.side a.1 a.2) = 0 := fun g hg => by
    refine Set.ncard_eq_zero (Set.toFinite _) |>.2 (Set.eq_empty_of_forall_notMem ?_)
    rintro p ⟨h₁, h₂⟩
    by_cases hp : p = a
    · subst hp
      exact ha (h₁ ▸ hg)
    · obtain rfl : b = p := hab.unique ⟨Ne.symm hp, h₂.symm, hab.2.2⟩
      exact hb (h₁ ▸ hg)
  refine ⟨?_, fun g hg => by simp [skewAdjacency, hzero g hg]⟩
  have hmem : nextSide (nextSide a) ∈ {p : F × Fin 3 | G.side p.1 (p.2 + 1) = G.side a.1 a.2 ∧
      G.side p.1 p.2 = G.side (nextSide (nextSide a)).1 (nextSide (nextSide a)).2} :=
    ⟨congrArg (fun p : F × Fin 3 => G.side p.1 p.2) (nextSide_nextSide_nextSide a), rfl⟩
  have hpos := Set.ncard_pos (Set.toFinite _) |>.2 ⟨_, hmem⟩
  simp only [skewAdjacency, Matrix.of_apply, hzero _ hx, Nat.cast_zero, sub_zero]
  exact_mod_cast hpos

/-- A skew adjacency between edges of `M` comes from two consecutive sides on such edges. -/
theorem exists_two_sides {i j : E} (hi : i ∈ M) (hj : j ∈ M) (h : G.skewAdjacency i j ≠ 0) :
    ∃ c : F × Fin 3, G.side c.1 c.2 ∈ M ∧ G.side (nextSide c).1 (nextSide c).2 ∈ M := by
  by_contra! hcon
  have key : ∀ p q, p ∈ M → q ∈ M → G.cornerCount p q = 0 := fun p q hp hq =>
    Set.ncard_eq_zero (Set.toFinite _) |>.2 (Set.eq_empty_of_forall_notMem fun c hc =>
      hcon c (hc.2 ▸ hq) (show G.side c.1 (c.2 + 1) ∈ M from hc.1 ▸ hp))
  exact h (by simp [skewAdjacency, key, hi, hj])

variable [DecidableEq F]

omit [Fintype F] in
/-- A part with two consecutive sides on edges of `M` keeps such sides along exchanges. -/
theorem Exchanges.exists_two_sides (h : Exchanges M G G') {c : F × Fin 3}
    (hc : G.side c.1 c.2 ∈ M) (hc' : G.side (nextSide c).1 (nextSide c).2 ∈ M) :
    ∃ d : F × Fin 3, G.Linked M c.1 d.1 ∧ G'.side d.1 d.2 ∈ M ∧
      G'.side (nextSide d).1 (nextSide d).2 ∈ M := by
  induction h with
  | refl => exact ⟨c, .refl _, hc, hc'⟩
  | @tail G₁ G₂ hex h ih =>
    obtain ⟨a, b, hab, hne, rfl⟩ := h
    obtain ⟨d, hcd, hd, hd'⟩ := ih
    obtain ⟨va, vb, v1, v2, w1, w2⟩ := flipPerm_values hne
    by_cases hout : d.1 ≠ a.1 ∧ d.1 ≠ b.1
    · refine ⟨d, hcd, ?_, ?_⟩
      · rw [flipAt_side, flipPerm_of_ne hout.1 hout.2]; exact hd
      · rw [flipAt_side, flipPerm_of_ne (by simpa using hout.1) (by simpa using hout.2)]; exact hd'
    have hl : ∀ x : F × Fin 3, x.1 = a.1 ∨ x.1 = b.1 → G.Linked M c.1 x.1 := fun x hx => by
      have hl : G.Linked M a.1 b.1 := (Exchanges.linked_iff hex subset_rfl).1 hab.linked
      by_cases e : d.1 = a.1
      · rcases hx with h | h <;> rw [h]
        exacts [e ▸ hcd, (e ▸ hcd).trans hl]
      · have e' : d.1 = b.1 := not_not.1 fun e' => hout ⟨e, e'⟩
        rcases hx with h | h <;> rw [h]
        exacts [(e' ▸ hcd).trans hl.symm, e' ▸ hcd]
    have hb' : G₁.side b.1 b.2 ∈ M := hab.symm.2.2
    suffices G₁.side (nextSide a).1 (nextSide a).2 ∈ M ∨
        G₁.side (nextSide (nextSide a)).1 (nextSide (nextSide a)).2 ∈ M ∨
        G₁.side (nextSide b).1 (nextSide b).2 ∈ M ∨
        G₁.side (nextSide (nextSide b)).1 (nextSide (nextSide b)).2 ∈ M by
      rcases this with h | h | h | h
      · exact ⟨nextSide (nextSide a), hl _ (.inl rfl), by rw [flipAt_side, v2]; exact h,
          by rw [nextSide_nextSide_nextSide, flipAt_side, va]; exact hab.2.2⟩
      · exact ⟨b, hl _ (.inr rfl), by rw [flipAt_side, vb]; exact hb',
          by rw [flipAt_side, w1]; exact h⟩
      · exact ⟨nextSide (nextSide b), hl _ (.inr rfl), by rw [flipAt_side, w2]; exact h,
          by rw [nextSide_nextSide_nextSide, flipAt_side, vb]; exact hb'⟩
      · exact ⟨a, hl _ (.inl rfl), by rw [flipAt_side, va]; exact hab.2.2,
          by rw [flipAt_side, v1]; exact h⟩
    rcases square_cases a b d with e | e | e | e | e | e | e
    · exact .inl (e ▸ hd')
    · exact .inl (e ▸ hd)
    · exact .inr (.inl (e ▸ hd))
    · exact .inr (.inr (.inl (e ▸ hd')))
    · exact .inr (.inr (.inl (e ▸ hd)))
    · exact .inr (.inr (.inr (e ▸ hd)))
    · exact absurd e hout

/-- The labels of the three vertices of a face differ somewhere. -/
def IsNonconstantFace {V : Type*} (v : F × Fin 3 → V) (f : F) : Prop :=
  ∃ n m, v (f, n) ≠ v (f, m)

omit [DecidableEq F] [Fintype F] in
/-- In a face with different labels, two particular pairs of neighbours do not both agree. -/
theorem IsNonconstantFace.exists_ne {V : Type*} {v : F × Fin 3 → V} (d : F × Fin 3)
    (h : IsNonconstantFace v d.1) :
    v (nextSide d) ≠ v (nextSide (nextSide d)) ∨ v (nextSide (nextSide d)) ≠ v d := by
  by_contra! hc
  obtain ⟨n, m, hnm⟩ := h
  have key : ∀ n, v (d.1, n) = v d := by
    have : ∀ m n : Fin 3, n = m ∨ n = m + 1 ∨ n = m + 1 + 1 := by decide
    intro n
    rcases this d.2 n with rfl | rfl | rfl
    exacts [rfl, hc.1.trans hc.2, hc.2]
  exact hnm ((key n).trans (key m).symm)

omit [DecidableEq F] [Fintype F] in
/-- In a face that is not nonconstant all labels agree. -/
theorem eq_of_not_isNonconstantFace {V : Type*} {v : F × Fin 3 → V} {d e : F × Fin 3}
    (h : ¬IsNonconstantFace v d.1) (he : e.1 = d.1) : v e = v d := by
  obtain ⟨f, n⟩ := e
  obtain rfl : f = d.1 := he
  by_contra hne
  exact h ⟨n, d.2, hne⟩

omit [DecidableEq F] [Fintype F] in
/-- A linked set of faces is closed under gluing. -/
theorem Linked.mem_of_closed {P : F → Prop} (hP : ∀ a b, G.Glued M a b → P a.1 → P b.1) {f g : F}
    (h : G.Linked M f g) : P f ↔ P g := by
  induction h with
  | rel g k h =>
    obtain ⟨x, y, hxy, rfl, rfl⟩ := h
    exact ⟨hP x y hxy, hP y x hxy.symm⟩
  | refl g => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

omit [DecidableEq F] [Fintype F] in
/-- In a part with two walls some face is nonconstant for the labelling by ends of fans. -/
theorem exists_isNonconstantFace {v : F × Fin 3 → F × Fin 3} (h₂ : G.HasTwoWalls M)
    (hv : G.IsLabelling M v) (hend : ∀ w, G.side w.1 w.2 ∉ M → v (nextSide w) = nextSide w)
    (f₀ : F) : ∃ f, G.Linked M f₀ f ∧ IsNonconstantFace v f := by
  by_contra! hcon
  obtain ⟨w, w', hne, hl, hl', hw, hw'⟩ := h₂ f₀
  suffices ∀ f g, G.Linked M f g → G.Linked M f₀ f → ∀ n m, v (f, n) = v (g, m) from
    hne (nextSide_injective ((hend w hw).symm.trans
      ((this _ _ (hl.symm.trans hl') hl (w.2 + 1) (w'.2 + 1)).trans (hend w' hw'))))
  intro f g h
  induction h with
  | rel f g h =>
    obtain ⟨x, y, hxy, rfl, rfl⟩ := h
    intro hf n m
    rw [eq_of_not_isNonconstantFace (d := nextSide x) (hcon _ hf) (e := (x.1, n)) rfl, hv x y hxy,
      eq_of_not_isNonconstantFace (d := y) (hcon _ (hf.trans hxy.linked)) (e := (y.1, m)) rfl]
  | refl f => exact fun hf n m => eq_of_not_isNonconstantFace (d := (f, m)) (hcon f hf) rfl
  | symm f g h ih => exact fun hg n m => (ih (hg.trans (Linked.symm h)) m n).symm
  | trans f g k h _ ih ih' => exact fun hf n m => (ih hf n m).trans (ih' (hf.trans h) m m)

/-- Exchanges reach a nonconstant face with a wall after a side in `M`, in the part of two given
consecutive sides in `M`. -/
theorem exists_side_before_wall {r : F × Fin 3 → ℤ} (hr : G.IsHeight r)
    (hM : M ⊆ {e | G.IsInteriorEdge e}) (h₂ : G.HasTwoWalls M) {c : F × Fin 3}
    (hc : G.side c.1 c.2 ∈ M) :
    ∃ G' a, ∃ v : F × Fin 3 → F × Fin 3, Exchanges M G G' ∧ G'.IsLabelling M v ∧
      G'.Linked M c.1 a.1 ∧ IsNonconstantFace v a.1 ∧
      (G'.side a.1 a.2 ∈ M ∧ G'.side (nextSide a).1 (nextSide a).2 ∉ M ∨
        G'.side a.1 a.2 ∉ M ∧ G'.side (nextSide a).1 (nextSide a).2 ∈ M ∧
          G'.side (nextSide (nextSide a)).1 (nextSide (nextSide a)).2 ∈ M) := by
  classical
  obtain ⟨v, hv, hend⟩ := hr.exists_endLabelling hM
  obtain ⟨f, hfl, hnc⟩ := exists_isNonconstantFace h₂ hv hend c.1
  have hsome : ∃ n, G.side f n ∈ M := by
    by_contra! hall
    refine hall c.2 ?_
    have e : c.1 = f := (hfl.mem_of_closed (P := (· = f)) fun x y hxy e =>
      absurd (e ▸ hxy.2.2) (hall x.2)).2 rfl
    exact e ▸ hc
  by_cases hwall : ∃ n, G.side f n ∉ M
  · obtain ⟨n, hn⟩ := hwall
    by_cases hm : G.side (nextSide (f, n)).1 (nextSide (f, n)).2 ∈ M
    · by_cases hm' : G.side (nextSide (nextSide (f, n))).1 (nextSide (nextSide (f, n))).2 ∈ M
      · exact ⟨G, (f, n), v, .refl, hv, hfl, hnc, .inr ⟨hn, hm, hm'⟩⟩
      · exact ⟨G, nextSide (f, n), v, .refl, hv, hfl, hnc, .inl ⟨hm, hm'⟩⟩
    · refine ⟨G, nextSide (nextSide (f, n)), v, .refl, hv, hfl, hnc, .inl ⟨?_, ?_⟩⟩
      · obtain ⟨k, hk⟩ := hsome
        have : ∀ m k : Fin 3, k = m ∨ k = m + 1 ∨ k = m + 1 + 1 := by decide
        rcases this n k with rfl | rfl | rfl
        exacts [absurd hk hn, absurd hk hm, hk]
      · rw [nextSide_nextSide_nextSide]; exact hn
  push Not at hwall
  obtain ⟨a, rfl, hne⟩ : ∃ a : F × Fin 3, a.1 = f ∧ v a ≠ v (nextSide a) := by
    rcases IsNonconstantFace.exists_ne (f, 0) hnc with h | h
    · exact ⟨nextSide (f, 0), rfl, h⟩
    · refine ⟨nextSide (nextSide (f, 0)), rfl, ?_⟩
      rwa [nextSide_nextSide_nextSide]
  set M' := M \ {G.side a.1 a.2} with hM'
  have hsub : M' ⊆ M := Set.sdiff_subset
  obtain ⟨G', a', v', hex, hside, hw, hv', hlink, hva, hva', -⟩ := exists_clear_next G hr
    (hsub.trans hM) hsub hv (b := a) (fun e => e.2 rfl) hne
  have hexM : Exchanges M G G' := hex.mono hsub
  obtain ⟨r', hr'⟩ := hexM.exists_height hr
  have haM : G'.side a'.1 a'.2 ∈ M := by rw [hside]; exact hwall a.2
  refine ⟨G', a', v', hexM, hv', ?_, ⟨a'.2, a'.2 + 1, ?_⟩, .inl ⟨haM, fun h => ?_⟩⟩
  · exact (hexM.linked_iff subset_rfl).2 (hfl.trans (hlink.mono hsub))
  · exact fun e => hne (hva.symm.trans (e.trans hva'))
  · refine hr'.side_nextSide_ne (M := M) haM ?_
    rw [hside]
    exact not_not.1 fun e => hw ⟨h, e⟩

/-- Exchanges reach a nonconstant face with one wall and two sides in `M`, if some part has two
consecutive sides in `M`. -/
theorem exists_face_one_wall {r : F × Fin 3 → ℤ} (hr : G.IsHeight r)
    (hM : M ⊆ {e | G.IsInteriorEdge e}) (h₂ : G.HasTwoWalls M) {c : F × Fin 3}
    (hc : G.side c.1 c.2 ∈ M) (hc' : G.side (nextSide c).1 (nextSide c).2 ∈ M) :
    ∃ G' d, ∃ v : F × Fin 3 → F × Fin 3, Exchanges M G G' ∧ G'.IsLabelling M v ∧
      G'.side d.1 d.2 ∉ M ∧ G'.side (nextSide d).1 (nextSide d).2 ∈ M ∧
      G'.side (nextSide (nextSide d)).1 (nextSide (nextSide d)).2 ∈ M ∧
      IsNonconstantFace v d.1 := by
  obtain ⟨G₁, a, v, hex, hv, hla, hnc, ⟨ha, hw⟩ | ⟨h₀, h₁, h₁'⟩⟩ :=
    exists_side_before_wall hr hM h₂ hc
  swap
  · exact ⟨G₁, a, v, hex, hv, h₀, h₁, h₁', hnc⟩
  by_cases hw' : G₁.side (nextSide (nextSide a)).1 (nextSide (nextSide a)).2 ∈ M
  · exact ⟨G₁, nextSide a, v, hex, hv, hw, hw', by rw [nextSide_nextSide_nextSide]; exact ha, hnc⟩
  obtain ⟨r₁, hr₁⟩ := hex.exists_height hr
  obtain ⟨b, hab⟩ := exists_glued (hex.subset_interior hM) (a := a) ha
  have hne : a.1 ≠ b.1 := hr₁.fst_ne hab
  obtain ⟨va, vb, v1, v2, w1, w2⟩ := flipPerm_values hne
  have hB : G₁.side (nextSide b).1 (nextSide b).2 ∈ M ∨
      G₁.side (nextSide (nextSide b)).1 (nextSide (nextSide b)).2 ∈ M := by
    by_contra! hB
    obtain ⟨d, hcd, hd, hd'⟩ := hex.exists_two_sides hc hc'
    have key : ∀ x : F × Fin 3, G₁.side x.1 x.2 ∈ M → x.1 = a.1 ∨ x.1 = b.1 → x = a ∨ x = b := by
      intro x hx hx'
      rcases square_cases a b x with e | e | e | e | e | e | e
      exacts [.inl e, absurd (e ▸ hx) hw, absurd (e ▸ hx) hw', .inr e, absurd (e ▸ hx) hB.1,
        absurd (e ▸ hx) hB.2, absurd hx' (not_or.2 e)]
    have hl : G₁.Linked M d.1 a.1 :=
      (Linked.symm ((hex.linked_iff subset_rfl).2 hcd)).trans hla
    have hdin : d.1 = a.1 ∨ d.1 = b.1 :=
      (hl.mem_of_closed (P := fun f => f = a.1 ∨ f = b.1) fun x y hxy hx => by
        rcases key x hxy.2.2 hx with rfl | rfl
        · exact .inr (congrArg Prod.fst (hxy.unique hab))
        · exact .inl (congrArg Prod.fst (hxy.unique hab.symm))).2 (.inl rfl)
    rcases key d hd hdin, key _ hd' (by simpa using hdin) with ⟨e | e, e' | e'⟩
    · exact nextSide_ne d (e'.trans e.symm)
    · exact hne ((congrArg Prod.fst e).symm.trans (congrArg Prod.fst e' :))
    · exact hne ((congrArg Prod.fst e').symm.trans (congrArg Prod.fst e :))
    · exact nextSide_ne d (e'.trans e.symm)
  have hA : v (nextSide a) = v b := hv a b hab
  have hA' : v (nextSide b) = v a := hv b a hab.symm
  have hf : v a = v (nextSide a) → v (nextSide (nextSide a)) = v (nextSide a) → False := by
    intro e e'
    rcases IsNonconstantFace.exists_ne a hnc with h | h
    exacts [h e'.symm, h (e'.trans e.symm)]
  set G₂ := G₁.flipAt a b with hG₂
  set v₂ := v ∘ flipTail a b with hv₂
  have nn : ∀ d : F × Fin 3, nextSide (nextSide d) ≠ d := fun d e =>
    nextSide_ne d (by simpa using (congrArg nextSide e).symm)
  have n0 : ∀ c d : F × Fin 3, c.1 = a.1 → d.1 = b.1 → c ≠ d :=
    fun c d hc hd e => hne (hc.symm.trans ((congrArg Prod.fst e).trans hd))
  have la : v₂ a = v (nextSide (nextSide a)) := by simp [v₂, flipTail]
  have la₁ : v₂ (nextSide a) = v (nextSide (nextSide b)) := by
    simp [v₂, flipTail, nextSide_ne, n0 (nextSide a) b rfl rfl, v1]
  have la₂ : v₂ (nextSide (nextSide a)) = v (nextSide a) := by
    simp [v₂, flipTail, nn, n0 (nextSide (nextSide a)) b rfl rfl, v2]
  have lb : v₂ b = v (nextSide (nextSide b)) := by
    simp [v₂, flipTail, (n0 a b rfl rfl).symm]
  have lb₁ : v₂ (nextSide b) = v (nextSide (nextSide a)) := by
    simp [v₂, flipTail, nextSide_ne, (n0 a (nextSide b) rfl rfl).symm, w1]
  have lb₂ : v₂ (nextSide (nextSide b)) = v (nextSide b) := by
    simp [v₂, flipTail, nn, (n0 a (nextSide (nextSide b)) rfl rfl).symm, w2]
  have hex₂ : Exchanges M G G₂ := hex.tail ⟨a, b, hab, hne, rfl⟩
  have hb : G₁.side b.1 b.2 ∈ M := hab.symm.2.2
  by_cases hB₂ : G₁.side (nextSide (nextSide b)).1 (nextSide (nextSide b)).2 ∈ M
  · by_cases hY : IsNonconstantFace v₂ a.1
    · exact ⟨G₂, nextSide (nextSide a), v₂, hex₂, hv.flipAt hab hne,
        by rw [hG₂, flipAt_side, v2]; exact hw,
        by rw [nextSide_nextSide_nextSide, hG₂, flipAt_side, va]; exact ha,
        by rw [nextSide_nextSide_nextSide, hG₂, flipAt_side, v1]; exact hB₂, hY⟩
    have y₁ := eq_of_not_isNonconstantFace (d := a) (e := nextSide a) hY rfl
    have y₂ := eq_of_not_isNonconstantFace (d := a) (e := nextSide (nextSide a)) hY rfl
    rw [la, la₁] at y₁
    rw [la, la₂] at y₂
    by_cases hB₁ : G₁.side (nextSide b).1 (nextSide b).2 ∈ M
    · refine ⟨G₂, nextSide b, v₂, hex₂, hv.flipAt hab hne,
        by rw [hG₂, flipAt_side, w1]; exact hw',
        by rw [hG₂, flipAt_side, w2]; exact hB₁,
        by rw [nextSide_nextSide_nextSide, hG₂, flipAt_side, vb]; exact hb,
        ⟨b.2 + 1, b.2 + 1 + 1, fun e => ?_⟩⟩
      exact hf ((hA'.symm.trans (lb₂.symm.trans (e.symm.trans lb₁))).trans y₂.symm) y₂.symm
    · exact ⟨G₁, nextSide b, v, hex, hv, hB₁, hB₂, by rw [nextSide_nextSide_nextSide]; exact hb,
        ⟨b.2, b.2 + 1, fun e => hf (hA'.symm.trans (e.symm.trans hA.symm)) y₂.symm⟩⟩
  · have hB₁ := hB.resolve_right hB₂
    by_cases hX : IsNonconstantFace v₂ b.1
    · exact ⟨G₂, nextSide b, v₂, hex₂, hv.flipAt hab hne,
        by rw [hG₂, flipAt_side, w1]; exact hw',
        by rw [hG₂, flipAt_side, w2]; exact hB₁,
        by rw [nextSide_nextSide_nextSide, hG₂, flipAt_side, vb]; exact hb, hX⟩
    have x₁ := eq_of_not_isNonconstantFace (d := b) (e := nextSide b) hX rfl
    have x₂ := eq_of_not_isNonconstantFace (d := b) (e := nextSide (nextSide b)) hX rfl
    rw [lb, lb₁] at x₁
    rw [lb, lb₂] at x₂
    refine ⟨G₁, nextSide (nextSide b), v, hex, hv, hB₂,
      by rw [nextSide_nextSide_nextSide]; exact hb,
      by rw [nextSide_nextSide_nextSide]; exact hB₁, ⟨b.2, b.2 + 1, fun e => ?_⟩⟩
    have e₁ : v a = v (nextSide a) := hA'.symm.trans (e.symm.trans hA.symm)
    exact hf e₁ (x₁.trans (x₂.symm.trans (hA'.trans e₁)))

/-- **Relatively prime pairs.** In a gluing without corner cycles, cut along the edges outside `M`
with two boundary segments in each part, and with a nonzero skew adjacency between edges of `M`,
flips in `M` reach a gluing where some `y` in `M` is a sink or a source among `M`, adjacent to some
`x` in `M`, and cutting along `x` or along `y` leaves two segments in each part. -/
theorem exists_sink_or_source (hcyc : ∀ c, ¬Relation.TransGen G.NextCorner c c)
    (hM : M ⊆ {e | G.IsInteriorEdge e}) (h₂ : G.HasTwoWalls M) {i j : E} (hi : i ∈ M) (hj : j ∈ M)
    (hij : G.skewAdjacency i j ≠ 0) :
    ∃ G' x y, FlipPath M G G' ∧ x ∈ M ∧ y ∈ M ∧ G'.skewAdjacency y x ≠ 0 ∧
      ((∀ g ∈ M, 0 ≤ G'.skewAdjacency y g) ∨ (∀ g ∈ M, G'.skewAdjacency y g ≤ 0)) ∧
      G'.HasTwoWalls (M \ {x}) ∧ G'.HasTwoWalls (M \ {y}) ∧
      (∀ c, ¬Relation.TransGen G'.NextCorner c c) ∧ M ⊆ {e | G'.IsInteriorEdge e} := by
  obtain ⟨r, hr⟩ := exists_height hcyc
  obtain ⟨c, hc, hc'⟩ := TriangleGluing.exists_two_sides hi hj hij
  obtain ⟨G₁, d, v, hex, hv, h₀, h₁, h₁', hnc⟩ := exists_face_one_wall hr hM h₂ hc hc'
  obtain ⟨r₁, hr₁⟩ := hex.exists_height hr
  have hM₁ := hex.subset_interior hM
  have hT₁ := hex.hasTwoWalls subset_rfl h₂
  rcases hnc.exists_ne with h | h
  · obtain ⟨G', a, b, hex', hab, ha, hb, hx, hTy, hTx⟩ := exists_sink (G := G₁.mirror)
      hr₁.mirror (subset_interior_mirror hM₁) hT₁.mirror hv.mirror
      (a := reverseSide (nextSide d))
      (by rw [mirror_side, reverseSide_reverseSide]; exact h₁)
      (by
        rw [mirror_side, reverseSide_nextSide, reverseSide_reverseSide, nextSide_nextSide_nextSide]
        exact h₀)
      (by
        rw [mirror_side, reverseSide_nextSide, reverseSide_nextSide, reverseSide_reverseSide,
          nextSide_nextSide_nextSide]
        exact h₁')
      (by
        simp only [reverseSide_nextSide, reverseSide_reverseSide, nextSide_nextSide_nextSide]
        exact h.symm)
    obtain ⟨hpos, hnn⟩ := skewAdjacency_sink hab ha hb hx
    have hpath := hex.flipPath.trans (mirror_mirror G₁ ▸ hex'.flipPath.mirror)
    obtain ⟨r', hr'⟩ := hex'.exists_height hr₁.mirror
    exact ⟨G'.mirror, _, _, hpath, hx, hab.2.2,
      by rw [skewAdjacency_mirror]; exact (neg_lt_zero.2 hpos).ne,
      .inr fun g hg => by rw [skewAdjacency_mirror]; exact neg_nonpos.2 (hnn g hg),
      hTx.mirror, hTy.mirror, hr'.mirror.not_transGen,
      subset_interior_mirror (hex'.subset_interior (subset_interior_mirror hM₁))⟩
  · obtain ⟨G', a, b, hex', hab, ha, hb, hx, hTy, hTx⟩ := exists_sink hr₁ hM₁ hT₁ hv
      (a := nextSide (nextSide d)) h₁' (by rw [nextSide_nextSide_nextSide]; exact h₀)
      (by rw [nextSide_nextSide_nextSide]; exact h₁)
      (by rw [nextSide_nextSide_nextSide]; exact h)
    obtain ⟨hpos, hnn⟩ := skewAdjacency_sink hab ha hb hx
    obtain ⟨r', hr'⟩ := hex'.exists_height hr₁
    exact ⟨G', _, _, Exchanges.flipPath (hex.trans hex'), hx, hab.2.2, hpos.ne', .inl hnn, hTx, hTy,
      hr'.not_transGen, hex'.subset_interior hM₁⟩

end Canon.TriangleGluing
