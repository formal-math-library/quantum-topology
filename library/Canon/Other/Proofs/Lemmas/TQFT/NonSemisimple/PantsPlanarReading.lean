import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsPlaces
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsReading

/-!
# Pants read as nets in the slice

A reading of pants gives their coupon and arcs as a net in the upper slice with the ends of the
round pants, the arcs indexed as theirs. Two readings put the ends on the coupon at the same
places, since colours or, for equal colours, the net decide them.

## Main definitions

* `Canon.RoundPants.IsReading`.

## Main results

* `Canon.RoundPants.IsReading.pos_eq`
* `Canon.DecoratedCobordism.IsPants.exists_isReading`
-/

noncomputable section

open Set Function Complex
open scoped Manifold ContDiff

namespace Canon.RoundPants

open DecoratedSurface (gradingSphere)

variable {k l : ℤ} {r : ℕ} [r.AtLeastTwo]
  {M : DecoratedCobordism ((gradingSphere r k).disjointUnion (gradingSphere r l))
    (gradingSphere r (k + l))}

/-- The coupon and the arcs of the pants `M`, lying in space by `ι`, are the net `sq`, `arc` in
the slice, the arc `e i` being in the place of the arc `slot k l i` of the round pants: it has the
colour and free ends of that arc and its end on the coupon is at `pos i`, on the same side. -/
structure IsReading (M : DecoratedCobordism ((gradingSphere r k).disjointUnion (gradingSphere r l))
    (gradingSphere r (k + l))) (ι : M.Carrier → EuclideanSpace ℝ (Fin 3))
    (e : Fin (slots k l).length ≃ Fin M.graph.numEdges) (sq : ℝ × ℝ → ℂ)
    (arc : Fin (slots k l).length → ℝ → ℂ) (pos : Fin (slots k l).length → ℝ × ℝ) : Prop where
  net : IsPlaneNet sq arc (fun i ↦ slotPort (slot k l i)) pos
  coupon_eq : ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, ι (M.graph.coupon c p) = slicePoint (sq p)
  curve_eq : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
    ι (M.graph.curve (.inr (e i)) t) = slicePoint (arc i t)
  velocity_eq : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
    differential (collarModel 2) (𝓡 3) ι (M.graph.curve (.inr (e i)) t)
      (M.graph.velocity (.inr (e i)) t) = slicePoint (deriv (arc i) t)
  band_eq : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∃ a : ℝ, 0 < a ∧
    differential (collarModel 2) (𝓡 3) ι (M.graph.curve (.inr (e i)) t)
      (M.graph.band (.inr (e i)) t).2 = a • slicePoint (I * deriv (arc i) t)
  free_end : ∀ i (b : Fin 2), slotPort (slot k l i) ≠ some b →
    arc i (b : ℕ) = sliceCoord (core (offset k l) (slot k l i) (b : ℕ)) ∧ ∃ a : ℝ, 0 < a ∧
      deriv (arc i) (b : ℕ) = a • sliceCoord (speed (offset k l) (slot k l i) (b : ℕ))
  edgeColour_eq : ∀ i, M.graph.edgeColour (e i) = colour k l r (slot k l i)
  label_eq : ∀ c, M.graph.label c = label k l r
  port_range : range (label k l r).portPoint =
    pos '' {i | slotPort (slot k l i) ≠ none}
  pos_snd : ∀ i, ∀ b : Fin 2, slotPort (slot k l i) = some b → (pos i).2 = if b = 1 then 0 else 1
  pos_of_ne : k ≠ l → ∀ i b p, endpoint k l r (i, b) = Sum.inl ⟨0, p⟩ →
    pos i = (label k l r).portPoint p

/-- An end on the coupon in the round pants is at a port. -/
theorem exists_endpoint_eq_inl {i : Fin (slots k l).length} {b : Fin 2}
    (h : slotPort (slot k l i) = some b) : ∃ p, endpoint k l r (i, b) = Sum.inl ⟨0, p⟩ := by
  cases h' : endpoint k l r (i, b) with
  | inl c => exact ⟨c.2, by rw [Subsingleton.elim (0 : Fin 1) c.1]⟩
  | inr x => exact absurd h (slotPort_of_endpoint_inr h')

/-- Two readings put the ends on the coupon at the same places. -/
theorem IsReading.pos_eq
    {M' : DecoratedCobordism ((gradingSphere r k).disjointUnion (gradingSphere r l))
      (gradingSphere r (k + l))} {ι : M.Carrier → EuclideanSpace ℝ (Fin 3)}
    {ι' : M'.Carrier → EuclideanSpace ℝ (Fin 3)} {e : Fin (slots k l).length ≃ Fin M.graph.numEdges}
    {e' : Fin (slots k l).length ≃ Fin M'.graph.numEdges} {sq sq' : ℝ × ℝ → ℂ}
    {arc arc' : Fin (slots k l).length → ℝ → ℂ} {pos pos' : Fin (slots k l).length → ℝ × ℝ}
    (h : IsReading M ι e sq arc pos) (h' : IsReading M' ι' e' sq' arc' pos') {i b}
    (hb : slotPort (slot k l i) = some b) : pos' i = pos i := by
  rcases ne_or_eq k l with hkl | rfl
  · obtain ⟨p, hp⟩ := exists_endpoint_eq_inl (r := r) hb
    rw [h.pos_of_ne hkl i b p hp, h'.pos_of_ne hkl i b p hp]
  have hinj : ∀ {q : ℝ × ℝ → ℂ} {a : Fin (slots k k).length → ℝ → ℂ}
      {P : Fin (slots k k).length → ℝ × ℝ},
      IsPlaneNet q a (fun i ↦ slotPort (slot k k i)) P →
      InjOn P {i | slotPort (slot k k i) ≠ none} := by
    intro q a P hN x hx y hy e
    obtain ⟨bx, hbx⟩ := Option.ne_none_iff_exists'.1 hx
    obtain ⟨by', hby⟩ := Option.ne_none_iff_exists'.1 hy
    refine congrArg Prod.fst (hN.injOn_arc (x₁ := (x, ((bx : ℕ) : ℝ))) ?_
      (x₂ := (y, ((by' : ℕ) : ℝ))) ?_ ?_)
    · fin_cases bx <;> simp
    · fin_cases by' <;> simp
    · simp only
      rw [(hN.port_end x bx hbx).2.2.1, (hN.port_end y by' hby).2.2.1, e]
  have hk : k ≠ 0 := fun hk ↦ by
    have hm := (mem_slots k k).1 (slot_mem k k i)
    generalize slot k k i = s at hb hm
    subst hk
    fin_cases s <;> simp [slotPort, legDegree] at hb hm
  obtain ⟨i₃, h₃⟩ := List.mem_iff_get.1 ((mem_slots k k (i := 3)).2 (by
    simp [legDegree]; omega))
  obtain ⟨i₄, h₄⟩ := List.mem_iff_get.1 ((mem_slots k k (i := 4)).2 (by simp [legDegree, hk]))
  obtain ⟨i₅, h₅⟩ := List.mem_iff_get.1 ((mem_slots k k (i := 5)).2 (by simp [legDegree, hk]))
  replace h₃ : slot k k i₃ = 3 := h₃
  replace h₄ : slot k k i₄ = 4 := h₄
  replace h₅ : slot k k i₅ = 5 := h₅
  have p₃ : slotPort (slot k k i₃) = some 1 := by rw [h₃]; rfl
  have p₄ : slotPort (slot k k i₄) = some 0 := by rw [h₄]; rfl
  have p₅ : slotPort (slot k k i₅) = some 0 := by rw [h₅]; rfl
  have hall : ∀ j, slotPort (slot k k j) ≠ none → j = i₃ ∨ j = i₄ ∨ j = i₅ := fun j hj ↦ by
    have hget := (nodup_slots k k).injective_get
    have key : slot k k j = 3 ∨ slot k k j = 4 ∨ slot k k j = 5 := by
      revert hj
      generalize slot k k j = s
      revert s
      decide
    rcases key with e | e | e
    exacts [.inl (hget (e.trans h₃.symm)), .inr (.inl (hget (e.trans h₄.symm))),
      .inr (.inr (hget (e.trans h₅.symm)))]
  -- the places that the readings use are those of the label
  have hrange : ∀ j, slotPort (slot k k j) ≠ none → ∃ j', slotPort (slot k k j') ≠ none ∧
      pos j' = pos' j ∧ (pos j').2 = (pos' j).2 := fun j hj ↦ by
    obtain ⟨j', hj', e⟩ := h.port_range.subset (h'.port_range.symm.subset ⟨j, hj, rfl⟩)
    exact ⟨j', hj', e, congrArg Prod.snd e⟩
  have u₃ := h.pos_snd i₃ 1 p₃
  have u₄ := h.pos_snd i₄ 0 p₄
  have u₅ := h.pos_snd i₅ 0 p₅
  simp only [↓reduceIte, Fin.isValue, zero_ne_one] at u₃ u₄ u₅
  have hne : i₄ ≠ i₅ := fun e ↦ by rw [e, h₅] at h₄; simp at h₄
  have e₃ : pos' i₃ = pos i₃ := by
    obtain ⟨j, hj, e, es⟩ := hrange i₃ (Option.ne_none_iff_exists'.2 ⟨_, p₃⟩)
    have := h'.pos_snd i₃ 1 p₃
    rcases hall j hj with rfl | rfl | rfl
    · exact e.symm
    all_goals simp_all
  have hup : ∀ j, j = i₄ ∨ j = i₅ → pos' j = pos i₄ ∨ pos' j = pos i₅ := fun j hj ↦ by
    have hjp : slotPort (slot k k j) = some 0 := by rcases hj with rfl | rfl <;> assumption
    obtain ⟨j', hj', e, es⟩ := hrange j (Option.ne_none_iff_exists'.2 ⟨_, hjp⟩)
    have := h'.pos_snd j 0 hjp
    rcases hall j' hj' with rfl | rfl | rfl
    · simp_all
    exacts [.inl e.symm, .inr e.symm]
  have hne' : pos' i₄ ≠ pos' i₅ := fun e ↦
    hne (hinj h'.net (Option.ne_none_iff_exists'.2 ⟨_, p₄⟩)
      (Option.ne_none_iff_exists'.2 ⟨_, p₅⟩) e)
  have e₄₅ : pos' i₄ = pos i₄ ∧ pos' i₅ = pos i₅ := by
    rcases hup i₄ (.inl rfl) with a | a <;> rcases hup i₅ (.inr rfl) with b | b
    · exact absurd (a.trans b.symm) hne'
    · exact ⟨a, b⟩
    · exact (IsPlaneNet.false_of_swapped h.net h'.net
        (fun l b hl ↦ (h'.free_end l b hl).1.trans (h.free_end l b hl).1.symm)
        p₃ p₄ p₅ hne u₃ u₄ u₅ e₃ a b).elim
    · exact absurd (a.trans b.symm) hne'
  rcases hall i (Option.ne_none_iff_exists'.2 ⟨_, hb⟩) with rfl | rfl | rfl
  exacts [e₃, e₄₅.1, e₄₅.2]

end Canon.RoundPants

namespace Canon.DecoratedCobordism

open RoundPants

variable {k l : ℤ} {r : ℕ} [r.AtLeastTwo]
  {M : DecoratedCobordism (source k l r) (target k l r)}

/-- Pants whose arcs are matched with the round ones, by colour and free ends, have a reading. -/
theorem IsPants.exists_isReading (hM : M.IsPants k l)
    {ι : M.Carrier → EuclideanSpace ℝ (Fin 3)} (hι : M.IsPlanarIn region ι)
    (hl : ∀ x, ι (M.bordism.inFace (Sum.inl x)) = leftCentre + Subtype.val x)
    (hr : ∀ x, ι (M.bordism.inFace (Sum.inr x)) = rightCentre + Subtype.val x)
    (ho : ∀ y, ι (M.bordism.outFace y) = (4 : ℝ) • Subtype.val y)
    (e : Fin (slots k l).length ≃ Fin M.graph.numEdges)
    (hcol : ∀ i, M.graph.edgeColour (e i) = colour k l r (slot k l i))
    (hfree : ∀ i b x, endpoint k l r (i, b) = Sum.inr x →
      ∃ x', M.graph.endpoint (e i, b) = Sum.inr x' ∧
        ι (M.graph.edge (e i) (b : ℕ)).proj = core (offset k l) (slot k l i) (b : ℕ))
    (hport : ∀ i b c p, endpoint k l r (i, b) = Sum.inl ⟨c, p⟩ →
      ∃ c' p', M.graph.endpoint (e i, b) = Sum.inl ⟨c', p'⟩ ∧
        ((M.graph.label c').portPoint p').2 = ((label k l r).portPoint p).2 ∧
        (k ≠ l → (M.graph.label c').portPoint p' = (label k l r).portPoint p)) :
    ∃ sq arc pos, IsReading M ι e sq arc pos := by
  obtain ⟨sq, arc, pos, hnet, hsq, harc, hfe, hpos⟩ := hM.exists_planeNet hι hl hr ho e hfree
    fun i b c hc ↦ let ⟨c', p', h, _⟩ := hport i b c.1 c.2 hc; ⟨⟨c', p'⟩, h⟩
  obtain ⟨-, -, -, hC, -, ⟨_, hlabel⟩, -, -⟩ := hM
  have hlab : ∀ c, M.graph.label c = label k l r := hlabel
  have hports : ∀ i b, slotPort (slot k l i) = some b → ∃ p : (label k l r).Port,
      endpoint k l r (i, b) = Sum.inl ⟨0, p⟩ ∧ pos i ∈ range (label k l r).portPoint ∧
        (pos i).2 = ((label k l r).portPoint p).2 ∧
        (k ≠ l → pos i = (label k l r).portPoint p) := fun i b hb ↦ by
    obtain ⟨p, hp⟩ := exists_endpoint_eq_inl (r := r) hb
    obtain ⟨c', p', hc', h2, hne⟩ := hport i b 0 p hp
    have key : ∀ L, L = label k l r → ∀ q : L.Port,
        L.portPoint q ∈ range (label k l r).portPoint := by
      rintro _ rfl q
      exact ⟨q, rfl⟩
    rw [(hpos i b c' p' hc').2]
    exact ⟨p, hp, key _ (hlab c') p', h2, hne⟩
  refine ⟨sq, arc, pos, hnet, hsq, fun i t ht ↦ (harc i t ht).1, fun i t ht ↦ (harc i t ht).2.1,
    fun i t ht ↦ (harc i t ht).2.2, hfe, hcol, hlab, Subset.antisymm ?_ ?_, fun i b hb ↦ ?_,
    fun hkl i b p hp ↦ ?_⟩
  · rintro _ ⟨p, rfl⟩
    set c₀ : Fin M.graph.numCoupons := ⟨0, by omega⟩
    have key : ∀ L, L = label k l r → ∃ q : L.Port, L.portPoint q = (label k l r).portPoint p := by
      rintro _ rfl
      exact ⟨p, rfl⟩
    obtain ⟨q, hq⟩ := key _ (hlab c₀)
    obtain ⟨⟨j, b⟩, hj⟩ := M.graph.endpoint.surjective (Sum.inl ⟨c₀, q⟩)
    obtain ⟨i, rfl⟩ := e.surjective j
    obtain ⟨h1, h2⟩ := hpos i b c₀ q hj
    exact ⟨i, Option.ne_none_iff_exists'.2 ⟨b, h1⟩, h2.trans hq⟩
  · rintro _ ⟨i, hi, rfl⟩
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hi
    exact (hports i b hb).choose_spec.2.1
  · obtain ⟨p, hp, -, h2, -⟩ := hports i b hb
    rw [h2]
    rw [endpoint_eq_iff] at hp
    obtain ⟨-, rfl⟩ := Prod.ext_iff.1 hp
    rcases p with j | j
    · rw [(label_lower k l r j).2.2]
      rfl
    · rw [(label_upper k l r j).2.2.1]
      rfl
  · obtain ⟨p', hp', -, -, hne⟩ := hports i b (slotPort_of_endpoint_inl hp)
    obtain rfl : p' = p := by simpa using hp'.symm.trans hp
    exact hne hkl

end Canon.DecoratedCobordism

end
