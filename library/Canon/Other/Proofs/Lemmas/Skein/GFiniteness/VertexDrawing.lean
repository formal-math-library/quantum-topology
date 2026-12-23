import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.FrameLayoutFacts
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.SlabPlaces
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.StepRescale

/-!
# Drawings of a vertex with cut bands

In a sheet the square below all ports, the three squares of each port from left to right and the
square above all ports follow one another upwards, the ports standing on a diagonal. So the strands
and squares of a sheet are a drawing of the diagram of a vertex with cut bands.

## Main statements

* `Canon.Skein.ProbeLayout.isDrawing_vertex`: the sheet of a vertex with cut bands.
* `Canon.Skein.ProbeLayout.isDrawing_empty`: the empty picture.
-/

noncomputable section

open Set

namespace Canon.Skein.ProbeLayout

open RibbonExamples (Space)
open SlicedTangle (Slice)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  (ps : List (PortBox Coupon))

/-- Two rows, the first left of the second, are one. -/
private lemma exists_row_append {ι : Type*} {S : ι → StepStrand κ} {l l' : List (TangleEnd κ)}
    {k : Fin l.length → ι} {k' : Fin l'.length → ι} {a b : ℝ} (h : IsRow S l.get k a b)
    (h' : IsRow S l'.get k' a b)
    (hlt : ∀ i j, ∀ t ∈ Icc a b, (S (k i)).x t < (S (k' j)).x t) :
    ∃ K : Fin (l ++ l').length → ι, IsRow S (l ++ l').get K a b ∧ range K = range k ∪ range k' := by
  have hc := (finCongr (List.length_append (as := l) (bs := l')).symm).surjective
  refine ⟨fun i => Fin.append k k' (i.cast List.length_append), ⟨fun i => ?_, fun i j hij => ?_⟩,
    ?_⟩
  · obtain ⟨e, rfl⟩ := hc i
    refine Fin.addCases (fun e => ?_) (fun e => ?_) e
    · simpa [List.getElem_append_left] using h.1 e
    · simpa [List.getElem_append_right] using h'.1 e
  · obtain ⟨e, rfl⟩ := hc i
    obtain ⟨e', rfl⟩ := hc j
    revert hij
    refine Fin.addCases (fun e => ?_) (fun e => ?_) e <;>
      refine Fin.addCases (fun e' => ?_) (fun e' => ?_) e' <;> intro hij t ht <;>
      rw [Fin.lt_def] at hij <;> simp at hij ⊢
    · exact h.2 _ _ hij t ht
    · exact hlt _ _ t ht
    · omega
    · exact h'.2 _ _ (by omega) t ht
  · ext z
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨e, rfl⟩ := hc i
      refine Fin.addCases (fun e => ?_) (fun e => ?_) e <;> simp
    · rintro (⟨e, rfl⟩ | ⟨e, rfl⟩)
      · exact ⟨finCongr List.length_append.symm (Fin.castAdd _ e), by simp⟩
      · exact ⟨finCongr List.length_append.symm (Fin.natAdd _ e), by simp⟩

/-- The strands at the ports before the port `k` that pass it at its left. -/
private lemma exists_lowRow (k : Fin ps.length) {a b : ℝ} (ha : (k : ℕ) - 1 / 2 ≤ a)
    (hb : b ≤ (k : ℕ) + 1 / 2) :
    ∃ kl : Fin ((ps.take k).map PortBox.lowEnd).length → Fin ps.length × Fin 4,
      IsRow (sheetStrand ps) ((ps.take k).map PortBox.lowEnd).get kl a b ∧
      (∀ i t, (sheetStrand ps (kl i)).x t ≤ (k : ℕ) - 1) ∧
      range kl = {s | s.1 < k ∧ s.2 = 0} := by
  have hl : ∀ i : Fin ((ps.take k).map PortBox.lowEnd).length, (i : ℕ) < k := fun i => by
    simpa using i.isLt.trans_le (by simp)
  refine ⟨fun i => (⟨i, (hl i).trans k.isLt⟩, 0), ⟨fun i => ?_, fun i j hij t _ => ?_⟩,
    fun i t => ?_, ?_⟩
  · obtain ⟨h1, h2, h3, -⟩ := lowArc_data (⟨i, (hl i).trans k.isLt⟩ : Fin ps.length)
      ps[(i : ℕ)].side ps[(i : ℕ)].lowColour
    have hk := port_succ_le k
    have hik : ((i : ℕ) : ℝ) + 1 ≤ (k : ℕ) := by exact_mod_cast hl i
    refine ⟨h3.trans ?_, h1.trans_le ?_, le_trans ?_ h2.ge⟩
    · simp
      cases ps[(i : ℕ)] <;> rfl
    · cases ps[(i : ℕ)].side <;> simp <;> linarith
    · linarith
  · have hi : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hij
    obtain ⟨⟨-, h1⟩, -⟩ := lowArc_x (⟨i, (hl i).trans k.isLt⟩ : Fin ps.length)
      ps[(i : ℕ)].side ps[(i : ℕ)].lowColour t
    obtain ⟨⟨h2, -⟩, -⟩ := lowArc_x (⟨j, (hl j).trans k.isLt⟩ : Fin ps.length)
      ps[(j : ℕ)].side ps[(j : ℕ)].lowColour t
    show (lowArc _ _ _).x t < (lowArc _ _ _).x t
    simp only [Fin.getElem_fin, unit] at h2 ⊢
    linarith
  · refine ((lowArc_x (⟨i, (hl i).trans k.isLt⟩ : Fin ps.length) _ _ t).1.2).trans ?_
    have hik : ((i : ℕ) : ℝ) + 1 ≤ (k : ℕ) := by exact_mod_cast hl i
    show ((i : ℕ) : ℝ) ≤ _
    linarith
  · ext ⟨j, c⟩
    refine ⟨?_, fun h => ?_⟩
    · rintro ⟨i, hi⟩
      cases hi
      exact ⟨hl i, rfl⟩
    · obtain ⟨h, rfl⟩ := h
      have hj : (j : ℕ) < (k : ℕ) := h
      exact ⟨⟨j, by simp; omega⟩, rfl⟩

/-- The strands at the ports after the port `k` that pass it at its right. -/
private lemma exists_highRow (k : Fin ps.length) {a b : ℝ} (ha : (k : ℕ) - 1 / 2 ≤ a)
    (hb : b ≤ (k : ℕ) + 1 / 2) :
    ∃ kr : Fin ((ps.drop (k + 1)).map PortBox.highEnd).length → Fin ps.length × Fin 4,
      IsRow (sheetStrand ps) ((ps.drop (k + 1)).map PortBox.highEnd).get kr a b ∧
      (∀ i t, ((k : ℕ) : ℝ) + 1 ≤ (sheetStrand ps (kr i)).x t) ∧
      range kr = {s | k < s.1 ∧ s.2 = 1} := by
  have hl : ∀ i : Fin ((ps.drop (k + 1)).map PortBox.highEnd).length,
      (k : ℕ) + 1 + i < ps.length := fun i => by
    have := i.isLt
    simp at this
    omega
  refine ⟨fun i => (⟨k + 1 + i, hl i⟩, 1), ⟨fun i => ?_, fun i j hij t _ => ?_⟩,
    fun i t => ?_, ?_⟩
  · obtain ⟨h1, h2, h3, -⟩ := highArc_data (⟨k + 1 + i, hl i⟩ : Fin ps.length)
      (ps[(k : ℕ) + 1 + i]'(hl i)).side (ps[(k : ℕ) + 1 + i]'(hl i)).highColour
    have hk : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
    refine ⟨h3.trans ?_, h1.trans_le (by linarith), le_trans ?_ h2.ge⟩
    · simp
      cases (ps[(k : ℕ) + 1 + i]'(hl i)) <;> rfl
    · cases (ps[(k : ℕ) + 1 + i]'(hl i)).side <;> simp <;> linarith
  · have hi : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hij
    obtain ⟨⟨-, h1⟩, -⟩ := highArc_x (⟨k + 1 + i, hl i⟩ : Fin ps.length)
      (ps[(k : ℕ) + 1 + i]'(hl i)).side (ps[(k : ℕ) + 1 + i]'(hl i)).highColour t
    obtain ⟨⟨h2, -⟩, -⟩ := highArc_x (⟨k + 1 + j, hl j⟩ : Fin ps.length)
      (ps[(k : ℕ) + 1 + j]'(hl j)).side (ps[(k : ℕ) + 1 + j]'(hl j)).highColour t
    show (highArc _ _ _).x t < (highArc _ _ _).x t
    simp only [Fin.getElem_fin, unit] at h1 ⊢
    push_cast at h1 h2
    linarith
  · refine le_trans ?_ (highArc_x (⟨k + 1 + i, hl i⟩ : Fin ps.length) _ _ t).1.1
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) (i : ℕ)]
  · ext ⟨j, c⟩
    refine ⟨?_, fun h => ?_⟩
    · rintro ⟨i, hi⟩
      cases hi
      exact ⟨show (k : ℕ) < k + 1 + i by omega, rfl⟩
    · obtain ⟨h, rfl⟩ := h
      have hj : (k : ℕ) < (j : ℕ) := h
      refine ⟨⟨j - (k + 1), by simp; omega⟩, Prod.ext (Fin.ext ?_) rfl⟩
      show (k : ℕ) + 1 + (j - (k + 1)) = j
      omega

/-- The bounds of the heights of the strands of a port. -/
private lemma sheetStrand_heights (j : Fin ps.length) (c : Fin 4) :
    (c ≠ 1 → ((j : ℕ) : ℝ) - 5 / 64 ≤ (sheetStrand ps (j, c)).lo) ∧
      (c ≠ 0 → (sheetStrand ps (j, c)).hi ≤ (j : ℕ) + 5 / 64) := by
  fin_cases c <;> cases h : ps[(j : ℕ)].side <;>
    simp [sheetStrand, h, lowArc, highArc, cutStrand, straight, StepStrand.vertical] <;>
    (repeat' constructor) <;> linarith

/-- The bounds of the heights of the squares of a port. -/
private lemma sheetSquare_heights (high low : CouponLabel κ Coupon) (j : Fin ps.length)
    (c : Fin 3) :
    ((j : ℕ) : ℝ) - 6 / 64 ≤ (sheetSquare ps high low (.inr (j, c))).corner 1 ∧
      (sheetSquare ps high low (.inr (j, c))).corner 1 +
        (sheetSquare ps high low (.inr (j, c))).height ≤ (j : ℕ) + 6 / 64 := by
  fin_cases c <;> cases h : ps[(j : ℕ)].side <;>
    simp [sheetSquare, h, turnSquare, passSquare, endSquare, rectangle] <;>
    (repeat' constructor) <;> linarith

/-- A slab at the port `k` with one of its squares: what is left are the strands and squares of
this port. -/
private lemma isSlice_port (high low : CouponLabel κ Coupon) (k : Fin ps.length)
    {el er s t left : List (TangleEnd κ)} {box : Coupon s t} {a b p q : ℝ}
    (hleft : left = (ps.take k).map PortBox.lowEnd ++ el) (c₀ : Fin 3)
    (ke : Fin el.length → Fin 4) (kf : Fin er.length → Fin 4) (ks : Fin s.length → Fin 4)
    (kt : Fin t.length → Fin 4)
    (hbox : (sheetSquare ps high low (.inr (k, c₀))).label = ⟨s, t, box⟩)
    (hlev : ((k : ℕ) : ℝ) - 1 / 2 ≤ a ∧ b ≤ (k : ℕ) + 1 / 2 ∧ a < b)
    (hwalls : ((k : ℕ) : ℝ) - 1 / 2 ≤ p ∧ q ≤ (k : ℕ) + 1 / 2)
    (hab : a < (sheetSquare ps high low (.inr (k, c₀))).corner 1 ∧
      (sheetSquare ps high low (.inr (k, c₀))).corner 1 +
        (sheetSquare ps high low (.inr (k, c₀))).height < b)
    (he : IsRow (sheetStrand ps) el.get (fun i => (k, ke i)) a b)
    (hf : IsRow (sheetStrand ps) er.get (fun i => (k, kf i)) a b)
    (hep : ∀ i, ∀ y ∈ Icc a b, ((k : ℕ) : ℝ) - 1 / 2 < (sheetStrand ps (k, ke i)).x y ∧
      (sheetStrand ps (k, ke i)).x y < p)
    (hfq : ∀ i, ∀ y ∈ Icc a b, q < (sheetStrand ps (k, kf i)).x y ∧
      (sheetStrand ps (k, kf i)).x y < (k : ℕ) + 1 / 2)
    (hwall : p < (sheetSquare ps high low (.inr (k, c₀))).corner 0 ∧
      (sheetSquare ps high low (.inr (k, c₀))).corner 0 +
        (sheetSquare ps high low (.inr (k, c₀))).width < q)
    (hs : let Q := sheetSquare ps high low (.inr (k, c₀))
      ∀ i, (sheetStrand ps (k, ks i)).tip = s.get i ∧ (sheetStrand ps (k, ks i)).lo ≤ a ∧
        (sheetStrand ps (k, ks i)).hi = Q.corner 1 ∧
        (sheetStrand ps (k, ks i)).w (Q.corner 1) = Q.corner 2 ∧
        ∀ y ∈ Icc a (Q.corner 1), (sheetStrand ps (k, ks i)).x y =
          Q.corner 0 + Q.width * (((i : ℕ) + 1) / (s.length + 1)))
    (ht : let Q := sheetSquare ps high low (.inr (k, c₀))
      ∀ i, (sheetStrand ps (k, kt i)).tip = t.get i ∧ b ≤ (sheetStrand ps (k, kt i)).hi ∧
        (sheetStrand ps (k, kt i)).lo = Q.corner 1 + Q.height ∧
        (sheetStrand ps (k, kt i)).w (Q.corner 1 + Q.height) = Q.corner 2 ∧
        ∀ y ∈ Icc (Q.corner 1 + Q.height) b, (sheetStrand ps (k, kt i)).x y =
          Q.corner 0 + Q.width * (((i : ℕ) + 1) / (t.length + 1)))
    (hall : ∀ c, (sheetStrand ps (k, c)).lo ≤ b → a ≤ (sheetStrand ps (k, c)).hi →
      c ∈ range ke ∨ c ∈ range kf ∨ c ∈ range ks ∨ c ∈ range kt)
    (hQ : ∀ c, c ≠ c₀ → (sheetSquare ps high low (.inr (k, c))).corner 1 +
      (sheetSquare ps high low (.inr (k, c))).height < a ∨
        b < (sheetSquare ps high low (.inr (k, c))).corner 1) :
    IsSlice (stepPicture (sheetStrand ps) (sheetSquare ps high low))
      ⟨left, .coupon box, er ++ (ps.drop (k + 1)).map PortBox.highEnd⟩ a b := by
  subst hleft
  obtain ⟨ha, hb, hab'⟩ := hlev
  obtain ⟨kl, hkl, hxl, hrl⟩ := exists_lowRow ps k ha hb
  obtain ⟨kr, hkr, hxr, hrr⟩ := exists_highRow ps k ha hb
  obtain ⟨Kl, hKl, hRl⟩ := exists_row_append hkl he fun i j y hy => by
    linarith [hxl i y, (hep j y hy).1]
  obtain ⟨Kr, hKr, hRr⟩ := exists_row_append hf hkr fun i j y hy => by
    linarith [hxr j y, (hfq i y hy).2]
  refine isSlice_coupon_places (p := fun _ => p) (q := fun _ => q) continuousOn_const
    continuousOn_const (.inr (k, c₀)) Kl Kr (fun i => (k, ks i)) (fun i => (k, kt i)) hbox hab
    hKl hKr (fun i y hy => ?_) (fun i y hy => ?_) (fun _ _ => hwall) hs ht (fun ⟨j, c⟩ h h' => ?_)
    fun j hj => ?_
  · have := hRl.le (mem_range_self i)
    rcases this with ⟨i', e⟩ | ⟨i', e⟩ <;> rw [← e]
    · linarith [hxl i' y]
    · exact (hep i' y hy).2
  · have := hRr.le (mem_range_self i)
    rcases this with ⟨i', e⟩ | ⟨i', e⟩ <;> rw [← e]
    · exact (hfq i' y hy).1
    · linarith [hxr i' y]
  · rw [hRl, hRr, hrl, hrr]
    obtain ⟨h1, h2⟩ := sheetStrand_heights ps j c
    rcases lt_trichotomy j k with hjk | rfl | hjk
    · refine .inl (.inl ⟨hjk, ?_⟩)
      by_contra hc
      have : ((j : ℕ) : ℝ) + 1 ≤ (k : ℕ) := by exact_mod_cast hjk
      linarith [h2 hc]
    · rcases hall c h h' with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
      exacts [.inl (.inr ⟨i, rfl⟩), .inr (.inl (.inl ⟨i, rfl⟩)), .inr (.inr (.inl ⟨i, rfl⟩)),
        .inr (.inr (.inr ⟨i, rfl⟩))]
    · refine .inr (.inl (.inr ⟨hjk, ?_⟩))
      by_contra hc
      have : ((k : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hjk
      linarith [h1 hc]
  · rcases j with (_ | _) | ⟨j, c⟩
    · left
      simp [sheetSquare, highSquare, rectangle]
      linarith [Nat.cast_nonneg (α := ℝ) (k : ℕ)]
    · right
      simp [sheetSquare, lowSquare, rectangle]
      linarith [port_succ_le k]
    · obtain ⟨h1, h2⟩ := sheetSquare_heights ps high low j c
      rcases lt_trichotomy j k with hjk | rfl | hjk
      · have : ((j : ℕ) : ℝ) + 1 ≤ (k : ℕ) := by exact_mod_cast hjk
        left
        linarith
      · exact hQ c fun hc => hj (by rw [hc])
      · have : ((k : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hjk
        right
        linarith

variable (high low : CouponLabel κ Coupon) (k : Fin ps.length)

/-- The slices of a port at which the edge leaves. -/
private lemma isSlice_outgoing {x y : κ} {turn : Coupon [] [(x, false), (x, true)]}
    {pass : Coupon [(y, false)] [(y, false)]} {band : Coupon [(x, true), (y, false)] []}
    (hp : ps[(k : ℕ)] = .outgoing x y turn pass band) :
    let L := (ps.take k).map PortBox.lowEnd
    let R := (ps.drop (k + 1)).map PortBox.highEnd
    let P := stepPicture (sheetStrand ps) (sheetSquare ps high low)
    IsSlice P ⟨L, .coupon turn, (y, false) :: R⟩ ((k : ℕ) - 1 / 2) ((k : ℕ) - 9 / 128) ∧
      IsSlice P ⟨L ++ [(x, false), (x, true)], .coupon pass, R⟩ ((k : ℕ) - 9 / 128) (k : ℕ) ∧
      IsSlice P ⟨L ++ [(x, false)], .coupon band, R⟩ (k : ℕ) ((k : ℕ) + 1 / 2) := by
  intro L R P
  have hk := port_succ_le k
  have h0 : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
  obtain ⟨hbound, hlow, hlow', hhigh, hhigh'⟩ :
      (∀ t : ℝ, t ≤ (k : ℕ) + 1 / 2 → (k : ℕ) - 10 / 128 ≤ (lowArc k false x).x t ∧
        (lowArc k false x).x t ≤ (k : ℕ) - 3 / 128) ∧
      (∀ t : ℝ, t ≤ (k : ℕ) - 9 / 128 → (lowArc k false x).x t = (k : ℕ) - 3 / 128) ∧
      (∀ t : ℝ, (k : ℕ) - 1 / 64 ≤ t → t ≤ (k : ℕ) + 1 / 2 →
        (lowArc k false x).x t = (k : ℕ) - 10 / 128) ∧
      (∀ t : ℝ, (k : ℕ) - 1 / 2 ≤ t → (k : ℕ) + 2 / 128 ≤ (highArc k false y).x t ∧
        (highArc k false y).x t ≤ (k : ℕ) + 10 / 128) ∧
      ∀ t : ℝ, (k : ℕ) - 9 / 128 ≤ t → (highArc k false y).x t = (k : ℕ) + 2 / 128 := by
    refine ⟨fun t h => ?_, fun t h => ?_, fun t h h' => ?_, fun t h => ?_, fun t h => ?_⟩
    · obtain ⟨⟨h1, -⟩, h3, -⟩ := lowArc_x k false x t
      have := h3 (by linarith)
      simp [unit] at this h1
      constructor <;> linarith
    · rw [(lowArc_x k false x t).2.2.2.2 (by simp; linarith)]; simp [unit]; norm_num
    · rw [(lowArc_x k false x t).2.2.1 (by simp; linarith) (by linarith)]; simp [unit]; norm_num
    · obtain ⟨⟨-, h2⟩, h3, -⟩ := highArc_x k false y t
      have := h3 (by linarith)
      simp [unit] at this h2
      constructor <;> linarith
    · rw [(highArc_x k false y t).2.2.2.2 (by simp; linarith)]; simp [unit]; norm_num
  refine ⟨isSlice_port ps high low k (el := []) (er := [(y, false)]) (p := (k : ℕ) - 6 * unit)
      (q := (k : ℕ) - unit / 2) (List.append_nil L).symm 0 ![] ![1] ![] ![0, 2] ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    isSlice_port ps high low k (el := [(x, false), (x, true)]) (er := []) (p := (k : ℕ))
      (q := (k : ℕ) + 5 * unit) rfl 1 ![0, 2] ![] ![1] ![3] ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_,
    isSlice_port ps high low k (el := [(x, false)]) (er := []) (p := (k : ℕ) - 8 * unit)
      (q := (k : ℕ) + 8 * unit) rfl 2 ![0] ![] ![2, 3] ![] ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  all_goals
    simp [IsRow, Fin.forall_fin_succ, sheetStrand, sheetSquare, hp, PortBox.side, turnSquare,
      passSquare, endSquare, rectangle, cutStrand, straight, StepStrand.vertical, lowArc_data,
      highArc_data, PortBox.lowColour, PortBox.highColour, PortBox.turnLabel, PortBox.passLabel,
      PortBox.bandLabel, unit] <;>
      norm_num
  all_goals repeat' first | refine ⟨?_, ?_⟩ | intro t₁ h₁ h₂ | intro
  all_goals first
    | linarith
    | exact .inl (by linarith)
    | exact .inr (by linarith)
    | linarith [hlow t₁ (by linarith)]
    | linarith [hlow' t₁ (by linarith) (by linarith)]
    | linarith [(hhigh t₁ (by linarith)).1, (hhigh t₁ (by linarith)).2]
    | linarith [hhigh' t₁ (by linarith)]
    | linarith [(hbound t₁ (by linarith)).1, (hbound t₁ (by linarith)).2]

/-- The slices of a port at which the edge arrives. -/
private lemma isSlice_incoming {x y : κ} {band : Coupon [] [(x, true), (y, false)]}
    {pass : Coupon [(x, true)] [(x, true)]} {turn : Coupon [(y, false), (y, true)] []}
    (hp : ps[(k : ℕ)] = .incoming x y band pass turn) :
    let L := (ps.take k).map PortBox.lowEnd
    let R := (ps.drop (k + 1)).map PortBox.highEnd
    let P := stepPicture (sheetStrand ps) (sheetSquare ps high low)
    IsSlice P ⟨L, .coupon band, (y, true) :: R⟩ ((k : ℕ) - 1 / 2) (k : ℕ) ∧
      IsSlice P ⟨L, .coupon pass, (y, false) :: (y, true) :: R⟩ (k : ℕ) ((k : ℕ) + 9 / 128) ∧
      IsSlice P ⟨L ++ [(x, true)], .coupon turn, R⟩ ((k : ℕ) + 9 / 128) ((k : ℕ) + 1 / 2) := by
  intro L R P
  have hk := port_succ_le k
  have h0 : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
  obtain ⟨hbound, hlow, hhigh, hhigh', hhigh''⟩ :
      (∀ t : ℝ, t ≤ (k : ℕ) + 1 / 2 → (k : ℕ) - 10 / 128 ≤ (lowArc k true x).x t ∧
        (lowArc k true x).x t ≤ (k : ℕ) - 2 / 128) ∧
      (∀ t : ℝ, t ≤ (k : ℕ) + 9 / 128 → (lowArc k true x).x t = (k : ℕ) - 2 / 128) ∧
      (∀ t : ℝ, (k : ℕ) - 1 / 2 ≤ t → (k : ℕ) + 3 / 128 ≤ (highArc k true y).x t ∧
        (highArc k true y).x t ≤ (k : ℕ) + 10 / 128) ∧
      (∀ t : ℝ, (k : ℕ) - 1 / 2 ≤ t → t ≤ (k : ℕ) + 1 / 64 →
        (highArc k true y).x t = (k : ℕ) + 10 / 128) ∧
      ∀ t : ℝ, (k : ℕ) + 9 / 128 ≤ t → (highArc k true y).x t = (k : ℕ) + 3 / 128 := by
    refine ⟨fun t h => ?_, fun t h => ?_, fun t h => ?_, fun t h h' => ?_, fun t h => ?_⟩
    · obtain ⟨⟨h1, -⟩, h3, -⟩ := lowArc_x k true x t
      have := h3 (by linarith)
      simp [unit] at this h1
      constructor <;> linarith
    · rw [(lowArc_x k true x t).2.2.2.2 (by simp; linarith)]; simp [unit]; norm_num
    · obtain ⟨⟨-, h2⟩, h3, -⟩ := highArc_x k true y t
      have := h3 (by linarith)
      simp [unit] at this h2
      constructor <;> linarith
    · rw [(highArc_x k true y t).2.2.1 (by linarith) (by simp; linarith)]; simp [unit]; norm_num
    · rw [(highArc_x k true y t).2.2.2.2 (by simp; linarith)]; simp [unit]; norm_num
  refine ⟨isSlice_port ps high low k (el := []) (er := [(y, true)]) (p := (k : ℕ) - 8 * unit)
      (q := (k : ℕ) + 8 * unit) (List.append_nil L).symm 2 ![] ![1] ![] ![2, 3] ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    isSlice_port ps high low k (el := []) (er := [(y, false), (y, true)])
      (p := (k : ℕ) - 5 * unit) (q := (k : ℕ)) (List.append_nil L).symm 1 ![] ![3, 1] ![2] ![0]
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    isSlice_port ps high low k (el := [(x, true)]) (er := []) (p := (k : ℕ))
      (q := (k : ℕ) + 5 * unit) rfl 0 ![0] ![] ![3, 1] ![] ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  all_goals
    simp [IsRow, Fin.forall_fin_succ, sheetStrand, sheetSquare, hp, PortBox.side, turnSquare,
      passSquare, endSquare, rectangle, cutStrand, straight, StepStrand.vertical, lowArc_data,
      highArc_data, PortBox.lowColour, PortBox.highColour, PortBox.turnLabel, PortBox.passLabel,
      PortBox.bandLabel, unit] <;>
      norm_num
  all_goals repeat' first | refine ⟨?_, ?_⟩ | intro t₁ h₁ h₂ | intro
  all_goals first
    | linarith
    | exact .inl (by linarith)
    | linarith [hlow t₁ (by linarith)]
    | linarith [(hbound t₁ (by linarith)).1, (hbound t₁ (by linarith)).2]
    | linarith [(hhigh t₁ (by linarith)).1, (hhigh t₁ (by linarith)).2]
    | linarith [hhigh' t₁ (by linarith) (by linarith)]
    | linarith [hhigh'' t₁ (by linarith)]

section Word

variable (high : Coupon [] (ps.map PortBox.highEnd)) (low : Coupon (ps.map PortBox.lowEnd) [])

/-- A port's low arc shows the low end of the port, its high arc the high end. -/
private lemma tip_sheetStrand (j : Fin ps.length) :
    (sheetStrand ps (j, 0)).tip = ps[(j : ℕ)].lowEnd ∧
      (sheetStrand ps (j, 1)).tip = ps[(j : ℕ)].highEnd := by
  cases h : ps[(j : ℕ)] <;>
    simp [sheetStrand, h, lowArc_data, highArc_data, PortBox.lowColour, PortBox.highColour,
      PortBox.side, PortBox.lowEnd, PortBox.highEnd]

/-- The slab of the square below all ports. -/
private lemma isSlice_below :
    IsSlice (stepPicture (sheetStrand ps) (sheetSquare ps ⟨_, _, high⟩ ⟨_, _, low⟩))
      ⟨[], .coupon high, []⟩ (-4) (-1 / 2) := by
  have hlen : (ps.map PortBox.highEnd).length = ps.length := List.length_map _
  have hu : unit = 1 / 128 := rfl
  refine isSlice_coupon_stepPicture (p := fun _ => -3 / 2) (q := fun _ => ps.length + 1 / 2)
    continuousOn_const continuousOn_const (.inl false) ![] ![] ![]
    (fun i => (i.cast hlen, 1)) rfl ?_ (isRow_nil _ _ _) (isRow_nil _ _ _) (isRow_nil _ _ _)
    ⟨fun i => ?_, fun i j hij t _ => ?_⟩ (fun i => i.elim0) (fun i => ⟨?_, ?_⟩)
    (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i t _ => ?_) (fun t _ => ?_)
    (fun t _ => ?_) (fun ⟨j, c⟩ h h' => ?_) (fun j hj => ?_)
  · simp [sheetSquare, highSquare, rectangle]
    norm_num
  · obtain ⟨h1, h2, -⟩ := highArc_data (i.cast hlen) ps[(i.cast hlen : ℕ)].side
      ps[(i.cast hlen : ℕ)].highColour
    refine ⟨(tip_sheetStrand ps (i.cast hlen)).2.trans (by simp), h1.trans_le ?_,
      le_trans ?_ h2.ge⟩
    · simp [sheetSquare, highSquare, rectangle]
    · cases ps[(i.cast hlen : ℕ)].side <;> simp <;> linarith [Nat.cast_nonneg (α := ℝ) (i : ℕ)]
  · have hi : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hij
    obtain ⟨⟨-, h1⟩, -⟩ := highArc_x (i.cast hlen) ps[(i.cast hlen : ℕ)].side
      ps[(i.cast hlen : ℕ)].highColour t
    obtain ⟨⟨h2, -⟩, -⟩ := highArc_x (j.cast hlen) ps[(j.cast hlen : ℕ)].side
      ps[(j.cast hlen : ℕ)].highColour t
    show (highArc _ _ _).x t < (highArc _ _ _).x t
    simp only [Fin.getElem_fin, Fin.val_cast, hu] at h1 h2 ⊢
    linarith
  · show (highArc _ _ _).lo = _
    rw [(highArc_data _ _ _).1]
    simp [sheetSquare, highSquare, rectangle]
  · refine StepStrand.point_eq_top _ _ (l := ⟨_, _, high⟩) i ?_ ?_
    · show (highArc _ _ _).x _ = _
      rw [(highArc_x _ _ _ _).2.2.2.1 (by simp [sheetSquare, highSquare, rectangle]; norm_num)]
      simp [sheetSquare, highSquare, rectangle]
      field_simp
      ring
    · show (highArc _ _ _).w _ = _
      rw [(highArc_data _ _ _).2.2.2]
      simp [sheetSquare, highSquare, rectangle]
  · obtain ⟨⟨h1, h2⟩, -⟩ := highArc_x (i.cast hlen) ps[(i.cast hlen : ℕ)].side
      ps[(i.cast hlen : ℕ)].highColour t
    have := port_succ_le (i.cast hlen)
    show _ < (highArc _ _ _).x t ∧ (highArc _ _ _).x t < _
    simp only [Fin.getElem_fin, Fin.val_cast, hu] at h1 h2 this ⊢
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (i : ℕ)]
  · simp [sheetSquare, highSquare, rectangle]
    norm_num
  · linarith [Nat.cast_nonneg (α := ℝ) ps.length]
  · refine .inr (.inr (.inr ⟨j.cast hlen.symm, Prod.ext rfl ?_⟩))
    by_contra hc
    linarith [(sheetStrand_heights ps j c).1 (Ne.symm hc), Nat.cast_nonneg (α := ℝ) (j : ℕ)]
  · rcases j with (_ | _) | ⟨j, c⟩
    · exact absurd rfl hj
    · right
      simp [sheetSquare, lowSquare, rectangle]
      linarith [Nat.cast_nonneg (α := ℝ) ps.length]
    · right
      linarith [(sheetSquare_heights ps ⟨_, _, high⟩ ⟨_, _, low⟩ j c).1,
        Nat.cast_nonneg (α := ℝ) (j : ℕ)]

/-- The slab of the square above all ports. -/
private lemma isSlice_above :
    IsSlice (stepPicture (sheetStrand ps) (sheetSquare ps ⟨_, _, high⟩ ⟨_, _, low⟩))
      ⟨[], .coupon low, []⟩ ((ps.length : ℝ) - 1 / 2) (ps.length + 7 / 2) := by
  have hlen : (ps.map PortBox.lowEnd).length = ps.length := List.length_map _
  have hu : unit = 1 / 128 := rfl
  refine isSlice_coupon_stepPicture (p := fun _ => -3 / 2) (q := fun _ => ps.length + 1 / 2)
    continuousOn_const continuousOn_const (.inl true) ![] ![] (fun i => (i.cast hlen, 0)) ![] rfl ?_
    (isRow_nil _ _ _) (isRow_nil _ _ _) ⟨fun i => ?_, fun i j hij t _ => ?_⟩ (isRow_nil _ _ _)
    (fun i => ⟨?_, ?_⟩) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i t _ => ?_)
    (fun i => i.elim0) (fun t _ => ?_) (fun t _ => ?_) (fun ⟨j, c⟩ h h' => ?_) (fun j hj => ?_)
  · simp [sheetSquare, lowSquare, rectangle]
    constructor <;> linarith
  · obtain ⟨h1, h2, -⟩ := lowArc_data (i.cast hlen) ps[(i.cast hlen : ℕ)].side
      ps[(i.cast hlen : ℕ)].lowColour
    have := port_succ_le (i.cast hlen)
    refine ⟨(tip_sheetStrand ps (i.cast hlen)).1.trans (by simp), h1.trans_le ?_,
      le_trans ?_ h2.ge⟩
    · cases ps[(i.cast hlen : ℕ)].side <;> simp at this ⊢ <;> linarith
    · simp [sheetSquare, lowSquare, rectangle]
  · have hi : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hij
    obtain ⟨⟨-, h1⟩, -⟩ := lowArc_x (i.cast hlen) ps[(i.cast hlen : ℕ)].side
      ps[(i.cast hlen : ℕ)].lowColour t
    obtain ⟨⟨h2, -⟩, -⟩ := lowArc_x (j.cast hlen) ps[(j.cast hlen : ℕ)].side
      ps[(j.cast hlen : ℕ)].lowColour t
    show (lowArc _ _ _).x t < (lowArc _ _ _).x t
    simp only [Fin.getElem_fin, Fin.val_cast, hu] at h1 h2 ⊢
    linarith
  · show (lowArc _ _ _).hi = _
    rw [(lowArc_data _ _ _).2.1]
    simp [sheetSquare, lowSquare, rectangle]
  · refine StepStrand.point_eq_bottom _ _ (l := ⟨_, _, low⟩) i ?_ ?_
    · show (lowArc _ _ _).x _ = _
      rw [(lowArc_x _ _ _ _).2.2.2.1 (by simp [sheetSquare, lowSquare, rectangle]; linarith)]
      simp [sheetSquare, lowSquare, rectangle]
      field_simp
      ring
    · show (lowArc _ _ _).w _ = _
      rw [(lowArc_data _ _ _).2.2.2]
      simp [sheetSquare, lowSquare, rectangle]
  · obtain ⟨⟨h1, h2⟩, -⟩ := lowArc_x (i.cast hlen) ps[(i.cast hlen : ℕ)].side
      ps[(i.cast hlen : ℕ)].lowColour t
    have := port_succ_le (i.cast hlen)
    show _ < (lowArc _ _ _).x t ∧ (lowArc _ _ _).x t < _
    simp only [Fin.getElem_fin, Fin.val_cast, hu] at h1 h2 this ⊢
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (i : ℕ)]
  · simp [sheetSquare, lowSquare, rectangle]
    norm_num
  · linarith [Nat.cast_nonneg (α := ℝ) ps.length]
  · refine .inr (.inr (.inl ⟨j.cast hlen.symm, Prod.ext rfl ?_⟩))
    by_contra hc
    linarith [(sheetStrand_heights ps j c).2 (Ne.symm hc), port_succ_le j]
  · rcases j with (_ | _) | ⟨j, c⟩
    · left
      simp [sheetSquare, highSquare, rectangle]
      linarith [Nat.cast_nonneg (α := ℝ) ps.length]
    · exact absurd rfl hj
    · left
      linarith [(sheetSquare_heights ps ⟨_, _, high⟩ ⟨_, _, low⟩ j c).2, port_succ_le j]

/-- The strands and squares of a sheet show the slices of the diagram of its vertex. -/
theorem isWordPicture_vertex :
    IsWordPicture (stepPicture (sheetStrand ps) (sheetSquare ps ⟨_, _, high⟩ ⟨_, _, low⟩))
      (vertexDiagram ps high low).slices [] (-4) (ps.length + 4) := by
  set P := stepPicture (sheetStrand ps) (sheetSquare ps ⟨_, _, high⟩ ⟨_, _, low⟩) with hP
  have key : ∀ m k : ℕ, k + m = ps.length → ∀ s, IsWordPicture P
      (vertexSlices ((ps.take k).map PortBox.lowEnd) (ps.drop k) ++ [⟨[], .coupon low, []⟩]) s
      ((k : ℝ) - 1 / 2) (ps.length + 4) := by
    intro m
    induction m with
    | zero =>
      rintro k rfl s
      rw [List.drop_of_length_le (by omega)]
      refine ⟨(ps.length : ℝ) + 7 / 2, ⟨by linarith, by linarith⟩, ?_, ?_⟩
      · simpa using isSlice_above ps high low
      · refine isWordPicture_nil_stepPicture (s := []) ![] (isRow_nil _ _ _) (fun ⟨j, c⟩ h h' => ?_)
          fun j => ?_
        · have := port_succ_le j
          by_cases hc : c = 0
          · subst hc
            rw [show (sheetStrand ps (j, 0)).hi = ps.length + 2 from (lowArc_data _ _ _).2.1] at h'
            linarith
          · linarith [(sheetStrand_heights ps j c).2 hc]
        · left
          rcases j with (_ | _) | ⟨j, c⟩
          · simp [sheetSquare, highSquare, rectangle]
            linarith [Nat.cast_nonneg (α := ℝ) ps.length]
          · simp [sheetSquare, lowSquare, rectangle]
            norm_num
          · linarith [(sheetSquare_heights ps ⟨_, _, high⟩ ⟨_, _, low⟩ j c).2, port_succ_le j]
    | succ m ih =>
      intro k hkm s
      have hk : k < ps.length := by omega
      have hkR : (k : ℝ) + 1 ≤ ps.length := by exact_mod_cast hk
      have h := ih (k + 1) (by omega)
      rw [List.take_succ_eq_append_getElem hk, List.map_append, List.map_singleton,
        Nat.cast_add, Nat.cast_one, show ((k : ℝ) + 1 - 1 / 2) = k + 1 / 2 by ring] at h
      rw [List.drop_eq_getElem_cons hk, vertexSlices, List.append_assoc]
      cases hp : ps[k] with
      | outgoing x y turn pass band =>
        obtain ⟨h₁, h₂, h₃⟩ := isSlice_outgoing ps ⟨_, _, high⟩ ⟨_, _, low⟩ ⟨k, hk⟩ hp
        rw [hp] at h
        exact ⟨_, ⟨by linarith, by linarith⟩, h₁, _, ⟨by linarith, by linarith⟩, h₂, _,
          ⟨by linarith, by linarith⟩, h₃, h _⟩
      | incoming x y band pass turn =>
        obtain ⟨h₁, h₂, h₃⟩ := isSlice_incoming ps ⟨_, _, high⟩ ⟨_, _, low⟩ ⟨k, hk⟩ hp
        rw [hp] at h
        exact ⟨_, ⟨by linarith, by linarith⟩, h₁, _, ⟨by linarith, by linarith⟩, h₂, _,
          ⟨by linarith, by linarith⟩, h₃, h _⟩
  refine ⟨-1 / 2, ⟨by norm_num, by linarith [Nat.cast_nonneg (α := ℝ) ps.length]⟩,
    isSlice_below ps high low, ?_⟩
  have h := key ps.length 0 (Nat.zero_add _) (Slice.tgt ⟨[], .coupon high, []⟩)
  rwa [Nat.cast_zero, zero_sub, ← neg_div, List.drop_zero] at h

/-- The squares of a sheet lie in its box. -/
private lemma sheetSquare_bounds (high low : CouponLabel κ Coupon)
    (j : Bool ⊕ Fin ps.length × Fin 3) :
    (-2 < (sheetSquare ps high low j).corner 0 ∧ (sheetSquare ps high low j).corner 0 +
        (sheetSquare ps high low j).width < ps.length + 1) ∧
      (-4 ≤ (sheetSquare ps high low j).corner 1 ∧ (sheetSquare ps high low j).corner 1 +
        (sheetSquare ps high low j).height ≤ ps.length + 4) ∧
      (sheetSquare ps high low j).corner 2 = 0 := by
  have hn : (0 : ℝ) ≤ ps.length := Nat.cast_nonneg _
  rcases j with (_ | _) | ⟨j, c⟩
  · simp [sheetSquare, highSquare, rectangle]
    constructor <;> linarith
  · simp [sheetSquare, lowSquare, rectangle]
    constructor <;> linarith
  · have := port_succ_le j
    have hj : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
    fin_cases c <;> cases h : ps[(j : ℕ)].side <;>
      simp [sheetSquare, h, turnSquare, passSquare, endSquare, rectangle, unit] <;>
      (repeat' constructor) <;> linarith

/-- Every strand of a sheet runs inside the levels of its drawing. -/
private lemma sheetStrand_cut (a : Fin ps.length × Fin 4) :
    (sheetStrand ps a).lo < ps.length + 4 ∧ -4 < (sheetStrand ps a).hi := by
  obtain ⟨j, c⟩ := a
  have := port_succ_le j
  have hj : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
  have hd := fun k => (cutStrand_data (κ := κ) ps[(j : ℕ)].side (j : ℕ) (j : ℕ)
    ps[(j : ℕ)].lowColour ps[(j : ℕ)].highColour k).1
  fin_cases c <;> cases h : ps[(j : ℕ)].side <;>
    simp [h] at hd <;>
    simp [sheetStrand, lowArc_data, highArc_data, hd, h] <;> constructor <;> linarith

/-- The strands of a sheet are apart. -/
private lemma sheetStrand_point_ne {a a' : Fin ps.length × Fin 4} (h : a ≠ a') {t : ℝ}
    (ha : t ∈ Icc (sheetStrand ps a).lo (sheetStrand ps a).hi)
    (ha' : t ∈ Icc (sheetStrand ps a').lo (sheetStrand ps a').hi) :
    (sheetStrand ps a).point t ≠ (sheetStrand ps a').point t := by
  intro he
  have hx : (sheetStrand ps a).x t = (sheetStrand ps a').x t :=
    congrArg (fun p : Space => p 0) he
  have hu : unit = 1 / 128 := rfl
  have near : ∀ (j : Fin ps.length) c,
      |(sheetStrand ps (j, c)).x t - (j : ℕ)| ≤ 1 / 8 := fun j c => by
    obtain ⟨⟨h1, h2⟩, -⟩ := lowArc_x j ps[(j : ℕ)].side ps[(j : ℕ)].lowColour t
    obtain ⟨⟨h3, h4⟩, -⟩ := highArc_x j ps[(j : ℕ)].side ps[(j : ℕ)].highColour t
    have hd := fun k => ((cutStrand_data (κ := κ) ps[(j : ℕ)].side (j : ℕ) (j : ℕ)
      ps[(j : ℕ)].lowColour ps[(j : ℕ)].highColour k).2.2 t).1
    rw [abs_le]
    fin_cases c <;> simp [sheetStrand, hd, hu] at h1 h2 h3 h4 ⊢ <;> constructor <;> linarith
  obtain ⟨j, c⟩ := a
  obtain ⟨j', c'⟩ := a'
  obtain rfl := port_eq_of_near (near j c) (hx ▸ near j' c')
  -- at one port
  obtain ⟨hl, hl', -, -⟩ := lowArc_data j ps[(j : ℕ)].side ps[(j : ℕ)].lowColour
  obtain ⟨hh, hh', -, -⟩ := highArc_data j ps[(j : ℕ)].side ps[(j : ℕ)].highColour
  obtain ⟨h2, h5, -⟩ := lowArc_x j ps[(j : ℕ)].side ps[(j : ℕ)].lowColour t
  obtain ⟨h3, h6, -⟩ := highArc_x j ps[(j : ℕ)].side ps[(j : ℕ)].highColour t
  obtain ⟨⟨a0, b0⟩, -, x0⟩ := cutStrand_data (κ := κ) ps[(j : ℕ)].side (j : ℕ) (j : ℕ)
    ps[(j : ℕ)].lowColour ps[(j : ℕ)].highColour 0
  obtain ⟨⟨a1, b1⟩, -, x1⟩ := cutStrand_data (κ := κ) ps[(j : ℕ)].side (j : ℕ) (j : ℕ)
    ps[(j : ℕ)].lowColour ps[(j : ℕ)].highColour 1
  have e0 := (x0 t).1
  have e1 := (x1 t).1
  clear x0 x1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at a0 b0 e0 a1 b1 e1
  have hn := port_succ_le j
  have hj : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
  have key : ∀ c c' : Fin 4, (c : ℕ) < c' → t ∈ Icc (sheetStrand ps (j, c)).lo
      (sheetStrand ps (j, c)).hi → t ∈ Icc (sheetStrand ps (j, c')).lo
      (sheetStrand ps (j, c')).hi → (sheetStrand ps (j, c)).x t ≠ (sheetStrand ps (j, c')).x t := by
    intro c c' hlt ha ha' hx
    fin_cases c <;> fin_cases c' <;> simp [sheetStrand] at hlt ha ha' hx
    · exact lowArc_ne_highArc j _ j _ _ _ ha ha' (by
        ext k
        fin_cases k
        exacts [hx, rfl, ((lowArc_data j _ _).2.2.2 t).trans ((highArc_data j _ _).2.2.2 t).symm])
    · rw [hl, a0, b0] at *
      rw [e0] at hx
      cases hs : ps[(j : ℕ)].side <;> simp [hs, hu] at ha ha' hx h5 h2
      · linarith [h5 (by linarith [ha'.2])]
      · linarith [ha.1, ha'.2]
    · rw [e1] at hx
      simp [hu] at hx h2
      linarith [h2.2]
    · rw [e0] at hx
      simp [hu] at hx h3
      linarith [h3.1]
    · rw [hh', a1, b1] at *
      rw [e1] at hx
      cases hs : ps[(j : ℕ)].side <;> simp [hs, hu] at ha ha' hx h6 h3
      · linarith [ha.2, ha'.1]
      · linarith [h6 (by linarith [ha'.1])]
    · rw [e0, e1] at hx
      simp [hu] at hx
      linarith
  rcases Nat.lt_trichotomy c c' with hlt | heq | hlt
  · exact key c c' hlt ha ha' hx
  · exact h (Prod.ext rfl (Fin.ext heq))
  · exact key c' c hlt ha' ha hx.symm

/-- In the coordinates of the cube that it fills, the sheet of a vertex with cut bands is a drawing
of its diagram. -/
theorem isDrawing_vertex : IsDrawing
    (((stepPicture (sheetStrand ps) (sheetSquare ps ⟨_, _, high⟩ ⟨_, _, low⟩)).map
      (axisAffine ![2 / ((ps.length : ℝ) + 3), 2 / ((ps.length : ℝ) + 8), 1]
        !₂[(1 - (ps.length : ℝ)) / ((ps.length : ℝ) + 3),
          -(ps.length : ℝ) / ((ps.length : ℝ) + 8), 0]) : SpacePicture κ Coupon).restrict
        {z | z 1 ∈ Icc (-1 : ℝ) 1}) (vertexDiagram ps high low) := by
  have hn : (0 : ℝ) ≤ ps.length := Nat.cast_nonneg _
  refine isDrawing_map_axisAffine (a := -4) (b := ps.length + 4)
    (fun i => by fin_cases i <;> simp <;> positivity) _ (by simp; field_simp; ring)
    (by simp; field_simp; ring) ?_ ?_ (isWordPicture_vertex ps high low)
    (isOfArcs_restrict_stepPicture (by linarith) (fun a _ _ => sheetStrand_cut ps a)
      fun a a' h t ha ha' => sheetStrand_point_ne ps h ha ha')
  · intro z hz _
    suffices -2 < z 0 ∧ z 0 < ps.length + 1 ∧ z 2 = 0 by
      obtain ⟨h1, h2, h3⟩ := this
      simp only [Matrix.cons_val, h3, mul_zero, add_zero, abs_zero, zero_lt_one,
        and_true, abs_lt, ← mul_div_right_comm, ← add_div]
      rw [lt_div_iff₀ (by positivity), div_lt_one (by positivity)]
      constructor <;> linarith
    have hu : unit = 1 / 128 := rfl
    rcases (mem_points_stepPicture _ _).1 hz with ⟨⟨j, c⟩, t, -, rfl⟩ | ⟨j, p, rfl⟩
    · have := port_succ_le j
      have hj : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
      simp only [StepStrand.point_apply_zero, StepStrand.point_apply_two]
      have hlow := (lowArc_x j ps[(j : ℕ)].side ps[(j : ℕ)].lowColour t).1
      have hhigh := (highArc_x j ps[(j : ℕ)].side ps[(j : ℕ)].highColour t).1
      have hcut := fun k => (cutStrand_data (κ := κ) ps[(j : ℕ)].side (j : ℕ) (j : ℕ)
        ps[(j : ℕ)].lowColour ps[(j : ℕ)].highColour k).2.2 t
      fin_cases c <;> simp [sheetStrand, hu, hcut, lowArc_data, highArc_data] at hlow hhigh ⊢ <;>
        constructor <;> linarith [hlow.1, hlow.2, hhigh.1, hhigh.2]
    · obtain ⟨⟨h1, h2⟩, -, h3⟩ := FlatSquare.map_mem _ p
      obtain ⟨⟨b1, b2⟩, -, b3⟩ := sheetSquare_bounds ps ⟨_, _, high⟩ ⟨_, _, low⟩ j
      exact ⟨by linarith, by linarith, h3.trans b3⟩
  · rintro _ ⟨j, rfl⟩ p p' -
    obtain ⟨-, ⟨h1, h2⟩, -⟩ := (sheetSquare ps ⟨_, _, high⟩ ⟨_, _, low⟩ j).map_mem p'
    obtain ⟨-, ⟨b1, b2⟩, -⟩ := sheetSquare_bounds ps ⟨_, _, high⟩ ⟨_, _, low⟩ j
    exact ⟨b1.trans h1, h2.trans b2⟩

/-- The empty picture is a drawing of the diagram without slices. -/
theorem isDrawing_empty :
    IsDrawing ((∅, ∅) : SpacePicture κ Coupon) (⟨[], rfl⟩ : SlicedTangle κ Coupon [] []) := by
  refine ⟨fun z hz => ?_, ⟨?_, fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0, ?_, ?_⟩,
    fun i => i.elim0⟩, RibbonPicture.isOfArcs_of_ribbons_eq_empty rfl⟩
  · simp [RibbonPicture.points, RibbonPicture.ribbonSet, RibbonPicture.ribbons,
      RibbonPicture.coupons] at hz
  · simp [RibbonPicture.restrict, RibbonPicture.coupons]
  · simp [RibbonPicture.restrict, RibbonPicture.ribbonSet, RibbonPicture.ribbons]
  · rintro d ⟨hd, -⟩
    exact hd.elim

end Word

end Canon.Skein.ProbeLayout

end
