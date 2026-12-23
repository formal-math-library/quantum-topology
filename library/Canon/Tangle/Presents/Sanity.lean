/-
Tests for `Canon.Tangle.Presents`: codes of the diagrams of the elementary tangles, what a code
determines about the tangle, and codes that are not codes of a given tangle.
-/
import Canon.Tangle.Presents
import Canon.Tangle.KauffmanBracket
import Canon.Tangle.Diagram.Sanity
import Canon.Lemmas.Tangle.MarkedExamples
import Canon.Lemmas.Tangle.ElementaryWords
import Canon.Lemmas.Tangle.TiltedHopf
import Canon.Lemmas.Tangle.LoopReversal
import Canon.Lemmas.Tangle.PresentsPlanar
import Canon.Lemmas.Tangle.PresentsUnique

namespace TangleB

namespace PD

open Set

variable {a b k l : ℕ} {P : PD a b} {o : P.Orientation} {T : TangleB k l}
  {comp : P.Dart → Fin k ⊕ Fin l} {par : P.Dart → ℝ}

/-! ### What a code determines -/

/-- The component of a tangle on which a dart is placed is read by `TangleB.curve`, which is the
family `TangleB.comp` of the arcs and the closed components of the tangle. -/
theorem curve_eq_comp (T : TangleB k l) : T.curve = T.comp :=
  rfl

/-- Only tangles in generic position have codes. -/
theorem Presents.hasGenericProjection (h : P.Presents o T) : T.HasGenericProjection :=
  h.1

/-- The point at which a dart sits, with the velocity of its component there, is a point of the
tangle with its velocity. -/
theorem IsMarking.mem_jets (h : P.IsMarking o T comp par) (d : P.Dart) :
    (T.curve (comp d) (par d), deriv (T.curve (comp d)) (par d)) ∈ T.jets := by
  have ht := h.2.1 d
  generalize comp d = x
  cases x with
  | inl i => exact Or.inl ⟨i, par d, ht, rfl⟩
  | inr j => exact Or.inr ⟨j, par d, rfl⟩

/-- The crossings of a code are as many as the crossings of the diagram of the tangle. -/
theorem Presents.ncard_crossings (h : P.Presents o T) : T.crossings.ncard = P.numCrossings := by
  obtain ⟨-, comp, par, hm⟩ := h
  have hb := hm.2.2.2.2.2.1
  rw [← hb.image_eq, hb.injOn.ncard_image, ncard_univ, Nat.card_fin]

/-- The sign of a crossing is read off the code: the crossing of the diagram of the tangle at
which the crossing `c` of the code sits is positive exactly when the darts `(c, 0)` and `(c, 1)`
are directed alike and the strand through `(c, 0)` is in front, or they are directed differently
and the strand through `(c, 1)` is in front. -/
theorem IsMarking.isPositiveCrossing_iff (hT : T.HasGenericProjection)
    (h : P.IsMarking o T comp par) (c : P.Crossing) :
    T.IsPositiveCrossing (proj (T.curve (comp (Sum.inl (c, 0))) (par (Sum.inl (c, 0))))) ↔
      ((o.out (Sum.inl (c, 0)) == o.out (Sum.inl (c, 1))) != P.oddOver c) = true := by
  have hj₀ := h.mem_jets (Sum.inl (c, 0))
  have hj₁ := h.mem_jets (Sum.inl (c, 1))
  obtain ⟨-, -, hpt, hov, hor, -⟩ := h
  obtain ⟨hne, hproj⟩ := hpt c
  have hov := hov c
  have hor := hor c
  generalize T.curve (comp (Sum.inl (c, 0))) (par (Sum.inl (c, 0))) = p₀ at *
  generalize T.curve (comp (Sum.inl (c, 1))) (par (Sum.inl (c, 1))) = p₁ at *
  generalize deriv (T.curve (comp (Sum.inl (c, 0)))) (par (Sum.inl (c, 0))) = v₀ at *
  generalize deriv (T.curve (comp (Sum.inl (c, 1)))) (par (Sum.inl (c, 1))) = v₁ at *
  have hdet : det2 (proj v₀) (proj v₁) ≠ 0 := hT.2.1 _ hj₀ _ hj₁ hne hproj
  have hanti : det2 (proj v₁) (proj v₀) = -det2 (proj v₀) (proj v₁) := by
    simp only [det2]
    ring
  have hy : p₀.2.1 ≠ p₁.2.1 := by
    intro e
    have h1 : (proj p₀).1 = (proj p₁).1 := congrArg Prod.fst hproj
    have h2 : (proj p₀).2 = (proj p₁).2 := congrArg Prod.snd hproj
    exact hne (Prod.ext h1 (Prod.ext e h2))
  constructor
  · rintro ⟨j, hj, j', hj', hc, hfront, hd⟩
    have hmem : ∀ q ∈ T.jets, proj q.1 = proj p₀ → q = (p₀, v₀) ∨ q = (p₁, v₁) := by
      intro q hq hqp
      rcases hT.2.2 q.1 (fst_mem_carrier_of_mem_jets hq) p₀ (fst_mem_carrier_of_mem_jets hj₀) p₁
        (fst_mem_carrier_of_mem_jets hj₁) hqp hproj with e | e | e
      · exact Or.inl (Prod.ext e (snd_eq_of_mem_jets hq hj₀ e))
      · exact absurd e hne
      · exact Or.inr (Prod.ext e (snd_eq_of_mem_jets hq hj₁ e))
    rcases hmem j hj hc with rfl | rfl <;>
      rcases hmem j' hj' (hfront.1.symm.trans hc) with rfl | rfl
    · exact absurd hfront.2 (lt_irrefl _)
    · have h1 : o.out (Sum.inl (c, 0)) = o.out (Sum.inl (c, 1)) := hor.2 hd
      have h2 : P.oddOver c = false := by
        cases h3 : P.oddOver c
        · rfl
        · exact absurd (hov.1 h3).2 (lt_asymm hfront.2)
      rw [h1, h2]
      simp
    · have h1 : P.oddOver c = true := hov.2 hfront
      have h2 : o.out (Sum.inl (c, 0)) ≠ o.out (Sum.inl (c, 1)) := by
        intro e
        have h3 := hor.1 e
        rw [hanti] at hd
        linarith
      rw [h1]
      simpa using h2
    · exact absurd hfront.2 (lt_irrefl _)
  · intro hcode
    cases hodd : P.oddOver c
    · rw [hodd] at hcode hov
      have h1 : o.out (Sum.inl (c, 0)) = o.out (Sum.inl (c, 1)) := by simpa using hcode
      have hnf : ¬ InFront p₁ p₀ := fun hf => Bool.false_ne_true (hov.2 hf)
      have hlt : p₀.2.1 < p₁.2.1 :=
        lt_of_le_of_ne (not_lt.1 fun hlt => hnf ⟨hproj.symm, hlt⟩) hy
      exact ⟨(p₀, v₀), hj₀, (p₁, v₁), hj₁, rfl, ⟨hproj, hlt⟩, hor.1 h1⟩
    · rw [hodd] at hcode hov
      have h2 : o.out (Sum.inl (c, 0)) ≠ o.out (Sum.inl (c, 1)) := by simpa using hcode
      have h3 : ¬ 0 < det2 (proj v₀) (proj v₁) := fun hpos => h2 (hor.2 hpos)
      refine ⟨(p₁, v₁), hj₁, (p₀, v₀), hj₀, hproj.symm, hov.1 rfl, ?_⟩
      rw [hanti]
      have h4 := lt_of_le_of_ne (not_lt.1 h3) hdet
      linarith

/-- The numbers `y(P)` and `x(P)` that normalise the bracket of an oriented code are read off the
tangle: `y(P)` is the number of positive crossings of its diagram and `x(P)` the number of its
other crossings. -/
theorem Presents.yCount_xCount_eq (h : P.Presents o T) :
    P.yCount o = {x | T.IsPositiveCrossing x}.ncard ∧
      P.xCount o = {x | x ∈ T.crossings ∧ ¬ T.IsPositiveCrossing x}.ncard := by
  obtain ⟨hT, comp, par, hm⟩ := h
  have hb := hm.2.2.2.2.2.1
  generalize hf : (fun c : P.Crossing =>
    proj (T.curve (comp (Sum.inl (c, 0))) (par (Sum.inl (c, 0))))) = f at hb
  have key : ∀ (g : ZMod 4 → Bool) (v t : Bool), (∀ i, g (i + 2) = !g i) →
      ((∀ i, g (if (decide (i = 1 ∨ i = 3) == v) = t then i + 1 else i - 1) = !g i) ↔
        ((g 0 == g 1) != v) = !t) := by decide
  have hsm : ∀ (t : Bool) (c : P.Crossing) (i : ZMod 4),
      o.out (Sum.inl (P.smooth (fun _ => t) (c, i))) =
        (fun j => o.out (Sum.inl (c, j)))
          (if (decide (i = 1 ∨ i = 3) == P.oddOver c) = t then i + 1 else i - 1) := by
    intro t c i
    have e : P.smooth (fun _ => t) (c, i) =
        if (decide (i = 1 ∨ i = 3) == P.oddOver c) = t then (c, i + 1) else (c, i - 1) := rfl
    rw [e]
    by_cases h : (decide (i = 1 ∨ i = 3) == P.oddOver c) = t
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
  have hsign : ∀ c : P.Crossing, T.IsPositiveCrossing (f c) ↔
      ((o.out (Sum.inl (c, 0)) == o.out (Sum.inl (c, 1))) != P.oddOver c) = true := by
    intro c
    rw [← hf]
    exact hm.isPositiveCrossing_iff hT c
  have hpos : ∀ c : P.Crossing, (∀ i : ZMod 4,
      o.out (Sum.inl (P.smooth (fun _ => false) (c, i))) = !o.out (Sum.inl (c, i))) ↔
        T.IsPositiveCrossing (f c) := by
    intro c
    simp only [hsm]
    rw [key (fun j => o.out (Sum.inl (c, j))) (P.oddOver c) false (fun i => o.out_opp (c, i)),
      hsign c]
    simp
  have hneg : ∀ c : P.Crossing, (∀ i : ZMod 4,
      o.out (Sum.inl (P.smooth (fun _ => true) (c, i))) = !o.out (Sum.inl (c, i))) ↔
        ¬ T.IsPositiveCrossing (f c) := by
    intro c
    simp only [hsm]
    rw [key (fun j => o.out (Sum.inl (c, j))) (P.oddOver c) true (fun i => o.out_opp (c, i)),
      hsign c]
    simp
  constructor
  · have e : {x | T.IsPositiveCrossing x} = f '' {c | T.IsPositiveCrossing (f c)} := by
      ext x
      constructor
      · intro hx
        obtain ⟨c, -, rfl⟩ := hb.surjOn hx.mem_crossings
        exact ⟨c, hx, rfl⟩
      · rintro ⟨c, hc, rfl⟩
        exact hc
    rw [e, (hb.injOn.mono (subset_univ _)).ncard_image]
    unfold yCount
    rw [← ncard_coe_finset]
    congr 1
    ext c
    simp [hpos]
  · have e : {x | x ∈ T.crossings ∧ ¬ T.IsPositiveCrossing x} =
        f '' {c | ¬ T.IsPositiveCrossing (f c)} := by
      ext x
      constructor
      · rintro ⟨hx, hn⟩
        obtain ⟨c, -, rfl⟩ := hb.surjOn hx
        exact ⟨c, hn, rfl⟩
      · rintro ⟨c, hc, rfl⟩
        exact ⟨hb.mapsTo (mem_univ c), hc⟩
    rw [e, (hb.injOn.mono (subset_univ _)).ncard_image]
    unfold xCount
    rw [← ncard_coe_finset]
    congr 1
    ext c
    simp [hneg]

/-- The directions of a code at its bottom end points are the signs of the bottom boundary word
of the tangle: an end point at which the strand starts carries the sign `-` (`false`) on the
bottom line.  In particular the code has as many bottom end points as the tangle. -/
theorem Presents.botWord_eq (h : P.Presents o T) :
    T.botWord = List.ofFn fun i : Fin a => !o.out (Sum.inr (Sum.inl i)) := by
  obtain ⟨-, comp, par, hm⟩ := h
  obtain ⟨-, -, -, -, -, -, h7, h8, h9, -⟩ := hm
  choose e he using h7
  have hpt : ∀ i, T.curve (comp (Sum.inr (Sum.inl i))) (par (Sum.inr (Sum.inl i))) =
      T.endPoint (e i) := by
    intro i
    rw [(he i).1, (he i).2.1]
    rfl
  simp only [hpt] at h8 h9
  have hw := T.faceWord_eq_map false (L := List.ofFn e) (by
    intro e'
    rw [List.mem_ofFn]
    constructor
    · rintro ⟨i, rfl⟩
      simpa using (T.not_isTopEnd_iff (e i)).2 (he i).2.2.2
    · intro h0
      have h1 : ¬ T.IsTopEnd e' := by simpa using h0
      obtain ⟨i, hi⟩ := h9 e' ((T.not_isTopEnd_iff e').1 h1)
      exact ⟨i, T.endPoint_injective hi⟩) (by
    rw [List.pairwise_ofFn]
    intro i j hij
    exact h8 hij)
  rw [botWord, hw, List.map_ofFn]
  congr 1
  funext i
  have h1 : ¬ T.IsTopEnd (e i) := (T.not_isTopEnd_iff (e i)).2 (he i).2.2.2
  simp [endSign, h1, (he i).2.2.1]

/-- The directions of a code at its top end points are the signs of the top boundary word of the
tangle: an end point at which the strand starts carries the sign `+` (`true`) on the top line.
In particular the code has as many top end points as the tangle. -/
theorem Presents.topWord_eq (h : P.Presents o T) :
    T.topWord = List.ofFn fun i : Fin b => o.out (Sum.inr (Sum.inr i)) := by
  obtain ⟨-, comp, par, hm⟩ := h
  obtain ⟨-, -, -, -, -, -, -, -, -, h10, h11, h12, -⟩ := hm
  choose e he using h10
  have hpt : ∀ i, T.curve (comp (Sum.inr (Sum.inr i))) (par (Sum.inr (Sum.inr i))) =
      T.endPoint (e i) := by
    intro i
    rw [(he i).1, (he i).2.1]
    rfl
  simp only [hpt] at h11 h12
  have hw := T.faceWord_eq_map true (L := List.ofFn e) (by
    intro e'
    rw [List.mem_ofFn]
    constructor
    · rintro ⟨i, rfl⟩
      have h1 : T.IsTopEnd (e i) := (he i).2.2.2
      simpa using h1
    · intro h0
      have h1 : T.IsTopEnd e' := by simpa using h0
      obtain ⟨i, hi⟩ := h12 e' h1
      exact ⟨i, T.endPoint_injective hi⟩) (by
    rw [List.pairwise_ofFn]
    intro i j hij
    exact h11 hij)
  rw [topWord, hw, List.map_ofFn]
  congr 1
  funext i
  have h1 : T.IsTopEnd (e i) := (he i).2.2.2
  simp [endSign, h1, (he i).2.2.1]

/-! ### Every even tangle in generic position has a code -/

/-- **Every even tangle in generic position has a code.**  An `(m, n)`-tangle in generic position
is presented by an oriented code with `2 n` bottom and `2 m` top end points: the code read off
its diagram satisfies Euler's formula. -/
theorem _root_.TangleB.IsEvenTangle.exists_presents {m n : ℕ} (hT : T.IsEvenTangle m n)
    (hg : T.HasGenericProjection) :
    ∃ (P : PD (2 * n) (2 * m)) (o : P.Orientation), P.Presents o T :=
  exists_presents_of_isEvenTangle T hT hg

/-! ### Codes of the elementary tangles -/

open Example ExampleData in
/-- The darts of the code of one crossing sit on the elementary crossing `X₊` or `X₋`, with its
first strand directed upwards and its second strand directed either way, at the positions
`ExampleData.crossingComp` and `ExampleData.crossingPar`. -/
theorem isMarking_crossing (pos up : Bool) :
    (Example.crossing pos).IsMarking (crossingOrient pos up) (TangleB.crossing pos true up)
      crossingComp (crossingPar up) := by
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hopp : ∀ (ov : Bool) (c : Fin 1) (i : ZMod 4),
      crossingComp (Sum.inl ((Example.crossing ov).opp (c, i))) = crossingComp (Sum.inl (c, i)) := by
    decide
  have hp0 : ∀ c : Fin 1, (TangleB.crossing pos true up).curve (crossingComp (Sum.inl (c, 0)))
      (crossingPar up (Sum.inl (c, 0))) = (1, -crossSign pos / 4, 1 / 2) :=
    fun c => crossing_arc_one_half pos true up
  have hp1 : ∀ c : Fin 1, (TangleB.crossing pos true up).curve (crossingComp (Sum.inl (c, 1)))
      (crossingPar up (Sum.inl (c, 1))) = (1, crossSign pos / 4, 1 / 2) :=
    fun c => crossing_arc_zero_half pos true up
  have hv0 : ∀ c : Fin 1, deriv ((TangleB.crossing pos true up).curve
      (crossingComp (Sum.inl (c, 0)))) (crossingPar up (Sum.inl (c, 0))) =
        if up then (-6, 0, 1) else (6, 0, -1) :=
    fun c => deriv_crossing_arc_one_half pos true up
  have hv1 : ∀ c : Fin 1, deriv ((TangleB.crossing pos true up).curve
      (crossingComp (Sum.inl (c, 1)))) (crossingPar up (Sum.inl (c, 1))) = (6, 0, 1) :=
    fun c => (deriv_crossing_arc_zero_half pos true up).trans (if_pos rfl)
  have hcr : ∀ p : ℝ × ℝ × ℝ, p.2.2 ≠ 1 / 2 → proj p ∉ (TangleB.crossing pos true up).crossings := by
    intro p hp h
    rw [crossings_crossing, mem_singleton_iff] at h
    have h2 : (proj p).2 = ((1, 1 / 2) : ℝ × ℝ).2 := congrArg Prod.snd h
    exact hp h2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨c, i⟩
    exact ⟨hopp pos c i, rfl⟩
  · rintro (⟨c, i⟩ | i | i)
    · exact hm
    · fin_cases i
      · exact ⟨le_rfl, zero_le_one⟩
      · cases up <;> simp [crossingPar]
    · fin_cases i
      · cases up <;> simp [crossingPar]
      · exact ⟨zero_le_one, le_rfl⟩
  · intro c
    rw [hp0, hp1]
    refine ⟨?_, rfl⟩
    intro e
    have e' : -crossSign pos / 4 = crossSign pos / 4 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e
    cases pos <;> norm_num [crossSign] at e'
  · intro c
    rw [hp0, hp1]
    cases pos
    · refine iff_of_false (by simp) fun h => ?_
      have h2 := h.2
      norm_num [crossSign] at h2
    · refine iff_of_true rfl ⟨rfl, ?_⟩
      norm_num [crossSign]
  · intro c
    rw [hv0, hv1]
    cases up <;> simp [crossingOrient, proj, det2]
  · rw [crossings_crossing]
    refine ⟨fun c _ => ?_, fun c _ c' _ _ => Subsingleton.elim c c', fun x hx => ⟨0, mem_univ _, ?_⟩⟩
    · show proj _ ∈ ({(1, 1 / 2)} : Set (ℝ × ℝ))
      rw [hp0]
      rfl
    · show proj _ = x
      rw [hp0]
      exact hx.symm
  · intro i
    fin_cases i
    · exact ⟨(0, false), rfl, rfl, rfl, congrArg (fun p : ℝ × ℝ × ℝ => p.2.2)
        (crossing_arc_zero_bottom pos up)⟩
    · refine ⟨(1, !up), rfl, ?_, ?_, ?_⟩
      · cases up <;> rfl
      · cases up <;> rfl
      · have h := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (crossing_arc_one_bottom pos up)
        cases up <;> exact h
  · intro i j hij
    have hi : i = 0 := by omega
    have hj : j = 1 := by omega
    subst hi hj
    show ((TangleB.crossing pos true up).arc 0 0).1 <
      ((TangleB.crossing pos true up).arc 1 (if up then 0 else 1)).1
    rw [crossing_arc_zero_bottom, crossing_arc_one_bottom]
    norm_num
  · rintro ⟨j, b⟩ h0
    fin_cases j
    · refine ⟨0, ?_⟩
      have h1 : (if b then (1 : ℝ) else 0) = 0 := h0
      cases b
      · rfl
      · norm_num at h1
    · refine ⟨1, ?_⟩
      have h1 : (if up then (if b then (1 : ℝ) else 0) else 1 - (if b then (1 : ℝ) else 0)) = 0 :=
        (crossing_arc_one_height pos up _).symm.trans h0
      cases up <;> cases b <;> first | rfl | (norm_num at h1)
  · intro i
    fin_cases i
    · refine ⟨(1, up), rfl, ?_, ?_, ?_⟩
      · cases up <;> rfl
      · cases up <;> rfl
      · have h := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (crossing_arc_one_top pos up)
        cases up <;> exact h
    · exact ⟨(0, true), rfl, rfl, rfl, congrArg (fun p : ℝ × ℝ × ℝ => p.2.2)
        (crossing_arc_zero_top pos up)⟩
  · intro i j hij
    have hi : i = 0 := by omega
    have hj : j = 1 := by omega
    subst hi hj
    show ((TangleB.crossing pos true up).arc 1 (if up then 1 else 0)).1 <
      ((TangleB.crossing pos true up).arc 0 1).1
    rw [crossing_arc_zero_top, crossing_arc_one_top]
    norm_num
  · rintro ⟨j, b⟩ h0
    fin_cases j
    · refine ⟨1, ?_⟩
      have h1 : (if b then (1 : ℝ) else 0) = 1 := h0
      cases b
      · norm_num at h1
      · rfl
    · refine ⟨0, ?_⟩
      have h1 : (if up then (if b then (1 : ℝ) else 0) else 1 - (if b then (1 : ℝ) else 0)) = 1 :=
        (crossing_arc_one_height pos up _).symm.trans h0
      cases up <;> cases b <;> first | rfl | (norm_num at h1)
  · have key : ∀ d, (crossingOrient pos up).out d = true →
        crossingComp ((Example.crossing pos).edge d) = crossingComp d ∧
          crossingPar up ((Example.crossing pos).edge d) = crossingPar up d + 1 / 2 ∧
          ∀ θ ∈ Ioo (0 : ℝ) (1 / 2), ((TangleB.crossing pos true up).curve (crossingComp d)
            (crossingPar up d + θ)).2.2 ≠ 1 / 2 := by
      rintro (⟨c, i⟩ | i | i) hd
      · fin_cases i
        · have hup : up = false := by simpa [crossingOrient] using hd
          subst hup
          refine ⟨rfl, ?_, fun θ hθ => ?_⟩
          · show (1 : ℝ) = 1 / 2 + 1 / 2
            norm_num
          · show (1 : ℝ) - (1 / 2 + θ) ≠ 1 / 2
            intro h
            linarith [hθ.1]
        · refine ⟨rfl, ?_, fun θ hθ => ?_⟩
          · show (1 : ℝ) = 1 / 2 + 1 / 2
            norm_num
          · show (1 / 2 + θ : ℝ) ≠ 1 / 2
            intro h
            linarith [hθ.1]
        · have hup : up = true := by simpa [crossingOrient] using hd
          subst hup
          refine ⟨rfl, ?_, fun θ hθ => ?_⟩
          · show (1 : ℝ) = 1 / 2 + 1 / 2
            norm_num
          · show (1 / 2 + θ : ℝ) ≠ 1 / 2
            intro h
            linarith [hθ.1]
        · exact absurd hd (by simp [crossingOrient])
      · fin_cases i
        · refine ⟨rfl, ?_, fun θ hθ => ?_⟩
          · show (1 / 2 : ℝ) = 0 + 1 / 2
            norm_num
          · show (0 + θ : ℝ) ≠ 1 / 2
            intro h
            linarith [hθ.2]
        · have hup : up = true := by simpa [crossingOrient] using hd
          subst hup
          refine ⟨rfl, ?_, fun θ hθ => ?_⟩
          · show (1 / 2 : ℝ) = 0 + 1 / 2
            norm_num
          · show (0 + θ : ℝ) ≠ 1 / 2
            intro h
            linarith [hθ.2]
      · fin_cases i
        · have hup : up = false := by simpa [crossingOrient] using hd
          subst hup
          refine ⟨rfl, ?_, fun θ hθ => ?_⟩
          · show (1 / 2 : ℝ) = 0 + 1 / 2
            norm_num
          · show (1 : ℝ) - (0 + θ) ≠ 1 / 2
            intro h
            linarith [hθ.2]
        · exact absurd hd (by simp [crossingOrient])
    intro d hd
    obtain ⟨h1, h2, h3⟩ := key d hd
    refine ⟨1 / 2, by norm_num, h1, ?_, fun θ hθ => hcr _ (h3 θ hθ)⟩
    rw [h2]
    generalize crossingComp d = x
    cases x with
    | inl i => rfl
    | inr j => exact j.elim0
  · show (0 : ℕ) = _
    rw [Nat.card_of_isEmpty]

/-- The elementary crossings `X₊` and `X₋`, with the second strand directed either way, are
presented by the code of one crossing in which the strand from the lower left to the upper right
is in front for `X₊` and behind for `X₋`. -/
theorem presents_crossing (pos up : Bool) :
    (Example.crossing pos).Presents (Example.crossingOrient pos up)
      (TangleB.crossing pos true up) :=
  ⟨hasGenericProjection_crossing_directed pos true up, _, _, isMarking_crossing pos up⟩

open Example ExampleData in
/-- Parallel vertical strands, with any directions, are presented by the code of vertical
strands with the same directions. -/
theorem presents_strands (w : List Bool) :
    (Example.strands w.length).Presents (strandsOrient w) (TangleB.strands w) := by
  have hcr : (TangleB.strands w).crossings = ∅ := crossings_strands w
  have hpar : ∀ s : Bool, (if s then (1 : ℝ) else 0) ∈ Icc (0 : ℝ) 1 ∧
      (if s then (0 : ℝ) else 1) ∈ Icc (0 : ℝ) 1 := by
    intro s
    cases s <;> simp
  refine ⟨hasGenericProjection_strands w, strandsComp w.length, strandsPar w, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun x => x.1.elim0
  · rintro (x | i | i)
    · exact x.1.elim0
    · exact (hpar (w.get i)).1
    · exact (hpar (w.get i)).2
  · exact fun c => c.elim0
  · exact fun c => c.elim0
  · exact fun c => c.elim0
  · rw [hcr]
    exact ⟨fun c _ => c.elim0, fun c _ => c.elim0, fun x hx => absurd hx (notMem_empty x)⟩
  · intro i
    exact ⟨(i, w.get i), rfl, rfl, rfl,
      congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (strands_arc_bottom w i)⟩
  · intro i j hij
    show ((TangleB.strands w).arc i (if w.get i then 1 else 0)).1 <
      ((TangleB.strands w).arc j (if w.get j then 1 else 0)).1
    rw [strands_arc_bottom, strands_arc_bottom]
    have h1 : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := by exact_mod_cast hij
    show (1 / 2 + ((i : ℕ) : ℝ)) < 1 / 2 + ((j : ℕ) : ℝ)
    linarith
  · rintro ⟨i, b⟩ h0
    refine ⟨i, ?_⟩
    have hb : b = w.get i := by
      have h1 : (Curve.strand (1 / 2 + ((i : ℕ) : ℝ)) 1 (w.get i) (if b then 1 else 0)).2.2 = 0 := h0
      generalize w.get i = s at h1
      cases b <;> cases s <;> simp [Curve.strand] at h1 ⊢
    subst hb
    rfl
  · intro i
    have e : (if (!w.get i) = true then (1 : ℝ) else 0) = if w.get i then 0 else 1 := by
      cases w.get i <;> rfl
    refine ⟨(i, !w.get i), rfl, e.symm, (Bool.not_not _).symm, ?_⟩
    show ((TangleB.strands w).arc i (if (!w.get i) = true then 1 else 0)).2.2 = 1
    rw [e, strands_arc_top]
  · intro i j hij
    show ((TangleB.strands w).arc i (if w.get i then 0 else 1)).1 <
      ((TangleB.strands w).arc j (if w.get j then 0 else 1)).1
    rw [strands_arc_top, strands_arc_top]
    have h1 : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := by exact_mod_cast hij
    show (1 / 2 + ((i : ℕ) : ℝ)) < 1 / 2 + ((j : ℕ) : ℝ)
    linarith
  · rintro ⟨i, b⟩ h0
    refine ⟨i, ?_⟩
    have hb : b = !w.get i := by
      have h1 : (Curve.strand (1 / 2 + ((i : ℕ) : ℝ)) 1 (w.get i) (if b then 1 else 0)).2.2 = 1 := h0
      generalize w.get i = s at h1
      cases b <;> cases s <;> simp [Curve.strand] at h1 ⊢
    subst hb
    show (TangleB.strands w).arc i (if w.get i then 0 else 1) =
      (TangleB.strands w).arc i (if (!w.get i) = true then 1 else 0)
    cases w.get i <;> rfl
  · rintro (x | i | i) hd
    · exact x.1.elim0
    · have hw : w.get i = false := by simpa [strandsOrient] using hd
      refine ⟨1, one_pos, rfl, ?_, fun θ _ => by rw [hcr]; exact notMem_empty _⟩
      show (if w.get i then (0 : ℝ) else 1) = (if w.get i then (1 : ℝ) else 0) + 1
      rw [hw]
      norm_num
    · have hw : w.get i = true := hd
      refine ⟨1, one_pos, rfl, ?_, fun θ _ => by rw [hcr]; exact notMem_empty _⟩
      show (if w.get i then (1 : ℝ) else 0) = (if w.get i then (0 : ℝ) else 1) + 1
      rw [hw]
      norm_num
  · show (0 : ℕ) = _
    rw [Nat.card_of_isEmpty]

/-- A round circle in the plane `y = 0` is presented exactly by the codes without crossings and
end points that have one closed component, with either direction: the closed components without
crossings are counted, and their directions are not recorded. -/
theorem presents_circles_iff (n : ℕ) (o : (Example.circles n).Orientation) (w h x z r : ℝ)
    (hr : 0 < r) (hx : r < x) (hxw : x + r < w) (hz : r < z) (hzh : z + r < h) :
    (Example.circles n).Presents o (roundCircle w h x z r hr hx hxw hz hzh) ↔ n = 1 := by
  have hcr := crossings_roundCircle w h x z r hr hx hxw hz hzh
  have hcard : Nat.card {j : Fin 1 // ∀ t,
      proj ((roundCircle w h x z r hr hx hxw hz hzh).circle j t) ∉
        (roundCircle w h x z r hr hx hxw hz hzh).crossings} = 1 := by
    rw [hcr]
    simp
  constructor
  · rintro ⟨-, comp, par, hm⟩
    exact hm.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hcard
  · rintro rfl
    refine ⟨hasGenericProjection_roundCircle w h x z r hr hx hxw hz hzh, fun _ => Sum.inr 0,
      fun _ => 0, ?_⟩
    refine ⟨fun x => x.1.elim0, fun _ => ⟨le_rfl, zero_le_one⟩, fun c => c.elim0,
      fun c => c.elim0, fun c => c.elim0, ?_, fun i => i.elim0, fun i => i.elim0,
      fun e => e.1.elim0, fun i => i.elim0, fun i => i.elim0, fun e => e.1.elim0, ?_, hcard.symm⟩
    · rw [hcr]
      exact ⟨fun c _ => c.elim0, fun c _ => c.elim0, fun x hx => absurd hx (notMem_empty x)⟩
    · rintro (x | i | i)
      · exact x.1.elim0
      · exact i.elim0
      · exact i.elim0

/-! ### Codes that are not codes of a given tangle -/

/-- The code of the crossing with the other strand in front is not a code of the elementary
crossing, whatever its orientation: a code records which strand is in front. -/
theorem not_presents_crossing_switched (pos : Bool)
    (o : (Example.crossing (!pos)).Orientation) :
    ¬ (Example.crossing (!pos)).Presents o (TangleB.crossing pos true true) := by
  rintro ⟨hT, comp, par, hm⟩
  have hsign := hm.isPositiveCrossing_iff hT 0
  have hmem := hm.2.2.2.2.2.1.mapsTo (mem_univ (0 : Fin 1))
  rw [crossings_crossing, mem_singleton_iff] at hmem
  rw [hmem, isPositiveCrossing_crossing] at hsign
  have hb : ∀ i : Fin 2, o.out (Sum.inr (Sum.inl i)) = true := by
    intro i
    obtain ⟨e, -, -, he, hz⟩ := hm.2.2.2.2.2.2.1 i
    have h2 : e.2 = false := by
      obtain ⟨j, b⟩ := e
      cases b
      · rfl
      · exfalso
        have h1 : ((TangleB.crossing pos true true).arc j 1).2.2 = 0 := hz
        fin_cases j
        · rw [Fin.zero_eta, crossing_arc_zero_height] at h1
          norm_num at h1
        · rw [Fin.mk_one, crossing_arc_one_height] at h1
          norm_num at h1
    rw [he, h2]
    rfl
  have h3 : o.out (Sum.inl (0, 3)) = false := by
    have h := o.out_edge (Sum.inr (Sum.inl 0))
    rw [hb 0] at h
    exact h
  have h0 : o.out (Sum.inl (0, 0)) = false := by
    have h := o.out_edge (Sum.inr (Sum.inl 1))
    rw [hb 1] at h
    exact h
  have h1 : o.out (Sum.inl (0, 1)) = true := by
    have h := o.out_opp (0, 3)
    rw [h3] at h
    exact h
  rw [h0, h1] at hsign
  cases pos <;> simp at hsign

/-- The direction of a code matters: the code of the crossing whose second strand is directed
the other way is not a code of the elementary crossing. -/
theorem not_presents_crossing_reversed (pos up : Bool) :
    ¬ (Example.crossing pos).Presents (Example.crossingOrient pos (!up))
      (TangleB.crossing pos true up) := by
  intro h
  have h1 := h.botWord_eq
  rw [(presents_crossing pos up).botWord_eq] at h1
  have h3 := congrFun (List.ofFn_injective h1) 1
  cases up <;> simp [Example.crossingOrient] at h3

/-- A code without crossings is not a code of the elementary crossing: neither the code of two
vertical strands nor the code of two arcs that exchange their places. -/
theorem not_presents_crossing_of_numCrossings (pos up₀ up₁ : Bool) (P : PD 2 2)
    (o : P.Orientation) (hP : P.numCrossings = 0) :
    ¬ P.Presents o (TangleB.crossing pos up₀ up₁) := by
  intro h
  have h1 := h.ncard_crossings
  rw [crossings_crossing, ncard_singleton, hP] at h1
  exact one_ne_zero h1

/-- A tangle whose projection has a triple point, a tangency or a cusp has no code. -/
theorem not_presents_of_not_generic (P : PD a b) (o : P.Orientation) :
    ¬ P.Presents o tripleTangle ∧ ¬ P.Presents o tangentTangle ∧ ¬ P.Presents o cuspTangle :=
  ⟨fun h => not_hasGenericProjection_tripleTangle h.1,
    fun h => not_hasGenericProjection_tangentTangle h.1,
    fun h => not_hasGenericProjection_cuspTangle h.1⟩

/-! ### Codes of one tangle -/

/-- Two codes of one tangle agree in everything that does not depend on the labelling of the
crossings and of their ends: the numbers of crossings and of closed components without
crossings, the numbers `x` and `y` that normalise the bracket, and the directions at the end
points. -/
theorem Presents.eq_of_presents {P' : PD a b} {o' : P'.Orientation} (h : P.Presents o T)
    (h' : P'.Presents o' T) :
    P.numCrossings = P'.numCrossings ∧ P.loops = P'.loops ∧ P.yCount o = P'.yCount o' ∧
      P.xCount o = P'.xCount o' ∧ ∀ p : Fin a ⊕ Fin b, o.out (Sum.inr p) = o'.out (Sum.inr p) := by
  refine ⟨h.ncard_crossings.symm.trans h'.ncard_crossings, ?_,
    h.yCount_xCount_eq.1.trans h'.yCount_xCount_eq.1.symm,
    h.yCount_xCount_eq.2.trans h'.yCount_xCount_eq.2.symm, ?_⟩
  · obtain ⟨-, comp, par, hm⟩ := h
    obtain ⟨-, comp', par', hm'⟩ := h'
    exact hm.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hm'.2.2.2.2.2.2.2.2.2.2.2.2.2.symm
  · have hbot := h.botWord_eq.symm.trans h'.botWord_eq
    have htop := h.topWord_eq.symm.trans h'.topWord_eq
    rintro (i | i)
    · have h1 := congrFun (List.ofFn_injective hbot) i
      simpa using h1
    · exact congrFun (List.ofFn_injective htop) i

/-- **The code of a plane diagram is unique** up to the names of the crossings and of their ends.
Two oriented codes of one tangle are carried to each other by a bijection `e` of the crossings and,
at every crossing `c`, a rotation by `r c` of the labels of its four ends, the end points being
kept: arcs go to arcs, strands in front to strands in front, and directions to directions. -/
theorem Presents.exists_relabelling {P' : PD a b} {o' : P'.Orientation} (h : P.Presents o T)
    (h' : P'.Presents o' T) :
    ∃ (e : P.Crossing ≃ P'.Crossing) (r : P.Crossing → ZMod 4) (φ : P.Dart → P'.Dart),
      (∀ c i, φ (Sum.inl (c, i)) = Sum.inl (e c, i + r c)) ∧ (∀ p, φ (Sum.inr p) = Sum.inr p) ∧
      (∀ d, P'.edge (φ d) = φ (P.edge d)) ∧
      (∀ c i, P'.isOver (e c, i + r c) = P.isOver (c, i)) ∧ ∀ d, o'.out (φ d) = o.out d := by
  obtain ⟨-, e, r, h₁, h₂, h₃⟩ := RawPD.Presents.isoCarrying ((presents_toRaw P o T).2 h)
    ((presents_toRaw P' o' T).2 h')
  exact ⟨e, r, RawPD.dartMap (D := P.toRaw) (D' := P'.toRaw) e r, fun _ _ => rfl, fun _ => rfl, h₁,
    fun c i => h₂ (c, i), h₃⟩

/-- The numbers of end points of a code are the numbers of end points of the tangle on the
bottom and on the top face. -/
theorem Presents.length_botWord_topWord (h : P.Presents o T) :
    T.botWord.length = a ∧ T.topWord.length = b := by
  rw [h.botWord_eq, h.topWord_eq, List.length_ofFn, List.length_ofFn]
  exact ⟨rfl, rfl⟩

/-- Two orientations of one code that both present a tangle give the same normalised bracket:
the bracket depends on the orientation only through the numbers `x` and `y`, which are read off
the tangle.  In particular the direction bits of the loops, which the relation leaves free, do not
enter. -/
theorem Presents.normalizedBracket_eq {o' : P.Orientation} (h : P.Presents o T)
    (h' : P.Presents o' T) : P.normalizedBracket o = P.normalizedBracket o' := by
  unfold normalizedBracket
  rw [h.yCount_xCount_eq.1, h.yCount_xCount_eq.2, h'.yCount_xCount_eq.1, h'.yCount_xCount_eq.2]

/-- The relation between codes and tangles does not involve the direction bits of the loops. -/
theorem presents_iff_of_out_eq {o' : P.Orientation} (h : o.out = o'.out) :
    P.Presents o T ↔ P.Presents o' T := by
  unfold Presents IsMarking
  rw [h]

/-! ### The codes written out, and the arcs of a code -/

/-- The code of the elementary crossing written out.  The diagram of `X₊` or `X₋`, with the first
strand directed upwards and the second directed upwards for `up = true` and downwards otherwise,
has a code with one crossing and no loops in which the ends `0`, `1`, `2`, `3` at the crossing
are joined to the right bottom, the right top, the left top and the left bottom end point, the
strand through the ends `1` and `3` is in front exactly for `X₊`, the first strand leaves the
crossing through the end `1`, and the second through the end `2` or `0`. -/
theorem exists_presents_crossing (pos up : Bool) :
    ∃ (P : PD 2 2) (o : P.Orientation), P.numCrossings = 1 ∧ P.loops = 0 ∧
      (∀ c, P.oddOver c = pos) ∧
      (∀ c, P.edge (Sum.inl (c, 0)) = Sum.inr (Sum.inl 1) ∧
        P.edge (Sum.inl (c, 1)) = Sum.inr (Sum.inr 1) ∧
        P.edge (Sum.inl (c, 2)) = Sum.inr (Sum.inr 0) ∧
        P.edge (Sum.inl (c, 3)) = Sum.inr (Sum.inl 0)) ∧
      (∀ c, o.out (Sum.inl (c, 0)) = !up ∧ o.out (Sum.inl (c, 1)) = true ∧
        o.out (Sum.inl (c, 2)) = up ∧ o.out (Sum.inl (c, 3)) = false) ∧
      P.Presents o (TangleB.crossing pos true up) :=
  ⟨Example.crossing pos, Example.crossingOrient pos up, rfl, rfl, fun _ => rfl,
    fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl, rfl, rfl⟩, presents_crossing pos up⟩

/-- A code records which strand is in front.  In every code of the elementary crossing `X₊` or
`X₋` with both strands directed upwards whose end `0` is joined to the right bottom end point and
whose end `3` to the left bottom end point, the strand through the ends `1` and `3` is in front
exactly for `X₊`. -/
theorem oddOver_eq_of_presents_crossing (pos : Bool) (P : PD 2 2) (o : P.Orientation)
    (h : P.Presents o (TangleB.crossing pos true true))
    (h0 : ∀ c, P.edge (Sum.inl (c, 0)) = Sum.inr (Sum.inl 1))
    (h3 : ∀ c, P.edge (Sum.inl (c, 3)) = Sum.inr (Sum.inl 0)) (c : P.Crossing) :
    P.oddOver c = pos := by
  have hw := h.botWord_eq
  rw [crossing_botWord] at hw
  have hb0 : o.out (Sum.inr (Sum.inl 0)) = true := by
    have := congrArg (fun L : List Bool => L[0]?) hw
    simpa using this.symm
  have hb1 : o.out (Sum.inr (Sum.inl 1)) = true := by
    have := congrArg (fun L : List Bool => L[1]?) hw
    simpa using this.symm
  have e0 := o.out_edge (Sum.inl (c, 0))
  rw [h0, hb1] at e0
  have e3 := o.out_edge (Sum.inl (c, 3))
  rw [h3, hb0] at e3
  have e1 := o.out_opp (c, 1)
  have hopp : P.opp (c, 1) = (c, 3) := rfl
  rw [hopp] at e1
  have o0 : o.out (Sum.inl (c, 0)) = false := by simpa using e0.symm
  have o3 : o.out (Sum.inl (c, 3)) = false := by simpa using e3.symm
  have o1 : o.out (Sum.inl (c, 1)) = true := by
    rw [o3] at e1
    simpa using e1.symm
  obtain ⟨hT, comp, par, hm⟩ := h
  have hsign := hm.isPositiveCrossing_iff hT c
  have hmem := hm.2.2.2.2.2.1.mapsTo (mem_univ c)
  rw [crossings_crossing, mem_singleton_iff] at hmem
  rw [hmem, isPositiveCrossing_crossing, o0, o1] at hsign
  generalize P.oddOver c = x at hsign ⊢
  cases x <;> cases pos <;> simp at hsign ⊢

/-- The code of parallel vertical strands written out.  The diagram of `TangleB.strands w` has a
code without crossings and loops that joins the `i`-th bottom end point to the `i`-th top end
point; the strand starts at its bottom end point when its letter is `false` (it is directed
upwards) and at its top end point when its letter is `true`. -/
theorem exists_presents_strands (w : List Bool) :
    ∃ (P : PD w.length w.length) (o : P.Orientation), P.numCrossings = 0 ∧ P.loops = 0 ∧
      (∀ i, P.edge (Sum.inr (Sum.inl i)) = Sum.inr (Sum.inr i)) ∧
      (∀ i, o.out (Sum.inr (Sum.inl i)) = !w.get i) ∧
      (∀ i, o.out (Sum.inr (Sum.inr i)) = w.get i) ∧ P.Presents o (TangleB.strands w) :=
  ⟨Example.strands w.length, Example.strandsOrient w, rfl, rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, presents_strands w⟩

/-- A code of a tangle has at most as many loops as the tangle has closed components. -/
theorem loops_le_of_presents (h : P.Presents o T) : P.loops ≤ l := by
  obtain ⟨-, comp, par, hm⟩ := h
  rw [hm.2.2.2.2.2.2.2.2.2.2.2.2.2]
  have := Finite.card_subtype_le (fun j : Fin l => ∀ t, proj (T.circle j t) ∉ T.crossings)
  rwa [Nat.card_fin] at this

/-- If the diagram of a tangle has no crossings, every code of the tangle has as many loops as
the tangle has closed components. -/
theorem loops_eq_of_presents (h : P.Presents o T) (hT : T.crossings = ∅) : P.loops = l := by
  obtain ⟨-, comp, par, hm⟩ := h
  rw [hm.2.2.2.2.2.2.2.2.2.2.2.2.2, hT]
  have e : {j : Fin l // ∀ t, proj (T.circle j t) ∉ (∅ : Set (ℝ × ℝ))} ≃ Fin l :=
    Equiv.subtypeUnivEquiv fun j t => notMem_empty _
  rw [Nat.card_congr e, Nat.card_fin]

/-- The code of a round circle written out.  The round circle of radius `1 / 2` about the point
`(1, 0, 1)` of the plane `y = 0` has a code without crossings and end points, with one loop. -/
theorem exists_presents_circle :
    ∃ (T : TangleB 0 1) (P : PD 0 0) (o : P.Orientation),
      (∀ t, T.circle 0 t =
        (1 + 1 / 2 * Real.cos (2 * Real.pi * t), 0, 1 + 1 / 2 * Real.sin (2 * Real.pi * t))) ∧
      P.numCrossings = 0 ∧ P.loops = 1 ∧ P.Presents o T :=
  ⟨roundCircle 2 2 1 1 (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num), Example.circles 1,
    ⟨fun _ => false, fun d => by rcases d with x | x | x <;> [exact x.1.elim0; exact x.elim0;
      exact x.elim0], fun x => x.1.elim0, fun _ => true⟩, fun _ => rfl, rfl, rfl,
    (presents_circles_iff 1 _ 2 2 1 1 (1 / 2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).2 rfl⟩

/-- A code records which end points the arcs of the diagram join.  Every code of parallel
vertical strands, directed in any way, is the code written out above: it has no crossings and no
loops, and it joins the `i`-th bottom end point to the `i`-th top end point. -/
theorem edge_of_presents_strands (w : List Bool) (P : PD w.length w.length) (o : P.Orientation)
    (h : P.Presents o (TangleB.strands w)) :
    P.numCrossings = 0 ∧ P.loops = 0 ∧
      ∀ i, P.edge (Sum.inr (Sum.inl i)) = Sum.inr (Sum.inr i) := by
  have hn : P.numCrossings = 0 := by
    rw [← h.ncard_crossings, crossings_strands, ncard_empty]
  refine ⟨hn, Nat.le_zero.1 (loops_le_of_presents h), ?_⟩
  have hlist : ∀ (z : ℝ) (s : Fin w.length → Bool),
      (∀ i c, ((TangleB.strands w).endPoint (i, c)).2.2 = z ↔ c = s i) →
      ∀ e : Fin w.length → Fin w.length × Bool,
      (∀ i, ((TangleB.strands w).endPoint (e i)).2.2 = z) →
      (StrictMono fun i => ((TangleB.strands w).endPoint (e i)).1) →
      (∀ e', ((TangleB.strands w).endPoint e').2.2 = z →
        ∃ i, (TangleB.strands w).endPoint (e i) = (TangleB.strands w).endPoint e') →
      ∀ i, e i = (i, s i) := by
    intro z s hs e h7 h8 h9 i
    have hx : ∀ e' : Fin w.length × Bool,
        ((TangleB.strands w).endPoint e').1 = 1 / 2 + ((e'.1 : ℕ) : ℝ) := by
      rintro ⟨j, c⟩
      rw [strands_endPoint]
    have hg : StrictMono fun i : Fin w.length => (1 / 2 + ((i : ℕ) : ℝ) : ℝ) := by
      intro i j hij
      have : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := by exact_mod_cast hij
      show (1 / 2 + ((i : ℕ) : ℝ) : ℝ) < 1 / 2 + ((j : ℕ) : ℝ)
      linarith
    have hr : range (fun i => ((TangleB.strands w).endPoint (e i)).1) =
        range fun i : Fin w.length => (1 / 2 + ((i : ℕ) : ℝ) : ℝ) := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨(e i).1, (hx (e i)).symm⟩
      · rintro ⟨j, rfl⟩
        obtain ⟨i, hi⟩ := h9 (j, s j) ((hs j (s j)).2 rfl)
        refine ⟨i, ?_⟩
        show ((TangleB.strands w).endPoint (e i)).1 = _
        rw [hi, hx]
    have hfg := (h8.range_inj hg).1 hr
    have h1 : ((TangleB.strands w).endPoint (e i)).1 = 1 / 2 + ((i : ℕ) : ℝ) := congrFun hfg i
    rw [hx] at h1
    have h2 : (e i).1 = i := by
      apply Fin.ext
      have : (((e i).1 : ℕ) : ℝ) = ((i : ℕ) : ℝ) := by linarith
      exact_mod_cast this
    have h3 := h7 i
    have h4 : e i = ((e i).1, (e i).2) := rfl
    rw [h4, h2] at h3
    rw [h4, h2, (hs i (e i).2).1 h3]
  obtain ⟨-, comp, par, -, -, -, -, -, -, h7, h8, h9, h10, h11, h12, h13, -⟩ := h
  choose e he using h7
  choose e' he' using h10
  have hpt : ∀ i, (TangleB.strands w).curve (comp (Sum.inr (Sum.inl i)))
      (par (Sum.inr (Sum.inl i))) = (TangleB.strands w).endPoint (e i) := by
    intro i
    rw [(he i).1, (he i).2.1]
    rfl
  have hpt' : ∀ i, (TangleB.strands w).curve (comp (Sum.inr (Sum.inr i)))
      (par (Sum.inr (Sum.inr i))) = (TangleB.strands w).endPoint (e' i) := by
    intro i
    rw [(he' i).1, (he' i).2.1]
    rfl
  have hB : ∀ i, e i = (i, w.get i) := by
    refine hlist 0 (fun i => w.get i) ?_ e
      (fun i => (he i).2.2.2) ?_ ?_
    · intro i c
      rw [strands_endPoint]
      show (if c = w.get i then (0 : ℝ) else 1) = 0 ↔ c = w.get i
      by_cases hc : c = w.get i <;> simp [hc]
    · intro i j hij
      have := h8 hij
      simp only [hpt] at this
      exact this
    · intro x hx
      obtain ⟨i, hi⟩ := h9 x hx
      exact ⟨i, by rw [← hpt i, hi]⟩
  have hT : ∀ i, e' i = (i, !w.get i) := by
    refine hlist 1 (fun i => !w.get i) ?_ e'
      (fun i => (he' i).2.2.2) ?_ ?_
    · intro i c
      rw [strands_endPoint]
      show (if c = w.get i then (0 : ℝ) else 1) = 1 ↔ c = !w.get i
      cases c <;> cases w.get i <;> simp
    · intro i j hij
      have := h11 hij
      simp only [hpt'] at this
      exact this
    · intro x hx
      obtain ⟨i, hi⟩ := h12 x hx
      exact ⟨i, by rw [← hpt' i, hi]⟩
  have cB : ∀ i, comp (Sum.inr (Sum.inl i)) = Sum.inl i := fun i => by
    rw [(he i).1, hB i]
  have cT : ∀ i, comp (Sum.inr (Sum.inr i)) = Sum.inl i := fun i => by
    rw [(he' i).1, hT i]
  have oB : ∀ i, o.out (Sum.inr (Sum.inl i)) = !w.get i := fun i => by
    rw [(he i).2.2.1, hB i]
  have oT : ∀ i, o.out (Sum.inr (Sum.inr i)) = w.get i := fun i => by
    rw [(he' i).2.2.1, hT i]
    simp
  have key : ∀ (d : P.Dart) (i : Fin w.length), comp d = Sum.inl i →
      d = Sum.inr (Sum.inl i) ∨ d = Sum.inr (Sum.inr i) := by
    rintro (x | j | j) i hd
    · have hx : (x.1 : ℕ) < P.numCrossings := x.1.2
      omega
    · rw [cB] at hd
      exact Or.inl (by rw [Sum.inl.inj hd])
    · rw [cT] at hd
      exact Or.inr (by rw [Sum.inl.inj hd])
  intro i
  cases hw : w.get i
  · obtain ⟨δ, -, hc, -⟩ := h13 (Sum.inr (Sum.inl i)) (by rw [oB, hw]; rfl)
    rw [cB] at hc
    rcases key _ i hc with h' | h'
    · exact absurd h' (P.edge_ne _)
    · exact h'
  · obtain ⟨δ, -, hc, -⟩ := h13 (Sum.inr (Sum.inr i)) (by rw [oT, hw])
    rw [cT] at hc
    rcases key _ i hc with h' | h'
    · rw [← h', P.edge_edge]
    · exact absurd h' (P.edge_ne _)

/-- A code that joins its two bottom end points, as the code of a cup above a cap does, is not a
code of two parallel vertical strands, whichever way the strands are directed. -/
theorem not_presents_strands_of_edge (s t : Bool) (P : PD 2 2) (o : P.Orientation)
    (hP : P.edge (Sum.inr (Sum.inl 0)) = Sum.inr (Sum.inl 1)) :
    ¬ P.Presents o (TangleB.strands [s, t]) := by
  intro h
  have h1 := (edge_of_presents_strands [s, t] P o h).2.2 0
  rw [hP] at h1
  exact absurd (Sum.inr.inj h1) (by simp)

/-! ### The cap and the cup -/

/-- The code of a cap written out.  The cap of the source, an arch in the plane `y = 0` with both
feet on the bottom face, directed from its left foot to its right foot when `rightward` is true
and from right to left otherwise, has a code without crossings and loops in which one arc joins
the two bottom end points, directed away from the left end point exactly when `rightward` is
true. -/
theorem exists_presents_cap (rightward : Bool) :
    ∃ (P : PD 2 0) (o : P.Orientation), P.numCrossings = 0 ∧ P.loops = 0 ∧
      P.edge (Sum.inr (Sum.inl 0)) = Sum.inr (Sum.inl 1) ∧
      o.out (Sum.inr (Sum.inl 0)) = rightward ∧ P.Presents o (TangleB.cap rightward) := by
  let o : (Example.cap).Orientation :=
    { out := fun d => match d with
        | Sum.inr (Sum.inl 0) => rightward
        | Sum.inr (Sum.inl 1) => !rightward
        | Sum.inl x => x.1.elim0
        | Sum.inr (Sum.inr y) => y.elim0
      out_edge := by revert rightward; decide
      out_opp := fun x => x.1.elim0
      loopDir := fun i => i.elim0 }
  obtain ⟨hg, hcr⟩ := hasGenericProjection_cap rightward
  refine ⟨Example.cap, o, rfl, rfl, rfl, rfl, hg, fun _ => Sum.inl 0, fun d => match d with
    | Sum.inr (Sum.inl 0) => if rightward then 0 else 1
    | Sum.inr (Sum.inl 1) => if rightward then 1 else 0
    | Sum.inl x => x.1.elim0
    | Sum.inr (Sum.inr y) => y.elim0, ?_⟩
  have hend : ∀ b : Bool, (TangleB.cap rightward).arc 0 (if b then 1 else 0) =
      if b = rightward then ((3 / 2 : ℝ), (0 : ℝ), (0 : ℝ)) else (1 / 2, 0, 0) :=
    fun b => cap_endPoint rightward b
  refine ⟨fun x => x.1.elim0, ?_, fun c => c.elim0, fun c => c.elim0, fun c => c.elim0, ?_, ?_,
    ?_, ?_, fun i => i.elim0, fun i => i.elim0, ?_, ?_, ?_⟩
  · rintro (x | i | i)
    · exact x.1.elim0
    · fin_cases i <;> cases rightward <;> simp
    · exact i.elim0
  · rw [hcr]
    exact ⟨fun c _ => c.elim0, fun c _ => c.elim0, fun x hx => absurd hx (notMem_empty x)⟩
  · intro i
    fin_cases i
    · refine ⟨(0, !rightward), rfl, ?_, ?_, ?_⟩
      · cases rightward <;> simp
      · simp [o]
      · rw [cap_endPoint]; cases rightward <;> simp
    · refine ⟨(0, rightward), rfl, ?_, ?_, ?_⟩
      · cases rightward <;> simp
      · simp [o]
      · rw [cap_endPoint]; simp
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij
    show ((TangleB.cap rightward).arc 0 (if rightward then 0 else 1)).1 <
      ((TangleB.cap rightward).arc 0 (if rightward then 1 else 0)).1
    have h0 := hend (!rightward)
    have h1 := hend rightward
    cases rightward <;> simp at h0 h1 ⊢ <;> rw [h0, h1] <;> norm_num
  · rintro ⟨i, b⟩ -
    obtain rfl : i = 0 := Subsingleton.elim _ _
    by_cases hb : b = rightward
    · refine ⟨1, ?_⟩
      subst hb
      rfl
    · refine ⟨0, ?_⟩
      have hb' : b = !rightward := by cases b <;> cases rightward <;> simp at hb ⊢
      subst hb'
      show (TangleB.cap rightward).arc 0 (if rightward then 0 else 1) =
        (TangleB.cap rightward).arc 0 (if (!rightward) = true then 1 else 0)
      cases rightward <;> rfl
  · rintro ⟨i, b⟩ h0
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [cap_endPoint] at h0
    have h1 : (TangleB.cap rightward).height = 1 := rfl
    rw [h1] at h0
    split_ifs at h0 <;> norm_num at h0
  · rintro (x | i | i) hd
    · exact x.1.elim0
    · refine ⟨1, one_pos, rfl, ?_, fun θ _ => by rw [hcr]; exact notMem_empty _⟩
      fin_cases i
      · have hr : rightward = true := hd
        subst hr
        show (1 : ℝ) = 0 + 1
        norm_num
      · have hr : rightward = false := by simpa [o] using hd
        subst hr
        show (1 : ℝ) = 0 + 1
        norm_num
    · exact i.elim0
  · show (0 : ℕ) = _
    rw [Nat.card_of_isEmpty]

/-- The code of a cup written out.  The cup of the source, an arch in the plane `y = 0` with both
end points on the top face, directed from its left end point to its right end point when
`rightward` is true and from right to left otherwise, has a code without crossings and loops in
which one arc joins the two top end points, directed away from the left end point exactly when
`rightward` is true. -/
theorem exists_presents_cup (rightward : Bool) :
    ∃ (P : PD 0 2) (o : P.Orientation), P.numCrossings = 0 ∧ P.loops = 0 ∧
      P.edge (Sum.inr (Sum.inr 0)) = Sum.inr (Sum.inr 1) ∧
      o.out (Sum.inr (Sum.inr 0)) = rightward ∧ P.Presents o (TangleB.cup rightward) := by
  let o : (Example.cup).Orientation :=
    { out := fun d => match d with
        | Sum.inr (Sum.inr 0) => rightward
        | Sum.inr (Sum.inr 1) => !rightward
        | Sum.inl x => x.1.elim0
        | Sum.inr (Sum.inl y) => y.elim0
      out_edge := by revert rightward; decide
      out_opp := fun x => x.1.elim0
      loopDir := fun i => i.elim0 }
  obtain ⟨hg, hcr⟩ := hasGenericProjection_cup rightward
  refine ⟨Example.cup, o, rfl, rfl, rfl, rfl, hg, fun _ => Sum.inl 0, fun d => match d with
    | Sum.inr (Sum.inr 0) => if rightward then 0 else 1
    | Sum.inr (Sum.inr 1) => if rightward then 1 else 0
    | Sum.inl x => x.1.elim0
    | Sum.inr (Sum.inl y) => y.elim0, ?_⟩
  have hend : ∀ b : Bool, (TangleB.cup rightward).arc 0 (if b then 1 else 0) =
      if b = rightward then ((3 / 2 : ℝ), (0 : ℝ), (1 : ℝ)) else (1 / 2, 0, 1) :=
    fun b => cup_endPoint rightward b
  have hh : (TangleB.cup rightward).height = 1 := rfl
  refine ⟨fun x => x.1.elim0, ?_, fun c => c.elim0, fun c => c.elim0, fun c => c.elim0, ?_,
    fun i => i.elim0, fun i => i.elim0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (x | i | i)
    · exact x.1.elim0
    · exact i.elim0
    · fin_cases i <;> cases rightward <;> simp
  · rw [hcr]
    exact ⟨fun c _ => c.elim0, fun c _ => c.elim0, fun x hx => absurd hx (notMem_empty x)⟩
  · rintro ⟨i, b⟩ h0
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [cup_endPoint] at h0
    split_ifs at h0 <;> norm_num at h0
  · intro i
    fin_cases i
    · refine ⟨(0, !rightward), rfl, ?_, ?_, ?_⟩
      · cases rightward <;> simp
      · simp [o]
      · rw [cup_endPoint, hh]; cases rightward <;> simp
    · refine ⟨(0, rightward), rfl, ?_, ?_, ?_⟩
      · cases rightward <;> simp
      · simp [o]
      · rw [cup_endPoint, hh]; simp
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij
    show ((TangleB.cup rightward).arc 0 (if rightward then 0 else 1)).1 <
      ((TangleB.cup rightward).arc 0 (if rightward then 1 else 0)).1
    have h0 := hend (!rightward)
    have h1 := hend rightward
    cases rightward <;> simp at h0 h1 ⊢ <;> rw [h0, h1] <;> norm_num
  · rintro ⟨i, b⟩ -
    obtain rfl : i = 0 := Subsingleton.elim _ _
    by_cases hb : b = rightward
    · refine ⟨1, ?_⟩
      subst hb
      rfl
    · refine ⟨0, ?_⟩
      have hb' : b = !rightward := by cases b <;> cases rightward <;> simp at hb ⊢
      subst hb'
      show (TangleB.cup rightward).arc 0 (if rightward then 0 else 1) =
        (TangleB.cup rightward).arc 0 (if (!rightward) = true then 1 else 0)
      cases rightward <;> rfl
  · rintro (x | i | i) hd
    · exact x.1.elim0
    · exact i.elim0
    · refine ⟨1, one_pos, rfl, ?_, fun θ _ => by rw [hcr]; exact notMem_empty _⟩
      fin_cases i
      · have hr : rightward = true := hd
        subst hr
        show (1 : ℝ) = 0 + 1
        norm_num
      · have hr : rightward = false := by simpa [o] using hd
        subst hr
        show (1 : ℝ) = 0 + 1
        norm_num
  · show (0 : ℕ) = _
    rw [Nat.card_of_isEmpty]

/-- Every code of a cap is the code written out above: no crossings, no loops, one arc joining
the two bottom end points, directed away from the left end point exactly when the cap is directed
from left to right.  So a code tells the two directions of a cap apart. -/
theorem eq_of_presents_cap (rightward : Bool) (P : PD 2 0) (o : P.Orientation)
    (h : P.Presents o (TangleB.cap rightward)) :
    P.numCrossings = 0 ∧ P.loops = 0 ∧
      P.edge (Sum.inr (Sum.inl 0)) = Sum.inr (Sum.inl 1) ∧
      o.out (Sum.inr (Sum.inl 0)) = rightward ∧ o.out (Sum.inr (Sum.inl 1)) = !rightward := by
  have hn : P.numCrossings = 0 := by
    rw [← h.ncard_crossings, (hasGenericProjection_cap rightward).2, ncard_empty]
  have hw := h.botWord_eq
  rw [cap_botWord] at hw
  have h0 : (!rightward) = !o.out (Sum.inr (Sum.inl 0)) := by
    have := congrArg (fun L => L[0]?) hw
    simpa using this
  have h1 : rightward = !o.out (Sum.inr (Sum.inl 1)) := by
    have := congrArg (fun L => L[1]?) hw
    simpa using this
  refine ⟨hn, Nat.le_zero.1 (loops_le_of_presents h), ?_, by simpa using h0.symm, ?_⟩
  · have hne := P.edge_ne (Sum.inr (Sum.inl 0))
    rcases hd : P.edge (Sum.inr (Sum.inl 0)) with x | i | i
    · exact (Fin.cast hn x.1).elim0
    · fin_cases i
      · exact absurd hd hne
      · rfl
    · exact i.elim0
  · rw [h1]; simp

/-! ### Closed components without crossings -/

/-- No dart of a code sits on a closed component without crossings: the darts sit at the
crossings and at the end points of the arcs. -/
theorem IsMarking.comp_ne_inr_of_notMem_crossings (hm : P.IsMarking o T comp par) {j : Fin l}
    (hj : ∀ t, proj (T.circle j t) ∉ T.crossings) (d : P.Dart) : comp d ≠ Sum.inr j := by
  rcases d with ⟨c, i⟩ | i | i
  · have hc := hm.2.2.2.2.2.1.mapsTo (mem_univ c)
    have h0 : comp (Sum.inl (c, 0)) ≠ Sum.inr j := by
      intro e
      simp only [e] at hc
      exact hj _ hc
    have h1 : comp (Sum.inl (c, 1)) ≠ Sum.inr j := by
      intro e
      rw [(hm.2.2.1 c).2] at hc
      simp only [e] at hc
      exact hj _ hc
    have h2 := (hm.1 (c, 0)).1
    have h3 := (hm.1 (c, 1)).1
    fin_cases i
    · exact h0
    · exact h1
    · exact fun e => h0 (h2.symm.trans e)
    · exact fun e => h1 (h3.symm.trans e)
  · obtain ⟨e, he, -⟩ := hm.2.2.2.2.2.2.1 i
    rw [he]
    exact Sum.inl_ne_inr
  · obtain ⟨e, he, -⟩ := hm.2.2.2.2.2.2.2.2.2.1 i
    rw [he]
    exact Sum.inl_ne_inr

/-- **The direction of a closed component without crossings carries no information**, which is
why the direction bits `o.loopDir` of the loops of a code are not compared with the tangle.  Let
`(P, o)` be a code of the diagram of `T`, and let `T'` be `T` with any of its closed components
that pass through no crossing run backwards.  Then `T'` is fixed-end isotopic to `T`: such a
component is moved in front of the tangle, turned over there and moved back.  And `(P, o)` is a
code of the diagram of `T'` as well. -/
theorem exists_presents_loops_reversed (h : P.Presents o T) (r : Fin l → Bool)
    (hr : ∀ j, r j = true → ∀ t, proj (T.circle j t) ∉ T.crossings) :
    ∃ T' : TangleB k l, T'.width = T.width ∧ T'.height = T.height ∧
      (∀ i t, T'.arc i t = T.arc i t) ∧
      (∀ j t, T'.circle j t = T.circle j (if r j then -t else t)) ∧
      T.FixedEndIsotopic T' ∧ P.Presents o T' := by
  obtain ⟨hg, comp, par, hm⟩ := h
  refine ⟨T.reverse (fun _ => false) r, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl,
    fixedEndIsotopic_reverse_loops T r (fun j _ t => hg.1 _ (Or.inr ⟨j, t, rfl⟩)) hr,
    hasGenericProjection_reverse _ r hg, comp, par, ?_⟩
  have hcurve : ∀ d, (T.reverse (fun _ => false) r).curve (comp d) = T.curve (comp d) := by
    intro d
    rcases hc : comp d with i | j
    · rfl
    · have hrj : r j = false := by
        by_contra hne
        exact hm.comp_ne_inr_of_notMem_crossings (hr j (by simpa using hne)) d hc
      funext t
      show T.circle j (negParam (r j) t) = T.circle j t
      rw [hrj]
      rfl
  have hcross := crossings_reverse T (fun _ => false) r
  have hend : ∀ e, (T.reverse (fun _ => false) r).endPoint e = T.endPoint e := fun e => rfl
  have hheight : (T.reverse (fun _ => false) r).height = T.height := rfl
  have hpred : ∀ j, (∀ t, proj ((T.reverse (fun _ => false) r).circle j t) ∉ T.crossings) ↔
      ∀ t, proj (T.circle j t) ∉ T.crossings := fun j =>
    ⟨fun h t => by
      have := h (negParam (r j) t)
      rwa [reverse_circle, negParam_negParam] at this, fun h t => h _⟩
  unfold IsMarking at hm ⊢
  simp only [hcurve, hcross, hend, hheight, hpred]
  exact hm

/-! ### A Hopf link: closed components through crossings -/

section TiltedHopf

open Example

/-- The component of the Hopf link `TangleB.tiltedHopf` on which a dart of the code
`TangleB.PD.Example.hopf` sits: at the upper crossing `0` the strand through the darts `0`, `2` is
the flat circle and the strand through `1`, `3` the tilted circle; at the lower crossing `1` it is
the other way round. -/
def hopfComp : (Fin 2 × ZMod 4) ⊕ (Fin 0 ⊕ Fin 0) → Fin 0 ⊕ Fin 2
  | Sum.inl (0, 0) => Sum.inr 1
  | Sum.inl (0, 1) => Sum.inr 0
  | Sum.inl (0, 2) => Sum.inr 1
  | Sum.inl (0, 3) => Sum.inr 0
  | Sum.inl (1, 0) => Sum.inr 0
  | Sum.inl (1, 1) => Sum.inr 1
  | Sum.inl (1, 2) => Sum.inr 0
  | Sum.inl (1, 3) => Sum.inr 1
  | Sum.inr (Sum.inl x) => x.elim0
  | Sum.inr (Sum.inr y) => y.elim0

/-- The parameter at which a dart of the code `TangleB.PD.Example.hopf` sits on its component of
the Hopf link `TangleB.tiltedHopf`: the tilted circle passes the upper crossing at `1/6` and the
lower one at `5/6`, the flat circle passes them at `1/3` and `2/3`. -/
noncomputable def hopfPar : (Fin 2 × ZMod 4) ⊕ (Fin 0 ⊕ Fin 0) → ℝ
  | Sum.inl (0, 0) => 1 / 3
  | Sum.inl (0, 1) => 1 / 6
  | Sum.inl (0, 2) => 1 / 3
  | Sum.inl (0, 3) => 1 / 6
  | Sum.inl (1, 0) => 5 / 6
  | Sum.inl (1, 1) => 2 / 3
  | Sum.inl (1, 2) => 5 / 6
  | Sum.inl (1, 3) => 2 / 3
  | Sum.inr (Sum.inl x) => x.elim0
  | Sum.inr (Sum.inr y) => y.elim0

/-- The darts of the code `TangleB.PD.Example.hopf`, directed by `TangleB.PD.Example.hopfUp`, sit
on the Hopf link `TangleB.tiltedHopf` at the positions `hopfComp` and `hopfPar`. -/
theorem isMarking_hopf : hopf.IsMarking hopfUp tiltedHopf hopfComp hopfPar := by
  have h6 := cos_sin_int_add_sixth 0
  rw [Int.cast_zero, zero_add] at h6
  have h56 := cos_sin_int_sub_sixth 1
  rw [show ((1 : ℤ) : ℝ) - 1 / 6 = 5 / 6 by norm_num] at h56
  have h3 := cos_sin_int_add_third 0
  rw [Int.cast_zero, zero_add] at h3
  have h23 := cos_sin_int_sub_third 1
  rw [show ((1 : ℤ) : ℝ) - 1 / 3 = 2 / 3 by norm_num] at h23
  have hr3 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  have hU : proj (tiltedCircle (1 / 6)) = proj (Curve.circle (3 / 2) 1 (1 / 2) (1 / 3)) :=
    proj_tiltedCircle_eq_proj_circle_iff.2 ⟨h6.1, h3.1, h6.2.trans h3.2.symm⟩
  have hL : proj (tiltedCircle (5 / 6)) = proj (Curve.circle (3 / 2) 1 (1 / 2) (2 / 3)) :=
    proj_tiltedCircle_eq_proj_circle_iff.2 ⟨h56.1, h23.1, h56.2.trans h23.2.symm⟩
  have hUval : proj (Curve.circle (3 / 2) 1 (1 / 2) (1 / 3)) = (5 / 4, 1 + √3 / 4) := by
    refine Prod.ext ?_ ?_
    · show 3 / 2 + 1 / 2 * Real.cos (2 * Real.pi * (1 / 3)) = 5 / 4
      rw [h3.1]; norm_num
    · show 1 + 1 / 2 * Real.sin (2 * Real.pi * (1 / 3)) = 1 + √3 / 4
      rw [h3.2]; ring
  have hLval : proj (tiltedCircle (5 / 6)) = (5 / 4, 1 - √3 / 4) := by
    refine Prod.ext ?_ ?_
    · show 1 + 1 / 2 * Real.cos (2 * Real.pi * (5 / 6)) = 5 / 4
      rw [h56.1]; norm_num
    · show 1 + 1 / 2 * Real.sin (2 * Real.pi * (5 / 6)) = 1 - √3 / 4
      rw [h56.2]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨c, i⟩
    fin_cases c <;> fin_cases i <;> exact ⟨rfl, rfl⟩
  · rintro (⟨c, i⟩ | i | i)
    · fin_cases c <;> fin_cases i <;>
        first
        | exact (⟨by norm_num, by norm_num⟩ : (1 / 3 : ℝ) ∈ Icc (0 : ℝ) 1)
        | exact (⟨by norm_num, by norm_num⟩ : (1 / 6 : ℝ) ∈ Icc (0 : ℝ) 1)
        | exact (⟨by norm_num, by norm_num⟩ : (5 / 6 : ℝ) ∈ Icc (0 : ℝ) 1)
        | exact (⟨by norm_num, by norm_num⟩ : (2 / 3 : ℝ) ∈ Icc (0 : ℝ) 1)
    · exact i.elim0
    · exact i.elim0
  · intro c
    fin_cases c
    · exact ⟨(tiltedCircle_ne_circle _ _).symm, hU.symm⟩
    · exact ⟨tiltedCircle_ne_circle _ _, hL⟩
  · intro c
    fin_cases c
    · refine iff_of_true rfl ⟨hU, ?_⟩
      show -(1 / 4 * Real.sin (2 * Real.pi * (1 / 6))) < (0 : ℝ)
      rw [h6.2]
      linarith
    · refine iff_of_true rfl ⟨hL.symm, ?_⟩
      show (0 : ℝ) < -(1 / 4 * Real.sin (2 * Real.pi * (5 / 6)))
      rw [h56.2]
      linarith
  · intro c
    have hpi : 0 ≤ Real.pi * Real.pi * √3 := by positivity
    fin_cases c
    · refine iff_of_false (by decide) (not_lt.2 ?_)
      show det2 (proj (deriv (Curve.circle (3 / 2) 1 (1 / 2)) (1 / 3)))
        (proj (deriv tiltedCircle (1 / 6))) ≤ 0
      rw [proj_deriv_circle, proj_deriv_tiltedCircle, h3.1, h3.2, h6.1, h6.2]
      show -(Real.pi * (√3 / 2)) * (Real.pi * (1 / 2)) -
        Real.pi * -(1 / 2) * -(Real.pi * (√3 / 2)) ≤ 0
      nlinarith
    · refine iff_of_false (by decide) (not_lt.2 ?_)
      show det2 (proj (deriv tiltedCircle (5 / 6)))
        (proj (deriv (Curve.circle (3 / 2) 1 (1 / 2)) (2 / 3))) ≤ 0
      rw [proj_deriv_circle, proj_deriv_tiltedCircle, h56.1, h56.2, h23.1, h23.2]
      show -(Real.pi * -(√3 / 2)) * (Real.pi * -(1 / 2)) -
        Real.pi * (1 / 2) * -(Real.pi * -(√3 / 2)) ≤ 0
      nlinarith
  · rw [crossings_tiltedHopf]
    refine ⟨fun c _ => ?_, fun c _ c' _ h => ?_, ?_⟩
    · fin_cases c
      · exact Or.inl hUval
      · exact Or.inr hLval
    · have hne : ((5 / 4, 1 + √3 / 4) : ℝ × ℝ) ≠ (5 / 4, 1 - √3 / 4) := by
        intro e
        have e2 : 1 + √3 / 4 = 1 - √3 / 4 := congrArg Prod.snd e
        linarith
      fin_cases c <;> fin_cases c'
      · rfl
      · exact absurd (hUval.symm.trans (h.trans hLval)) hne
      · exact absurd (hUval.symm.trans (h.symm.trans hLval)) hne
      · rfl
    · rintro x (rfl | rfl)
      · exact ⟨0, mem_univ _, hUval⟩
      · exact ⟨1, mem_univ _, hLval⟩
  · intro i
    exact i.elim0
  · intro i
    exact i.elim0
  · rintro ⟨j, -⟩
    exact j.elim0
  · intro i
    exact i.elim0
  · intro i
    exact i.elim0
  · rintro ⟨j, -⟩
    exact j.elim0
  · rintro (⟨c, i⟩ | i | i) hd
    · fin_cases c <;> fin_cases i
      · exact absurd hd (by decide)
      · refine ⟨2 / 3, by norm_num, rfl, ⟨0, ?_⟩, fun θ hθ => ?_⟩
        · show (5 / 6 : ℝ) - (1 / 6 + 2 / 3) = ((0 : ℤ) : ℝ)
          norm_num
        · show proj (tiltedCircle (1 / 6 + θ)) ∉ tiltedHopf.crossings
          exact proj_tiltedCircle_notMem (Or.inl ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
      · refine ⟨1 / 3, by norm_num, rfl, ⟨0, ?_⟩, fun θ hθ => ?_⟩
        · show (2 / 3 : ℝ) - (1 / 3 + 1 / 3) = ((0 : ℤ) : ℝ)
          norm_num
        · show proj (Curve.circle (3 / 2) 1 (1 / 2) (1 / 3 + θ)) ∉ tiltedHopf.crossings
          exact proj_circle_notMem (Or.inl ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
      · exact absurd hd (by decide)
      · exact absurd hd (by decide)
      · refine ⟨2 / 3, by norm_num, rfl, ⟨-1, ?_⟩, fun θ hθ => ?_⟩
        · show (1 / 3 : ℝ) - (2 / 3 + 2 / 3) = ((-1 : ℤ) : ℝ)
          norm_num
        · show proj (Curve.circle (3 / 2) 1 (1 / 2) (2 / 3 + θ)) ∉ tiltedHopf.crossings
          exact proj_circle_notMem (Or.inr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
      · refine ⟨1 / 3, by norm_num, rfl, ⟨-1, ?_⟩, fun θ hθ => ?_⟩
        · show (1 / 6 : ℝ) - (5 / 6 + 1 / 3) = ((-1 : ℤ) : ℝ)
          norm_num
        · show proj (tiltedCircle (5 / 6 + θ)) ∉ tiltedHopf.crossings
          exact proj_tiltedCircle_notMem (Or.inr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
      · exact absurd hd (by decide)
    · exact i.elim0
    · exact i.elim0
  · show (0 : ℕ) = _
    have : IsEmpty {j : Fin 2 // ∀ t, proj (tiltedHopf.circle j t) ∉ tiltedHopf.crossings} := by
      refine ⟨fun ⟨j, hj⟩ => ?_⟩
      fin_cases j
      · exact hj (1 / 6) (proj_tiltedCircle_mem_of_cos h6.1)
      · exact hj (1 / 3) (proj_circle_mem_of_cos h3.1)
    rw [Nat.card_of_isEmpty]

/-- The Hopf link `TangleB.tiltedHopf` is presented by the code `TangleB.PD.Example.hopf` with the
directions `TangleB.PD.Example.hopfUp`. -/
theorem presents_hopf : hopf.Presents hopfUp tiltedHopf :=
  ⟨hasGenericProjection_tiltedHopf, _, _, isMarking_hopf⟩

/-- A dart of a code of the Hopf link `TangleB.tiltedHopf` that is directed out of its crossing is
not joined to a dart sitting at the same parameter: from a crossing each circle runs to its other
crossing before it comes back. -/
theorem IsMarking.par_edge_ne_of_tiltedHopf {P : PD 0 0} {o : P.Orientation}
    {comp : P.Dart → Fin 0 ⊕ Fin 2} {par : P.Dart → ℝ} (hm : P.IsMarking o tiltedHopf comp par)
    (y : P.Crossing × ZMod 4) (hout : o.out (Sum.inl y) = true) :
    par (P.edge (Sum.inl y)) ≠ par (Sum.inl y) := by
  intro hpar
  obtain ⟨h1, -, h3, -, -, h6, -, -, -, -, -, -, h13, -⟩ := hm
  -- the dart sits over a crossing
  have hcr : proj (tiltedHopf.curve (comp (Sum.inl y)) (par (Sum.inl y))) ∈
      tiltedHopf.crossings := by
    obtain ⟨c, i⟩ := y
    have h0 : proj (tiltedHopf.curve (comp (Sum.inl (c, 0))) (par (Sum.inl (c, 0)))) ∈
        tiltedHopf.crossings := h6.mapsTo (mem_univ c)
    have h1' : proj (tiltedHopf.curve (comp (Sum.inl (c, 1))) (par (Sum.inl (c, 1)))) ∈
        tiltedHopf.crossings := by
      rw [← (h3 c).2]
      exact h0
    fin_cases i
    · exact h0
    · exact h1'
    · have e := h1 (c, 0)
      have e' : P.opp (c, 0) = (c, 2) := by simp [PD.opp]
      rw [e'] at e
      show proj (tiltedHopf.curve (comp (Sum.inl (c, 2))) (par (Sum.inl (c, 2)))) ∈ _
      rw [e.1, e.2]
      exact h0
    · have e := h1 (c, 1)
      have e' : P.opp (c, 1) = (c, 3) := by
        simp only [PD.opp, Prod.mk.injEq, true_and]
        decide
      rw [e'] at e
      show proj (tiltedHopf.curve (comp (Sum.inl (c, 3))) (par (Sum.inl (c, 3)))) ∈ _
      rw [e.1, e.2]
      exact h1'
  obtain ⟨δ, hδ, -, hsame, hno⟩ := h13 (Sum.inl y) hout
  rw [hpar] at hsame
  rcases hc : comp (Sum.inl y) with i | j
  · exact i.elim0
  rw [hc] at hsame hno hcr
  obtain ⟨z, hz⟩ := hsame
  have hδ1 : 1 ≤ δ := by
    have hz' : δ = ((-z : ℤ) : ℝ) := by push_cast; linarith
    have hpos : (0 : ℝ) < ((-z : ℤ) : ℝ) := by rw [← hz']; exact hδ
    have hpos' : (0 : ℤ) < -z := by exact_mod_cast hpos
    have hone : (1 : ℤ) ≤ -z := by omega
    rw [hz']
    exact_mod_cast hone
  fin_cases j
  · have hcr' : proj (tiltedCircle (par (Sum.inl y))) ∈ tiltedHopf.crossings := hcr
    obtain ⟨k, hk | hk⟩ := exists_int_of_cos_eq_half (cos_of_proj_tiltedCircle_mem hcr')
    · refine hno (2 / 3) ⟨by norm_num, by linarith⟩ ?_
      show proj (tiltedCircle (par (Sum.inl y) + 2 / 3)) ∈ tiltedHopf.crossings
      refine proj_tiltedCircle_mem_of_cos ?_
      have e : par (Sum.inl y) + 2 / 3 = ((k + 1 : ℤ) : ℝ) - 1 / 6 := by push_cast; linarith
      rw [e]
      exact (cos_sin_int_sub_sixth _).1
    · refine hno (1 / 3) ⟨by norm_num, by linarith⟩ ?_
      show proj (tiltedCircle (par (Sum.inl y) + 1 / 3)) ∈ tiltedHopf.crossings
      refine proj_tiltedCircle_mem_of_cos ?_
      have e : par (Sum.inl y) + 1 / 3 = (k : ℝ) + 1 / 6 := by linarith
      rw [e]
      exact (cos_sin_int_add_sixth _).1
  · have hcr' : proj (Curve.circle (3 / 2) 1 (1 / 2) (par (Sum.inl y))) ∈ tiltedHopf.crossings :=
      hcr
    obtain ⟨k, hk | hk⟩ := exists_int_of_cos_eq_neg_half (cos_of_proj_circle_mem hcr')
    · refine hno (1 / 3) ⟨by norm_num, by linarith⟩ ?_
      show proj (Curve.circle (3 / 2) 1 (1 / 2) (par (Sum.inl y) + 1 / 3)) ∈ tiltedHopf.crossings
      refine proj_circle_mem_of_cos ?_
      have e : par (Sum.inl y) + 1 / 3 = ((k + 1 : ℤ) : ℝ) - 1 / 3 := by push_cast; linarith
      rw [e]
      exact (cos_sin_int_sub_third _).1
    · refine hno (2 / 3) ⟨by norm_num, by linarith⟩ ?_
      show proj (Curve.circle (3 / 2) 1 (1 / 2) (par (Sum.inl y) + 2 / 3)) ∈ tiltedHopf.crossings
      refine proj_circle_mem_of_cos ?_
      have e : par (Sum.inl y) + 2 / 3 = (k : ℝ) + 1 / 3 := by linarith
      rw [e]
      exact (cos_sin_int_add_third _).1

/-- Every code of the Hopf link `TangleB.tiltedHopf` has two crossings and no loops, and none of
its edges joins a dart to the opposite dart at the same crossing. -/
theorem eq_of_presents_tiltedHopf (P : PD 0 0) (o : P.Orientation)
    (h : P.Presents o tiltedHopf) :
    P.numCrossings = 2 ∧ P.loops = 0 ∧
      ∀ x : P.Crossing × ZMod 4, P.edge (Sum.inl x) ≠ Sum.inl (P.opp x) := by
  obtain ⟨-, comp, par, hm⟩ := h
  have hr3 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  refine ⟨?_, ?_, fun x hx => ?_⟩
  · have hb := hm.2.2.2.2.2.1
    have hn : tiltedHopf.crossings.ncard = P.numCrossings := by
      rw [← hb.image_eq, hb.injOn.ncard_image, ncard_univ, Nat.card_fin]
    rw [← hn, crossings_tiltedHopf]
    refine ncard_pair fun e => ?_
    have e2 : 1 + √3 / 4 = 1 - √3 / 4 := congrArg Prod.snd e
    linarith
  · rw [hm.2.2.2.2.2.2.2.2.2.2.2.2.2]
    have h6 := cos_sin_int_add_sixth 0
    rw [Int.cast_zero, zero_add] at h6
    have h3 := cos_sin_int_add_third 0
    rw [Int.cast_zero, zero_add] at h3
    have : IsEmpty {j : Fin 2 // ∀ t, proj (tiltedHopf.circle j t) ∉ tiltedHopf.crossings} := by
      refine ⟨fun ⟨j, hj⟩ => ?_⟩
      fin_cases j
      · exact hj (1 / 6) (proj_tiltedCircle_mem_of_cos h6.1)
      · exact hj (1 / 3) (proj_circle_mem_of_cos h3.1)
    rw [Nat.card_of_isEmpty]
  · have hopp := hm.1 x
    cases hout : o.out (Sum.inl x)
    · have hout' : o.out (Sum.inl (P.opp x)) = true := by rw [o.out_opp, hout]; rfl
      refine hm.par_edge_ne_of_tiltedHopf (P.opp x) hout' ?_
      rw [← hx, P.edge_edge, hx, hopp.2]
    · refine hm.par_edge_ne_of_tiltedHopf x hout ?_
      rw [hx, hopp.2]

/-- In every code of the Hopf link `TangleB.tiltedHopf` each arc joins the two crossings: from a
crossing each circle runs to the other one, and a curl is no part of the code. -/
theorem fst_edge_ne_of_presents_tiltedHopf (P : PD 0 0) (o : P.Orientation)
    (h : P.Presents o tiltedHopf) (x y : P.Crossing × ZMod 4)
    (hxy : P.edge (Sum.inl x) = Sum.inl y) : y.1 ≠ x.1 := by
  obtain ⟨e, r, φ, h₁, -, h₂, -⟩ := presents_hopf.exists_relabelling h
  have key : ∀ (c : Fin 2) (i : ZMod 4), ∃ (c' : Fin 2) (j : ZMod 4),
      hopf.edge (Sum.inl (c, i)) = Sum.inl (c', j) ∧ c' ≠ c := by decide
  obtain ⟨c, hc⟩ := e.surjective x.1
  obtain ⟨c', j, h₃, h₄⟩ := key c (x.2 - r c)
  have h₅ := h₂ (Sum.inl (c, x.2 - r c))
  rw [h₃, h₁, h₁, sub_add_cancel, hc, Prod.mk.eta, hxy] at h₅
  rw [← hc, congrArg Prod.fst (Sum.inl_injective h₅)]
  exact fun h₆ => h₄ (e.injective h₆)

/-- A Hopf link in generic position and its codes, with the two circles written out: the code
`TangleB.PD.Example.hopf`, directed by `TangleB.PD.Example.hopfUp`, is a code of it, and every code
of it has two crossings and no loops, and none of its edges joins a dart to the opposite dart at
the same crossing. -/
theorem exists_presents_hopf :
    ∃ T : TangleB 0 2,
      (∀ t, T.circle 0 t = (1 + 1 / 2 * Real.cos (2 * Real.pi * t),
        -(1 / 4 * Real.sin (2 * Real.pi * t)), 1 + 1 / 2 * Real.sin (2 * Real.pi * t))) ∧
      (∀ t, T.circle 1 t = (3 / 2 + 1 / 2 * Real.cos (2 * Real.pi * t), 0,
        1 + 1 / 2 * Real.sin (2 * Real.pi * t))) ∧
      hopf.Presents hopfUp T ∧
      ∀ (P : PD 0 0) (o : P.Orientation), P.Presents o T →
        P.numCrossings = 2 ∧ P.loops = 0 ∧
          ∀ x : P.Crossing × ZMod 4, P.edge (Sum.inl x) ≠ Sum.inl (P.opp x) :=
  ⟨tiltedHopf, fun _ => rfl, fun _ => rfl, presents_hopf, eq_of_presents_tiltedHopf⟩

end TiltedHopf

end PD

end TangleB
