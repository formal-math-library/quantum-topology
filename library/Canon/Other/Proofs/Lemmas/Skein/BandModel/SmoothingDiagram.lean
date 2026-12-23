import Canon.Other.Proofs.Lemmas.Skein.BandModel.BendImage
import Canon.Other.Proofs.Lemmas.Skein.BandModel.BendRouting

/-!
# The diagram of a smoothing

A vertically framed link over the two crossing chords outside the square of their crossing and
over the smoothing arcs inside has the skein of the diagram in which the two chords are replaced
by the chords of the smoothing.
-/

noncomputable section

open Set Real Canon.ChordCalculus
open scoped ContDiff Manifold

namespace Canon.Skein.BandModel

variable {F : Type*} {G : BandData F}
  {pre post : List (Port (Fin G.numEdges) × Port (Fin G.numEdges))}
  {a b c d p : Port (Fin G.numEdges)}

open BandData

/-- The place of a chord in a list with two chords in the middle. -/
lemma chordIndex_middle (x y : Port (Fin G.numEdges) × Port (Fin G.numEdges)) :
    G.chordIndex (pre ++ x :: y :: post) p =
      if p ∈ ends pre then G.chordIndex pre p
      else pre.length + if p = x.1 ∨ p = x.2 then 0
        else if p = y.1 ∨ p = y.2 then 1 else G.chordIndex post p + 2 := by
  have hmem : p ∈ ends pre ↔ G.chordIndex pre p < pre.length := by
    rw [chordIndex, List.findIdx_lt_length]
    simp [ends, List.mem_flatMap]
  simp only [chordIndex, hmem, List.findIdx_append, List.findIdx_cons]
  split_ifs <;> simp_all <;> omega

/-- The place of a chord above the middle comes before it. -/
lemma chordIndex_lt_length (h : p ∈ ends pre) : G.chordIndex pre p < pre.length := by
  obtain ⟨e, he, hpe⟩ := List.mem_flatMap.1 h
  exact List.findIdx_lt_length.2 ⟨e, he, by simpa using hpe⟩

/-- Turning the lower chord round changes neither the mates nor the standard layout. -/
lemma rankLayout_flip_lower (pre post : List (Port (Fin G.numEdges) × Port (Fin G.numEdges)))
    (x : Port (Fin G.numEdges) × Port (Fin G.numEdges)) (b d : Port (Fin G.numEdges)) :
    mate (pre ++ x :: (d, b) :: post) = mate (pre ++ x :: (b, d) :: post) ∧
      G.rankLayout (pre ++ x :: (d, b) :: post) = G.rankLayout (pre ++ x :: (b, d) :: post) := by
  have hi : G.chordIndex (pre ++ x :: (d, b) :: post) = G.chordIndex (pre ++ x :: (b, d) :: post) :=
    funext fun p => by simp only [chordIndex_middle, or_comm (a := p = d)]
  refine ⟨mate_congr fun p q => ?_, by simp only [rankLayout, hi]⟩
  simp only [List.mem_append, List.mem_cons, Prod.mk.injEq]
  tauto

/-- The mates of the smoothed diagram. -/
lemma mate_smoothing {disc : Fin G.numEdges × Bool → ℕ}
    (hl : IsState disc (pre ++ (a, c) :: (b, d) :: post))
    (hl' : IsState disc (pre ++ (a, b) :: (c, d) :: post)) :
    (mate (pre ++ (a, b) :: (c, d) :: post) a = b ∧
      mate (pre ++ (a, b) :: (c, d) :: post) b = a ∧
      mate (pre ++ (a, b) :: (c, d) :: post) c = d ∧
      mate (pre ++ (a, b) :: (c, d) :: post) d = c) ∧
    ∀ p ∈ ends (pre ++ post),
      mate (pre ++ (a, b) :: (c, d) :: post) p = mate (pre ++ (a, c) :: (b, d) :: post) p ∧
      mate (pre ++ (a, b) :: (c, d) :: post) p ∈ ends (pre ++ post) ∧ p ∉ [a, c, b, d] := by
  obtain ⟨h₁, h₂⟩ := mate_of_mem hl'.nodup (c := (a, b)) (by simp)
  obtain ⟨h₃, h₄⟩ := mate_of_mem hl'.nodup (c := (c, d)) (by simp)
  refine ⟨⟨h₁, h₂, h₃, h₄⟩, fun p hp => ?_⟩
  obtain ⟨e, he, hpe⟩ := List.mem_flatMap.1 hp
  obtain ⟨i₁, i₂⟩ := mem_ends_of_mem he
  have hm : e ∈ pre ++ (a, b) :: (c, d) :: post ∧ e ∈ pre ++ (a, c) :: (b, d) :: post := by
    simp only [List.mem_append, List.mem_cons] at he ⊢
    tauto
  obtain ⟨m₁, m₂⟩ := mate_of_mem hl'.nodup hm.1
  obtain ⟨n₁, n₂⟩ := mate_of_mem hl.nodup hm.2
  have hn := (ends_middle_perm (pre := pre) (post := post) (x := (a, c)) (y := (b, d))
    (x' := (a, c)) (y' := (b, d)) (List.Perm.refl _)).nodup_iff.1 hl.nodup
  simp only [ends_append, ends_cons, List.nodup_append, List.mem_cons,
    List.nodup_cons] at hn
  refine ⟨?_, ?_, fun h => ?_⟩
  rotate_right
  · simp only [ends_append, List.mem_append] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    grind
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
    rcases hpe with rfl | rfl
  · rw [m₁, n₁]
  · rw [m₂, n₂]
  · rw [m₁]; exact i₂
  · rw [m₂]; exact i₁

/-- In the turning layouts of two diagrams a chord between ports with the same mates is the same
curve. -/
lemma chordCurve_turnLayout_congr {l l' : List (Port (Fin G.numEdges) × Port (Fin G.numEdges))}
    {q : Port (Fin G.numEdges)} (hp : mate l' p = mate l p) (hq : mate l' q = mate l q) :
    G.chordCurve (G.turnLayout l') p q = G.chordCurve (G.turnLayout l) p q := by
  funext τ
  simp only [chordCurve, foot, portHeight, turnLayout, rankLayout, hp, hq]

/-- The smoothing is a diagram on the same ports, with its new chords in one square. -/
lemma smoothing_setup (hl : IsState G.sideDisc (pre ++ (a, c) :: (b, d) :: post))
    (hx : Cross G.sidePos (a, c) (b, d)) :
    IsState G.sideDisc (pre ++ (a, b) :: (c, d) :: post) ∧
      (∀ u ∈ [a, c, b, d], G.sideSquare (side u) = G.sideSquare (side a)) ∧
      [a, c, b, d].Nodup ∧
      ∀ p, p ∈ ends (pre ++ (a, b) :: (c, d) :: post) ↔ p ∈ ends (pre ++ post) ∨ p ∈ [a, c, b, d] :=
          by
  set l := pre ++ (a, c) :: (b, d) :: post with hl_def
  set lB := pre ++ (a, b) :: (c, d) :: post with hlB_def
  have hperm : (ends l).Perm (ends lB) := ends_smoothA pre post a b c d
  have hdisc : G.sideDisc (side a) = G.sideDisc (side c) := hl.disc_eq (a, c) (by simp [l])
  have hdisc' : G.sideDisc (side b) = G.sideDisc (side d) := hl.disc_eq (b, d) (by simp [l])
  have hab := disc_eq_of_cross (fun s t h => G.sideDisc_mono h) hdisc hdisc' hx
  have hlB : IsState G.sideDisc lB := hl.of_ends_perm hperm fun e he => by
    simp only [hlB_def, List.mem_append, List.mem_cons] at he
    rcases he with he | rfl | rfl | he
    · exact hl.disc_eq e (by simp [l, he])
    · exact hab
    · exact hdisc.symm.trans (hab.trans hdisc')
    · exact hl.disc_eq e (by simp [l, he])
  have hsq : ∀ u ∈ [a, c, b, d], G.sideSquare (side u) = G.sideSquare (side a) := by
    intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    apply Fin.ext
    simp only [sideDisc] at hdisc hdisc' hab
    rcases hu with rfl | rfl | rfl | rfl <;> omega
  have hnd : [a, c, b, d].Nodup := by
    refine hl.nodup.sublist ?_
    rw [hl_def, ends_append, ends_cons, ends_cons]
    exact List.sublist_append_of_sublist_right (List.sublist_append_left [a, c, b, d] _)
  have hsplit : ∀ p, p ∈ ends lB ↔ p ∈ ends (pre ++ post) ∨ p ∈ [a, c, b, d] := fun p => by
    simp only [hlB_def, ends_append, ends_cons, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false]
    tauto
  exact ⟨hlB, hsq, hnd, hsplit⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {o : ManifoldOrientation I F} (R : Type*) [CommRing R] (A : Rˣ)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] in
/-- A vertical point is over its point of the surface at its height. -/
lemma proj_verticalPoint (x : F) (z w : ℝ) :
    (verticalPoint I x z w).proj = (x, heightPoint z) := rfl

omit [T2Space F] in
/-- The flattened heights of the crossing diagram fit the smoothing: they have the order of its
levels, and its two new chords are at no height of another chord. -/
lemma smoothing_heights (hG : IsBandGraph o G)
    (hl : IsState G.sideDisc (pre ++ (a, c) :: (b, d) :: post))
    (hx : Cross G.sidePos (a, c) (b, d)) {r : ℝ} (hr₀ : 0 ≤ r) (hr : r < 3 / 4) :
    let lB := pre ++ (a, b) :: (c, d) :: post
    let Λ' := G.turnLayout lB
    let η := G.flatHeight (pre ++ (a, c) :: (b, d) :: post) [a, c, b, d]
      ((G.rankLayout (pre ++ (a, c) :: (b, d) :: post)).level b) r
    (∀ p ∈ ends lB, η (mate lB p) = η p) ∧
    (∀ p ∈ ends lB, ∀ x, 3 / 4 ≤ ‖x‖ → η p x = Λ'.base p.1) ∧
    (∀ p ∈ ends lB, ∀ x, η p x ∈ Ioo (0 : ℝ) 1) ∧
    (∀ p ∈ ends lB, ∀ q ∈ ends lB, [p, mate lB p, q, mate lB q].Nodup →
      G.sideSquare (side p) = G.sideSquare (side q) →
      ∀ σ ∈ Ico (0 : ℝ) 1, ∀ τ ∈ Ico (0 : ℝ) 1,
      G.chordCurve Λ' p (mate lB p) σ = G.chordCurve Λ' q (mate lB q) τ →
      ‖G.chordCurve Λ' p (mate lB p) σ‖ < 3 / 4 →
      G.chordHeight Λ' p (G.chordCurve Λ' p (mate lB p) σ) <
        G.chordHeight Λ' q (G.chordCurve Λ' p (mate lB p) σ) →
      η p (G.chordCurve Λ' p (mate lB p) σ) < η q (G.chordCurve Λ' p (mate lB p) σ)) ∧
    (∀ p ∈ [a, c, b, d], ∀ q ∈ ends (pre ++ post), ∀ x, ‖x‖ < 3 / 4 → η p x ≠ η q x) ∧
    (∀ p ∈ ends lB, ContDiff ℝ ∞ (η p)) ∧ ∀ p ∈ [a, c, b, d], η p = η b := by
  classical
  dsimp only
  set l := pre ++ (a, c) :: (b, d) :: post with hl_def
  set lB := pre ++ (a, b) :: (c, d) :: post with hlB_def
  set Λ' := G.turnLayout lB with hΛ'_def
  set η := G.flatHeight l [a, c, b, d] ((G.rankLayout l).level b) r with hη_def
  obtain ⟨hlB, -, hnd, hsplit⟩ : IsState G.sideDisc lB ∧
      (∀ u ∈ [a, c, b, d], G.sideSquare (side u) = G.sideSquare (side a)) ∧ [a, c, b, d].Nodup ∧
      ∀ p, p ∈ ends lB ↔ p ∈ ends (pre ++ post) ∨ p ∈ [a, c, b, d] := smoothing_setup hl hx
  obtain ⟨⟨mab, mba, mcd, mdc⟩, hrest⟩ :
      (mate lB a = b ∧ mate lB b = a ∧ mate lB c = d ∧ mate lB d = c) ∧
        ∀ p ∈ ends (pre ++ post),
          mate lB p = mate l p ∧ mate lB p ∈ ends (pre ++ post) ∧ p ∉ [a, c, b, d] :=
    mate_smoothing hl hlB
  have hX : ∀ p ∈ [a, c, b, d], mate lB p ∈ [a, c, b, d] := fun p hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> simp [mab, mba, mcd, mdc]
  have hΛ' := hG.isAdmissible_turnLayout hlB
  -- the places of the chords in the two lists
  set i := pre.length
  have hk : ∀ p ∈ ends (pre ++ post), G.chordIndex lB p = G.chordIndex l p ∧
      (G.chordIndex l p < i ∨ i + 2 ≤ G.chordIndex l p) := fun p hp => by
    obtain ⟨-, -, hpX⟩ := hrest p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hpX
    obtain ⟨na, nc, nb, nd⟩ := hpX
    rw [hlB_def, hl_def, chordIndex_middle, chordIndex_middle]
    by_cases h : p ∈ ends pre
    · simp only [if_pos h, true_and]
      exact .inl (chordIndex_lt_length h)
    · simp only [if_neg h, na, nb, nc, nd, or_self, if_false, true_and]
      exact .inr (by omega)
  have hkX : ∀ p ∈ [a, c, b, d], i ≤ G.chordIndex lB p ∧ G.chordIndex lB p ≤ i + 1 := fun p hp => by
    have hpre : p ∉ ends pre := fun h =>
      (hrest p (by simp [h])).2.2 hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rw [hlB_def, chordIndex_middle, if_neg hpre]
    split_ifs with h1 h2 <;> first | omega | (exfalso; simp only [not_or] at h1 h2; tauto)
  have hkb : G.chordIndex l b = i + 1 := by
    have hpre : b ∉ ends pre := fun h => (hrest b (by simp [h])).2.2 (by simp)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    rw [hl_def, chordIndex_middle, if_neg hpre, if_neg (by tauto), if_pos (.inl rfl)]
  -- the levels behind the heights
  set lev : ℕ → ℝ := fun k => 1 / (4 * ((k : ℝ) + 1)) with hlev
  have hlev_lt : ∀ j k : ℕ, lev j < lev k ↔ k < j := fun j k => by
    simp only [hlev]
    rw [one_div_lt_one_div
        (by positivity) (by positivity), mul_lt_mul_iff_of_pos_left (by norm_num),
      add_lt_add_iff_right, Nat.cast_lt]
  have hlev' : ∀ k, 0 < lev k ∧ lev k ≤ 1 / 4 := fun k => ⟨by simp only [hlev]; positivity,
    one_div_le_one_div_of_le (by norm_num) (by nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])⟩
  set L' : Port (Fin G.numEdges) → ℕ := fun p =>
    if p ∈ [a, c, b, d] then i + 1 else G.chordIndex l p with hL'
  have hη : ∀ p x, η p x = 1 / 2 + flatShare r x * lev (L' p) := fun p x => by
    simp only [hη_def, flatHeight, hL', hlev, rankLayout]
    split_ifs <;> simp [hkb]
  have hsh : ∀ {x : Plane}, ‖x‖ < 3 / 4 → 0 < flatShare r x := fun hx' =>
    flatShare_pos hr₀ hr hx'
  have hmate : ∀ p ∈ ends lB, η (mate lB p) = η p := fun p hp => funext fun x => by
    rw [hη, hη]
    rcases (hsplit p).1 hp with hp' | hp'
    · obtain ⟨h₁, h₂, h₃⟩ := hrest p hp'
      simp only [hL', if_neg h₃, if_neg (hrest _ h₂).2.2]
      rw [← (hk p hp').1, ← (hk _ h₂).1]
      obtain ⟨e, he, h | h⟩ := exists_chord hlB.nodup hp <;>
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 he <;>
        obtain ⟨g₁, g₂⟩ := chordIndex_getElem (G := G) hlB.nodup j hj <;>
        rw [h] at g₁ g₂ <;> rw [g₁, g₂]
    · simp only [hL', if_pos hp', if_pos (hX p hp')]
  have hout : ∀ p ∈ ends lB, ∀ x, 3 / 4 ≤ ‖x‖ → η p x = Λ'.base p.1 := fun p _ x hx' => by
    rw [hη, flatShare_of_le hr₀ hr hx', zero_mul, add_zero]
    rfl
  have hmem : ∀ p ∈ ends lB, ∀ x, η p x ∈ Ioo (0 : ℝ) 1 := fun p _ x => by
    obtain ⟨s₀, s₁⟩ := flatShare_mem r x
    obtain ⟨l₀, l₁⟩ := hlev' (L' p)
    rw [hη]
    constructor <;> nlinarith [mul_le_mul s₁ l₁ l₀.le zero_le_one, mul_nonneg s₀ l₀.le]
  have hcross : ¬Cross G.sidePos (a, b) (c, d) :=
    not_crosses_smooth hx (hnd.map (key_injective hG.sidePos_injective))
  have hord : ∀ p ∈ ends lB, ∀ q ∈ ends lB, [p, mate lB p, q, mate lB q].Nodup →
      G.sideSquare (side p) = G.sideSquare (side q) →
      ∀ σ ∈ Ico (0 : ℝ) 1, ∀ τ ∈ Ico (0 : ℝ) 1,
      G.chordCurve Λ' p (mate lB p) σ = G.chordCurve Λ' q (mate lB q) τ →
      ‖G.chordCurve Λ' p (mate lB p) σ‖ < 3 / 4 →
      G.chordHeight Λ' p (G.chordCurve Λ' p (mate lB p) σ) <
        G.chordHeight Λ' q (G.chordCurve Λ' p (mate lB p) σ) →
      η p (G.chordCurve Λ' p (mate lB p) σ) < η q (G.chordCurve Λ' p (mate lB p) σ) := by
    intro p hp q hq hnd' hv σ hσ τ hτ he hlt hh
    have hlev_ne : G.chordIndex lB q < G.chordIndex lB p := by
      rw [← hlev_lt]
      refine lt_of_mul_lt_mul_left ?_ (levelShare_pos hlt).le
      simpa [chordHeight, hΛ'_def, turnLayout, rankLayout, hlev] using hh
    rw [hη, hη]
    refine add_lt_add_right (mul_lt_mul_of_pos_left ((hlev_lt _ _).2 ?_) (hsh hlt)) _
    rcases (hsplit p).1 hp with hp' | hp' <;> rcases (hsplit q).1 hq with hq' | hq'
    · simp only [hL', if_neg (hrest p hp').2.2, if_neg (hrest q hq').2.2]
      rw [← (hk p hp').1, ← (hk q hq').1]; exact hlev_ne
    · simp only [hL', if_neg (hrest p hp').2.2, if_pos hq']
      have := hk p hp'
      have := hkX q hq'
      omega
    · simp only [hL', if_pos hp', if_neg (hrest q hq').2.2]
      have := hk q hq'
      have := hkX p hp'
      omega
    · exfalso
      have hc := hΛ'.cross_of_straight_meet hlB hG hp hq hnd' hv hσ hτ he hlt
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd'
      have hcd : ¬Cross G.sidePos (c, d) (a, b) := fun h => hcross ((crosses_comm (by
        refine List.Nodup.map (key_injective hG.sidePos_injective) (l := [a, b, c, d]) ?_
        exact ((List.Perm.swap b c [d]).cons a).nodup_iff.1 hnd)).2 h)
      have hall : ∀ e ∈ [(a, b), (b, a)], ∀ f ∈ [(c, d), (d, c)],
          ¬Cross G.sidePos e f ∧ ¬Cross G.sidePos f e := by
        intro e he f hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he hf
        rcases he with rfl | rfl <;> rcases hf with rfl | rfl
        · exact ⟨hcross, hcd⟩
        · exact ⟨mt (cross_flip_right _ _ _ _).1 hcross, mt (cross_flip_left _ _ _ _).1 hcd⟩
        · exact ⟨mt (cross_flip_left _ _ _ _).1 hcross, mt (cross_flip_right _ _ _ _).1 hcd⟩
        · exact ⟨mt ((cross_flip_left _ _ _ _).trans (cross_flip_right _ _ _ _)).1 hcross,
            mt ((cross_flip_left _ _ _ _).trans (cross_flip_right _ _ _ _)).1 hcd⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp' hq'
      rcases hp' with rfl | rfl | rfl | rfl <;> rcases hq' with rfl | rfl | rfl | rfl <;>
        simp only [mab, mba, mcd, mdc] at hc hnd' <;>
        first
        | (simp at hnd'; done)
        | (refine absurd hc (hall _ ?_ _ ?_).1 <;> simp; done)
        | (refine absurd hc (hall _ ?_ _ ?_).2 <;> simp)
  have hne : ∀ p ∈ [a, c, b, d], ∀ q ∈ ends (pre ++ post), ∀ x, ‖x‖ < 3 / 4 → η p x ≠ η q x := by
    intro p hp' q hq' x hx' he
    rw [hη, hη, add_right_inj] at he
    have he' := mul_left_cancel₀ (hsh hx').ne' he
    simp only [hL', if_pos hp', if_neg (hrest q hq').2.2] at he'
    rcases (hk q hq').2 with h | h
    · exact ((hlev_lt _ _).2 (show G.chordIndex l q < i + 1 by omega)).ne he'
    · exact ((hlev_lt _ _).2 (show i + 1 < G.chordIndex l q by omega)).ne' he'
  have hsm : ∀ p ∈ ends lB, ContDiff ℝ ∞ (η p) := fun p _ => by
    rw [show η p = fun x => 1 / 2 + flatShare r x * lev (L' p) from funext (hη p)]
    exact contDiff_const.add ((contDiff_flatShare _).mul contDiff_const)
  exact ⟨hmate, hout, hmem, hord, hne, hsm, fun p hp => funext fun x => by
    simp only [hη, hL', if_pos hp, if_pos (show b ∈ [a, c, b, d] by simp)]⟩

omit [T2Space F] in
/-- The bends of the smoothing at a valid crossing square fit it. -/
lemma exists_isBending_smoothing (hG : IsBandGraph o G)
    (hl : IsState G.sideDisc (pre ++ (a, c) :: (b, d) :: post))
    (hx : Cross G.sidePos (a, c) (b, d)) {B : CrossingBox}
    (hB : B.IsValid (G.foot (G.turnLayout (pre ++ (a, c) :: (b, d) :: post)) a)
      (G.foot (G.turnLayout (pre ++ (a, c) :: (b, d) :: post)) c)
      (G.foot (G.turnLayout (pre ++ (a, c) :: (b, d) :: post)) b)
      (G.foot (G.turnLayout (pre ++ (a, c) :: (b, d) :: post)) d)) :
    let Λ := G.turnLayout (pre ++ (a, c) :: (b, d) :: post)
    ∃ Bs, G.IsBending (G.turnLayout (pre ++ (a, b) :: (c, d) :: post))
        (pre ++ (a, b) :: (c, d) :: post) Bs ∧
      Bs a = some (B.bend (G.foot Λ a) (G.foot Λ b) (-B.dir) (-B.dir')) ∧
      Bs c = some (B.bend (G.foot Λ c) (G.foot Λ d) B.dir B.dir') ∧
      ∀ p, (Bs p).isSome ↔ p ∈ [a, c, b, d] := by
  classical
  intro Λ
  set l := pre ++ (a, c) :: (b, d) :: post with hl_def
  set lB := pre ++ (a, b) :: (c, d) :: post with hlB_def
  set Λ' := G.turnLayout lB with hΛ'_def
  obtain ⟨hlB, -, hnd, hsplit⟩ : IsState G.sideDisc lB ∧
      (∀ u ∈ [a, c, b, d], G.sideSquare (side u) = G.sideSquare (side a)) ∧ [a, c, b, d].Nodup ∧
      ∀ p, p ∈ ends lB ↔ p ∈ ends (pre ++ post) ∨ p ∈ [a, c, b, d] := smoothing_setup hl hx
  have hperm : (ends l).Perm (ends lB) := ends_smoothA pre post a b c d
  obtain ⟨⟨mab, mba, mcd, mdc⟩, hrest⟩ :
      (mate lB a = b ∧ mate lB b = a ∧ mate lB c = d ∧ mate lB d = c) ∧
        ∀ p ∈ ends (pre ++ post),
          mate lB p = mate l p ∧ mate lB p ∈ ends (pre ++ post) ∧ p ∉ [a, c, b, d] :=
    mate_smoothing hl hlB
  have hΛ := hG.isAdmissible_turnLayout hl
  obtain ⟨hnorm, hnormd⟩ : (∀ u ∈ [a, c, b, d], ‖G.foot Λ u‖ = 3 / 4) ∧ ‖B.centre‖ < 3 / 4 :=
    ⟨fun u hu => norm_footPoint
        (hΛ.abs_portHeight_le hG (hperm.mem_iff.2 ((hsplit u).2 (.inr hu)))),
      by linarith [hB.near, hB.flat_lt, hB.size_pos]⟩
  have hneg : area (-B.dir) (-B.dir') ≠ 0 := fun h0 => hB.indep <| by
    simp only [area, PiLp.neg_apply] at h0 ⊢
    linarith
  set C := B.bend (G.foot Λ a) (G.foot Λ b) (-B.dir) (-B.dir')
  set C' := B.bend (G.foot Λ c) (G.foot Λ d) B.dir B.dir'
  obtain ⟨hC, eC, eC₂⟩ := CrossingBox.isValid_bend hB.arm_start hB.arm_start' hB.size_pos hneg
    hnormd (hnorm a (by simp)) (hnorm b (by simp))
  obtain ⟨hC', eC', eC'₂⟩ := CrossingBox.isValid_bend hB.arm_finish hB.arm_finish' hB.size_pos
    hB.indep hnormd (hnorm c (by simp)) (hnorm d (by simp))
  set Bs : Port (Fin G.numEdges) → Option Bend := fun p =>
    if p = a then some C else if p = b then some C.reverse
    else if p = c then some C' else if p = d then some C'.reverse else none with hBs
  obtain ⟨⟨nac, nab, nad⟩, ⟨ncb, ncd⟩, nbd⟩ :
      (a ≠ c ∧ a ≠ b ∧ a ≠ d) ∧ (c ≠ b ∧ c ≠ d) ∧ b ≠ d := by simpa using hnd
  have ea : Bs a = some C := by simp [hBs]
  have eb : Bs b = some C.reverse := by simp [hBs, nab.symm]
  have ec : Bs c = some C' := by simp [hBs, nac.symm, ncb]
  have ed : Bs d = some C'.reverse := by simp [hBs, nad.symm, nbd.symm, ncd.symm]
  have en : ∀ p, p ∉ [a, c, b, d] → Bs p = none := fun p hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hp
    simp [hBs, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2]
  have hXs : ∀ p, (Bs p).isSome → p ∈ [a, c, b, d] := fun p h => by
    by_contra hn
    rw [en p hn] at h
    simp at h
  have hfoot : ∀ p, G.foot Λ' p = G.foot Λ p := fun p => by
    simp only [foot, portHeight, hΛ'_def, Λ, turnLayout, rankLayout]
  have hbend : G.IsBending Λ' lB Bs := by
    refine ⟨fun p _ K hK => ?_, fun p _ q _ hnd' _ K K' hK hK' s hs u hu u' hu' he => ?_⟩
    · have hp' := hXs p (by simp [hK])
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl <;>
        simp only [ea, eb, ec, ed, Option.some.injEq] at hK <;> subst hK
      · exact ⟨hC, eC.trans (hfoot _).symm, by rw [mab, eb]⟩
      · exact ⟨hC', eC'.trans (hfoot _).symm, by rw [mcd, ed]⟩
      · exact ⟨hC.symm, eC₂.trans (hfoot _).symm, by rw [mba, ea]; rfl⟩
      · exact ⟨hC'.symm, eC'₂.trans (hfoot _).symm, by rw [mdc, ec]; rfl⟩
    · have key : ∀ v ∈ Ioo (0 : ℝ) 1, ∀ v' ∈ Ioo (0 : ℝ) 1, C.path s v ≠ C'.path s v' := by
        intro v hv v' hv' h
        obtain ⟨x, y, hx0, hy0, hxy, e⟩ := hC.path_mem_sector hs (Ioo_subset_Icc_self hv)
        obtain ⟨x', y', hx0', hy0', hxy', e'⟩ := hC'.path_mem_sector hs (Ioo_subset_Icc_self hv')
        rw [e, e'] at h
        obtain ⟨h0, h1⟩ := CrossingBox.eq_zero_of_combination hB.indep
          (show (x + x') • B.dir + (y + y') • B.dir' = 0 by
            simp only [CrossingBox.bend] at h
            rw [← sub_eq_zero.2 h.symm]
            module)
        linarith
      have hrev : ∀ {K : Bend} {v : ℝ}, v ∈ Ioo (0 : ℝ) 1 →
          1 - v ∈ Ioo (0 : ℝ) 1 ∧ K.reverse.path s v = K.path s (1 - v) := fun {K v} hv => by
        refine ⟨⟨by linarith [hv.2], by linarith [hv.1]⟩, ?_⟩
        rw [← Bend.path_reverse (B := K) s (1 - v), sub_sub_cancel]
      have hmid : ∀ {K₁ K₂ : Bend}, (K₁ = C ∨ K₁ = C.reverse) → (K₂ = C' ∨ K₂ = C'.reverse) →
          ∀ v ∈ Ioo (0 : ℝ) 1, ∀ v' ∈ Ioo (0 : ℝ) 1, K₁.path s v ≠ K₂.path s v' := by
        intro K₁ K₂ h₁ h₂ v hv v' hv'
        rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
        · exact key v hv v' hv'
        · rw [(hrev hv').2]; exact key v hv _ (hrev (K := C') hv').1
        · rw [(hrev hv).2]; exact key _ (hrev (K := C) hv).1 v' hv'
        · rw [(hrev hv).2, (hrev hv').2]
          exact key _ (hrev (K := C) hv).1 _ (hrev (K := C') hv').1
      have hside : ∀ {r : Port (Fin G.numEdges)} {M : Bend}, Bs r = some M →
          ((r = a ∨ r = b) ∧ (M = C ∨ M = C.reverse)) ∨
            ((r = c ∨ r = d) ∧ (M = C' ∨ M = C'.reverse)) := fun {r M} hM => by
        have hr := hXs r (by simp [hM])
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with h | h | h | h <;> subst h <;>
          simp only [ea, eb, ec, ed, Option.some.injEq] at hM <;> simp [← hM]
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd'
      obtain ⟨⟨-, n₁, n₂⟩, -, -⟩ := hnd'
      rcases hside hK with ⟨hp', hK₁⟩ | ⟨hp', hK₁⟩ <;>
        rcases hside hK' with ⟨hq', hK₂⟩ | ⟨hq', hK₂⟩
      · rcases hp' with rfl | rfl <;> rcases hq' with rfl | rfl
        exacts [n₁ rfl, n₂ mba.symm, n₂ mab.symm, n₁ rfl]
      · exact hmid hK₁ hK₂ u hu u' hu' he
      · exact hmid hK₂ hK₁ u' hu' u hu he.symm
      · rcases hp' with rfl | rfl <;> rcases hq' with rfl | rfl
        exacts [n₁ rfl, n₂ mdc.symm, n₂ mcd.symm, n₁ rfl]
  refine ⟨Bs, hbend, ea, ec, fun p => ⟨hXs p, fun hp => ?_⟩⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> simp [ea, eb, ec, ed]

omit [T2Space F] in
/-- In the turning layout the points of a chord are those of the rounded chord at the speeds of
its ports. -/
lemma image_chordCurve_turnLayout (hG : IsBandGraph o G)
    {l : List (Port (Fin G.numEdges) × Port (Fin G.numEdges))} (hl : IsState G.sideDisc l)
    {p q : Port (Fin G.numEdges)} (hp : p ∈ ends l) (e : mate l p = q) :
    let Λ := G.turnLayout l
    G.chordCurve Λ p q '' Icc 0 1 = chordPath (G.foot Λ p) (G.foot Λ q) (G.outward p)
        (G.outward q) (4 * (G.rankLayout l).radius p ^ 2 / ‖G.foot Λ q - G.foot Λ p‖)
        (4 * (G.rankLayout l).radius q ^ 2 / ‖G.foot Λ q - G.foot Λ p‖) ''
        Icc (-(4 * (G.rankLayout l).radius p ^ 2 / ‖G.foot Λ q - G.foot Λ p‖))
          (1 + 4 * (G.rankLayout l).radius q ^ 2 / ‖G.foot Λ q - G.foot Λ p‖) := by
  intro Λ
  have hΛ := hG.isAdmissible_turnLayout hl
  subst e
  obtain ⟨hq, hi, -, -⟩ := hl.mate_spec hp
  have r₁ : Λ.radius p = 4 * (G.rankLayout l).radius p ^ 2 /
      ‖G.foot Λ (mate l p) - G.foot Λ p‖ := rfl
  have r₂ : Λ.radius (mate l p) = 4 * (G.rankLayout l).radius (mate l p) ^ 2 /
      ‖G.foot Λ (mate l p) - G.foot Λ p‖ := by
    rw [norm_sub_rev]
    conv_rhs => rw [← hi]
    simp only [hi]
    simp only [Λ, turnLayout, hi]
    rfl
  have h₀ := hΛ.radius_pos p hp
  have h₁ := hΛ.radius_pos _ hq
  rw [← r₁, ← r₂, ← image_pieceTime h₀ h₁ (show Λ.radius p + Λ.radius (mate l p) <
    1 + Λ.radius (mate l p) - -Λ.radius p by linarith), image_image]
  rfl

/-- A vertically framed link over the other chords, the strands, the two crossing chords outside
their square and the arcs of the second smoothing inside it has the skein of that smoothing. -/
theorem IsBandGraph.diagramSkein_eq_mk_of_image (hG : IsBandGraph o G)
    (hl : IsState G.sideDisc (pre ++ (a, c) :: (b, d) :: post))
    (hx : Cross G.sidePos (a, c) (b, d)) {B : CrossingBox}
    (hB : B.IsValid (G.foot (G.turnLayout (pre ++ (a, c) :: (b, d) :: post)) a)
      (G.foot (G.turnLayout (pre ++ (a, c) :: (b, d) :: post)) c)
      (G.foot (G.turnLayout (pre ++ (a, c) :: (b, d) :: post)) b)
      (G.foot (G.turnLayout (pre ++ (a, c) :: (b, d) :: post)) d))
    {L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)} (hLv : L.IsVerticallyFramed)
    (hL : let l := pre ++ (a, c) :: (b, d) :: post
      let Λ := G.turnLayout l
      let η := G.flatHeight l [a, c, b, d] ((G.rankLayout l).level b)
      let over := fun x => (G.disc (G.sideSquare (side a)) x, heightPoint (η B.flat b x))
      let rest := Bundle.TotalSpace.proj ''
        ((⋃ p ∈ ends l, G.strandPoint I Λ l p.1 '' Icc 0 1) ∪
          ⋃ p ∈ ends (pre ++ post),
            G.routedPoint I Λ (G.heightRouting Λ l (η B.flat)) p '' Icc 0 1)
      let traces := G.chordCurve Λ a c '' Icc 0 1 ∪ G.chordCurve Λ b d '' Icc 0 1
      L.image = rest ∪ over '' (traces \ B.square ∪ B.arcs smoothingModelB)) :
    diagramSkein o R A G (pre ++ (a, b) :: (c, d) :: post) = SkeinAlgebra.mk o R A L := by
  classical
  dsimp only at hL
  set l := pre ++ (a, c) :: (b, d) :: post with hl_def
  set lB := pre ++ (a, b) :: (c, d) :: post with hlB_def
  set Λ := G.turnLayout l with hΛ_def
  set Λ' := G.turnLayout lB with hΛ'_def
  set η := G.flatHeight l [a, c, b, d] ((G.rankLayout l).level b) B.flat with hη_def
  have hperm : (ends l).Perm (ends lB) := ends_smoothA pre post a b c d
  obtain ⟨hlB, hsq, hnd, hsplit⟩ : IsState G.sideDisc lB ∧
      (∀ u ∈ [a, c, b, d], G.sideSquare (side u) = G.sideSquare (side a)) ∧ [a, c, b, d].Nodup ∧
      ∀ p, p ∈ ends lB ↔ p ∈ ends (pre ++ post) ∨ p ∈ [a, c, b, d] := smoothing_setup hl hx
  obtain ⟨⟨mab, mba, mcd, mdc⟩, hrest⟩ :
      (mate lB a = b ∧ mate lB b = a ∧ mate lB c = d ∧ mate lB d = c) ∧
        ∀ p ∈ ends (pre ++ post),
          mate lB p = mate l p ∧ mate lB p ∈ ends (pre ++ post) ∧ p ∉ [a, c, b, d] :=
    mate_smoothing hl hlB
  have hΛ' := hG.isAdmissible_turnLayout hlB
  have hΛ := hG.isAdmissible_turnLayout hl
  obtain ⟨hmate, hout, hmem, hord, hne, hsm, hconst⟩ :=
    smoothing_heights hG hl hx hB.flat_nonneg hB.flat_lt
  obtain ⟨Bs, hbend, ea, ec, hXs⟩ := exists_isBending_smoothing hG hl hx hB
  have en : ∀ p, p ∉ [a, c, b, d] → Bs p = none := fun p hp =>
    Option.isNone_iff_eq_none.1 (by simpa using mt (hXs p).1 hp)
  have hne' : ∀ p ∈ ends lB, ∀ q ∈ ends lB, [p, mate lB p, q, mate lB q].Nodup →
      G.sideSquare (side p) = G.sideSquare (side q) → (Bs p).isSome → Bs q = none →
      ∀ x, ‖x‖ < 3 / 4 → η p x ≠ η q x := fun p _ q hq _ _ hps hqn =>
    hne p ((hXs p).1 hps) q (((hsplit q).1 hq).resolve_right fun h => by
      have := (hXs q).2 h
      simp [hqn] at this)
  obtain ⟨L₀, hL₀, hL₀v, hskein⟩ := exists_link_bendRouting hG hlB hΛ' hbend hmate hout hmem hord
    hne' hsm R A
  refine hskein.trans (SkeinAlgebra.mk_eq_of_isIsotopic o R A (hL₀v.isIsotopic_of_image_eq hLv ?_))
  -- the two links have the same points
  have hstrand : ∀ p ∈ ends lB,
      G.strandPoint I Λ' lB p.1 = G.strandPoint I Λ l p.1 := fun p hp =>
    hG.strandPoint_turnLayout hlB hl (fun _ => hperm.mem_iff.symm) hp
  have hcurve : ∀ p ∈ ends (pre ++ post),
      G.routedPoint I Λ' (G.bendRouting Λ' lB Bs η 0) p =
        G.routedPoint I Λ (G.heightRouting Λ l η) p := fun p hp => by
    obtain ⟨e₁, hm, hn⟩ := hrest p hp
    obtain ⟨e₂, -, -⟩ := hrest _ hm
    have e₃ : mate lB (mate lB p) = p := (hlB.mate_spec ((hsplit p).2 (.inl hp))).2.1
    rw [e₃] at e₂
    have hc : G.chordCurve Λ' p (mate lB p) = G.chordCurve Λ p (mate l p) := by
      rw [e₁] at e₂ e₃ ⊢
      exact chordCurve_turnLayout_congr e₁ (e₃.trans e₂)
    have hs : Λ'.scale = Λ.scale := by simp only [hΛ'_def, hΛ_def, turnLayout, rankLayout]
    funext τ
    simp only [routedPoint, bendRouting, heightRouting, bentCurve, en p hn, hc, hs]
  have hv : ∀ p ∈ ends lB, G.speed Λ' lB p = 4 * (G.rankLayout l).radius p ^ 2 := fun p hp => by
    rw [hG.speed_turnLayout hlB hp]
    simp only [rankLayout]
  have hover : ∀ p ∈ [a, c, b, d], Bundle.TotalSpace.proj ''
      (G.routedPoint I Λ' (G.bendRouting Λ' lB Bs η 0) p '' Icc 0 1) =
        (fun x => (G.disc (G.sideSquare (side a)) x, heightPoint (η b x))) ''
          (G.bentCurve Λ' lB Bs 0 p '' Icc 0 1) := fun p hp => by
    rw [image_image, image_image]
    refine image_congr fun τ _ => ?_
    have e : η p = η b := hconst p hp
    simp only [routedPoint, bendRouting, hsq p hp, e, proj_verticalPoint]
  have hrev : ∀ {p q : Port (Fin G.numEdges)}, p ∈ ends lB → mate lB p = q →
      G.bentCurve Λ' lB Bs 0 q '' Icc 0 1 = G.bentCurve Λ' lB Bs 0 p '' Icc 0 1 := fun {p q} hp e =>
          by
    conv_lhs => rw [show Icc (0 : ℝ) 1 = (fun t => 1 - t) '' Icc 0 1 by simp]
    rw [image_image, ← e]
    refine image_congr fun t _ => ?_
    rw [hbend.bentCurve_mate hlB hp, sub_sub_cancel]
  have hmemX : ∀ p ∈ [a, c, b, d], p ∈ ends lB := fun p hp => (hsplit p).2 (.inr hp)
  obtain ⟨hda, hdb⟩ : IsChordData (G.foot Λ a) (G.foot Λ c) (G.outward a) (G.outward c) ∧
      IsChordData (G.foot Λ b) (G.foot Λ d) (G.outward b) (G.outward d) := by
    have h₁ := hΛ.chordData hl hG (show a ∈ ends l by simp [l])
    have h₂ := hΛ.chordData hl hG (show b ∈ ends l by simp [l])
    rw [(mate_of_mem hl.nodup (c := (a, c)) (by simp [l])).1] at h₁
    rw [(mate_of_mem hl.nodup (c := (b, d)) (by simp [l])).1] at h₂
    exact ⟨h₁, h₂⟩
  have hpos : ∀ p ∈ [a, c, b, d], 0 < 4 * (G.rankLayout l).radius p ^ 2 := fun p hp => by
    rw [← hv p (hmemX p hp)]; exact (hΛ'.speed_mem hlB hG (hmemX p hp)).1
  have himg := hB.image_bends hda hdb (hpos a (by simp)) (hpos c (by simp)) (hpos b (by simp))
    (hpos d (by simp))
  rw [← image_chordCurve_turnLayout hG hl
      (show a ∈ ends l by simp [l]) (mate_of_mem hl.nodup (c := (a, c)) (by simp [l])).1,
    ← image_chordCurve_turnLayout hG hl (show b ∈ ends l by simp [l])
      (mate_of_mem hl.nodup (c := (b, d)) (by simp [l])).1] at himg
  rw [hL, ← himg]
  show Bundle.TotalSpace.proj '' L₀.support = _
  rw [hL₀]
  have hsplit' : G.routedSet I Λ' lB (G.bendRouting Λ' lB Bs η 0) =
      ((⋃ p ∈ ends l, G.strandPoint I Λ l p.1 '' Icc 0 1) ∪
        ⋃ p ∈ ends (pre ++ post), G.routedPoint I Λ (G.heightRouting Λ l η) p '' Icc 0 1) ∪
        ⋃ p ∈ [a, c, b, d], G.routedPoint I Λ' (G.bendRouting Λ' lB Bs η 0) p '' Icc 0 1 := by
    ext z
    simp only [routedSet, mem_union, mem_iUnion, exists_prop, hperm.mem_iff, hsplit]
    constructor
    · rintro ⟨p, hp, h | h⟩
      · rcases hp with hp | hp
        · exact .inl (.inr ⟨p, hp, hcurve p hp ▸ h⟩)
        · exact .inr ⟨p, hp, h⟩
      · exact .inl (.inl ⟨p, hp, hstrand p ((hsplit p).2 hp) ▸ h⟩)
    · rintro ((⟨p, hp, h⟩ | ⟨p, hp, h⟩) | ⟨p, hp, h⟩)
      · exact ⟨p, hp, .inr ((hstrand p ((hsplit p).2 hp)).symm ▸ h)⟩
      · exact ⟨p, .inl hp, .inl ((hcurve p hp).symm ▸ h)⟩
      · exact ⟨p, .inr hp, .inl h⟩
  rw [hsplit', image_union]
  congr 1
  rw [show (⋃ p ∈ [a, c, b, d], G.routedPoint I Λ' (G.bendRouting Λ' lB Bs η 0) p '' Icc 0 1) =
      G.routedPoint I Λ' (G.bendRouting Λ' lB Bs η 0) a '' Icc 0 1 ∪
      G.routedPoint I Λ' (G.bendRouting Λ' lB Bs η 0) c '' Icc 0 1 ∪
      G.routedPoint I Λ' (G.bendRouting Λ' lB Bs η 0) b '' Icc 0 1 ∪
      G.routedPoint I Λ' (G.bendRouting Λ' lB Bs η 0) d '' Icc 0 1 by
    ext z; simp [or_assoc]]
  rw [image_union, image_union, image_union, hover a (by simp), hover c (by simp),
    hover b (by simp), hover d (by simp), hrev (hmemX a (by simp)) mab,
    hrev (hmemX c (by simp)) mcd]
  rw [← image_union, ← image_union, ← image_union]
  refine congrArg _ ?_
  set C := B.bend (G.foot Λ a) (G.foot Λ b) (-B.dir) (-B.dir')
  set C' := B.bend (G.foot Λ c) (G.foot Λ d) B.dir B.dir'
  have e₁ : G.bentCurve Λ' lB Bs 0 a = C.curve (G.outward a) (G.outward b)
      (4 * (G.rankLayout l).radius a ^ 2) (4 * (G.rankLayout l).radius b ^ 2) 0 := by
    simp only [bentCurve, ea, mab, hv a (hmemX a (by simp)), hv b (hmemX b (by simp))]
  have e₂ : G.bentCurve Λ' lB Bs 0 c = C'.curve (G.outward c) (G.outward d)
      (4 * (G.rankLayout l).radius c ^ 2) (4 * (G.rankLayout l).radius d ^ 2) 0 := by
    simp only [bentCurve, ec, mcd, hv c (hmemX c (by simp)), hv d (hmemX d (by simp))]
  rw [e₁, e₂]
  ext x
  simp only [mem_union, C, C']
  tauto

end Canon.Skein.BandModel
