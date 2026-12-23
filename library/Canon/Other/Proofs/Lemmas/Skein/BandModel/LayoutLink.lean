import Canon.Other.Proofs.Lemmas.Skein.BandModel.Routing

/-!
# The link of a laid out chord diagram

An admissible layout routes every chord straight across its circle, at the share of its level above
the strands. Two chords then meet only where they cross, so the pieces close up to a vertically
framed link in the thickened surface. Its set of framed points does not depend on a direction of
the components, and two admissible layouts give isotopic links.
-/

noncomputable section

open Set Real Function Canon.ChordCalculus
open scoped RealInnerProductSpace ContDiff Manifold

namespace Canon.Skein.BandModel

/-- The straight interpolation of two layouts, constant outside the unit interval. -/
def Layout.interp {β : Type*} (Λ Λ' : Layout β) (s : ℝ) : Layout β :=
  let c := smoothTransition s
  ⟨fun r => (1 - c) * Λ.pos r + c * Λ'.pos r, fun r => (1 - c) * Λ.radius r + c * Λ'.radius r,
    fun r => (1 - c) * Λ.base r + c * Λ'.base r, fun p => (1 - c) * Λ.level p + c * Λ'.level p,
    (1 - c) * Λ.scale + c * Λ'.scale⟩

/-- An interpolation of layouts is smooth. -/
lemma Layout.isSmooth_interp {β : Type*} (Λ Λ' : Layout β) :
    Layout.IsSmooth (Layout.interp Λ Λ') := by
  have hc : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  have h : ∀ x y : ℝ, ContDiff ℝ ∞ fun s => (1 - smoothTransition s) * x + smoothTransition s * y :=
    fun x y => by fun_prop
  exact ⟨fun _ => h _ _, fun _ => h _ _, fun _ => h _ _, fun _ => h _ _, h _ _⟩

/-- An interpolation starts at the first layout. -/
lemma Layout.interp_zero {β : Type*} (Λ Λ' : Layout β) : Λ.interp Λ' 0 = Λ := by
  simp [Layout.interp]

/-- An interpolation ends at the second layout. -/
lemma Layout.interp_one {β : Type*} (Λ Λ' : Layout β) : Λ.interp Λ' 1 = Λ' := by
  simp [Layout.interp]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

variable (G : BandData F) (Λ : Layout (Fin G.numEdges))
  (l : List (Port (Fin G.numEdges) × Port (Fin G.numEdges)))

namespace BandData

/-- The height on the chord at a port over a point of its square. -/
def chordHeight (p : Port (Fin G.numEdges)) (x : Plane) : ℝ :=
  Λ.base p.1 + levelShare x * Λ.level p

/-- The framed piece over the chord at a port, from that port on. -/
def chordPoint (p : Port (Fin G.numEdges)) (τ : ℝ) :
    TangentBundle (I.prod 𝓘(ℝ)) (F × openUnitInterval) :=
  verticalPoint I (G.disc (G.sideSquare (side p)) (G.chordCurve Λ p (mate l p) τ))
    (G.chordHeight Λ p (G.chordCurve Λ p (mate l p) τ)) Λ.scale

/-- The straight chords of a layout, at their shares of the levels. -/
def straightRouting : Routing (Fin G.numEdges) :=
  ⟨fun p => G.chordCurve Λ p (mate l p),
    fun p τ => G.chordHeight Λ p (G.chordCurve Λ p (mate l p) τ)⟩

/-- The framed points of a laid out diagram. -/
def supportSet : Set (TangentBundle (I.prod 𝓘(ℝ)) (F × openUnitInterval)) :=
  ⋃ p ∈ ends l, G.chordPoint I Λ l p '' Icc 0 1 ∪ G.strandPoint I Λ l p.1 '' Icc 0 1

/-- The piece of an index: a chord, or the strand at the mate of its port, run from there. -/
def piece (A : Set (Port (Fin G.numEdges))) (x : A × Bool) (τ : ℝ) :
    TangentBundle (I.prod 𝓘(ℝ)) (F × openUnitInterval) :=
  if x.2 then G.strandPoint I Λ l (mate l x.1).1 (if (mate l x.1).2 then 1 - τ else τ)
  else G.chordPoint I Λ l x.1 τ

/-- The framed points of a laid out diagram are those of its straight routing. -/
lemma supportSet_eq_routedSet :
    G.supportSet I Λ l = G.routedSet I Λ l (G.straightRouting Λ l) := rfl

end BandData

variable {I} {G Λ l} [IsManifold I ∞ F] [FiniteDimensional ℝ E] {o : ManifoldOrientation I F}

open BandData

namespace BandData.IsAdmissible

variable (hΛ : G.IsAdmissible Λ l) (hl : IsState (fun s => (G.sideSquare s : ℕ)) l)
include hΛ hl

omit [TopologicalSpace F] [FiniteDimensional ℝ E] hl in
/-- The heights on chords lie in the thickening. -/
lemma chordHeight_mem {p : Port (Fin G.numEdges)} (hp : p ∈ ends l) (x : Plane) :
    G.chordHeight Λ p x ∈ Ioo (0 : ℝ) 1 := by
  have h := (convex_Ioo (0 : ℝ) 1) (hΛ.base_mem p hp) (hΛ.top_mem p hp)
    (sub_nonneg.2 (smoothTransition.le_one (9 / 16 - ‖x‖ ^ 2)))
    (smoothTransition.nonneg (9 / 16 - ‖x‖ ^ 2)) (sub_add_cancel 1 _)
  convert h using 1
  simp only [chordHeight, levelShare, smul_eq_mul]
  ring

omit [IsManifold I ∞ F] [FiniteDimensional ℝ E] in
/-- The piece over the chord from the mate is the same piece run backwards. -/
lemma chordPoint_mate {p : Port (Fin G.numEdges)} (hp : p ∈ ends l) (τ : ℝ) :
    G.chordPoint I Λ l (mate l p) τ = G.chordPoint I Λ l p (1 - τ) := by
  have hb : Λ.base (mate l p).1 = Λ.base p.1 ∧ Λ.level (mate l p) = Λ.level p := by
    obtain ⟨c, hc, rfl | rfl⟩ := exists_chord hl.nodup hp
    · exact ⟨(hΛ.base_eq _ hc).symm, (hΛ.level_eq _ hc).symm⟩
    · exact ⟨hΛ.base_eq _ hc, hΛ.level_eq _ hc⟩
  simp only [chordPoint, chordHeight, G.chordCurve_mate hl hp, G.sideSquare_mate hl hp, hb]

/-- Straight chords that meet inside the circle cross. -/
lemma cross_of_straight_meet (hG : IsBandGraph o G) {p q : Port (Fin G.numEdges)}
    (hp : p ∈ ends l) (hq : q ∈ ends l) (hnd : [p, mate l p, q, mate l q].Nodup)
    (hv : G.sideSquare (side p) = G.sideSquare (side q)) {σ τ : ℝ} (hσ : σ ∈ Ico (0 : ℝ) 1)
    (hτ : τ ∈ Ico (0 : ℝ) 1)
    (h : G.chordCurve Λ p (mate l p) σ = G.chordCurve Λ q (mate l q) τ)
    (hlt : ‖G.chordCurve Λ p (mate l p) σ‖ < 3 / 4) :
    Cross G.sidePos (p, mate l p) (q, mate l q) := by
  rcases hΛ.chordCurve_cases hl hG hp hσ with ⟨s, hs, ex⟩ | ⟨hx, -⟩
  swap
  · exact absurd hx hlt.not_gt
  rcases hΛ.chordCurve_cases hl hG hq hτ with ⟨t, ht, ey⟩ | ⟨hy, -⟩
  swap
  · exact absurd hy (h ▸ hlt).not_gt
  rw [h, ey] at hlt
  have hd := hΛ.chordData hl hG hq
  have ht' : t ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne ht.1 fun e => ?_, lt_of_le_of_ne ht.2 fun e => ?_⟩
    · rw [← e, zero_smul, add_zero, hd.norm_start] at hlt; exact lt_irrefl _ hlt
    · rw [e, one_smul, add_sub_cancel, hd.norm_finish] at hlt; exact lt_irrefl _ hlt
  refine hΛ.cross_of_segments_meet hG hnd ?_ ?_ ht' (ex.symm.trans (h.trans ey))
  · simp [hp, hq, (hl.mate_spec hp).1, (hl.mate_spec hq).1]
  · simp [G.sideSquare_mate hl hp, G.sideSquare_mate hl hq, hv]

/-- The straight chords of an admissible layout are a routing. -/
theorem isRouting_straight (hG : IsBandGraph o G) :
    G.IsRouting Λ l (G.straightRouting Λ l) := by
  have hb : ∀ p ∈ ends l, Λ.base (ChordCalculus.mate l p).1 = Λ.base p.1 ∧
      Λ.level (ChordCalculus.mate l p) = Λ.level p := fun p hp => by
    obtain ⟨c, hc, rfl | rfl⟩ := exists_chord hl.nodup hp
    · obtain ⟨m₁, -⟩ := mate_of_mem hl.nodup hc
      exact ⟨m₁ ▸ (hΛ.base_eq _ hc).symm, m₁ ▸ (hΛ.level_eq _ hc).symm⟩
    · obtain ⟨-, m₂⟩ := mate_of_mem hl.nodup hc
      exact ⟨m₂ ▸ hΛ.base_eq _ hc, m₂ ▸ hΛ.level_eq _ hc⟩
  refine ⟨fun p hp τ => ?_, fun p hp t ht => hΛ.chordCurve_start hl hp ht, fun p hp t ht => ?_,
    fun p hp τ => hΛ.chordHeight_mem hp _, fun p hp τ hτ => hΛ.norm_chordCurve_lt hl hG hp hτ,
    fun p hp τ hτ => ?_, fun p hp τ hτ => ?_, fun p hp σ hσ τ hτ h => ?_,
    fun p hp q hq hnd hv σ hσ τ hτ h hlt => ?_⟩
  · have e : G.chordCurve Λ (ChordCalculus.mate l p)
        (ChordCalculus.mate l (ChordCalculus.mate l p)) τ =
        G.chordCurve Λ p (ChordCalculus.mate l p) (1 - τ) := G.chordCurve_mate hl hp τ
    exact ⟨e, by simp only [straightRouting, chordHeight, e, hb p hp]⟩
  · simp only [straightRouting, chordHeight]
    rw [hΛ.chordCurve_start hl hp (by linarith [(abs_lt.1 ht).2]), levelShare_of_le ?_, zero_mul,
      add_zero]
    rw [foot_add_smul, norm_quarterTurn]
    have hc := circleWidth_mem (hΛ.abs_portHeight_le hG hp)
    have hs := (hΛ.speed_mem hl hG hp).1
    have h2 := circleWidth_sq (hΛ.abs_portHeight_le hG hp)
    have : 0 ≤ G.speed Λ l p * (1 - t) := mul_nonneg hs.le (by linarith [(abs_lt.1 ht).2])
    have e : (3 / 4 : ℝ) ^ 2 ≤ ‖(!₂[circleWidth (G.portHeight Λ p) + G.speed Λ l p * (1 - t),
        G.portHeight Λ p] : Plane)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp
      nlinarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) e
  · have hd := hΛ.chordData hl hG hp
    rcases hΛ.chordCurve_cases hl hG hp hτ with ⟨s, hs, ex⟩ | ⟨hx, hu⟩
    · simp only [straightRouting, ex]
      rcases eq_or_lt_of_le hs.1 with e | e
      · obtain ⟨h0, -⟩ := hΛ.speed_mem hl hG hp
        refine .inr ⟨by rw [← e, zero_smul, add_zero, hd.norm_start], p, .inl rfl, ?_⟩
        rw [← e, zero_smul, add_zero, sub_self, norm_zero]
        exact ⟨h0.le, fun h => absurd h h0.not_ge⟩
      rcases eq_or_lt_of_le hs.2 with e' | e'
      · obtain ⟨h0, -⟩ := hΛ.speed_mem hl hG (hl.mate_spec hp).1
        refine .inr ⟨by rw [e', one_smul, add_sub_cancel, hd.norm_finish], _, .inr rfl, ?_⟩
        rw [e', one_smul, add_sub_cancel, sub_self, norm_zero]
        exact ⟨h0.le, fun h => absurd h h0.not_ge⟩
      exact .inl (hd.norm_segment_lt ⟨e, e'⟩)
    · exact .inr ⟨hx.le, hu⟩
  · have hd := hΛ.chordData hl hG hp
    have hδ := hΛ.radius_pos p hp
    have hε := hΛ.radius_pos _ (hl.mate_spec hp).1
    have ht := (pieceTime_spec (A := -Λ.radius p)
      (B := 1 + Λ.radius (ChordCalculus.mate l p)) hδ hε (by linarith)).1 τ
      (Ico_subset_Icc_self hτ)
    set g := pieceTime (-Λ.radius p) (1 + Λ.radius (ChordCalculus.mate l p))
      (Λ.radius p) (Λ.radius (ChordCalculus.mate l p))
    have hcp := hd.deriv_ne_zero hδ hε (g τ)
    show deriv (chordPath (G.foot Λ p) (G.foot Λ (ChordCalculus.mate l p)) (G.outward p)
      (G.outward (ChordCalculus.mate l p)) (Λ.radius p) (Λ.radius (ChordCalculus.mate l p)) ∘ g)
      τ ≠ 0
    rw [deriv.scomp τ (differentiableAt_of_deriv_ne_zero hcp)
      (differentiableAt_of_deriv_ne_zero ht.ne')]
    exact smul_ne_zero ht.ne' hcp
  · have hd := hΛ.chordData hl hG hp
    have hδ := hΛ.radius_pos p hp
    have hpm := (hl.mate_spec hp).1
    have hε := hΛ.radius_pos _ hpm
    obtain ⟨-, hmono, hmem⟩ := pieceTime_spec (A := -Λ.radius p)
      (B := 1 + Λ.radius (ChordCalculus.mate l p)) hδ hε (by linarith)
    refine hmono.injOn (Ico_subset_Icc_self hσ) (Ico_subset_Icc_self hτ) ?_
    exact hd.injOn hδ hε (by linarith [hΛ.radius_le p hp, hΛ.radius_le _ hpm])
      ⟨(hmem σ hσ).1, (hmem σ hσ).2.le⟩ ⟨(hmem τ hτ).1, (hmem τ hτ).2.le⟩ h
  · have hx := hΛ.cross_of_straight_meet hl hG hp hq hnd hv hσ hτ h hlt
    have := hΛ.height_ne hl hG hp hq hnd hx (levelShare_pos hlt)
    simp only [straightRouting] at h ⊢
    simp only [chordHeight, ← h]
    exact this

/-- Points over one point of the surface on chords starting at ports of a direction are equal or
lie inside the circle on two chords that cross. -/
lemma chord_chord_fst (hG : IsBandGraph o G) {A : Set (Port (Fin G.numEdges))}
    (hA : ∀ p ∈ A, p ∈ ends l) (hAm : ∀ p ∈ ends l, p ∈ A ↔ mate l p ∉ A)
    {p q : Port (Fin G.numEdges)} (hp : p ∈ A) (hq : q ∈ A) {σ τ : ℝ} (hσ : σ ∈ Ico (0 : ℝ) 1)
    (hτ : τ ∈ Ico (0 : ℝ) 1)
    (h : (G.chordPoint I Λ l p σ).proj.1 = (G.chordPoint I Λ l q τ).proj.1) :
    (p = q ∧ σ = τ) ∨ (Cross G.sidePos (p, mate l p) (q, mate l q) ∧
      [p, mate l p, q, mate l q].Nodup ∧
      G.chordCurve Λ p (mate l p) σ = G.chordCurve Λ q (mate l q) τ ∧
      ‖G.chordCurve Λ p (mate l p) σ‖ < 3 / 4) :=
  ((hΛ.isRouting_straight hl hG).chord_chord_fst hΛ hl hG hA hAm hp hq hσ hτ h).imp_right
    fun ⟨hnd, hv, hxy, hlt⟩ =>
      ⟨hΛ.cross_of_straight_meet hl hG (hA p hp) (hA q hq) hnd hv hσ hτ hxy hlt, hnd, hxy, hlt⟩

/-- A chord and a strand at the mate of another start of a direction do not meet. -/
lemma chord_strand (hG : IsBandGraph o G) {A : Set (Port (Fin G.numEdges))}
    (hA : ∀ p ∈ A, p ∈ ends l) (hAm : ∀ p ∈ ends l, p ∈ A ↔ mate l p ∉ A)
    {p q : Port (Fin G.numEdges)} (hp : p ∈ A) (hq : q ∈ A) {σ τ : ℝ} (hσ : σ ∈ Ico (0 : ℝ) 1)
    (hτ : τ ∈ Ico (0 : ℝ) 1)
    (h : (G.chordPoint I Λ l p σ).proj.1 =
      (G.strandPoint I Λ l (mate l q).1 (if (mate l q).2 then 1 - τ else τ)).proj.1) : False :=
  (hΛ.isRouting_straight hl hG).chord_strand hΛ hl hG hA hAm hp hq hσ hτ h

/-- The projection of the pieces of a direction is injective if no two chords cross. -/
lemma piece_fst_injective (hG : IsBandGraph o G) {A : Set (Port (Fin G.numEdges))}
    (hA : ∀ p ∈ A, p ∈ ends l) (hAm : ∀ p ∈ ends l, p ∈ A ↔ mate l p ∉ A)
    (hAp : ∀ p ∈ A, partner (mate l p) ∈ A) (hcl : IsCrossingless G.sidePos l) {x y : A × Bool}
    {σ τ : ℝ} (hσ : σ ∈ Ico (0 : ℝ) 1) (hτ : τ ∈ Ico (0 : ℝ) 1)
    (h : (G.piece I Λ l A x σ).proj.1 = (G.piece I Λ l A y τ).proj.1) : x = y ∧ σ = τ := by
  obtain ⟨⟨p, hp⟩, b⟩ := x
  obtain ⟨⟨q, hq⟩, c⟩ := y
  cases b <;> cases c <;> simp only [piece, Bool.false_eq_true, if_false, if_true] at h
  · obtain ⟨rfl, rfl⟩ : p = q ∧ σ = τ := by
      refine (hΛ.chord_chord_fst hl hG hA hAm hp hq hσ hτ h).resolve_right ?_
      rintro ⟨hx, -⟩
      obtain ⟨c₁, hc₁, e₁⟩ := exists_chord hl.nodup (hA p hp)
      obtain ⟨c₂, hc₂, e₂⟩ := exists_chord hl.nodup (hA q hq)
      refine hcl c₁ hc₁ c₂ hc₂ ?_
      rcases e₁ with rfl | rfl <;> rcases e₂ with rfl | rfl <;>
        simpa only [cross_flip_left, cross_flip_right] using hx
    exact ⟨rfl, rfl⟩
  · exact (hΛ.chord_strand hl hG hA hAm hp hq hσ hτ h).elim
  · exact (hΛ.chord_strand hl hG hA hAm hq hp hτ hσ h.symm).elim
  · obtain ⟨rfl, rfl⟩ := hΛ.strand_strand hl hG hA hAm hAp hp hq hσ hτ h
    exact ⟨rfl, rfl⟩

end BandData.IsAdmissible

section Family

variable {Λs : ℝ → Layout (Fin G.numEdges)}
  (hsm : Layout.IsSmooth Λs) (hadm : ∀ s, G.IsAdmissible (Λs s) l)
  (hl : IsState (fun s => (G.sideSquare s : ℕ)) l)
include hsm hadm hl

/-- The curves of the chords and strands of a smooth family of admissible layouts are smooth. -/
lemma contDiff_curves (hG : IsBandGraph o G) {p : Port (Fin G.numEdges)} (hp : p ∈ ends l) :
    ContDiff ℝ ∞ (fun a : ℝ × ℝ => G.chordCurve (Λs a.1) p (mate l p) a.2) ∧
      ContDiff ℝ ∞ fun a : ℝ × ℝ => G.strandCurve (Λs a.1) l p.1 a.2 := by
  have hy : ∀ u : Port (Fin G.numEdges),
      ContDiff ℝ ∞ fun a : ℝ × ℝ => G.portHeight (Λs a.1) u := fun u =>
    contDiff_const.mul (contDiff_const.mul ((hsm.pos u.1).comp contDiff_fst))
  have hcw : ∀ u ∈ ends l, ContDiff ℝ ∞ fun a : ℝ × ℝ => circleWidth (G.portHeight (Λs a.1) u) :=
    fun u hu => contDiff_iff_contDiffAt.2 fun a =>
      ContDiffAt.comp (g := circleWidth) a
        (contDiffAt_circleWidth ((hadm a.1).abs_portHeight_le hG hu)) (hy u).contDiffAt
  have hfoot : ∀ u ∈ ends l, ContDiff ℝ ∞ fun a : ℝ × ℝ => G.foot (Λs a.1) u := fun u hu => by
    have e : (fun a : ℝ × ℝ => G.foot (Λs a.1) u) = fun a =>
        circleWidth (G.portHeight (Λs a.1) u) • sideVec (G.sideDir (side u)) +
          G.portHeight (Λs a.1) u • sideVec (G.sideDir (side u) + 1) := funext fun a => by
      rw [foot, footPoint, quarterTurn_eq]; simp
    rw [e]
    exact ((hcw u hu).smul contDiff_const).add ((hy u).smul contDiff_const)
  have hnorm : ∀ u ∈ ends l, ContDiff ℝ ∞ fun a : ℝ × ℝ =>
      ‖G.foot (Λs a.1) (mate l u) - G.foot (Λs a.1) u‖ := fun u hu =>
    ((hfoot _ (hl.mate_spec hu).1).sub (hfoot u hu)).norm ℝ fun a =>
      sub_ne_zero.2 ((hadm a.1).chordData hl hG hu).ne.symm
  have hr : ∀ r, ContDiff ℝ ∞ fun a : ℝ × ℝ => (Λs a.1).radius r := fun r =>
    (hsm.radius r).comp contDiff_fst
  constructor
  · obtain ⟨hq, -⟩ := hl.mate_spec hp
    have hs : ContDiff ℝ ∞ fun a : ℝ × ℝ => pieceTime (-(Λs a.1).radius p)
        (1 + (Λs a.1).radius (mate l p)) ((Λs a.1).radius p) ((Λs a.1).radius (mate l p)) a.2 :=
      contDiff_pieceTime.comp ((hr _).neg.prodMk ((contDiff_const.add (hr _)).prodMk
        ((hr _).prodMk ((hr _).prodMk contDiff_snd))))
    have hcut : ∀ {f g : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → (∀ a, g a ≠ 0) →
        ContDiff ℝ ∞ fun a => turnCutoff (f a / g a) := fun {f g} hf hg h0 => by
      unfold turnCutoff
      exact smoothTransition.contDiff.comp ((contDiff_const.mul (hf.div hg h0)).add contDiff_const)
    have h₁ := hcut hs (hr p) fun a => ((hadm a.1).radius_pos p hp).ne'
    have h₂ := hcut ((contDiff_const (c := (1 : ℝ))).sub hs) (hr (mate l p))
      fun a => ((hadm a.1).radius_pos _ hq).ne'
    have hD := hnorm p hp
    have ha := hfoot p hp
    have hb := hfoot _ hq
    simp only [chordCurve, chordPath]
    exact ((ha.add (hs.smul (hb.sub ha))).add
      ((hs.mul (contDiff_const.sub h₁)).smul (((hD.smul contDiff_const).neg).sub (hb.sub ha)))).add
      (((hs.sub contDiff_const).mul (contDiff_const.sub h₂)).smul
        ((hD.smul contDiff_const).sub (hb.sub ha)))
  · exact contDiff_strandCurve hsm hadm hl hG hp

omit [TopologicalSpace F] [FiniteDimensional ℝ E] hadm hl in
/-- The heights on a chord of a smooth family of layouts are smooth. -/
lemma contDiff_chordHeight (p : Port (Fin G.numEdges)) {c : ℝ × ℝ → Plane}
    (hc : ContDiff ℝ ∞ c) : ContDiff ℝ ∞ fun a => G.chordHeight (Λs a.1) p (c a) :=
  ((hsm.base p.1).comp contDiff_fst).add
    ((smoothTransition.contDiff.comp (contDiff_const.sub (hc.norm_sq ℝ))).mul
      ((hsm.level p).comp contDiff_fst))

variable (hG : IsBandGraph o G) {A : Set (Port (Fin G.numEdges))} (hA : ∀ p ∈ A, p ∈ ends l)
include hG hA

omit hsm in
/-- A piece is continued by its successor. -/
lemma piece_next (hAp : ∀ p ∈ A, partner (mate l p) ∈ A) (x : A × Bool) (s τ : ℝ)
    (hτ : |τ| < 1 / 3) :
    G.piece I (Λs s) l A x (1 + τ) = G.piece I (Λs s) l A (G.pieceSucc l A hAp x) τ :=
  routedPiece_next (Ws := fun s => G.straightRouting (Λs s) l) hadm hl hG
    (fun s => (hadm s).isRouting_straight hl hG) hA hAp x s τ hτ

/-- The pieces of a smooth family of admissible layouts form a family of pieces. -/
theorem isPieceFamily (hAm : ∀ p ∈ ends l, p ∈ A ↔ mate l p ∉ A)
    (hAp : ∀ p ∈ A, partner (mate l p) ∈ A) (succ : Equiv.Perm (A × Bool))
    (hsucc : ∀ x, succ x = G.pieceSucc l A hAp x) :
    IsPieceFamily succ fun x a => G.piece I (Λs a.1) l A x a.2 :=
  isPieceFamily_routed (Ws := fun s => G.straightRouting (Λs s) l) hsm hadm hl hG
    (fun s => (hadm s).isRouting_straight hl hG)
    (fun _ hp => (contDiff_curves hsm hadm hl hG hp).1) hA
    (fun p hp => contDiff_chordHeight hsm p (contDiff_curves hsm hadm hl hG hp).1) hAm hAp succ
        hsucc

end Family

section Starts

variable (hl : IsState (fun s => (G.sideSquare s : ℕ)) l) {A : Set (Port (Fin G.numEdges))}
  (hA : ∀ p ∈ A, p ∈ ends l)
include hl hA

omit [IsManifold I ∞ F] [FiniteDimensional ℝ E] in
/-- The pieces of a direction cover the framed points of the diagram. -/
lemma BandData.IsAdmissible.iUnion_piece (hΛ : G.IsAdmissible Λ l)
    (hAm : ∀ p ∈ ends l, p ∈ A ↔ mate l p ∉ A) (hAp : ∀ p ∈ A, partner (mate l p) ∈ A) :
    ⋃ x : A × Bool, (fun τ => G.piece I Λ l A x τ) '' Icc 0 1 = G.supportSet I Λ l :=
  iUnion_routedPiece hl hA (W := G.straightRouting Λ l)
    (fun _ hp τ => hΛ.chordPoint_mate hl hp τ) hAm hAp

end Starts

variable (hG : IsBandGraph o G) (hl : IsState (fun s => (G.sideSquare s : ℕ)) l)
include hG hl

/-- An admissible layout gives a framed link. -/
theorem exists_link (hΛ : G.IsAdmissible Λ l) :
    ∃ L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval),
      L.support = G.supportSet I Λ l := by
  have hsm : Layout.IsSmooth fun _ : ℝ => Λ := ⟨fun _ => contDiff_const, fun _ => contDiff_const,
    fun _ => contDiff_const, fun _ => contDiff_const, contDiff_const⟩
  have hcur := fun p (hp : p ∈ ends l) => (contDiff_curves hsm (fun _ => hΛ) hl hG hp).1
  have h₁ : ∀ p ∈ ends l, ContDiff ℝ ∞ fun t : ℝ => G.chordCurve Λ p (mate l p) t := fun p hp => by
    have h := (hcur p hp).comp (contDiff_prodMk_right (𝕜 := ℝ) (n := ∞) (0 : ℝ))
    simpa only [Function.comp_def] using h
  have h₂ : ∀ p ∈ ends l, ContDiff ℝ ∞
      fun t : ℝ => G.chordHeight Λ p (G.chordCurve Λ p (mate l p) t) := fun p hp => by
    have h := (contDiff_chordHeight hsm p (hcur p hp)).comp
      (contDiff_prodMk_right (𝕜 := ℝ) (n := ∞) (0 : ℝ))
    simpa only [Function.comp_def] using h
  obtain ⟨L, hL, -⟩ := exists_routedLink (I := I) (W := G.straightRouting Λ l) hG hl hΛ
    (hΛ.isRouting_straight hl hG) h₁ h₂
  exact ⟨L, by rw [supportSet_eq_routedSet]; exact hL⟩

omit [TopologicalSpace F] hG hl in
/-- The straight interpolation of admissible layouts is admissible. -/
theorem BandData.IsAdmissible.interp {Λ' : Layout (Fin G.numEdges)} (h : G.IsAdmissible Λ l)
    (h' : G.IsAdmissible Λ' l) (s : ℝ) : G.IsAdmissible (Λ.interp Λ' s) l := by
  have c₀ := smoothTransition.nonneg s
  have c₁ := smoothTransition.le_one s
  have mix : ∀ {x y : ℝ} {S : Set ℝ}, Convex ℝ S → x ∈ S → y ∈ S →
      (1 - smoothTransition s) * x + smoothTransition s * y ∈ S := fun hS hx hy =>
    hS hx hy (sub_nonneg.2 c₁) c₀ (sub_add_cancel 1 _)
  refine ⟨fun p hp => ?_, fun p hp => mix (convex_Ioi 0) (h.radius_pos p hp) (h'.radius_pos p hp),
    fun p hp => mix (convex_Iic _) (h.radius_le p hp) (h'.radius_le p hp),
    fun p hp q hq e hlt => ?_, fun c hc => by simp [Layout.interp, h.base_eq c hc, h'.base_eq c hc],
    fun c hc => by simp [Layout.interp, h.level_eq c hc, h'.level_eq c hc],
    fun p hp => mix (convex_Ioo 0 1) (h.base_mem p hp) (h'.base_mem p hp),
    fun p hp => ?_, mix (convex_Ioi 0) h.scale_pos h'.scale_pos,
    h.order.imp₂ (fun x y hx hy hc => ?_) h'.order⟩
  · exact abs_le.2 (mix (convex_Icc (-(1 / 2)) (1 / 2)) (abs_le.1 (h.pos_le p hp))
      (abs_le.1 (h'.pos_le p hp)))
  · have := mix (convex_Ioi 0) (sub_pos.2 (h.separated p hp q hq e hlt))
      (sub_pos.2 (h'.separated p hp q hq e hlt))
    simp only [mem_Ioi] at this
    simp only [Layout.interp]
    linarith
  · have := mix (convex_Ioo 0 1) (h.top_mem p hp) (h'.top_mem p hp)
    simp only [Layout.interp]
    convert this using 1
    ring
  · obtain ⟨a, b⟩ := hx hc
    obtain ⟨a', b'⟩ := hy hc
    refine ⟨?_, ?_⟩
    · have := mix (convex_Ici 0) (sub_nonneg.2 a) (sub_nonneg.2 a')
      simp only [mem_Ici] at this
      simp only [Layout.interp]
      linarith
    · have := mix (convex_Ioi 0) (sub_pos.2 b) (sub_pos.2 b')
      simp only [mem_Ioi] at this
      simp only [Layout.interp]
      linarith

/-- Two admissible layouts of a diagram give isotopic links. -/
theorem isIsotopic_of_isAdmissible [T2Space F] {Λ' : Layout (Fin G.numEdges)}
    (hΛ : G.IsAdmissible Λ l) (hΛ' : G.IsAdmissible Λ' l)
    {L L' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)}
    (hL : L.support = G.supportSet I Λ l) (hL' : L'.support = G.supportSet I Λ' l) :
    L.IsIsotopic L' := by
  have hsm := Layout.isSmooth_interp Λ Λ'
  have hcur := fun p (hp : p ∈ ends l) => (contDiff_curves hsm (hΛ.interp hΛ') hl hG hp).1
  refine isIsotopic_of_isRouting (Ws := fun s => G.straightRouting (Λ.interp Λ' s) l) hsm
    (hΛ.interp hΛ') hl hG (fun s => (hΛ.interp hΛ' s).isRouting_straight hl hG) hcur
    (fun p hp => contDiff_chordHeight hsm p (hcur p hp)) ?_ ?_
  · rw [hL, Layout.interp_zero, supportSet_eq_routedSet]
  · rw [hL', Layout.interp_one, supportSet_eq_routedSet]

end Canon.Skein.BandModel
