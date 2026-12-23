import Canon.Other.Proofs.Lemmas.Skein.BandModel.BandCoord
import Canon.Other.Proofs.Lemmas.Skein.BandModel.ConnectedLoop
import Canon.Other.Proofs.Lemmas.Skein.Bullock.PlanarKnot
import Canon.Other.Proofs.Lemmas.Skein.BandModel.CrossinglessShadow

/-!
# A small circle in a band

If the two chords of a part of a crossingless diagram join two strands of one band at either end,
they form a circle in that band. The diagram then has the skein of the rest of it times a scalar,
since the circle and the rest have disjoint shadows and the circle bounds a disc.
-/

noncomputable section

open Set Function Real Canon.ChordCalculus
open scoped Manifold ContDiff

namespace Canon.ChordCalculus

/-- A part of a list of chords without repeated ends has the same mates. -/
lemma mate_eq_of_subset {β : Type*} {l n : List (Port β × Port β)} (hl : (ends l).Nodup)
    (hn : (ends n).Nodup) (hsub : ∀ c ∈ n, c ∈ l) {p : Port β} (hp : p ∈ ends n) :
    mate l p = mate n p := by
  obtain ⟨c, hc, h⟩ := exists_chord hn hp
  obtain ⟨m₁, m₂⟩ := mate_of_mem hl (hsub c hc)
  rcases h with rfl | rfl
  exacts [m₁, m₂]

end Canon.ChordCalculus

namespace Canon.Skein.BandModel

open BandData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : ManifoldOrientation I F} {G : BandData F} {Λ : Layout (Fin G.numEdges)}
  {l₁ l₂ : List (Port (Fin G.numEdges) × Port (Fin G.numEdges))}

section Split

variable (hl₁ : IsState G.sideDisc l₁) (hl₂ : IsState G.sideDisc l₂)
  (hl : IsState G.sideDisc (l₁ ++ l₂))
include hl₁ hl₂ hl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- The framed points of a diagram are those of its two parts. -/
lemma BandData.supportSet_append :
    G.supportSet I Λ (l₁ ++ l₂) = G.supportSet I Λ l₁ ∪ G.supportSet I Λ l₂ := by
  have part : ∀ n, IsState G.sideDisc n → (∀ c ∈ n, c ∈ l₁ ++ l₂) →
      ⋃ p ∈ ends n, (G.chordPoint I Λ (l₁ ++ l₂) p '' Icc 0 1 ∪
        G.strandPoint I Λ (l₁ ++ l₂) p.1 '' Icc 0 1) = G.supportSet I Λ n := by
    intro n hn hsub
    refine iUnion₂_congr fun p hp => ?_
    have hm := mate_eq_of_subset hl.nodup hn.nodup hsub hp
    have hb := fun b => mate_eq_of_subset hl.nodup hn.nodup hsub (G.mem_both hn hp b)
    rw [chordPoint_congr (Λ' := Λ) rfl rfl rfl rfl hm rfl rfl,
      strandPoint_congr (Λ' := Λ) (l := n) rfl rfl rfl fun b => by simp only [speed, hb b]]
  rw [← part l₁ hl₁ fun c hc => List.mem_append_left _ hc,
    ← part l₂ hl₂ fun c hc => List.mem_append_right _ hc]
  simp only [supportSet, ends_append, List.mem_append, iUnion_or, iUnion_union_distrib]
  exact union_union_union_comm ..

/-- Two parts of a crossingless diagram have disjoint shadows. -/
lemma BandData.IsAdmissible.disjoint_shadow (hΛ : G.IsAdmissible Λ (l₁ ++ l₂))
    (hG : IsBandGraph o G) (hcl : IsCrossingless G.sidePos (l₁ ++ l₂)) :
    Disjoint ((fun x => x.proj.1) '' G.supportSet I Λ l₁)
      ((fun x => x.proj.1) '' G.supportSet I Λ l₂) := by
  obtain ⟨A₁, hA₁, hAm₁, hAp₁⟩ := hl₁.exists_starts
  obtain ⟨A₂, hA₂, hAm₂, hAp₂⟩ := hl₂.exists_starts
  have hm₁ : ∀ p ∈ ends l₁, mate (l₁ ++ l₂) p = mate l₁ p := fun p hp =>
    mate_eq_of_subset hl.nodup hl₁.nodup (fun c hc => List.mem_append_left _ hc) hp
  have hm₂ : ∀ p ∈ ends l₂, mate (l₁ ++ l₂) p = mate l₂ p := fun p hp =>
    mate_eq_of_subset hl.nodup hl₂.nodup (fun c hc => List.mem_append_right _ hc) hp
  have hnd : (ends l₁ ++ ends l₂).Nodup := ends_append l₁ l₂ ▸ hl.nodup
  have hdisj := List.disjoint_of_nodup_append hnd
  have hA : ∀ p ∈ A₁ ∪ A₂, p ∈ ends (l₁ ++ l₂) := by
    rintro p (h | h) <;> rw [ends_append, List.mem_append]
    exacts [.inl (hA₁ p h), .inr (hA₂ p h)]
  have hAm : ∀ p ∈ ends (l₁ ++ l₂), p ∈ A₁ ∪ A₂ ↔ mate (l₁ ++ l₂) p ∉ A₁ ∪ A₂ := by
    intro p hp
    rw [ends_append, List.mem_append] at hp
    rcases hp with hp | hp
    · have hq := (hl₁.mate_spec hp).1
      have h₁ : p ∉ A₂ := fun h => hdisj hp (hA₂ p h)
      have h₂ : mate l₁ p ∉ A₂ := fun h => hdisj hq (hA₂ _ h)
      simpa [hm₁ p hp, h₁, h₂] using hAm₁ p hp
    · have hq := (hl₂.mate_spec hp).1
      have h₁ : p ∉ A₁ := fun h => hdisj (hA₁ p h) hp
      have h₂ : mate l₂ p ∉ A₁ := fun h => hdisj (hA₁ _ h) hq
      simpa [hm₂ p hp, h₁, h₂] using hAm₂ p hp
  have hAp : ∀ p ∈ A₁ ∪ A₂, partner (mate (l₁ ++ l₂) p) ∈ A₁ ∪ A₂ := by
    rintro p (h | h)
    · rw [hm₁ p (hA₁ p h)]
      exact .inl (hAp₁ p h)
    · rw [hm₂ p (hA₂ p h)]
      exact .inr (hAp₂ p h)
  -- the pieces of one part, in the whole diagram
  have hrep : ∀ n, n.Sublist (l₁ ++ l₂) → IsState G.sideDisc n →
      ∀ B : Set (Port (Fin G.numEdges)), B ⊆ A₁ ∪ A₂ → (∀ p ∈ B, p ∈ ends n) →
      (∀ p ∈ ends n, p ∈ B ↔ mate n p ∉ B) → (∀ p ∈ B, partner (mate n p) ∈ B) →
      ∀ x ∈ G.supportSet I Λ n, ∃ a : ↥(A₁ ∪ A₂) × Bool, a.1.1 ∈ B ∧ ∃ τ ∈ Ico (0 : ℝ) 1,
        x = G.piece I Λ (l₁ ++ l₂) (A₁ ∪ A₂) a τ := by
    intro n hsub hn B hBA hB hBm hBp x hx
    have hΛn := hΛ.sublist hsub
    rw [← hΛn.iUnion_piece hn hB hBm hBp] at hx
    obtain ⟨y, τ, hτ, rfl⟩ := mem_iUnion.1 hx
    have hpiece : ∀ (z : B × Bool) t,
        G.piece I Λ n B z t = G.piece I Λ (l₁ ++ l₂) (A₁ ∪ A₂) (⟨z.1, hBA z.1.2⟩, z.2) t := by
      rintro ⟨⟨p, hp⟩, b⟩ t
      have hm := fun {u} => mate_eq_of_subset hl.nodup hn.nodup hsub.subset (p := u)
      have hq := (hn.mate_spec (hB p hp)).1
      cases b <;> simp only [piece, chordPoint, strandPoint, strandCurve, speed, hm (hB p hp),
        hm (G.mem_both hn hq false), hm (G.mem_both hn hq true), Bool.false_eq_true, if_false,
        if_true]
    rcases hτ.2.lt_or_eq with h1 | rfl
    · exact ⟨(⟨y.1, hBA y.1.2⟩, y.2), y.1.2, τ, ⟨hτ.1, h1⟩, hpiece y τ⟩
    · have := piece_next (I := I) (Λs := fun _ => Λ) (fun _ => hΛn) hn hG hB hBp y 0 0 (by norm_num)
      rw [add_zero] at this
      exact ⟨(⟨_, hBA (G.pieceSucc n B hBp y).1.2⟩, _), (G.pieceSucc n B hBp y).1.2, 0, by simp,
        this.trans (hpiece _ 0)⟩
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
  obtain ⟨a, ha, σ, hσ, rfl⟩ := hrep l₁ (List.sublist_append_left _ _) hl₁ A₁ subset_union_left
    hA₁ hAm₁ hAp₁ x hx
  obtain ⟨b, hb, τ, hτ, rfl⟩ := hrep l₂ (List.sublist_append_right _ _) hl₂ A₂ subset_union_right
    hA₂ hAm₂ hAp₂ y hy
  obtain ⟨rfl, -⟩ := hΛ.piece_fst_injective hl hG hA hAm hAp hcl hτ hσ e
  exact hdisj (hA₁ _ ha) (hA₂ _ hb)

/-- When a simple closed curve runs over the shadow of the first part of a crossingless diagram,
the skein is that of the flat curve times that of the second part. -/
theorem diagramSkein_append_of_shadow [T2Space F] (R : Type*) [CommRing R] (A : Rˣ)
    (hΛ : G.IsAdmissible Λ (l₁ ++ l₂)) (hG : IsBandGraph o G)
    (hcl : IsCrossingless G.sidePos (l₁ ++ l₂)) {γ : SimpleClosedCurve I F}
    (hγ : γ.range = (fun x => x.proj.1) '' G.supportSet I Λ l₁) :
    diagramSkein o R A G (l₁ ++ l₂) =
      SkeinAlgebra.mk o R A γ.flatLift * diagramSkein o R A G l₂ := by
  have hΛ₂ := hΛ.sublist (List.sublist_append_right l₁ l₂)
  obtain ⟨L, hL⟩ := exists_link (I := I) hG hl hΛ
  obtain ⟨L₂, hL₂⟩ := exists_link (I := I) hG hl₂ hΛ₂
  rw [diagramSkein_eq o R A hG hl hΛ hL, diagramSkein_eq o R A hG hl₂ hΛ₂ hL₂]
  refine SkeinAlgebra.mk_eq_mul_of_shadowPoints_eq o R A (hΛ.isVerticallyFramed hL)
    (injective_projection_of_isCrossingless hG hΛ hl hL hcl) (hΛ₂.isVerticallyFramed hL₂)
    (injective_projection_of_isCrossingless hG hΛ₂ hl₂ hL₂ fun x hx y hy =>
      hcl x (List.mem_append_right _ hx) y (List.mem_append_right _ hy)) γ ?_ ?_
  · rw [FramedLink.shadowPoints_eq_image, hL₂, hγ]
    exact hΛ.disjoint_shadow hl₁ hl₂ hl hG hcl
  · rw [FramedLink.shadowPoints_eq_image, FramedLink.shadowPoints_eq_image, hL, hL₂, hγ,
      supportSet_append hl₁ hl₂ hl, image_union]

end Split

/-- A chord at the start of a band, where it is not further across the band than its lower strand,
is no further along the band than the turn into that strand. -/
lemma BandData.IsAdmissible.bandCoord_zero_le
    {l : List (Port (Fin G.numEdges) × Port (Fin G.numEdges))} (hΛ : G.IsAdmissible Λ l)
    (hl : IsState G.sideDisc l) (hG : IsBandGraph o G) {p : Port (Fin G.numEdges)}
    (hp : p ∈ ends l) (hb : p.2 = false) (hside : side (mate l p) = side p)
    (hlt : Λ.pos (mate l p).1 < Λ.pos p.1) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hle : G.bandCoord (side p) (G.chordCurve Λ p (mate l p) τ) 1 ≤ Λ.pos (mate l p).1) :
    G.bandCoord (side p) (G.chordCurve Λ p (mate l p) τ) 0 ≤
      circleWidth (G.width * Λ.pos (mate l p).1) - 1 + G.speed Λ l (mate l p) := by
  obtain ⟨hq, -, hne, -⟩ := hl.mate_spec hp
  have hcases := hΛ.quarterTurn_chordCurve_cases hl hG hp hside hτ
  have hsep := hΛ.lt_abs_sub_portHeight hq hp hne hside
  obtain ⟨r, b⟩ := p
  obtain rfl : b = false := hb
  obtain ⟨u, hu⟩ : ∃ u, mate l (r, false) = (u, false) :=
    ⟨_, Prod.ext rfl (Prod.mk.inj hside).2⟩
  have hw := hG.width_pos
  simp only [hu, bandCoord, side, portHeight, cond_false, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_mul] at hcases hsep hle hlt ⊢
  rw [div_le_iff₀ hw, mul_comm] at hle
  have hpos : 0 < G.width * Λ.pos r - G.width * Λ.pos u := by nlinarith
  rw [abs_of_pos hpos] at hsep
  rcases hcases with ⟨s, ⟨s₀, s₁⟩, e₀, e₁⟩ | ⟨v, rfl | rfl, h₀, h₁⟩
  · obtain rfl : s = 1 := by nlinarith
    have := (hΛ.speed_mem hl hG (hu ▸ hq)).1
    linarith
  · have := (hΛ.speed_mem hl hG hp).2
    have := hΛ.radius_pos _ hp
    have := hΛ.radius_pos _ (hu ▸ hq)
    simp only [cond_false, one_mul] at h₁
    linarith [(abs_le.1 h₁).1]
  · simp only [cond_false, one_mul] at h₀
    linarith [(abs_le.1 h₀).2]

/-- Two strands of one band joined by chords at both ends carry a simple closed curve whose flat
lift is a scalar. -/
theorem exists_circle_of_band [T2Space F] (hE : Module.finrank ℝ E = 2) (R : Type*) [CommRing R]
    (A : Rˣ) (hG : IsBandGraph o G)
    {n : List (Port (Fin G.numEdges) × Port (Fin G.numEdges))}
    (hΛ : G.IsAdmissible Λ n) (hn : IsState G.sideDisc n) (hcl : IsCrossingless G.sidePos n)
    {e : Fin G.numEdges} {i j : ℕ} (hij : i < j)
    (hends : ∀ p, p ∈ ends n ↔ p.1 = (e, i) ∨ p.1 = (e, j))
    (hm₀ : mate n ((e, j), false) = ((e, i), false))
    (hm₁ : mate n ((e, i), true) = ((e, j), true)) :
    ∃ γ : SimpleClosedCurve I F, γ.range = (fun x => x.proj.1) '' G.supportSet I Λ n ∧
      ∃ x : R, SkeinAlgebra.mk o R A γ.flatLift = x • 1 := by
  set P : Port (Fin G.numEdges) := ((e, i), false)
  set Q : Port (Fin G.numEdges) := ((e, j), false)
  set P' : Port (Fin G.numEdges) := ((e, i), true)
  set Q' : Port (Fin G.numEdges) := ((e, j), true)
  have eP : P ∈ ends n := (hends P).2 (.inl rfl)
  have eQ : Q ∈ ends n := (hends Q).2 (.inr rfl)
  have eP' : P' ∈ ends n := (hends P').2 (.inl rfl)
  have eQ' : Q' ∈ ends n := (hends Q').2 (.inr rfl)
  have hmP : mate n P = Q := by rw [← hm₀, (hn.mate_spec eQ).2.1]
  have hmQ' : mate n Q' = P' := by rw [← hm₁, (hn.mate_spec eP').2.1]
  set B : Set (Port (Fin G.numEdges)) := {Q, P'}
  have hB : ∀ p ∈ B, p ∈ ends n := by rintro p (rfl | rfl) <;> assumption
  have hport : ∀ p ∈ ends n, p = P ∨ p = Q ∨ p = P' ∨ p = Q' := by
    rintro ⟨r, b⟩ hp
    rcases (hends _).1 hp with rfl | rfl <;> cases b <;> simp [P, Q, P', Q']
  have hBm : ∀ p ∈ ends n, p ∈ B ↔ mate n p ∉ B := by
    intro p hp
    rcases hport p hp with rfl | rfl | rfl | rfl <;>
      simp [B, hmP, hm₀, hm₁, hmQ', P, Q, P', Q', hij.ne, hij.ne']
  have hBp : ∀ p ∈ B, partner (mate n p) ∈ B := by
    rintro p (rfl | rfl) <;> simp [B, hm₀, hm₁, P, Q, P', Q', partner]
  have hBfin : Finite B := ((List.finite_toSet (ends n)).subset hB).to_subtype
  set succ : Equiv.Perm (B × Bool) :=
    Equiv.ofBijective (G.pieceSucc n B hBp) (bijective_pieceSucc hn hB hBp)
  set Pc : B × Bool → ℝ × ℝ → TangentBundle (I.prod 𝓘(ℝ)) (F × openUnitInterval) :=
    fun x a => G.piece I Λ n B x a.2
  have hfam : IsShadowFamily succ Pc :=
    hΛ.isShadowFamily hG hn hcl hB hBm hBp fun _ => rfl
  -- all four pieces form one cycle, which we enter on the strand at the place of `i`
  set r : B × Bool := (⟨Q, .inl rfl⟩, true)
  have hcyc : ∀ x, succ.SameCycle r x := by
    have e₁ : succ r = (⟨P', .inr rfl⟩, false) := by
      simp [succ, r, pieceSucc, hm₀, P', P, partner]
    have e₂ : succ (⟨P', .inr rfl⟩, false) = (⟨P', .inr rfl⟩, true) := by simp [succ, pieceSucc]
    have e₃ : succ (⟨P', .inr rfl⟩, true) = (⟨Q, .inl rfl⟩, false) := by
      simp [succ, pieceSucc, hm₁, Q', Q, partner]
    rintro ⟨⟨p, rfl | rfl⟩, _ | _⟩
    · exact ⟨3, by simp [zpow_ofNat, pow_succ, e₁, e₂, e₃]⟩
    · exact .refl _ _
    · exact ⟨1, by simpa using e₁⟩
    · exact ⟨2, by simp [zpow_ofNat, pow_succ, e₁, e₂]⟩
  obtain ⟨c, hc⟩ := hfam.exists_loopCurve r
  set N : ℝ := (minimalPeriod succ r : ℝ)
  have hN : 1 ≤ N := Nat.one_le_cast.2 (IsPieceFamily.minimalPeriod_pos succ r)
  set σ₀ : ℝ := 1 / (6 * N)
  have hu : SimpleClosedCurve.IsParameterChange fun t : ℝ => t + σ₀ :=
    ⟨contDiff_id.add contDiff_const, fun t => by simp, 1, .inl rfl, fun t => by push_cast; ring⟩
  set γ := c.reparam _ hu
  have hrange : γ.range = (fun x => x.proj.1) '' G.supportSet I Λ n := by
    rw [SimpleClosedCurve.range_reparam, hfam.range_loopCurve hc,
      ← hΛ.iUnion_piece hn hB hBm hBp, image_iUnion]
    simp only [show {q | succ.SameCycle r q} = univ from eq_univ_of_forall hcyc, mem_univ,
      iUnion_true, image_image, Pc]
  refine ⟨γ, hrange, ?_⟩
  have hw := hG.width_pos
  have hrP := hΛ.radius_pos P eP
  have hpos : G.width * Λ.pos (e, i) + 4 * (Λ.radius P + Λ.radius Q) < G.width * Λ.pos (e, j) := by
    have := hΛ.separated P eP Q eQ rfl hij
    simp only [P, Q] at this ⊢
    linarith
  obtain ⟨⟨σ0, σ1⟩, ⟨σ2, σ3⟩, c0, c1⟩ := hΛ.strand_bounds hn hG eP
  change 0 < G.speed Λ n P at σ0
  change G.speed Λ n P ≤ _ at σ1
  change 7 / 10 ≤ circleWidth (G.width * Λ.pos (e, i)) at c0
  change circleWidth (G.width * Λ.pos (e, i)) ≤ _ at c1
  set y₀ := Λ.pos (e, i)
  set σ := G.speed Λ n P
  set x₀ := circleWidth (G.width * y₀) - 1 + σ + σ / 6
  -- the band coordinates of the points of the circle
  let S : Set Plane := {x | x ∈ bandBox (G.length e) ∧ (x 1 ≤ y₀ →
    x 1 = y₀ ∨ x 0 ≤ circleWidth (G.width * y₀) - 1 + σ ∨ G.length e ≤ x 0)}
  have hchord : ∀ {p}, p ∈ ends n → (p = Q ∨ p = P') → ∀ τ ∈ Icc (0 : ℝ) 1,
      G.bandCoord (side p) (G.chordCurve Λ p (mate n p) τ) ∈ S ∧
      G.band e (G.bandCoord (side p) (G.chordCurve Λ p (mate n p) τ)) =
        G.disc (G.sideSquare (side p)) (G.chordCurve Λ p (mate n p) τ) := by
    intro p hp hp' τ hτ
    have hside : side (mate n p) = side p := by
      rcases hp' with rfl | rfl
      exacts [by rw [hm₀]; rfl, by rw [hm₁]; rfl]
    obtain ⟨hbox, hband, hend, -⟩ := hΛ.bandCoord_chordCurve hn hG hp hside hτ
    have he : p.1.1 = e := by rcases hp' with rfl | rfl <;> rfl
    rw [he] at hbox hband
    refine ⟨⟨hbox, fun hle => .inr ?_⟩, hband.symm⟩
    rcases hp' with rfl | rfl
    · left
      have := hΛ.bandCoord_zero_le hn hG hp rfl (by rw [hm₀]; rfl)
        (by
          rw [hm₀]
          show Λ.pos (e, i) < Λ.pos (e, j)
          nlinarith [hΛ.radius_pos Q hp])
        hτ (by rw [hm₀] at hle ⊢; exact hle)
      rw [hm₀] at this ⊢
      exact this
    · right
      simp only [P', if_true] at hend ⊢
      linarith
  have hstrand : ∀ k, (k = i ∨ k = j) → ∀ τ ∈ Icc (0 : ℝ) 1,
      G.strandCurve Λ n (e, k) τ ∈ S := by
    intro k hk τ hτ
    have hk' : ((e, k), false) ∈ ends n := (hends _).2 (by rcases hk with rfl | rfl <;> simp)
    have hbox := hΛ.strandCurve_mem hn hG hk' (τ := τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    refine ⟨hbox, fun hle => ?_⟩
    rcases hk with rfl | rfl
    · exact .inl (by simp [strandCurve, y₀])
    · simp [strandCurve, y₀] at hle
      nlinarith [hΛ.radius_pos Q eQ, mul_le_mul_of_nonneg_left hle hw.le]
  -- a plane curve over the circle
  let K : Set Plane := (fun τ => G.bandCoord (side Q) (G.chordCurve Λ Q (mate n Q) τ)) '' Icc 0 1 ∪
    (fun τ => G.bandCoord (side P') (G.chordCurve Λ P' (mate n P') τ)) '' Icc 0 1 ∪
    G.strandCurve Λ n (e, i) '' Icc 0 1 ∪ G.strandCurve Λ n (e, j) '' Icc 0 1
  have hKS : K ⊆ S := by
    rintro _ (((⟨τ, hτ, rfl⟩ | ⟨τ, hτ, rfl⟩) | ⟨τ, hτ, rfl⟩) | ⟨τ, hτ, rfl⟩)
    exacts [(hchord eQ (.inl rfl) τ hτ).1, (hchord eP' (.inr rfl) τ hτ).1,
      hstrand i (.inl rfl) τ hτ, hstrand j (.inr rfl) τ hτ]
  have hKc : IsCompact K := by
    have hcont : ∀ {p}, p ∈ ends n → Continuous (G.chordCurve Λ p (mate n p)) ∧
        Continuous (G.strandCurve Λ n p.1) := fun {p} hp => by
      obtain ⟨h₁, h₂⟩ := contDiff_curves (Λs := fun _ => Λ) ⟨fun _ => contDiff_const,
        fun _ => contDiff_const, fun _ => contDiff_const, fun _ => contDiff_const,
        contDiff_const⟩ (fun _ => hΛ) hn hG hp
      exact ⟨(h₁.continuous.comp (Continuous.prodMk_right (0 : ℝ)) : _),
        (h₂.continuous.comp (Continuous.prodMk_right (0 : ℝ)) : _)⟩
    exact (((isCompact_Icc.image ((G.continuous_bandCoord _).comp (hcont eQ).1)).union
      (isCompact_Icc.image ((G.continuous_bandCoord _).comp (hcont eP').1))).union
      (isCompact_Icc.image (hcont eP).2)).union (isCompact_Icc.image (hcont eQ).2)
  have hKmem : ∀ t, ∃ x ∈ K, G.band e x = γ t := by
    intro t
    obtain ⟨z, hz, hzt⟩ : γ t ∈ (fun x => x.proj.1) '' G.supportSet I Λ n := hrange ▸ ⟨t, rfl⟩
    rw [← hzt]
    rw [← hΛ.iUnion_piece hn hB hBm hBp] at hz
    obtain ⟨⟨⟨p, hp⟩, b⟩, τ, hτ, rfl⟩ := mem_iUnion.1 hz
    have hτ' : 1 - τ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    rcases hp with rfl | rfl <;> cases b <;> simp only
        [piece, Bool.false_eq_true, if_false, if_true]
    · exact ⟨_, .inl (.inl (.inl ⟨τ, hτ, rfl⟩)), (hchord eQ (.inl rfl) τ hτ).2⟩
    · rw [hm₀]
      exact ⟨_, .inl (.inr ⟨τ, hτ, rfl⟩), rfl⟩
    · exact ⟨_, .inl (.inl (.inr ⟨τ, hτ, rfl⟩)), (hchord eP' (.inr rfl) τ hτ).2⟩
    · rw [hm₁]
      exact ⟨_, .inr ⟨1 - τ, hτ', rfl⟩, rfl⟩
  choose k hk hkγ using hKmem
  have hkc : Continuous k := by
    have := isCompact_iff_compactSpace.1 hKc
    have hemb : Topology.IsClosedEmbedding (fun x : K => G.band e x) := by
      refine Continuous.isClosedEmbedding ?_ fun x y h => Subtype.ext <|
        (hG.band_patch e).injOn (hKS x.2).1 (hKS y.2).1 h
      exact ((hG.band_patch e).smooth.continuousOn.mono fun x hx => (hKS hx).1).domRestrict
    refine continuous_subtype_val.comp (hemb.toIsEmbedding.continuous_iff.2 (?_ :
      Continuous ((fun x : K => G.band e x) ∘ fun t => (⟨k t, hk t⟩ : K))))
    rw [show (fun x : K => G.band e x) ∘ (fun t => (⟨k t, hk t⟩ : K)) = γ from funext hkγ]
    exact γ.contMDiff_toFun.continuous
  -- the affine coordinates about the core
  have hNσ : 0 < σ * N := mul_pos σ0 (by linarith)
  let g : Plane → Plane := affineFrame !₂[x₀, y₀] !₂[σ * N, 0] !₂[0, 1]
  let cp : ℝ → Plane := fun t => !₂[(k t 0 - x₀) / (σ * N), k t 1 - y₀]
  have hgc : ∀ t, g (cp t) = k t := fun t => by
    ext m
    fin_cases m <;> simp [g, cp, affineFrame]
    field_simp
    ring
  set a₁ := (-(1 / 2) - x₀) / (σ * N)
  set b₁ := (G.length e + 1 / 2 - x₀) / (σ * N)
  have hgmaps : MapsTo g (rectangle a₁ b₁ (-1 - y₀) (1 - y₀)) (bandBox (G.length e)) := by
    rintro p ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    rw [div_lt_iff₀ hNσ] at h₁
    rw [lt_div_iff₀ hNσ] at h₂
    refine ⟨?_, ?_, abs_lt.2 ⟨?_, ?_⟩⟩ <;> simp [g, affineFrame] <;> linarith
  have hcpU : ∀ t, cp t ∈ rectangle a₁ b₁ (-1 - y₀) (1 - y₀) := fun t => by
    obtain ⟨h₁, h₂, h₃⟩ := (hKS (hk t)).1
    obtain ⟨h₃, h₄⟩ := abs_lt.1 h₃
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [cp, Matrix.cons_val_zero, Matrix.cons_val_one, a₁, b₁]
    · exact div_lt_div_of_pos_right (by linarith) hNσ
    · exact div_lt_div_of_pos_right (by linarith) hNσ
    · linarith
    · linarith
  have hdet : area !₂[σ * N, 0] !₂[0, 1] = σ * N := by simp [area]
  have hf : IsPositivePatch o (rectangle a₁ b₁ (-1 - y₀) (1 - y₀)) (G.band e ∘ g) :=
    (hG.band_patch e).comp (isOpen_bandBox _) (isOpen_rectangle ..)
      (contDiff_affineFrame _ _ _).contDiffOn hgmaps
      (injective_affineFrame (hdet.trans_ne hNσ.ne')).injOn fun p _ => by
        rw [det_fderiv_affineFrame, hdet]
        exact hNσ
  set a₀ := 1 / (12 * N)
  have ha₀ : 0 < a₀ := by positivity
  have hcore : ∀ t, |t| ≤ a₀ → cp t = !₂[t, 0] := by
    intro t ht
    obtain ⟨t₁, t₂⟩ := abs_le.1 ht
    have e1 : N * a₀ = 1 / 12 := by simp only [a₀]; field_simp
    have e2 : N * σ₀ = 1 / 6 := by simp only [σ₀]; field_simp
    have hlo : 0 ≤ N * (t + σ₀) := by nlinarith
    have hhi : N * (t + σ₀) ≤ 1 / 3 := by nlinarith
    have hγt : γ t = G.band e (G.strandCurve Λ n (e, i) (N * (t + σ₀))) := by
      show c (t + σ₀) = _
      rw [hc, hfam.shadowPath_eq r ⟨by linarith, by linarith⟩]
      simp [Pc, r, piece, hm₀, strandPoint, verticalPoint_fst, P]
    have hk' : k t = G.strandCurve Λ n (e, i) (N * (t + σ₀)) :=
      (hG.band_patch e).injOn (hKS (hk t)).1
        (hstrand i (.inl rfl) _ ⟨hlo, by linarith⟩).1 ((hkγ t).trans hγt)
    simp only [cp, hk', strandCurve, pieceTime_start _ _ _ _ hhi]
    ext m
    have hne : G.speed Λ n ((e, i), false) ≠ 0 := σ0.ne'
    fin_cases m <;> simp [x₀, y₀, σ, σ₀, P]
    field_simp
    ring
  have hside : ∀ t, |cp t 0| ≤ a₀ → cp t 1 ≤ 0 → ∃ m : ℤ, |t - m| ≤ a₀ := by
    intro t h₀ h₁
    have hS := (hKS (hk t)).2 (by simp [cp] at h₁; linarith)
    have e1 : σ * N * a₀ = σ / 12 := by simp only [a₀]; field_simp
    have h₀' : |k t 0 - x₀| ≤ σ / 12 := by
      rw [← e1]
      simp only [cp, Matrix.cons_val_zero, abs_div, abs_of_pos hNσ, div_le_iff₀ hNσ] at h₀
      linarith
    obtain ⟨h₂, h₃⟩ := abs_le.1 h₀'
    have := hG.one_le_length e
    have hy : k t 1 = y₀ := by
      rcases hS with h | h | h
      · exact h
      · simp only [x₀] at h₂; linarith
      · simp only [x₀] at h₃; linarith
    have hs : |cp t 0| ≤ a₀ := h₀
    have heq : γ t = γ (cp t 0) := by
      rw [← hkγ t, ← hkγ (cp t 0), ← hgc t, ← hgc (cp t 0), hcore _ hs]
      congr 2
      ext m
      fin_cases m <;> simp [cp, hy]
    obtain ⟨m, hm⟩ := γ.injective_mod t (cp t 0) heq
    exact ⟨-m, by push_cast; rw [sub_neg_eq_add, ← hm]; exact hs⟩
  obtain ⟨κ, hκ⟩ := mk_flatLift_isFramingMultiple_of_rectangle (R := R) (A := A) hE hf γ
    (c := cp) (by fun_prop) hcpU (fun t => by rw [comp_apply, hgc, hkγ]) ha₀ hcore hside
  exact ⟨_, hκ.trans (smul_smul _ _ _)⟩

/-- When the other ends of a turn of a crossingless diagram are joined, the diagram has the skein
of the rest times a scalar. -/
theorem exists_diagramSkein_turn_circle [T2Space F] (hE : Module.finrank ℝ E = 2) (R : Type*)
    [CommRing R] (A : Rˣ) (hG : IsBandGraph o G) {a b : Port (Fin G.numEdges)}
    {c : Port (Fin G.numEdges) × Port (Fin G.numEdges)}
    {r : List (Port (Fin G.numEdges) × Port (Fin G.numEdges))}
    (hl : IsState G.sideDisc ((a, b) :: c :: r)) (hr : IsState G.sideDisc r)
    (hc : c = (partner a, partner b) ∨ c = (partner b, partner a)) (hab : side a = side b)
    (hcl : IsCrossingless G.sidePos ((a, b) :: c :: r)) :
    ∃ x : R, diagramSkein o R A G ((a, b) :: c :: r) = x • diagramSkein o R A G r := by
  have hΛ := hG.isAdmissible_rankLayout hl
  set Λ := G.rankLayout ((a, b) :: c :: r)
  set n := [(a, b), c]
  have hsub : n.Sublist ((a, b) :: c :: r) :=
    ((List.nil_sublist r).cons_cons _).cons_cons _
  have hn : IsState G.sideDisc n := by
    refine ⟨hl.nodup.sublist (hsub.flatMap fun x => [x.1, x.2]), fun p hp => ?_,
      fun d hd => hl.disc_eq d (hsub.subset hd)⟩
    simp only [n, ends_cons, ends_nil, List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
    rcases hc with rfl | rfl <;> rcases hp with rfl | rfl | rfl | rfl <;> simp [partner]
  have hcln : IsCrossingless G.sidePos n := fun x hx y hy =>
    hcl x (hsub.subset hx) y (hsub.subset hy)
  have hΛn := hΛ.sublist hsub
  obtain ⟨⟨e, i⟩, β⟩ := a
  obtain ⟨⟨e', j⟩, β'⟩ := b
  obtain ⟨rfl, rfl⟩ : e = e' ∧ β = β' := Prod.mk.inj hab
  have hne : i ≠ j := fun h => fst_ne_snd hl.nodup List.mem_cons_self (by rw [h])
  obtain ⟨hm₁, hm₂⟩ := mate_of_mem hn.nodup (c := (((e, i), β), ((e, j), β))) (by simp [n])
  obtain ⟨hm₃, hm₄⟩ := mate_of_mem hn.nodup (c := c) (by simp [n])
  -- the smaller of the two places first
  obtain ⟨i', j', hij, hend, h₀, h₁⟩ : ∃ i' j', i' < j' ∧
      (∀ p, p ∈ ends n ↔ p.1 = (e, i') ∨ p.1 = (e, j')) ∧
      mate n ((e, j'), false) = ((e, i'), false) ∧ mate n ((e, i'), true) = ((e, j'), true) := by
    have hends : ∀ p, p ∈ ends n ↔ p.1 = (e, i) ∨ p.1 = (e, j) := by
      rintro ⟨⟨f, k⟩, γ⟩
      simp only [n, ends_cons, ends_nil, List.mem_cons, List.not_mem_nil, or_false]
      rcases hc with rfl | rfl <;> simp [partner] <;> cases β <;> cases γ <;> simp <;> tauto
    rcases lt_or_gt_of_ne hne with h | h
    · refine ⟨i, j, h, hends, ?_, ?_⟩ <;> rcases hc with rfl | rfl <;> cases β <;>
        simp_all [partner]
    · refine ⟨j, i, h, fun p => (hends p).trans or_comm, ?_, ?_⟩ <;> rcases hc with rfl | rfl <;>
        cases β <;> simp_all [partner]
  obtain ⟨γ, hγ, x, hx⟩ := exists_circle_of_band hE R A hG hΛn hn hcln hij hend h₀ h₁
  refine ⟨x, ?_⟩
  have := diagramSkein_append_of_shadow (l₁ := n) (l₂ := r) hn hr hl R A hΛ hG hcl hγ
  rw [hx, smul_mul_assoc, one_mul] at this
  exact this

end Canon.Skein.BandModel

end
