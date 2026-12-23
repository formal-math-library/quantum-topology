import Canon.Other.Proofs.Lemmas.Skein.BandModel.Realisation

/-!
# Heights over straight chords

The straight chords of a layout may be put at any smooth heights that depend on the chord and the
point of the square, provided the order of crossing chords is that of their levels: the links are
isotopic. In the turning layout the speed at a port does not depend on the chords, so diagrams on
the same ports have the same strands.
-/

noncomputable section

open Set Real Canon.ChordCalculus
open scoped ContDiff Manifold

namespace Canon.Skein.BandModel

variable {F : Type*} (G : BandData F)

namespace BandData

/-- The standard layout with the turns so short that the speed at a port is the same whatever
chord starts there. -/
def turnLayout (l : List (Port (Fin G.numEdges) × Port (Fin G.numEdges))) :
    Layout (Fin G.numEdges) :=
  { G.rankLayout l with
    radius := fun p => 4 * (G.rankLayout l).radius p ^ 2 /
      ‖G.foot (G.rankLayout l) (mate l p) - G.foot (G.rankLayout l) p‖ }

/-- The straight chords of a layout at given heights over the points of their squares. -/
def heightRouting (Λ : Layout (Fin G.numEdges))
    (l : List (Port (Fin G.numEdges) × Port (Fin G.numEdges)))
    (η : Port (Fin G.numEdges) → Plane → ℝ) : Routing (Fin G.numEdges) :=
  ⟨fun p => G.chordCurve Λ p (mate l p), fun p τ => η p (G.chordCurve Λ p (mate l p) τ)⟩

end BandData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : ManifoldOrientation I F} {G}
  {l l' : List (Port (Fin G.numEdges) × Port (Fin G.numEdges))} {Λ : Layout (Fin G.numEdges)}

open BandData

/-- The turning layout is admissible. -/
theorem IsBandGraph.isAdmissible_turnLayout (hG : IsBandGraph o G) (hl : IsState G.sideDisc l) :
    G.IsAdmissible (G.turnLayout l) l := by
  have h := hG.isAdmissible_rankLayout hl
  have hD : ∀ p ∈ ends l,
      4 * (G.rankLayout l).radius p < ‖G.foot (G.rankLayout l) (mate l p) -
        G.foot (G.rankLayout l) p‖ := fun p hp => by
    obtain ⟨hq, -, hne, -⟩ := hl.mate_spec hp
    have := h.far hG hp hq hne.symm (sideSquare_mate hl hp).symm le_rfl
    rw [zero_smul, add_zero] at this
    linarith [h.radius_pos _ hq]
  have hle : ∀ p ∈ ends l, (G.turnLayout l).radius p ≤ (G.rankLayout l).radius p := fun p hp => by
    have := h.radius_pos p hp
    have := hD p hp
    simp only [turnLayout]
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  refine ⟨h.pos_le, fun p hp => ?_, fun p hp => (hle p hp).trans (h.radius_le p hp),
    fun p hp q hq e hlt => lt_of_le_of_lt ?_ (h.separated p hp q hq e hlt), h.base_eq, h.level_eq,
    h.base_mem, h.top_mem, h.scale_pos, h.order⟩
  · have := h.radius_pos p hp
    have := hD p hp
    simp only [turnLayout]
    exact div_pos (by positivity) (by linarith)
  · linarith [hle p hp, hle q hq]

/-- In the turning layout the speed at a port depends on the port only. -/
lemma IsBandGraph.speed_turnLayout (hG : IsBandGraph o G) (hl : IsState G.sideDisc l)
    {p : Port (Fin G.numEdges)} (hp : p ∈ ends l) :
    G.speed (G.turnLayout l) l p = 4 * (G.rankLayout l).radius p ^ 2 := by
  have h := ((hG.isAdmissible_rankLayout hl).chordData hl hG hp).ne
  exact div_mul_cancel₀ _ (norm_ne_zero_iff.2 (sub_ne_zero.2 h.symm))

/-- Diagrams on the same ports have the same strands in their turning layouts. -/
lemma IsBandGraph.strandPoint_turnLayout (hG : IsBandGraph o G) (hl : IsState G.sideDisc l)
    (hl' : IsState G.sideDisc l') (he : ∀ p, p ∈ ends l ↔ p ∈ ends l')
    {p : Port (Fin G.numEdges)} (hp : p ∈ ends l) :
    G.strandPoint I (G.turnLayout l) l p.1 = G.strandPoint I (G.turnLayout l') l' p.1 := by
  have hb : ∀ b, G.speed (G.turnLayout l) l (p.1, b) = G.speed (G.turnLayout l') l' (p.1, b) :=
    fun b => by
      rw [hG.speed_turnLayout hl (mem_both hl hp b),
        hG.speed_turnLayout hl' ((he _).1 (mem_both hl hp b))]
      rfl
  funext τ
  simp only [BandData.strandPoint, strandCurve, hb]
  rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- The framed points of a routing see it only at the ports of the diagram. -/
lemma routedSet_congr {W W' : Routing (Fin G.numEdges)}
    (h : ∀ p ∈ ends l, W.curve p = W'.curve p ∧ W.height p = W'.height p) :
    G.routedSet I Λ l W = G.routedSet I Λ l W' := by
  refine iUnion₂_congr fun p hp => ?_
  obtain ⟨h₁, h₂⟩ := h p hp
  rw [show G.routedPoint I Λ W p = G.routedPoint I Λ W' p from
    funext fun τ => by simp only [routedPoint, h₁, h₂]]

section Heights

variable (hG : IsBandGraph o G) (hl : IsState G.sideDisc l) (hΛ : G.IsAdmissible Λ l)
  {η : Port (Fin G.numEdges) → Plane → ℝ} (hmate : ∀ p ∈ ends l, η (mate l p) = η p)
  (hout : ∀ p ∈ ends l, ∀ x, 3 / 4 ≤ ‖x‖ → η p x = Λ.base p.1)
  (hmem : ∀ p ∈ ends l, ∀ x, η p x ∈ Ioo (0 : ℝ) 1)
  (hord : ∀ p ∈ ends l, ∀ q ∈ ends l, [p, mate l p, q, mate l q].Nodup →
    G.sideSquare (side p) = G.sideSquare (side q) →
    ∀ σ ∈ Ico (0 : ℝ) 1, ∀ τ ∈ Ico (0 : ℝ) 1,
    G.chordCurve Λ p (mate l p) σ = G.chordCurve Λ q (mate l q) τ →
    ‖G.chordCurve Λ p (mate l p) σ‖ < 3 / 4 →
    G.chordHeight Λ p (G.chordCurve Λ p (mate l p) σ) <
      G.chordHeight Λ q (G.chordCurve Λ p (mate l p) σ) →
    η p (G.chordCurve Λ p (mate l p) σ) < η q (G.chordCurve Λ p (mate l p) σ))
include hG hl hΛ hmate hout hmem hord

/-- The straight chords at any share between their levels and the given heights are a routing. -/
lemma isRouting_mix {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    G.IsRouting Λ l
      (G.heightRouting Λ l fun p x => (1 - c) * G.chordHeight Λ p x + c * η p x) := by
  have h := hΛ.isRouting_straight hl hG
  refine
    { start := h.start
      norm_lt := h.norm_lt
      cases := h.cases
      deriv_ne_zero := h.deriv_ne_zero
      injOn := h.injOn
      mate := fun p hp τ => ⟨(h.mate p hp τ).1, ?_⟩
      height_start := fun p hp t ht => ?_
      height_mem := fun p hp τ => (convex_Ioo (0 : ℝ) 1) (hΛ.chordHeight_mem hp _) (hmem p hp _)
        (sub_nonneg.2 hc.2) hc.1 (sub_add_cancel 1 c)
      apart := fun p hp q hq hnd hv σ hσ τ hτ e hlt => ?_ }
  · obtain ⟨e₁, e₂⟩ := h.mate p hp τ
    simp only [straightRouting, heightRouting] at e₁ e₂ ⊢
    rw [e₁] at e₂ ⊢
    rw [e₂, hmate p hp]
  · have hs := h.start p hp t (abs_lt.1 ht).2
    have h1 := h.height_start p hp t ht
    simp only [straightRouting] at hs h1
    simp only [heightRouting, h1]
    rw [hout p hp _ ?_]
    · ring
    rw [hs, foot_add_smul, norm_quarterTurn]
    have hs0 := (hΛ.speed_mem hl hG hp).1
    obtain ⟨hc1, -⟩ := circleWidth_mem (hΛ.abs_portHeight_le hG hp)
    have h2 := circleWidth_sq (hΛ.abs_portHeight_le hG hp)
    have : 0 ≤ G.speed Λ l p * (1 - t) := mul_nonneg hs0.le (by linarith [(abs_lt.1 ht).2])
    refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp
    nlinarith
  · simp only [heightRouting] at e hlt ⊢
    rw [← e]
    have hne := h.apart p hp q hq hnd hv σ hσ τ hτ e hlt
    simp only [straightRouting] at hne
    rw [← e] at hne
    have hnd' : [q, ChordCalculus.mate l q, p, ChordCalculus.mate l p].Nodup :=
      (List.perm_append_comm (l₁ := [q, ChordCalculus.mate l q])
        (l₂ := [p, ChordCalculus.mate l p])).nodup_iff.2 hnd
    have h' := hord q hq p hp hnd' hv.symm τ hτ σ hσ e.symm (e ▸ hlt)
    rw [← e] at h'
    have key : ∀ {A B A' B' : ℝ}, A < B → A' < B' →
        (1 - c) * A + c * A' < (1 - c) * B + c * B' := fun hA hA' => by
      rcases eq_or_lt_of_le hc.1 with rfl | h0
      · linarith
      · nlinarith [mul_le_mul_of_nonneg_left hA.le (sub_nonneg.2 hc.2),
          mul_lt_mul_of_pos_left hA' h0]
    rcases lt_or_gt_of_ne hne with hlt' | hlt'
    · exact (key hlt' (hord p hp q hq hnd hv σ hσ τ hτ e hlt hlt')).ne
    · exact (key hlt' (h' hlt')).ne'

/-- The straight chords at the given heights are a routing. -/
theorem isRouting_heightRouting : G.IsRouting Λ l (G.heightRouting Λ l η) := by
  simpa using isRouting_mix hG hl hΛ hmate hout hmem hord ⟨zero_le_one, le_rfl⟩

variable (hsm : ∀ p ∈ ends l, ContDiff ℝ ∞ (η p)) [T2Space F]
  (R : Type*) [CommRing R] (A : Rˣ)
include hsm

/-- The straight chords at the given heights have a vertically framed link, and it has the skein
of the diagram. -/
theorem exists_link_heightRouting :
    ∃ L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval),
      L.support = G.routedSet I Λ l (G.heightRouting Λ l η) ∧ L.IsVerticallyFramed ∧
      diagramSkein o R A G l = SkeinAlgebra.mk o R A L := by
  have hL : Layout.IsSmooth fun _ : ℝ => Λ := ⟨fun _ => contDiff_const, fun _ => contDiff_const,
    fun _ => contDiff_const, fun _ => contDiff_const, contDiff_const⟩
  have hcur := fun p (hp : p ∈ ends l) => (contDiff_curves hL (fun _ => hΛ) hl hG hp).1
  let Ws : ℝ → Routing (Fin G.numEdges) := fun s => G.heightRouting Λ l fun p x =>
    (1 - smoothTransition s) * G.chordHeight Λ p x + smoothTransition s * η p x
  have hW : ∀ s, G.IsRouting Λ l (Ws s) := fun s => isRouting_mix hG hl hΛ hmate hout hmem hord
    ⟨smoothTransition.nonneg s, smoothTransition.le_one s⟩
  have hh : ∀ p ∈ ends l, ContDiff ℝ ∞ fun a : ℝ × ℝ => (Ws a.1).height p a.2 := fun p hp => by
    have ht : ContDiff ℝ ∞ fun a : ℝ × ℝ => smoothTransition a.1 :=
      smoothTransition.contDiff.comp contDiff_fst
    exact ((contDiff_const.sub ht).mul (contDiff_chordHeight hL p (hcur p hp))).add
      (ht.mul ((hsm p hp).comp (hcur p hp)))
  have h₁ : G.IsRouting Λ l (G.heightRouting Λ l η) :=
    isRouting_heightRouting hG hl hΛ hmate hout hmem hord
  obtain ⟨L, hL₁, hLv⟩ := exists_routedLink (I := I) hG hl hΛ h₁
    (fun p hp => by
      have := (hcur p hp).comp (contDiff_prodMk_right (𝕜 := ℝ) (0 : ℝ))
      exact this)
    (fun p hp => by
      have := (hsm p hp).comp ((hcur p hp).comp (contDiff_prodMk_right (𝕜 := ℝ) (0 : ℝ)))
      exact this)
  obtain ⟨L₀, hL₀⟩ := exists_link (I := I) hG hl hΛ
  refine ⟨L, hL₁, hLv, (diagramSkein_eq o R A hG hl hΛ hL₀).trans
    (SkeinAlgebra.mk_eq_of_isIsotopic o R A ?_)⟩
  refine isIsotopic_of_isRouting (Ws := Ws) hL (fun _ => hΛ) hl hG hW hcur hh ?_ ?_
  · rw [hL₀, supportSet_eq_routedSet]
    exact routedSet_congr fun p _ => ⟨rfl, funext fun τ => by simp [Ws, straightRouting,
      heightRouting]⟩
  · rw [hL₁]
    exact routedSet_congr fun p _ => ⟨rfl, funext fun τ => by simp [Ws, heightRouting]⟩

end Heights

end Canon.Skein.BandModel
