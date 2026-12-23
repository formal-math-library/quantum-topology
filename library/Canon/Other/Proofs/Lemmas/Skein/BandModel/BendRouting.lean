import Canon.Other.Proofs.Lemmas.Skein.BandModel.BendCurve
import Canon.Other.Proofs.Lemmas.Skein.BandModel.HeightRouting

/-!
# Diagrams with bent chords

Some chords of a diagram may be replaced by bends through points inside their circle, at heights
given over the points of the squares. If bends do not meet each other on their way to the straight
chords and never have the height of a straight chord, the link with bent chords is isotopic to the
link of the diagram.
-/

noncomputable section

open Set Real Canon.ChordCalculus
open scoped ContDiff Manifold

namespace Canon.Skein.BandModel

variable {F : Type*} (G : BandData F) (Λ : Layout (Fin G.numEdges))
  (l : List (Port (Fin G.numEdges) × Port (Fin G.numEdges)))
  (B : Port (Fin G.numEdges) → Option Bend) (η : Port (Fin G.numEdges) → Plane → ℝ)

namespace BandData

/-- The curve from a port at a stage: along its bend, or straight if it has none. -/
def bentCurve (s : ℝ) (p : Port (Fin G.numEdges)) : ℝ → Plane :=
  match B p with
  | none => G.chordCurve Λ p (mate l p)
  | some C => C.curve (G.outward p) (G.outward (mate l p)) (G.speed Λ l p)
      (G.speed Λ l (mate l p)) s

/-- The bent chords at a stage, at the given heights over the points of their squares. -/
def bendRouting (s : ℝ) : Routing (Fin G.numEdges) :=
  ⟨G.bentCurve Λ l B s, fun p τ => η p (G.bentCurve Λ l B s p τ)⟩

/-- The bends fit the diagram: they join the feet of the chords, agree from both ends, and do not
meet each other at any stage. -/
structure IsBending : Prop where
  valid : ∀ p ∈ ends l, ∀ C, B p = some C →
    C.IsValid ∧ C.start = G.foot Λ p ∧ B (ChordCalculus.mate l p) = some C.reverse
  disjoint : ∀ p ∈ ends l, ∀ q ∈ ends l,
    [p, ChordCalculus.mate l p, q, ChordCalculus.mate l q].Nodup →
    G.sideSquare (side p) = G.sideSquare (side q) → ∀ C C', B p = some C → B q = some C' →
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Ioo (0 : ℝ) 1, ∀ u' ∈ Ioo (0 : ℝ) 1, C.path s u ≠ C'.path s u'

end BandData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : ManifoldOrientation I F} {G Λ l B η}

open BandData

namespace BandData.IsBending

variable (hB : G.IsBending Λ l B) (hl : IsState G.sideDisc l)
include hB hl

omit [TopologicalSpace F] in
/-- A bend ends at the foot of the mate. -/
lemma finish_eq {p : Port (Fin G.numEdges)} (hp : p ∈ ends l) {C : Bend} (h : B p = some C) :
    C.finish = G.foot Λ (ChordCalculus.mate l p) :=
  (hB.valid _ (hl.mate_spec hp).1 _ (hB.valid p hp C h).2.2).2.1

omit [TopologicalSpace F] in
/-- The curve from the mate runs backwards. -/
lemma bentCurve_mate {p : Port (Fin G.numEdges)} (hp : p ∈ ends l) (s τ : ℝ) :
    G.bentCurve Λ l B s (ChordCalculus.mate l p) τ = G.bentCurve Λ l B s p (1 - τ) := by
  obtain ⟨hq, hi, -, -⟩ := hl.mate_spec hp
  cases h : B p with
  | none =>
    have h' : B (ChordCalculus.mate l p) = none := by
      cases h' : B (ChordCalculus.mate l p) with
      | none => rfl
      | some C =>
        have := (hB.valid _ hq C h').2.2
        rw [hi, h] at this
        exact absurd this (by simp)
    simp only [bentCurve, h, h', G.chordCurve_mate hl hp]
  | some C =>
    simp only [bentCurve, h, (hB.valid p hp C h).2.2, hi, Bend.curve_reverse]

variable (hG : IsBandGraph o G) (hΛ : G.IsAdmissible Λ l)
include hG hΛ

/-- What a bend at a port gives to the lemmas on its curve. -/
lemma curve_data {p : Port (Fin G.numEdges)} (hp : p ∈ ends l) {C : Bend} (h : B p = some C) :
    C.IsValid ∧ ‖G.outward p‖ = 1 ∧ (0 : ℝ) < inner ℝ C.start (G.outward p) ∧
      ‖G.outward (ChordCalculus.mate l p)‖ = 1 ∧
      (0 : ℝ) < inner ℝ C.finish (G.outward (ChordCalculus.mate l p)) ∧
      0 < G.speed Λ l p ∧ 0 < G.speed Λ l (ChordCalculus.mate l p) ∧
      G.speed Λ l p ≤ 1 / 10 ∧ G.speed Λ l (ChordCalculus.mate l p) ≤ 1 / 10 ∧
      G.speed Λ l p + G.speed Λ l (ChordCalculus.mate l p) < ‖C.finish - C.start‖ := by
  obtain ⟨hC, hst, -⟩ := hB.valid p hp C h
  obtain ⟨hq, -, hne, -⟩ := hl.mate_spec hp
  have hd := hΛ.chordData hl hG hp
  obtain ⟨v₀, v₁⟩ := hΛ.speed_mem hl hG hp
  obtain ⟨w₀, w₁⟩ := hΛ.speed_mem hl hG hq
  have hfar := hΛ.far hG hp hq hne.symm (sideSquare_mate hl hp).symm le_rfl
  rw [zero_smul, add_zero] at hfar
  rw [hst, hB.finish_eq hl hp h]
  have := hΛ.radius_pos p hp
  have := hΛ.radius_pos _ hq
  have := hΛ.radius_le p hp
  have := hΛ.radius_le _ hq
  exact ⟨hC, hd.norm_dir_start, hd.outward_start, hd.norm_dir_finish, hd.outward_finish, v₀, w₀,
      by linarith,
    by linarith, by linarith⟩

/-- Near a port the bent curve is the straight one. -/
lemma bentCurve_start {p : Port (Fin G.numEdges)} (hp : p ∈ ends l) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : t < 1 / 3) :
    G.bentCurve Λ l B s p t = G.foot Λ p + (G.speed Λ l p * (1 - t)) • G.outward p := by
  cases h : B p with
  | none => simp only [bentCurve, h]; exact hΛ.chordCurve_start hl hp ht
  | some C =>
    obtain ⟨hC, hn, ha, -, -, hv, hw, -⟩ := hB.curve_data hl hG hΛ hp h
    simp only [bentCurve, h]
    rw [hC.curve_start hn ha hs hv hw ht, (hB.valid p hp C h).2.1]

/-- At the last stage the curves are straight. -/
lemma bentCurve_one {p : Port (Fin G.numEdges)} (hp : p ∈ ends l) :
    G.bentCurve Λ l B 1 p = G.chordCurve Λ p (ChordCalculus.mate l p) := by
  cases h : B p with
  | none => simp only [bentCurve, h]
  | some C =>
    obtain ⟨hC, -⟩ := hB.curve_data hl hG hΛ hp h
    obtain ⟨hq, hi, -, -⟩ := hl.mate_spec hp
    have hD : ‖G.foot Λ (ChordCalculus.mate l p) - G.foot Λ p‖ ≠ 0 :=
      norm_ne_zero_iff.2 (sub_ne_zero.2 (hΛ.chordData hl hG hp).ne.symm)
    have e₁ : G.speed Λ l p / ‖G.foot Λ (ChordCalculus.mate l p) - G.foot Λ p‖ = Λ.radius p :=
      mul_div_cancel_right₀ _ hD
    have e₂ : G.speed Λ l (ChordCalculus.mate l p) /
        ‖G.foot Λ (ChordCalculus.mate l p) - G.foot Λ p‖ = Λ.radius (ChordCalculus.mate l p) := by
      rw [speed, hi, norm_sub_rev (G.foot Λ p), mul_div_cancel_right₀ _ hD]
    funext τ
    simp only [bentCurve, h]
    rw [hC.curve_one, (hB.valid p hp C h).2.1, hB.finish_eq hl hp h, e₁, e₂]
    rfl

end BandData.IsBending

section Link

variable (hG : IsBandGraph o G) (hl : IsState G.sideDisc l) (hΛ : G.IsAdmissible Λ l)
  (hB : G.IsBending Λ l B) (hmate : ∀ p ∈ ends l, η (mate l p) = η p)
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
  (hne : ∀ p ∈ ends l, ∀ q ∈ ends l, [p, mate l p, q, mate l q].Nodup →
    G.sideSquare (side p) = G.sideSquare (side q) → (B p).isSome → B q = none →
    ∀ x, ‖x‖ < 3 / 4 → η p x ≠ η q x)
include hG hl hΛ hB hmate hout hmem hord hne

/-- At every stage the bent chords are a routing. -/
theorem isRouting_bendRouting {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    G.IsRouting Λ l (G.bendRouting Λ l B η s) := by
  have h₁ := isRouting_heightRouting hG hl hΛ hmate hout hmem hord
  refine
    { mate := fun p hp τ => ⟨hB.bentCurve_mate hl hp s τ, ?_⟩
      start := fun p hp t ht => hB.bentCurve_start hl hG hΛ hp hs ht
      height_start := fun p hp t ht => ?_
      height_mem := fun p hp τ => hmem p hp _
      norm_lt := fun p hp τ hτ => ?_
      cases := fun p hp τ hτ => ?_
      deriv_ne_zero := fun p hp τ hτ => ?_
      injOn := fun p hp => ?_
      apart := fun p hp q hq hnd hv σ hσ τ hτ e hlt => ?_ }
  · simp only [bendRouting]
    rw [hmate p hp, hB.bentCurve_mate hl hp]
  · have h := h₁.height_start p hp t ht
    have e := h₁.start p hp t (abs_lt.1 ht).2
    simp only [heightRouting, bendRouting] at h e ⊢
    rwa [hB.bentCurve_start hl hG hΛ hp hs (abs_lt.1 ht).2, ← e]
  · cases h : B p with
    | none => simp only [bendRouting, bentCurve, h]; exact h₁.norm_lt p hp τ hτ
    | some C =>
      obtain ⟨hC, hn, ha, hm, hb, hv, hw, hv', hw', -⟩ := hB.curve_data hl hG hΛ hp h
      simp only [bendRouting, bentCurve, h]
      exact hC.norm_curve_lt hn ha hm hb hs hv hw hv' hw' hτ
  · cases h : B p with
    | none => simp only [bendRouting, bentCurve, h]; exact h₁.cases p hp τ hτ
    | some C =>
      obtain ⟨hC, hn, ha, hm, hb, hv, hw, -⟩ := hB.curve_data hl hG hΛ hp h
      have key := hC.curve_cases hn ha hm hb hs hv hw hτ
      rw [(hB.valid p hp C h).2.1, hB.finish_eq hl hp h] at key
      simp only [bendRouting, bentCurve, h]
      rcases key with ⟨hlt, -⟩ | ⟨hge, ⟨h2, h3⟩ | h2⟩
      · exact .inl hlt
      · exact .inr ⟨hge, p, .inl rfl, h2, fun hle => ⟨rfl, h3 hle⟩⟩
      · exact .inr ⟨hge, _, .inr rfl, h2.le, fun hle => absurd hle h2.not_ge⟩
  · cases h : B p with
    | none => simp only [bendRouting, bentCurve, h]; exact h₁.deriv_ne_zero p hp τ hτ
    | some C =>
      obtain ⟨hC, hn, ha, hm, hb, hv, hw, -⟩ := hB.curve_data hl hG hΛ hp h
      simp only [bendRouting, bentCurve, h]
      exact hC.deriv_curve_ne_zero hn ha hm hb hs hv hw (Ico_subset_Icc_self hτ)
  · cases h : B p with
    | none => simp only [bendRouting, bentCurve, h]; exact h₁.injOn p hp
    | some C =>
      obtain ⟨hC, hn, ha, hm, hb, hv, hw, -, -, hfar⟩ := hB.curve_data hl hG hΛ hp h
      simp only [bendRouting, bentCurve, h]
      exact hC.injOn_curve hn ha hm hb hs hv hw hfar
  · simp only [bendRouting] at e hlt ⊢
    rw [← e]
    have hnd' : [q, ChordCalculus.mate l q, p, ChordCalculus.mate l p].Nodup :=
      (List.perm_append_comm (l₁ := [q, ChordCalculus.mate l q])
        (l₂ := [p, ChordCalculus.mate l p])).nodup_iff.2 hnd
    cases hp' : B p with
    | none =>
      cases hq' : B q with
      | none =>
        simp only [bentCurve, hp', hq'] at e hlt ⊢
        have := h₁.apart p hp q hq hnd hv σ hσ τ hτ e hlt
        simp only [heightRouting, ← e] at this
        exact this
      | some C => exact (hne q hq p hp hnd' hv.symm (by simp [hq']) hp' _ hlt).symm
    | some C =>
      cases hq' : B q with
      | none => exact hne p hp q hq hnd hv (by simp [hp']) hq' _ hlt
      | some C' =>
        obtain ⟨hC, hn, ha, hm, hb, hv₀, hw₀, -⟩ := hB.curve_data hl hG hΛ hp hp'
        obtain ⟨hC', hn', ha', hm', hb', hv₀', hw₀', -⟩ := hB.curve_data hl hG hΛ hq hq'
        simp only [bentCurve, hp', hq'] at e hlt
        rcases hC.curve_cases hn ha hm hb hs hv₀ hw₀ hσ with ⟨-, u, hu, eu⟩ | ⟨hge, -⟩
        · rcases hC'.curve_cases hn' ha' hm' hb' hs hv₀' hw₀' hτ with ⟨-, u', hu', eu'⟩ | ⟨hge, -⟩
          · exact absurd (eu.symm.trans (e.trans eu'))
              (hB.disjoint p hp q hq hnd hv C C' hp' hq' s hs u hu u' hu')
          · exact absurd hlt (e ▸ hge).not_gt
        · exact absurd hlt hge.not_gt

variable (hsm : ∀ p ∈ ends l, ContDiff ℝ ∞ (η p)) [T2Space F]
  (R : Type*) [CommRing R] (A : Rˣ)
include hsm

/-- The bends themselves have a vertically framed link with the skein of the diagram. -/
theorem exists_link_bendRouting :
    ∃ L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval),
      L.support = G.routedSet I Λ l (G.bendRouting Λ l B η 0) ∧ L.IsVerticallyFramed ∧
      diagramSkein o R A G l = SkeinAlgebra.mk o R A L := by
  have hL : Layout.IsSmooth fun _ : ℝ => Λ := ⟨fun _ => contDiff_const, fun _ => contDiff_const,
    fun _ => contDiff_const, fun _ => contDiff_const, contDiff_const⟩
  let Ws : ℝ → Routing (Fin G.numEdges) := fun s => G.bendRouting Λ l B η (smoothTransition s)
  have hW : ∀ s, G.IsRouting Λ l (Ws s) := fun s =>
    isRouting_bendRouting hG hl hΛ hB hmate hout hmem hord hne
      ⟨smoothTransition.nonneg s, smoothTransition.le_one s⟩
  have hcur : ∀ p ∈ ends l, ContDiff ℝ ∞ fun a : ℝ × ℝ => (Ws a.1).curve p a.2 := fun p hp => by
    cases h : B p with
    | none =>
      simp only [Ws, bendRouting, bentCurve, h]
      exact (contDiff_curves hL (fun _ => hΛ) hl hG hp).1
    | some C =>
      obtain ⟨hC, -, -, -, -, hv, hw, -⟩ := hB.curve_data hl hG hΛ hp h
      simp only [Ws, bendRouting, bentCurve, h]
      exact hC.contDiff_curve hv hw _ _ smoothTransition.contDiff
        fun r => ⟨smoothTransition.nonneg r, smoothTransition.le_one r⟩
  have hh : ∀ p ∈ ends l, ContDiff ℝ ∞ fun a : ℝ × ℝ => (Ws a.1).height p a.2 := fun p hp =>
    (hsm p hp).comp (hcur p hp)
  obtain ⟨L, hL₀, hLv⟩ := exists_routedLink (I := I) hG hl hΛ (hW 0)
    (fun p hp => by
      have := (hcur p hp).comp (contDiff_prodMk_right (𝕜 := ℝ) (0 : ℝ))
      exact this)
    (fun p hp => by
      have := (hh p hp).comp (contDiff_prodMk_right (𝕜 := ℝ) (0 : ℝ))
      exact this)
  obtain ⟨L₁, hL₁, -, hsk⟩ := exists_link_heightRouting hG hl hΛ hmate hout hmem hord hsm R A
  refine ⟨L, by rw [hL₀]; simp [Ws], hLv, hsk.trans ?_⟩
  refine (SkeinAlgebra.mk_eq_of_isIsotopic o R A ?_).symm
  refine isIsotopic_of_isRouting (Ws := Ws) hL (fun _ => hΛ) hl hG hW hcur hh hL₀ ?_
  rw [hL₁]
  refine routedSet_congr fun p hp => ?_
  have e : G.bentCurve Λ l B (smoothTransition 1) p = G.chordCurve Λ p (mate l p) := by
    rw [smoothTransition.one]; exact hB.bentCurve_one hl hG hΛ hp
  exact ⟨e.symm, funext fun τ => by simp only [Ws, bendRouting, heightRouting, e]⟩

end Link

end Canon.Skein.BandModel
