import Canon.Other.Proofs.Lemmas.Skein.BandModel.Layout
import Canon.Other.Proofs.Lemmas.Skein.CurveVelocity
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.CyclicPieces
import Canon.Other.Proofs.Lemmas.Skein.ParallelCopies.Evaluation
import Canon.Other.Proofs.Skein.VerticalFraming
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Routed chords in a band graph

A routing of a laid out chord diagram gives each chord a curve in the chart of its square, with a
height. When the curves leave the ports straight outwards, meet the outside of the circle only near
their own ports and meet each other only inside it at different heights, the vertically framed
pieces over them and over the strands of the layout close up to a framed link, and a smooth family
of such routings gives isotopic links.
-/

noncomputable section

open Set Real Function Canon.ChordCalculus
open scoped RealInnerProductSpace ContDiff Manifold

namespace Canon.Skein.BandModel

/-- A family of layouts depends smoothly on its parameter. -/
structure Layout.IsSmooth {β : Type*} (Λ : ℝ → Layout β) : Prop where
  pos : ∀ r, ContDiff ℝ ∞ fun s => (Λ s).pos r
  radius : ∀ r, ContDiff ℝ ∞ fun s => (Λ s).radius r
  base : ∀ r, ContDiff ℝ ∞ fun s => (Λ s).base r
  level : ∀ p, ContDiff ℝ ∞ fun s => (Λ s).level p
  scale : ContDiff ℝ ∞ fun s => (Λ s).scale

/-- Curves and heights for the chords of a diagram, from each of its ports. -/
structure Routing (β : Type*) where
  /-- The curve of the chord at a port, in the chart of its square. -/
  curve : Port β → ℝ → Plane
  /-- The height on the chord at a port. -/
  height : Port β → ℝ → ℝ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

open Classical in
/-- The point of the thickening over a point of the surface at a height, with a vertical vector;
a height outside the unit interval counts as one half. -/
def verticalPoint (x : F) (z w : ℝ) : TangentBundle (I.prod 𝓘(ℝ)) (F × openUnitInterval) :=
  (equivTangentBundleProd I F 𝓘(ℝ) openUnitInterval).symm
    (⟨x, 0⟩, ⟨if h : z ∈ Ioo (0 : ℝ) 1 then ⟨z, h⟩ else middleHeight, w⟩)

variable (G : BandData F) (Λ : Layout (Fin G.numEdges))
  (l : List (Port (Fin G.numEdges) × Port (Fin G.numEdges))) (W : Routing (Fin G.numEdges))

namespace BandData

/-- The framed piece over a routed chord, from its port on. -/
def routedPoint (p : Port (Fin G.numEdges)) (τ : ℝ) :
    TangentBundle (I.prod 𝓘(ℝ)) (F × openUnitInterval) :=
  verticalPoint I (G.disc (G.sideSquare (side p)) (W.curve p τ)) (W.height p τ) Λ.scale

/-- The framed piece over a strand, from its first end on. -/
def strandPoint (r : Fin G.numEdges × ℕ) (τ : ℝ) :
    TangentBundle (I.prod 𝓘(ℝ)) (F × openUnitInterval) :=
  verticalPoint I (G.band r.1 (G.strandCurve Λ l r τ)) (Λ.base r) Λ.scale

/-- The framed points of a routed diagram. -/
def routedSet : Set (TangentBundle (I.prod 𝓘(ℝ)) (F × openUnitInterval)) :=
  ⋃ p ∈ ends l, G.routedPoint I Λ W p '' Icc 0 1 ∪ G.strandPoint I Λ l p.1 '' Icc 0 1

/-- The successor of a piece for a direction: after the chord at a port the strand at its mate,
then the chord at the other end of that strand. -/
def pieceSucc (A : Set (Port (Fin G.numEdges))) (hA : ∀ p ∈ A, partner (mate l p) ∈ A)
    (x : A × Bool) : A × Bool :=
  if x.2 then (⟨partner (mate l x.1), hA _ x.1.2⟩, false) else (x.1, true)

/-- The piece of an index for a routing: a chord, or the strand at the mate of its port, run from
there. -/
def routedPiece (A : Set (Port (Fin G.numEdges))) (x : A × Bool) (τ : ℝ) :
    TangentBundle (I.prod 𝓘(ℝ)) (F × openUnitInterval) :=
  if x.2 then G.strandPoint I Λ l (mate l x.1).1 (if (mate l x.1).2 then 1 - τ else τ)
  else G.routedPoint I Λ W x.1 τ

/-- A routing fits a diagram in a layout: the chord from the mate runs backwards, chords leave
their ports straight outwards at the speed and height of the strands, stay in the unit disc and are
immersed without double points, are outside the circle only near their own ports, and meet each
other only at different heights. -/
structure IsRouting : Prop where
  mate : ∀ p ∈ ends l, ∀ τ,
    W.curve (mate l p) τ = W.curve p (1 - τ) ∧ W.height (mate l p) τ = W.height p (1 - τ)
  start : ∀ p ∈ ends l, ∀ t < (1 / 3 : ℝ),
    W.curve p t = G.foot Λ p + (G.speed Λ l p * (1 - t)) • G.outward p
  height_start : ∀ p ∈ ends l, ∀ t : ℝ, |t| < 1 / 3 → W.height p t = Λ.base p.1
  height_mem : ∀ p ∈ ends l, ∀ τ, W.height p τ ∈ Ioo (0 : ℝ) 1
  norm_lt : ∀ p ∈ ends l, ∀ τ ∈ Ioo (-(1 / 3)) (4 / 3 : ℝ), ‖W.curve p τ‖ < 1
  cases : ∀ p ∈ ends l, ∀ τ ∈ Ico (0 : ℝ) 1, ‖W.curve p τ‖ < 3 / 4 ∨
    3 / 4 ≤ ‖W.curve p τ‖ ∧ ∃ u, (u = p ∨ u = ChordCalculus.mate l p) ∧
      ‖W.curve p τ - G.foot Λ u‖ ≤ G.speed Λ l u ∧
      (G.speed Λ l u ≤ ‖W.curve p τ - G.foot Λ u‖ → u = p ∧ τ = 0)
  deriv_ne_zero : ∀ p ∈ ends l, ∀ τ ∈ Ico (0 : ℝ) 1, deriv (W.curve p) τ ≠ 0
  injOn : ∀ p ∈ ends l, InjOn (W.curve p) (Ico 0 1)
  apart : ∀ p ∈ ends l, ∀ q ∈ ends l, [p, ChordCalculus.mate l p, q, ChordCalculus.mate l q].Nodup →
    G.sideSquare (side p) = G.sideSquare (side q) →
    ∀ σ ∈ Ico (0 : ℝ) 1, ∀ τ ∈ Ico (0 : ℝ) 1, W.curve p σ = W.curve q τ →
      ‖W.curve p σ‖ < 3 / 4 → W.height p σ ≠ W.height q τ

end BandData

variable {I} {G Λ l W}

/-- Inside the unit interval a vertical point has the given height. -/
lemma verticalPoint_snd (x : F) {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) (w : ℝ) :
    (((verticalPoint I x z w).proj).2 : ℝ) = z := by
  show ((dite _ _ _ : openUnitInterval) : ℝ) = z
  rw [dif_pos hz]

/-- A vertical point is over its point of the surface. -/
lemma verticalPoint_fst (x : F) (z w : ℝ) : (verticalPoint I x z w).proj.1 = x := rfl

variable [IsManifold I ∞ F]

/-- Vertical points over a smooth family of points at smooth heights form a smooth family. -/
lemma contMDiffOn_verticalPoint {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {S : Set P} {c : P → F} {z w : P → ℝ} (hc : ContMDiffOn 𝓘(ℝ, P) I ∞ c S)
    (hz : ContDiff ℝ ∞ z) (hz' : ∀ a, z a ∈ Ioo (0 : ℝ) 1) (hw : ContDiff ℝ ∞ w) :
    ContMDiffOn 𝓘(ℝ, P) (I.prod 𝓘(ℝ)).tangent ∞ (fun a => verticalPoint I (c a) (z a) (w a)) S := by
  have e : (fun a => verticalPoint I (c a) (z a) (w a)) = fun a =>
      (equivTangentBundleProd I F 𝓘(ℝ) openUnitInterval).symm
        (⟨c a, 0⟩, ⟨⟨z a, hz' a⟩, w a⟩) := funext fun a => by
        unfold verticalPoint
        rw [dif_pos (hz' a)]
  rw [e]
  exact contMDiff_equivTangentBundleProd_symm.comp_contMDiffOn
    (((Bundle.contMDiff_zeroSection ℝ (TangentSpace I : F → Type _)).comp_contMDiffOn hc).prodMk
      (contMDiff_height_tangent hz hw hz').contMDiffOn)

omit [IsManifold I ∞ F] in
/-- A vertically framed curve over an immersed curve is a band. -/
lemma linearIndependent_verticalPoint {c : ℝ → F} {z : ℝ → ℝ} {w t : ℝ}
    (hc : MDifferentiableAt 𝓘(ℝ) I c t) (hz : ContDiff ℝ ∞ z) (hz' : ∀ a, z a ∈ Ioo (0 : ℝ) 1)
    (hne : curveVelocity I c t ≠ 0) (hw : w ≠ 0) :
    LinearIndependent ℝ
      ![curveVelocity (I.prod 𝓘(ℝ)) (fun u => (verticalPoint I (c u) (z u) w).proj) t,
        (verticalPoint I (c t) (z t) w).2] := by
  have e : (fun u => (verticalPoint I (c u) (z u) w).proj) =
      fun u => (c u, (⟨z u, hz' u⟩ : openUnitInterval)) :=
    funext fun u => Prod.ext rfl (Subtype.ext (verticalPoint_snd _ (hz' u) _))
  have hz'' : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (fun u => (⟨z u, hz' u⟩ : openUnitInterval)) t :=
    (contMDiff_iff_val.2 hz.contMDiff).mdifferentiableAt (by simp)
  have hv : (curveVelocity (I.prod 𝓘(ℝ)) (fun u => (verticalPoint I (c u) (z u) w).proj) t :
      E × ℝ) = ((mfderiv 𝓘(ℝ) I c t (1 : ℝ) : E),
        (mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun u => (⟨z u, hz' u⟩ : openUnitInterval)) t (1 : ℝ) : ℝ)) := by
    rw [curveVelocity, e, mfderiv_prodMk hc hz'']
    rfl
  refine LinearIndependent.pair_iff.2 fun a b hab₀ => ?_
  have hab := (congrArg (fun V : E × ℝ => a • V + b • ((0 : E), w)) hv).symm.trans hab₀
  have h1 := congrArg Prod.fst hab
  simp only [Prod.fst_add, Prod.smul_fst, smul_zero, add_zero] at h1
  have ha := (smul_eq_zero.1 h1).resolve_right hne
  obtain ⟨v, h2⟩ : ∃ v : ℝ, a * v + b * w = 0 := ⟨_, congrArg Prod.snd hab⟩
  rw [ha, zero_mul, zero_add] at h2
  exact ⟨ha, (mul_eq_zero.1 h2).resolve_right hw⟩

variable [FiniteDimensional ℝ E] {o : ManifoldOrientation I F}

/-- An immersed curve in the domain of a patch gives an immersed curve in the surface. -/
lemma IsPositivePatch.velocity_comp {f : Plane → F} {U : Set Plane} (hf : IsPositivePatch o U f)
    (hU : IsOpen U) {γ : ℝ → Plane} {t : ℝ} (hγ : DifferentiableAt ℝ γ t) (ht : γ t ∈ U)
    (hne : deriv γ t ≠ 0) :
    MDifferentiableAt 𝓘(ℝ) I (f ∘ γ) t ∧ curveVelocity I (f ∘ γ) t ≠ 0 := by
  have hfd := (hf.smooth.contMDiffAt (hU.mem_nhds ht)).mdifferentiableAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  refine ⟨hfd.comp t hγ.mdifferentiableAt, fun h0 => hne ?_⟩
  rw [curveVelocity, mfderiv_comp t hfd hγ.mdifferentiableAt] at h0
  refine (hf.positive _ ht).bijective.1 ?_
  rw [map_zero, ← curveVelocity_eq_deriv]
  exact h0

/-- The unit disc lies in the square. -/
lemma mem_vertexSquare_of_norm_lt {x : Plane} (h : ‖x‖ < 1) : x ∈ vertexSquare := fun i =>
  ((PiLp.norm_apply_le (p := 2) x i).trans_lt h).le

/-- The square lies in the box. -/
lemma vertexSquare_subset_vertexBox : vertexSquare ⊆ vertexBox := fun _ h i =>
  (h i).trans_lt (by norm_num)

open BandData

namespace BandData.IsRouting

variable (hW : G.IsRouting Λ l W) (hΛ : G.IsAdmissible Λ l)
  (hl : IsState (fun s => (G.sideSquare s : ℕ)) l)
include hW hΛ hl

omit [IsManifold I ∞ F] [FiniteDimensional ℝ E] hΛ hl in
/-- The piece over the chord from the mate is the same piece run backwards. -/
lemma routedPoint_mate (hl : IsState (fun s => (G.sideSquare s : ℕ)) l)
    {p : Port (Fin G.numEdges)} (hp : p ∈ ends l) (τ : ℝ) :
    G.routedPoint I Λ W (ChordCalculus.mate l p) τ = G.routedPoint I Λ W p (1 - τ) := by
  simp only [routedPoint, (hW.mate p hp τ).1, (hW.mate p hp τ).2, G.sideSquare_mate hl hp]

/-- Near a port the chord continues the strand. -/
lemma routedPoint_eq_strandPoint (hG : IsBandGraph o G) {u : Port (Fin G.numEdges)}
    (hu : u ∈ ends l) {t : ℝ} (ht : |t| < 1 / 3) :
    G.routedPoint I Λ W u (-t) = G.strandPoint I Λ l u.1 (if u.2 then 1 - t else t) := by
  rw [routedPoint, strandPoint, hΛ.band_strandCurve_near hl hG hu ht,
    hW.start u hu _ (by linarith [(abs_lt.1 ht).1]), hW.height_start u hu _ (by rwa [abs_neg]),
    sub_neg_eq_add]

/-- Points over one point of the surface on chords starting at ports of a direction are equal or
lie inside the circle on chords with four different ports in one square. -/
lemma chord_chord_fst (hG : IsBandGraph o G) {A : Set (Port (Fin G.numEdges))}
    (hA : ∀ p ∈ A, p ∈ ends l) (hAm : ∀ p ∈ ends l, p ∈ A ↔ ChordCalculus.mate l p ∉ A)
    {p q : Port (Fin G.numEdges)} (hp : p ∈ A) (hq : q ∈ A) {σ τ : ℝ} (hσ : σ ∈ Ico (0 : ℝ) 1)
    (hτ : τ ∈ Ico (0 : ℝ) 1)
    (h : (G.routedPoint I Λ W p σ).proj.1 = (G.routedPoint I Λ W q τ).proj.1) :
    (p = q ∧ σ = τ) ∨ ([p, ChordCalculus.mate l p, q, ChordCalculus.mate l q].Nodup ∧
      G.sideSquare (side p) = G.sideSquare (side q) ∧
      W.curve p σ = W.curve q τ ∧ ‖W.curve p σ‖ < 3 / 4) := by
  have hpe := hA p hp
  have hqe := hA q hq
  obtain ⟨hpm, hpi, hpne, -⟩ := hl.mate_spec hpe
  obtain ⟨hqm, hqi, hqne, -⟩ := hl.mate_spec hqe
  have hσ' : σ ∈ Ioo (-(1 / 3)) (4 / 3 : ℝ) := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hτ' : τ ∈ Ioo (-(1 / 3)) (4 / 3 : ℝ) := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hx := mem_vertexSquare_of_norm_lt (hW.norm_lt p hpe σ hσ')
  have hy := mem_vertexSquare_of_norm_lt (hW.norm_lt q hqe τ hτ')
  have h₁ : G.disc (G.sideSquare (side p)) (W.curve p σ) =
      G.disc (G.sideSquare (side q)) (W.curve q τ) := h
  have hv : G.sideSquare (side p) = G.sideSquare (side q) := by
    by_contra hne
    exact (hG.disc_disjoint hne).notMem_of_mem_left
      (mem_image_of_mem _ (vertexSquare_subset_vertexBox hx))
      (h₁ ▸ mem_image_of_mem _ (vertexSquare_subset_vertexBox hy))
  have hxy : W.curve p σ = W.curve q τ := (hG.disc_patch _).injOn (vertexSquare_subset_vertexBox hx)
    (vertexSquare_subset_vertexBox hy) (hv.symm ▸ h₁)
  by_cases hpq : p = q
  · subst hpq
    exact .inl ⟨rfl, hW.injOn p hpe hσ hτ hxy⟩
  -- two starts share no port
  have hports : ∀ u, (u = p ∨ u = ChordCalculus.mate l p) → ∀ u',
      (u' = q ∨ u' = ChordCalculus.mate l q) →
      u ∈ ends l ∧ u' ∈ ends l ∧ G.sideSquare (side u) = G.sideSquare (side u') ∧ u ≠ u' := by
    intro u hu u' hu'
    refine ⟨hu.elim (· ▸ hpe) (· ▸ hpm), hu'.elim (· ▸ hqe) (· ▸ hqm), ?_, fun e => ?_⟩
    · rcases hu with rfl | rfl <;> rcases hu' with rfl | rfl <;>
        simp [G.sideSquare_mate hl hpe, G.sideSquare_mate hl hqe, hv]
    · rcases hu with rfl | rfl <;> rcases hu' with h' | h' <;> subst e
      · exact hpq h'
      · exact (hAm q hqe).1 hq (h' ▸ hp)
      · exact (hAm p hpe).1 hp (h'.symm ▸ hq)
      · exact hpq (by rw [← hpi, h', hqi])
  refine .inr ⟨?_, hv, hxy, (hW.cases p hpe σ hσ).elim id fun ⟨hx3, u, hu, hxu, _⟩ => ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨hpne.symm, (hports p (.inl rfl) q (.inl rfl)).2.2.2,
      (hports p (.inl rfl) _ (.inr rfl)).2.2.2⟩, ⟨(hports _ (.inr rfl) q (.inl rfl)).2.2.2,
      (hports _ (.inr rfl) _ (.inr rfl)).2.2.2⟩, hqne.symm⟩
  rcases hW.cases q hqe τ hτ with hy3 | ⟨-, u', hu', hyu', -⟩
  · rw [← hxy] at hy3; exact hy3
  · exfalso
    obtain ⟨hue, hue', hvu, hne⟩ := hports u hu u' hu'
    have hfar := hΛ.far hG hue hue' hne hvu le_rfl
    rw [zero_smul, add_zero] at hfar
    rw [← hxy] at hyu'
    have := (hΛ.speed_mem hl hG hue).2
    have := (hΛ.speed_mem hl hG hue').2
    have := hΛ.radius_pos u hue
    have := hΛ.radius_pos u' hue'
    have := norm_sub_le_norm_sub_add_norm_sub (G.foot Λ u') (W.curve p σ) (G.foot Λ u)
    rw [norm_sub_rev (G.foot Λ u') (W.curve p σ)] at this
    linarith

/-- A chord and a strand at the mate of another start of a direction do not meet. -/
lemma chord_strand (hG : IsBandGraph o G) {A : Set (Port (Fin G.numEdges))}
    (hA : ∀ p ∈ A, p ∈ ends l) (hAm : ∀ p ∈ ends l, p ∈ A ↔ ChordCalculus.mate l p ∉ A)
    {p q : Port (Fin G.numEdges)} (hp : p ∈ A) (hq : q ∈ A) {σ τ : ℝ} (hσ : σ ∈ Ico (0 : ℝ) 1)
    (hτ : τ ∈ Ico (0 : ℝ) 1)
    (h : (G.routedPoint I Λ W p σ).proj.1 = (G.strandPoint I Λ l (ChordCalculus.mate l q).1
      (if (ChordCalculus.mate l q).2 then 1 - τ else τ)).proj.1) : False := by
  have hpe := hA p hp
  have hqm := (hl.mate_spec (hA q hq)).1
  obtain ⟨hpm, hpi, -, -⟩ := hl.mate_spec hpe
  set r := ChordCalculus.mate l q with hr
  set x := W.curve p σ with hxdef
  have hx := mem_vertexSquare_of_norm_lt
    (hW.norm_lt p hpe σ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩)
  have hτ' : (if r.2 then 1 - τ else τ) ∈ Icc (0 : ℝ) 1 := by
    cases r.2 <;> simp <;> constructor <;> linarith [hτ.1, hτ.2]
  have h₁ : G.disc (G.sideSquare (side p)) x =
      G.band r.1.1 (G.strandCurve Λ l r.1 (if r.2 then 1 - τ else τ)) := h
  obtain ⟨b, hb, t, ht, ht2, hband, htop⟩ := hΛ.strand_in_square hl hG hqm hτ'
    ⟨x, hx, h₁⟩
  set u : Port (Fin G.numEdges) := (r.1, b) with hu
  have hue : u ∈ ends l := G.mem_both hl hqm b
  obtain ⟨hsp, hsp'⟩ := hΛ.speed_mem hl hG hue
  have hfu := hΛ.abs_portHeight_le hG hue
  have hxeq : x = G.foot Λ u + t • G.outward u := by
    refine (hG.disc_patch _).injOn (vertexSquare_subset_vertexBox hx) ?_ (h₁.trans hband)
    intro i
    have h1 := PiLp.norm_apply_le (p := 2) (G.foot Λ u + t • G.outward u) i
    have h2 := norm_add_le (G.foot Λ u) (t • G.outward u)
    rw [foot, norm_footPoint hfu, outward, norm_smul, norm_sideVec, mul_one,
      Real.norm_of_nonneg (hsp.le.trans ht)] at h2
    rw [Real.norm_eq_abs] at h1
    rw [foot, outward] at h1 ⊢
    linarith
  have hxt : ‖x - G.foot Λ u‖ = t := by
    rw [hxeq, add_sub_cancel_left, norm_smul, outward, norm_sideVec, mul_one,
      Real.norm_of_nonneg (hsp.le.trans ht)]
  rcases hW.cases p hpe σ hσ with hlt | ⟨-, v, hv, hxv, heq⟩
  · -- outside the circle the chord is near its own ports
    rw [← hxdef, hxeq] at hlt
    have h2 := norm_add_sq_real (G.foot Λ u) (t • G.outward u)
    rw [real_inner_smul_right, norm_smul] at h2
    have h3 : 0 < ⟪G.foot Λ u, G.outward u⟫ := inner_footPoint_sideVec hfu
    have h4 : ‖G.foot Λ u‖ = 3 / 4 := norm_footPoint hfu
    rw [h4] at h2
    nlinarith [mul_pos (hsp.trans_le ht) h3, norm_nonneg (G.foot Λ u + t • G.outward u),
      sq_nonneg (‖t‖ * ‖G.outward u‖)]
  · rw [← hxdef] at hxv heq
    have hve : v ∈ ends l := hv.elim (· ▸ hpe) (· ▸ hpm)
    have hvs : G.sideSquare (side v) = G.sideSquare (side u) := by
      rw [← hb]; rcases hv with rfl | rfl
      · rfl
      · exact G.sideSquare_mate hl hpe
    have hvu : v = u := by
      by_contra hne
      have hfar := hΛ.far hG hve hue hne hvs (hsp.le.trans ht)
      rw [← hxeq] at hfar
      linarith [(hΛ.speed_mem hl hG hve).2, hΛ.radius_pos v hve, hΛ.radius_pos u hue]
    subst hvu
    rw [hxt] at hxv heq
    obtain ⟨hup, -⟩ := heq ht
    have hτb := htop hxv
    have hbr : b = r.2 := by
      cases b <;> cases hr2 : r.2 <;> simp [hr2] at hτb ⊢ <;> linarith [hτ.2]
    exact (hAm q (hA q hq)).1 hq (by rw [← hr]; exact (show u = r by rw [hu, hbr]) ▸ hup.symm ▸ hp)

end BandData.IsRouting

namespace BandData.IsAdmissible

variable (hΛ : G.IsAdmissible Λ l) (hl : IsState (fun s => (G.sideSquare s : ℕ)) l)
include hΛ hl

/-- Points of strands at the mates of starts of a direction meet only when they are equal. -/
lemma strand_strand (hG : IsBandGraph o G) {A : Set (Port (Fin G.numEdges))}
    (hA : ∀ p ∈ A, p ∈ ends l) (hAm : ∀ p ∈ ends l, p ∈ A ↔ mate l p ∉ A)
    (hAp : ∀ p ∈ A, partner (mate l p) ∈ A)
    {p q : Port (Fin G.numEdges)} (hp : p ∈ A) (hq : q ∈ A) {σ τ : ℝ} (hσ : σ ∈ Ico (0 : ℝ) 1)
    (hτ : τ ∈ Ico (0 : ℝ) 1)
    (h : (G.strandPoint I Λ l (mate l p).1 (if (mate l p).2 then 1 - σ else σ)).proj.1 =
      (G.strandPoint I Λ l (mate l q).1 (if (mate l q).2 then 1 - τ else τ)).proj.1) :
    p = q ∧ σ = τ := by
  obtain ⟨hpm, hpi, -, -⟩ := hl.mate_spec (hA p hp)
  obtain ⟨hqm, hqi, -, -⟩ := hl.mate_spec (hA q hq)
  set a := mate l p with ha
  set b := mate l q with hb
  have hσ' : (if a.2 then 1 - σ else σ) ∈ Icc (0 : ℝ) 1 := by
    cases a.2 <;> simp <;> constructor <;> linarith [hσ.1, hσ.2]
  have hτ' : (if b.2 then 1 - τ else τ) ∈ Icc (0 : ℝ) 1 := by
    cases b.2 <;> simp <;> constructor <;> linarith [hτ.1, hτ.2]
  have hm₁ := hΛ.strandCurve_mem hl hG hpm (τ := if a.2 then 1 - σ else σ)
    ⟨by linarith [hσ'.1], by linarith [hσ'.2]⟩
  have hm₂ := hΛ.strandCurve_mem hl hG hqm (τ := if b.2 then 1 - τ else τ)
    ⟨by linarith [hτ'.1], by linarith [hτ'.2]⟩
  have h₁ : G.band a.1.1 (G.strandCurve Λ l a.1 (if a.2 then 1 - σ else σ)) =
      G.band b.1.1 (G.strandCurve Λ l b.1 (if b.2 then 1 - τ else τ)) := h
  have he : a.1.1 = b.1.1 := by
    by_contra hne
    exact (hG.band_disjoint hne).notMem_of_mem_left (mem_image_of_mem _ hm₁)
      (h₁ ▸ mem_image_of_mem _ hm₂)
  rw [← he] at h₁ hm₂
  have hpl := (hG.band_patch a.1.1).injOn hm₁ hm₂ h₁
  have hpos := congrArg (fun z : Plane => z 1) hpl
  have htime := congrArg (fun z : Plane => z 0) hpl
  simp only [strandCurve] at hpos htime
  have hj : a.1 = b.1 := by
    refine Prod.ext he ?_
    have hpos' : Λ.pos a.1 = Λ.pos b.1 := by simpa using hpos
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := hΛ.separated _ hpm _ hqm he hlt
      rw [hpos', sub_self, mul_zero] at this
      linarith [hΛ.radius_pos _ hpm, hΛ.radius_pos _ hqm]
    · have := hΛ.separated _ hqm _ hpm he.symm hlt
      rw [hpos', sub_self, mul_zero] at this
      linarith [hΛ.radius_pos _ hpm, hΛ.radius_pos _ hqm]
  have hab : a = b := by
    refine Prod.ext hj ?_
    by_contra hne
    have : partner a = b := Prod.ext hj (by
      cases ha2 : a.2 <;> cases hb2 : b.2 <;> simp_all [partner])
    exact (hAm q (hA q hq)).1 hq (by rw [← hb, ← this]; exact hAp p hp)
  refine ⟨by rw [← hpi, ← hqi, hab], ?_⟩
  rw [← hab] at htime
  obtain ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩, c₁, c₂⟩ := hΛ.strand_bounds hl hG hpm
  have := hG.one_le_length a.1.1
  have hinj := (pieceTime_spec
      (A := circleWidth (G.width * Λ.pos a.1) - 1 + G.speed Λ l (a.1, false))
    (B := G.length a.1.1 + 1 - circleWidth (G.width * Λ.pos a.1) - G.speed Λ l (a.1, true))
    a₁ b₁ (by linarith)).2.1.injOn hσ' (by rw [← hab] at hτ'; exact hτ') (by simpa using htime)
  cases hr : a.2 <;> simp [hr] at hinj <;> linarith

end BandData.IsAdmissible

section Starts

variable (hl : IsState (fun s => (G.sideSquare s : ℕ)) l) {A : Set (Port (Fin G.numEdges))}
  (hA : ∀ p ∈ A, p ∈ ends l)
include hl hA

omit [TopologicalSpace F] in
/-- The successor permutes the pieces of a direction. -/
lemma BandData.bijective_pieceSucc (hAp : ∀ p ∈ A, partner (mate l p) ∈ A) :
    Bijective (G.pieceSucc l A hAp) := by
  have hAfin : Finite A := ((List.finite_toSet (ends l)).subset hA).to_subtype
  have hfinv : Injective fun p : A => (⟨partner (mate l p.1), hAp _ p.2⟩ : A) := by
    intro a b hab
    have h := congrArg (fun z : A => partner z.1) hab
    simp only [partner, Bool.not_not] at h
    have h' := congrArg (mate l) h
    rw [(hl.mate_spec (hA _ a.2)).2.1, (hl.mate_spec (hA _ b.2)).2.1] at h'
    exact Subtype.ext h'
  refine Finite.injective_iff_bijective.1 fun x y h => ?_
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  cases b <;> cases d <;> simp [pieceSucc] at h
  · exact congrArg (·, false) h
  · exact congrArg (·, true) (hfinv (Subtype.ext h))

omit [IsManifold I ∞ F] [FiniteDimensional ℝ E] in
/-- The routed pieces of a direction cover the framed points of the routing. -/
lemma BandData.iUnion_routedPiece
    (hmate : ∀ p ∈ ends l, ∀ τ,
      G.routedPoint I Λ W (ChordCalculus.mate l p) τ = G.routedPoint I Λ W p (1 - τ))
    (hAm : ∀ p ∈ ends l, p ∈ A ↔ ChordCalculus.mate l p ∉ A)
    (hAp : ∀ p ∈ A, partner (ChordCalculus.mate l p) ∈ A) :
    ⋃ x : A × Bool, (fun τ => G.routedPiece I Λ l W A x τ) '' Icc 0 1 =
      G.routedSet I Λ l W := by
  have hrev : ∀ (f : ℝ → TangentBundle (I.prod 𝓘(ℝ)) (F × openUnitInterval)),
      (fun τ => f (1 - τ)) '' Icc 0 1 = f '' Icc 0 1 := fun f => by
    rw [show (fun τ => f (1 - τ)) = f ∘ fun τ => 1 - τ from rfl, image_comp,
      image_const_sub_Icc]
    norm_num
  refine subset_antisymm (iUnion_subset fun x => ?_) (iUnion₂_subset fun p hp => union_subset ?_ ?_)
  · obtain ⟨⟨p, hp⟩, b⟩ := x
    have hpe := hA p hp
    cases b
    · refine subset_trans ?_ (subset_biUnion_of_mem (show p ∈ {q | q ∈ ends l} from hpe))
      simp only [routedPiece, Bool.false_eq_true, if_false]
      exact subset_union_left
    · refine subset_trans ?_ (subset_biUnion_of_mem
        (show ChordCalculus.mate l p ∈ {q | q ∈ ends l} from (hl.mate_spec hpe).1))
      simp only [routedPiece, if_true]
      refine subset_trans ?_ subset_union_right
      cases (ChordCalculus.mate l p).2
      · simp
      · simpa using (hrev _).subset
  · by_cases hpA : p ∈ A
    · refine subset_iUnion_of_subset (⟨p, hpA⟩, false) ?_
      simp [routedPiece]
    · obtain ⟨hqe, hqi, -, -⟩ := hl.mate_spec hp
      have hqA : ChordCalculus.mate l p ∈ A := by
        by_contra hn
        exact hpA ((hAm p hp).2 hn)
      refine subset_iUnion_of_subset (⟨ChordCalculus.mate l p, hqA⟩, false) ?_
      simp only [routedPiece, Bool.false_eq_true, if_false]
      rw [funext fun τ => hmate p hp τ]
      exact (hrev _).superset
  · have key : ∀ u, u ∈ ends l → u ∉ A → G.strandPoint I Λ l u.1 '' Icc 0 1 ⊆
        ⋃ x : A × Bool, (fun τ => G.routedPiece I Λ l W A x τ) '' Icc 0 1 := by
      intro u hu huA
      have hqA : ChordCalculus.mate l u ∈ A := by
        by_contra hn
        exact huA ((hAm u hu).2 hn)
      refine subset_iUnion_of_subset (⟨ChordCalculus.mate l u, hqA⟩, true) ?_
      simp only [routedPiece, if_true, (hl.mate_spec hu).2.1]
      cases u.2
      · simp
      · simpa using (hrev _).superset
    by_cases hpA : p ∈ A
    · obtain ⟨⟨⟨a, ha⟩, b⟩, he⟩ := (bijective_pieceSucc hl hA hAp).2 (⟨p, hpA⟩, false)
      have he' : partner (ChordCalculus.mate l a) = p := by
        cases b <;> simp [pieceSucc] at he ⊢; exact he
      have := key (ChordCalculus.mate l a) (hl.mate_spec (hA a ha)).1 ((hAm a (hA a ha)).1 ha)
      rwa [show (ChordCalculus.mate l a).1 = p.1 by rw [← he']; rfl] at this
    · exact key p hp hpA

end Starts

section Family

variable {Λs : ℝ → Layout (Fin G.numEdges)} {Ws : ℝ → Routing (Fin G.numEdges)}
  (hsm : Layout.IsSmooth Λs) (hadm : ∀ s, G.IsAdmissible (Λs s) l)
  (hl : IsState (fun s => (G.sideSquare s : ℕ)) l)
include hsm hadm hl

/-- The curves of the strands of a smooth family of admissible layouts are smooth. -/
lemma contDiff_strandCurve (hG : IsBandGraph o G) {p : Port (Fin G.numEdges)} (hp : p ∈ ends l) :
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
  have hsp : ∀ b, ContDiff ℝ ∞ fun a : ℝ × ℝ => G.speed (Λs a.1) l (p.1, b) := fun b =>
    (hr _).mul (hnorm _ (G.mem_both hl hp b))
  have hw : ContDiff ℝ ∞ fun a : ℝ × ℝ => circleWidth (G.width * (Λs a.1).pos p.1) := by
    simpa [portHeight] using hcw _ (G.mem_both hl hp false)
  have ht : ContDiff ℝ ∞ fun a : ℝ × ℝ => pieceTime
      (circleWidth (G.width * (Λs a.1).pos p.1) - 1 + G.speed (Λs a.1) l (p.1, false))
      (G.length p.1.1 + 1 - circleWidth (G.width * (Λs a.1).pos p.1) -
        G.speed (Λs a.1) l (p.1, true))
      (G.speed (Λs a.1) l (p.1, false)) (G.speed (Λs a.1) l (p.1, true)) a.2 :=
    contDiff_pieceTime.comp (((hw.sub contDiff_const).add (hsp false)).prodMk
      (((contDiff_const.sub hw).sub (hsp true)).prodMk
        ((hsp false).prodMk ((hsp true).prodMk contDiff_snd))))
  refine (contDiff_piLp 2).2 fun i => ?_
  fin_cases i
  · simpa [strandCurve] using ht
  · simpa [strandCurve, Function.comp_def] using (hsm.pos p.1).comp contDiff_fst

variable (hG : IsBandGraph o G) (hW : ∀ s, G.IsRouting (Λs s) l (Ws s))
  (hc : ∀ p ∈ ends l, ContDiff ℝ ∞ fun a : ℝ × ℝ => (Ws a.1).curve p a.2)
  {A : Set (Port (Fin G.numEdges))} (hA : ∀ p ∈ A, p ∈ ends l)
include hG hW hc hA

/-- Each piece of a smooth family of routings is smooth. -/
lemma contMDiffOn_routedPiece
    (hh : ∀ p ∈ ends l, ContDiff ℝ ∞ fun a : ℝ × ℝ => (Ws a.1).height p a.2) (x : A × Bool) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ)).tangent ∞
      (fun a => G.routedPiece I (Λs a.1) l (Ws a.1) A x a.2)
      (univ ×ˢ Ioo (-(1 / 3)) (4 / 3)) := by
  have hdir : ∀ b : Bool, ContDiff ℝ ∞ fun a : ℝ × ℝ => (a.1, if b then 1 - a.2 else a.2) :=
    fun b => by cases b <;> simp <;> fun_prop
  obtain ⟨⟨p, hp⟩, b⟩ := x
  have hpe := hA p hp
  have hqe := (hl.mate_spec hpe).1
  cases b
  · simp only [routedPiece, routedPoint, Bool.false_eq_true, if_false]
    refine contMDiffOn_verticalPoint
      ((hG.disc_patch _).smooth.comp (hc p hpe).contMDiff.contMDiffOn fun a ha => ?_)
      (hh p hpe) (fun a => (hW a.1).height_mem p hpe _) (hsm.scale.comp contDiff_fst)
    exact vertexSquare_subset_vertexBox
      (mem_vertexSquare_of_norm_lt ((hW a.1).norm_lt p hpe _ ha.2))
  · simp only [routedPiece, strandPoint, if_true]
    have hc' := (contDiff_strandCurve hsm hadm hl hG hqe).comp (hdir (ChordCalculus.mate l p).2)
    refine contMDiffOn_verticalPoint
      ((hG.band_patch _).smooth.comp hc'.contMDiff.contMDiffOn fun a ha => ?_)
      ((hsm.base _).comp contDiff_fst) (fun a => (hadm a.1).base_mem _ hqe)
      (hsm.scale.comp contDiff_fst)
    refine (hadm a.1).strandCurve_mem hl hG hqe ?_
    cases (ChordCalculus.mate l p).2 <;> simp <;> constructor <;> linarith [ha.2.1, ha.2.2]

omit hsm hc in
/-- A routed piece is continued by its successor. -/
lemma routedPiece_next (hAp : ∀ p ∈ A, partner (ChordCalculus.mate l p) ∈ A) (x : A × Bool)
    (s τ : ℝ) (hτ : |τ| < 1 / 3) :
    G.routedPiece I (Λs s) l (Ws s) A x (1 + τ) =
      G.routedPiece I (Λs s) l (Ws s) A (G.pieceSucc l A hAp x) τ := by
  obtain ⟨⟨p, hp⟩, b⟩ := x
  obtain ⟨hqe, hqi, -, -⟩ := hl.mate_spec (hA p hp)
  cases b
  · simp only [routedPiece, pieceSucc, Bool.false_eq_true, if_false, if_true]
    have h := (hW s).routedPoint_mate (I := I) hl (hA p hp) (-τ)
    rw [show (1 : ℝ) - -τ = 1 + τ by ring] at h
    exact h.symm.trans ((hW s).routedPoint_eq_strandPoint (hadm s) hl hG hqe hτ)
  · simp only [routedPiece, pieceSucc, Bool.false_eq_true, if_false, if_true]
    have h := (hW s).routedPoint_eq_strandPoint (hadm s) hl (I := I) hG (hl.partner_mem _ hqe)
      (t := -τ) (by rwa [abs_neg])
    rw [neg_neg] at h
    rw [h]
    cases hb : (ChordCalculus.mate l p).2 <;> simp [partner, hb]

/-- A routed piece is a band. -/
lemma linearIndependent_routedPiece
    (hh : ∀ p ∈ ends l, ContDiff ℝ ∞ fun a : ℝ × ℝ => (Ws a.1).height p a.2) (x : A × Bool)
    (s τ : ℝ) (hτ : τ ∈ Ico (0 : ℝ) 1) :
    LinearIndependent ℝ
      ![curveVelocity (I.prod 𝓘(ℝ))
          (fun u => (G.routedPiece I (Λs s) l (Ws s) A x u).proj) τ,
        (G.routedPiece I (Λs s) l (Ws s) A x τ).2] := by
  have hdir : ∀ b : Bool, ContDiff ℝ ∞ fun a : ℝ × ℝ => (a.1, if b then 1 - a.2 else a.2) :=
    fun b => by cases b <;> simp <;> fun_prop
  obtain ⟨⟨p, hp⟩, b⟩ := x
  have hpe := hA p hp
  obtain ⟨hqe, -⟩ := hl.mate_spec hpe
  have hsnd : ContDiff ℝ ∞ fun t : ℝ => (s, t) := contDiff_prodMk_right s
  cases b
  · simp only [routedPiece, routedPoint]
    have hγ : ContDiff ℝ ∞ ((Ws s).curve p) := by
      simpa only [Function.comp_def] using (hc p hpe).comp hsnd
    have hz : ContDiff ℝ ∞ ((Ws s).height p) := by
      simpa only [Function.comp_def] using (hh p hpe).comp hsnd
    obtain ⟨h1, h2⟩ := (hG.disc_patch (G.sideSquare (side p))).velocity_comp
      (γ := (Ws s).curve p) (t := τ) isOpen_vertexBox (hγ.differentiable (by simp) τ)
      (vertexSquare_subset_vertexBox (mem_vertexSquare_of_norm_lt
        ((hW s).norm_lt p hpe τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)))
      ((hW s).deriv_ne_zero p hpe τ hτ)
    exact linearIndependent_verticalPoint (c := G.disc (G.sideSquare (side p)) ∘ (Ws s).curve p)
      (z := (Ws s).height p) h1 hz (fun t => (hW s).height_mem p hpe t) h2
      (hadm s).scale_pos.ne'
  · simp only [routedPiece, strandPoint]
    have hγ : ContDiff ℝ ∞ fun t => G.strandCurve (Λs s) l (ChordCalculus.mate l p).1
        (if (ChordCalculus.mate l p).2 then 1 - t else t) := by
      simpa only [Function.comp_def] using
        ((contDiff_strandCurve hsm hadm hl hG hqe).comp (hdir (ChordCalculus.mate l p).2)).comp hsnd
    have hτ' : (if (ChordCalculus.mate l p).2 then 1 - τ else τ) ∈ Icc (0 : ℝ) 1 := by
      cases (ChordCalculus.mate l p).2 <;> simp <;> constructor <;> linarith [hτ.1, hτ.2]
    obtain ⟨h1, h2⟩ := (hG.band_patch (ChordCalculus.mate l p).1.1).velocity_comp
      (γ := fun t => G.strandCurve (Λs s) l (ChordCalculus.mate l p).1
          (if (ChordCalculus.mate l p).2 then 1 - t else t))
      (t := τ) (isOpen_bandBox _)
      (hγ.differentiable (by simp) τ) ((hadm s).strandCurve_mem hl hG hqe
        ⟨by linarith [hτ'.1], by linarith [hτ'.2]⟩) (by
        intro h0
        obtain ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩, c₁, c₂⟩ := (hadm s).strand_bounds hl hG hqe
        have := hG.one_le_length (ChordCalculus.mate l p).1.1
        set r := (ChordCalculus.mate l p).1
        set g := pieceTime (circleWidth (G.width * (Λs s).pos r) - 1 +
          G.speed (Λs s) l (r, false)) (G.length r.1 + 1 -
          circleWidth (G.width * (Λs s).pos r) - G.speed (Λs s) l (r, true))
          (G.speed (Λs s) l (r, false)) (G.speed (Λs s) l (r, true))
        have ht := (pieceTime_spec (A := circleWidth (G.width * (Λs s).pos r) - 1 +
          G.speed (Λs s) l (r, false)) (B := G.length r.1 + 1 -
          circleWidth (G.width * (Λs s).pos r) - G.speed (Λs s) l (r, true)) a₁ b₁
          (by linarith)).1 _ hτ'
        have hg0 : HasDerivAt g (deriv g (if (ChordCalculus.mate l p).2 then 1 - τ else τ))
            (if (ChordCalculus.mate l p).2 then 1 - τ else τ) :=
          (differentiableAt_of_deriv_ne_zero ht.ne').hasDerivAt
        have hg1 : HasDerivAt (fun t : ℝ => if (ChordCalculus.mate l p).2 then 1 - t else t)
            (if (ChordCalculus.mate l p).2 then -1 else 1) τ := by
          cases (ChordCalculus.mate l p).2
          · simpa using hasDerivAt_id' τ
          · simpa using (hasDerivAt_id' τ).const_sub 1
        have hg := HasDerivAt.comp (h₂ := g)
            (h := fun t : ℝ => if (ChordCalculus.mate l p).2 then 1 - t else t)
          τ hg0 hg1
        have h := ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 2 => ℝ) 0).hasFDerivAt).comp_hasDerivAt τ
          (hγ.differentiable (by simp) τ).hasDerivAt
        rw [h0, map_zero] at h
        have hz := hg.unique (h.congr_of_eventuallyEq (.of_forall fun t => ?_))
        swap
        · simp [g, strandCurve]
        rcases mul_eq_zero.1 hz with hz | hz
        · exact ht.ne' hz
        · revert hz; cases (ChordCalculus.mate l p).2 <;> simp)
    exact linearIndependent_verticalPoint
      (c := G.band (ChordCalculus.mate l p).1.1 ∘ fun t => G.strandCurve (Λs s) l
          (ChordCalculus.mate l p).1
        (if (ChordCalculus.mate l p).2 then 1 - t else t)) h1 contDiff_const
      (fun _ => (hadm s).base_mem _ hqe) h2 (hadm s).scale_pos.ne'

/-- The pieces of a smooth family of routings form a family of pieces. -/
theorem isPieceFamily_routed
    (hh : ∀ p ∈ ends l, ContDiff ℝ ∞ fun a : ℝ × ℝ => (Ws a.1).height p a.2)
    (hAm : ∀ p ∈ ends l, p ∈ A ↔ ChordCalculus.mate l p ∉ A)
    (hAp : ∀ p ∈ A, partner (ChordCalculus.mate l p) ∈ A) (succ : Equiv.Perm (A × Bool))
    (hsucc : ∀ x, succ x = G.pieceSucc l A hAp x) :
    IsPieceFamily succ fun x a => G.routedPiece I (Λs a.1) l (Ws a.1) A x a.2 where
  smooth := contMDiffOn_routedPiece hsm hadm hl hG hW hc hA hh
  next x s τ hτ := hsucc x ▸ routedPiece_next hadm hl hG hW hA hAp x s τ hτ
  independent x s τ hτ := linearIndependent_routedPiece hsm hadm hl hG hW hc hA hh x s τ hτ
  injective := by
    rintro s ⟨⟨p, hp⟩, b⟩ ⟨⟨q, hq⟩, c⟩ σ hσ τ hτ h
    cases b <;> cases c <;> simp only [routedPiece, Bool.false_eq_true, if_false, if_true] at h
    · obtain ⟨rfl, rfl⟩ : p = q ∧ σ = τ := by
        refine ((hW s).chord_chord_fst (hadm s) hl hG hA hAm hp hq hσ hτ
          (congrArg Prod.fst h)).resolve_right ?_
        rintro ⟨hnd, hv, hxy, hlt⟩
        have h₂ := congrArg (fun z : F × openUnitInterval => (z.2 : ℝ)) h
        simp only [routedPoint, verticalPoint_snd _ ((hW s).height_mem p (hA p hp) _),
          verticalPoint_snd _ ((hW s).height_mem q (hA q hq) _)] at h₂
        exact (hW s).apart p (hA p hp) q (hA q hq) hnd hv σ hσ τ hτ hxy hlt h₂
      exact ⟨rfl, rfl⟩
    · exact ((hW s).chord_strand (hadm s) hl hG hA hAm hp hq hσ hτ (congrArg Prod.fst h)).elim
    · exact ((hW s).chord_strand (hadm s) hl hG hA hAm hq hp hτ hσ
        (congrArg Prod.fst h).symm).elim
    · obtain ⟨rfl, rfl⟩ := (hadm s).strand_strand hl hG hA hAm hAp hp hq hσ hτ
        (congrArg Prod.fst h)
      exact ⟨rfl, rfl⟩

omit hA in
/-- For a smooth family of routings there is a family of pieces through the framed points of each
of its members. -/
theorem exists_isPieceFamily_routed
    (hh : ∀ p ∈ ends l, ContDiff ℝ ∞ fun a : ℝ × ℝ => (Ws a.1).height p a.2) :
    ∃ (ι : Type) (_ : Finite ι) (succ : Equiv.Perm ι)
      (P : ι → ℝ × ℝ → TangentBundle (I.prod 𝓘(ℝ)) (F × openUnitInterval)),
      IsPieceFamily succ P ∧
        ∀ s, ⋃ x, (fun τ => P x (s, τ)) '' Icc 0 1 = G.routedSet I (Λs s) l (Ws s) := by
  obtain ⟨A, hA, hAm, hAp⟩ := hl.exists_starts
  have hAfin : Finite A := ((List.finite_toSet (ends l)).subset hA).to_subtype
  have h := isPieceFamily_routed (I := I) hsm hadm hl hG hW hc hA hh hAm hAp
    (Equiv.ofBijective _ (bijective_pieceSucc hl hA hAp)) fun _ => rfl
  refine ⟨A × Bool, inferInstance, _, _, h, fun s => ?_⟩
  dsimp only
  rw [← iUnion_routedPiece (I := I) hl hA (fun p hp τ => (hW s).routedPoint_mate hl hp τ) hAm hAp]

omit hA in
/-- The members of a smooth family of routings give isotopic links. -/
theorem isIsotopic_of_isRouting [T2Space F]
    (hh : ∀ p ∈ ends l, ContDiff ℝ ∞ fun a : ℝ × ℝ => (Ws a.1).height p a.2)
    {L L' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)}
    (hL : L.support = G.routedSet I (Λs 0) l (Ws 0))
    (hL' : L'.support = G.routedSet I (Λs 1) l (Ws 1)) : L.IsIsotopic L' := by
  obtain ⟨ι, _, succ, P, hP, hs⟩ := exists_isPieceFamily_routed (I := I) hsm hadm hl hG hW hc hh
  exact hP.isIsotopic (hL.trans (hs 0).symm) (hL'.trans (hs 1).symm)

end Family

section Link

variable (hG : IsBandGraph o G) (hl : IsState (fun s => (G.sideSquare s : ℕ)) l)
  (hΛ : G.IsAdmissible Λ l) (hW : G.IsRouting Λ l W)
  (hc : ∀ p ∈ ends l, ContDiff ℝ ∞ (W.curve p)) (hh : ∀ p ∈ ends l, ContDiff ℝ ∞ (W.height p))
include hG hl hΛ hW hc hh

/-- A routing gives a vertically framed link. -/
theorem exists_routedLink :
    ∃ L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval),
      L.support = G.routedSet I Λ l W ∧ L.IsVerticallyFramed := by
  obtain ⟨ι, _, succ, P, hP, hs⟩ := exists_isPieceFamily_routed (I := I) (Λs := fun _ => Λ)
    (Ws := fun _ => W) ⟨fun _ => contDiff_const, fun _ => contDiff_const, fun _ => contDiff_const,
      fun _ => contDiff_const, contDiff_const⟩ (fun _ => hΛ) hl hG (fun _ => hW)
    (fun p hp => (hc p hp).comp contDiff_snd) fun p hp => (hh p hp).comp contDiff_snd
  obtain ⟨L, hL⟩ := hP.exists_framedLink 0
  refine ⟨L, hL.trans (hs 0), fun i t => ⟨Λ.scale, hΛ.scale_pos, ?_⟩⟩
  have h : L.band i t ∈ G.routedSet I Λ l W :=
    (hL.trans (hs 0)).subset (mem_iUnion.2 ⟨i, t, rfl⟩)
  simp only [routedSet, mem_iUnion] at h
  obtain ⟨p, hp, ⟨τ, -, e⟩ | ⟨τ, -, e⟩⟩ := h <;> rw [← e] <;> rfl

end Link

end Canon.Skein.BandModel
