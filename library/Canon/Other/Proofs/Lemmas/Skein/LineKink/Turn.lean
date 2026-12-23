import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PositiveEmbedding
import Canon.Other.Proofs.Lemmas.Skein.LineKink.Families
import Canon.Other.Proofs.Lemmas.Skein.WindowEmbedding

/-!
# One full turn of the framing

A kink in a straight window has `-A³` times the class of the line: one smoothing is the line, the
other the line with a trivial circle. The kink is isotopic to the line with a framing that makes
one full turn, so this turn multiplies the class by `-A³`.

What only concerns sets of framed points in the window is stated for such sets, so that it serves
links of other kinds as well.
-/

noncomputable section

open Real Set Filter
open scoped ContDiff Topology Manifold

namespace Canon.Skein.LineKink

/-- The linear part of the passage from the coordinates of the crossing to those of the window. -/
def toWindowLinear : Space ≃L[ℝ] Space :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => !₂[(p 0 - p 1) / 32, (p 0 + p 1) / 32, p 2]
      map_add' := fun p q => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c p => by ext i; fin_cases i <;> simp <;> ring
      invFun := fun p => !₂[16 * (p 1 + p 0), 16 * (p 1 - p 0), p 2]
      left_inv := fun p => by ext i; fin_cases i <;> simp <;> ring
      right_inv := fun p => by ext i; fin_cases i <;> simp <;> ring }

lemma toWindowLinear_apply (p : Space) :
    toWindowLinear p = !₂[(p 0 - p 1) / 32, (p 0 + p 1) / 32, p 2] := rfl

lemma toWindowLinear_vertical : toWindowLinear vertical = vertical := by
  ext i; fin_cases i <;> simp [toWindowLinear_apply, vertical]

lemma det_toWindowLinear_pos :
    0 < Matrix.det (Matrix.of fun i j => toWindowLinear (EuclideanSpace.single j 1) i) := by
  simp [Matrix.det_fin_three, toWindowLinear_apply]
  norm_num

/-- The coordinates of the crossing, seen in the window. -/
def toWindow (p : Space) : Space := boxPt 0 0 0 + toWindowLinear p

lemma toWindow_pt (u w z : ℝ) : toWindow (Closure.pt u w z) = boxPt u w z := by
  ext i; fin_cases i <;> simp [toWindow, toWindowLinear_apply, boxPt] <;> ring

lemma isPositiveEmbedding_toWindow : IsPositiveEmbedding (standardOrientation 3) toWindow :=
  ⟨(toWindowLinear.toHomeomorph.trans (Homeomorph.addLeft (boxPt 0 0 0))).isOpenEmbedding,
    (contDiff_const.add toWindowLinear.contDiff).contMDiff, finrank_euclideanSpace_fin,
    Closure.isPositiveFrame_affine _ _ det_toWindowLinear_pos _⟩

lemma toWindow_mem {p : Space} (hp : p ∈ modelBox) : toWindow p ∈ modelBox := by
  rw [Closure.exists_pt p, toWindow_pt]
  rw [Closure.exists_pt p] at hp
  obtain ⟨hu, hw⟩ := Closure.abs_lt_two_of_mem_modelBox hp
  obtain ⟨-, -, hz⟩ := Closure.pt_mem_modelBox.1 hp
  intro i
  fin_cases i
  · obtain ⟨h1, h2⟩ := abs_lt.1 hu
    simp [abs_div, abs_lt, div_lt_one]
    constructor <;> linarith
  · simp [abs_div, div_lt_one]
    linarith
  · simpa using hz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {φ : Space → M}

variable (I) in
/-- The vertically framed points of the manifold given in the coordinates of the crossing. -/
def pieces (φ : Space → M) (P : Set Space) : Set (TangentBundle I M) :=
  (fun p => framed I φ (toWindow p, vertical)) '' {p ∈ P | toWindow p ∈ modelBox}

omit [ChartedSpace H M] in
lemma mem_range_iff_pieces {P : Set Space} {f : ℝ → Space × Space} {g : ℝ → Space} (c : ℝ)
    (hc : c ≠ 0)
    (h : ∀ σ, f σ = (toWindow (g (c * σ)), vertical)) (hP : P = range g) :
    range f = (fun p => (toWindow p, vertical)) '' P := by
  subst hP
  rw [← range_comp]
  ext q
  constructor
  · rintro ⟨σ, rfl⟩; exact ⟨c * σ, (h σ).symm⟩
  · rintro ⟨τ, rfl⟩
    exact ⟨τ / c, by rw [h, mul_div_cancel₀ τ hc]; rfl⟩

variable [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
lemma localPiece_toWindow (hφ : ContMDiff (𝓡 3) I ∞ φ) (S : Set Space) :
    localPiece (I := I) (φ ∘ toWindow) S =
      (fun p => framed I φ (toWindow p, vertical)) '' (S ∩ modelBox) := by
  rw [localPiece]
  refine image_congr fun p _ => ?_
  rw [tangentMap_comp_at _ (hφ.mdifferentiableAt (by simp))
    (isPositiveEmbedding_toWindow.2.1.mdifferentiableAt (by simp))]
  refine congrArg (tangentMap (𝓡 3) I φ) (Bundle.TotalSpace.ext rfl (heq_of_eq ?_))
  show differential (𝓡 3) (𝓡 3) toWindow p vertical = vertical
  rw [Closure.differential_eq_fderiv]
  show fderiv ℝ (fun p => boxPt 0 0 0 + toWindowLinear p) p vertical = vertical
  rw [(toWindowLinear.hasFDerivAt.const_add _).fderiv]
  exact toWindowLinear_vertical

variable {L : FramedLink I M} {i₀ : Fin L.numComponents} {t₀ h : ℝ}

omit [IsManifold I ∞ M] in
/-- A set of framed points that has the kink's points outside the cube of the crossing agrees there
with a model, once it does inside. -/
lemma agreesWith_pieces [IsManifold I ∞ M] (hφ : ContMDiff (𝓡 3) I ∞ φ)
    (hinj : Function.Injective φ) (X : Set (TangentBundle I M)) {P S : Set Space}
    {Y : Set (TangentBundle I M)}
    (hY : Y = {q ∈ X | q.proj ∉ φ '' modelBox} ∪ pieces I φ P)
    (hin : P ∩ modelBox = S ∩ modelBox) (hout : P \ modelBox = range kinkPt \ modelBox) :
    Disjoint (Bundle.TotalSpace.proj ''
        ({q ∈ X | q.proj ∉ φ '' modelBox} ∪ pieces I φ (range kinkPt \ modelBox)))
        ((φ ∘ toWindow) '' modelBox) ∧
      Y = ({q ∈ X | q.proj ∉ φ '' modelBox} ∪ pieces I φ (range kinkPt \ modelBox)) ∪
        localPiece (φ ∘ toWindow) S := by
  constructor
  · rw [Set.disjoint_left]
    rintro _ ⟨q, hq | ⟨p, ⟨⟨-, hp⟩, -⟩, rfl⟩, rfl⟩ ⟨p', hp', e⟩
    · exact hq.2 ⟨_, toWindow_mem hp', e⟩
    · exact hp (isPositiveEmbedding_toWindow.1.injective
        (hinj (e : φ (toWindow p') = φ (toWindow p))) ▸ hp')
  · rw [hY, localPiece_toWindow hφ, ← hin, ← hout, union_assoc]
    congr 1
    rw [pieces, pieces, ← image_union]
    refine congrArg _ (Set.ext fun p => ?_)
    constructor
    · rintro ⟨hp, hw⟩
      by_cases hb : p ∈ modelBox
      exacts [.inr ⟨hp, hb⟩, .inl ⟨⟨hp, hb⟩, hw⟩]
    · rintro (⟨⟨hp, -⟩, hw⟩ | ⟨hp, hb⟩)
      exacts [⟨hp, hw⟩, ⟨hp, toWindow_mem hb⟩]

omit [IsManifold I ∞ M] in
/-- In the cube the framed points of a vertical curve are its pieces. -/
lemma framed_image_range_eq_pieces {f : ℝ → Space × Space} {c : ℝ} (hc : c ≠ 0) {g : ℝ → Space}
    (hg : ∀ σ, f σ = (toWindow (g (c * σ)), vertical)) :
    framed I φ '' {q ∈ range f | q.1 ∈ modelBox} = pieces I φ (range g) := by
  rw [mem_range_iff_pieces c hc hg rfl]
  ext q
  constructor
  · rintro ⟨_, ⟨⟨p, hp, rfl⟩, hbox⟩, rfl⟩; exact ⟨p, ⟨hp, hbox⟩, rfl⟩
  · rintro ⟨p, ⟨hp, hbox⟩, rfl⟩; exact ⟨_, ⟨⟨p, hp, rfl⟩, hbox⟩, rfl⟩

/-- The rounded oval is the model of the trivial circle in a window beside the line. -/
lemma range_roundU_one : range (fun θ => Closure.pt (roundU 1 θ) (4 * sin θ) 0) =
    Closure.window (-8) '' (unknotModel ∩ modelBox) := by
  ext q
  constructor
  · rintro ⟨θ, rfl⟩
    refine ⟨!₂[-(cos θ) / 2, sin θ / 2, 0], ⟨⟨?_, by simp⟩, fun i => ?_⟩, ?_⟩
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination (1 / 4 : ℝ) * sin_sq_add_cos_sq θ
    · fin_cases i <;> simp [abs_div] <;>
        linarith [abs_cos_le_one θ, abs_sin_le_one θ]
    · simp only [Closure.window_eq, Closure.pt_eq_iff, roundU, smoothTransition.one]
      refine ⟨?_, ?_, ?_⟩ <;> simp <;> ring
  · rintro ⟨p, ⟨⟨hp, hz⟩, -⟩, rfl⟩
    obtain ⟨t, hs, hc⟩ := Closure.exists_sn_cn (S := 2 * p 1) (C := -(2 * p 0))
      (by linear_combination 4 * hp)
    refine ⟨2 * π * t, ?_⟩
    simp only [Closure.window_eq, Closure.pt_eq_iff, roundU, smoothTransition.one, hz]
    simp only [Closure.sn] at hs
    simp only [Closure.cn] at hc
    refine ⟨?_, ?_, trivial⟩ <;> simp [hs, hc] <;> ring

variable (I) in
/-- The vertically framed oval in the window, at a stage of its rounding. -/
def ovalPieces (φ : Space → M) (s : ℝ) : Set (TangentBundle I M) :=
  (fun p => framed I φ (toWindow p, vertical)) ''
    range fun θ => Closure.pt (roundU s θ) (4 * sin θ) 0

omit [IsManifold I ∞ M] in
lemma roundPt_mem_modelBox (s θ : ℝ) : boxPt (roundU s θ) (4 * sin θ) 0 ∈ modelBox := by
  obtain ⟨h1, h2⟩ := roundU_mem s θ
  intro i
  fin_cases i
  · simp [abs_div, abs_lt, div_lt_one]
    constructor <;> linarith
  · simp [abs_div, div_lt_one]
    linarith [abs_sin_le_one θ]
  · simp

/-- A point right of the oval is not on it. -/
lemma roundPt_ne {p : Space} (h : -(3 / 32) < p 0) (s θ : ℝ) :
    boxPt (roundU s θ) (4 * sin θ) 0 ≠ p := fun e => by
  have e' := congrArg (fun p : Space => p 0) e
  simp only [boxPt_zero] at e'
  linarith [(roundU_mem s θ).2]

/-- The ridge stays right of the oval. -/
lemma ridgeFlatten_pos (s σ : ℝ) : -(3 / 32) < (ridgeFlatten (s, σ)).1 0 := by
  have : 0 <
      (1 - smoothTransition s) * stop (smoothingWidth (32 * σ)) + smoothTransition s * 3 := by
    obtain ⟨h1, h2⟩ := smoothTransition_mem s
    rcases h1.eq_or_lt with e | e
    · simp [← e, stop_smoothingWidth_pos]
    · nlinarith [mul_nonneg (sub_nonneg.2 h2) (stop_smoothingWidth_pos (32 * σ)).le]
  simp [ridgeFlatten]
  linarith

/-- The ridge ends as the axis. -/
lemma ridgeFlatten_one (σ : ℝ) : ridgeFlatten (1, σ) = (axis σ, vertical) := by
  simp [ridgeFlatten, smoothTransition.one, boxPt_axis]

omit [IsManifold I ∞ M] in
/-- The ridge and the oval are the pieces of the smoothing into a line and an oval. -/
lemma pieces_ridgePt_union_oval :
    pieces I φ (range ridgePt) ∪ ovalPieces I φ 0 = pieces I φ (range ridgePt ∪ range ovalPt) := by
  rw [ovalPieces, pieces, pieces]
  refine Eq.trans (image_union _ _ _).symm (congrArg _ (Set.ext fun p => ?_))
  constructor
  · rintro (⟨hp, hw⟩ | ⟨θ, rfl⟩)
    · exact ⟨.inl hp, hw⟩
    · refine ⟨.inr ⟨θ, by simp [ovalPt, roundU, smoothTransition.zero]⟩, ?_⟩
      rw [toWindow_pt]; exact roundPt_mem_modelBox 0 θ
  · rintro ⟨hp | ⟨θ, rfl⟩, hw⟩
    · exact .inl ⟨hp, hw⟩
    · exact .inr ⟨θ, by simp [ovalPt, roundU, smoothTransition.zero]⟩

namespace IsLineWindow

variable {β β' : ℝ × ℝ → Space × Space} (hW : IsLineWindow φ L i₀ t₀ h)
include hW

lemma support_spliced_pieces (hβ : IsLocalFamily β) {s c : ℝ} (hc : c ≠ 0) {g : ℝ → Space}
    (hg : ∀ σ, β (s, σ) = (toWindow (g (c * σ)), vertical)) :
    (hW.spliced hβ s).support =
      {q ∈ L.support | q.proj ∉ φ '' modelBox} ∪ pieces I φ (range g) := by
  rw [hW.support_spliced hβ, framed_image_range_eq_pieces hc hg]

lemma spliced_congr (hβ : IsLocalFamily β) (hβ' : IsLocalFamily β') {s s' : ℝ}
    (e : ∀ σ, β (s, σ) = β' (s', σ)) :
    (hW.spliced hβ s).IsIsotopic (hW.spliced hβ' s') :=
  FramedLink.isIsotopic_of_band_eq (Equiv.refl _) fun i => funext fun t => by
    show splicedBand φ L i₀ t₀ h β' i (s', t) = splicedBand φ L i₀ t₀ h β i (s, t)
    simp [splicedBand, e]

end IsLineWindow

/-- Two families of framed links that stay disjoint move the union by isotopy. -/
lemma union_isIsotopic {n m : ℕ} {Φ : Fin n → ℝ × ℝ → TangentBundle I M}
    {Ψ : Fin m → ℝ × ℝ → TangentBundle I M} (hΦ : FramedLink.IsSmoothFamily Φ)
    (hΨ : FramedLink.IsSmoothFamily Ψ)
    (hd : ∀ s, Disjoint (hΦ.member s).image (hΨ.member s).image) :
    ((hΦ.member 0).union (hΨ.member 0) (hd 0)).IsIsotopic
      ((hΦ.member 1).union (hΨ.member 1) (hd 1)) := by
  have key : ∀ s, ((hΦ.member s).union (hΨ.member s) (hd s)).IsIsotopic
      ((hΦ.append hΨ hd).member s) := fun s =>
    FramedLink.isIsotopic_of_band_eq (Equiv.refl _) fun i => funext fun t => by
      show Fin.append Φ Ψ i (s, t) = Fin.append (fun i t => Φ i (s, t)) (fun i t => Ψ i (s, t)) i t
      induction i using Fin.addCases with
      | left i => erw [Fin.append_left, Fin.append_left]
      | right i => erw [Fin.append_right, Fin.append_right]
  exact (key 0).trans _ _ _ ((hΦ.append hΨ hd).isIsotopic.trans _ _ _ ((key 1).symm _ _))

/-- The turned axis. -/
def turned : ℝ × ℝ → Space × Space := retwist oneTurn oneTurn

theorem isLocalFamily_turned : IsLocalFamily turned := by
  refine isLocalFamily_retwist contDiff_oneTurn contDiff_oneTurn fun σ hσ => ⟨rfl, ?_⟩
  rcases le_abs'.1 hσ with h | h
  · exact ⟨0, by rw [oneTurn_of_le h]; simp⟩
  · exact ⟨1, by rw [oneTurn_of_ge h]; simp⟩

/-- The kink becomes the axis with one full turn, and the smoothing into one line the axis, in
anything that is constant along local families. -/
lemma kink_chain {α : Type*} (f : ∀ (β : ℝ × ℝ → Space × Space), IsLocalFamily β → ℝ → α)
    (hiso : ∀ β hβ, f β hβ 0 = f β hβ 1)
    (hcongr : ∀ β β' hβ hβ' s s', (∀ σ, β (s, σ) = β' (s', σ)) → f β hβ s = f β' hβ' s') :
    f kinkRaise isLocalFamily_kinkRaise 0 = f turned isLocalFamily_turned 0 ∧
      f smoothStraighten isLocalFamily_smoothStraighten 0 =
        f smoothFlatten isLocalFamily_smoothFlatten 1 := by
  constructor
  · rw [hiso, hcongr kinkRaise kinkTurn _ isLocalFamily_kinkTurn 1 0 fun σ => ?_, hiso,
      hcongr kinkTurn kinkStraighten _ isLocalFamily_kinkStraighten 1 0 fun σ => ?_, hiso,
      hcongr kinkStraighten kinkFlatten _ isLocalFamily_kinkFlatten 1 0 fun σ => ?_, hiso,
      hcongr kinkFlatten turnFrame _ isLocalFamily_turnFrame 1 0 fun σ => ?_, hiso,
      hcongr turnFrame turned _ isLocalFamily_turned 1 0 fun σ => ?_]
    · simp [turnFrame, turned, retwist, smoothTransition.zero, smoothTransition.one, boxPt_axis]
    · simp [kinkFlatten, turnFrame, carried, smoothTransition.zero, smoothTransition.one]
    · simp [kinkStraighten, kinkFlatten, straightenVel, smoothTransition.zero,
        smoothTransition.one]
    · have e : straightenVel 0 σ = slantVel σ := by
        ext i; fin_cases i <;> simp [straightenVel, smoothTransition.zero]
      simp [kinkTurn, kinkStraighten, smoothTransition.zero, smoothTransition.one, e, vertical_eq]
    · simp [kinkRaise, kinkTurn, smoothTransition.zero, smoothTransition.one]
  · rw [hiso, hcongr smoothStraighten smoothFlatten _ isLocalFamily_smoothFlatten 1 0 fun σ => ?_,
      hiso]
    simp [smoothStraighten, smoothFlatten, smoothTransition.zero, smoothTransition.one]

/-- The smoothing into one line ends as the axis. -/
lemma smoothFlatten_one (σ : ℝ) : smoothFlatten (1, σ) = (axis σ, vertical) := by
  simp [smoothFlatten, smoothTransition.one, boxPt_axis]

variable (hW : IsLineWindow φ L i₀ t₀ h)
include hW

/-- The kink is the axis with one full turn. -/
lemma IsLineWindow.kink_isIsotopic_turned :
    (hW.spliced isLocalFamily_kinkRaise 0).IsIsotopic (hW.spliced isLocalFamily_turned 0) :=
  Quotient.exact (s := FramedLink.isotopySetoid I M) (kink_chain
    (fun _ hβ s => Quotient.mk (FramedLink.isotopySetoid I M) (hW.spliced hβ s))
    (fun _ hβ => Quotient.sound (hW.isIsotopic_spliced hβ))
    fun _ _ hβ hβ' _ _ e => Quotient.sound (hW.spliced_congr hβ hβ' e)).1

/-- The smoothing into one line is isotopic to the link. -/
lemma IsLineWindow.smoothing_isIsotopic :
    (hW.spliced isLocalFamily_smoothStraighten 0).IsIsotopic L :=
  Relation.EqvGen.trans _ _ _ (Quotient.exact (s := FramedLink.isotopySetoid I M) (kink_chain
    (fun _ hβ s => Quotient.mk (FramedLink.isotopySetoid I M) (hW.spliced hβ s))
    (fun _ hβ => Quotient.sound (hW.isIsotopic_spliced hβ))
    fun _ _ hβ hβ' _ _ e => Quotient.sound (hW.spliced_congr hβ hβ' e)).2)
    ((hW.spliced_isIsotopic_self _ fun σ _ => smoothFlatten_one σ).symm _ _)

lemma IsLineWindow.isSmoothFamily_oval :
    FramedLink.IsSmoothFamily fun i p => tangentMap (𝓡 3) I φ (ovalBand i p) :=
  ⟨fun i => (hW.smooth.contMDiff_tangentMap (by simp)).comp (isSmoothFamily_ovalBand.1 i),
    fun s => (isSmoothFamily_ovalBand.2 s).map hW.smooth hW.isOpenEmbedding.injective
      hW.injective_mfderiv⟩

/-- The oval inside the window, at a stage of its rounding. -/
def IsLineWindow.oval (s : ℝ) : FramedLink I M := hW.isSmoothFamily_oval.member s

lemma IsLineWindow.disjoint_oval {β : ℝ × ℝ → Space × Space} (hβ : IsLocalFamily β) {s : ℝ}
    (hpos : ∀ σ, |σ| < 1 → -(3 / 32) < (β (s, σ)).1 0) (s' : ℝ) :
    Disjoint (hW.spliced hβ s).image (hW.oval s').image := by
  rw [Set.disjoint_left]
  rintro x hx ho
  obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hx
  obtain ⟨j, u, e⟩ := FramedLink.mem_image.1 ho
  change φ (boxPt (roundU s' (2 * π * u)) (4 * sin (2 * π * u)) 0) =
    (splicedBand φ L i₀ t₀ h β i (s, t)).proj at e
  unfold splicedBand at e
  split_ifs at e with hi
  · exact roundPt_ne (hpos _ hi.2) s' (2 * π * u) (hW.isOpenEmbedding.injective e)
  · obtain ⟨hi', k, hk⟩ := hW.only i t ⟨_, roundPt_mem_modelBox _ _, e⟩
    refine hi ⟨hi', ?_⟩
    rw [hW.windowCoord_of_near hk, abs_div, abs_of_pos hW.pos, div_lt_one hW.pos]
    exact hk

lemma IsLineWindow.support_oval (s : ℝ) :
    (hW.oval s).support = ovalPieces I φ s := by
  unfold ovalPieces
  rw [← range_comp]
  ext q
  simp only [FramedLink.support, mem_iUnion, mem_range]
  constructor
  · rintro ⟨i, t, rfl⟩
    refine ⟨2 * π * t, ?_⟩
    simp only [Function.comp_apply, toWindow_pt]
    rfl
  · rintro ⟨θ, rfl⟩
    refine ⟨(0 : Fin 1), θ / (2 * π), ?_⟩
    simp only [Function.comp_apply, toWindow_pt]
    show framed I φ (boxPt (roundU s (2 * π * (θ / (2 * π))))
      (4 * sin (2 * π * (θ / (2 * π)))) 0, vertical) = _
    rw [mul_div_cancel₀ θ two_pi_pos.ne']

variable [FiniteDimensional ℝ E] {o : ManifoldOrientation I M}

omit hW in
/-- A round circle beside a straight line is a trivial circle: a ball in the window contains it
and misses every set that only meets the cube in the line. -/
lemma exists_circleWindow (hφ : IsPositiveEmbedding o φ) (X : Set (TangentBundle I M))
    (hX : ∀ q ∈ X, q.proj ∈ φ '' modelBox → ∃ σ, q.proj = φ (axis σ)) :
    ∃ χ : Space → M, IsPositiveEmbedding o χ ∧ range χ ⊆ range φ ∧
      Disjoint (Bundle.TotalSpace.proj '' X) (χ '' modelBox) ∧
      ovalPieces I φ 1 = localPiece χ unknotModel := by
  set χ : Space → M := (φ ∘ toWindow) ∘ Closure.window (-8)
  have hψ : IsPositiveEmbedding o (φ ∘ toWindow) :=
    isPositiveEmbedding_toWindow.comp hφ.2.1 hφ.1.injective
      hφ.isOrientationPreserving
  have hχ : IsPositiveEmbedding o χ :=
    (Closure.isPositiveEmbedding_window (-8)).comp hψ.2.1 hψ.1.injective hψ.isOrientationPreserving
  have hwin : ∀ p : Space, toWindow (Closure.window (-8) p) =
    boxPt (-8 + 8 * p 0) (8 * p 1) (p 2) :=
    fun p => by rw [Closure.window_eq, toWindow_pt]
  refine ⟨χ, hχ, range_subset_iff.2 fun p => mem_range_self _, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro _ hq ⟨p, hp, rfl⟩
    obtain ⟨q, hq, e⟩ := hq
    simp only [χ, Function.comp_apply, hwin] at e
    have hmem : boxPt (-8 + 8 * p 0) (8 * p 1) (p 2) ∈ modelBox := fun i => by
      fin_cases i
      · have := abs_lt.1 (hp 0)
        simp [abs_div, abs_lt, div_lt_one]
        constructor <;> linarith
      · simp [abs_div, abs_mul, div_lt_one]
        linarith [hp 1]
      · simpa using hp 2
    obtain ⟨σ, hσ⟩ := hX q hq ⟨_, hmem, e.symm⟩
    have e' := congrArg (fun p : Space => p 0) (hφ.1.injective (e.symm.trans hσ))
    simp [axis] at e'
    linarith [(abs_lt.1 (hp 0)).2]
  · rw [ovalPieces, range_roundU_one, image_image, localPiece]
    refine image_congr fun p _ => ?_
    have hd : differential (𝓡 3) (𝓡 3) (toWindow ∘ Closure.window (-8)) p vertical = vertical := by
      rw [Closure.differential_eq_fderiv]
      have h1 : HasFDerivAt (fun p => boxPt 0 0 0 + toWindowLinear p)
          (toWindowLinear : Space →L[ℝ] Space) (Closure.pt (-8) 0 0 + Closure.windowLinear p) :=
        toWindowLinear.hasFDerivAt.const_add _
      have h2 : HasFDerivAt (fun p => Closure.pt (-8) 0 0 + Closure.windowLinear p)
          (Closure.windowLinear : Space →L[ℝ] Space) p :=
              Closure.windowLinear.hasFDerivAt.const_add _
      rw [show toWindow ∘ Closure.window (-8) = (fun p => boxPt 0 0 0 + toWindowLinear p) ∘
        (fun p => Closure.pt (-8) 0 0 + Closure.windowLinear p) from rfl, (h1.comp p h2).fderiv]
      show toWindowLinear (Closure.windowLinear vertical) = vertical
      rw [show Closure.windowLinear vertical = vertical from Closure.windowLinear_single,
        toWindowLinear_vertical]
    rw [show χ = φ ∘ (toWindow ∘ Closure.window (-8)) from rfl,
      tangentMap_comp_at _ (hφ.2.1.mdifferentiableAt (by simp))
        ((isPositiveEmbedding_toWindow.2.1.comp
          (Closure.isPositiveEmbedding_window (-8)).2.1).mdifferentiableAt (by simp))]
    exact congrArg (tangentMap (𝓡 3) I φ) (Bundle.TotalSpace.ext rfl (heq_of_eq hd.symm))

/-- A round circle beside the straight window is a trivial circle. -/
lemma IsLineWindow.isTrivialCircleExtension_oval (hφ : IsPositiveEmbedding o φ)
    {L₁ : FramedLink I M} (hL₁ : L₁.support = L.support ∪ (hW.oval 1).support) :
    IsTrivialCircleExtension o L L₁ := by
  obtain ⟨χ, hχ, -, hdisj, hoval⟩ := exists_circleWindow hφ L.support fun q hq hbox => by
    obtain ⟨j, t, rfl⟩ : ∃ j t, L.band j t = q := by simpa [FramedLink.support] using hq
    obtain ⟨rfl, k, hk⟩ := hW.only j t hbox
    have hσ : |windowCoord t₀ h t| ≤ 1 := by
      rw [hW.windowCoord_of_near hk, abs_div, abs_of_pos hW.pos, div_le_one hW.pos]
      exact hk.le
    exact ⟨_, by rw [hW.band_windowCoord hσ, proj_framed]⟩
  exact ⟨χ, hχ, hdisj, by rw [hL₁, hW.support_oval, hoval]⟩

variable {R : Type*} [CommRing R]

omit hW in
/-- The two smoothings of a kink add up to `-A³`. -/
lemma kink_coefficient (A : Rˣ) :
    (A : R) * -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) + (↑A⁻¹ : R) = -(A : R) ^ 3 := by
  have h1 : (A : R) * (↑A⁻¹ : R) = 1 := A.mul_inv
  linear_combination -(↑A⁻¹ : R) * h1

/-- **One turn.** One full turn of the framing in a straight window multiplies the class by
`-A³`. -/
theorem IsLineWindow.mk_turned (hφ : IsPositiveEmbedding o φ) (A : Rˣ) :
    SkeinModule.mk o R A (hW.spliced isLocalFamily_turned 0) =
      (-(A : R) ^ 3) • SkeinModule.mk o R A L := by
  have hψ : IsPositiveEmbedding o (φ ∘ toWindow) :=
    isPositiveEmbedding_toWindow.comp hW.smooth hW.isOpenEmbedding.injective
      hφ.isOrientationPreserving
  -- the smoothing into a line and an oval
  have hd1 : ∀ s, Disjoint (hW.spliced isLocalFamily_ridgeFlatten s).image (hW.oval 0).image :=
    fun s => hW.disjoint_oval _ (fun σ _ => ridgeFlatten_pos s σ) 0
  set LA := (hW.spliced isLocalFamily_ridgeFlatten 0).union (hW.oval 0) (hd1 0)
  have hA : AgreesWith (φ ∘ toWindow)
      ({q ∈ L.support | q.proj ∉ φ '' modelBox} ∪ pieces I φ (range kinkPt \ modelBox))
      smoothingModelA LA := by
    refine agreesWith_pieces hW.smooth hW.isOpenEmbedding.injective L.support
        (P := range ridgePt ∪ range ovalPt) ?_ union_ridgePt_ovalPt_inter
      union_ridgePt_ovalPt_diff
    rw [FramedLink.support_union, hW.support_oval,
      hW.support_spliced_pieces _ (show (32 : ℝ) ≠ 0 by norm_num) (g := ridgePt) fun σ => by
        simp [ridgeFlatten, ridgePt, toWindow_pt, smoothTransition.zero],
      union_assoc, pieces_ridgePt_union_oval]
  -- the crossing and the smoothing into one line
  have hK : AgreesWith (φ ∘ toWindow)
      ({q ∈ L.support | q.proj ∉ φ '' modelBox} ∪ pieces I φ (range kinkPt \ modelBox))
      crossingModel (hW.spliced isLocalFamily_kinkRaise 0) :=
    agreesWith_pieces hW.smooth hW.isOpenEmbedding.injective L.support
      (hW.support_spliced_pieces _ (show (-32 : ℝ) ≠ 0 by norm_num) (g := kinkPt) fun σ => by
      simp [kinkRaise, kinkPt, toWindow_pt, smoothTransition.zero]) range_kinkPt_inter rfl
  have hB : AgreesWith (φ ∘ toWindow)
      ({q ∈ L.support | q.proj ∉ φ '' modelBox} ∪ pieces I φ (range kinkPt \ modelBox))
      smoothingModelB (hW.spliced isLocalFamily_smoothStraighten 0) :=
    agreesWith_pieces hW.smooth hW.isOpenEmbedding.injective L.support
      (hW.support_spliced_pieces _ (show (32 : ℝ) ≠ 0 by norm_num) (g := smoothPt) fun σ => by
      simp [smoothStraighten, smoothPt, toWindow_pt, smoothTransition.zero])
      range_smoothPt_inter range_smoothPt_diff
  -- the line and the oval become the link and a round circle
  have hd2 : ∀ s, Disjoint (hW.spliced isLocalFamily_ridgeFlatten 1).image (hW.oval s).image :=
    fun s => hW.disjoint_oval _ (fun σ _ => ridgeFlatten_pos 1 σ) s
  have hiso1 : LA.IsIsotopic ((hW.spliced isLocalFamily_ridgeFlatten 1).union (hW.oval 0)
      (hd1 1)) :=
    union_isIsotopic (hW.isSmoothFamily_splicedBand isLocalFamily_ridgeFlatten)
      (FramedLink.isSmoothFamily_const (hW.oval 0)) hd1
  have hiso2 : ((hW.spliced isLocalFamily_ridgeFlatten 1).union (hW.oval 0) (hd1 1)).IsIsotopic
      ((hW.spliced isLocalFamily_ridgeFlatten 1).union (hW.oval 1) (hd2 1)) :=
    union_isIsotopic (FramedLink.isSmoothFamily_const (hW.spliced isLocalFamily_ridgeFlatten 1))
      hW.isSmoothFamily_oval hd2
  have hext : IsTrivialCircleExtension o L
      ((hW.spliced isLocalFamily_ridgeFlatten 1).union (hW.oval 1) (hd2 1)) := by
    refine hW.isTrivialCircleExtension_oval hφ ?_
    rw [FramedLink.support_union]
    congr 1
    refine congrArg (fun f => ⋃ i, range (f i)) (funext fun i => funext fun t => ?_)
    show splicedBand φ L i₀ t₀ h ridgeFlatten i (1, t) = L.band i t
    unfold splicedBand
    split_ifs with hi
    · rw [hi.1, hW.band_windowCoord hi.2.le, ridgeFlatten_one]
    · rfl
  rw [← SkeinModule.mk_eq_mk_of_isIsotopic hW.kink_isIsotopic_turned,
    SkeinModule.mk_kauffmanTriple ⟨_, _, hψ, hK, hA, hB⟩,
    SkeinModule.mk_eq_mk_of_isIsotopic hiso1, SkeinModule.mk_eq_mk_of_isIsotopic hiso2,
    SkeinModule.mk_trivialCircleExtension hext,
    SkeinModule.mk_eq_mk_of_isIsotopic hW.smoothing_isIsotopic, smul_smul, ← add_smul,
    kink_coefficient]

end Canon.Skein.LineKink
