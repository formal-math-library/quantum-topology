import Canon.Other.Proofs.Lemmas.Skein.IsotopyFamily
import Canon.Other.Proofs.Skein.SkeinModule.Map
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Algebra.Order.Round
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Changing a straight window of a link

A link that runs straight, with vertical framing, through an embedded cube and has no other point
there may have that segment replaced by any framed curve of the cube that is straight near the two
faces. Families of such curves give isotopies.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein.LineKink

/-- The three-space of the windows. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- The axis along which a window runs. -/
def axis (σ : ℝ) : Space := EuclideanSpace.single 1 σ

lemma axis_mem_modelBox {σ : ℝ} : axis σ ∈ modelBox ↔ |σ| < 1 := by
  simp [modelBox, axis, Fin.forall_fin_succ]

lemma axis_injective : Function.Injective axis := fun a b h => by
  simpa [axis] using congrArg (fun p : Space => p 1) h

/-- A family of framed curves in the cube that are the vertically framed axis near the faces. -/
structure IsLocalFamily (β : ℝ × ℝ → Space × Space) : Prop where
  smooth : ContDiff ℝ ∞ β
  standard : ∀ s σ, 1 / 2 ≤ |σ| → β (s, σ) = (axis σ, vertical)
  mem_box : ∀ s σ, |σ| ≤ 1 / 2 → (β (s, σ)).1 ∈ modelBox
  injective : ∀ s a b, (β (s, a)).1 = (β (s, b)).1 → a = b
  independent : ∀ s σ, LinearIndependent ℝ ![deriv (fun u => (β (s, u)).1) σ, (β (s, σ)).2]

lemma IsLocalFamily.mem_box_iff {β : ℝ × ℝ → Space × Space} (hβ : IsLocalFamily β) (s σ : ℝ) :
    (β (s, σ)).1 ∈ modelBox ↔ |σ| < 1 := by
  rcases le_or_gt |σ| (1 / 2) with h | h
  · exact iff_of_true (hβ.mem_box s σ h) (by linarith)
  · rw [hβ.standard s σ h.le]; exact axis_mem_modelBox

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

variable (I) in
/-- A framed point of space, moved into the manifold. -/
def framed (φ : Space → M) (q : Space × Space) : TangentBundle I M :=
  tangentMap (𝓡 3) I φ ⟨q.1, q.2⟩

@[simp] lemma proj_framed (φ : Space → M) (q : Space × Space) : (framed I φ q).proj = φ q.1 := rfl

variable [IsManifold I ∞ M] {φ : Space → M}

lemma contMDiff_framed (hφ : ContMDiff (𝓡 3) I ∞ φ) :
    ContMDiff 𝓘(ℝ, Space × Space) I.tangent ∞ (framed I φ) :=
  (hφ.contMDiff_tangentMap (by simp)).comp
    (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓡 3) (n := ∞))

omit [IsManifold I ∞ M] in
/-- Independence of velocity and framing passes through an immersion. -/
lemma linearIndependent_framed (hφ : ContMDiff (𝓡 3) I ∞ φ)
    (himm : ∀ p, Function.Injective (mfderiv (𝓡 3) I φ p)) {γ : ℝ → Space} {d v : Space} {t : ℝ}
    (hd : HasDerivAt γ d t) (h : LinearIndependent ℝ ![d, v]) :
    LinearIndependent ℝ ![curveVelocity I (φ ∘ γ) t, (framed I φ (γ t, v)).2] := by
  have hv : curveVelocity I (φ ∘ γ) t = mfderiv (𝓡 3) I φ (γ t) d := by
    rw [curveVelocity, mfderiv_comp t (hφ.mdifferentiableAt (by simp))
      hd.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv]
    exact congrArg (mfderiv (𝓡 3) I φ (γ t)) (by
      show fderiv ℝ γ t 1 = d
      rw [← deriv, hd.deriv])
  have hli := h.map' (mfderiv (𝓡 3) I φ (γ t)).toLinearMap (LinearMap.ker_eq_bot.2 (himm _))
  show LinearIndependent ℝ (M := TangentSpace I (φ (γ t)))
    ![curveVelocity I (φ ∘ γ) t, mfderiv (𝓡 3) I φ (γ t) v]
  rw [hv]
  rw [show (![mfderiv (𝓡 3) I φ (γ t) d, mfderiv (𝓡 3) I φ (γ t) v] :
      Fin 2 → TangentSpace I (φ (γ t))) = (mfderiv (𝓡 3) I φ (γ t)).toLinearMap ∘ ![d, v] from
    funext fun j => by fin_cases j <;> rfl]
  exact hli

/-- The link runs straight and vertically framed through the embedded cube, around the parameter
`t₀` of the component `i₀`, and has no other point there. -/
structure IsLineWindow (φ : Space → M) (L : FramedLink I M) (i₀ : Fin L.numComponents) (t₀ h : ℝ) :
    Prop where
  isOpenEmbedding : Topology.IsOpenEmbedding φ
  smooth : ContMDiff (𝓡 3) I ∞ φ
  injective_mfderiv : ∀ p, Function.Injective (mfderiv (𝓡 3) I φ p)
  pos : 0 < h
  lt_half : h < 1 / 2
  band_eq : ∀ σ, |σ| ≤ 1 → L.band i₀ (t₀ + h * σ) = framed I φ (axis σ, vertical)
  only : ∀ j t, L.curve j t ∈ φ '' modelBox → j = i₀ ∧ ∃ k : ℤ, |t - t₀ - k| < h

/-- The coordinate of a parameter in the window. -/
def windowCoord (t₀ h t : ℝ) : ℝ := (t - t₀ - round (t - t₀)) / h

/-- The bands of the link whose window is replaced by a family. -/
def splicedBand (φ : Space → M) (L : FramedLink I M) (i₀ : Fin L.numComponents) (t₀ h : ℝ)
    (β : ℝ × ℝ → Space × Space) (i : Fin L.numComponents) (p : ℝ × ℝ) : TangentBundle I M :=
  if i = i₀ ∧ |windowCoord t₀ h p.2| < 1 then framed I φ (β (p.1, windowCoord t₀ h p.2))
  else L.band i p.2

namespace IsLineWindow

variable {L : FramedLink I M} {i₀ : Fin L.numComponents} {t₀ h : ℝ} {β : ℝ × ℝ → Space × Space}
  (hW : IsLineWindow φ L i₀ t₀ h)
include hW

lemma band_windowCoord {t : ℝ} (ht : |windowCoord t₀ h t| ≤ 1) :
    L.band i₀ t = framed I φ (axis (windowCoord t₀ h t), vertical) := by
  rw [← hW.band_eq _ ht, windowCoord, mul_div_cancel₀ _ hW.pos.ne',
    show t₀ + (t - t₀ - round (t - t₀)) = t - round (t - t₀) by ring,
    ← (L.isFramedLinkBand.periodic i₀).sub_int_mul_eq (round (t - t₀)) (x := t), mul_one]

lemma windowCoord_of_near {t : ℝ} {k : ℤ} (hk : |t - t₀ - k| < h) :
    windowCoord t₀ h t = (t - t₀ - k) / h := by
  have hl := hW.lt_half
  have he : round (t - t₀) = k := by
    have h1 := (round_le (t - t₀) k).trans_lt hk
    have h2 : |((round (t - t₀) - k : ℤ) : ℝ)| < 1 := by
      push_cast
      calc |(round (t - t₀) : ℝ) - k| ≤ |(round (t - t₀) : ℝ) - (t - t₀)| + |t - t₀ - k| :=
            abs_sub_le _ _ _
        _ < 1 := by rw [abs_sub_comm]; linarith
    rw [← sub_eq_zero, ← Int.abs_lt_one_iff]
    exact_mod_cast h2
  rw [windowCoord, he]

lemma splicedBand_of_far (hβ : IsLocalFamily β) {t : ℝ} (ht : 1 / 2 ≤ |windowCoord t₀ h t|)
    (s : ℝ) (i : Fin L.numComponents) : splicedBand φ L i₀ t₀ h β i (s, t) = L.band i t := by
  unfold splicedBand
  split_ifs with hi
  · rw [hβ.standard _ _ ht, hi.1, hW.band_windowCoord hi.2.le]
  · rfl

lemma eventually_far {t : ℝ} (ht : 1 ≤ |windowCoord t₀ h t|) :
    ∀ᶠ u in 𝓝 t, 1 / 2 ≤ |windowCoord t₀ h u| := by
  have hp := hW.pos
  filter_upwards [Metric.ball_mem_nhds t (half_pos hp)] with u hu
  rw [windowCoord, abs_div, abs_of_pos hp, le_div_iff₀ hp] at ht ⊢
  have h1 := round_le (t - t₀) (round (u - t₀))
  have h2 := abs_sub_le (t - t₀ - round (u - t₀)) (u - t₀ - round (u - t₀)) 0
  rw [sub_zero, sub_zero, show t - t₀ - round (u - t₀) - (u - t₀ - round (u - t₀)) = -(u - t) by
    ring, abs_neg] at h2
  rw [Metric.mem_ball, Real.dist_eq] at hu
  linarith

lemma contMDiff_splicedBand (hβ : IsLocalFamily β) (i : Fin L.numComponents) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (splicedBand φ L i₀ t₀ h β i) := by
  intro p
  have hL : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ fun q : ℝ × ℝ => L.band i q.2 :=
    (L.isFramedLinkBand.smooth i).comp contDiff_snd.contMDiff
  by_cases hi : i = i₀ ∧ |windowCoord t₀ h p.2| < 1
  · have hp := hW.pos
    set k := round (p.2 - t₀)
    have hk : |p.2 - t₀ - k| < h := by
      have := hi.2
      rwa [windowCoord, abs_div, abs_of_pos hp, div_lt_one hp] at this
    have hm : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞
        fun q : ℝ × ℝ => framed I φ (β (q.1, (q.2 - t₀ - k) / h)) :=
      (contMDiff_framed hW.smooth).comp (hβ.smooth.comp (contDiff_fst.prodMk
        (((contDiff_snd.sub contDiff_const).sub contDiff_const).div_const h))).contMDiff
    refine (hm p).congr_of_eventuallyEq ?_
    have ho : IsOpen {q : ℝ × ℝ | |q.2 - t₀ - k| < h} := isOpen_lt (by fun_prop) continuous_const
    filter_upwards [ho.mem_nhds hk] with q hq
    have e := hW.windowCoord_of_near hq
    rw [splicedBand, if_pos ⟨hi.1, by rwa [e, abs_div, abs_of_pos hp, div_lt_one hp]⟩, e]
  · by_cases hi' : i = i₀
    · refine (hL p).congr_of_eventuallyEq ?_
      filter_upwards [(continuous_snd.tendsto p).eventually
        (hW.eventually_far (not_lt.1 fun hlt => hi ⟨hi', hlt⟩))] with q hq
      exact hW.splicedBand_of_far hβ hq q.1 i
    · refine (hL p).congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
      exact if_neg fun e => hi' e.1

omit hW in
lemma windowCoord_add_one (t₀ h t : ℝ) : windowCoord t₀ h (t + 1) = windowCoord t₀ h t := by
  rw [windowCoord, windowCoord, show t + 1 - t₀ = t - t₀ + 1 by ring, round_add_one]
  push_cast
  ring_nf

lemma isFramedLinkBand_splicedBand (hβ : IsLocalFamily β) (s : ℝ) :
    IsFramedLinkBand fun i t => splicedBand φ L i₀ t₀ h β i (s, t) := by
  have hp := hW.pos
  refine ⟨fun i => (hW.contMDiff_splicedBand hβ i).comp
    (contDiff_const.prodMk contDiff_id).contMDiff, fun i t => ?_, fun i j a b e => ?_,
    fun i t => ?_⟩
  · simp only [splicedBand, windowCoord_add_one, L.isFramedLinkBand.periodic i t]
  · have out : ∀ (σ : ℝ), |σ| < 1 → ∀ j b, ¬(j = i₀ ∧ |windowCoord t₀ h b| < 1) →
        φ (β (s, σ)).1 ≠ L.curve j b := by
      intro σ hσ j b hn e
      obtain ⟨rfl, k, hk⟩ := hW.only j b ⟨_, (hβ.mem_box_iff s σ).2 hσ, e⟩
      refine hn ⟨rfl, ?_⟩
      rw [hW.windowCoord_of_near hk, abs_div, abs_of_pos hp, div_lt_one hp]
      exact hk
    unfold splicedBand at e
    split_ifs at e with ha hb hb
    · have hab := hβ.injective s _ _ (hW.isOpenEmbedding.injective (by simpa using e))
      refine ⟨ha.1.trans hb.1.symm, round (b - t₀) - round (a - t₀), ?_⟩
      simp only [windowCoord, div_eq_div_iff hp.ne' hp.ne', mul_eq_mul_right_iff, hp.ne',
        or_false] at hab
      push_cast
      linarith
    · exact absurd (by simpa [FramedLink.curve] using e) (out _ ha.2 j b hb)
    · exact absurd (by simpa [FramedLink.curve] using e.symm) (out _ hb.2 i a ha)
    · exact L.isFramedLinkBand.injective i j a b e
  · by_cases hi : i = i₀ ∧ |windowCoord t₀ h t| < 1
    · set k := round (t - t₀)
      have hk : |t - t₀ - k| < h := by
        have := hi.2
        rwa [windowCoord, abs_div, abs_of_pos hp, div_lt_one hp] at this
      have hev : (fun u => (splicedBand φ L i₀ t₀ h β i (s, u)).proj) =ᶠ[𝓝 t]
          φ ∘ fun u => (β (s, (u - t₀ - k) / h)).1 := by
        have ho : IsOpen {u : ℝ | |u - t₀ - k| < h} := isOpen_lt (by fun_prop) continuous_const
        filter_upwards [ho.mem_nhds hk] with u hu
        have e := hW.windowCoord_of_near hu
        rw [splicedBand, if_pos ⟨hi.1, by rwa [e, abs_div, abs_of_pos hp, div_lt_one hp]⟩, e]
        rfl
      have hin : HasDerivAt (fun u => (β (s, u)).1)
          (deriv (fun u => (β (s, u)).1) ((t - t₀ - k) / h)) ((t - t₀ - k) / h) :=
        ((contDiff_fst.comp (hβ.smooth.comp (contDiff_const.prodMk contDiff_id))).differentiable
          (by simp) _).hasDerivAt
      have hd : HasDerivAt (fun u => (β (s, (u - t₀ - k) / h)).1)
          (h⁻¹ • deriv (fun u => (β (s, u)).1) ((t - t₀ - k) / h)) t := by
        have := hin.scomp t ((((hasDerivAt_id' t).sub_const t₀).sub_const (k : ℝ)).div_const h)
        simpa [Function.comp_def] using this
      have hli := hβ.independent s ((t - t₀ - k) / h)
      rw [show curveVelocity I (fun u => (splicedBand φ L i₀ t₀ h β i (s, u)).proj) t =
        curveVelocity I (φ ∘ fun u => (β (s, (u - t₀ - k) / h)).1) t from
          DFunLike.congr_fun hev.mfderiv_eq (1 : ℝ), splicedBand, if_pos hi,
        hW.windowCoord_of_near hk]
      refine linearIndependent_framed hW.smooth hW.injective_mfderiv hd ?_
      rw [LinearIndependent.pair_iff] at hli ⊢
      intro x y hxy
      obtain ⟨h1, h2⟩ := hli (x * h⁻¹) y (by rwa [mul_smul])
      exact ⟨(mul_eq_zero.1 h1).resolve_right (inv_ne_zero hp.ne'), h2⟩
    · have hev : (fun u => (splicedBand φ L i₀ t₀ h β i (s, u)).proj) =ᶠ[𝓝 t]
          fun u => (L.band i u).proj := by
        by_cases hi' : i = i₀
        · filter_upwards [hW.eventually_far (not_lt.1 fun hlt => hi ⟨hi', hlt⟩)] with u hu
          rw [hW.splicedBand_of_far hβ hu]
        · exact Eventually.of_forall fun u => congrArg _ (if_neg fun e => hi' e.1)
      rw [show curveVelocity I (fun u => (splicedBand φ L i₀ t₀ h β i (s, u)).proj) t =
        curveVelocity I (fun u => (L.band i u).proj) t from
          DFunLike.congr_fun hev.mfderiv_eq (1 : ℝ), splicedBand, if_neg hi]
      exact L.isFramedLinkBand.independent i t

lemma isSmoothFamily_splicedBand (hβ : IsLocalFamily β) :
    FramedLink.IsSmoothFamily (splicedBand φ L i₀ t₀ h β) :=
  ⟨hW.contMDiff_splicedBand hβ, hW.isFramedLinkBand_splicedBand hβ⟩

/-- The link whose window is replaced by a member of a local family. -/
def spliced (hβ : IsLocalFamily β) (s : ℝ) : FramedLink I M :=
  (hW.isSmoothFamily_splicedBand hβ).member s

/-- The members of one local family give isotopic links. -/
lemma isIsotopic_spliced (hβ : IsLocalFamily β) :
    (hW.spliced hβ 0).IsIsotopic (hW.spliced hβ 1) :=
  (hW.isSmoothFamily_splicedBand hβ).isIsotopic

/-- A link whose window is replaced by the straight axis is the link itself. -/
lemma spliced_isIsotopic_self (hβ : IsLocalFamily β) {s : ℝ}
    (h0 : ∀ σ, |σ| < 1 → β (s, σ) = (axis σ, vertical)) :
    L.IsIsotopic (hW.spliced hβ s) :=
  FramedLink.isIsotopic_of_band_eq (Equiv.refl _) fun i => funext fun t => by
    show splicedBand φ L i₀ t₀ h β i (s, t) = L.band i t
    unfold splicedBand
    split_ifs with hi
    · rw [h0 _ hi.2, hi.1, hW.band_windowCoord hi.2.le]
    · rfl

/-- The framed points of the spliced link. -/
lemma support_spliced (hβ : IsLocalFamily β) (s : ℝ) :
    (hW.spliced hβ s).support = {q ∈ L.support | q.proj ∉ φ '' modelBox} ∪
      framed I φ '' {q ∈ range fun σ => β (s, σ) | q.1 ∈ modelBox} := by
  have hp := hW.pos
  ext q
  constructor
  · intro hq
    obtain ⟨i, t, rfl⟩ : ∃ i t, splicedBand φ L i₀ t₀ h β i (s, t) = q := by
      simpa [FramedLink.support, spliced, FramedLink.IsSmoothFamily.member] using hq
    unfold splicedBand
    split_ifs with hi
    · exact .inr ⟨_, ⟨⟨_, rfl⟩, (hβ.mem_box_iff s _).2 hi.2⟩, rfl⟩
    · refine .inl ⟨mem_iUnion.2 ⟨i, t, rfl⟩, fun hmem => hi ?_⟩
      obtain ⟨rfl, k, hk⟩ := hW.only i t hmem
      refine ⟨rfl, ?_⟩
      rw [hW.windowCoord_of_near hk, abs_div, abs_of_pos hp, div_lt_one hp]
      exact hk
  · rintro (⟨hq, hout⟩ | ⟨_, ⟨⟨σ, rfl⟩, hσ⟩, rfl⟩)
    · obtain ⟨i, t, rfl⟩ : ∃ i t, L.band i t = q := by simpa [FramedLink.support] using hq
      refine mem_iUnion.2 ⟨i, t, ?_⟩
      show splicedBand φ L i₀ t₀ h β i (s, t) = L.band i t
      refine if_neg fun hi => hout ?_
      rw [hi.1, hW.band_windowCoord hi.2.le, proj_framed]
      exact mem_image_of_mem φ (axis_mem_modelBox.2 hi.2)
    · have hσ' := (hβ.mem_box_iff s σ).1 hσ
      have hk : |t₀ + h * σ - t₀ - ((0 : ℤ) : ℝ)| < h := by
        rw [Int.cast_zero, sub_zero, add_sub_cancel_left, abs_mul, abs_of_pos hp]
        nlinarith
      refine mem_iUnion.2 ⟨i₀, t₀ + h * σ, ?_⟩
      show splicedBand φ L i₀ t₀ h β i₀ (s, t₀ + h * σ) = _
      have e : windowCoord t₀ h (t₀ + h * σ) = σ := by
        rw [hW.windowCoord_of_near hk]; push_cast; field_simp; ring
      rw [splicedBand, if_pos ⟨rfl, by rwa [e]⟩, e]

end IsLineWindow

end Canon.Skein.LineKink
