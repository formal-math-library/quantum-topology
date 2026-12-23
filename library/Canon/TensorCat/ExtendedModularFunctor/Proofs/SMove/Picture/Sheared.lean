/-
The shear that makes the ribbons of the picture upright at the cuts.
-/
import Canon.Lemmas.RibbonGraph.CurveCalculus
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.Shear
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Sheared ribbons

A shear along `y` which keeps the heights, the order across and the lines `y = 0, 1/2, 3/4, 1`
moves ribbons of the plane `x = 1/2` to such ribbons, keeping their front.  It can be chosen so
small and such that given ribbons crossing the cuts become upright there.

## Main definitions

* `BordismPresentation.ModularFunctor.cutLevels`: the heights of the four cuts.
* `BordismPresentation.ModularFunctor.IsLineShear`: the shears.
* `BordismPresentation.ModularFunctor.IsStraightenedAt`: a ribbon made upright at a parameter.
* `BordismPresentation.ModularFunctor.HasFrontFraming`: the framing is to the front up to the
  velocity.

## Main results

* `BordismPresentation.ModularFunctor.exists_lineShear`: small such shears exist.
* `BordismPresentation.ModularFunctor.IsStraightenedAt.eventually_upright`: the sheared ribbon
  is upright, with its framing to the front, near the parameter.
-/

open scoped ContDiff Manifold Topology
open Set Filter RibbonGraphB

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The heights of the four cuts of the picture. -/
def cutLevels : Finset ℝ :=
  {1 / 8, 1 / 4, 1 / 2, 3 / 4}

/-- The lines dividing the width into the half and the two quarters, and the two sides. -/
def dividingLines : Finset ℝ :=
  {0, 1 / 2, 3 / 4, 1}

/-- A shear along `y` moving points less than `δ`, fixing the dividing lines and the points
`δ`-far from the cuts. -/
structure IsLineShear
    (Φ : Diffeomorph 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) ∞) (δ : ℝ) :
    Prop where
  coords : ∀ p, (Φ p).1 = p.1 ∧ (Φ p).2.2 = p.2.2
  mono : ∀ x T, StrictMono fun y => (Φ (x, y, T)).2.1
  lines : ∀ c ∈ dividingLines, ∀ x T, Φ (x, c, T) = (x, c, T)
  det : ∀ p, 0 < det3 (fderiv ℝ Φ p (1, 0, 0)) (fderiv ℝ Φ p (0, 1, 0)) (fderiv ℝ Φ p (0, 0, 1))
  close : ∀ p, |(Φ p).2.1 - p.2.1| < δ
  level : ∀ p, p.2.2 ∈ cutLevels → Φ p = p
  away : ∀ p, (∀ l ∈ cutLevels, δ ≤ |p.2.2 - l|) → Φ p = p

/-- `Φ` makes the ribbon `γ` of the plane upright near the parameter `c`. -/
def IsStraightenedAt (Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (γ : ℝ → ℝ × ℝ × ℝ) (c : ℝ) : Prop :=
  ∀ᶠ s in 𝓝 c, ∀ x, Φ (x, (γ s).2.1, (γ s).2.2) = (x, (γ c).2.1, (γ s).2.2)

/-- The framing at the parameter `s` is to the front up to a multiple of the velocity. -/
def HasFrontFraming (γ ν : ℝ → ℝ × ℝ × ℝ) (s : ℝ) : Prop :=
  ∃ k > (0 : ℝ), ∃ m : ℝ, ν s = k • (1, 0, 0) + m • deriv γ s

/-- **Small line shears straightening given crossings exist.** -/
theorem exists_lineShear {ι : Type*} [Finite ι] (γ : ι → ℝ → ℝ × ℝ × ℝ) (c : ι → ℝ)
    (hγ : ∀ i, ∃ U ∈ 𝓝 (c i), ContDiffOn ℝ ∞ (γ i) U)
    (hrise : ∀ i, (deriv (γ i) (c i)).2.2 ≠ 0) (hlev : ∀ i, (γ i (c i)).2.2 ∈ cutLevels)
    (hline : ∀ i, (γ i (c i)).2.1 ∉ dividingLines)
    (hne : ∀ i k, (γ i (c i)).2.2 = (γ k (c k)).2.2 → i ≠ k → (γ i (c i)).2.1 ≠ (γ k (c k)).2.1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ Φ : Diffeomorph 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) ∞,
      IsLineShear Φ δ ∧ ∀ i, IsStraightenedAt Φ (γ i) (c i) := by
  have key : ∀ i, ∃ a : ℝ → ℝ, (∃ V ∈ 𝓝 (γ i (c i)).2.2, ContDiffOn ℝ ∞ a V) ∧
      a (γ i (c i)).2.2 = (γ i (c i)).2.1 ∧ ∀ᶠ s in 𝓝 (c i), a (γ i s).2.2 = (γ i s).2.1 := by
    intro i
    obtain ⟨U, hU, hg⟩ := hγ i
    obtain ⟨U', hU', hopen, hc⟩ := mem_nhds_iff.1 hU
    set f : ℝ → ℝ := fun s => (γ i s).2.2
    have hd : ∀ s ∈ U', DifferentiableAt ℝ (γ i) s := fun s hs =>
      (hg.contDiffAt (mem_of_superset (hopen.mem_nhds hs) hU')).differentiableAt (by simp)
    have hf : ∀ s ∈ U', ContDiffAt ℝ ∞ f s := fun s hs =>
      (hg.contDiffAt (mem_of_superset (hopen.mem_nhds hs) hU')).snd.snd
    have hfd : ∀ s ∈ U', HasDerivAt f (deriv (γ i) s).2.2 s := fun s hs =>
      ((hd s hs).hasDerivAt.snd).snd
    set e := (hf _ hc).toOpenPartialHomeomorph f
      ((hfd _ hc).hasFDerivAt_equiv (hrise i)) (by simp) with he
    have hec : c i ∈ e.source := (hf _ hc).mem_toOpenPartialHomeomorph_source _ _
    obtain ⟨W, hW, hWU⟩ : ∃ W ∈ 𝓝 (c i), ∀ s ∈ W, s ∈ U' ∧ (deriv (γ i) s).2.2 ≠ 0 ∧
        s ∈ e.source := by
      refine ⟨_, ?_, fun s hs => hs⟩
      filter_upwards [hopen.mem_nhds hc,
        (((hg.mono hU').continuousOn_deriv_of_isOpen hopen (by simp)).continuousAt
          (hopen.mem_nhds hc)).snd.snd.eventually_ne (hrise i), e.open_source.mem_nhds hec]
        with s h1 h2 h3 using ⟨h1, h2, h3⟩
    have hfc : e.symm (f (c i)) = c i := by
      show e.symm (e (c i)) = c i
      exact e.left_inv hec
    obtain ⟨V, hV, hVo, hVc⟩ := mem_nhds_iff.1 (inter_mem
      (e.open_target.mem_nhds (e.map_source hec))
      ((e.continuousAt_symm (e.map_source hec)).preimage_mem_nhds (hfc.symm ▸ hW)))
    refine ⟨fun T => (γ i (e.symm T)).2.1, ⟨V, hVo.mem_nhds hVc, fun T hT => ?_⟩,
      congrArg (fun s => (γ i s).2.1) hfc, ?_⟩
    · obtain ⟨h1, h2, -⟩ := hWU _ (hV hT).2
      exact (((hg.contDiffAt (mem_of_superset (hopen.mem_nhds h1) hU')).comp T
        (e.contDiffAt_symm_deriv h2 (hV hT).1 (hfd _ h1) (hf _ h1))).snd.fst).contDiffWithinAt
    · filter_upwards [hW] with s hs
      show (γ i (e.symm (e s))).2.1 = _
      rw [e.left_inv (hWU s hs).2.2]
  choose a ha hac hae using key
  have hgap : ∀ᶠ d in 𝓝[>] (0 : ℝ), (d ≤ δ ∧ d ≤ 1 / 8) ∧ ∀ i, ∀ x ∈ dividingLines,
      d ≤ |(γ i (c i)).2.1 - x| := by
    refine (((eventually_le_nhds hδ).and (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 8))
      ).filter_mono nhdsWithin_le_nhds).and (eventually_all.2
      fun i => (eventually_all_finset _).2 fun x hx => (eventually_le_nhds ?_).filter_mono
        nhdsWithin_le_nhds)
    exact abs_pos.2 (sub_ne_zero.2 fun h => hline i (h ▸ hx))
  obtain ⟨d, ⟨⟨hd, hd8⟩, hdgap⟩, hd0 : 0 < d⟩ := (hgap.and self_mem_nhdsWithin).exists
  obtain ⟨Φ, h1, h2, h3, h4, h5, h6, h7⟩ := exists_levelShear (fun i => (γ i (c i)).2.2) a ha
    (fun i k h hik => by rw [hac, hac]; exact hne i k h hik) hd0
  refine ⟨Φ, ⟨h1, h2, fun x hx u T => h6 _ fun i => Or.inr ?_, h3,
    fun p => (h4 p).trans_le hd, fun p hp => ?_, fun p hp => h6 p fun i => Or.inl ?_⟩, fun i => ?_⟩
  · show d ≤ |x - a i _|
    rw [hac, abs_sub_comm]
    exact hdgap i x hx
  · by_cases h : ∃ i, p.2.2 = (γ i (c i)).2.2
    · obtain ⟨i, hi⟩ := h
      exact h5 p i hi
    · refine h6 p fun i => Or.inl (hd8.trans ?_)
      have hi : p.2.2 ≠ (γ i (c i)).2.2 := fun e => h ⟨i, e⟩
      have hl := hlev i
      simp only [cutLevels, Finset.mem_insert, Finset.mem_singleton] at hp hl
      rcases hp with e | e | e | e <;> rcases hl with e' | e' | e' | e' <;>
        first | exact absurd (e.trans e'.symm) hi | (rw [e, e']; norm_num)
  · exact hd.trans (hp _ (hlev i))
  · have hT : Tendsto (fun s => (γ i s).2.2) (𝓝 (c i)) (𝓝 (γ i (c i)).2.2) := by
      obtain ⟨U, hU, hg⟩ := hγ i
      exact ((hg.contDiffAt hU).snd.snd).continuousAt
    filter_upwards [hae i, hT.eventually (h7 i)] with s hs hs' x
    rw [← hac i, ← hs]
    exact hs' x

variable {Φ : Diffeomorph 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) ∞} {δ : ℝ}

namespace IsLineShear

theorem apply_eq (h : IsLineShear Φ δ) (p : ℝ × ℝ × ℝ) : Φ p = (p.1, (Φ p).2.1, p.2.2) :=
  Prod.ext (h.coords p).1 (Prod.ext rfl (h.coords p).2)

/-- A sheared place stays in its column. -/
theorem mem_Ioo (h : IsLineShear Φ δ) {a b : ℝ} (ha : a ∈ dividingLines)
    (hb : b ∈ dividingLines) {p : ℝ × ℝ × ℝ} (hp : p.2.1 ∈ Ioo a b) :
    (Φ p).2.1 ∈ Ioo a b := by
  constructor
  · have := h.mono p.1 p.2.2 hp.1
    simp only [h.lines a ha] at this
    exact this
  · have := h.mono p.1 p.2.2 hp.2
    simp only [h.lines b hb] at this
    exact this

/-- Sheared places keep their order at equal heights. -/
theorem lt_iff (h : IsLineShear Φ δ) {p q : ℝ × ℝ × ℝ} (h1 : p.1 = q.1) (h2 : p.2.2 = q.2.2) :
    (Φ p).2.1 < (Φ q).2.1 ↔ p.2.1 < q.2.1 := by
  have := (h.mono p.1 p.2.2).lt_iff_lt (a := p.2.1) (b := q.2.1)
  rw [show ((p.1, q.2.1, p.2.2) : ℝ × ℝ × ℝ) = q by rw [h1, h2]] at this
  exact this

/-- The shear keeps the first and the last component of vectors. -/
theorem fderiv_coords (h : IsLineShear Φ δ) (p v : ℝ × ℝ × ℝ) :
    (fderiv ℝ Φ p v).1 = v.1 ∧ (fderiv ℝ Φ p v).2.2 = v.2.2 := by
  have hd := ((Φ.contMDiff.contDiff).differentiable (by simp) p).hasFDerivAt
  have e1 := (hasFDerivAt_fst.comp p hd).unique
    (hasFDerivAt_fst.congr_of_eventuallyEq (Eventually.of_forall fun q => (h.coords q).1))
  have e2 := hd.snd.snd.unique (hasFDerivAt_snd.snd.congr_of_eventuallyEq
    (Eventually.of_forall fun q => (h.coords q).2))
  exact ⟨DFunLike.congr_fun e1 v, DFunLike.congr_fun e2 v⟩

/-- The shear increases along `y` to first order. -/
theorem fderiv_across_pos (h : IsLineShear Φ δ) (p : ℝ × ℝ × ℝ) :
    0 < (fderiv ℝ Φ p (0, 1, 0)).2.1 := by
  have := h.det p
  simpa [det3, h.fderiv_coords] using this

end IsLineShear

/-- **A straightened ribbon with a framing to the front** is upright with such a framing after the
shear. -/
theorem IsStraightenedAt.eventually_upright {γ ν : ℝ → ℝ × ℝ × ℝ}
    {c : ℝ} {S : Set ℝ} (hs : IsStraightenedAt Φ γ c) (hγ : ∀ᶠ s in 𝓝 c, DifferentiableAt ℝ γ s)
    (hν : ∀ᶠ s in 𝓝[S] c, HasFrontFraming γ ν s) :
    ∀ᶠ s in 𝓝[S] c, (Φ (γ s)).2.1 = (γ c).2.1 ∧ (deriv (⇑Φ ∘ γ) s).2.1 = 0 ∧
      (fderiv ℝ Φ (γ s) (ν s)).2.1 = 0 := by
  have hd : Differentiable ℝ Φ := Φ.contMDiff.contDiff.differentiable (by simp)
  filter_upwards [hν, eventually_eventually_nhds.2 hs |>.filter_mono nhdsWithin_le_nhds,
    hγ.filter_mono nhdsWithin_le_nhds] with s hk hs' hγs
  obtain ⟨k, -, m, hk⟩ := hk
  have hval : Φ (γ s) = ((γ s).1, (γ c).2.1, (γ s).2.2) := by
    simpa using hs'.self_of_nhds (γ s).1
  have hT : (deriv (⇑Φ ∘ γ) s).2.1 = 0 := by
    have e : (fun u => (Φ (γ u)).2.1) =ᶠ[𝓝 s] fun _ => (γ c).2.1 := by
      filter_upwards [hs'] with u hu
      have := hu (γ u).1
      simp only [Prod.mk.eta] at this
      rw [this]
    have h1 := hasFDerivAt_fst.comp_hasDerivAt s (hasFDerivAt_snd.comp_hasDerivAt s
      ((hd _).comp s hγs).hasDerivAt)
    exact (h1.congr_of_eventuallyEq e.symm).unique (hasDerivAt_const s _)
  have hx : (fderiv ℝ Φ (γ s) (1, 0, 0)).2.1 = 0 := by
    have hl : HasDerivAt (fun x : ℝ => ((x, (γ s).2.1, (γ s).2.2) : ℝ × ℝ × ℝ)) (1, 0, 0)
        (γ s).1 := (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
    have h1 := hasFDerivAt_fst.comp_hasDerivAt (γ s).1 (hasFDerivAt_snd.comp_hasDerivAt (γ s).1
      ((hd (γ s)).hasFDerivAt.comp_hasDerivAt (γ s).1 hl))
    refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)).unique
      (hasDerivAt_const _ (γ c).2.1)
    simp [hs'.self_of_nhds x]
  refine ⟨by rw [hval], hT, ?_⟩
  rw [fderiv_comp_deriv s (hd _) hγs] at hT
  rw [hk, map_add, map_smul, map_smul, Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_snd,
    Prod.smul_fst, Prod.smul_fst, hx, hT]
  simp

end BordismPresentation.ModularFunctor

end
