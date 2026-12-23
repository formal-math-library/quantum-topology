import Canon.TangleGeneral.Higher.Proofs.Birth.AlongRoom
import Canon.TangleGeneral.Higher.Proofs.Birth.ChartTangle

/-!
# Patches of the family of members contracted along their axis

A contracted point is linear in its coordinates across the axis over the coordinate of the axis,
by a map which is injective and continuous in this coordinate and the parameter.  So it has
coordinates which are continuous near each coordinate of the axis, defined beside the family as
well.  Hence the contracted family has patches of sheets, and its points in a compact part of the
boxes form a compact set when the members have room.

## Main results

* `TangleGeneral.Higher.IsBirthChart.exists_alongCoord`: the coordinates of the contracted chart.
* `TangleGeneral.Higher.exists_chart_of_alongSet`: a chart of the family at a contracted point.
* `TangleGeneral.Higher.IsBirthChart.exists_isSheetPatch_along`: **the patches.**
* `TangleGeneral.Higher.IsAlongRoom.isCompact_alongSet`: properness over the boxes.
-/

open Set Filter HigherBord
open CobordismGeneral.Generation
open scoped ContDiff Topology

noncomputable section

-- The Hessians are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l : ℕ} {p : Fin (n + 1)} {K K' : Fin (k + (n + 1)) → ℕ}
  {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l}

namespace IsBirthChart

variable {M : Set (Total 0 (k + (n + 1)) l)}
  {dom : Set ((Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ))}
  {φ : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}
  {F : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ}
  {sh : ℝ × (Fin (l + 1) → ℝ) → Fin (n + 1) → ℝ} (h : IsBirthChart p M dom φ F sh)
  (hn : 1 ≤ n) {ζ T : (Fin (l + 1) → ℝ) → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hT : ContDiff ℝ ∞ T)
include h hn hζ hT

/-- **The coordinates of the contracted chart near a coordinate of the axis.** -/
theorem exists_alongCoord {X₀ : ℝ} {w₀ : Fin (l + 1) → ℝ}
    (h₀ : ((Pi.single p X₀ : Fin (n + 1) → ℝ), w₀) ∈ alongDom p dom ζ T) :
    ∃ (O : Set (ℝ × (Fin (l + 1) → ℝ)))
      (θ : (Fin (k + (n + 1)) → ℝ) × (Fin (l + 1) → ℝ) → Fin (n + 1) → ℝ),
      IsOpen O ∧ (X₀, w₀) ∈ O ∧
      (∀ z ∈ O, ((Pi.single p z.1 : Fin (n + 1) → ℝ), z.2) ∈ alongDom p dom ζ T) ∧
      (∀ q, θ q p = q.1 (axisDir k n)) ∧
      ContinuousOn θ {q | (q.1 (axisDir k n), q.2) ∈ O} ∧
      ∀ q ∈ alongDom p dom ζ T, (q.1 p, q.2) ∈ O →
        θ (alongPoint p φ F (ζ q.2) (T q.2) q, q.2) = q.1 := by
  let at' : ℝ × (Fin (l + 1) → ℝ) → (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) :=
    fun z ↦ (Pi.single p (shrinkPoint ζ (T z.2) z), z.2)
  let O₀ : Set (ℝ × (Fin (l + 1) → ℝ)) :=
    {z | ((Pi.single p z.1 : Fin (n + 1) → ℝ), z.2) ∈ alongDom p dom ζ T}
  have hO₀ : IsOpen O₀ := (h.isOpen_alongDom hζ hT).preimage
    (((continuous_single p).comp continuous_fst).prodMk continuous_snd)
  have hmaps : ∀ z ∈ O₀, at' z ∈ dom := fun z hz ↦ by
    simpa [at', shrinkPoint] using hz.shrunk
  -- the chord of the axis
  let B : ℝ × (Fin (l + 1) → ℝ) → Fin (k + n) → ℝ := fun z ↦
    contractAbout (fun z : ℝ × (Fin (l + 1) → ℝ) ↦ axisCurve p φ z.2 z.1) ζ (T z.2) z
  have hB : ContinuousOn B O₀ := (contDiffOn_contractAbout (h.isOpen_axisCore hζ) hζ
    (fun _ hz _ ha ↦ shrinkPoint_mem_starCore hz ha)
    (h.contDiffOn_axisCurve.mono starCore_subset) (hT.comp contDiff_snd).contDiffOn
    contDiffOn_id fun z hz ↦ by
      simpa [shrinkPoint] using
        (show (shrinkPoint ζ (T z.2) ((Pi.single p z.1 : Fin (n + 1) → ℝ) p, z.2), z.2) ∈
          starCore (axisDom p dom) ζ from hz.2)).continuousOn
  have hat : Continuous at' := ((continuous_single p).comp
    ((hζ.continuous.comp continuous_snd).add ((hT.continuous.comp continuous_snd).smul
      (continuous_fst.sub (hζ.continuous.comp continuous_snd))))).prodMk continuous_snd
  let D : ℝ × (Fin (l + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ) := fun z ↦
    (horizontal k n).comp ((fderiv ℝ φ (at' z)).comp
      ((ContinuousLinearMap.inl ℝ _ _).comp (axisCross p)))
  have hDc : ∀ v, ContinuousOn (fun z ↦ D z v) O₀ := fun v ↦
    (horizontal k n).continuous.comp_continuousOn (((continuousOn_clm_apply.1
      (h.contDiffOn.continuousOn_fderiv_of_isOpen h.isOpen (by simp))) _).comp hat.continuousOn
        fun z hz ↦ hmaps z hz)
  have hD : ∀ z ∈ O₀, ∀ v, D z v =
      fderiv ℝ (fun y ↦ horizontal k n (φ (y, z.2))) (Pi.single p (shrinkPoint ζ (T z.2) z))
        (axisCross p v) := fun z hz v ↦ by
    have hd := ((h.contDiffAt_slice (hmaps z hz)).differentiableAt (by simp)).hasFDerivAt
    refine Eq.trans ?_ (DFunLike.congr_fun ((horizontal k n).hasFDerivAt.comp _ hd).fderiv _).symm
    simp only [D, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
    exact congrArg (horizontal k n) (h.fderiv_slice (hmaps z hz) _).symm
  -- the linear map of the coordinates over a coordinate of the axis
  let P : ℝ × (Fin (l + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ) × ℝ := fun z ↦
    (D z).prod (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) p)
  have hinj : LinearMap.ker (P (X₀, w₀)).toLinearMap = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun v hv ↦ ?_
    obtain ⟨hv₁, hvp : v p = 0⟩ := Prod.mk_eq_zero.1 hv
    replace hv₁ := (hD _ h₀ v).symm.trans hv₁
    rw [axisCross_eq_self p hvp] at hv₁
    exact h.eq_zero_of_horizontal (hmaps (X₀, w₀) h₀) hv₁
      ((h.isAxisFunction w₀).axis _ _ hvp)
  obtain ⟨L₀, hL₀⟩ := LinearMap.exists_leftInverse_of_injective _ hinj
  let L : (Fin (k + n) → ℝ) × ℝ →L[ℝ] (Fin (n + 1) → ℝ) := L₀.toContinuousLinearMap
  let U : ℝ × (Fin (l + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
    fun z ↦ L.comp (P z)
  have hU₀ : U (X₀, w₀) = 1 := ContinuousLinearMap.ext fun v ↦ DFunLike.congr_fun hL₀ v
  have hUc : ContinuousOn U O₀ := continuousOn_clm_apply.2 fun v ↦
    L.continuous.comp_continuousOn ((hDc v).prodMk continuousOn_const)
  let O : Set (ℝ × (Fin (l + 1) → ℝ)) := O₀ ∩ U ⁻¹' {u | IsUnit u}
  have hO : IsOpen O := hUc.isOpen_inter_preimage hO₀ Units.isOpen
  let η : (Fin (k + (n + 1)) → ℝ) × (Fin (l + 1) → ℝ) → Fin (n + 1) → ℝ := fun q ↦
    Ring.inverse (U (q.1 (axisDir k n), q.2)) (L
      (horizontal k n q.1 - B (q.1 (axisDir k n), q.2),
        q.1 (axisDir k n)))
  refine ⟨O, fun q ↦ Pi.single p (q.1 (axisDir k n)) + axisCross p (η q), hO,
    ⟨h₀, by simp [hU₀]⟩, fun z hz ↦ hz.1, fun q ↦ by simp [axisCross_self], ?_, ?_⟩
  · have hsub : ∀ q ∈ {q : (Fin (k + (n + 1)) → ℝ) × (Fin (l + 1) → ℝ) |
        (q.1 (axisDir k n), q.2) ∈ O}, (q.1 (axisDir k n), q.2) ∈ O₀ := fun q hq ↦ hq.1
    have hz : Continuous fun q : (Fin (k + (n + 1)) → ℝ) × (Fin (l + 1) → ℝ) ↦
        (q.1 (axisDir k n), q.2) :=
      ((continuous_apply _).comp continuous_fst).prodMk continuous_snd
    have hinv : ContinuousOn Ring.inverse
        {u : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) | IsUnit u} := fun u hu ↦ by
      obtain ⟨u, rfl⟩ := hu
      exact (NormedRing.inverse_continuousAt u).continuousWithinAt
    have hy : Continuous fun q : (Fin (k + (n + 1)) → ℝ) × (Fin (l + 1) → ℝ) ↦
        q.1 (axisDir k n) := (continuous_apply _).comp continuous_fst
    have hs : Continuous fun q : (Fin (k + (n + 1)) → ℝ) × (Fin (l + 1) → ℝ) ↦
        (Pi.single p (q.1 (axisDir k n)) : Fin (n + 1) → ℝ) := (continuous_single p).comp hy
    refine hs.continuousOn.add ((axisCross p).continuous.comp_continuousOn ?_)
    refine ((hinv.comp ((hUc.mono inter_subset_left).comp hz.continuousOn fun q hq ↦ hq)
      fun q hq ↦ hq.2).clm_apply (L.continuous.comp_continuousOn (ContinuousOn.prodMk
        (((horizontal k n).continuous.comp continuous_fst).continuousOn.sub ?_)
          hy.continuousOn)))
    exact hB.comp hz.continuousOn hsub
  · intro q hq hqO
    have hX : alongPoint p φ F (ζ q.2) (T q.2) q (axisDir k n) = q.1 p :=
      h.alongPoint_axisDir hn hq
    have hη : η (alongPoint p φ F (ζ q.2) (T q.2) q, q.2) = q.1 := by
      simp only [η, hX]
      rw [show (horizontal k n (alongPoint p φ F (ζ q.2) (T q.2) q) -
          B (q.1 p, q.2), q.1 p) = P (q.1 p, q.2) q.1 from
        Prod.ext (by
          show _ = D (q.1 p, q.2) q.1
          rw [hD _ hqO.1]
          simp only [B, h.contractAbout_axisCurve hζ hq]
          funext i
          simp [horizontal, alongPoint, shrinkPoint]) rfl]
      show (Ring.inverse (U (q.1 p, q.2)) * U (q.1 p, q.2)) q.1 = q.1
      rw [Ring.inverse_mul_cancel _ hqO.2]
      rfl
    simp only [hX, hη]
    exact single_add_axisCross p q.1

end IsBirthChart

variable {ζ T : (Fin (l + 1) → ℝ) → ℝ} {J : ∀ i, IntSimplex (K' i) l} (hn : 1 ≤ n)
include hn

omit hn in
/-- Over the points of the axis which a chart of a whole member holds is a chart of a part of the
family. -/
theorem exists_chart_of_member {s : ExtSimplex l} {D : Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ))}
    {ψ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ}
    {G : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ} {sg : ℝ × (Fin 1 → ℝ) → Fin (n + 1) → ℝ}
    (g : IsBirthChart (l := 0) p (memberOverPoint σ.M s) D ψ G sg) {X : ℝ}
    (hx : HoldsAxis p D pointParam (ζ s.1) (T s.1) X) :
    ∃ M dom φ F sh, IsBirthChart (l := l) p M dom φ F sh ∧ M ⊆ σ.M ∧
      ((Pi.single p X : Fin (n + 1) → ℝ), s.1) ∈ alongDom p dom ζ T := by
  obtain ⟨V, dom₁, φ₁, F₁, sh₁, -, h₁, -, -, hA, -⟩ :=
    g.exists_chart_of_holdsAxis isCompact_empty (by simp) hx
  exact ⟨_, dom₁, φ₁, F₁, sh₁, h₁, inter_subset_left,
    show HoldsAxis p dom₁ s.1 (ζ s.1) (T s.1) ((Pi.single p X : Fin (n + 1) → ℝ) p) by
      rwa [Pi.single_eq_same]⟩

/-- A chart of a part of the family holds the points of the axis under a contracted point. -/
theorem exists_chart_of_alongSet {z : Total 0 (k + (n + 1)) l} (hz : z ∈ alongSet p σ.M ζ T J) :
    ∃ M dom φ F sh, IsBirthChart (l := l) p M dom φ F sh ∧ M ⊆ σ.M ∧
      ((Pi.single p (z.2.1 (axisDir k n)) : Fin (n + 1) → ℝ), z.2.2.1) ∈ alongDom p dom ζ T := by
  obtain ⟨a, y, s⟩ := z
  obtain ⟨-, D, ψ, G, sg, g, x, hx, he⟩ := hz
  dsimp only at g hx he ⊢
  rw [show y (axisDir k n) = x p by
    rw [← he]; exact g.alongPoint_axisDir hn (q := (x, pointParam)) hx]
  exact exists_chart_of_member g hx

/-- **The contracted family has patches of sheets** where the points of the axis lie in a chart of
a part of the family. -/
theorem IsBirthChart.exists_isSheetPatch_along {M : Set (Total 0 (k + (n + 1)) l)}
    {dom : Set ((Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ))}
    {φ : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}
    {F : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ}
    {sh : ℝ × (Fin (l + 1) → ℝ) → Fin (n + 1) → ℝ} (h : IsBirthChart p M dom φ F sh)
    (hM : M ⊆ σ.M)
    (hg : ∀ s, ∃ D ψ G sg, IsBirthChart (l := 0) p (memberOverPoint σ.M s) D ψ G sg)
    (hζ : ContDiff ℝ ∞ ζ) (hT : ContDiff ℝ ∞ T) {y : Fin (k + (n + 1)) → ℝ} {s : ExtSimplex l}
    (hys : (y, s) ∈ boxFamily J)
    (h₀ : ((Pi.single p (y (axisDir k n)) : Fin (n + 1) → ℝ), s.1) ∈ alongDom p dom ζ T) :
    ∃ W coord, ((0 : Fin 0 → ℝ), y, s.1) ∈ W ∧
      IsSheetPatch (alongSet p σ.M ζ T J) W (alongDom p dom ζ T)
        (fun q ↦ alongPoint p φ F (ζ q.2) (T q.2) q) coord := by
  obtain ⟨O, θ, hO, h₀O, hOd, -, hθc, hθ⟩ := h.exists_alongCoord hn hζ hT h₀
  obtain ⟨U, hU, hUbox⟩ := exists_isOpen_ambient_box 0 J
  have hchart := h.along hn hζ hT (M' := {z | ∃ x, (x, z.2.2.1) ∈ alongDom p dom ζ T ∧
    alongPoint p φ F (ζ z.2.2.1) (T z.2.2.1) (x, z.2.2.1) = z.2.1})
    fun _ _ ↦ Iff.rfl
  refine ⟨{e | (e.2.1 (axisDir k n), e.2.2) ∈ O} ∩ U, fun q ↦ θ (q.1, q.2.1),
    ⟨h₀O, (hUbox ((0 : Fin 0 → ℝ), y, s)).2 hys⟩, ?_⟩
  refine hchart.isSheetPatch ((hO.preimage
    (((continuous_apply _).comp (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd))).inter hU) ?_ ?_ ?_
  · rintro ⟨a, v, t⟩ ⟨hvO, hvU⟩
    obtain rfl : a = 0 := Subsingleton.elim _ _
    have hd := hOd _ hvO
    simp only [Total.toAmbient, alongDom, mem_ofPred_eq, Pi.single_eq_same] at hd
    have key := h.mem_alongSet_iff hn hM (ζ := ζ) (T := T) (J := J) hg v t
    exact ⟨fun hv ↦ (key.1 ⟨hv, hd⟩).2,
      fun hv ↦ (key.2 ⟨(hUbox _).1 hvU, hv⟩).1⟩
  · intro τ t hτ hW
    refine hθ (τ, t.1) hτ ?_
    have e :
        (alongPoint p φ F (ζ t.1) (T t.1) (τ, t.1) (axisDir k n), t.1) ∈ O :=
      hW.1
    rwa [h.alongPoint_axisDir hn (q := (τ, t.1)) hτ] at e
  · exact hθc.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousOn
      fun q hq ↦ hq.1.1

namespace IsAlongRoom

variable (hroom : IsAlongRoom p σ J ζ) (hζ : ContDiff ℝ ∞ ζ) (hT : ContDiff ℝ ∞ T)
  (hT' : ∀ s : ExtSimplex l, T s.1 ∈ Icc (0 : ℝ) 1)
include hroom hζ hT hT'

omit hn hζ hT in
/-- A point in the boxes is over a chart of a part of the family. -/
theorem exists_chart_near {y : Fin (k + (n + 1)) → ℝ} {s : ExtSimplex l}
    (hys : (y, s) ∈ boxFamily J) :
    ∃ M dom φ F sh, IsBirthChart (l := l) p M dom φ F sh ∧ M ⊆ σ.M ∧
      ((Pi.single p (y (axisDir k n)) : Fin (n + 1) → ℝ), s.1) ∈ alongDom p dom ζ T := by
  obtain ⟨D, ψ, G, sg, g, hax, -, -⟩ := hroom.exists_chart s
  have hX := mem_Ioo.2 (hys (axisDir k n))
  exact exists_chart_of_member g (hroom.holdsAxis hax (hT' s) hX)

/-- The contracted points are closed in the boxes. -/
theorem mem_of_mem_closure {z : Total 0 (k + (n + 1)) l}
    (hz : z ∈ closure (alongSet p σ.M ζ T J)) (hzJ : z.2 ∈ boxFamily J) :
    z ∈ alongSet p σ.M ζ T J := by
  obtain ⟨a, y, s⟩ := z
  obtain rfl : a = 0 := Subsingleton.elim _ _
  obtain ⟨M, dom, φ, F, sh, h, hM, h₀⟩ := hroom.exists_chart_near hT' hzJ
  have hg : ∀ s, ∃ D ψ G sg, IsBirthChart (l := 0) p (memberOverPoint σ.M s) D ψ G sg :=
    fun s ↦ let ⟨D, ψ, G, sg, g, _⟩ := hroom.exists_chart s; ⟨D, ψ, G, sg, g⟩
  obtain ⟨O, θ, hO, h₀O, hOd, hθp, hθc, hθ⟩ := h.exists_alongCoord hn hζ hT h₀
  let N : Set (Total 0 (k + (n + 1)) l) :=
    {u | (u.2.1 (axisDir k n), u.2.2.1) ∈ O ∧ u.2 ∈ boxFamily J}
  have hN : IsOpen N := (hO.preimage
      (((continuous_apply _).comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))).inter
    ((isOpen_boxes J).preimage continuous_snd)
  let q : Total 0 (k + (n + 1)) l → (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) :=
    fun u ↦ (θ (u.2.1, u.2.2.1), u.2.2.1)
  let R : Total 0 (k + (n + 1)) l → Fin (k + (n + 1)) → ℝ :=
    fun u ↦ alongPoint p φ F (ζ (q u).2) (T (q u).2) (q u)
  have hqd : ∀ u ∈ N, q u ∈ alongDom p dom ζ T := fun u hu ↦ by
    simpa [q, alongDom, hθp] using hOd _ hu.1
  have hR : ContinuousOn R N := (h.contDiffOn_alongPoint hζ hT).continuousOn.comp
    ((hθc.comp ((continuous_fst.comp continuous_snd).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).continuousOn
        fun u hu ↦ hu.1).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).continuousOn) hqd
  have hiff : ∀ u ∈ N, (u ∈ alongSet p σ.M ζ T J ↔ R u = u.2.1) := fun u hu ↦ by
    obtain ⟨b, v, t⟩ := u
    obtain rfl : b = 0 := Subsingleton.elim _ _
    have hd := hOd _ hu.1
    simp only [alongDom, mem_ofPred_eq, Pi.single_eq_same] at hd
    have key := h.mem_alongSet_iff hn hM (ζ := ζ) (T := T) (J := J) hg v t
    refine ⟨fun hv ↦ ?_, fun hv ↦ (key.2 ⟨hu.2, _, hqd _ hu, hv⟩).1⟩
    obtain ⟨-, x, hx, he⟩ := key.1 ⟨hv, hd⟩
    have hxp : x p = v (axisDir k n) := by
      rw [← he]
      exact (h.alongPoint_axisDir hn (q := (x, t.1)) hx).symm
    have hθx : θ (v, t.1) = x := by
      conv_lhs => rw [← he]
      exact hθ (x, t.1) hx (show (x p, t.1) ∈ O by rw [hxp]; exact hu.1)
    simp only [R, q, hθx]
    exact he
  have hzN : ((0 : Fin 0 → ℝ), y, s) ∈ N := ⟨h₀O, hzJ⟩
  refine (hiff _ hzN).2 ?_
  have : (𝓝[N ∩ alongSet p σ.M ζ T J] ((0 : Fin 0 → ℝ), y, s)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (hN.inter_closure ⟨hzN, hz⟩)
  refine tendsto_nhds_unique (f := R) ((hR _ hzN).mono_left (nhdsWithin_mono _ inter_subset_left))
    ((((continuous_fst.comp continuous_snd).tendsto ((0 : Fin 0 → ℝ), y, s)).mono_left
      nhdsWithin_le_nhds).congr'
        (eventually_nhdsWithin_of_forall fun u hu ↦ ((hiff u hu.1).1 hu.2).symm))

/-- **Properness over compact parts of the boxes.** -/
theorem isCompact_alongSet {Q : Set ((Fin (k + (n + 1)) → ℝ) × ExtSimplex l)}
    (hQ : Q ⊆ boxFamily J) (hQc : IsCompact Q) :
    IsCompact (alongSet p σ.M ζ T J ∩ Prod.snd ⁻¹' Q) := by
  have hc : IsCompact ((univ : Set (Fin 0 → ℝ)) ×ˢ Q) :=
    (toFinite _).isCompact.prod hQc
  refine hc.of_isClosed_subset (isClosed_of_closure_subset fun z hz ↦ ?_)
    fun z hz ↦ ⟨mem_univ _, hz.2⟩
  have hzQ : z.2 ∈ Q := ((hQc.isClosed.preimage continuous_snd).closure_subset_iff.2
    inter_subset_right) hz
  exact ⟨hroom.mem_of_mem_closure hn hζ hT hT' (closure_mono inter_subset_left hz) (hQ hzQ), hzQ⟩

end IsAlongRoom

end TangleGeneral.Higher
