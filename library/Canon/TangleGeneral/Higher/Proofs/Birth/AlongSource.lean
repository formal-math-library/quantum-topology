import Canon.TangleGeneral.Higher.Proofs.Birth.AcrossSet
import Canon.TangleGeneral.Higher.Proofs.Birth.AlongRoom
import Canon.TangleGeneral.Higher.Proofs.Birth.NewLegPoints
import Canon.TangleGeneral.Higher.Proofs.Birth.SheetShear

/-!
# Sources of points contracted along the axis

A straight member has over the shrunk point of the axis the same horizontal vectors across the axis
as the contracted member over the point.  So a contracted point has as source the point of the
member there with a factor of the part across the axis, where at scale `1` any factor in `[0, 1]`
stays in the boxes and elsewhere the factor `0` gives the point of the axis.  The source is written
with the points of the fold, so it does not depend on a chart, and with factor `1` at scale `1` it
is the point itself.

## Main definitions

* `TangleGeneral.Higher.alongSource σ ζ T C z`: the source.

## Main results

* `TangleGeneral.Higher.IsAlongRoom.exists_sourceChart`: one chart of the point and its source.
-/

open Set Filter HigherBord
open CobordismGeneral.Generation
open CobordismGeneral.Sites (hasDerivAt_add_smul)
open scoped ContDiff Topology

noncomputable section

-- The Hessians are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l m : ℕ} {p : Fin (n + 1)}

/-- **Across the axis the contracted points move horizontally by the map at the shrunk point.** -/
theorem horizontal_fderiv_of_eventuallyEq_alongPoint
    {φ : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}
    {F : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ} {w : Fin (l + 1) → ℝ}
    {f : (Fin (n + 1) → ℝ) → Fin (k + (n + 1)) → ℝ} {c t : ℝ} {x v : Fin (n + 1) → ℝ}
    (hd : DifferentiableAt ℝ f x)
    (hf : f =ᶠ[𝓝 x] fun y ↦ alongPoint p φ F c t (y, w)) (hv : v p = 0) :
    horizontal k n (fderiv ℝ f x v) =
      fderiv ℝ (fun y ↦ horizontal k n (φ (y, w))) (Pi.single p (c + t • (x p - c))) v := by
  set D := fderiv ℝ (fun y ↦ horizontal k n (φ (y, w))) (Pi.single p (c + t • (x p - c)))
  have hl : HasDerivAt (fun a : ℝ ↦ x + a • v) v 0 := hasDerivAt_add_smul _ _ _
  have h₁ := (horizontal k n).hasFDerivAt.comp_hasDerivAt 0
    (hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp))
  have h₂ : HasDerivAt (fun a : ℝ ↦ axisChord (axisCurve p φ w) c t (x p) +
      (D (axisCross p x) + a • D v)) (D v) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const (D v)).const_add (D (axisCross p x))).const_add
      (axisChord (axisCurve p φ w) c t (x p))
  refine (h₁.congr_of_eventuallyEq ?_).unique h₂
  have ht : Tendsto (fun a : ℝ ↦ x + a • v) (𝓝 0) (𝓝 x) := by
    simpa using hl.continuousAt.tendsto
  filter_upwards [ht.eventually hf] with a ha
  funext i
  simp only [Function.comp_apply, ha]
  simp [alongPoint, horizontal, hv, D, axisCross_eq_self p hv]

variable {K K' : Fin (k + (n + 1)) → ℕ} (σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l)
  (J : ∀ i, IntSimplex (K' i) l) (ζ T C : (Fin (l + 1) → ℝ) → ℝ)

/-- The axis value over the shrunk point of a position. -/
def shrunkAxis (z : Total 0 (k + (n + 1)) l) : ℝ × ExtSimplex l :=
  (shrinkPoint ζ (T z.2.2.1) (z.2.1 (axisDir k n), z.2.2.1), z.2.2)

/-- **The source of a contracted point**: the point of the straight member over the shrunk point
of the axis with the factor `C` of its part across the axis. -/
def alongSource (z : Total 0 (k + (n + 1)) l) : Fin (k + (n + 1)) → ℝ :=
  Fin.snoc (horizontal k n (foldPoint σ (shrunkAxis ζ T z)) + C z.2.2.1 •
      (horizontal k n z.2.1 - horizontal k n (foldPoint σ (z.2.1 (axisDir k n), z.2.2))))
    (foldPoint σ (shrunkAxis ζ T z) (Fin.last (k + n)) + C z.2.2.1 ^ 2 *
      (z.2.1 (Fin.last (k + n)) -
        foldPoint σ (z.2.1 (axisDir k n), z.2.2) (Fin.last (k + n))))

variable {σ J ζ T C}

/-- **The source restricts along maps of vertices.** -/
theorem alongSource_spatial (f : Fin (m + 1) → Fin (l + 1)) (z : Total 0 (k + (n + 1)) m) :
    alongSource (σ.spatial f) (ζ ∘ ExtSimplex.pushforward f) (T ∘ ExtSimplex.pushforward f)
        (C ∘ ExtSimplex.pushforward f) z =
      alongSource σ ζ T C (Total.map f z) := by
  have e : ∀ w : ℝ × ExtSimplex m,
      foldPoint (σ.spatial f) w = foldPoint σ (w.1, ExtSimplex.map f w.2) :=
    fun w ↦ foldPoint_map (σ := σ) (σ' := σ.spatial f) rfl
  simp only [alongSource, e]
  rfl

/-- Without a part across the axis nothing is added. -/
theorem alongSource_of_eq_zero {z : Total 0 (k + (n + 1)) l} (hC : C z.2.2.1 = 0) :
    alongSource σ ζ T C z = foldPoint σ (shrunkAxis ζ T z) := by
  rw [alongSource, hC]
  refine funext fun i ↦ ?_
  induction i using Fin.lastCases with
  | last => simp
  | cast i => simp [horizontal]

/-- **At scale `1` with factor `1` the source is the point.** -/
theorem alongSource_eq_self {z : Total 0 (k + (n + 1)) l} (hT : T z.2.2.1 = 1)
    (hC : C z.2.2.1 = 1) : alongSource σ ζ T C z = z.2.1 := by
  have e : shrunkAxis ζ T z = (z.2.1 (axisDir k n), z.2.2) := by simp [shrunkAxis, shrinkPoint, hT]
  rw [alongSource, e, hC]
  refine funext fun i ↦ ?_
  induction i using Fin.lastCases with
  | last => simp
  | cast i => simp [horizontal]

variable (hn : 1 ≤ n)
include hn

/-- The axis coordinate of a point of the fold. -/
theorem foldPoint_axisDir {p : Fin (n + 1)} {s : ExtSimplex l} {X : ℝ}
    {D : Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ))}
    {ψ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ}
    {G : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ} {sg : ℝ × (Fin 1 → ℝ) → Fin (n + 1) → ℝ}
    (g : IsBirthChart (l := 0) p (memberOverPoint σ.M s) D ψ G sg)
    (hX : (Pi.single p X, pointParam) ∈ D) :
    foldPoint σ (X, s) = ψ (Pi.single p X, pointParam) ∧
      foldPoint σ (X, s) (axisDir k n) = X := by
  have hy : foldPoint σ (X, s) ∈ foldPoints σ (X, s) :=
    foldPoint_mem (z := (X, s)) ((mem_foldSet_iff hn g).2 hX)
  exact ⟨((mem_foldPoints_iff hn g).1 hy).2.symm, hy.2.2⟩

namespace IsAlongRoom

variable (hroom : IsAlongRoom p σ J ζ)
include hroom

omit hn in
/-- The members have charts. -/
theorem hasMemberCharts : HasMemberCharts σ p := fun s ↦
  let ⟨D, ψ, G, sg, g, _⟩ := hroom.exists_chart s
  ⟨D, ψ, G, sg, g⟩

variable (hT : ∀ s : ExtSimplex l, T s.1 ∈ Icc (0 : ℝ) 1) {z : Total 0 (k + (n + 1)) l}
  (hz : z.2 ∈ boxFamily J)
include hT hz

omit hn in
/-- The axis value of a position and that over its shrunk point are in the span. -/
theorem axis_mem :
    z.2.1 (axisDir k n) ∈
        Ioo ((J (axisDir k n)).a 0 z.2.2) ((J (axisDir k n)).b (Fin.last _) z.2.2) ∧
      (shrunkAxis ζ T z).1 ∈
        Ioo ((J (axisDir k n)).a 0 z.2.2) ((J (axisDir k n)).b (Fin.last _) z.2.2) :=
  ⟨mem_Ioo.2 (hz _), hroom.shrink_mem (hT z.2.2) (mem_Ioo.2 (hz _))⟩

/-- **At scale `1` the source is in the boxes of the family.** -/
theorem alongSource_mem_box (hC : C z.2.2.1 ∈ Icc (0 : ℝ) 1) (ht : T z.2.2.1 = 1) :
    (alongSource σ ζ T C z, z.2.2) ∈ boxFamily σ.I := by
  have e : shrunkAxis ζ T z = (z.2.1 (axisDir k n), z.2.2) := by simp [shrunkAxis, shrinkPoint, ht]
  have hX := (hroom.axis_mem hT hz).1
  obtain ⟨D, ψ, G, sg, g, hax, -⟩ := hroom.exists_chart z.2.2
  have ha : (foldPoint σ (z.2.1 (axisDir k n), z.2.2), z.2.2) ∈ boxFamily σ.I :=
    σ.subset_box _ (foldPoint_mem (z := (z.2.1 (axisDir k n), z.2.2))
      ((mem_foldSet_iff hn g).2 (hax _ hX))).1
  have hz' := hroom.box hz
  intro i
  refine mem_Ioo.1 ?_
  induction i using Fin.lastCases with
  | last =>
    simpa [alongSource, e] using (convex_Ioo _ _).add_smul_sub_mem
      (mem_Ioo.2 (ha (Fin.last (k + n)))) (mem_Ioo.2 (hz' (Fin.last (k + n))))
      (t := C z.2.2.1 ^ 2) ⟨sq_nonneg _, pow_le_one₀ hC.1 hC.2⟩
  | cast i =>
    simpa [alongSource, e, horizontal] using (convex_Ioo _ _).add_smul_sub_mem
      (mem_Ioo.2 (ha i.castSucc)) (mem_Ioo.2 (hz' i.castSucc)) hC

end IsAlongRoom

/-- **One chart of a contracted point and its source**: a chart of a part of the family with the
two coordinates, straight near that of the source, which is over the shrunk point. -/
theorem IsAlongRoom.exists_sourceChart (hroom : IsAlongRoom p σ J ζ)
    (hT : ∀ s : ExtSimplex l, T s.1 ∈ Icc (0 : ℝ) 1)
    (hC : ∀ s : ExtSimplex l, C s.1 ∈ Icc (0 : ℝ) 1)
    (hTC : ∀ s : ExtSimplex l, T s.1 = 1 ∨ C s.1 = 0)
    {z : Total 0 (k + (n + 1)) l} (hz : z ∈ alongSet p σ.M ζ T J) :
    ∃ M dom φ F sh, M ⊆ σ.M ∧ IsBirthChart (l := l) p M dom φ F sh ∧ ∃ x τ,
      (x, z.2.2.1) ∈ alongDom p dom ζ T ∧
      alongPoint p φ F (ζ z.2.2.1) (T z.2.2.1) (x, z.2.2.1) = z.2.1 ∧
      (τ, z.2.2.1) ∈ dom ∧ φ (τ, z.2.2.1) = alongSource σ ζ T C z ∧
      τ p = shrinkPoint ζ (T z.2.2.1) (x p, z.2.2.1) ∧ (T z.2.2.1 = 1 → C z.2.2.1 = 1 → τ = x) ∧
      (fun y ↦ φ (y, z.2.2.1)) =ᶠ[𝓝 τ] fun y ↦ alongPoint p φ F 0 1 (y, z.2.2.1) := by
  obtain ⟨z₀, y, s⟩ := z
  obtain rfl : z₀ = 0 := Subsingleton.elim _ _
  have hbox : (y, s) ∈ boxFamily J := alongSet_subset_box hz
  obtain ⟨hX, hX'⟩ := hroom.axis_mem hT (z := ((0 : Fin 0 → ℝ), y, s)) hbox
  obtain ⟨D, ψ, G, sg, g, hax, hline, hfull⟩ := hroom.exists_chart s
  set X := y (axisDir k n) with hXdef
  set X' := shrinkPoint ζ (T s.1) (X, s.1) with hX'def
  change X ∈ _ at hX
  change X' ∈ _ at hX'
  have haxX : HoldsAxis p D pointParam (ζ s.1) (T s.1) X := hroom.holdsAxis hax (hT s) hX
  -- the coordinate of the point in the straight chart
  obtain ⟨V₀, dom₀, φ₀, F₀, sh₀, -, h₀, -, -, hax₀, -⟩ :=
    g.exists_chart_of_holdsAxis isCompact_empty (by simp) haxX
  obtain ⟨-, v, hvd, hve⟩ := (h₀.mem_alongSet_iff hn inter_subset_left (ζ := ζ) (T := T)
    (J := J) hroom.hasMemberCharts y s).1 ⟨hz, hax₀⟩
  have hvX : v p = X :=
    (h₀.alongPoint_axisDir hn (q := (v, s.1)) hvd).symm.trans (congrFun hve _)
  obtain ⟨x, hxp, hx, hxe⟩ := g.exists_alongPoint_member h₀ hn inter_subset_left
    (c := ζ s.1) (t := T s.1) (x := v) hvd
  rw [hvX] at hxp
  rw [hve] at hxe
  -- the coordinate of the source
  set r := C s.1 with hrdef
  set τ : Fin (n + 1) → ℝ := Pi.single p X' + r • axisCross p x with hτdef
  have hτp : τ p = X' := by simp [τ]
  have hτc : axisCross p τ = r • axisCross p x := by
    simp [τ, map_add, axisCross_eq_self p (axisCross_self p x)]
  -- the chord of the axis counts only at scale `1`
  have hchord : r • axisChord (axisCurve p ψ pointParam) (ζ s.1) (T s.1) X =
      r • horizontal k n (ψ (Pi.single p X, pointParam)) := by
    rcases hTC s with ht | hC₀
    · rw [ht, axisChord_one]
      rfl
    · simp [hrdef, hC₀]
  have hsrc : alongPoint p ψ G 0 1 (τ, pointParam) =
      alongSource σ ζ T C ((0 : Fin 0 → ℝ), y, s) := by
    obtain ⟨e, -⟩ := foldPoint_axisDir hn g (hax _ hX)
    obtain ⟨e', -⟩ := foldPoint_axisDir hn g (hax _ hX')
    have hy₁ : horizontal k n y = axisChord (axisCurve p ψ pointParam) (ζ s.1) (T s.1) X +
        fderiv ℝ (fun v ↦ horizontal k n (ψ (v, pointParam))) (Pi.single p X') (axisCross p x) := by
      rw [← hxe]
      funext i
      simp [alongPoint, horizontal, hxp, X', shrinkPoint]
    have hy₂ : y (Fin.last (k + n)) =
        G (Pi.single p X, pointParam) + axisForm p G (X', pointParam) x x := by
      rw [← hxe]
      simp [alongPoint, hxp, X', shrinkPoint]
    simp only [alongSource]
    rw [show foldPoint σ (y (axisDir k n), s) = _ from e,
      show foldPoint σ (shrunkAxis ζ T ((0 : Fin 0 → ℝ), y, s)) = _ from e',
      g.last_eq _ (hax _ hX), g.last_eq _ (hax _ hX'), hy₁, hy₂]
    funext i
    induction i using Fin.lastCases with
    | last =>
      simp only [alongPoint, Fin.snoc_last, hτp, axisForm, one_mul, sub_zero, zero_add,
        ContinuousLinearMap.bilinearComp_apply, hτc, map_smul, smul_apply, smul_eq_mul]
      ring
    | cast i =>
      simp only [alongPoint, Fin.snoc_castSucc, axisChord_one, axisCurve, hτp, hτc, one_smul,
        sub_zero, zero_add, map_smul]
      rw [show r • (axisChord (axisCurve p ψ pointParam) (ζ s.1) (T s.1) X +
          fderiv ℝ (fun v ↦ horizontal k n (ψ (v, pointParam))) (Pi.single p X')
            (axisCross p x) - horizontal k n (ψ (Pi.single p X, pointParam))) =
        r • fderiv ℝ (fun v ↦ horizontal k n (ψ (v, pointParam))) (Pi.single p X')
          (axisCross p x) from by rw [smul_sub, smul_add, hchord]; abel]
  have hτD : (τ, pointParam) ∈ D := by
    rcases hTC s with ht | hC₀'
    · exact hfull τ (hτp.symm ▸ hax _ hX')
        (hsrc ▸ hroom.alongSource_mem_box hn hT (z := ((0 : Fin 0 → ℝ), y, s)) hbox (hC s) ht)
    · have e : τ = Pi.single p X' := by simp [τ, hrdef, hC₀']
      exact e.symm ▸ hax _ hX'
  have hτe : ψ (τ, pointParam) = alongSource σ ζ T C ((0 : Fin 0 → ℝ), y, s) :=
    (hline τ hτD).trans hsrc
  obtain ⟨V, dom, φ, F, sh, -, h, hF, hA, hax₁, hφ⟩ :=
    g.exists_chart_of_holdsAxis (A := {τ}) isCompact_singleton (by simpa using hτD) haxX
  have hτ₁ : (τ, s.1) ∈ dom := hA τ rfl
  refine ⟨_, dom, φ, F, sh, inter_subset_left, h, x, τ, by simpa [alongDom, hxp] using hax₁,
    ?_, hτ₁, (hφ _ hτ₁).2.trans hτe, by rw [hxp]; exact hτp, fun ht hr ↦ ?_, ?_⟩
  · exact (IsBirthChart.alongPoint_congr
      (by rw [hxp]; exact (h.eventually_mem hax₁.shrunk).mono fun u hu ↦ (hφ _ hu).2)
      ((h.eventually_mem hax₁.centre).mono fun u hu ↦ (hφ _ hu).2) hF).trans hxe
  · replace hr : r = 1 := hr
    have e : X' = x p := by simp [X', shrinkPoint, show T s.1 = 1 from ht, hxp]
    simp only [τ, hr, one_smul, e, single_add_axisCross]
  · have hp : Tendsto (fun v : Fin (n + 1) → ℝ ↦ (Pi.single p (v p) : Fin (n + 1) → ℝ)) (𝓝 τ)
        (𝓝 (Pi.single p X')) :=
      (((continuous_single (A := fun _ : Fin (n + 1) ↦ ℝ) p).comp
        (continuous_apply p)).tendsto' _ _ (by simp [hτp]))
    have hsh : (Pi.single p X', s.1) ∈ dom := hax₁.shrunk
    filter_upwards [h.eventually_mem hτ₁, hp.eventually ((h.eventually_mem hsh).eventually_nhds)]
      with v hv hv₀
    rw [(hφ _ hv).2, hline v (hφ _ hv).1]
    have e₀ : (0 : ℝ) + (1 : ℝ) • (v p - 0) = v p := by simp
    have hc : axisCurve p φ s.1 (v p) = axisCurve p ψ pointParam (v p) :=
      congrArg (horizontal k n) (hφ _ hv₀.self_of_nhds).2
    simp only [alongPoint, e₀, axisChord_one, hc, hF, axisForm]
    have e₂ : fderiv ℝ (fun u ↦ horizontal k n (φ (u, s.1))) (Pi.single p (v p)) =
        fderiv ℝ (fun u ↦ horizontal k n (ψ (u, pointParam))) (Pi.single p (v p)) :=
      Filter.EventuallyEq.fderiv_eq
        (hv₀.mono fun u hu ↦ congrArg (horizontal k n) (hφ _ hu).2)
    rw [e₂]

end TangleGeneral.Higher
