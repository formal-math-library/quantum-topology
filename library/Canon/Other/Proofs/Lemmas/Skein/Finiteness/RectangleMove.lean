import Canon.Other.Proofs.Lemmas.Skein.ThreadedBasis.InteriorPush
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.ModelStar

/-!
# Moving a curve along the levels of a rectangle

A smooth family of maps of a middle rectangle that keep the first coordinate, are affine in the
second and are the identity near the ends extends to a smooth family of injective immersions of the
middle surface. So a simple closed curve can be moved along the levels of a rectangle.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter

namespace Canon.Skein

open BandModel (Plane)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M}

namespace GraphModel

variable (Γ : GraphModel o) (e : Γ.Edge)

open Classical in
/-- A map given in the coordinates of a rectangle, the identity elsewhere. -/
def onRect (g : Plane → Plane) (x : Γ.middleSurface) : Γ.middleSurface :=
  if x ∈ Γ.middleRect e then Γ.pieceAt (.inr e) (g (Γ.middleChart (.inr e) x)) else x

variable {Γ e}

/-- The coordinates of the point of a piece with given coordinates. -/
lemma middleChart_pieceAt {i : Γ.Vertex ⊕ Γ.Edge} {p : Plane} (hp : p ∈ Γ.middleDomain i) :
    Γ.middleChart i (Γ.pieceAt i p) = p :=
  (Γ.middleChart i).right_inv (by rwa [Γ.middleChart_target])

/-- The value in the rectangle. -/
lemma onRect_pieceAt (g : Plane → Plane) {p : Plane} (hp : p ∈ Γ.middleDomain (.inr e)) :
    Γ.onRect e g (Γ.pieceAt (.inr e) p) = Γ.pieceAt (.inr e) (g p) := by
  rw [onRect, if_pos (show Γ.pieceAt (.inr e) p ∈ Γ.middleRect e from mem_image_of_mem _ hp),
    middleChart_pieceAt hp]

/-- Away from the rectangle nothing moves. -/
lemma onRect_of_notMem (g : Plane → Plane) {x : Γ.middleSurface} (hx : x ∉ Γ.middleRect e) :
    Γ.onRect e g x = x := if_neg hx

/-- A part of a rectangle off its ends is closed in the middle surface. -/
lemma isClosed_innerRect {η : ℝ} (hη : η ≤ 3 / 2) :
    IsClosed (Γ.pieceAt (.inr e) '' (↑(Γ.middleDomain (.inr e)) ∩ {p | |p 0| ≤ η})) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨i, p, hp, rfl⟩ := Γ.exists_pieceAt_eq x
  have hfar : ∀ j : Γ.Vertex ⊕ Γ.Edge, j ≠ .inr e → ∀ q ∈ Γ.middleDomain j,
      Γ.pieceAt j q ∉ Γ.pieceAt (.inr e) '' (↑(Γ.middleDomain (.inr e)) ∩ {p | |p 0| ≤ η}) := by
    rintro j hj q hq ⟨r, ⟨hr, hr0⟩, he⟩
    rcases Γ.glued_of_pieceAt_eq hr hq he with ⟨h, -⟩ | ⟨e', s, -, -, hs, -⟩ | ⟨e', s, -, h, -⟩
    · exact hj h.symm
    · have : endSign s * r 0 ≤ |r 0| := by
        cases s <;> simp [endSign, le_abs_self, neg_le_abs]
      linarith [show |r 0| ≤ η from hr0]
    · exact absurd h (by simp)
  by_cases hi : i = .inr e
  · subst hi
    refine mem_of_superset ((Γ.isOpen_image_pieceAt ((Γ.middleDomain _).isOpen.inter
      (isOpen_lt (continuous_const (y := η)) (show Continuous fun p : Plane => |p 0| by fun_prop)))
      inter_subset_left).mem_nhds ⟨p, ⟨hp, show η < |p 0| from
        lt_of_not_ge fun h => hx ⟨p, ⟨hp, h⟩, rfl⟩⟩, rfl⟩) ?_
    rintro _ ⟨q, ⟨hq, hq0⟩, rfl⟩ ⟨r, ⟨hr, hr0⟩, he⟩
    have hqr : r = q := by rw [← middleChart_pieceAt hr, he, middleChart_pieceAt hq]
    exact (not_le.2 (show η < |q 0| from hq0)) (hqr ▸ hr0)
  · refine mem_of_superset ((Γ.isOpen_image_pieceAt (Γ.middleDomain i).isOpen Subset.rfl).mem_nhds
      (mem_image_of_mem _ hp)) ?_
    rintro _ ⟨q, hq, rfl⟩
    exact hfar i hi q hq

/-- A family of maps of the plane that is the identity outside a strip gives a smooth family on
the middle surface where it stays in the rectangle. -/
lemma contMDiffAt_onRect {η : ℝ} (hη : η ≤ 3 / 2) {g : ℝ × Plane → Plane}
    (hsupp : ∀ r p, η < |p 0| → g (r, p) = p) {r : ℝ} {x : Γ.middleSurface}
    (hg : x ∈ Γ.middleRect e → ContDiffAt ℝ ∞ g (r, Γ.middleChart (.inr e) x) ∧
      g (r, Γ.middleChart (.inr e) x) ∈ Γ.middleDomain (.inr e)) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
      (fun z : ℝ × Γ.middleSurface => Γ.onRect e (fun p => g (z.1, p)) z.2) (r, x) := by
  by_cases hx : x ∈ Γ.middleRect e
  · obtain ⟨hgs, hgm⟩ := hg hx
    have hsrc : x ∈ (Γ.middleChart (.inr e)).source := by
      obtain ⟨p, hp, rfl⟩ := hx
      exact (Γ.middleChart _).map_target (by rwa [Γ.middleChart_target])
    have hchart : ContMDiffAt (𝓡 2) (𝓡 2) ∞ (Γ.middleChart (.inr e)) x :=
      contMDiffAt_of_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas (mem_range_self (Sum.inr e))) hsrc
    have hpair : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × Plane) ∞
        (fun z : ℝ × Γ.middleSurface => (z.1, Γ.middleChart (.inr e) z.2)) (r, x) :=
      contMDiffAt_fst.prodMk_space (hchart.comp (r, x) contMDiffAt_snd)
    refine (((Γ.isPositivePatch_pieceAt (.inr e)).smooth.contMDiffAt
      ((Γ.middleDomain _).isOpen.mem_nhds hgm)).comp (r, x)
        (hgs.contMDiffAt.comp (r, x) hpair)).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      ((Γ.isOpen_middleRect e).mem_nhds hx)] with z hz
    exact if_pos hz
  · have hout : x ∉ Γ.pieceAt (.inr e) '' (↑(Γ.middleDomain (.inr e)) ∩ {p | |p 0| ≤ η}) :=
      fun h => hx (image_mono inter_subset_left h)
    refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      ((isClosed_innerRect hη).isOpen_compl.mem_nhds hout)] with z hz
    by_cases hz' : z.2 ∈ Γ.middleRect e
    · obtain ⟨p, hp, he⟩ := hz'
      rw [← he, onRect_pieceAt _ hp, hsupp _ _ (lt_of_not_ge fun h => hz ⟨p, ⟨hp, h⟩, he⟩)]
    · exact onRect_of_notMem _ hz'

/-- A simple closed curve is isotopic to its image under an affine move along the levels of a
rectangle. -/
theorem exists_isIsotopic_verticalMove {β ν : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β)
    (hν : ContDiff ℝ ∞ ν) (hbound : ∀ y, |ν y| ≤ β y) (hlt : ∀ y, β y < 1) {η : ℝ}
    (hη : η ≤ 3 / 2) (hsupp : ∀ y, η < |y| → β y = 0)
    (γ : SimpleClosedCurve (𝓡 2) Γ.middleSurface) :
    ∃ δ : SimpleClosedCurve (𝓡 2) Γ.middleSurface, γ.IsIsotopic δ ∧ ∀ t,
      δ t = Γ.onRect e (fun p => !₂[p 0, (1 - β (p 0)) * p 1 + ν (p 0)]) (γ t) := by
  have hβ0 : ∀ y, 0 ≤ β y := fun y => (abs_nonneg _).trans (hbound y)
  let a : ℝ → ℝ := Real.smoothTransition
  have ha : ∀ r, 0 ≤ a r ∧ a r ≤ 1 := fun r =>
    ⟨Real.smoothTransition.nonneg r, Real.smoothTransition.le_one r⟩
  have haβ : ∀ r y, 0 < 1 - a r * β y := fun r y => by
    nlinarith [mul_le_mul_of_nonneg_right (ha r).2 (hβ0 y), hlt y]
  let g : ℝ × Plane → Plane := fun z =>
    !₂[z.2 0, (1 - a z.1 * β (z.2 0)) * z.2 1 + a z.1 * ν (z.2 0)]
  let ginv : ℝ × Plane → Plane := fun z =>
    !₂[z.2 0, (z.2 1 - a z.1 * ν (z.2 0)) / (1 - a z.1 * β (z.2 0))]
  have hcoord : ∀ i, ContDiff ℝ ∞ fun z : ℝ × Plane => z.2 i := fun i =>
    (contDiff_piLp_apply (p := 2) (i := i)).comp contDiff_snd
  have ha' : ContDiff ℝ ∞ fun z : ℝ × Plane => a z.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hgs : ContDiff ℝ ∞ g := contDiff_euclidean.2 fun i => by
    fin_cases i
    · simpa [g] using hcoord 0
    · simpa [g] using ((contDiff_const.sub (ha'.mul (hβ.comp (hcoord 0)))).mul (hcoord 1)).add
        (ha'.mul (hν.comp (hcoord 0)))
  have hginv : ContDiff ℝ ∞ ginv := contDiff_euclidean.2 fun i => by
    fin_cases i
    · simpa [ginv] using hcoord 0
    · simpa [ginv, Pi.div_def] using ((hcoord 1).sub (ha'.mul (hν.comp (hcoord 0)))).div
        (contDiff_const.sub (ha'.mul (hβ.comp (hcoord 0)))) fun z => (haβ _ _).ne'
  have hid : ∀ r p, η < |(p : Plane) 0| → g (r, p) = p ∧ ginv (r, p) = p := fun r p h => by
    have h0 := hsupp _ h
    have h1 : ν (p 0) = 0 := abs_nonpos_iff.1 (h0 ▸ hbound _)
    constructor <;> ext i <;> fin_cases i <;> simp [g, ginv, h0, h1]
  have hmem : ∀ r, ∀ p ∈ Γ.middleDomain (.inr e), g (r, p) ∈ Γ.middleDomain (.inr e) := by
    rintro r p ⟨hp0, hp1⟩
    refine ⟨by simpa [g] using hp0, ?_⟩
    show |g (r, p) 1| < 1
    simp only [g, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    obtain ⟨h1, h2⟩ := abs_lt.1 (show |p 1| < 1 from hp1)
    obtain ⟨h3, h4⟩ := abs_le.1 (hbound (p 0))
    refine abs_lt.2 ⟨?_, ?_⟩ <;>
      nlinarith [haβ r (p 0), mul_le_mul_of_nonneg_left h3 (ha r).1,
        mul_le_mul_of_nonneg_left h4 (ha r).1]
  have hleft : ∀ r p, ginv (r, g (r, p)) = p := fun r p => by
    ext i
    fin_cases i
    · simp [g, ginv]
    · simp [g, ginv, (haβ r (p 0)).ne']
  set h : ℝ → Γ.middleSurface → Γ.middleSurface := fun r => Γ.onRect e fun p => g (r, p) with hh
  set k : ℝ → Γ.middleSurface → Γ.middleSurface := fun r => Γ.onRect e fun p => ginv (r, p) with hk
  have hsm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
      (fun z : ℝ × Γ.middleSurface => h z.1 z.2) := fun z =>
    contMDiffAt_onRect hη (fun r p hp => (hid r p hp).1) fun hx => by
      obtain ⟨p, hp, he⟩ := hx
      rw [← he, middleChart_pieceAt hp]
      exact ⟨hgs.contDiffAt, hmem _ p hp⟩
  have hkh : ∀ r x, k r (h r x) = x := by
    intro r x
    by_cases hx : x ∈ Γ.middleRect e
    · obtain ⟨p, hp, rfl⟩ := hx
      simp only [hh, hk, onRect_pieceAt _ hp, onRect_pieceAt _ (hmem r p hp), hleft]
    · simp only [hh, hk, onRect_of_notMem _ hx]
  have hksm : ∀ r x, ContMDiffAt (𝓡 2) (𝓡 2) ∞ (k r) (h r x) := fun r x => by
    refine (contMDiffAt_onRect hη (fun r p hp => (hid r p hp).2) (r := r) fun hy => ?_).comp
      (h r x) (contMDiffAt_const.prodMk contMDiffAt_id)
    obtain ⟨q, hq, he⟩ := hy
    have hx : x ∈ Γ.middleRect e := by
      by_contra hx
      simp only [hh, onRect_of_notMem _ hx] at he
      exact hx ⟨q, hq, he⟩
    obtain ⟨p, hp, rfl⟩ := hx
    simp only [hh, onRect_pieceAt _ hp, middleChart_pieceAt (hmem r p hp), hleft]
    exact ⟨hginv.contDiffAt, hp⟩
  have himm : ∀ r x, Function.Injective (mfderiv (𝓡 2) (𝓡 2) (h r) x) := fun r x => by
    have hd : MDifferentiableAt (𝓡 2) (𝓡 2) (h r) x :=
      ((hsm.comp (contMDiff_const.prodMk contMDiff_id)) x).mdifferentiableAt (by simp)
    have hc := mfderiv_comp x ((hksm r x).mdifferentiableAt (by simp)) hd
    rw [show k r ∘ h r = id from funext (hkh r), mfderiv_id] at hc
    exact fun u v huv => by
      have := congrArg (mfderiv (𝓡 2) (𝓡 2) (k r) (h r x)) huv
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, ← hc] at this
      exact this
  let Φ : ℝ → SimpleClosedCurve (𝓡 2) Γ.middleSurface := fun r =>
    γ.map (hsm.comp (contMDiff_const.prodMk contMDiff_id))
      (fun x y hxy => by simpa [hkh] using congrArg (k r) hxy) (himm r)
  refine ⟨Φ 1, ⟨Φ, hsm.comp (contMDiff_fst.prodMk (γ.contMDiff_toFun.comp contMDiff_snd)), ?_, rfl⟩,
    fun t => ?_⟩
  · funext t
    show h 0 (γ t) = γ t
    by_cases hx : γ t ∈ Γ.middleRect e
    · obtain ⟨p, hp, he⟩ := hx
      rw [← he]
      simp only [hh, onRect_pieceAt _ hp]
      congr 1
      ext i; fin_cases i <;> simp [g, a, Real.smoothTransition.zero_of_nonpos]
    · exact onRect_of_notMem _ hx
  · show h 1 (γ t) = _
    simp [hh, g, a, Real.smoothTransition.one_of_one_le]

end GraphModel

end Canon.Skein

end
