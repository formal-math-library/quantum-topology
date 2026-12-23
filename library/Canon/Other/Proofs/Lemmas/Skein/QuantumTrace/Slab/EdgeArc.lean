import Canon.Other.Proofs.Lemmas.Analysis.IncreasingSqueeze
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.EdgeFront
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.EdgePush

/-!
# Arcs in a column near the edge

A curve on a falling plane of a column, near the edge, has an embedded front in the slab. At its
horizontal points its velocity has the sign that decides how the vertical of the column turns
about it. Tangles that consist of fixed framed points and a piece in the column have their slab
bands homotopic to bands in which the piece is pushed towards the edge.

## Main definitions

* `Canon.QuantumTrace.IsFrontArc`: an arc near a face with embedded front.

## Main results

* `Canon.QuantumTrace.isFrontArc_of_planeCurve`, `exists_homotopic_pushed`
-/

noncomputable section

open Set Filter Function
open scoped ContDiff Topology Manifold

namespace Canon.QuantumTrace

open Skein StripModel

private abbrev E := EuclideanSpace ℝ (Fin 3)
private abbrev P := EuclideanSpace ℝ (Fin 2)

/-- An arc at levels below `δ` from the face at the bottom or at the top, first coordinates
within `r / 4` of `m / 2`, with embedded front, transverse to the levels at its ends. Where it is
level its first two velocities have one sign at the bottom and opposite signs at the top. -/
structure IsFrontArc (top : Bool) (r m δ : ℝ) (κ : ℝ → E) : Prop where
  smooth : ContDiffOn ℝ ∞ κ (Icc 0 1)
  front_injOn : InjOn (fun t => (κ t 0, κ t 2)) (Icc 0 1)
  front_immersed : ∀ t ∈ Icc (0 : ℝ) 1, frontProjection (derivWithin κ (Icc 0 1) t) ≠ 0
  level_dir : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin κ (Icc 0 1) t 2 = 0 →
    0 < (if top then -1 else 1) * (derivWithin κ (Icc 0 1) t 0 * derivWithin κ (Icc 0 1) t 1)
  level_mem : ∀ t ∈ Ioo (0 : ℝ) 1, edgeLevel top (κ t 2, κ t 1) ∈ Ioo 0 δ
  transverse : ∀ b : Fin 2, derivWithin κ (Icc 0 1) ((b : ℕ) : ℝ) 2 ≠ 0
  near_mid : ∀ t ∈ Icc (0 : ℝ) 1, |2 * κ t 0 - m| < r / 2

/-- The point over a point of the plane on the plane of height slope `-k`. -/
def planeLift (k : ℝ) (v : P) : E := !₂[v 0, v 1, -(k * v 1)]

/-- A lifted point lies over its point. -/
lemma planePoint_planeLift (k : ℝ) (v : P) : Skein.planePoint (planeLift k v) = v :=
  plane_ext (by simp [Skein.planePoint, planeLift]) (by simp [Skein.planePoint, planeLift])

variable {ψ : EuclideanHalfSpace 2 → (surface false).punctured} {c r : ℝ} {top : Bool}

/-- A lifted point in the slab. -/
lemma edgeSlab_planeLift (k : ℝ) (v : P) : edgeSlab ψ c r (planeLift k v) =
    !₂[columnFront ψ c r k v, (edgeCoord ψ v).2, (edgeCoord ψ v).1] := by
  rw [edgeSlab_eq, planePoint_planeLift]
  ext i
  fin_cases i <;> simp [planeLift, columnFront]
  ring

section Chart

variable (hψ : IsPositiveHalfPlaneChart (surface false).puncturedOrientation ψ)
include hψ

/-- The edge of a half plane chart is on one of the faces. -/
theorem exists_edgeLevel_eq_zero : ∃ top, edgeLevel top (edgeCoord ψ 0) = 0 := by
  have hb := (isBoundaryPoint_iff (q := (ψ (SmoothDisc.halfPoint (0 : P)), (0 : ℝ)))).1
    (hψ.isBoundaryPoint (by rw [SmoothDisc.val_halfPoint (by simp)]; simp))
  rcases hb with h | h
  · exact ⟨false, by simpa [edgeLevel, edgeCoord] using h⟩
  · exact ⟨true, by simp [edgeLevel, edgeCoord, h]⟩

/-- The face of the edge is that of each of its points. -/
theorem edgeLevel_center {v : P} (hv : v 0 = 0) (h : edgeLevel top (edgeCoord ψ v) = 0) :
    edgeLevel top (edgeCoord ψ 0) = 0 := by
  obtain ⟨top', h'⟩ := exists_edgeLevel_eq_zero hψ
  have := edgeLevel_edgeCoord_zero hψ h' hv
  cases top <;> cases top' <;> simp [edgeLevel] at h this ⊢ <;>
    first
    | exact h'
    | linarith [h, this]

/-- Along the edge the shift of the heights is constant. -/
theorem slabShift_edge (h0 : edgeLevel top (edgeCoord ψ 0) = 0) (y : ℝ) :
    slabShift (edgeCoord ψ (Canon.planePoint 0 y)) = slabShift (edgeCoord ψ 0) := by
  set f : ℝ → ℝ := fun t => slabShift (edgeCoord ψ (Canon.planePoint 0 t))
  have hd : ∀ t, HasDerivAt f 0 t := fun t => by
    have hm : Canon.planePoint 0 t ∈ halfPlane := show 0 ≤ Canon.planePoint 0 t 0 by simp
    have hl : HasDerivWithinAt (fun s : ℝ => Canon.planePoint 0 s) (Canon.planePoint 0 1)
        univ t := by
      have e : (fun s : ℝ => Canon.planePoint 0 s) = fun s => s • Canon.planePoint 0 1 :=
        funext fun s => plane_ext (by simp) (by simp)
      rw [e]
      exact HasDerivAt.hasDerivWithinAt
        (by simpa using (hasDerivAt_id t).smul_const (Canon.planePoint 0 1))
    have hface : (edgeCoord ψ (Canon.planePoint 0 t)).1 = 0 ∨
        (edgeCoord ψ (Canon.planePoint 0 t)).1 = 1 := by
      have h := edgeLevel_edgeCoord_zero hψ h0 (v := Canon.planePoint 0 t) (by simp)
      cases top <;> simp [edgeLevel] at h
      · exact .inl h
      · exact .inr (by linarith)
    have hq := (edgeCoord_mem (ψ := ψ) (Canon.planePoint 0 t)).2
    have hχ := ((contDiffAt_slabShift hq).differentiableAt (by simp)).hasFDerivAt
      |>.comp_hasDerivWithinAt t (((contDiffOn_edgeCoord hψ).differentiableOn (by simp) _
        hm).hasFDerivWithinAt.comp_hasDerivWithinAt t hl
          fun s _ => show 0 ≤ Canon.planePoint 0 s 0 by simp)
    rw [fderiv_slabShift_eq_zero hq hface, _root_.zero_apply,
      hasDerivWithinAt_univ] at hχ
    exact hχ
  have h := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) y 0
  rwa [show f 0 = slabShift (edgeCoord ψ 0) from congrArg (fun v => slabShift (edgeCoord ψ v))
    (plane_ext (by simp) (by simp))] at h

/-- Near the edge the shift of the heights is near that of the edge. -/
theorem eventually_slabShift_near (h0 : edgeLevel top (edgeCoord ψ 0) = 0) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ v ∈ edgeStrip ε,
      |slabShift (edgeCoord ψ v) - slabShift (edgeCoord ψ 0)| < η :=
  exists_edgeStrip fun y _ => by
    have hm : Canon.planePoint 0 y ∈ halfPlane := show 0 ≤ Canon.planePoint 0 y 0 by simp
    refine (((contDiffOn_slabShift_edgeCoord hψ).continuousOn.sub continuousOn_const).abs _
      hm).eventually_lt_const ?_
    simp [slabShift_edge hψ h0 y, hη]

/-- A curve on a falling plane near the edge, level at most once at each end, is an arc with
embedded front. -/
theorem isFrontArc_of_planeCurve (hr : 0 < r) {k ε δ : ℝ}
    (hbox : InjOn (fun v => (columnFront ψ c r k v, edgeLevel top (edgeCoord ψ v))) (edgeStrip ε) ∧
      ∀ v ∈ edgeStrip ε,
        0 < fderivWithin ℝ (edgeLevel top ∘ edgeCoord ψ) halfPlane v (Canon.planePoint 1 0) ∧
        ∀ e, e ≠ 0 → fderivWithin ℝ (edgeLevel top ∘ edgeCoord ψ) halfPlane v e = 0 →
          0 < (if top then -1 else 1) * (fderivWithin ℝ (columnFront ψ c r k) halfPlane v e *
            (fderivWithin ℝ (edgeCoord ψ) halfPlane v e).2))
    (hnear : ∀ v ∈ edgeStrip ε, |slabShift (edgeCoord ψ v) - slabShift (edgeCoord ψ 0)| < r / 8)
    {v v' : ℝ → P} (hv : ContDiffOn ℝ ∞ v (Icc 0 1))
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt v (v' t) (Icc 0 1) t)
    (hstrip : ∀ t ∈ Icc (0 : ℝ) 1, v t ∈ edgeStrip ε) (hinj : InjOn v (Icc 0 1))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, v' t ≠ 0) (hend : ∀ b : Fin 2, v' ((b : ℕ) : ℝ) 1 = 0)
    (hk : ∀ t ∈ Icc (0 : ℝ) 1, |k * v t 1| ≤ 1 / 4)
    (hlev : ∀ t ∈ Ioo (0 : ℝ) 1, edgeLevel top (edgeCoord ψ (v t)) ∈ Ioo 0 δ) :
    IsFrontArc top r (c + slabShift (edgeCoord ψ 0)) δ
      (fun t => edgeSlab ψ c r (planeLift k (v t))) := by
  set κ : ℝ → E := fun t => edgeSlab ψ c r (planeLift k (v t))
  have hm : MapsTo v (Icc 0 1) halfPlane := fun t ht => edgeStrip_subset ε (hstrip t ht)
  have hlift : ContDiff ℝ ∞ (planeLift k) := contDiff_euclidean.2 fun i => by
    fin_cases i <;> simp only [planeLift] <;> simp
    exacts [(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff,
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff,
      (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).neg]
  have hκ : ContDiffOn ℝ ∞ κ (Icc 0 1) := (contDiffOn_edgeSlab hψ).comp
    (hlift.comp_contDiffOn hv) fun t ht =>
      show 0 ≤ planeLift k (v t) 0 by simpa [planeLift] using (hstrip t ht).1.1
  have hcomp : ∀ (i : Fin 3) {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → ∀ {d : ℝ},
      HasDerivWithinAt (fun s => κ s i) d (Icc 0 1) t → derivWithin κ (Icc 0 1) t i = d :=
    fun i t ht d h => (uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv _
      ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivWithinAt t
        (hκ.differentiableOn (by simp) t ht).hasDerivWithinAt) h
  have hder : ∀ t ∈ Icc (0 : ℝ) 1,
      derivWithin κ (Icc 0 1) t 0 =
          fderivWithin ℝ (columnFront ψ c r k) halfPlane (v t) (v' t) ∧
        derivWithin κ (Icc 0 1) t 1 = (fderivWithin ℝ (edgeCoord ψ) halfPlane (v t) (v' t)).2 ∧
        (derivWithin κ (Icc 0 1) t 2 = 0 →
          fderivWithin ℝ (edgeLevel top ∘ edgeCoord ψ) halfPlane (v t) (v' t) = 0) := fun t ht => by
    have hF := ((contDiffOn_columnFront hψ c r k).differentiableOn (by simp) _
      (hm ht)).hasFDerivWithinAt.comp_hasDerivWithinAt t (hd t ht) hm
    have hC := ((contDiffOn_edgeCoord hψ).differentiableOn (by simp) _
      (hm ht)).hasFDerivWithinAt.comp_hasDerivWithinAt t (hd t ht) hm
    have hL := ((contDiffOn_edgeLevel hψ top).differentiableOn (by simp) _
      (hm ht)).hasFDerivWithinAt.comp_hasDerivWithinAt t (hd t ht) hm
    have hX := (hasFDerivAt_fst (𝕜 := ℝ)).comp_hasDerivWithinAt t hC
    have hY := (hasFDerivAt_snd (𝕜 := ℝ)).comp_hasDerivWithinAt t hC
    have h2 := hcomp 2 ht (hX.congr (fun s _ => by simp [κ, edgeSlab_planeLift])
      (by simp [κ, edgeSlab_planeLift]))
    refine ⟨hcomp 0 ht (hF.congr (fun s _ => by simp [κ, edgeSlab_planeLift])
        (by simp [κ, edgeSlab_planeLift])),
      hcomp 1 ht (hY.congr (fun s _ => by simp [κ, edgeSlab_planeLift])
        (by simp [κ, edgeSlab_planeLift])), fun hz => ?_⟩
    rw [h2] at hz
    refine (uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv _ hL ?_
    cases top
    · exact (hX.congr_deriv hz).congr (fun s _ => by simp [edgeLevel]) (by simp [edgeLevel])
    · have := (hX.congr_deriv hz).const_sub 1
      rw [neg_zero] at this
      exact this.congr (fun s _ => by simp [edgeLevel]) (by simp [edgeLevel])
  have hdir : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin κ (Icc 0 1) t 2 = 0 →
      0 < (if top then -1 else 1) *
        (derivWithin κ (Icc 0 1) t 0 * derivWithin κ (Icc 0 1) t 1) := fun t ht hz => by
    obtain ⟨e0, e1, e2⟩ := hder t ht
    rw [e0, e1]
    exact (hbox.2 _ (hstrip t ht)).2 _ (hne t ht) (e2 hz)
  refine ⟨hκ, fun s hs t ht he => hinj hs ht (hbox.1 (hstrip s hs) (hstrip t ht) ?_),
    fun t ht hp => ?_, hdir, fun t ht => ?_, fun b hb => ?_, fun t ht => ?_⟩
  · simp only [κ, edgeSlab_planeLift, Prod.mk.injEq] at he ⊢
    simp at he
    obtain ⟨e0, e2⟩ := he
    refine ⟨e0, ?_⟩
    cases top <;> simp [edgeLevel, e2]
  · have e0 : derivWithin κ (Icc 0 1) t 0 = 0 := congrArg Prod.fst hp
    have := hdir t ht (congrArg Prod.snd hp)
    simp [e0] at this
  · simpa [κ, edgeSlab_planeLift] using hlev t ht
  · have hbI : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by fin_cases b <;> simp
    have h := (hder _ hbI).2.2 hb
    have e : v' ((b : ℕ) : ℝ) = v' ((b : ℕ) : ℝ) 0 • Canon.planePoint 1 0 :=
      plane_ext (by simp) (by simp [hend b])
    rw [e, map_smul, smul_eq_mul, mul_eq_zero] at h
    refine hne _ hbI ?_
    rw [e, h.resolve_right (hbox.2 _ (hstrip _ hbI)).1.ne', zero_smul]
  · have h1 := abs_lt.1 (hnear _ (hstrip t ht))
    have h2 := abs_le.1 (hk t ht)
    simp only [κ, edgeSlab_planeLift, columnFront]
    simp
    rw [abs_lt]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left h2.2 hr.le,
      mul_le_mul_of_nonneg_left h2.1 hr.le]

/-- A piece in the column pushed along the first coordinate: the slab band of a tangle made of it
and of framed points off the column is homotopic to that with the piece pushed. -/
theorem exists_homotopic_pushed (hr : 0 < r) {g : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hb : b < 1) (hg : ContDiff ℝ ∞ g) (hgd : ∀ t, 0 < deriv g t)
    (hgid : ∀ t, t ∉ Ioo a b → g t = t) {T : Skein.Tangle (surface false).punctured} {n m : ℕ}
    {e : Fin T.numArcs × Fin 2 ≃ Fin n ⊕ Fin m} (he : IsTangleNumbering T e)
    {K : Set (FramedPoint (surface false).punctured)} {S : Set E}
    (hK : Disjoint (Bundle.TotalSpace.proj '' K) (column (ψ ∘ halfPlanePoint) c r '' halfBox))
    (hT : T.support = K ∪ columnPiece (ψ ∘ halfPlanePoint) c r S)
    (hS : ∀ q ∈ S, 0 ≤ q 0 ∧ |q 1| ≤ 3 / 4 ∧ |q 2| ≤ 3 / 4) :
    ∃ γ W, IsSlabBand e γ W ∧ SlabHomotopic e (tangleSlab T) (γ, W) ∧
      slabFramedPoints γ W = slabFramed '' K ∪ (fun q =>
        (edgeSlab ψ c r (q + (g (q 0) - q 0) • EuclideanSpace.single 0 (1 : ℝ)),
          columnField r)) '' S := by
  obtain ⟨φ, G, hφ, hG, hout, hin⟩ := exists_edgePush (c := c) hψ hr ha hab hb hg hgd hgid
  obtain ⟨γ, W, hband, hom, hpts⟩ := hφ.exists_homotopic_push hG he.isSlabBand
  refine ⟨γ, W, hband, hom, ?_⟩
  rw [hpts, slabFramedPoints_tangleSlab, hT, image_union, image_union, slabFramed_image_edgePiece,
    image_image, image_image]
  refine congrArg₂ (· ∪ ·) (image_congr fun f hf => hout _ ?_) (image_congr fun q hq => ?_)
  · rintro ⟨q, hq, he⟩
    refine disjoint_left.1 hK ⟨f, hf, rfl⟩ ⟨q, hq, ?_⟩
    exact coordAt_injective false (slabPoint_injective he)
  · exact hin q (hS q hq).1 (hS q hq).2.1 (hS q hq).2.2

end Chart

/-- An increasing map of the line that moves only a compact subinterval of `(0, 1)` and brings
the points up to `4 / 5` below `ε`. -/
theorem exists_pushProfile {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : ℝ → ℝ) (a b : ℝ), 0 < a ∧ a < b ∧ b < 1 ∧ ContDiff ℝ ∞ g ∧ (∀ t, 0 < deriv g t) ∧
      (∀ t, t ∉ Ioo a b → g t = t) ∧ ∀ t ≤ (4 / 5 : ℝ), g t < ε := by
  set η := min ε (1 / 2)
  have hη : 0 < η := lt_min hε (by norm_num)
  have hη2 : η ≤ 1 / 2 := min_le_right _ _
  obtain ⟨g, hg, hgd, hgid, hsq⟩ := exists_increasing_squeeze (l := η / 8) (l' := η / 4)
    (m := η / 4) (r' := 4 / 5) (r := 9 / 10) (δ := η / 4) (by linarith) le_rfl (by linarith)
    (by norm_num) (by linarith)
  refine ⟨g, η / 8, 9 / 10, by linarith, by linarith, by norm_num, hg, hgd, hgid, fun t ht => ?_⟩
  have h1 := (abs_lt.1 (hsq (4 / 5) ⟨by linarith, le_rfl⟩)).2
  have h2 := (strictMono_of_deriv_pos hgd).monotone ht
  linarith [min_le_left ε (1 / 2)]

end Canon.QuantumTrace

end
