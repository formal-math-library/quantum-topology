import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.EdgeArc
import Canon.Other.Proofs.Lemmas.Skein.StatedCharacter.Models

/-!
# The fronts of a cap and of a turnback at a face

Over the model triangle a small arc added at an edge, and the turnback of a boundary triple, can
be pushed to levels as near the face as wished. The slab band of the tangle is then homotopic to
one that has, above such a level, the framed points of the slab band of the other tangle of the
relation, and below one arc with embedded front in place of the ends there.

## Main definitions

* `Canon.QuantumTrace.faceLevel`

## Main results

* `Canon.QuantumTrace.eventually_exists_capFront`
* `Canon.QuantumTrace.eventually_exists_turnFront`
-/

noncomputable section

open Set Filter Function Real
open scoped ContDiff Topology Manifold

namespace Canon.QuantumTrace

open Skein StripModel
open Skein.StatedCharacter (halfAngle capArc turnArc strandArc)

private abbrev E := EuclideanSpace ℝ (Fin 3)
private abbrev P := EuclideanSpace ℝ (Fin 2)

/-- The level of a point of the slab seen from the bottom or from the top. -/
def faceLevel (top : Bool) (x : E) : ℝ := edgeLevel top (x 2, x 1)

variable {ψ : EuclideanHalfSpace 2 → (surface false).punctured} {c r : ℝ} {top : Bool}

/-- The level of a point of a column. -/
lemma faceLevel_edgeSlab (q : E) :
    faceLevel top (edgeSlab ψ c r q) = edgeLevel top (edgeCoord ψ (Skein.planePoint q)) := by
  cases top <;> simp [faceLevel, edgeLevel, edgeSlab_eq]

/-- A point moved along the first coordinate on a falling plane. -/
lemma shift_eq_planeLift {q : E} {k : ℝ} (hq : q 2 = -(k * q 1)) (x : ℝ) :
    q + (x - q 0) • EuclideanSpace.single 0 (1 : ℝ) = planeLift k (Canon.planePoint x (q 1)) := by
  ext i
  fin_cases i <;> simp [planeLift, hq]

/-- The angle of a parameter moves at the constant speed of a half turn. -/
lemma hasDerivAt_halfAngle (u : ℝ) : HasDerivAt halfAngle π u := by
  show HasDerivAt (fun u => π * (u - 1 / 2)) π u
  exact ((hasDerivAt_id u).sub_const _ |>.const_mul π).congr_deriv (mul_one π)

/-- The sine and the cosine at the parameters of the straight parts of a turnback. -/
lemma straight_halfAngle {u : ℝ} (h : u ∈ Icc (5 / 6 : ℝ) 1) :
    1 / 2 < sin (halfAngle u) ∧ cos (halfAngle u) ≤ 1 / 2 := by
  have hπ := pi_pos
  have h1 : π / 3 ≤ halfAngle u := by simp only [halfAngle]; nlinarith [h.1]
  have h2 : halfAngle u ≤ π / 2 := by simp only [halfAngle]; nlinarith [h.2]
  constructor
  · rw [← sin_pi_div_six]
    exact strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, h2⟩ (by linarith)
  · rw [← cos_pi_div_three]
    exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) h1

/-- The angles at the two ends. -/
lemma halfAngle_ends : halfAngle 0 = -(π / 2) ∧ halfAngle 1 = π / 2 := by
  constructor <;> simp only [halfAngle] <;> ring

/-- The parameters are symmetric about the middle. -/
lemma halfAngle_sub (u : ℝ) : halfAngle (1 - u) = -halfAngle u := by
  simp only [halfAngle]; ring

/-- The width of the turnback is full on the straight parts. -/
lemma turnY_straight {u : ℝ} :
    (u ∈ Icc (5 / 6 : ℝ) 1 → turnY (halfAngle u) = 1 / 4) ∧
      (u ∈ Icc (0 : ℝ) (1 / 6) → turnY (halfAngle u) = -(1 / 4)) := by
  refine ⟨fun h => turnWidth_of_ge ?_, fun h => turnWidth_of_le ?_⟩
  · linarith [(straight_halfAngle h).1]
  · have := (straight_halfAngle (u := 1 - u) ⟨by linarith [h.2], by linarith [h.1]⟩).1
    rw [halfAngle_sub, sin_neg] at this
    linarith

/-- The part of a turnback in the middle is short of `4 / 5`. -/
lemma middle_halfAngle {u : ℝ} (h : u ∈ Icc (1 / 6 : ℝ) (5 / 6)) :
    1 - cos (halfAngle u) / 2 ≤ 4 / 5 := by
  have hπ := pi_pos
  have h1 : |halfAngle u| ≤ π / 3 := by
    rw [abs_le]; simp only [halfAngle]; constructor <;> nlinarith [h.1, h.2]
  have := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) h1
  rw [cos_abs, cos_pi_div_three] at this
  linarith

/-- On the straight parts a pushed turnback runs along the strands, once through each point beyond
the bend. -/
lemma exists_straight_param {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hgm : StrictMono g) (hg1 : g 1 = 1)
    {X : ℝ} (hX : X ∈ Ioo (g (4 / 5)) 1) :
    ∃ u ∈ Ioo (5 / 6 : ℝ) 1, g (1 - cos (halfAngle u) / 2) = X := by
  have hc : ContinuousOn (fun u => g (1 - cos (halfAngle u) / 2)) (Icc (5 / 6 : ℝ) 1) := by
    have := hg.continuous
    simp only [halfAngle]
    fun_prop
  refine intermediate_value_Ioo (by norm_num) hc ⟨?_, ?_⟩
  · refine (hgm.monotone ?_).trans_lt hX.1
    exact middle_halfAngle ⟨by norm_num, le_rfl⟩
  · simpa [halfAngle_ends, hg1] using hX.2

/-- On the straight part the distance from the edge increases along a turnback. -/
lemma strictMonoOn_turnDepth {g : ℝ → ℝ} (hgm : StrictMono g) :
    StrictMonoOn (fun u => g (1 - cos (halfAngle u) / 2)) (Icc (1 / 2 : ℝ) 1) :=
  fun s hs t ht hst => hgm (by
    have hπ := pi_pos
    have := strictAntiOn_cos (a := halfAngle s) (b := halfAngle t)
      ⟨by simp only [halfAngle]; nlinarith [hs.1], by simp only [halfAngle]; nlinarith [hs.2]⟩
      ⟨by simp only [halfAngle]; nlinarith [ht.1], by simp only [halfAngle]; nlinarith [ht.2]⟩
      (by simp only [halfAngle]; nlinarith)
    linarith)

section Chart

variable (hψ : IsPositiveHalfPlaneChart (surface false).puncturedOrientation ψ)
include hψ

/-- Off the edge the level is positive. -/
lemma edgeLevel_pos (top : Bool) {v : P} (hv : 0 < v 0) :
    0 < edgeLevel top (edgeCoord ψ v) := by
  obtain ⟨h1, h2⟩ := edgeCoord_fst_mem_Ioo hψ hv
  cases top <;> simp [edgeLevel] <;> linarith

/-- **The front of a small arc at a face.** The slab band of a tangle with a small arc added at an
edge is homotopic to one with the points of the other tangle and one arc as near the face as
wished. -/
theorem eventually_exists_capFront {ε ε' : ℤˣ} {α β : StatedTangle (surface false).punctured}
    (hcol : IsColumn (ψ ∘ halfPlanePoint) halfBox c r β.support)
    (hag : AgreesInColumn (ψ ∘ halfPlanePoint) halfBox c r β.support β.statedEnds capModel
      {(capHighEnd, ε), (capLowEnd, ε')} α)
    {n m : ℕ} {e : Fin α.numArcs × Fin 2 ≃ Fin n ⊕ Fin m} (he : IsTangleNumbering α.toTangle e)
    (h0 : edgeLevel top (edgeCoord ψ 0) = 0) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ γ W κ, IsSlabBand e γ W ∧
      SlabHomotopic e (tangleSlab α.toTangle) (γ, W) ∧
      slabFramedPoints γ W =
        slabFramed '' β.support ∪ (fun t => (κ t, columnField r)) '' Icc (0 : ℝ) 1 ∧
      IsFrontArc top r (c + slabShift (edgeCoord ψ 0)) δ κ ∧
      κ 0 = edgeSlab ψ c r capLowEnd ∧ κ 1 = edgeSlab ψ c r capHighEnd := by
  have hr := hcol.1
  obtain ⟨ε₀, ⟨hbox, hnear⟩, hε₀⟩ := (((exists_frontBox hψ h0 (c := c) (k := 1 / 2)
    (show 0 < r * (1 / 2) by positivity)).and (eventually_slabShift_near hψ h0
      (show 0 < r / 8 by positivity))).and eventually_mem_nhdsWithin).exists
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  obtain ⟨ε₁, ⟨hlow, hε₁⟩, hle⟩ := (((eventually_edgeLevel_lt hψ h0 hδ).and
    eventually_mem_nhdsWithin).and (show ∀ᶠ x in 𝓝[>] (0 : ℝ), x ≤ ε₀ from
      nhdsWithin_le_nhds (eventually_le_nhds hε₀))).exists
  obtain ⟨g, a, b, ha, hab, hb, hg, hgd, hgid, hgle⟩ := exists_pushProfile hε₁
  have hgm := strictMono_of_deriv_pos hgd
  have hg0 : g 0 = 0 := hgid 0 fun h => by linarith [h.1]
  obtain ⟨γ, W, hband, hom, hpts⟩ := exists_homotopic_pushed hψ hr ha hab hb hg hgd hgid he
    (c := c) (S := capModel ∩ halfBox) hcol.2.2.2 hag.1 fun q ⟨⟨h1, h2⟩, h3, _⟩ => by
      have : |q 1| ≤ 1 / 2 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
      refine ⟨h3, by linarith, ?_⟩
      rw [h2, abs_div, abs_neg, abs_two]
      linarith
  set v : ℝ → P := fun t =>
    Canon.planePoint (g (cos (halfAngle t) / 2)) (-(sin (halfAngle t) / 2))
  set v' : ℝ → P := fun t => Canon.planePoint
    (deriv g (cos (halfAngle t) / 2) * (-(sin (halfAngle t) * π) / 2))
    (-(cos (halfAngle t) * π / 2))
  set κ : ℝ → E := fun t => edgeSlab ψ c r (planeLift (1 / 2) (v t))
  have hstrip : ∀ t ∈ Icc (0 : ℝ) 1, v t ∈ edgeStrip ε₁ := fun t ht => by
    have hc0 := cos_nonneg_of_mem_Icc (Skein.StatedCharacter.halfAngle_mem_Icc ht)
    have hc1 := cos_le_one (halfAngle t)
    have hs := abs_le.1 (abs_sin_le_one (halfAngle t))
    refine ⟨⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;> simp [v]
    · exact hg0.symm.trans_le (hgm.monotone (by linarith))
    · exact (hgle _ (by linarith)).le
    all_goals linarith [hs.1, hs.2]
  have hangle : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      sin (halfAngle t) = sin (halfAngle s) → t = s := fun t ht s hs h => by
    have := injOn_sin (Skein.StatedCharacter.halfAngle_mem_Icc ht)
      (Skein.StatedCharacter.halfAngle_mem_Icc hs) h
    simp only [halfAngle] at this
    exact sub_left_inj.1 (mul_left_cancel₀ pi_ne_zero this)
  have hv : ∀ t, HasDerivAt v (v' t) t := fun t => by
    have h1 := ((hg.differentiable (by simp) _).hasDerivAt.comp t
      (((hasDerivAt_cos _).comp t (hasDerivAt_halfAngle t)).div_const 2))
    have h2 := ((((hasDerivAt_sin _).comp t (hasDerivAt_halfAngle t)).div_const 2)).neg
    have h3 := (h1.smul_const (Canon.planePoint 1 0)).add (h2.smul_const (Canon.planePoint 0 1))
    refine (h3.congr_of_eventuallyEq (.of_forall fun s => plane_ext ?_ ?_)).congr_deriv
      (plane_ext ?_ ?_) <;> simp [v, v']
  have hfront : IsFrontArc top r (c + slabShift (edgeCoord ψ 0)) δ κ := by
    refine isFrontArc_of_planeCurve hψ hr (ε := ε₁) (v' := v')
      ⟨hbox.1.mono ?_, fun u hu => hbox.2 u ?_⟩ (fun u hu => hnear u ?_) ?_
      (fun t _ => (hv t).hasDerivWithinAt) hstrip (fun t ht s hs h => hangle t ht s hs ?_)
      (fun t ht h => ?_) (fun b => ?_) (fun t _ => ?_) fun t ht => ⟨?_, hlow _ (hstrip t
        (Ioo_subset_Icc_self ht))⟩
    · exact fun u hu => ⟨⟨hu.1.1, hu.1.2.trans hle⟩, hu.2⟩
    · exact ⟨⟨hu.1.1, hu.1.2.trans hle⟩, hu.2⟩
    · exact ⟨⟨hu.1.1, hu.1.2.trans hle⟩, hu.2⟩
    · exact (contDiff_iff_contDiffAt.2 fun t => contDiffAt_planePoint
        (hg.comp ((Real.contDiff_cos.comp
          (contDiff_const.mul (contDiff_id.sub contDiff_const))).div_const 2)).contDiffAt
        ((Real.contDiff_sin.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).div_const
          2).neg.contDiffAt).contDiffOn
    · have := congrArg (fun w : P => w 1) h
      simp [v] at this
      linarith
    · have h1 := congrArg (fun w : P => w 0) h
      have h2 := congrArg (fun w : P => w 1) h
      simp [v', pi_ne_zero, (hgd _).ne'] at h1 h2
      have := sin_sq_add_cos_sq (halfAngle t)
      rw [h1, h2] at this
      norm_num at this
    · have : cos (halfAngle ((b : ℕ) : ℝ)) = 0 := by
        fin_cases b <;> simp [halfAngle_ends]
      simp [v', this]
    · have := abs_sin_le_one (halfAngle t)
      simp [v, abs_mul, abs_div]
      linarith
    · refine edgeLevel_pos hψ top ?_
      have := cos_pos_of_mem_Ioo (Skein.StatedCharacter.halfAngle_mem_Ioo ht)
      simpa [v] using hg0.symm.trans_lt (hgm (half_pos this))
  refine ⟨γ, W, κ, hband, hom, hpts.trans (congrArg _ ?_), hfront, ?_, ?_⟩
  · rw [Skein.StatedCharacter.capModel_inter_halfBox, image_image]
    have hpt : ∀ u, capArc u + (g (capArc u 0) - capArc u 0) • EuclideanSpace.single 0 (1 : ℝ) =
        planeLift (1 / 2) (v (1 - u)) := fun u => by
      rw [shift_eq_planeLift (k := 1 / 2) (by simp [capArc]; ring)]
      congr 1
      refine plane_ext ?_ ?_ <;> simp [v, capArc, halfAngle_sub]
      ring
    simp only [hpt]
    ext x
    constructor <;> rintro ⟨t, ht, rfl⟩ <;>
      exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simp [κ]⟩
  · simp only [κ, v]
    congr 1
    ext i
    fin_cases i <;> simp [planeLift, halfAngle_ends, capLowEnd, hg0] <;> norm_num
  · simp only [κ, v]
    congr 1
    ext i
    fin_cases i <;> simp [planeLift, halfAngle_ends, capHighEnd, hg0] <;> norm_num

/-- Along a line across the edge short of the far side the level crosses a small value once. -/
lemma exists_crossing {ε₀ μ δ s x₀ : ℝ} (hε₁ : ε₀ ≤ 1) (hs : |s| ≤ 1)
    (hmono : ∀ v ∈ edgeStrip ε₀,
      0 < fderivWithin ℝ (edgeLevel top ∘ edgeCoord ψ) halfPlane v (Canon.planePoint 1 0))
    (hμ : ∀ v : P, ε₀ ≤ v 0 → v 0 ≤ 1 → |v 1| ≤ 1 → μ ≤ edgeLevel top (edgeCoord ψ v))
    (hδ : δ < μ) (hx₀ : x₀ ∈ Icc (0 : ℝ) ε₀)
    (hlow : edgeLevel top (edgeCoord ψ (Canon.planePoint x₀ s)) < δ) :
    ∃ X ∈ Ioo x₀ ε₀, edgeLevel top (edgeCoord ψ (Canon.planePoint X s)) = δ ∧
      ∀ x ∈ Icc (0 : ℝ) 1, (edgeLevel top (edgeCoord ψ (Canon.planePoint x s)) ≤ δ ↔ x ≤ X) ∧
        (δ ≤ edgeLevel top (edgeCoord ψ (Canon.planePoint x s)) ↔ X ≤ x) := by
  set f : ℝ → ℝ := fun x => edgeLevel top (edgeCoord ψ (Canon.planePoint x s))
  have hmaps : MapsTo (fun x => Canon.planePoint x s) (Icc 0 ε₀) halfPlane := fun x hx =>
    show 0 ≤ Canon.planePoint x s 0 by simpa using hx.1
  have hl : ∀ x, HasDerivAt (fun x : ℝ => Canon.planePoint x s) (Canon.planePoint 1 0) x :=
    fun x => by
    have e : (fun x : ℝ => Canon.planePoint x s) =
        fun x => x • Canon.planePoint 1 0 + Canon.planePoint 0 s :=
      funext fun x => plane_ext (by simp) (by simp)
    rw [e]
    simpa using ((hasDerivAt_id x).smul_const (Canon.planePoint 1 0)).add_const
      (Canon.planePoint 0 s)
  have hd : ∀ x ∈ Icc 0 ε₀, HasDerivWithinAt f
      (fderivWithin ℝ (edgeLevel top ∘ edgeCoord ψ) halfPlane (Canon.planePoint x s)
        (Canon.planePoint 1 0)) (Icc 0 ε₀) x := fun x hx => by
    have h := ((contDiffOn_edgeLevel hψ top).differentiableOn (by simp) _
      (hmaps hx)).hasFDerivWithinAt.comp_hasDerivWithinAt x (hl x).hasDerivWithinAt hmaps
    exact h
  have hc : ContinuousOn f (Icc 0 ε₀) := fun x hx => (hd x hx).continuousWithinAt
  have hsm : StrictMonoOn f (Icc 0 ε₀) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 ε₀) hc
      (fun x hx => (hd x (interior_subset hx)).mono interior_subset) fun x hx => hmono _ ?_
    obtain ⟨h1, h2⟩ := interior_subset hx
    exact ⟨⟨by simpa using h1, by simpa using h2⟩, by simpa using hs⟩
  have hfar : ∀ x, ε₀ ≤ x → x ≤ 1 → δ < f x := fun x h1 h2 =>
    hδ.trans_le (hμ _ (by simpa using h1) (by simpa using h2) (by simpa using hs))
  obtain ⟨X, hX, hfX⟩ := intermediate_value_Ioo hx₀.2 (hc.mono (Icc_subset_Icc_left hx₀.1))
    (show δ ∈ Ioo (f x₀) (f ε₀) from ⟨hlow, hfar ε₀ le_rfl hε₁⟩)
  have hXI : X ∈ Icc 0 ε₀ := ⟨hx₀.1.trans hX.1.le, hX.2.le⟩
  refine ⟨X, hX, hfX, fun x hx => ?_⟩
  rcases le_or_gt x ε₀ with h | h
  · have hxI : x ∈ Icc 0 ε₀ := ⟨hx.1, h⟩
    exact ⟨hfX ▸ hsm.le_iff_le hxI hXI, hfX ▸ hsm.le_iff_le hXI hxI⟩
  · have := hfar x h.le hx.2
    have := hX.2
    exact ⟨iff_of_false (by simp only [f] at *; linarith) (by linarith),
      iff_of_true (by simp only [f] at *; linarith) (by linarith)⟩

/-- **The front of a turnback at a face.** The slab band of the tangle with a turnback is
homotopic to one that agrees away from the face with that of the tangle with two strands and has
near the face one arc in their place. -/
theorem eventually_exists_turnFront {α β : StatedTangle (surface false).punctured}
    {K : Set (FramedPoint (surface false).punctured)}
    {Ends Ends' : Set (((surface false).punctured × ℝ) × ℤˣ)} {Mα : Set (E × ℤˣ)}
    {Mβ : Set (E × ℤˣ)}
    (hcol : IsColumn (ψ ∘ halfPlanePoint) halfBox c r K)
    (hag : AgreesInColumn (ψ ∘ halfPlanePoint) halfBox c r K Ends strandsModel Mα α)
    (hagβ : AgreesInColumn (ψ ∘ halfPlanePoint) halfBox c r K Ends' turnbackModel Mβ β)
    {n m : ℕ} {e : Fin β.numArcs × Fin 2 ≃ Fin n ⊕ Fin m} (he : IsTangleNumbering β.toTangle e)
    (h0 : edgeLevel top (edgeCoord ψ 0) = 0) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ γ W κ, IsSlabBand e γ W ∧
      SlabHomotopic e (tangleSlab β.toTangle) (γ, W) ∧
      slabFramedPoints γ W ∩ {x | δ ≤ faceLevel top x.1} =
        slabFramed '' α.support ∩ {x | δ ≤ faceLevel top x.1} ∧
      slabFramedPoints γ W ∩ {x | faceLevel top x.1 ≤ δ} =
        slabFramed '' K ∩ {x | faceLevel top x.1 ≤ δ} ∪
          (fun t => (κ t, columnField r)) '' Icc (0 : ℝ) 1 ∧
      IsFrontArc top r (c + slabShift (edgeCoord ψ 0)) δ κ ∧
      (∀ b : Fin 2, (κ ((b : ℕ) : ℝ), columnField r) ∈ slabFramed '' α.support ∧
        faceLevel top (κ ((b : ℕ) : ℝ)) = δ) ∧
      |2 * κ 0 0 - (c + slabShift (edgeCoord ψ 0) - r / 4)| < r / 8 ∧
      |2 * κ 1 0 - (c + slabShift (edgeCoord ψ 0) + r / 4)| < r / 8 := by
  have hr := hcol.1
  obtain ⟨ε₀, ⟨hbox, hnear⟩, hε₀1, hε₀⟩ := (((exists_frontBox hψ h0 (c := c) (k := 1)
    (show 0 < r * 1 by positivity)).and (eventually_slabShift_near hψ h0
      (show 0 < r / 8 by positivity))).and ((show ∀ᶠ x in 𝓝[>] (0 : ℝ), x ≤ 1 from
        nhdsWithin_le_nhds (eventually_le_nhds one_pos)).and eventually_mem_nhdsWithin)).exists
  obtain ⟨μ, hμ0, hμ⟩ := exists_pos_le_edgeLevel hψ (top := top) hε₀
  filter_upwards [Ioo_mem_nhdsGT hμ0] with δ hδ
  obtain ⟨ε₁, ⟨hlow, hε₁⟩, hle⟩ := (((eventually_edgeLevel_lt hψ h0 hδ.1).and
    eventually_mem_nhdsWithin).and (show ∀ᶠ x in 𝓝[>] (0 : ℝ), x ≤ ε₀ from
      nhdsWithin_le_nhds (eventually_le_nhds hε₀))).exists
  obtain ⟨g, a, b, ha, hab, hb, hg, hgd, hgid, hgle⟩ := exists_pushProfile hε₁
  have hgm := strictMono_of_deriv_pos hgd
  have hg0 : g 0 = 0 := hgid 0 fun h => by linarith [h.1]
  have hg1 : g 1 = 1 := hgid 1 fun h => by linarith [h.2]
  obtain ⟨γ, W, hband, hom, hpts⟩ := exists_homotopic_pushed hψ hr ha hab hb hg hgd hgid he
    (c := c) (S := turnbackModel ∩ halfBox) hcol.2.2.2 hagβ.1 fun q ⟨⟨θ, _, h1, h2⟩, h3, _⟩ => by
      have : |q 1| ≤ 1 / 4 := h1 ▸ abs_turnWidth_le _
      exact ⟨h3, by linarith, by rw [h2, abs_neg]; linarith⟩
  set h45 := g (4 / 5)
  have h45m : h45 ∈ Icc (0 : ℝ) ε₀ :=
    ⟨hg0.symm.trans_le (hgm.monotone (by norm_num)), (hgle _ le_rfl).le.trans hle⟩
  have hmono := fun v hv => (hbox.2 v hv).1
  have hx45 : ∀ s : ℝ, |s| ≤ 1 →
      edgeLevel top (edgeCoord ψ (Canon.planePoint h45 s)) < δ := fun s hs =>
    hlow _ ⟨⟨by simpa using h45m.1, by simpa using (hgle _ le_rfl).le⟩, by simpa using hs⟩
  obtain ⟨X, hX, hXδ, hXiff⟩ := exists_crossing hψ hε₀1 (s := 1 / 4) (by norm_num) hmono hμ
    hδ.2 h45m (hx45 _ (by norm_num))
  obtain ⟨Y, hY, hYδ, hYiff⟩ := exists_crossing hψ hε₀1 (s := -(1 / 4)) (by norm_num) hmono hμ
    hδ.2 h45m (hx45 _ (by norm_num))
  obtain ⟨u₁, hu₁, hgu₁⟩ := exists_straight_param hg hgm hg1 ⟨hX.1, hX.2.trans_le hε₀1⟩
  obtain ⟨u₂, hu₂, hgu₂⟩ := exists_straight_param hg hgm hg1 ⟨hY.1, hY.2.trans_le hε₀1⟩
  -- the point of the pushed turnback at a parameter
  set p : ℝ → P := fun u =>
    Canon.planePoint (g (1 - cos (halfAngle u) / 2)) (turnY (halfAngle u)) with hp
  have hp_high : ∀ u ∈ Icc (5 / 6 : ℝ) 1,
      p u = Canon.planePoint (g (1 - cos (halfAngle u) / 2)) (1 / 4) := fun u hu => by
    rw [hp]; simp only [turnY_straight.1 hu]
  have hp_low : ∀ u ∈ Icc (0 : ℝ) (1 / 6),
      p u = Canon.planePoint (g (1 - cos (halfAngle (1 - u)) / 2)) (-(1 / 4)) := fun u hu => by
    rw [hp]; simp only [turnY_straight.2 hu, halfAngle_sub, cos_neg]
  have hdepth : ∀ u : ℝ, g (1 - cos (halfAngle u) / 2) ∈ Icc (0 : ℝ) 1 → p u ∈ edgeStrip 1 :=
    fun u hu => by
      refine ⟨by simpa [hp] using hu, ?_⟩
      simpa [hp, turnY] using (abs_turnWidth_le (2 * sin (halfAngle u))).trans (by norm_num)
  have hdmem : ∀ u ∈ Icc (0 : ℝ) 1, g (1 - cos (halfAngle u) / 2) ∈ Icc (0 : ℝ) 1 := fun u hu => by
    have h1 := cos_nonneg_of_mem_Icc (Skein.StatedCharacter.halfAngle_mem_Icc hu)
    have h2 := cos_le_one (halfAngle u)
    exact ⟨hg0.symm.trans_le (hgm.monotone (by linarith)),
      (hgm.monotone (by linarith)).trans_eq hg1⟩
  have hlev : ∀ u ∈ Icc (0 : ℝ) 1,
      (edgeLevel top (edgeCoord ψ (p u)) ≤ δ ↔ u ∈ Icc (1 - u₂) u₁) ∧
      (δ ≤ edgeLevel top (edgeCoord ψ (p u)) ↔ u ≤ 1 - u₂ ∨ u₁ ≤ u) := fun u hu => by
    have hsm := strictMonoOn_turnDepth hgm
    have h6 : ∀ {x : ℝ}, x ∈ Icc (5 / 6 : ℝ) 1 → x ∈ Icc (1 / 2 : ℝ) 1 := fun hx =>
      ⟨by linarith [hx.1], hx.2⟩
    rcases le_or_gt (5 / 6 : ℝ) u with h | h
    · have hI : u ∈ Icc (5 / 6 : ℝ) 1 := ⟨h, hu.2⟩
      rw [hp_high u hI, (hXiff _ (hdmem u hu)).1, (hXiff _ (hdmem u hu)).2, ← hgu₁,
        hsm.le_iff_le (h6 hI) (h6 (Ioo_subset_Icc_self hu₁)),
        hsm.le_iff_le (h6 (Ioo_subset_Icc_self hu₁)) (h6 hI)]
      refine ⟨⟨fun h' => ⟨by linarith [hu₂.1], h'⟩, And.right⟩, ⟨.inr, fun h' => ?_⟩⟩
      exact h'.resolve_left fun h'' => by linarith [hu₂.1]
    rcases le_or_gt u (1 / 6 : ℝ) with h' | h'
    · have hI : 1 - u ∈ Icc (5 / 6 : ℝ) 1 := ⟨by linarith, by linarith [hu.1]⟩
      have hd := hdmem (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
      rw [hp_low u ⟨hu.1, h'⟩, (hYiff _ hd).1, (hYiff _ hd).2, ← hgu₂,
        hsm.le_iff_le (h6 hI) (h6 (Ioo_subset_Icc_self hu₂)),
        hsm.le_iff_le (h6 (Ioo_subset_Icc_self hu₂)) (h6 hI)]
      refine ⟨⟨fun h'' => ⟨by linarith, by linarith [hu₁.1]⟩, fun h'' => by linarith [h''.1]⟩,
        ⟨fun h'' => .inl (by linarith), fun h'' => ?_⟩⟩
      rcases h'' with h'' | h'' <;> linarith [hu₁.1]
    · have hlt : edgeLevel top (edgeCoord ψ (p u)) < δ := hlow _ ⟨⟨(hdepth u (hdmem u hu)).1.1,
        by simpa [hp] using (hgle _ (middle_halfAngle ⟨h'.le, h.le⟩)).le⟩,
        (hdepth u (hdmem u hu)).2⟩
      refine ⟨iff_of_true hlt.le ⟨by linarith [hu₂.1], by linarith [hu₁.1]⟩, iff_of_false
        hlt.not_ge fun h'' => ?_⟩
      rcases h'' with h'' | h'' <;> linarith [hu₁.1, hu₂.1]
  -- the arc
  set u : ℝ → ℝ := fun t => u₁ + t * (1 - u₂ - u₁)
  have humem : ∀ t ∈ Icc (0 : ℝ) 1, u t ∈ Icc (1 - u₂) u₁ := fun t ht =>
    ⟨by nlinarith [ht.1, ht.2, hu₁.1, hu₂.1], by nlinarith [ht.1, ht.2, hu₁.1, hu₂.1]⟩
  have hu01 : ∀ t ∈ Icc (0 : ℝ) 1, u t ∈ Ioo (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [(humem t ht).1, hu₂.2], by linarith [(humem t ht).2, hu₁.2]⟩
  set κ : ℝ → E := fun t => edgeSlab ψ c r (planeLift 1 (p (u t)))
  have hstrip : ∀ t ∈ Icc (0 : ℝ) 1, p (u t) ∈ edgeStrip ε₀ := fun t ht => by
    have hI := Ioo_subset_Icc_self (hu01 t ht)
    have hs := hdepth _ (hdmem _ hI)
    refine ⟨⟨hs.1.1, ?_⟩, hs.2⟩
    by_contra hne
    push Not at hne
    have := hμ _ hne.le hs.1.2 hs.2
    linarith [((hlev _ hI).1).2 (humem t ht), hδ.2]
  set f₀ : ℝ → ℝ := fun w => g (1 - cos (halfAngle w) / 2)
  set f₁ : ℝ → ℝ := fun w => turnY (halfAngle w)
  have hha : ContDiff ℝ ∞ halfAngle := contDiff_const.mul (contDiff_id.sub contDiff_const)
  have hf₀ : ∀ w, HasDerivAt f₀
      (deriv g (1 - cos (halfAngle w) / 2) * (sin (halfAngle w) * π / 2)) w := fun w =>
    ((hg.differentiable (by simp) _).hasDerivAt.comp w
      ((((hasDerivAt_cos _).comp w (hasDerivAt_halfAngle w)).div_const 2).const_sub 1)).congr_deriv
      (by simp only [comp_apply]; ring)
  have hf₁c : ContDiff ℝ ∞ f₁ := contDiff_turnY.comp hha
  have hpd : ∀ w, HasDerivAt p (Canon.planePoint
      (deriv g (1 - cos (halfAngle w) / 2) * (sin (halfAngle w) * π / 2)) (deriv f₁ w)) w :=
    fun w => by
      have h3 := ((hf₀ w).smul_const (Canon.planePoint 1 0)).add
        ((hf₁c.differentiable (by simp) w).hasDerivAt.smul_const (Canon.planePoint 0 1))
      refine (h3.congr_of_eventuallyEq (.of_forall fun s => plane_ext ?_ ?_)).congr_deriv
        (plane_ext ?_ ?_) <;> simp [hp, f₀, f₁]
  set D : ℝ := 1 - u₂ - u₁
  have hD : D ≠ 0 := by linarith [hu₁.1, hu₂.1]
  have hv : ∀ t, HasDerivAt (fun t => p (u t)) (D • Canon.planePoint
      (deriv g (1 - cos (halfAngle (u t)) / 2) * (sin (halfAngle (u t)) * π / 2))
      (deriv f₁ (u t))) t := fun t =>
    (hpd (u t)).scomp t (by simpa [u, D] using ((hasDerivAt_id t).mul_const D).const_add u₁)
  have hflat : ∀ w ∈ Ioo (0 : ℝ) (1 / 6) ∪ Ioo (5 / 6 : ℝ) 1, deriv f₁ w = 0 := by
    rintro w (hw | hw)
    · refine (EventuallyEq.deriv_eq (f := fun _ => -(1 / 4 : ℝ)) ?_).trans (deriv_const _ _)
      filter_upwards [isOpen_Ioo.mem_nhds hw] with z hz
      exact turnY_straight.2 (Ioo_subset_Icc_self hz)
    · refine (EventuallyEq.deriv_eq (f := fun _ => (1 / 4 : ℝ)) ?_).trans (deriv_const _ _)
      filter_upwards [isOpen_Ioo.mem_nhds hw] with z hz
      exact turnY_straight.1 (Ioo_subset_Icc_self hz)
  have hfront : IsFrontArc top r (c + slabShift (edgeCoord ψ 0)) δ κ := by
    refine isFrontArc_of_planeCurve hψ hr hbox hnear (ε := ε₀) ?_
      (fun t _ => (hv t).hasDerivWithinAt) hstrip (fun s hs t ht h => ?_) (fun t ht h => ?_)
      (fun i => ?_) (fun t _ => ?_) fun t ht => ⟨?_, ?_⟩
    · exact ((contDiff_iff_contDiffAt.2 fun w => contDiffAt_planePoint
        (hg.comp (contDiff_const.sub ((Real.contDiff_cos.comp hha).div_const 2))).contDiffAt
        hf₁c.contDiffAt).comp (contDiff_const.add (contDiff_id.mul contDiff_const))).contDiffOn
    · have h0 := congrArg (fun w : P => w 0) h
      have h1 := congrArg (fun w : P => w 1) h
      simp [hp] at h0 h1
      have := Skein.StatedCharacter.injOn_turnArc (Ioo_subset_Icc_self (hu01 s hs))
        (Ioo_subset_Icc_self (hu01 t ht)) (by
          ext i
          fin_cases i <;> simp [turnArc, hgm.injective h0, h1])
      simp only [u] at this
      exact mul_right_cancel₀ hD (add_left_cancel this)
    · have h0 := congrArg (fun w : P => w 0) h
      have h1 := congrArg (fun w : P => w 1) h
      simp [hD, pi_ne_zero, (hgd _).ne'] at h0 h1
      have hy := (hasDerivAt_turnY h0).comp (u t) (hasDerivAt_halfAngle (u t))
      rw [show deriv f₁ (u t) = _ from hy.deriv] at h1
      rcases mul_eq_zero.1 h1 with h2 | h2
      · have := sin_sq_add_cos_sq (halfAngle (u t))
        rw [h0, h2] at this
        norm_num at this
      · exact pi_ne_zero h2
    · have : deriv f₁ (u ((i : ℕ) : ℝ)) = 0 := by
        refine hflat _ ?_
        fin_cases i <;> simp [u]
        · exact .inr hu₁
        · exact .inl ⟨by linarith [hu₂.2], by linarith [hu₂.1]⟩
      simp [this]
    · simpa [hp, turnY] using abs_turnWidth_le (2 * sin (halfAngle (u t)))
    · refine edgeLevel_pos hψ top ?_
      have h1 := cos_le_one (halfAngle (u t))
      simpa [hp] using hg0.symm.trans_lt (hgm (show (0 : ℝ) < 1 - cos (halfAngle (u t)) / 2 by
        linarith))
    · have hI := Ioo_subset_Icc_self (hu01 t (Ioo_subset_Icc_self ht))
      have hut : 1 - u₂ < u t ∧ u t < u₁ :=
        ⟨by nlinarith [ht.2, hu₁.1, hu₂.1], by nlinarith [ht.1, hu₁.1, hu₂.1]⟩
      refine lt_of_not_ge fun h => ?_
      rcases ((hlev _ hI).2).1 h with h | h <;> linarith
  -- the pieces of the two bands
  have hpush : (fun q : E =>
      (edgeSlab ψ c r (q + (g (q 0) - q 0) • EuclideanSpace.single 0 (1 : ℝ)),
      columnField r)) '' (turnbackModel ∩ halfBox) =
      (fun w => (edgeSlab ψ c r (planeLift 1 (p w)), columnField r)) '' Ioo 0 1 := by
    rw [Skein.StatedCharacter.turnbackModel_inter_halfBox, image_image]
    refine image_congr fun w _ => ?_
    rw [shift_eq_planeLift (k := 1) (by simp [turnArc])]
    simp [hp, turnArc]
  have hstrands : slabFramed '' α.support = slabFramed '' K ∪
      ((fun x => (edgeSlab ψ c r (planeLift 1 (Canon.planePoint x (1 / 4))), columnField r)) ''
          Ico 0 1 ∪
        (fun x => (edgeSlab ψ c r (planeLift 1 (Canon.planePoint x (-(1 / 4)))), columnField r)) ''
          Ico 0 1) := by
    rw [hag.1, image_union, slabFramed_image_edgePiece,
      Skein.StatedCharacter.strandsModel_inter_halfBox, image_union, image_image, image_image,
      union_comm ((fun x => (edgeSlab ψ c r _, columnField r)) '' _)]
    refine congrArg₂ (· ∪ ·) rfl (congrArg₂ (· ∪ ·) ?_ ?_) <;>
      refine image_congr fun x _ => Prod.ext (congrArg (edgeSlab ψ c r) ?_) rfl <;>
      ext i <;> fin_cases i <;> simp [strandArc, planeLift] <;> norm_num
  have hlevp : ∀ v : P, faceLevel top (edgeSlab ψ c r (planeLift 1 v)) =
      edgeLevel top (edgeCoord ψ v) := fun v => by
    rw [faceLevel_edgeSlab, planePoint_planeLift]
  refine ⟨γ, W, κ, hband, hom, ?_, ?_, hfront, fun i => ?_, ?_, ?_⟩
  · rw [hpts, hpush, hstrands, union_inter_distrib_right, union_inter_distrib_right]
    refine congrArg₂ (· ∪ ·) rfl (Subset.antisymm ?_ ?_)
    · rintro _ ⟨⟨w, hw, rfl⟩, hl⟩
      refine ⟨?_, hl⟩
      have hI := Ioo_subset_Icc_self hw
      rw [mem_ofPred_eq, hlevp, (hlev w hI).2] at hl
      rcases hl with hl | hl
      · refine .inr ⟨_, ⟨(hdmem (1 - w) ⟨by linarith [hw.2], by linarith [hw.1]⟩).1, ?_⟩, by
          simp only [hp_low w ⟨hI.1, by linarith [hu₂.1]⟩]⟩
        have hc := cos_pos_of_mem_Ioo (Skein.StatedCharacter.halfAngle_mem_Ioo
          (u := 1 - w) ⟨by linarith [hw.2], by linarith [hw.1]⟩)
        exact (hgm (by linarith)).trans_eq hg1
      · refine .inl ⟨_, ⟨(hdmem w hI).1, ?_⟩, by
          simp only [hp_high w ⟨by linarith [hu₁.1], hI.2⟩]⟩
        have hc := cos_pos_of_mem_Ioo (Skein.StatedCharacter.halfAngle_mem_Ioo hw)
        exact (hgm (by linarith)).trans_eq hg1
    · rintro _ ⟨⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩, hl⟩ <;> rw [mem_ofPred_eq, hlevp] at hl
      · have hX' := (hXiff x (Ico_subset_Icc_self hx)).2.1 hl
        obtain ⟨w, hw, hgw⟩ := exists_straight_param hg hgm hg1
          ⟨hX.1.trans_le hX', hx.2⟩
        have e : p w = Canon.planePoint x (1 / 4) := by rw [hp_high w (Ioo_subset_Icc_self hw), hgw]
        exact ⟨⟨w, ⟨by linarith [hw.1], hw.2⟩, by simp only [e]⟩,
          by rw [mem_ofPred_eq, hlevp]; exact hl⟩
      · have hX' := (hYiff x (Ico_subset_Icc_self hx)).2.1 hl
        obtain ⟨w, hw, hgw⟩ := exists_straight_param hg hgm hg1
          ⟨hY.1.trans_le hX', hx.2⟩
        have e : p (1 - w) = Canon.planePoint x (-(1 / 4)) := by
          rw [hp_low (1 - w) ⟨by linarith [hw.2], by linarith [hw.1]⟩, sub_sub_cancel, hgw]
        exact ⟨⟨1 - w, ⟨by linarith [hw.2], by linarith [hw.1]⟩, by simp only [e]⟩,
          by rw [mem_ofPred_eq, hlevp]; exact hl⟩
  · rw [hpts, hpush, union_inter_distrib_right]
    refine congrArg₂ (· ∪ ·) rfl (Subset.antisymm ?_ ?_)
    · rintro _ ⟨⟨w, hw, rfl⟩, hl⟩
      rw [mem_ofPred_eq, hlevp, (hlev w (Ioo_subset_Icc_self hw)).1] at hl
      refine ⟨(w - u₁) / D, ?_, by
        simp only [κ, u, show u₁ + (w - u₁) / D * (1 - u₂ - u₁) = w from by
          rw [show (1 - u₂ - u₁) = D from rfl, div_mul_cancel₀ _ hD]; ring]⟩
      have hDn : D < 0 := by simp only [D]; linarith [hu₁.1, hu₂.1]
      refine ⟨div_nonneg_of_nonpos (by linarith [hl.2]) hDn.le, ?_⟩
      rw [div_le_one_of_neg hDn]
      simp only [D]
      linarith [hl.1]
    · rintro _ ⟨t, ht, rfl⟩
      refine ⟨⟨u t, hu01 t ht, rfl⟩, ?_⟩
      rw [mem_ofPred_eq, hlevp, (hlev _ (Ioo_subset_Icc_self (hu01 t ht))).1]
      exact humem t ht
  · rw [hstrands]
    fin_cases i <;> simp only [κ, u,
      Nat.cast_zero, Nat.cast_one, zero_mul, add_zero, one_mul, add_sub_cancel, hlevp]
    · rw [hp_high u₁ (Ioo_subset_Icc_self hu₁), hgu₁]
      exact ⟨.inr (.inl ⟨X, ⟨h45m.1.trans hX.1.le, hX.2.trans_le hε₀1⟩, rfl⟩), hXδ⟩
    · rw [hp_low (1 - u₂) ⟨by linarith [hu₂.2], by linarith [hu₂.1]⟩, sub_sub_cancel, hgu₂]
      exact ⟨.inr (.inr ⟨Y, ⟨h45m.1.trans hY.1.le, hY.2.trans_le hε₀1⟩, rfl⟩), hYδ⟩
  · have h := hnear _ (hstrip 0 (left_mem_Icc.2 zero_le_one))
    simp only [κ, u, edgeSlab_planeLift, columnFront, zero_mul, add_zero] at h ⊢
    rw [hp_high u₁ (Ioo_subset_Icc_self hu₁)] at h ⊢
    refine lt_of_eq_of_lt (congrArg abs ?_) h
    simp
    ring
  · have h := hnear _ (hstrip 1 (right_mem_Icc.2 zero_le_one))
    simp only [κ, u, edgeSlab_planeLift, columnFront, one_mul, add_sub_cancel] at h ⊢
    rw [hp_low (1 - u₂) ⟨by linarith [hu₂.2], by linarith [hu₂.1]⟩] at h ⊢
    refine lt_of_eq_of_lt (congrArg abs ?_) h
    simp
    ring

end Chart

end Canon.QuantumTrace

end
