import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.StarExits
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.StarSquash
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.Collar

/-!
# A cube in a ball with exits at given directions

For finitely many distinct horizontal directions there are coordinates of a star with exits in
them; changed near the exits they give a positive embedding of space which is diagonal with given
scales on boxes about the exits, takes the open cube to the near side of every tangent plane at an
exit, and meets thin lanes along the directions on the boundary of the cube only at the exits.

## Main definitions

* `Canon.Skein.StarCube.IsExitFrame`
* `Canon.Skein.StarCube.IsPortCube`

## Main statements

* `Canon.Skein.StarCube.exists_exitFrame`
* `Canon.Skein.StarCube.IsExitFrame.exists_isPortCube`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace Canon.Skein.StarCube

/-- The horizontal unit vector has norm one. -/
lemma norm_radialVector (θ : ℝ) : ‖radialVector θ‖ = 1 := by
  simp [radialVector, EuclideanSpace.norm_eq, Fin.sum_univ_three]

/-- A multiple of a horizontal unit vector by a nonnegative number has that norm. -/
lemma norm_smul_radialVector {τ : ℝ} (hτ : 0 ≤ τ) (θ : ℝ) : ‖τ • radialVector θ‖ = τ := by
  rw [norm_smul, norm_radialVector, mul_one, Real.norm_of_nonneg hτ]

/-- The norm is at most the sum of the sizes of the coordinates. -/
lemma norm_le_sum_abs (u : Space) : ‖u‖ ≤ |u 0| + |u 1| + |u 2| := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [norm_sq_eq, ← sq_abs (u 0), ← sq_abs (u 1), ← sq_abs (u 2)]
  nlinarith [abs_nonneg (u 0), abs_nonneg (u 1), abs_nonneg (u 2)]

/-- A direction other than finitely many given ones. -/
lemma exists_radialVector_ne {ι : Type*} [Finite ι] (α : ι → ℝ) :
    ∃ θ, ∀ i, radialVector θ ≠ radialVector (α i) := by
  have hle : Icc (0 : ℝ) 1 ⊆ Icc 0 Real.pi :=
    Icc_subset_Icc le_rfl (by linarith [Real.two_le_pi])
  have hinj : InjOn radialVector (Icc (0 : ℝ) 1) := fun a ha b hb hab =>
    Real.injOn_cos (hle ha) (hle hb)
      (by simpa [radialVector] using congrArg (fun p : Space => p 0) hab)
  obtain ⟨-, ⟨θ, -, rfl⟩, hθ⟩ := ((Icc_infinite (zero_lt_one' ℝ)).image hinj).sdiff
    (finite_range fun i => radialVector (α i)) |>.nonempty
  exact ⟨θ, fun i h => hθ ⟨i, h.symm⟩⟩

/-- Radii in different directions share only the origin. -/
lemma radialVector_eq_of_smul_eq {a b θ θ' : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (h : a • radialVector θ = b • radialVector θ') : radialVector θ = radialVector θ' := by
  have hn := congrArg norm h
  rw [norm_smul_radialVector ha.le, norm_smul_radialVector hb] at hn
  subst hn
  exact (smul_right_inj ha.ne').1 h

/-- A point of height zero is as far from a point of the radius below it as its lateral
coordinate. -/
lemma norm_sub_axial_smul {φ : ℝ} {q : Space} (h : q 2 = 0) :
    ‖q - axialCoord φ q • radialVector φ‖ = |lateralCoord φ q| := by
  have e : q - axialCoord φ q • radialVector φ =
      lateralCoord φ q • radialVector (φ + Real.pi / 2) := by
    conv_lhs => arg 1; rw [coord_decomp φ q]
    simp [h]
  rw [e, norm_smul, norm_radialVector, mul_one, Real.norm_eq_abs]

variable {ι : Type*} {α : ι → ℝ} {R r₁ r₂ m θ L : ℝ} {x : ι → ℝ}

/-- Coordinates of a star whose bottom edge passes the sphere at `(x i, -1, 0)` in the directions
`α i`, large enough to take in the inner ball and the lanes of half width `m` inside the sphere. -/
structure IsExitFrame (α : ι → ℝ) (R r₁ m θ L : ℝ) (x : ι → ℝ) : Prop where
  radius_pos : 0 < R
  length_pos : 0 < L
  m_pos : 0 < m
  inner_lt : r₁ < R
  abs_lt : ∀ i, |x i| < 1 / 4
  angle_eq : ∀ i, radialVector (α i) = radialVector (exitAngle θ L (x i))
  preimage : ∀ q ∈ closedBall (0 : Space) R,
    (‖q‖ ≤ r₁ ∨ ∃ i, ∃ τ ∈ Icc (0 : ℝ) R, ‖q - τ • radialVector (α i)‖ ≤ m) →
      ∃ z, starCoord θ R L z = q ∧ |z 0| < 1 ∧ |z 2| < 1 ∧ -1 ≤ z 1 ∧ z 1 < 1

/-- Exit frames exist in every direction off the given ones. -/
theorem exists_exitFrame [Finite ι] (hr₁ : 0 ≤ r₁) (hr₁R : r₁ < R) {θ : ℝ}
    (hθ : ∀ i, radialVector θ ≠ radialVector (α i)) :
    ∃ m L x, IsExitFrame α R r₁ m θ L x := by
  have hR : 0 < R := hr₁.trans_lt hr₁R
  set seg : ι → Set Space := fun i => (fun τ : ℝ => τ • radialVector (α i)) '' Icc 0 R
  have hseg : ∀ i, IsCompact (seg i) := fun i =>
    isCompact_Icc.image (continuous_id.smul continuous_const)
  have hgap : ∀ i, ∀ᶠ m in 𝓝[>] (0 : ℝ), ∀ p ∈ seg i, m < ‖R • radialVector θ - p‖ := fun i => by
    have hne : R • radialVector θ ∉ seg i := by
      rintro ⟨τ, hτ, he⟩
      exact hθ i (radialVector_eq_of_smul_eq hR hτ.1 he.symm)
    obtain ⟨p₀, hp₀, hmin⟩ := (hseg i).exists_isMinOn
      ((nonempty_Icc.2 hR.le).image _) (f := fun p => ‖R • radialVector θ - p‖)
      (by fun_prop)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds
      (norm_pos_iff.2 (sub_ne_zero.2 (show R • radialVector θ ≠ p₀ from
        fun e => hne (by rw [e]; exact hp₀)))))] with m hm p hp
    exact lt_of_lt_of_le hm (hmin hp)
  have hpos : ∀ᶠ m in 𝓝[>] (0 : ℝ), 0 < m := self_mem_nhdsWithin
  obtain ⟨m, hm, hmθ⟩ := (hpos.and (eventually_all.2 hgap)).exists
  set K : Set Space := closedBall 0 R ∩ (closedBall 0 r₁ ∪ ⋃ i, cthickening m (seg i))
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_closedBall.union (isClosed_iUnion_of_finite fun i => isClosed_cthickening))
  have hθK : R • radialVector θ ∉ K := by
    rintro ⟨-, h | h⟩
    · rw [mem_closedBall_zero_iff, norm_smul_radialVector hR.le] at h
      linarith
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      rw [(hseg i).cthickening_eq_biUnion_closedBall hm.le] at hi
      obtain ⟨p, hp, hd⟩ := mem_iUnion₂.1 hi
      rw [mem_closedBall, dist_eq_norm] at hd
      linarith [hmθ i p hp]
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.1
    (eventually_exists_starCoord θ hR hK inter_subset_left hθK)
  set L₁ := max L₀ 1
  -- a multiple of the stretch narrows the cube needed
  set L := 8 * L₁
  have hL₁ : 0 < L₁ := lt_max_of_lt_right one_pos
  have hL : 0 < L := by positivity
  have hcomp : ∀ z : Space, L₁ * z 0 = L * (z 0 / 8) := fun z => by simp only [L]; ring
  have hexit : ∀ i, ∃ x, |x| < 1 / 4 ∧ radialVector (α i) = radialVector (exitAngle θ L x) := by
    intro i
    have hmem : R • radialVector (α i) ∈ K := by
      refine ⟨?_, .inr (mem_iUnion.2 ⟨i, self_subset_cthickening _
        ⟨R, right_mem_Icc.2 hR.le, rfl⟩⟩)⟩
      rw [mem_closedBall_zero_iff, norm_smul_radialVector hR.le]
    obtain ⟨z, hz, h0, -, h1, -⟩ := hL₀ L₁ (le_max_left _ _) _ hmem
    have hz1 : z 1 = -1 := (h1.eq_or_lt.resolve_right fun h =>
      (norm_starCoord_lt θ hR hL₁ h).ne (by rw [hz, norm_smul_radialVector hR.le])).symm
    have hz2 : z 2 = 0 := by
      have := congrArg (fun p : Space => p 2) hz
      simp only [starCoord_two] at this
      simpa [radialVector, hR.ne', hL₁.ne', (denom_stretch_pos L₁ z).ne'] using this
    refine ⟨z 0 / 8, by rw [abs_div]; norm_num; linarith, (smul_right_inj hR.ne').1 ?_⟩
    rw [← hz, starCoord_face θ R L₁ hz1 hz2, exitAngle, hcomp]
  choose x hx hxα using hexit
  refine ⟨m, L, x, hR, hL, hm, hr₁R, hx, hxα, fun q hq h => hL₀ L ?_ q ⟨hq, ?_⟩⟩
  · linarith [le_max_left L₀ 1]
  rcases h with h | ⟨i, τ, hτ, hd⟩
  · exact .inl (mem_closedBall_zero_iff.2 h)
  · exact .inr (mem_iUnion.2 ⟨i, mem_cthickening_of_dist_le q _ m _ ⟨τ, hτ, rfl⟩
      (by rwa [dist_eq_norm])⟩)

/-- A positive embedding of space, diagonal with the scales `c i` in port coordinates on the boxes
of half width `η` about the exits, that takes the open cube to the near side of the tangent planes
at the exits and meets lanes along the directions on the boundary of the cube only at the exits. -/
structure IsPortCube (α : ι → ℝ) (R r₁ r₂ : ℝ) (κ : ι → ℝ) (c : ι → Fin 3 → ℝ)
    (Φ : Space → Space) (x : ι → ℝ) (η : ℝ) : Prop where
  η_pos : 0 < η
  isPositiveEmbedding : IsPositiveEmbedding (standardOrientation 3) Φ
  norm_lt : ∀ z, ‖Φ z‖ < 41 / 40 * R
  abs_add_lt : ∀ i, |x i| + 2 * η < 1 / 2
  apart : ∀ i j, i ≠ j → 2 * η < |x i - x j|
  eq_chart : ∀ i, ∀ u : Space, (∀ j, |u j| ≤ η) →
    Φ (exitPoint (x i) + u) = exitChart R (κ i) (α i) !₂[c i 0 * u 0, c i 1 * u 1, c i 2 * u 2]
  inner_subset : closedBall (0 : Space) r₁ ⊆ Φ '' {z | z ∈ modelBox ∧ -1 + η < z 1}
  axial_lt : ∀ i, ∀ z : Space, (∀ j, |z j| ≤ 1) → -1 < z 1 → axialCoord (α i) (Φ z) < R
  lane : ∀ i, ∀ q : Space, axialCoord (α i) q ∈ Icc 0 r₂ →
    |lateralCoord (α i) q| ≤ 2 * κ i * c i 0 * η → q 2 = 0 →
      (axialCoord (α i) q < R → q ∈ Φ '' modelBox) ∧
      ∀ z : Space, (∀ j, |z j| ≤ 1) → Φ z = q →
        (|z 0| < 1 ∧ |z 2| < 1 ∧ z 1 < 1) ∧
        (z 1 ≤ -1 + η →
          z 2 = 0 ∧ lateralCoord (α i) q = 2 * κ i * c i 0 * (z 0 - x i) ∧ |z 0 - x i| ≤ η)

namespace IsExitFrame

variable (h : IsExitFrame α R r₁ m θ L x)
include h

/-- The exit goes to the sphere in its direction. -/
lemma starCoord_exit (i : ι) :
    starCoord θ R L (exitPoint (x i)) = R • radialVector (α i) := by
  rw [starCoord_exitPoint, h.angle_eq]

/-- Exits in different directions are apart. -/
lemma injective_exit (hα : Injective fun i => radialVector (α i)) : Injective x := fun i j e =>
  hα ((h.angle_eq i).trans
    ((congrArg (fun t => radialVector (exitAngle θ L t)) e).trans (h.angle_eq j).symm))

/-- Small balls about the exits keep off the inner ball, and, but for their own, off the tangent
half spaces at the exits and the lanes. -/
lemma eventually_off [Finite ι] (hα : Injective fun i => radialVector (α i)) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i, ∀ z ∈ closedBall (exitPoint (x i)) ρ,
      r₁ < ‖starCoord θ R L z‖ ∧ ∀ j, j ≠ i → axialCoord (α j) (starCoord θ R L z) < R ∧
        ∀ τ ∈ Icc (0 : ℝ) r₂, ρ < ‖starCoord θ R L z - τ • radialVector (α j)‖ := by
  have hR := h.radius_pos
  refine eventually_all.2 fun i => ?_
  have hf := (contDiff_starCoord θ R L).continuous
  set P := exitPoint (x i)
  have h0 : starCoord θ R L P = R • radialVector (α i) := h.starCoord_exit i
  have hz : ∀ j, j ≠ i → ∃ g > 0, ∀ τ ∈ Icc (0 : ℝ) r₂,
      g ≤ ‖R • radialVector (α i) - τ • radialVector (α j)‖ := fun j hj => by
    rcases lt_or_ge r₂ 0 with h2 | h2
    · exact ⟨1, one_pos, fun τ hτ => absurd hτ.1 (by linarith [hτ.2])⟩
    obtain ⟨τ₀, hτ₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 h2)
      (f := fun τ : ℝ => ‖R • radialVector (α i) - τ • radialVector (α j)‖) (by fun_prop)
    exact ⟨_, norm_pos_iff.2 (sub_ne_zero.2 fun e =>
      hj (hα (radialVector_eq_of_smul_eq hR hτ₀.1 e)).symm), hmin⟩
  choose! g hg hgle using hz
  have hev : ∀ᶠ z in 𝓝 P, r₁ < ‖starCoord θ R L z‖ ∧
      ∀ j, j ≠ i → axialCoord (α j) (starCoord θ R L z) < R ∧
        ‖starCoord θ R L z - R • radialVector (α i)‖ < g j / 2 := by
    refine (hf.norm.continuousAt.eventually_const_lt ?_).and (eventually_all.2 fun j => ?_)
    · show r₁ < ‖starCoord θ R L P‖
      rw [h0, norm_smul_radialVector hR.le]
      exact h.inner_lt
    by_cases hj : j = i
    · exact .of_forall fun z hn => absurd hj hn
    have h1 : axialCoord (α j) (starCoord θ R L P) < R := by
      rw [h0]
      simp [axialCoord_apply, radialVector]
      have hlt : Real.cos (α j) * Real.cos (α i) + Real.sin (α j) * Real.sin (α i) < 1 := by
        by_contra hle
        push Not at hle
        have e1 : (Real.cos (α j) - Real.cos (α i)) ^ 2 +
            (Real.sin (α j) - Real.sin (α i)) ^ 2 ≤ 0 := by
          nlinarith [Real.sin_sq_add_cos_sq (α i), Real.sin_sq_add_cos_sq (α j)]
        refine hj (hα ?_)
        ext k
        fin_cases k <;> simp [radialVector] <;>
          nlinarith [sq_nonneg (Real.cos (α j) - Real.cos (α i)),
            sq_nonneg (Real.sin (α j) - Real.sin (α i))]
      nlinarith
    filter_upwards [((axialCoord (α j)).continuous.comp hf).continuousAt.eventually_lt_const h1,
      (hf.sub (continuous_const (y := R • radialVector (α i)))).norm.continuousAt
        |>.eventually_lt_const
        (show ‖starCoord θ R L P - R • radialVector (α i)‖ < g j / 2 by
          rw [h0, sub_self, norm_zero]; linarith [hg j hj])] with z z1 z2 _
    exact ⟨z1, z2⟩
  obtain ⟨ε, hε, hsub⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hgs : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ j, j ≠ i → ρ < g j / 2 := eventually_all.2 fun j => by
    by_cases hj : j = i
    · exact .of_forall fun ρ hn => absurd hj hn
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos (hg j hj)))] with ρ hρ _
    exact hρ
  filter_upwards [hgs, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε)] with ρ hρ hρε z hz
  obtain ⟨hn, hj⟩ := hsub z (closedBall_subset_ball hρε hz)
  refine ⟨hn, fun j hne => ⟨(hj j hne).1, fun τ hτ => ?_⟩⟩
  have h1 := norm_sub_le_norm_sub_add_norm_sub (R • radialVector (α i)) (starCoord θ R L z)
    (τ • radialVector (α j))
  rw [norm_sub_rev (R • radialVector (α i)) (starCoord θ R L z)] at h1
  linarith [hgle j hne τ hτ, (hj j hne).2, hρ j hne]

/-- Off small balls about the exits the cube meets thin lanes only well inside. -/
lemma exists_margin [Finite ι] {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ i, ∀ z : Space, (∀ j, |z j| ≤ 1) →
      (∀ j, z ∉ ball (exitPoint (x j)) ρ) → ∀ τ ∈ Icc (0 : ℝ) r₂,
      ‖starCoord θ R L z - τ • radialVector (α i)‖ ≤ d →
        |z 0| < 1 ∧ |z 2| < 1 ∧ z 1 < 1 ∧ -1 + d < z 1 := by
  have hR := h.radius_pos
  refine eventually_all.2 fun i => ?_
  set E : Set (Space × ℝ) :=
    ({z : Space | ∀ j, |z j| ≤ 1} ∩ ⋂ j, (ball (exitPoint (x j)) ρ)ᶜ) ×ˢ Icc 0 r₂
  have hEc : IsCompact E := (RibbonTangle.isCompact_closedBox.inter_right
    (isClosed_iInter fun j => isOpen_ball.isClosed_compl)).prod isCompact_Icc
  set gap : Space × ℝ → ℝ := fun p => max ‖starCoord θ R L p.1 - p.2 • radialVector (α i)‖
    (min (p.1 1 + 1) (min (1 - |p.1 0|) (min (1 - |p.1 2|) (1 - p.1 1))))
  have hgap : ∀ p ∈ E, 0 < gap p := fun p hp => by
    obtain ⟨⟨hpC, hpout⟩, hτ⟩ := hp
    rcases eq_or_ne (starCoord θ R L p.1) (p.2 • radialVector (α i)) with he | hne
    swap
    · exact lt_max_of_lt_left (norm_pos_iff.2 (sub_ne_zero.2 hne))
    have hn : ‖starCoord θ R L p.1‖ ≤ R := by
      rcases (neg_le_of_abs_le (hpC 1)).eq_or_lt with h1 | h1
      · exact (norm_starCoord_bottom θ hR.le h1.symm).le
      · exact (norm_starCoord_lt θ hR h.length_pos h1).le
    have hτR : p.2 ≤ R := by rwa [he, norm_smul_radialVector hτ.1] at hn
    obtain ⟨z, hz, h0, h2, h1, h1'⟩ := h.preimage _ (mem_closedBall_zero_iff.2 (he ▸ hn))
      (.inr ⟨i, p.2, ⟨hτ.1, hτR⟩, by rw [sub_self, norm_zero]; exact h.m_pos.le⟩)
    obtain rfl : z = p.1 := injective_starCoord hR.ne' h.length_pos.ne' (hz.trans he.symm)
    have hz1 : -1 < p.1 1 := h1.lt_of_ne fun e => by
      refine mem_iInter.1 hpout i ?_
      have hn := congrArg norm he
      rw [norm_starCoord_bottom θ hR.le e.symm, norm_smul_radialVector hτ.1] at hn
      rw [injective_starCoord hR.ne' h.length_pos.ne'
        (he.trans (by rw [← hn, h.starCoord_exit i]))]
      exact mem_ball_self hρ
    exact lt_max_of_lt_right (lt_min (by linarith) (lt_min (by linarith) (lt_min (by linarith)
      (by linarith))))
  have hgapc : Continuous gap := by
    have := (contDiff_starCoord θ R L).continuous
    simp only [gap]
    fun_prop
  rcases E.eq_empty_or_nonempty with he | hne
  · refine .of_forall fun d z hz hzb τ hτ _ => ?_
    have hmem : (z, τ) ∈ E := ⟨⟨hz, mem_iInter.2 hzb⟩, hτ⟩
    rw [he] at hmem
    exact absurd hmem (notMem_empty _)
  obtain ⟨p₀, hp₀, hmin⟩ := hEc.exists_isMinOn hne hgapc.continuousOn
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (hgap p₀ hp₀)), self_mem_nhdsWithin]
    with d (hd : d < gap p₀) (hd0 : 0 < d) z hz hzb τ hτ hle
  have hg : d < gap (z, τ) := hd.trans_le (hmin (⟨⟨hz, mem_iInter.2 hzb⟩, hτ⟩ : (z, τ) ∈ E))
  simp only [gap, lt_max_iff, not_lt.2 hle, false_or, lt_min_iff] at hg
  obtain ⟨g1, g2, g3, g4⟩ := hg
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The inner ball is the image of part of the cube off a collar and off small balls about the
exits. -/
lemma exists_inner [Finite ι] :
    ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ q ∈ closedBall (0 : Space) r₁, ∃ z, starCoord θ R L z = q ∧
      z ∈ modelBox ∧ -1 + d < z 1 ∧ ∀ i, z ∉ closedBall (exitPoint (x i)) d := by
  have hR := h.radius_pos
  set W : Set Space := starCoord θ R L ⁻¹' closedBall 0 r₁ ∩ {z : Space | ∀ j, |z j| ≤ 1}
  have hWc : IsCompact W := RibbonTangle.isCompact_closedBox.inter_left
    (isClosed_closedBall.preimage (contDiff_starCoord θ R L).continuous)
  have hW : ∀ z ∈ W, -1 < z 1 ∧ ∀ i, z ≠ exitPoint (x i) := fun z hz => by
    have hn : ‖starCoord θ R L z‖ ≤ r₁ := by
      simpa only [mem_preimage, mem_closedBall_zero_iff] using hz.1
    refine ⟨(neg_le_of_abs_le (hz.2 1)).lt_of_ne fun e => ?_, fun i e => ?_⟩
    · rw [norm_starCoord_bottom θ hR.le e.symm] at hn
      linarith [h.inner_lt]
    · rw [e, h.starCoord_exit, norm_smul_radialVector hR.le] at hn
      linarith [h.inner_lt]
  have key : ∀ (φ : Space → ℝ), Continuous φ → (∀ z ∈ W, 0 < φ z) →
      ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ z ∈ W, d < φ z := fun φ hφ hpos => by
    rcases W.eq_empty_or_nonempty with he | hne
    · exact .of_forall fun d z hz => absurd hz (by rw [he]; exact notMem_empty z)
    obtain ⟨z₀, hz₀, hmin⟩ := hWc.exists_isMinOn hne hφ.continuousOn
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (hpos z₀ hz₀))] with d hd z hz
    exact lt_of_lt_of_le hd (hmin hz)
  filter_upwards [key (fun z => z 1 + 1) (by fun_prop) fun z hz => by linarith [(hW z hz).1],
    eventually_all.2 fun i => key (fun z => dist z (exitPoint (x i))) (by fun_prop) fun z hz =>
      dist_pos.2 ((hW z hz).2 i), self_mem_nhdsWithin] with d hd1 hd2 (hd0 : 0 < d) q hq
  obtain ⟨z, hz, h0, h2, h1, h1'⟩ := h.preimage q
    (closedBall_subset_closedBall h.inner_lt.le hq) (.inl (mem_closedBall_zero_iff.1 hq))
  have hzC : ∀ j, |z j| ≤ 1 := fun j => by
    fin_cases j
    exacts [h0.le, abs_le.2 ⟨h1, h1'.le⟩, h2.le]
  have hzW : z ∈ W := mem_inter (by rw [mem_preimage, hz]; exact hq) hzC
  have hlow := hd1 z hzW
  refine ⟨z, hz, fun j => ?_, by linarith, fun i hi => (hd2 i z hzW).not_ge (mem_closedBall.1 hi)⟩
  fin_cases j
  exacts [h0, _root_.abs_lt.2 ⟨(by linarith : (-1 : ℝ) < z 1), h1'⟩, h2]

/-- A frame gives port cubes of all scales. -/
theorem exists_isPortCube [Finite ι] (hα : Injective fun i => radialVector (α i))
    {c : ι → Fin 3 → ℝ} (hc : ∀ i j, 0 < c i j ∧ c i j ≤ 1) :
    ∃ Φ η₀, 0 < η₀ ∧
      ∀ η, 0 < η → η ≤ η₀ →
        IsPortCube α R r₁ r₂ (fun i => exitScale R L (x i)) c Φ x η := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hR := h.radius_pos
  have hL := h.length_pos
  set κ : ι → ℝ := fun i => exitScale R L (x i) with hκdef
  have hκ : ∀ i, 0 < κ i := fun i => exitScale_pos hR hL _
  set f := starCoord θ R L
  set P : ι → Space := fun i => exitPoint (x i)
  have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  have hsep : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j → 4 * r < |x i - x j| :=
    eventually_all.2 fun i => eventually_all.2 fun j => by
      by_cases hij : i = j
      · exact .of_forall fun r hn => absurd hij hn
      have hd : 0 < |x i - x j| :=
        abs_pos.2 (sub_ne_zero.2 fun e => hij (h.injective_exit hα e))
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show 0 < |x i - x j| / 4 by
        linarith))] with r (hr : r < |x i - x j| / 4) _
      linarith
  -- a fixed radius on which the port coordinates are near the identity
  obtain ⟨ρ, hρ, hρsep, hρoff, hρ4, hρmap⟩ := (hpos.and (hsep.and ((h.eventually_off (r₂ := r₂)
    hα).and (((eventually_lt_nhds (show (0 : ℝ) < 1 / 8 by norm_num)).filter_mono
      nhdsWithin_le_nhds).and (eventually_all.2 fun i => eventually_exitMotion hR hL
        (h.angle_eq i) (c := fun _ => 1) (fun _ => ⟨one_pos, le_rfl⟩)
        (show (0 : ℝ) < 1 / 8 by norm_num)))))).exists
  replace hρmap : ∀ i, ∀ u, ‖u‖ ≤ ρ →
      ‖exitMap θ R L (x i) (α i) u - u‖ ≤ 1 / 8 * ‖u‖ := fun i => by
    obtain ⟨K, -, hK, -⟩ := hρmap i
    exact hK
  obtain ⟨d, hd, hdmar, hdin⟩ :=
    (hpos.and ((h.exists_margin (r₂ := r₂) hρ).and h.exists_inner)).exists
  -- the radius of the motions
  obtain ⟨r, hr, hrρ, hrd, hre, hmot⟩ := (hpos.and
    (((eventually_lt_nhds hρ).filter_mono nhdsWithin_le_nhds).and
    (((eventually_lt_nhds hd).filter_mono nhdsWithin_le_nhds).and
    (((eventually_lt_nhds (show 0 < 1 / (1600 * L) by positivity)).filter_mono
      nhdsWithin_le_nhds).and (eventually_all.2 fun i => eventually_exitMotion hR hL (h.angle_eq i)
        (hc i) (show (0 : ℝ) < 1 / 8 by norm_num)))))).exists
  choose K hK hKmap hKspec using hmot
  have hdist : ∀ i j, ∀ z ∈ closedBall (P i) ρ, z ∈ closedBall (P j) ρ → i = j :=
    fun i j z hi hj => by
      by_contra hij
      have h1 : |x i - x j| ≤ dist (P i) (P j) := by
        simpa [dist_eq_norm, P, exitPoint] using
          PiLp.norm_apply_le (p := 2) (exitPoint (x i) - exitPoint (x j)) (0 : Fin 3)
      linarith [hρsep i j hij, mem_closedBall.1 hi, mem_closedBall.1 hj,
        dist_triangle_left (P i) (P j) z]
  obtain ⟨g, hgs, hgb, hgd, hgout, hgin⟩ := exists_glue (P := P) (r := r) Finset.univ
    (fun i _ => (hK i).translate (P i)) fun i _ j _ z hi hj => hdist i j z
      (closedBall_subset_closedBall hrρ.le hi) (closedBall_subset_closedBall hrρ.le hj)
  set e := 1 / (200 * L) with he
  have he0 : 0 < e := by positivity
  have hre8 : 8 * r < e := by
    rw [he]
    rw [show (1 : ℝ) / (1600 * L) = 1 / (200 * L) / 8 by field_simp; ring] at hre
    linarith
  obtain ⟨hqs, hqi, hqd, hqlow, hqid⟩ := squashDepth_spec he0
  set Φ := f ∘ g ∘ squashDepth e
  obtain ⟨hΦpos, hΦlt⟩ := isPositiveEmbedding_comp_squashDepth (θ := θ) (P := P) hR hL he hr
    (by linarith) (by linarith) (fun i => ⟨by
      simpa [P, exitPoint] using (h.abs_lt i).le.trans (by norm_num), by simp [P, exitPoint]⟩)
    hgs hgb.1 hgd fun z hz => hgout z fun i _ => hz i
  have hin : ∀ i, ∀ u ∈ closedBall (0 : Space) ρ,
      |(P i + u) 0| < 1 ∧ |(P i + u) 2| < 1 ∧ (P i + u) 1 < 1 := fun i u hu => by
    have hn := mem_closedBall_zero_iff.1 hu
    have hc' : ∀ j : Fin 3, |u j| ≤ ρ := fun j =>
      (by simpa using PiLp.norm_apply_le (p := 2) u j : |u j| ≤ ‖u‖).trans hn
    have ha := abs_add_le (x i) (u 0)
    have hx := h.abs_lt i
    simp [P, exitPoint]
    exact ⟨by linarith [hc' 0], by linarith [hc' 2], by linarith [(abs_le.1 (hc' 1)).2]⟩
  have hlevel : ∀ i, ∀ u ∈ closedBall (0 : Space) r, |(P i + u) 1| ≤ 1 + e / 4 := fun i u hu => by
    have h1 : |u 1| ≤ r :=
      (by simpa using PiLp.norm_apply_le (p := 2) u (1 : Fin 3) : |u 1| ≤ ‖u‖).trans
        (mem_closedBall_zero_iff.1 hu)
    simp [P, exitPoint]
    exact abs_le.2 ⟨by linarith [(abs_le.1 h1).1], by linarith [(abs_le.1 h1).2]⟩
  have hΦB : ∀ i, ∀ u ∈ closedBall (0 : Space) r, Φ (P i + u) = f (P i + K i u) := fun i u hu => by
    simp only [Φ, comp_apply, hqid _ (hlevel i u hu)]
    rw [hgin i (Finset.mem_univ i) _ (by simpa [dist_eq_norm] using hu), add_sub_cancel_left]
  have hΦC : ∀ z : Space, (∀ j, |z j| ≤ 1) → (∀ i, z ∉ closedBall (P i) r) → Φ z = f z :=
    fun z hz hout => by
      simp only [Φ, comp_apply, hqid z ((hz 1).trans (by linarith))]
      rw [hgout z fun i _ => hout i]
  have hchart : ∀ i, ∀ u, f (P i + u) = exitChart R (κ i) (α i) (exitMap θ R L (x i) (α i) u) :=
    fun i u => (exitChart_exitCoord (hκ i).ne' _).symm
  have hcoord : ∀ i, ∀ u, axialCoord (α i) (f (P i + u)) =
      R - κ i * exitMap θ R L (x i) (α i) u 1 ∧
      lateralCoord (α i) (f (P i + u)) = 2 * κ i * exitMap θ R L (x i) (α i) u 0 ∧
      f (P i + u) 2 = 2 * κ i * exitMap θ R L (x i) (α i) u 2 := fun i u => by
    rw [hchart i u]; exact coord_exitChart _ _ _ _
  -- how small the boxes have to be
  have hlim : ∀ a b : ℝ, 0 < b → ∀ᶠ η in 𝓝[>] (0 : ℝ), a * η < b := fun a b hb =>
    ((continuous_const_mul a).continuousAt.eventually_lt_const (by simpa using hb)).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨η₀, hη₀, hηc, hηd, hηm, hηR⟩ : ∃ η₀, 0 < η₀ ∧ (∀ i j, 24 * η₀ < r * c i j) ∧
      η₀ < d ∧ (∀ i, 2 * κ i * c i 0 * η₀ < min (min m d) ρ) ∧
      ∀ i, 4 * κ i * c i 0 ^ 2 * η₀ < R * c i 1 :=
    (hpos.and ((eventually_all.2 fun i => eventually_all.2 fun j =>
        hlim _ _ (mul_pos hr (hc i j).1)).and
      ((((eventually_lt_nhds hd).filter_mono nhdsWithin_le_nhds)).and
      ((eventually_all.2 fun i => hlim _ _ (lt_min (lt_min h.m_pos hd) hρ)).and
        (eventually_all.2 fun i => hlim _ _ (mul_pos hR (hc i 1).1)))))).exists
  refine ⟨Φ, η₀, hη₀, fun η hη hηle => ?_⟩
  have h24 : ∀ i j, 24 * η < r * c i j := fun i j => by linarith [hηc i j]
  have hηr : ∀ i : ι, 24 * η < r := fun i =>
    (h24 i 0).trans_le (mul_le_of_le_one_right hr.le (hc i 0).2)
  have hbox : ∀ i, ∀ u : Space, (∀ j, |u j| ≤ η) → ‖u‖ ≤ r / 2 := fun i u hu =>
    (norm_le_sum_abs u).trans (by linarith [hu 0, hu 1, hu 2, hηr i])
  -- near an exit what lies near the collar on a lane is in the box
  have hdiag : ∀ i, ∀ u ∈ closedBall (0 : Space) r,
      |exitMap θ R L (x i) (α i) (K i u) 0| ≤ η →
      exitMap θ R L (x i) (α i) (K i u) 2 = 0 →
      (|u 1| ≤ η ∨ (u 1 ≤ 0 ∧ 0 < exitMap θ R L (x i) (α i) (K i u) 1)) →
      ‖u‖ ≤ r / 2 := fun i u hu h0 h2 h1 => by
    obtain ⟨w, hw, hwle⟩ := (hKspec i u hu).2.1
    set v := exitMap θ R L (x i) (α i) (K i u)
    have hd' : ∀ j, |v j - w j| ≤ 1 / 8 * ‖w‖ := fun j =>
      (by simpa using PiLp.norm_apply_le (p := 2) (v - w) j : |v j - w j| ≤ ‖v - w‖).trans hwle
    have hu1 : |w 1| ≤ η + 1 / 8 * ‖w‖ := by
      obtain ⟨g', hg', hg1, hgw⟩ := hw 1
      have hg0 : 0 ≤ g' := (hc i 1).1.le.trans hg'
      rcases h1 with h1 | ⟨h1, hv⟩
      · rw [hgw, abs_mul, abs_of_nonneg hg0]
        linarith [mul_le_of_le_one_left (abs_nonneg (u 1)) hg1, norm_nonneg w]
      · have hw1 : w 1 ≤ 0 := hgw ▸ mul_nonpos_of_nonneg_of_nonpos hg0 h1
        rw [abs_of_nonpos hw1]
        linarith [(abs_le.1 (hd' 1)).2, hη]
    have hw0 : |w 0| ≤ η + 1 / 8 * ‖w‖ := by
      have := abs_sub_le (w 0) (v 0) 0
      rw [sub_zero, sub_zero, abs_sub_comm] at this
      linarith [hd' 0]
    have hw2 : |w 2| ≤ 1 / 8 * ‖w‖ := by
      have := hd' 2
      rwa [h2, zero_sub, abs_neg] at this
    have hn : ‖w‖ ≤ 4 * η := by linarith [norm_le_sum_abs w]
    have hj : ∀ j, |u j| ≤ r / 6 := fun j => by
      obtain ⟨g', hg', -, hgw⟩ := hw j
      have hg0 : 0 < g' := (hc i j).1.trans_le hg'
      have h4 : g' * |u j| ≤ 4 * η := by
        rw [← abs_of_pos hg0, ← abs_mul, ← hgw]
        exact (by simpa using PiLp.norm_apply_le (p := 2) w j : |w j| ≤ ‖w‖).trans hn
      refine le_of_mul_le_mul_left ?_ (hc i j).1
      have := mul_le_mul_of_nonneg_right hg' (abs_nonneg (u j))
      nlinarith [h24 i j]
    exact (norm_le_sum_abs u).trans (by linarith [hj 0, hj 1, hj 2])
  refine
    { η_pos := hη
      isPositiveEmbedding := ?_
      norm_lt := fun z => ?_
      abs_add_lt := fun i => by linarith [h.abs_lt i, hηr i]
      apart := fun i j hij => by linarith [hρsep i j hij, hηr i]
      eq_chart := fun i u hu => ?_
      inner_subset := fun q hq => ?_
      axial_lt := fun i z hz hz1 => ?_
      lane := fun i q hq hql hq2 => ?_ }
  · exact hΦpos
  · exact hΦlt z
  · have hur := hbox i u hu
    have huB : u ∈ closedBall (0 : Space) r := mem_closedBall_zero_iff.2 (by linarith)
    rw [hΦB i u huB, hchart i, (hKspec i u huB).1 hur]
  · obtain ⟨z, hz, hzbox, hlow, hout⟩ := hdin q hq
    refine ⟨z, ⟨hzbox, by linarith⟩, ?_⟩
    rw [hΦC z (fun j => (hzbox j).le) fun i hi => hout i (closedBall_subset_closedBall hrd.le hi)]
    exact hz
  · by_cases hB : ∃ j, z ∈ closedBall (P j) r
    · obtain ⟨j, hj⟩ := hB
      obtain ⟨u, rfl⟩ : ∃ u, z = P j + u := ⟨z - P j, by rw [add_sub_cancel]⟩
      have hu : u ∈ closedBall (0 : Space) r := by simpa [dist_eq_norm] using hj
      rw [hΦB j u hu]
      by_cases hji : i = j
      · subst hji
        rw [(hcoord i _).1]
        have hu1 : 0 < u 1 := by simpa [P, exitPoint] using hz1
        nlinarith [(hKspec i u hu).2.2 hu1, hκ i]
      · refine ((hρoff j _ ?_).2 i hji).1
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
        exact (mem_closedBall_zero_iff.1 (((hK j).mem_iff u).2 hu)).trans hrρ.le
    · push Not at hB
      rw [hΦC z hz hB]
      exact (GraphModel.sq_coord_le _ _).trans_lt (norm_starCoord_lt θ hR hL hz1)
  set τ := axialCoord (α i) q with hτ
  set l := lateralCoord (α i) q with hl
  have hdistq : ‖q - τ • radialVector (α i)‖ = |l| := norm_sub_axial_smul hq2
  have hw : |l| < min (min m d) ρ := by
    refine (hql.trans ?_).trans_lt (hηm i)
    exact mul_le_mul_of_nonneg_left hηle (mul_pos (mul_pos two_pos (hκ i)) (hc i 0).1).le
  simp only [lt_min_iff] at hw
  have hoffj : ∀ j, ∀ z ∈ closedBall (P j) ρ, f z = q → j = i := fun j z hz he => by
    by_contra hji
    have := ((hρoff j z hz).2 i (Ne.symm hji)).2 τ hq
    rw [show starCoord θ R L z = q from he, hdistq] at this
    linarith [hw.2]
  have hl2 : |l / (2 * κ i)| ≤ η := by
    rw [abs_div, abs_of_pos (show 0 < 2 * κ i by linarith [hκ i]),
      div_le_iff₀ (by linarith [hκ i])]
    nlinarith [hql, (hc i 0).2, hκ i, mul_pos (hκ i) hη]
  have hv : ∀ z, f z = q → exitCoord R (κ i) (α i) (f z) =
      !₂[l / (2 * κ i), (R - τ) / κ i, 0] := fun z hz => by
    rw [hz]
    simp [exitCoord, ← hτ, ← hl, hq2]
  refine ⟨fun hτR => ?_, fun z hz he' => ?_⟩
  · by_cases hclose : R - τ ≤ κ i * c i 1 * η
    · set u : Space := !₂[l / (2 * κ i * c i 0), (R - τ) / (κ i * c i 1), 0]
      have h0 : |u 0| ≤ η := by
        have hp : 0 < 2 * κ i * c i 0 := mul_pos (mul_pos two_pos (hκ i)) (hc i 0).1
        simp only [u, Matrix.cons_val_zero]
        rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
        linarith [hql]
      have hp1 : 0 < κ i * c i 1 := mul_pos (hκ i) (hc i 1).1
      have h1 : 0 < u 1 ∧ u 1 ≤ η := by
        simp only [u, Matrix.cons_val_one, Matrix.cons_val_zero]
        exact ⟨div_pos (by linarith) hp1, (div_le_iff₀ hp1).2 (by linarith)⟩
      have hu : ∀ j, |u j| ≤ η := fun j => by
        fin_cases j
        exacts [h0, (abs_of_pos h1.1).trans_le h1.2, by simp [u]; exact hη.le]
      refine ⟨P i + u, fun j => ?_, ?_⟩
      · have hin' := hin i u (mem_closedBall_zero_iff.2 ((hbox i u hu).trans (by linarith)))
        fin_cases j
        · exact hin'.1
        · refine _root_.abs_lt.2 ⟨?_, hin'.2.2⟩
          simp [P, exitPoint]
          exact h1.1
        · exact hin'.2.1
      · have huB : u ∈ closedBall (0 : Space) r :=
          mem_closedBall_zero_iff.2 (by linarith [hbox i u hu])
        rw [hΦB i u huB, hchart i, (hKspec i u huB).1 (hbox i u hu)]
        conv_rhs => rw [← exitChart_exitCoord (R := R) (φ := α i) (hκ i).ne' q]
        congr 1
        have hc0 := (hc i 0).1.ne'
        have hc1 := (hc i 1).1.ne'
        ext j
        fin_cases j <;> simp [u, exitCoord, ← hτ, ← hl, hq2] <;> field_simp
    push Not at hclose
    have hqn : ‖q‖ < R := by
      refine lt_of_pow_lt_pow_left₀ 2 hR.le ?_
      rw [norm_sq_eq_coord (α i) q, ← hτ, ← hl, hq2]
      have hl' : l ^ 2 ≤ (2 * κ i * c i 0 * η) ^ 2 := by
        rw [← sq_abs l]
        exact pow_le_pow_left₀ (abs_nonneg l) hql 2
      have h4 : 4 * κ i * c i 0 ^ 2 * η ≤ R * c i 1 :=
        (mul_le_mul_of_nonneg_left hηle (by
          have := hκ i; positivity)).trans (hηR i).le
      have h5 := mul_le_mul_of_nonneg_left h4 (mul_pos (hκ i) hη).le
      have h6 := mul_lt_mul_of_pos_left hclose hR
      nlinarith [hq.1, hτR]
    obtain ⟨z, hz, h0, h2, h1, h1'⟩ := h.preimage q (mem_closedBall_zero_iff.2 hqn.le)
      (.inr ⟨i, τ, ⟨hq.1, hτR.le⟩, hdistq ▸ hw.1.1.le⟩)
    have hz1 : -1 < z 1 := h1.lt_of_ne fun e => hqn.ne (by
      rw [← hz, norm_starCoord_bottom θ hR.le e.symm])
    by_cases hB : ∃ j, z ∈ closedBall (P j) r
    · obtain ⟨j, hj⟩ := hB
      obtain rfl : j = i := hoffj j z (closedBall_subset_closedBall hrρ.le hj) hz
      obtain ⟨u, hu⟩ := (hK j).bijective.2 (z - P j)
      have huB : u ∈ closedBall (0 : Space) r := ((hK j).mem_iff u).1 (by
        rw [hu]; simpa [dist_eq_norm] using hj)
      have hzu : P j + K j u = z := by rw [hu, add_sub_cancel]
      refine ⟨P j + u, fun l' => ?_, by rw [hΦB j u huB, hzu]; exact hz⟩
      obtain ⟨a0, a2, a1⟩ := hin j u (closedBall_subset_closedBall hrρ.le huB)
      fin_cases l'
      · exact a0
      · refine _root_.abs_lt.2 ⟨?_, a1⟩
        suffices 0 < u 1 by simpa [P, exitPoint] using this
        by_contra hle
        push Not at hle
        have he3 := hv z hz
        rw [← hzu] at he3
        change exitMap θ R L (x j) (α j) (K j u) = _ at he3
        have hv1 : 0 < exitMap θ R L (x j) (α j) (K j u) 1 := by
          rw [he3]; simpa using div_pos (sub_pos.2 hτR) (hκ j)
        have hn2 := hdiag j u huB (by rw [he3]; simpa using hl2) (by rw [he3]; simp)
          (.inr ⟨hle, hv1⟩)
        rw [(hKspec j u huB).1 hn2] at hv1
        simp at hv1
        linarith [mul_nonpos_of_nonneg_of_nonpos (hc j 1).1.le hle]
      · exact a2
    · push Not at hB
      have hzC : ∀ j, |z j| ≤ 1 := fun j => by
        fin_cases j
        exacts [h0.le, abs_le.2 ⟨h1, h1'.le⟩, h2.le]
      refine ⟨z, fun j => ?_, (hΦC z hzC hB).trans hz⟩
      fin_cases j
      exacts [h0, _root_.abs_lt.2 ⟨hz1, h1'⟩, h2]
  -- points of the cube on the lane
  by_cases hB : ∃ j, z ∈ closedBall (P j) r
  · obtain ⟨j, hj⟩ := hB
    obtain ⟨u, rfl⟩ : ∃ u, z = P j + u := ⟨z - P j, by rw [add_sub_cancel]⟩
    have hu : u ∈ closedBall (0 : Space) r := by simpa [dist_eq_norm] using hj
    rw [hΦB j u hu] at he'
    obtain rfl : j = i := hoffj j _ (by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      exact (mem_closedBall_zero_iff.1 (((hK j).mem_iff u).2 hu)).trans hrρ.le) he'
    refine ⟨hin j u (closedBall_subset_closedBall hrρ.le hu), fun hlow => ?_⟩
    have he3 := hv _ he'
    change exitMap θ R L (x j) (α j) (K j u) = _ at he3
    have hu1 : |u 1| ≤ η := by
      have h1 := neg_le_of_abs_le (hz 1)
      simp [P, exitPoint] at h1 hlow
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have hn2 := hdiag j u hu (by rw [he3]; simpa using hl2) (by rw [he3]; simp) (.inl hu1)
    rw [(hKspec j u hu).1 hn2] at he3
    have e0 := congrArg (fun p : Space => p 0) he3
    have e2 := congrArg (fun p : Space => p 2) he3
    simp at e0 e2
    have hu2 : u 2 = 0 := e2.resolve_left (hc j 2).1.ne'
    have hu0 : l = 2 * κ j * c j 0 * u 0 := by
      rw [mul_assoc, e0, mul_div_cancel₀ _ (by linarith [hκ j] : (2 * κ j) ≠ 0)]
    simp [P, exitPoint, hu2, hu0]
    have hp : 0 < 2 * κ j * c j 0 := mul_pos (mul_pos two_pos (hκ j)) (hc j 0).1
    rw [hu0, abs_mul, abs_of_pos hp] at hql
    exact le_of_mul_le_mul_left hql hp
  push Not at hB
  rw [hΦC z hz hB] at he'
  by_cases hBρ : ∃ j, z ∈ ball (P j) ρ
  · obtain ⟨j, hj⟩ := hBρ
    obtain rfl : j = i := hoffj j z (ball_subset_closedBall hj) he'
    obtain ⟨u, rfl⟩ : ∃ u, z = P j + u := ⟨z - P j, by rw [add_sub_cancel]⟩
    have hu : ‖u‖ < ρ := by simpa [dist_eq_norm] using hj
    refine ⟨hin j u (mem_closedBall_zero_iff.2 hu.le), fun hlow => ?_⟩
    exfalso
    have he3 := hv _ he'
    change exitMap θ R L (x j) (α j) u = _ at he3
    have hd' : ∀ k : Fin 3, |exitMap θ R L (x j) (α j) u k - u k| ≤ 1 / 8 * ‖u‖ := fun k =>
      (by simpa using PiLp.norm_apply_le (p := 2) (exitMap θ R L (x j) (α j) u - u) k :
        |exitMap θ R L (x j) (α j) u k - u k| ≤ ‖exitMap θ R L (x j) (α j) u - u‖).trans
        (hρmap j u hu.le)
    have h0' := hd' 0
    have h2' := hd' 2
    rw [he3] at h0' h2'
    simp at h0' h2'
    have hu1 : |u 1| ≤ η := by
      have h1 := neg_le_of_abs_le (hz 1)
      simp [P, exitPoint] at h1 hlow
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have hu0 : |u 0| ≤ η + 1 / 8 * ‖u‖ := by
      have := abs_sub_le (u 0) (l / (2 * κ j)) 0
      rw [sub_zero, sub_zero, abs_sub_comm] at this
      linarith
    have hun : r < ‖u‖ := by
      have := hB j
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left] at this
      exact not_le.1 this
    linarith [norm_le_sum_abs u, hηr j]
  · push Not at hBρ
    obtain ⟨g0, g2, g1, glow⟩ := hdmar i z hz hBρ τ hq
      (by rw [show starCoord θ R L z = q from he', hdistq]; exact hw.1.2.le)
    exact ⟨⟨g0, g2, g1⟩, fun hlow => absurd hlow (by linarith)⟩

end IsExitFrame

namespace IsPortCube

variable {κ : ι → ℝ} {c : ι → Fin 3 → ℝ} {Φ : Space → Space} {η : ℝ}
  (h : IsPortCube α R r₁ r₂ κ c Φ x η)
include h

/-- The closed cube lies on the near side of every tangent plane at an exit. -/
lemma axial_le (i : ι) {z : Space} (hz : z ∈ closedBox) :
    axialCoord (α i) (Φ z) ≤ R := by
  rcases (neg_le_of_abs_le (hz 1)).eq_or_lt with h1 | h1
  swap
  · exact (h.axial_lt i z hz h1).le
  have hΦ := h.isPositiveEmbedding.1.continuous
  have hc : Continuous fun t : ℝ => axialCoord (α i) (Φ (z + t • EuclideanSpace.single 1 1)) := by
    fun_prop
  refine le_of_tendsto ((hc.tendsto' 0 (axialCoord (α i) (Φ z)) (by simp)).mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))) ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one' ℝ))] with t (ht : 0 < t) (ht' : t < 1)
  refine (h.axial_lt i _ (fun j => ?_) ?_).le
  · fin_cases j
    · simpa using hz 0
    · simp [← h1]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · simpa using hz 2
  · simp [← h1]
    linarith

/-- Off a collar the cube stays off the tangent planes by a margin. -/
lemma eventually_margin [Finite ι] {a : ℝ} (ha : 0 < a) :
    ∀ᶠ m in 𝓝[>] (0 : ℝ), ∀ i, ∀ z ∈ closedBox, -1 + a ≤ z 1 →
      axialCoord (α i) (Φ z) + m ≤ R := by
  refine eventually_all.2 fun i => ?_
  set W := closedBox ∩ {z : Space | -1 + a ≤ z 1}
  have hW : IsCompact W :=
    RibbonTangle.isCompact_closedBox.inter_right (isClosed_le continuous_const (by fun_prop))
  rcases W.eq_empty_or_nonempty with he | hne
  · exact .of_forall fun m z hz hz' =>
      absurd (he ▸ (⟨hz, hz'⟩ : z ∈ W) : z ∈ (∅ : Set Space)) (notMem_empty z)
  obtain ⟨z₀, hz₀, hmax⟩ := hW.exists_isMaxOn hne (f := fun z => axialCoord (α i) (Φ z))
    (by have := h.isPositiveEmbedding.1.continuous; fun_prop)
  have hz₀' : -1 + a ≤ z₀ 1 := hz₀.2
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.2
    (h.axial_lt i z₀ hz₀.1 (by linarith))))]
    with m (hm : m < R - axialCoord (α i) (Φ z₀)) z hz hz'
  have := hmax ⟨hz, hz'⟩
  simp only [Set.mem_ofPred_eq] at this
  linarith

/-- The port coordinates of a point in the box about an exit. -/
lemma coord_eq (i : ι) {z : Space} (h0 : |z 0 - x i| ≤ η) (h1 : |z 1 + 1| ≤ η)
    (h2 : |z 2| ≤ η) : axialCoord (α i) (Φ z) = R - κ i * c i 1 * (z 1 + 1) ∧
      lateralCoord (α i) (Φ z) = 2 * κ i * c i 0 * (z 0 - x i) ∧
      Φ z 2 = 2 * κ i * c i 2 * z 2 := by
  have e : exitPoint (x i) + (z - exitPoint (x i)) = z := add_sub_cancel _ _
  rw [← e, h.eq_chart i _ fun j => ?_]
  · obtain ⟨hA, hL, hZ⟩ := coord_exitChart R (κ i) (α i)
      !₂[c i 0 * (z - exitPoint (x i)) 0, c i 1 * (z - exitPoint (x i)) 1,
        c i 2 * (z - exitPoint (x i)) 2]
    rw [hA, hL, hZ, e]
    simp [exitPoint, mul_assoc]
  · fin_cases j <;> simp [exitPoint, h0, h1, h2]

/-- Lanes of half the width are in the closed cube up to the tangent plane and meet the collar of
half the depth strictly inside the boxes. -/
lemma lane_closed (i : ι) (hc : 0 < 2 * κ i * c i 0) {q : Space}
    (hq : axialCoord (α i) q ∈ Icc 0 r₂)
    (hl : |lateralCoord (α i) q| ≤ 2 * κ i * c i 0 * (η / 2)) (hq2 : q 2 = 0) :
    (axialCoord (α i) q ≤ R → q ∈ Φ '' closedBox) ∧
    ∀ z ∈ closedBox, Φ z = q →
      (|z 0| < 1 ∧ |z 2| < 1 ∧ z 1 < 1) ∧
      (z 1 ≤ -1 + η / 2 → |z 0 - x i| < η ∧ |z 1 + 1| < η ∧ |z 2| < η) := by
  have hη := h.η_pos
  obtain ⟨hin, hout⟩ := h.lane i q hq (hl.trans (by nlinarith)) hq2
  refine ⟨fun hR => ?_, fun z hz he => ⟨(hout z hz he).1, fun hlow => ?_⟩⟩
  · rcases hR.lt_or_eq with hR | hR
    · exact image_mono RibbonTangle.modelBox_subset_closedBox (hin hR)
    set a := lateralCoord (α i) q / (2 * κ i * c i 0) with ha
    have hb : |a| ≤ η := by
      rw [ha, abs_div, abs_of_pos hc, div_le_iff₀ hc]
      nlinarith
    set z : Space := !₂[x i + a, -1, 0]
    refine ⟨z, fun j => ?_, ?_⟩
    · fin_cases j <;> simp [z]
      linarith [abs_add_le (x i) a, h.abs_add_lt i]
    · obtain ⟨hA, hL, hZ⟩ := h.coord_eq i (z := z) (by simpa [z] using hb)
        (by simp [z]; exact hη.le) (by simp [z]; exact hη.le)
      have e : ∀ q' : Space, q' = axialCoord (α i) q' • radialVector (α i) +
          lateralCoord (α i) q' • radialVector (α i + Real.pi / 2) + q' 2 • !₂[0, 0, 1] :=
        coord_decomp (α i)
      have e0 : 2 * κ i * c i 0 * a = lateralCoord (α i) q := by
        rw [ha, mul_div_cancel₀ _ hc.ne']
      rw [e (Φ z), e q, hA, hL, hZ, hR, hq2]
      simp [z, e0]
  · obtain ⟨h2, hlat, -⟩ := (hout z hz he).2 (by linarith)
    rw [hlat, abs_mul, abs_of_pos hc] at hl
    have := le_of_mul_le_mul_left hl hc
    exact ⟨by linarith, abs_lt.2 ⟨by linarith [neg_le_of_abs_le (hz 1)], by linarith⟩,
      by simp [h2, hη]⟩

end IsPortCube

end Canon.Skein.StarCube
