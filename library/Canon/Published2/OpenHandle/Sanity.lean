import Canon.Lemmas.Links2.OpenHandle.Alexander
import Canon.Lemmas.Links2.OpenHandle.Line
import Canon.Lemmas.Links2.OpenHandle.Problem
import Canon.Lemmas.Links2.OpenHandle.Squeeze
import Canon.Lemmas.Manifold.DiffeomorphComp
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Published2.OpenHandle
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Tests of handles that can be straightened
-/

namespace Published2.OpenHandle.Sanity

open Metric Set Filter Topology
open scoped Manifold ContDiff

section Core

variable (k n : ℕ)

/-- The core of the open handle meets the closed handle `Dᵏ × Dⁿ` in the core `Dᵏ × 0`. -/
theorem core_inter_closedHandle :
    core k n ∩ (closedBall 0 1 ×ˢ closedBall 0 1) = closedBall 0 1 ×ˢ {0} := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨hy, hx, -⟩
    exact ⟨hx, hy⟩
  · rintro ⟨hx, hy⟩
    have hy' : y = 0 := hy
    exact ⟨hy, hx, by simp [hy']⟩

/-- The core of a `k`-handle is a copy of `ℝᵏ`, the image of `x ↦ (x, 0)`. -/
theorem range_prodMk_zero : range (fun x : EuclideanSpace ℝ (Fin k) =>
    ((x, 0) : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))) = core k n := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨z, hz⟩
    exact (congrArg Prod.snd hz).symm
  · intro h
    exact ⟨x, Prod.ext rfl (Eq.symm h)⟩

/-- The core of a `0`-handle is its centre. -/
theorem core_zero_left : core 0 n = {0} := by
  ext ⟨x, y⟩
  constructor
  · intro h
    exact Prod.ext (Subsingleton.elim _ _) h
  · intro h
    exact congrArg Prod.snd h

/-- A handle of the highest index is its own core. -/
theorem core_zero_right : core k 0 = univ :=
  eq_univ_of_forall fun _ => Subsingleton.elim _ _

end Core

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {k n : ℕ}
  {h : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) → M}

/-- A handle that is smooth near its core is straightened by the constant isotopy. -/
theorem isStraightenable_of_isLocalDiffeomorphOn
    (hs : IsLocalDiffeomorphOn 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) I ∞ h
      (core k n)) : IsStraightenable I h :=
  ⟨∅, isCompact_empty, 1, one_mem _, hs⟩

/-- A handle can be straightened exactly if another embedding with the same image, which agrees with
it outside a compact set, is smooth near the core. -/
theorem isStraightenable_iff_exists (hh : IsOpenEmbedding h) :
    IsStraightenable I h ↔
      ∃ g : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) → M, IsOpenEmbedding g ∧
        range g = range h ∧ (∃ K, IsCompact K ∧ ∀ x ∉ K, g x = h x) ∧
        IsLocalDiffeomorphOn 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) I ∞ g
          (core k n) := by
  constructor
  · rintro ⟨K, hK, φ, -, hs⟩
    exact ⟨h ∘ φ.1, hh.comp φ.1.isOpenEmbedding, φ.1.surjective.range_comp h,
      ⟨K, hK, fun x hx => congrArg h (φ.2 x hx)⟩, hs⟩
  · rintro ⟨g, hg, hr, ⟨K, hK, hgh⟩, hs⟩
    obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 ≤ R ∧ K ⊆ closedBall 0 R := by
      obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
      exact ⟨max R 0, le_max_right _ _, hR.trans (closedBall_subset_closedBall (le_max_left _ _))⟩
    let φ := (hg.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)).trans
      hh.isEmbedding.toHomeomorph.symm
    have hφ : ∀ x, h (φ x) = g x := fun x =>
      congrArg Subtype.val (hh.isEmbedding.toHomeomorph.apply_symm_apply _)
    have hfix : φ ∈ Homeomorph.fixing
        (closedBall (0 : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) R)ᶜ := fun x hx =>
      hh.injective ((hφ x).trans (hgh x fun hxK => hx (hR hxK)))
    refine ⟨closedBall 0 R, isCompact_closedBall _ _, ⟨φ, hfix⟩,
      mem_isotopicToOne_of_fixes_compl_closedBall hR0 _, ?_⟩
    rwa [show h ∘ φ = g from funext hφ]

/-- A handle problem in the form of the closed handle.  Let `u` be the diffeomorphism of `ℝᵏ` with
the interior of the unit ball `B`.  A map `h` of `B × ℝⁿ`, read through `u` on the interior of the
ball, is a handle problem exactly if it embeds the interior of the closed handle and is smooth, in
this interior, near the set `∂B × ℝⁿ`. -/
theorem isProblem_comp_unitBall_iff :
    IsProblem I (h ∘ Prod.map OpenPartialHomeomorph.univUnitBall id) ↔
      IsOpenEmbedding (h ∘ Prod.map OpenPartialHomeomorph.univUnitBall id) ∧
        ∀ᶠ z in 𝓝ˢ (sphere 0 1 ×ˢ univ), ‖z.1‖ < 1 → IsLocalDiffeomorphAt
          𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) I ∞ h z := by
  let u : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin k)) :=
    OpenPartialHomeomorph.univUnitBall
  have hut : u.target = ball 0 1 := OpenPartialHomeomorph.univUnitBall_target
  have huc : Continuous u := OpenPartialHomeomorph.contDiff_univUnitBall.continuous (n := ∞)
  have hu1 : ∀ x, ‖u x‖ < 1 := fun x => by
    simpa [hut] using u.map_source (x := x) trivial
  have hu : ∀ z, IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) I ∞
      (h ∘ Prod.map u id) z ↔ IsLocalDiffeomorphAt
        𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) I ∞ h (u z.1, z.2) := fun z =>
    ⟨Manifold.isLocalDiffeomorphAt_of_comp_right (isLocalDiffeomorph_univUnitBall_prodMap z),
      IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorph_univUnitBall_prodMap z)⟩
  refine ⟨fun hh => ⟨hh.1, ?_⟩, fun hh => ⟨hh.1, fun y => ?_⟩⟩
  · rw [eventually_nhdsSet_iff_forall]
    rintro ⟨v, y⟩ ⟨hv, -⟩
    obtain ⟨s, hs, t, ht, hst⟩ := mem_prod_iff.1 (hh.2 y)
    obtain ⟨K, hK, hKs⟩ := mem_cocompact.1 hs
    have hv' : v ∉ u '' K := by
      rintro ⟨x, -, rfl⟩
      exact (hu1 x).ne (by simpa using hv)
    have hKc : IsClosed (u '' K) := (hK.image huc).isClosed
    filter_upwards [prod_mem_nhds (hKc.isOpen_compl.mem_nhds hv') ht] with z hz hz1
    have hzu : u (u.symm z.1) = z.1 := u.right_inv (by simpa [hut] using hz1)
    have h1 := (hu (u.symm z.1, z.2)).1
      (hst ⟨hKs fun hx => hz.1 (hzu ▸ mem_image_of_mem u hx), hz.2⟩)
    rwa [hzu] at h1
  · have h1 := nhdsSet_mono (prod_mono_right (subset_univ {y})) hh.2
    rw [(isCompact_sphere _ _).nhdsSet_prod_eq isCompact_singleton, nhdsSet_singleton] at h1
    have h2 : Tendsto u (cocompact _) (𝓝ˢ (sphere 0 1)) := fun s hs => by
      obtain ⟨U, hU, hsU, hUs⟩ := mem_nhdsSet_iff_exists.1 hs
      refine mem_cocompact.2 ⟨u.symm '' (closedBall 0 1 \ U),
        ((isCompact_closedBall _ _).diff hU).image_of_continuousOn
          (u.continuousOn_symm.mono fun v hv => ?_), fun x hx => hUs ?_⟩
      · rw [hut]
        refine mem_ball_zero_iff.2 (lt_of_le_of_ne (by simpa using hv.1) fun h => hv.2 (hsU ?_))
        simpa using h
      · by_contra hxU
        exact hx ⟨u x, ⟨by simpa using (hu1 x).le, hxU⟩, u.left_inv trivial⟩
    filter_upwards [(h2.prodMap tendsto_id).eventually h1] with z hz
    exact (hu z).2 (hz (hu1 z.1))

/-- Straightening in the form of the closed handle: a handle problem can be straightened exactly if,
for the closed ball `B` of some radius `R` in `ℝᵏ`, the handle is smooth near the part of the core
outside the interior of `B`, and an isotopy with compact support in the interior of `B × ℝⁿ` makes
it smooth near `B × 0`. -/
theorem isStraightenable_iff_closedHandle (hh : IsProblem I h) :
    IsStraightenable I h ↔ ∃ R : ℝ,
      IsLocalDiffeomorphOn 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) I ∞ h
        ((ball 0 R)ᶜ ×ˢ {0}) ∧
      ∃ K ⊆ ball (0 : EuclideanSpace ℝ (Fin k)) R ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))),
        IsCompact K ∧ ∃ φ ∈ Homeomorph.isotopicToOne (Homeomorph.fixing Kᶜ),
          IsLocalDiffeomorphOn 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) I ∞
            (h ∘ φ.1) (closedBall 0 R ×ˢ {0}) := by
  constructor
  · rintro ⟨K, hK, φ, hφ, hs⟩
    obtain ⟨r, hr⟩ := hh.exists_isLocalDiffeomorphAt 0
    obtain ⟨C, hC⟩ := hK.isBounded.subset_ball 0
    have h1 : r < max (r + 1) C := lt_of_lt_of_le (lt_add_one r) (le_max_left _ _)
    refine ⟨max (r + 1) C, fun x => hr x (h1.trans_le (by simpa using x.2.1)) ?_, K,
      fun x hx => ⟨?_, trivial⟩, hK, φ, hφ, fun x => hs ⟨x, x.2.2⟩⟩
    · rw [show x.1.2 = 0 from x.2.2, norm_zero]
    · have h2 : ‖x‖ < C := by simpa using hC hx
      simpa using Or.inr ((norm_fst_le x).trans_lt h2)
  · rintro ⟨R, hR, K, hKR, hK, φ, hφ, hs⟩
    refine ⟨K, hK, φ, hφ, fun x => ?_⟩
    rcases le_or_gt ‖x.1.1‖ R with hx | hx
    · exact hs ⟨x, by simpa using hx, x.2⟩
    · have hxK : x.1 ∉ K := fun h => absurd hx (not_lt.2 (mem_ball_zero_iff.1 (hKR h).1).le)
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (hR ⟨x, by simpa using hx.le, x.2⟩) ?_
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hxK] with y hy
      exact (congrArg h (φ.2 y hy)).symm

end General

section Line

/-- The homeomorphism of the line with corners at `-1`, `0` and `1` is a handle problem of index
one: it is smooth outside a compact set. -/
theorem isProblem_hat : IsProblem 𝓘(ℝ, ℝ) (hat ∘ oneHandle) := by
  refine ⟨isHomeomorph_hat.isOpenEmbedding.comp oneHandle.toHomeomorph.isOpenEmbedding, fun y => ?_⟩
  filter_upwards [(tendsto_norm_cocompact_atTop.eventually_gt_atTop 1).prod_inl (𝓝 y)] with x hx
  rw [norm_fst_eq] at hx
  rw [isLocalDiffeomorphAt_comp]
  refine isLocalDiffeomorphAt_of_eventuallyEq_add (c := 0) ?_
  filter_upwards [(isOpen_Ioi.preimage continuous_abs).mem_nhds hx] with s hs
  rw [hat_of_one_le (le_of_lt hs), add_zero]

/-- A constant map of a handle of index zero is no handle problem, as it is not embedded. -/
theorem not_isProblem_const : ¬ IsProblem 𝓘(ℝ, ℝ)
    fun _ : EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1) => (0 : ℝ) := by
  intro h
  have h1 := zeroHandle.symm.injective (h.isOpenEmbedding.injective
    (a₁ := zeroHandle.symm 0) (a₂ := zeroHandle.symm 1) rfl)
  exact zero_ne_one h1

/-- This handle is not smooth near its core, as it has a corner at the centre. -/
theorem not_isLocalDiffeomorphOn_hat :
    ¬ IsLocalDiffeomorphOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 0)) 𝓘(ℝ, ℝ) ∞
      (hat ∘ oneHandle) (core 1 0) := by
  intro h
  have h1 := (isLocalDiffeomorphAt_comp _ _ _).1 (h ⟨0, rfl⟩)
  rw [map_zero] at h1
  exact not_differentiableAt_hat (mdifferentiableAt_iff_differentiableAt.1
    (h1.mdifferentiableAt (by simp)))

/-- The handle with corners can be straightened: the identity replaces it. -/
theorem isStraightenable_hat : IsStraightenable 𝓘(ℝ, ℝ) (hat ∘ oneHandle) := by
  refine (isStraightenable_iff_exists isProblem_hat.isOpenEmbedding).2
    ⟨oneHandle, oneHandle.toHomeomorph.isOpenEmbedding, ?_, ⟨oneHandle ⁻¹' Icc (-1) 1, ?_,
      fun x hx => ?_⟩, fun x => ?_⟩
  · rw [(isHomeomorph_hat.surjective.comp oneHandle.surjective).range_eq,
      oneHandle.surjective.range_eq]
  · exact oneHandle.toHomeomorph.isCompact_preimage.2 isCompact_Icc
  · refine (hat_of_one_le ?_).symm
    by_contra h
    exact hx (abs_le.1 (not_le.1 h).le)
  · exact oneHandle.toDiffeomorph.isLocalDiffeomorph x

/-- The homeomorphism `x ↦ x + |sin x| / 2` of the line, taken as a handle of index one, has corners
near its end.  It cannot be straightened, since an isotopy with compact support leaves corners on
the core. -/
theorem not_isStraightenable_wave : ¬ IsStraightenable 𝓘(ℝ, ℝ) (wave ∘ oneHandle) := by
  rintro ⟨K, hK, φ, -, hs⟩
  obtain ⟨C, hC⟩ := (hK.image oneHandle.continuous).isBounded.subset_closedBall 0
  obtain ⟨n, hn⟩ := exists_nat_gt C
  let x := oneHandle.symm ((n : ℤ) * (2 * Real.pi))
  have hx : oneHandle x = (n : ℤ) * (2 * Real.pi) := oneHandle.apply_symm_apply _
  have hxK : x ∉ K := fun h => by
    have h1 : |oneHandle x| ≤ C := by simpa using hC (mem_image_of_mem _ h)
    rw [hx] at h1
    have h2 : (n : ℝ) ≤ |((n : ℤ) : ℝ) * (2 * Real.pi)| := by
      refine le_trans ?_ (le_abs_self _)
      push_cast
      nlinarith [Real.two_le_pi, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    linarith
  have h3 : IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 0)) 𝓘(ℝ, ℝ) ∞
      (wave ∘ oneHandle) x := by
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (hs ⟨x, (core_zero_right 1).symm ▸ mem_univ x⟩) ?_
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hxK] with y hy
    exact congrArg (wave ∘ oneHandle) (φ.2 y hy)
  rw [isLocalDiffeomorphAt_comp, hx] at h3
  exact not_differentiableAt_wave n (mdifferentiableAt_iff_differentiableAt.1
    (h3.mdifferentiableAt (by simp)))

/-- So it is no handle problem of index one, though it is a homeomorphism of the line. -/
theorem not_isProblem_wave : ¬ IsProblem 𝓘(ℝ, ℝ) (wave ∘ oneHandle) := by
  intro h
  obtain ⟨r, hr⟩ := h.exists_isLocalDiffeomorphAt 0
  obtain ⟨n, hn⟩ := exists_nat_gt r
  let x := oneHandle.symm ((n : ℤ) * (2 * Real.pi))
  have hx : oneHandle x = (n : ℤ) * (2 * Real.pi) := oneHandle.apply_symm_apply _
  have hrx : r < ‖x.1‖ := by
    rw [norm_fst_eq, hx]
    refine lt_of_lt_of_le (lt_of_lt_of_le hn ?_) (le_abs_self _)
    push_cast
    nlinarith [Real.two_le_pi, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h3 := hr x hrx (by rw [Subsingleton.elim x.2 0, norm_zero])
  rw [isLocalDiffeomorphAt_comp, hx] at h3
  exact not_differentiableAt_wave n (mdifferentiableAt_iff_differentiableAt.1
    (h3.mdifferentiableAt (by simp)))

/-- The same homeomorphism, taken as a handle of index zero, is a handle problem, as every open
embedding is. -/
theorem isProblem_wave_zeroHandle : IsProblem 𝓘(ℝ, ℝ) (wave ∘ zeroHandle) := by
  refine ⟨isHomeomorph_wave.isOpenEmbedding.comp zeroHandle.toHomeomorph.isOpenEmbedding,
    fun y => ?_⟩
  rw [cocompact_eq_bot, bot_prod]
  exact eventually_bot

/-- As a handle of index zero it can be straightened: only the corner at the centre has to go. -/
theorem isStraightenable_wave_zeroHandle : IsStraightenable 𝓘(ℝ, ℝ) (wave ∘ zeroHandle) := by
  refine (isStraightenable_iff_exists isProblem_wave_zeroHandle.isOpenEmbedding).2
    ⟨flatWave ∘ zeroHandle,
      isHomeomorph_flatWave.isOpenEmbedding.comp zeroHandle.toHomeomorph.isOpenEmbedding, ?_,
      ⟨zeroHandle ⁻¹' Icc (-1) 1, ?_, fun x hx => ?_⟩, fun x => ?_⟩
  · rw [(isHomeomorph_wave.surjective.comp zeroHandle.surjective).range_eq,
      (isHomeomorph_flatWave.surjective.comp zeroHandle.surjective).range_eq]
  · exact zeroHandle.toHomeomorph.isCompact_preimage.2 isCompact_Icc
  · refine flatWave_of_one_le ?_
    by_contra h
    exact hx (abs_le.1 (not_le.1 h).le)
  · have hx : x.1 = 0 := (core_zero_left 1).subset x.2
    rw [isLocalDiffeomorphAt_comp, hx, map_zero]
    refine isLocalDiffeomorphAt_of_eventuallyEq_add (c := |Real.sin 1| / 2) ?_
    filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with s hs
    exact flatWave_of_le_one (abs_le.2 hs)

end Line

section Plane

/-- The homeomorphism `(s, t) ↦ (s, flatWave t)` of the plane, taken as a handle of index one, is
smooth near its core, but has corners along lines parallel to the core.  These run to the end, so it
is no handle problem. -/
theorem not_isProblem_flatWave :
    ¬ IsProblem 𝓘(ℝ, ℝ × ℝ) (Prod.map id flatWave ∘ planeHandle) := by
  intro h
  obtain ⟨r, hr⟩ := h.exists_isLocalDiffeomorphAt (2 * Real.pi)
  have hpi : 0 < 2 * Real.pi := by positivity
  have h1 := hr (planeHandle.symm (|r| + 1, 2 * Real.pi))
    (by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq_eq_abs, abs_norm]
      change r < |(|r| + 1)|
      rw [abs_of_pos (by positivity)]
      exact lt_of_le_of_lt (le_abs_self r) (lt_add_one _))
    (by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq_eq_abs, abs_norm]
      exact (abs_of_pos hpi).le)
  rw [isLocalDiffeomorphAt_comp, planeHandle.apply_symm_apply] at h1
  have h2 : DifferentiableAt ℝ (Prod.map id flatWave) (|r| + 1, 2 * Real.pi) :=
    mdifferentiableAt_iff_differentiableAt.1 (h1.mdifferentiableAt (by simp))
  have h3 : DifferentiableAt ℝ (fun t => (Prod.map id flatWave (|r| + 1, t)).2) (2 * Real.pi) :=
    (h2.comp (2 * Real.pi) ((differentiableAt_const _).prodMk differentiableAt_id)).snd
  refine not_differentiableAt_wave 1 ?_
  rw [Int.cast_one, one_mul]
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds (show (1 : ℝ) < 2 * Real.pi by
    linarith [Real.two_le_pi])] with t ht
  exact (flatWave_of_one_le (ht.le.trans (le_abs_self t))).symm

end Plane

end Published2.OpenHandle.Sanity
