/-
Tests for transversal crossings.
-/
import Canon.Geometry.Manifold.Transversality
import Canon.Published2.Submanifold.SliceChart.Sanity
import Canon.Published3.Manifold.CrossesAt
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Tests for `Published3.CrossesAt`

* The crossing can be read in any slice chart of the hypersurface, and it is the transversality of
  the curve and an immersion with the hypersurface as its image.
* A curve crosses the set of zeros of a function `f` where `f` changes along the curve at non-zero
  speed.  Lines cross the unit sphere where they meet it and are not tangent to it.
* A curve with a corner crosses no surface at the corner.
-/

namespace Published3.CrossesAtSanity

open Set Published2.SliceChartSanity Published2.Submanifold
open scoped Manifold ContDiff Topology

section General

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {S : Set M} {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}

/-- The crossing of a curve with a hypersurface can be read in any slice chart. -/
theorem crossesAt_iff_of_isSliceChart [NeZero n] (he : IsSliceChart e S {0}) {γ : ℝ → M} {t : ℝ}
    (ht : γ t ∈ e.source) : CrossesAt n S γ t ↔
      MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n) γ t ∧ γ t ∈ S ∧ deriv (fun s => e (γ s) 0) t ≠ 0 := by
  refine ⟨?_, fun h => ⟨h.1, h.2.1, e, he, ht, h.2.2⟩⟩
  rintro ⟨hγ, hS, e', he', ht', h⟩
  refine ⟨hγ, hS, fun h0 => h ?_⟩
  obtain ⟨D, hD⟩ := exists_hasFDerivAt_transition he.1 he'.1 ht ht'
  have hP := fun y => (EuclideanSpace.proj (0 : Fin n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt (x := y)
  have h1 : deriv (fun s => e (γ s) 0) t = deriv (fun s => e (γ s)) t 0 :=
    ((hP _).comp_hasDerivAt t (differentiableAt_chart_comp he.1 hγ ht).hasDerivAt).deriv
  have h2 := (hP _).comp_hasDerivAt t (deriv_chart_comp he.1 hγ ht hD)
  refine h2.deriv.trans (tangent_of_tangent he he' ht ht' hS hD ?_ 0 rfl)
  rintro _ rfl
  exact h1.symm.trans h0

/-- The crossing of a curve with a hypersurface that is the image of an immersion `ι` is the
transversality of the curve and `ι`. -/
theorem crossesAt_range_iff [NeZero n] {m : ℕ} (hm : m + 1 = n) {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) N] {ι : N → M} (hι : ContMDiff (𝓡 m) (𝓡 n) ∞ ι)
    (hinj : Function.Injective ι) (hd : ∀ q, Function.Injective (mfderiv (𝓡 m) (𝓡 n) ι q))
    (he : IsSliceChart e (range ι) {0}) {γ : ℝ → M} {t : ℝ} (ht : γ t ∈ e.source)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n) γ t) : CrossesAt n (range ι) γ t ↔
      γ t ∈ range ι ∧ Manifold.IsTransverseOn 𝓘(ℝ, ℝ) (𝓡 n) (𝓡 m) γ ι {t} := by
  rw [crossesAt_iff_of_isSliceChart he ht, and_iff_right hγ]
  refine and_congr_right ?_
  rintro ⟨q, hq⟩
  have hed : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas he.1).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas he.1).mdifferentiableOn (by simp)⟩
  -- the first coordinate of the differential of the chart
  let P : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := mfderiv (𝓡 n) (𝓡 n) e (γ t)
  let V : ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) := mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t
  let B : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n) := mfderiv (𝓡 m) (𝓡 n) ι q
  have hιd : MDifferentiableAt (𝓡 m) (𝓡 n) ι q := hι.contMDiffAt.mdifferentiableAt (by simp)
  have h1 : HasFDerivAt (fun s => e (γ s)) (A.comp V) t :=
    hasMFDerivAt_iff_hasFDerivAt.1 ((hed.mdifferentiableAt ht).hasMFDerivAt.comp t hγ.hasMFDerivAt)
  have h2 : deriv (fun s => e (γ s) 0) t = P (A (V 1)) :=
    (P.hasFDerivAt.comp t h1).hasDerivAt.deriv
  have h3 : ∀ u, P (A (B u)) = 0 := by
    have hq' : ι q ∈ e.source := hq ▸ ht
    have h4 : HasMFDerivAt (𝓡 m) (𝓡 n) (fun x => e (ι x)) q (A.comp B) := by
      refine HasMFDerivAt.comp q ?_ hιd.hasMFDerivAt
      rw [hq]
      exact (hed.mdifferentiableAt ht).hasMFDerivAt
    have h5 : HasMFDerivAt (𝓡 m) 𝓘(ℝ, ℝ) (fun x => P (e (ι x))) q (P.comp (A.comp B)) :=
      (hasMFDerivAt_iff_hasFDerivAt.2 P.hasFDerivAt).comp q h4
    have h6 : (fun x => P (e (ι x))) =ᶠ[𝓝 q] fun _ => 0 := by
      filter_upwards [hι.continuous.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hq')]
        with x hx
      exact (he.2 _ hx).1 (mem_range_self x) 0 rfl
    have h7 := hasMFDerivAt_unique h5 ((hasMFDerivAt_const (0 : ℝ) q).congr_of_eventuallyEq h6)
    exact fun u => congrArg (fun T : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ => T u) h7
  have hsurj : Function.Surjective (P.comp A) := by
    intro c
    obtain ⟨w, hw⟩ := hed.mfderiv_surjective ht (EuclideanSpace.single (0 : Fin n) c)
    exact ⟨w, (congrArg P hw).trans (by simp [P])⟩
  -- the vectors tangent to the hypersurface
  have h4 : LinearMap.range (B : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
      LinearMap.ker (P.comp A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨u, rfl⟩
      exact h3 u
    · have h5 := LinearMap.finrank_range_add_finrank_ker
        (P.comp A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ)
      rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_self,
        finrank_euclideanSpace_fin] at h5
      have h6 := LinearMap.finrank_range_of_inj
        (f := (B : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))) (hd q)
      rw [finrank_euclideanSpace_fin] at h6
      omega
  have h5 : Manifold.IsTransverseOn 𝓘(ℝ, ℝ) (𝓡 n) (𝓡 m) γ ι {t} ↔
      LinearMap.range (V : ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ⊔
        LinearMap.range (B : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) = ⊤ := by
    refine ⟨fun h => (h t rfl q hq.symm).2.2, fun h => ?_⟩
    rintro _ rfl q' hq'
    obtain rfl : q' = q := hinj (hq'.symm.trans hq.symm)
    exact ⟨hγ, hιd, h⟩
  rw [h2, h5, h4]
  constructor
  · intro h
    refine eq_top_iff.2 fun w _ => Submodule.mem_sup.2 ⟨V (P (A w) / P (A (V 1))), ⟨_, rfl⟩,
      w - V (P (A w) / P (A (V 1))), ?_, by simp⟩
    have h6 : V (P (A w) / P (A (V 1))) = (P (A w) / P (A (V 1))) • V 1 := by
      rw [← map_smul, smul_eq_mul, mul_one]
    simp [h6, div_mul_cancel₀ _ h]
  · intro h h0
    have h6 : LinearMap.range (V : ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ≤
        LinearMap.ker (P.comp A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) := by
      rintro _ ⟨c, rfl⟩
      have h7 : V c = c • V 1 := by rw [← map_smul, smul_eq_mul, mul_one]
      simp [h7, h0]
    rw [sup_eq_right.2 h6] at h
    obtain ⟨w, hw⟩ := hsurj 1
    have h7 : w ∈ LinearMap.ker (P.comp A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) := h ▸ trivial
    exact one_ne_zero (hw.symm.trans h7)

end General

/-- A curve crosses the set of zeros of `f` where `f` changes along the curve at non-zero speed. -/
theorem crossesAt_levelSet {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {f : M → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f) {γ : ℝ → M} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ t) (hp : mfderiv (𝓡 3) 𝓘(ℝ) f (γ t) ≠ 0) :
    CrossesAt 3 {x | f x = 0} γ t ↔ f (γ t) = 0 ∧ deriv (fun s => f (γ s)) t ≠ 0 := by
  obtain ⟨e, hpe, he, h⟩ := exists_isSliceChart_levelSet hf hp
  have h1 : (fun s => e (γ s) 0) =ᶠ[𝓝 t] fun s => f (γ s) := by
    filter_upwards [hγ.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hpe)] with s hs
    exact h _ hs
  rw [crossesAt_iff_of_isSliceChart he hpe, h1.deriv_eq, mem_ofPred_eq]
  exact and_iff_right hγ

/-- The coordinates of the velocity of a curve. -/
theorem hasDerivAt_coord {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {v : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (h : HasDerivAt γ v t) (i : Fin 3) : HasDerivAt (fun s => γ s i) (v i) t :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t h

/-- A curve crosses the plane `x₀ = 0` where its first coordinate vanishes with non-zero speed. -/
theorem crossesAt_plane {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hγ : DifferentiableAt ℝ γ t) :
    CrossesAt 3 {x : EuclideanSpace ℝ (Fin 3) | x 0 = 0} γ t ↔
      γ t 0 = 0 ∧ deriv (fun s => γ s 0) t ≠ 0 := by
  have h := isSliceChart_refl ({0} : Set (Fin 3))
  simp only [mem_singleton_iff, forall_eq] at h
  rw [crossesAt_iff_of_isSliceChart h (mem_univ _), mdifferentiableAt_iff_differentiableAt]
  exact and_iff_right hγ

/-- A vertical line at distance `|a|` from the centre crosses the unit sphere where it meets it off
the equator; the line at distance `1` is tangent to it. -/
theorem crossesAt_sphere (a t : ℝ) :
    CrossesAt 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (fun s => !₂[a, 0, s]) t ↔
      a ^ 2 + t ^ 2 = 1 ∧ t ≠ 0 := by
  have hn : ∀ s : ℝ, ‖(!₂[a, 0, s] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = a ^ 2 + s ^ 2 := by
    intro s
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have hγ : DifferentiableAt ℝ (fun s : ℝ => (!₂[a, 0, s] : EuclideanSpace ℝ (Fin 3))) t := by
    rw [differentiableAt_euclidean]
    intro i
    fin_cases i <;> simp
  rcases eq_or_ne (!₂[a, 0, t] : EuclideanSpace ℝ (Fin 3)) 0 with h0 | h0
  · have h1 := hn t
    rw [h0, norm_zero] at h1
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h2 := h.2.1
      simp [h0] at h2
    · linarith [h.1]
  · rw [sphere_eq, crossesAt_levelSet
      (contMDiff_iff_contDiff.2 ((contDiff_norm_sq ℝ).sub contDiff_const))
      (mdifferentiableAt_iff_differentiableAt.2 hγ) (mfderiv_ne_zero h0)]
    simp only [hn]
    have h1 : HasDerivAt (fun s : ℝ => a ^ 2 + s ^ 2 - 1) (2 * t) t := by
      simpa using (((hasDerivAt_id t).pow 2).const_add (a ^ 2)).sub_const 1
    rw [h1.deriv, sub_eq_zero]
    simp

/-- A curve with a corner crosses no surface transversally at the corner. -/
theorem not_crossesAt_corner :
    ¬ CrossesAt 3 {x : EuclideanSpace ℝ (Fin 3) | x 0 = 0} (fun s => !₂[s, |s|, 0]) 0 := by
  intro h
  exact not_differentiableAt_abs_zero
    (hasDerivAt_coord (mdifferentiableAt_iff_differentiableAt.1 h.1).hasDerivAt 1).differentiableAt

end Published3.CrossesAtSanity
