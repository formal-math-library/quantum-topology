import Canon.Lemmas.Jordan.CurveTheorem
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.Topology.SuperlevelComponent
import Canon.Published2.FullContinuum
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Separation.Lemmas

/-!
# Tests for full continua

* In the plane: a closed disc, a point and an arc are full continua, a simple closed curve and two
  points are not.
* The plane and the sphere: a subset of the plane is a full continuum exactly when it is one of the
  Riemann sphere.  The whole sphere is none.
* The intersection of a decreasing sequence of full continua is a full continuum.
-/

namespace Published2.FullContinuumSanity

open Set Metric Topology

/-! ### The plane -/

/-- A closed disc of the plane is a full continuum, also if it is a point. -/
theorem isFullContinuum_disc (c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    IsFullContinuum (closedBall c r) where
  isCompact := isCompact_closedBall c r
  isConnected := ⟨nonempty_closedBall.2 hr, (convex_closedBall c r).isPreconnected⟩
  isConnected_compl := ⟨nonempty_compl.2 (isCompact_closedBall c r).ne_univ,
    Jordan.isPreconnected_compl_closedBall c r⟩

/-- An arc in the plane is a full continuum. -/
theorem isFullContinuum_image_Icc {γ : ℝ → ℂ} (h : ContinuousOn γ (Icc 0 1))
    (h' : InjOn γ (Icc 0 1)) : IsFullContinuum (γ '' Icc 0 1) where
  isCompact := isCompact_Icc.image_of_continuousOn h
  isConnected := (isConnected_Icc zero_le_one).image γ h
  isConnected_compl := ⟨nonempty_compl.2 (isCompact_Icc.image_of_continuousOn h).ne_univ,
    Jordan.IsArc.isPreconnected_compl ⟨γ, h, h', rfl, rfl, rfl⟩⟩

/-- A simple closed curve in the plane separates it, so it is no full continuum. -/
theorem not_isFullContinuum_range {γ : Circle → ℂ} (h : Continuous γ)
    (h' : Function.Injective γ) : ¬ IsFullContinuum (range γ) := fun hγ =>
  Jordan.not_isPreconnected_compl_range h h' hγ.isConnected_compl.isPreconnected

/-- Two points of the plane form no full continuum. -/
theorem not_isFullContinuum_pair : ¬ IsFullContinuum ({0, 1} : Set ℂ) := fun h =>
  zero_ne_one <| (toFinite {(0 : ℂ), 1}).countable.isTotallyDisconnected _ Subset.rfl
    h.isConnected.isPreconnected (mem_insert _ _) (mem_insert_of_mem _ rfl)

/-- A half-plane is no full continuum, although neither it nor its complement is disconnected. -/
theorem not_isFullContinuum_halfPlane : ¬ IsFullContinuum {z : ℂ | 0 ≤ z.re} := fun h => by
  obtain ⟨r, hr⟩ := h.isCompact.isBounded.subset_closedBall 0
  have := hr (show (0 : ℝ) ≤ ((|r| + 1 : ℝ) : ℂ).re by rw [Complex.ofReal_re]; positivity)
  rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at this
  linarith [le_abs_self r]

/-! ### The sphere -/

/-- The whole sphere is no full continuum: nothing remains when it is removed. -/
theorem not_isFullContinuum_univ : ¬ IsFullContinuum (univ : Set (OnePoint ℂ)) := fun h => by
  simpa using h.isConnected_compl.nonempty

/-- A subset of the plane is a full continuum of the plane exactly when it is a full continuum of
the Riemann sphere, the plane with one further point. -/
theorem isFullContinuum_onePoint_iff {K : Set ℂ} :
    IsFullContinuum ((↑) '' K : Set (OnePoint ℂ)) ↔ IsFullContinuum K := by
  have he : IsOpenEmbedding ((↑) : ℂ → OnePoint ℂ) := OnePoint.isOpenEmbedding_coe
  have hc : ((↑) '' K : Set (OnePoint ℂ))ᶜ \ {OnePoint.infty} = (↑) '' Kᶜ := by
    ext x
    induction x using OnePoint.rec <;> simp
  have hi : (OnePoint.infty : OnePoint ℂ) ∈ ((↑) '' K : Set (OnePoint ℂ))ᶜ := by simp
  constructor
  · intro h
    have hK : IsCompact K := he.isEmbedding.isCompact_iff.2 h.isCompact
    refine ⟨hK, ?_, nonempty_compl.2 hK.ne_univ, ?_⟩
    · exact ⟨image_nonempty.1 h.isConnected.nonempty,
        he.isInducing.isPreconnected_image.1 h.isConnected.isPreconnected⟩
    · obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
      refine he.isInducing.isPreconnected_image.1 ?_
      rw [← hc]
      have hN : IsOpen ((↑) '' closedBall (0 : ℂ) r : Set (OnePoint ℂ))ᶜ :=
        ((isCompact_closedBall _ _).image he.continuous).isClosed.isOpen_compl
      refine h.isConnected_compl.isPreconnected.diff_singleton_of_isOpen hN
        (compl_subset_compl.2 (image_mono hr)) (by simp) ?_
      have hc' : ((↑) '' closedBall (0 : ℂ) r : Set (OnePoint ℂ))ᶜ \ {OnePoint.infty} =
          (↑) '' (closedBall (0 : ℂ) r)ᶜ := by
        ext x
        induction x using OnePoint.rec <;> simp
      rw [hc']
      exact (Jordan.isPreconnected_compl_closedBall 0 r).image _ he.continuous.continuousOn
  · intro h
    refine ⟨h.isCompact.image he.continuous, h.isConnected.image _ he.continuous.continuousOn,
      ⟨_, hi⟩, ?_⟩
    have hcl : OnePoint.infty ∈ closure ((↑) '' Kᶜ : Set (OnePoint ℂ)) := by
      have := OnePoint.denseRange_coe (X := ℂ) OnePoint.infty
      rw [← image_univ, ← union_compl_self K, image_union, closure_union,
        (h.isCompact.image he.continuous).isClosed.closure_eq] at this
      exact this.resolve_left hi
    refine (h.isConnected_compl.isPreconnected.image _ he.continuous.continuousOn).subset_closure
      (hc ▸ sdiff_subset) fun x hx => ?_
    induction x using OnePoint.rec with
    | infty => exact hcl
    | coe z => exact subset_closure ⟨z, fun hz => hx ⟨z, hz, rfl⟩, rfl⟩

/-! ### First properties -/

/-- The image of a full continuum under a homeomorphism is a full continuum. -/
theorem isFullContinuum_homeomorph_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) {K : Set X} (hK : IsFullContinuum K) : IsFullContinuum (h '' K) where
  isCompact := hK.isCompact.image h.continuous
  isConnected := hK.isConnected.image h h.continuous.continuousOn
  isConnected_compl := h.image_compl K ▸ hK.isConnected_compl.image h h.continuous.continuousOn

/-- The intersection of a decreasing sequence of full continua of a compact Hausdorff space, such as
the sphere, is a full continuum. -/
theorem isFullContinuum_iInter {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {K : ℕ → Set X} (hK : ∀ n, IsFullContinuum (K n)) (h : Antitone K) :
    IsFullContinuum (⋂ n, K n) where
  isCompact := (hK 0).isCompact.of_isClosed_subset
    (isClosed_iInter fun n => (hK n).isCompact.isClosed) (iInter_subset K 0)
  isConnected := ⟨IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed K
      (directed_of_isDirected_le h) (fun n => (hK n).isConnected.nonempty)
      (fun n => (hK n).isCompact) fun n => (hK n).isCompact.isClosed,
    isPreconnected_iInter_of_directed (directed_of_isDirected_le h)
      (fun n => (hK n).isCompact.isClosed) fun n => (hK n).isConnected.isPreconnected⟩
  isConnected_compl := by
    obtain ⟨x, hx⟩ := (hK 0).isConnected_compl.nonempty
    have hx' (n : ℕ) : x ∈ (K n)ᶜ := fun hn => hx (h (Nat.zero_le n) hn)
    rw [compl_iInter]
    exact ⟨⟨x, mem_iUnion.2 ⟨0, hx⟩⟩, isPreconnected_iUnion ⟨x, mem_iInter.2 hx'⟩
      fun n => (hK n).isConnected_compl.isPreconnected⟩

end Published2.FullContinuumSanity
