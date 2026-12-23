/-
Tests for `Canon.Published2.RegularDisk`.
-/
import Canon.FloerAnalysis.Continuation.Sanity
import Canon.Lemmas.FloerTheory.StripFrames.FrameIndependence
import Canon.Lemmas.FloerAnalysis.Orientation.Model.Bigon
import Canon.Lemmas.HeegaardFloer.CrossingTransverse
import Canon.Lemmas.HeegaardFloer.StripObstruction
import Canon.Published2.RegularDisk

/-!
# Tests for regular holomorphic disks

* A family over the strip has transversally cut out moduli spaces in the sense of the library
  exactly when all its disks between intersection points are regular.
* For a path `J_s` the regular disks lie in the moduli spaces of the path.
* The bigon between the real axis and the unit circle is regular, and so is the constant disk at the
  crossing of the two axes of the plane; the constant disk on a line met by itself is holomorphic
  and not regular.
* In whatever frame, the linearised equation at a regular disk is onto.
-/

namespace Published2.RegularDiskSanity

open scoped Manifold ContDiff
open FloerAnalysis HeegaardFloer HeegaardFloer.PlaneModel FloerAnalysis.Orientation Set
  Published2.RegularDisk

section General

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X}
  {K : ℝ → ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- A disk lies in one class only. -/
theorem eq_of_mem_continuationModuli {φ ψ : WhitneyClass Tα Tβ x y}
    {u : C(Metric.closedBall (0 : ℂ) 1, X)}
    (h : u ∈ continuationModuli 𝓘(ℝ, Fin d → ℂ) K Tα Tβ x y φ)
    (h' : u ∈ continuationModuli 𝓘(ℝ, Fin d → ℂ) K Tα Tβ x y ψ) : φ = ψ := by
  obtain ⟨-, _, rfl, -⟩ := h
  obtain ⟨-, _, rfl, -⟩ := h'
  rfl

/-- The library's notion: the moduli spaces are cut out transversally when all disks are regular. -/
theorem isTransverseStripFamily_iff :
    IsTransverseStripFamily K Tα Tβ ↔ ∀ x ∈ Tα ∩ Tβ, ∀ y ∈ Tα ∩ Tβ, ∀ φ : WhitneyClass Tα Tβ x y,
      ∀ u ∈ continuationModuli 𝓘(ℝ, Fin d → ℂ) K Tα Tβ x y φ, IsRegular K Tα Tβ x y u := by
  refine ⟨fun h x hx y hy φ u hu => ⟨φ, hu, h x hx y hy φ u hu⟩, fun h x hx y hy φ u hu => ?_⟩
  obtain ⟨ψ, hu', hr⟩ := h x hx y hy φ u hu
  obtain rfl := eq_of_mem_continuationModuli hu hu'
  exact hr

/-- For a path of structures a regular disk is an element of a moduli space of the path. -/
theorem exists_mem_moduliSpace {J : ℝ → ∀ x : X,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {u : C(Metric.closedBall (0 : ℂ) 1, X)} (h : IsRegular (fun s _ => J s) Tα Tβ x y u) :
    ∃ φ : WhitneyClass Tα Tβ x y, u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y φ := by
  obtain ⟨φ, hu, -⟩ := h
  exact ⟨φ, (ContinuationSanity.continuationModuli_const J φ).subset hu⟩

/-- The frame does not matter: at a regular disk every linearisation is onto. -/
theorem surjOn_of_isRegular {u : C(Metric.closedBall (0 : ℂ) 1, X)}
    (h : IsRegular K Tα Tβ x y u) {φ : WhitneyClass Tα Tβ x y} {r : StripRep d X}
    (hr : r.IsOver φ) (hm : ∀ p ∈ strip, r.map p = diskExtension u (stripPoint p))
    (hl : IsFamilyLinearization r K) (hu : u ∈ continuationModuli 𝓘(ℝ, Fin d → ℂ) K Tα Tβ x y φ) :
    SurjOn (familyOperator r K) (stripSections d) (stripTargets d) := by
  obtain ⟨ψ, hu', r', hr', hm', hl', hs⟩ := h
  obtain rfl := eq_of_mem_continuationModuli hu hu'
  exact (FloerTheory.StripFrames.surjOn_familyOperator_iff hr' hr
    (fun p hp => (hm p hp).trans (hm' p hp).symm) hu.1 hl' hl).1 hs

end General

/-- The bigon between the real axis and the unit circle is regular. -/
theorem isRegular_bigon : IsRegular (fun s _ => standardStructure s) realAxisTorus
    puncturedCircleTorus (fun _ => -1) (fun _ => 1) (planeDisk bigonDisk) :=
  ⟨bigonClass, (ContinuationSanity.continuationModuli_const standardStructure _).superset
    ⟨isAlmostComplexPath_standardStructure, isWhitneyDisk_planeDisk_bigonDisk, rfl,
      isHolomorphicDisk_planeDisk_bigonDisk⟩, bigonRep, isSmoothlyOver_bigonRep.1,
    fun _ hp => (bigonMap_stripPoint hp).symm, isLinearization_bigonRep, bigon_rigid.1⟩

/-- The constant disk at a transverse crossing is regular. -/
theorem isRegular_crossing : IsRegular (fun s _ => standardStructure s) realAxis imaginaryAxis 0 0
    (ContinuousMap.const _ 0) := by
  have hu : ContinuousMap.const _ 0 ∈ moduliSpace 𝓘(ℝ, Fin 1 → ℂ) standardStructure realAxis
      imaginaryAxis 0 0 crossingClass :=
    ⟨isAlmostComplexPath_standardStructure, isWhitneyDisk_crossing, rfl,
      isHolomorphicDisk_constDisk _ _⟩
  exact ⟨crossingClass, (ContinuationSanity.continuationModuli_const standardStructure _).superset hu,
    exists_surjOn_operator_crossing rfl rfl crossingClass hu⟩

/-- The constant disk on a line that is met by itself is holomorphic and not regular. -/
theorem not_isRegular_line :
    (∃ φ, ContinuousMap.const _ 0 ∈ continuationModuli 𝓘(ℝ, Fin 1 → ℂ)
      (fun s _ => standardStructure s) realAxisTorus realAxisTorus 0 0 φ) ∧
    ¬ IsRegular (fun s _ => standardStructure s) realAxisTorus realAxisTorus 0 0
      (ContinuousMap.const _ 0) := by
  have hu := (ContinuationSanity.continuationModuli_const standardStructure _).superset
    StripObstruction.const_mem_moduliSpace
  refine ⟨⟨_, hu⟩, fun ⟨φ, hφ, r, hr, hm, hl, hs⟩ => ?_⟩
  obtain rfl := eq_of_mem_continuationModuli hu hφ
  refine StripObstruction.not_surjOn_operator r hr (fun p hp => ?_) hl hs
  rw [hm p hp]
  simp [diskExtension]

end Published2.RegularDiskSanity
