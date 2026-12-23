/-
Tests for oriented doubles.
-/
import Canon.Lemmas.Links2.Manifold.LocalDegreeBasic
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Manifold.Double
import Canon.Published2.Manifold.LocalDegree.Sanity
import Canon.Published2.SpaceDouble.Oriented
import Canon.Published2.SpaceDouble.Sanity

/-!
# Tests for oriented doubles

* For points with signs the two copies of a point have opposite signs.
* The double of a smooth manifold with boundary in the sense of the library is one.
* The line is the double of the half-line.
-/

namespace Published2.SpaceDoubleOrientedTests

open Module Set Topology SpaceDouble Published2.LocalDegree
open scoped Manifold

/-- Value. A set of points with signs is the double of a set exactly when the two copies of each
point have opposite signs. So two points with the signs `1` and `-1` are the double of a point, and
two points with the sign `1` are not. -/
theorem isOriented_signedPoints_iff {X N : Type*} [TopologicalSpace X] {A : Set X}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) N] [IsManifold (𝓡 0) 1 N]
    (ε : N → ℤˣ) (Φ : SpaceDouble A ≃ₜ N) :
    IsOriented (SignedPoints.orientation ε) Φ ↔ ∀ x ∉ A, ε (Φ (inr A x)) = -ε (Φ (inl A x)) := by
  refine forall₂_congr fun x _ => ?_
  rw [neg_signedPoints, preservesOrientationAt_signedPoints_iff, Φ.symm_apply_apply, Pi.neg_apply]
  exact neg_eq_iff_eq_neg

/-- Property. The double of an oriented smooth manifold `M` with boundary in the sense of the
library is the double of the space `M` along the boundary. -/
theorem exists_isOriented_of_isDouble {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] [TopologicalSpace N] [ChartedSpace E N]
    [IsManifold 𝓘(ℝ, E) 1 N] {oM : Manifold.Orientation I M}
    {oN : Manifold.Orientation 𝓘(ℝ, E) N} {j₀ j₁ : M → N} (h₀ : ContMDiff I 𝓘(ℝ, E) 1 j₀)
    (h₁ : ContMDiff I 𝓘(ℝ, E) 1 j₁) (h : Manifold.IsDouble oM oN j₀ j₁) :
    ∃ Φ : SpaceDouble (I.boundary M) ≃ₜ N,
      Φ ∘ inl _ = j₀ ∧ Φ ∘ inr _ = j₁ ∧ IsOriented oN Φ := by
  obtain ⟨Φ, hΦ₀, hΦ₁⟩ := (SpaceDoubleTests.exists_homeomorph_iff (I.isClosed_boundary one_ne_zero)
    (j₁ := j₀) (j₂ := j₁)).2 h.1
  refine ⟨Φ, hΦ₀, hΦ₁, fun x hx => ?_⟩
  have hx₀ : Φ (inl _ x) = j₀ x := congrFun hΦ₀ x
  set f : N → N := fun y => Φ (inr _ (fold _ (Φ.symm y))) with hf
  have hfj (z : M) : f (j₀ z) = j₁ z := by
    rw [← hΦ₀, ← hΦ₁]
    exact congrArg (fun p => Φ (inr _ (fold _ p))) (Φ.symm_apply_apply _)
  have hfc : Continuous f := Φ.continuous.comp (SpaceDoubleTests.continuous_fold.2.2.continuous.comp
    (SpaceDoubleTests.continuous_fold.1.comp Φ.symm.continuous))
  have hbij : Function.Bijective (mfderiv I 𝓘(ℝ, E) j₀ x) := by
    obtain ⟨A, hA, -⟩ := h.2.1 x
    rw [show ⇑(mfderiv I 𝓘(ℝ, E) j₀ x) = ⇑A from funext fun v => (hA v).symm]
    exact A.bijective
  obtain ⟨φ, hxφ, hφ⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv one_ne_zero
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint x |>.2 hx)
    (Filter.Eventually.of_forall fun y => h₀ y) hbij
  have hd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) f (j₀ x) := by
    have ht : φ.target ∈ 𝓝 (j₀ x) :=
      φ.open_target.mem_nhds ((hφ hxφ).symm ▸ φ.map_source hxφ)
    refine MDifferentiableAt.congr_of_eventuallyEq (f := j₁ ∘ φ.symm) ?_ ?_
    · exact ((h₁ _).mdifferentiableAt one_ne_zero).comp _
        ((φ.contMDiffOn_invFun.contMDiffAt ht).mdifferentiableAt one_ne_zero)
    · filter_upwards [ht] with y hy
      have h2 : j₀ (φ.symm y) = y := (hφ (φ.map_target hy)).trans (φ.right_inv hy)
      exact (congrArg f h2).symm.trans (hfj _)
  have hp : oN.PreservesAt (-oN) f (j₀ x) := (h.2.1 x).of_comp_right
    ((funext hfj : f ∘ j₀ = j₁) ▸ h.2.2 x) hd ((h₀ x).mdifferentiableAt one_ne_zero)
  rw [hx₀]
  refine (LocalDegreeSanity.preservesAt_iff BoundarylessManifold.isInteriorPoint hd ?_
    (Filter.Eventually.of_forall fun y => hfc.continuousAt)).2 hp
  obtain ⟨A, hA, -⟩ := hp
  rw [show ⇑(mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f (j₀ x)) = ⇑A from funext fun v => (hA v).symm]
  exact A.injective

/-- Example. The line is the double of the half-line `[0, ∞)` along `{0}`, the second copy being
`(-∞, 0]`. -/
theorem exists_isOriented_line (s : _root_.Orientation ℝ ℝ (Fin (finrank ℝ ℝ))) :
    ∃ Φ : SpaceDouble {x : Ici (0 : ℝ) | x = (0 : ℝ)} ≃ₜ ℝ,
      (∀ x, Φ (inl _ x) = x ∧ Φ (inr _ x) = -x) ∧
        IsOriented (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) s) Φ := by
  have hA : IsClosed {x : Ici (0 : ℝ) | x = (0 : ℝ)} :=
    isClosed_eq continuous_subtype_val continuous_const
  have hi : IsClosedEmbedding fun x : Ici (0 : ℝ) => (x : ℝ) :=
    isClosed_Ici.isClosedEmbedding_subtypeVal
  have hxy (x y : Ici (0 : ℝ)) : (x : ℝ) = -y ↔ x = y ∧ (x : ℝ) = 0 := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h0 : (x : ℝ) = 0 := le_antisymm (h.trans_le (neg_nonpos.2 y.2)) x.2
      exact ⟨Subtype.ext (by linarith), h0⟩
    · rw [← h.1, h.2, neg_zero]
  obtain ⟨Φ, h₀, h₁⟩ := (SpaceDoubleTests.exists_homeomorph_iff hA).2 ⟨hi,
    (Homeomorph.neg ℝ).isClosedEmbedding.comp hi, eq_univ_of_forall fun y =>
      (le_total 0 y).imp (fun h => ⟨⟨y, h⟩, rfl⟩) fun h => ⟨⟨-y, neg_nonneg.2 h⟩, neg_neg y⟩, hxy⟩
  have h₀' (x : Ici (0 : ℝ)) : Φ (inl _ x) = x := congrFun h₀ x
  have h₁' (x : Ici (0 : ℝ)) : Φ (inr _ x) = -x := congrFun h₁ x
  refine ⟨Φ, fun x => ⟨h₀' x, h₁' x⟩, fun x hx => ?_⟩
  have hx' : (0 : ℝ) < x := lt_of_le_of_ne x.2 fun h => hx h.symm
  refine (LocalDegreeSanity.sign_change s _).1.congr ?_
  rw [h₀']
  filter_upwards [lt_mem_nhds hx'] with y hy
  rw [show Φ.symm y = inl _ ⟨y, hy.le⟩ from Φ.symm_apply_eq.2 (h₀' ⟨y, hy.le⟩).symm]
  exact h₁' ⟨y, hy.le⟩

end Published2.SpaceDoubleOrientedTests
