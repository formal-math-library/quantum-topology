import Canon.Lemmas.Links3.Topology.SeparatesComponent
import Canon.Published3.Topology.SeparatesComponent
import Canon.Topology.ThreeManifold.NonSeparatingSurface
import Canon.Topology.ThreeManifold.TwoSided
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Tests for subsets that separate the component that contains them
-/

namespace Published3.SeparatesComponentSanity

open Set Topology
open scoped Manifold

/-- The two sides of a surface: a compact connected surface with a bicollar `C` in a Hausdorff
space separates the component that contains it exactly when no connected set that avoids the
surface meets both the copy of the surface at level `1` of the bicollar and the copy at
level `-1`. -/
theorem separatesComponent_range_iff_of_bicollar {F M : Type*} [TopologicalSpace F]
    [CompactSpace F] [ConnectedSpace F] [TopologicalSpace M] [T2Space M] (f : C(F, M))
    (C : f.Bicollar) :
    SeparatesComponent (range f) ↔ ∀ T : Set M, IsPreconnected T → Disjoint T (range f) →
      (∃ x, C.toFun (x, 1) ∈ T) → ∀ x, C.toFun (x, -1) ∉ T :=
  separatesComponent_range_iff f C

/-- For a connected surface in a connected 3-manifold, to separate the component that contains it
is the opposite of being non-separating. -/
theorem separatesComponent_range_iff_not_isNonSeparatingSurface {F M : Type*}
    [TopologicalSpace F] [ConnectedSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
    [IsManifold (𝓡∂ 2) 1 F] [TopologicalSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [T2Space M] [SecondCountableTopology M]
    [IsManifold (𝓡∂ 3) 1 M] (f : C(F, M)) (hf : f.IsSurfaceIn) :
    SeparatesComponent (range f) ↔ ¬ f.IsNonSeparatingSurface := by
  have hne : (range f)ᶜ.Nonempty := by
    obtain ⟨x⟩ := hf.nonempty
    obtain ⟨U, -, hx, C, -, -, hC⟩ := hf.locallyBicollared x
    exact ⟨C (⟨x, hx⟩, 1), fun h => one_ne_zero (hC _ h)⟩
  have huniv : ∀ x : M, connectedComponent x \ range f = (range f)ᶜ := fun x => by
    rw [PreconnectedSpace.connectedComponent_eq_univ, compl_eq_univ_sdiff]
  simp only [SeparatesComponent, ContinuousMap.IsNonSeparatingSurface, huniv, hf, true_and,
    IsConnected, hne]
  refine ⟨fun h => ?_, fun h => ⟨isConnected_range f.continuous, fun _ _ => h⟩⟩
  obtain ⟨x⟩ := hf.nonempty
  exact h.2 (f x) ⟨x, rfl⟩

/-- Example: in the cylinder `F × ℝ` over a connected space, for instance over a 2-sphere, the
level `F × {0}` separates. -/
theorem separatesComponent_level (F : Type*) [TopologicalSpace F] [ConnectedSpace F] :
    SeparatesComponent {p : F × ℝ | p.2 = 0} := by
  have h : {p : F × ℝ | p.2 = 0} = univ ×ˢ {0} := by
    ext
    simp
  refine ⟨h ▸ isConnected_univ.prod isConnected_singleton, fun x _ hpre => ?_⟩
  rw [PreconnectedSpace.connectedComponent_eq_univ] at hpre
  have h2 := (hpre.image Prod.snd continuous_snd.continuousOn).ordConnected.out
    ⟨(x.1, -1), by simp, rfl⟩ ⟨(x.1, 1), by simp, rfl⟩
    (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Icc (-1) 1)
  obtain ⟨p, hp, hp'⟩ := h2
  exact hp.2 hp'

/-- Non-example: in the product of a connected space with a circle, for instance in `S² × S¹`, the
fibre over a point of the circle does not separate. -/
theorem not_separatesComponent_fibre (F : Type*) [TopologicalSpace F] [ConnectedSpace F] :
    ¬ SeparatesComponent {p : F × Circle | p.2 = 1} := by
  rintro ⟨⟨⟨x, hx⟩, -⟩, h⟩
  refine h x hx ?_
  have e : connectedComponent x \ {p : F × Circle | p.2 = 1} =
      univ ×ˢ (Circle.exp '' Ioo 0 (2 * Real.pi)) := by
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    ext ⟨y, u⟩
    simp only [mem_sdiff, mem_univ, true_and, mem_ofPred_eq, mem_prod, mem_image]
    constructor
    · intro hu
      have harg : Circle.exp (Complex.arg (u : ℂ)) = u := Circle.exp_arg u
      rcases lt_trichotomy (Complex.arg (u : ℂ)) 0 with h0 | h0 | h0
      · refine ⟨Complex.arg (u : ℂ) + 2 * Real.pi,
          ⟨by linarith [Complex.neg_pi_lt_arg (u : ℂ), Real.pi_pos], by linarith⟩, ?_⟩
        rw [Circle.exp_add_two_pi, harg]
      · exact absurd (by rw [← harg, h0, Circle.exp_zero]) hu
      · exact ⟨_, ⟨h0, by linarith [Complex.arg_le_pi (u : ℂ), Real.pi_pos]⟩, harg⟩
    · rintro ⟨t, ht, rfl⟩ h1
      obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h1
      have hn0 : (0 : ℝ) < n := by
        by_contra hn0
        nlinarith [ht.1, Real.pi_pos]
      have hn1 : (n : ℝ) < 1 := by
        by_contra hn1
        nlinarith [ht.2, Real.pi_pos]
      norm_cast at hn0 hn1
      omega
  rw [e]
  exact isPreconnected_univ.prod (isPreconnected_Ioo.image _ Circle.exp.continuous.continuousOn)

/-- Example: a point separates the real line. -/
theorem separatesComponent_zero_real : SeparatesComponent ({0} : Set ℝ) := by
  refine ⟨isConnected_singleton, fun x _ hpre => ?_⟩
  rw [PreconnectedSpace.connectedComponent_eq_univ] at hpre
  exact (hpre.ordConnected.out (x := -1) (y := 1) (by simp) (by simp)
    (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Icc (-1) 1)).2 rfl

/-- Non-example: two points of the line do not form a connected subset. -/
theorem not_separatesComponent_pair : ¬ SeparatesComponent ({0, 1} : Set ℝ) := by
  rintro ⟨h, -⟩
  have h2 := h.isPreconnected.ordConnected.out (x := 0) (y := 1) (by simp) (by simp)
    (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Icc 0 1)
  norm_num at h2

/-- Non-example: only the component that contains the subset counts. In a space of three isolated
points no point separates its component, although the other two points are a disconnected
complement. -/
theorem not_separatesComponent_three_points : ¬ SeparatesComponent ({0} : Set (Fin 3)) := by
  rintro ⟨-, h⟩
  refine h 0 rfl ?_
  rw [connectedComponent_eq_singleton, sdiff_self]
  exact isPreconnected_empty

end Published3.SeparatesComponentSanity
