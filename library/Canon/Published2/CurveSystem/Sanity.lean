/-
Tests for non-separating systems of curves.
-/
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Topology.Separating
import Canon.Lemmas.Torus.MeridianMaximal
import Canon.Published2.CurveSystem
import Canon.Published2.NonseparatingCurve
import Canon.Surface.CutSystem
import Canon.Surface.HumphriesSystem

/-!
# Tests for `Published2.CurveSystem.IsNonseparatingIn`

* Example: a meridian of the torus.
* Non-examples: the same meridian in an annulus of the torus, and two parallel meridians.
* Properties: the empty system, and systems of one curve.
* Links: systems of one curve are the non-separating curves; on a closed surface of genus `g` a
  system of `g` curves in different isotopy classes is a cut system.
-/

namespace Published2.CurveSystem.Sanity

open Set
open scoped Manifold ContDiff

section General

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- Property. The system without curves is non-separating in the connected subsets. -/
theorem isNonseparatingIn_empty {V : Set S} (c : Empty → Circle → S) :
    IsNonseparatingIn J V c ↔ IsConnected V :=
  ⟨fun h => by simpa using h.isConnected_diff,
    fun h => ⟨nofun, nofun, nofun, by simpa using h⟩⟩

/-- Property. One curve is a non-separating system of the whole surface when it is a smooth
non-separating curve. -/
theorem isNonseparatingIn_unit {γ : Circle → S} :
    IsNonseparatingIn J univ (fun _ : Unit => γ) ↔
      Manifold.IsSmoothEmbedding (𝓡 1) J ∞ γ ∧ Surface.IsNonseparatingCurve (range γ) :=
  ⟨fun h => ⟨h.isSmoothEmbedding (), ⟨γ, (h.isSmoothEmbedding ()).isEmbedding, rfl⟩,
      by simpa [compl_eq_univ_sdiff, iUnion_const] using h.isConnected_diff⟩,
    fun h => ⟨fun _ => h.1, fun _ => subset_univ _, fun i j hij => absurd rfl hij,
      by simpa [compl_eq_univ_sdiff, iUnion_const] using h.2.2⟩⟩

/-- Link. On a closed connected orientable surface of genus `g` the classes of the curves of a
non-separating system of `g` curves form a cut system, when they are different. -/
theorem exists_cutSystem {g : ℕ} (hS : Surface.IsOfType S g 0 0) {c : Fin g → Circle → S}
    (h : IsNonseparatingIn J univ c) (hc : ∀ i, Surface.IsSimpleClosedCurve (range (c i)))
    (hg : Function.Injective fun i => Surface.CurveClass.mk (range (c i)) (hc i)) :
    ∃ s : Surface.CutSystem S g,
      s.curves = range fun i => Surface.CurveClass.mk (range (c i)) (hc i) :=
  ⟨⟨_, hS, by rw [← image_univ, ncard_image_of_injective _ hg]; simp,
    _, hc, fun i j hij => h.disjoint i j hij,
    by simpa [compl_eq_univ_sdiff] using h.isConnected_diff, rfl⟩, rfl⟩

end General

/-- Link. On a surface without boundary the non-separating systems of one curve are the
non-separating curves. -/
theorem isNonseparatingIn_unit_iff_exists {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Type*} [TopologicalSpace S] [ChartedSpace E S]
    [IsManifold 𝓘(ℝ, E) ∞ S] [T2Space S] {γ : Circle → S} :
    IsNonseparatingIn 𝓘(ℝ, E) univ (fun _ : Unit => γ) ↔
      ∃ a : NonseparatingCurve 𝓘(ℝ, E) S, a = γ := by
  rw [isNonseparatingIn_unit, Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)]
  refine ⟨fun ⟨⟨h, hi, hd⟩, hn⟩ => ⟨⟨γ, h, hi, hd, hn⟩, rfl⟩, ?_⟩
  rintro ⟨a, rfl⟩
  exact ⟨⟨a.contMDiff, a.injective, a.injective_mfderiv⟩, a.isNonseparatingCurve⟩

theorem range_meridian (u : Circle) : range (fun z : Circle => (z, u)) = univ ×ˢ {u} := by
  ext ⟨a, b⟩
  simp [eq_comm]

/-- Example. Each meridian is a non-separating system of the torus. -/
theorem isNonseparatingIn_meridian (u : Circle) :
    IsNonseparatingIn ((𝓡 1).prod (𝓡 1)) univ fun (_ : Unit) (z : Circle) => (z, u) :=
  isNonseparatingIn_unit.2 ⟨Torus.isSmoothEmbedding_prodMk_const u,
    ⟨_, (Torus.isSmoothEmbedding_prodMk_const u).isEmbedding, rfl⟩,
    range_meridian u ▸ Circle.isConnected_compl_univ_prod_singleton Circle u⟩

/-- Two meridians cut the torus in two pieces. -/
theorem not_isConnected_diff : ¬ IsConnected {p : Circle × Circle | p.2 ≠ 1 ∧ p.2 ≠ -1} := by
  intro h
  obtain ⟨p, ⟨hp, hp'⟩, h0⟩ := (h.isPreconnected.image (fun p => (p.2 : ℂ).im)
    (by fun_prop)).Icc_subset
    ⟨(1, ⟨-Complex.I, mem_sphere_zero_iff_norm.2 (by simp)⟩),
      by simp [Circle.ext_iff, Complex.ext_iff], rfl⟩
    ⟨(1, ⟨Complex.I, mem_sphere_zero_iff_norm.2 (by simp)⟩),
      by simp [Circle.ext_iff, Complex.ext_iff], rfl⟩ (show (0 : ℝ) ∈ _ by simp)
  have h1 : (p.2 : ℂ).im = 0 := h0
  have h2 := Circle.normSq_coe p.2
  rw [Complex.normSq_apply, h1, mul_zero, add_zero, mul_self_eq_one_iff] at h2
  rcases h2 with h2 | h2
  · exact hp (Circle.ext (Complex.ext h2 h1))
  · exact hp' (Circle.ext (Complex.ext (h2.trans (by simp)) (h1.trans (by simp))))

/-- Non-example. Two parallel meridians separate the torus. -/
theorem not_isNonseparatingIn_meridians :
    ¬ IsNonseparatingIn ((𝓡 1).prod (𝓡 1)) univ
      fun (i : Fin 2) (z : Circle) => (z, if i = 0 then (1 : Circle) else -1) := by
  intro h
  refine not_isConnected_diff ((congrArg IsConnected (Set.ext fun p => ?_)).mp h.isConnected_diff)
  simp [range_meridian]

/-- Non-example. A meridian separates the annulus that is the complement of another meridian, so it
is no non-separating system there. -/
theorem not_isNonseparatingIn_annulus :
    ¬ IsNonseparatingIn ((𝓡 1).prod (𝓡 1)) {p : Circle × Circle | p.2 ≠ 1}
      fun (_ : Unit) (z : Circle) => (z, (-1 : Circle)) := by
  intro h
  refine not_isConnected_diff ((congrArg IsConnected (Set.ext fun p => ?_)).mp h.isConnected_diff)
  simp [range_meridian]

/-- Non-example. A meridian is no system in another meridian, as it does not lie there. -/
theorem not_isNonseparatingIn_meridian :
    ¬ IsNonseparatingIn ((𝓡 1).prod (𝓡 1)) {p : Circle × Circle | p.2 = -1}
      fun (_ : Unit) (z : Circle) => (z, (1 : Circle)) := fun h => by
  have h1 : (1 : Circle) = -1 := h.range_subset () (mem_range_self 1)
  have h2 := congrArg (fun z : Circle => (z : ℂ).re) h1
  norm_num at h2

end Published2.CurveSystem.Sanity
