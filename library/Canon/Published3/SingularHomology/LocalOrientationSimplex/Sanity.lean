/-
Tests for singular simplices that represent a local orientation.
-/
import Canon.Published3.SingularHomology.LocalOrientationSimplex
import Canon.Lemmas.Links3.SingularHomology.LocalOrientationSimplex

/-!
# Singular simplices that represent a local orientation, tested

* At the level of chains: the boundary of the simplex misses the point `x`, and every chain whose
  boundary misses `x` is a multiple of the simplex, up to a boundary and a chain that misses `x`.
* An affine simplex of full dimension represents a local orientation at each of its interior points.
* The path that runs once round the circle represents one at every point, also at the point where it
  begins and ends; the path that runs twice round the circle represents none.
* A simplex of a manifold that misses `x` represents no local orientation at `x`, and the path from
  `0` to `1` in `[0, 1]` represents none at its end point `0`, where it is not a relative cycle.
-/

namespace Published3.LocalOrientationSimplexSanity

open AlgebraicTopology Module TopManifold

universe u

/-- The notion at the level of chains. -/
theorem representsLocalOrientation_iff_homologousRel {n : ℕ} {X : Type u} [TopologicalSpace X]
    (s : C(stdSimplex ℝ (Fin (n + 1)), X)) (x : X) :
    RepresentsLocalOrientation s x ↔
      singularChainBoundary X n (Finsupp.single (SingularSimplex.ofMap s) 1) ∈
          singularChainsIn X {x}ᶜ (n - 1) ∧
        ∀ z : singularChain X n, singularChainBoundary X n z ∈ singularChainsIn X {x}ᶜ (n - 1) →
          ∃ m : ℤ, HomologousRel {x}ᶜ z (Finsupp.single (SingularSimplex.ofMap s) m) :=
  and_congr_right fun h => by
    rw [← LocalOrientationSimplex.span_ofSimplex_eq_top_iff _ n s h]
    exact ⟨fun ⟨μ, hμ⟩ => hμ ▸ μ.span_eq_top, fun h' => ⟨⟨_, h'⟩, rfl⟩⟩

/-- An affine simplex of full dimension represents a local orientation at each interior point. -/
theorem representsLocalOrientation_affine {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {d : ℕ} (a : Fin (d + 2) → F) (w : Basis (Fin (d + 1)) ℝ F) (hw : ∀ i, w i = a i.succ - a 0)
    (t : stdSimplex ℝ (Fin (d + 2))) (ht : ∀ i, 0 < t i) :
    RepresentsLocalOrientation (SingularSimplex.affine a) (SingularSimplex.affine a t) := by
  have := w.finiteDimensional_of_finite
  have h := relativeHomology.bijective_smul_ofSimplex_affine ℤ a w hw ⟨t, ht, rfl⟩
  exact ⟨LocalOrientationSimplex.singularChainBoundary_affine_mem a w hw t ht,
    ⟨_, (span_singleton_eq_top_iff_bijective_smul h _).2 h⟩, rfl⟩

/-- The path that runs once round the circle represents a local orientation at every point. -/
theorem representsLocalOrientation_circle_one (x : UnitAddCircle) :
    RepresentsLocalOrientation (circleAffineSimplex ![0, 1]) x := by
  have h := LocalOrientationSimplex.singularChainBoundary_circle_mem 1 {x}ᶜ
  rw [Int.cast_one] at h
  exact ⟨h, ⟨_, LocalOrientationSimplex.span_ofSimplex_circle_one x⟩, rfl⟩

/-- The path that runs twice round the circle represents no local orientation. -/
theorem not_representsLocalOrientation_circle_two (x : UnitAddCircle) :
    ¬ RepresentsLocalOrientation (circleAffineSimplex ![0, 2]) x :=
  fun ⟨_, μ, hμ⟩ => LocalOrientationSimplex.span_ofSimplex_circle_two_ne x (hμ ▸ μ.span_eq_top)

/-- A simplex of a manifold that misses the point `x` represents no local orientation at `x`. -/
theorem not_representsLocalOrientation_of_forall_ne {X E : Type u} [TopologicalSpace X] [T1Space X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (e : OpenPartialHomeomorph X E)
    {x : X} (hx : x ∈ e.source) {n : ℕ} (hn : finrank ℝ E = n)
    (s : C(stdSimplex ℝ (Fin (n + 1)), X)) (hs : ∀ t, s t ≠ x) : ¬ RepresentsLocalOrientation s x :=
  fun ⟨_, μ, hμ⟩ =>
    LocalOrientationSimplex.span_ofSimplex_ne_of_forall_ne e hx hn s hs (hμ ▸ μ.span_eq_top)

/-- The path from `0` to `1` in the unit interval represents no local orientation at `0`: it is not
a cycle relative to `(0, 1]`. -/
theorem not_representsLocalOrientation_unitInterval :
    ¬ RepresentsLocalOrientation unitIntervalSimplex 0 :=
  fun h => LocalOrientationSimplex.singularChainBoundary_unitInterval_notMem h.1

end Published3.LocalOrientationSimplexSanity
