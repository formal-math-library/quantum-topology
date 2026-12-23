import Canon.Topology.Homotopy.PathHomotopy
import Canon.Lemmas.FundamentalGroup.Circle
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Tests for homotopies of paths

A homotopy of paths is spelled out as a map of the square in the coordinates of the sources,
and as a family of paths with fixed end points.  The examples are the constant homotopy, the
linear homotopy in a real topological vector space and in a convex subset, and the product of
two homotopies.  Being homotopic is an equivalence relation on the paths between two points.
On the circle, the loop that runs once around and the constant loop are homotopic as maps of
the interval, but there is no homotopy of paths between them: the end points have to stay fixed.
-/

namespace Topology

namespace PathHomotopy

open unitInterval

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x₀ x₁ x₂ : X}

/-- A homotopy of paths is a homotopy of paths in the sense of Mathlib. -/
theorem eq_pathHomotopy (f₀ f₁ : Path x₀ x₁) : PathHomotopy f₀ f₁ = Path.Homotopy f₀ f₁ :=
  rfl

/-- Two paths are homotopic in the sense of Mathlib exactly when a homotopy of paths exists. -/
theorem homotopic_iff_nonempty (f₀ f₁ : Path x₀ x₁) :
    f₀.Homotopic f₁ ↔ Nonempty (PathHomotopy f₀ f₁) :=
  Iff.rfl

/-- The form of the sources: a homotopy of paths from `f₀` to `f₁` exists exactly when there is
a continuous map `F` of the square with `F (s, 0) = f₀ s`, `F (s, 1) = f₁ s`, `F (0, t) = x₀`
and `F (1, t) = x₁`, so that the paths `f_t = F (·, t)` all run from `x₀` to `x₁`. -/
theorem nonempty_iff_exists_square (f₀ f₁ : Path x₀ x₁) :
    Nonempty (PathHomotopy f₀ f₁) ↔ ∃ F : C(I × I, X), (∀ s, F (s, 0) = f₀ s) ∧
      (∀ s, F (s, 1) = f₁ s) ∧ ∀ t, F (0, t) = x₀ ∧ F (1, t) = x₁ := by
  constructor
  · rintro ⟨H⟩
    refine ⟨H.toContinuousMap.comp ⟨Prod.swap, continuous_swap⟩, fun s => H.apply_zero s,
      fun s => H.apply_one s, fun t => ⟨H.source t, H.target t⟩⟩
  · rintro ⟨F, h0, h1, hF⟩
    exact ⟨{ toContinuousMap := F.comp ⟨Prod.swap, continuous_swap⟩
             map_zero_left := h0
             map_one_left := h1
             prop' := fun t s hs => by
               rcases hs with rfl | rfl
               · exact (hF t).1.trans f₀.source.symm
               · exact (hF t).2.trans f₀.target.symm }⟩

/-- A homotopy of paths starts at the first path. -/
theorem apply_zero_left {f₀ f₁ : Path x₀ x₁} (H : PathHomotopy f₀ f₁) (s : I) :
    H (0, s) = f₀ s :=
  H.apply_zero s

/-- A homotopy of paths ends at the second path. -/
theorem apply_one_left {f₀ f₁ : Path x₀ x₁} (H : PathHomotopy f₀ f₁) (s : I) :
    H (1, s) = f₁ s :=
  H.apply_one s

/-- The starting point does not move during a homotopy of paths. -/
theorem apply_zero_right {f₀ f₁ : Path x₀ x₁} (H : PathHomotopy f₀ f₁) (t : I) :
    H (t, 0) = x₀ :=
  H.source t

/-- The end point does not move during a homotopy of paths. -/
theorem apply_one_right {f₀ f₁ : Path x₀ x₁} (H : PathHomotopy f₀ f₁) (t : I) :
    H (t, 1) = x₁ :=
  H.target t

/-- A homotopy of paths is a family `f_t` of paths from `x₀` to `x₁`, with `f_0 = f₀` and
`f_1 = f₁`, and `(s, t) ↦ f_t s` is continuous. -/
theorem exists_family {f₀ f₁ : Path x₀ x₁} (H : PathHomotopy f₀ f₁) :
    ∃ f : I → Path x₀ x₁, f 0 = f₀ ∧ f 1 = f₁ ∧ (∀ t s, f t s = H (t, s)) ∧
      Continuous fun p : I × I => f p.2 p.1 :=
  ⟨H.eval, H.eval_zero, H.eval_one, fun _ _ => rfl,
    H.continuous.comp continuous_swap⟩

/-- The constant homotopy of a path `f`, with `f_t = f` for all `t`. -/
theorem exists_const (f : Path x₀ x₁) : ∃ H : PathHomotopy f f, ∀ t s, H (t, s) = f s :=
  ⟨Path.Homotopy.refl f, fun _ _ => rfl⟩

/-- The linear homotopy: two paths `f₀`, `f₁` with the same end points in a real topological
vector space are joined by the homotopy of paths `f_t s = (1 - t) f₀ s + t f₁ s`. -/
theorem exists_linear {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] {a b : E} (f₀ f₁ : Path a b) :
    ∃ H : PathHomotopy f₀ f₁, ∀ t s : I, H (t, s) = (1 - (t : ℝ)) • f₀ s + (t : ℝ) • f₁ s :=
  ⟨{ toFun := fun p => (1 - (p.1 : ℝ)) • f₀ p.2 + (p.1 : ℝ) • f₁ p.2
     continuous_toFun := by fun_prop
     map_zero_left := fun s => by simp
     map_one_left := fun s => by simp
     prop' := fun t s hs => by
       rcases hs with rfl | rfl <;> simp [← add_smul] }, fun _ _ => rfl⟩

/-- The linear homotopy of two paths with the same end points in the Euclidean space `ℝⁿ`. -/
theorem exists_linear_euclidean (n : ℕ) {a b : EuclideanSpace ℝ (Fin n)} (f₀ f₁ : Path a b) :
    ∃ H : PathHomotopy f₀ f₁, ∀ t s : I, H (t, s) = (1 - (t : ℝ)) • f₀ s + (t : ℝ) • f₁ s :=
  exists_linear f₀ f₁

/-- The straight path `s ↦ s` from `0` to `1` in the real line. -/
def straight : Path (0 : ℝ) 1 where
  toFun s := s
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- The path `s ↦ s²` from `0` to `1` in the real line. -/
def square : Path (0 : ℝ) 1 where
  toFun s := (s : ℝ) ^ 2
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- A value: the linear homotopy of paths from `s ↦ s` to `s ↦ s²` in the real line passes
through `3 / 8` at time `1 / 2` and parameter `1 / 2`. -/
theorem exists_apply_half_half :
    ∃ H : PathHomotopy straight square,
      H (⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩) = 3 / 8 := by
  obtain ⟨H, hH⟩ := exists_linear straight square
  refine ⟨H, ?_⟩
  rw [hH]
  norm_num [straight, square]

/-- The linear homotopy in a convex subset `K` of a real topological vector space: two paths in
`K` with the same end points are joined by a homotopy of paths in `K` whose paths are
`f_t s = (1 - t) f₀ s + t f₁ s`. -/
theorem exists_linear_of_convex {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] {K : Set E} (hK : Convex ℝ K) {a b : K}
    (f₀ f₁ : Path a b) :
    ∃ H : PathHomotopy f₀ f₁,
      ∀ t s : I, (H (t, s) : E) = (1 - (t : ℝ)) • (f₀ s : E) + (t : ℝ) • (f₁ s : E) :=
  ⟨{ toFun := fun p => ⟨(1 - (p.1 : ℝ)) • (f₀ p.2 : E) + (p.1 : ℝ) • (f₁ p.2 : E),
       hK (f₀ p.2).2 (f₁ p.2).2 (sub_nonneg.2 p.1.2.2) p.1.2.1 (by ring)⟩
     continuous_toFun := by
       refine Continuous.subtype_mk ?_ _
       fun_prop
     map_zero_left := fun s => by ext; simp
     map_one_left := fun s => by ext; simp
     prop' := fun t s hs => by
       rcases hs with rfl | rfl <;> ext <;> simp [← add_smul] }, fun _ _ => rfl⟩

/-- The product of two homotopies of paths: if `F` deforms `f₀` into `f₁` and `G` deforms `g₀`
into `g₁`, where the `f`s end at the point at which the `g`s start, then there is a homotopy of
paths from the product `f₀ · g₀` to the product `f₁ · g₁` whose path at each time `t` is the
product of the path of `F` and the path of `G` at that time. -/
theorem exists_product {f₀ f₁ : Path x₀ x₁} {g₀ g₁ : Path x₁ x₂} (F : PathHomotopy f₀ f₁)
    (G : PathHomotopy g₀ g₁) :
    ∃ H : PathHomotopy (f₀.trans g₀) (f₁.trans g₁),
      ∀ t, H.eval t = (F.eval t).trans (G.eval t) := by
  refine ⟨F.hcomp G, fun t => ?_⟩
  ext s
  rfl

/-- Being joined by a homotopy of paths is an equivalence relation on the paths from `x₀` to
`x₁`. -/
theorem equivalence_nonempty :
    Equivalence fun f g : Path x₀ x₁ => Nonempty (PathHomotopy f g) :=
  ⟨fun f => ⟨Path.Homotopy.refl f⟩, fun ⟨H⟩ => ⟨H.symm⟩, fun ⟨F⟩ ⟨G⟩ => ⟨F.trans G⟩⟩

/-- A continuous map carries a homotopy of paths to a homotopy of the image paths. -/
theorem exists_map {f₀ f₁ : Path x₀ x₁} (H : PathHomotopy f₀ f₁) (g : C(X, Y)) :
    ∃ K : PathHomotopy (f₀.map g.continuous) (f₁.map g.continuous),
      ∀ t s, K (t, s) = g (H (t, s)) :=
  ⟨H.map g, fun _ _ => rfl⟩

/-- In a convex subset of a real topological vector space any two paths with the same end points
are joined by a homotopy of paths. -/
theorem nonempty_of_convex {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] {K : Set E} (hK : Convex ℝ K) {a b : K}
    (f₀ f₁ : Path a b) : Nonempty (PathHomotopy f₀ f₁) :=
  (exists_linear_of_convex hK f₀ f₁).nonempty

/-- On the circle there is no homotopy of paths between the loop that runs `k` times around and
the loop that runs `l` times around unless `k = l`. -/
theorem nonempty_circle_loop_iff (a : ℝ) (k l : ℤ) :
    Nonempty (PathHomotopy (Circle.loop a k) (Circle.loop a l)) ↔ k = l := by
  constructor
  · intro h
    have h1 := Circle.fundamentalGroupEquiv_loop a k
    have h2 := Circle.fundamentalGroupEquiv_loop a l
    rw [Path.Homotopic.Quotient.eq.2 h, h2] at h1
    exact (Multiplicative.ofAdd.injective h1).symm
  · rintro rfl
    exact ⟨Path.Homotopy.refl _⟩

/-- Every path is homotopic, as a map of the interval and with moving end point, to the constant
map at its starting point. -/
theorem homotopic_const (f : Path x₀ x₁) :
    f.toContinuousMap.Homotopic (ContinuousMap.const I x₀) :=
  ⟨{ toFun := fun p => f (σ p.1 * p.2)
     continuous_toFun := by fun_prop
     map_zero_left := fun s => by simp
     map_one_left := fun s => by simp }⟩

/-- The end points have to stay fixed: on the circle, the loop that runs once around and the
constant loop are homotopic as maps of the interval, but no homotopy of paths joins them. -/
theorem circle_loop_one_homotopic_and_isEmpty (a : ℝ) :
    (Circle.loop a 1).toContinuousMap.Homotopic (Path.refl (Circle.exp a)).toContinuousMap ∧
      IsEmpty (PathHomotopy (Circle.loop a 1) (Path.refl (Circle.exp a))) := by
  refine ⟨homotopic_const _, ⟨fun H => ?_⟩⟩
  have h0 : Circle.loop a 0 = Path.refl (Circle.exp a) := by
    ext t
    simp [Circle.loop]
  rw [← h0] at H
  exact one_ne_zero ((nonempty_circle_loop_iff a 1 0).1 ⟨H⟩)

end PathHomotopy

end Topology
