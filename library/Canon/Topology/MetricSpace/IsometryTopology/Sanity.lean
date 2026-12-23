/-
Tests of the compact-open topology on isometries.
-/
import Canon.Lemmas.Topology.MetricSpace.IsometryGroupTopology
import Canon.Topology.MetricSpace.IsometryTopology
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Isometry

/-!
# Tests of the compact-open topology on isometries

Isometries are equicontinuous, so the topology is the one of pointwise convergence.  It is
Hausdorff, inversion is continuous, translations and rotations depend continuously on their
parameters, and it is therefore not discrete.
-/

namespace IsometryEquiv.CompactOpenSanity

open Filter Topology

variable {X Y P : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [TopologicalSpace P]

/-- A family of isometries is continuous for this topology exactly when the image of each point
depends continuously on the parameter: the topology is that of pointwise convergence. -/
theorem continuous_iff_eval (g : P → X ≃ᵢ Y) :
    Continuous[_, compactOpenTopology X Y] g ↔ ∀ x, Continuous fun p => g p x := by
  rw [compactOpenTopology, continuous_induced_rng]
  constructor
  · exact fun h x => (continuous_eval_const (F := C(X, Y)) x).comp h
  · intro h
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    rw [continuous_iff_continuousAt]
    rintro ⟨p₀, x₀⟩
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    have h1 : Tendsto (fun q : P × X => dist q.2 x₀) (𝓝 (p₀, x₀)) (𝓝 0) :=
      (tendsto_iff_dist_tendsto_zero.1 (continuous_snd.tendsto (p₀, x₀)))
    have h2 : Tendsto (fun q : P × X => dist (g q.1 x₀) (g p₀ x₀)) (𝓝 (p₀, x₀)) (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.1 (((h x₀).comp continuous_fst).tendsto (p₀, x₀))
    refine squeeze_zero (fun _ => dist_nonneg) (fun q => ?_) (by simpa using h1.add h2)
    show dist (g q.1 q.2) (g p₀ x₀) ≤ _
    calc dist (g q.1 q.2) (g p₀ x₀)
        ≤ dist (g q.1 q.2) (g q.1 x₀) + dist (g q.1 x₀) (g p₀ x₀) := dist_triangle _ _ _
      _ = dist q.2 x₀ + dist (g q.1 x₀) (g p₀ x₀) := by rw [(g q.1).dist_eq]

/-- The translations of the line depend continuously on the translation length. -/
theorem continuous_translation :
    Continuous[_, compactOpenTopology ℝ ℝ] fun t : ℝ => IsometryEquiv.addRight t :=
  (continuous_iff_eval _).2 fun x => by simpa using continuous_id.const_add x

/-- The rotations of the plane depend continuously on the angle, although the rotated points do
not move uniformly little. -/
theorem continuous_rotation :
    Continuous[_, compactOpenTopology ℂ ℂ] fun θ : ℝ => (rotation (Circle.exp θ)).toIsometryEquiv := by
  refine (continuous_iff_eval _).2 fun z => ?_
  show Continuous fun θ : ℝ => (Circle.exp θ : ℂ) * z
  exact (continuous_subtype_val.comp Circle.exp.continuous).mul continuous_const

/-- The topology is not discrete: translations by small amounts tend to the identity. -/
theorem not_discreteTopology_real : ¬ @DiscreteTopology (ℝ ≃ᵢ ℝ) (compactOpenTopology ℝ ℝ) := by
  intro hd
  let T := compactOpenTopology ℝ ℝ
  let _ : TopologicalSpace (ℝ ≃ᵢ ℝ) := T
  have : DiscreteTopology (ℝ ≃ᵢ ℝ) := hd
  have hopen : IsOpen {t : ℝ | IsometryEquiv.addRight t = IsometryEquiv.addRight (0 : ℝ)} :=
    (isOpen_discrete {IsometryEquiv.addRight (0 : ℝ)}).preimage continuous_translation
  have hset : {t : ℝ | IsometryEquiv.addRight t = IsometryEquiv.addRight (0 : ℝ)} = {0} := by
    ext t
    refine ⟨fun h => ?_, fun h => by subst h; rfl⟩
    simpa using congrArg (fun g : ℝ ≃ᵢ ℝ => g 0) h
  rw [hset] at hopen
  exact not_isOpen_singleton (0 : ℝ) hopen

/-- Into a metric space the topology is Hausdorff. -/
theorem t2Space_isometryEquiv (X Y : Type*) [PseudoMetricSpace X] [MetricSpace Y] :
    @T2Space (X ≃ᵢ Y) (compactOpenTopology X Y) :=
  let := compactOpenTopology X Y
  T2Space.of_injective_continuous (f := fun g : X ≃ᵢ Y => (⟨g, g.continuous⟩ : C(X, Y)))
    (fun _ _ h => IsometryEquiv.ext fun x => DFunLike.congr_fun h x) continuous_induced_dom

/-- Inversion is continuous, so nothing is lost by using the topology of the maps alone. -/
theorem continuous_symm :
    Continuous[compactOpenTopology X Y, compactOpenTopology Y X]
      fun g : X ≃ᵢ Y => g.symm := by
  let := compactOpenTopology X Y
  refine (continuous_iff_eval _).2 fun y => ?_
  have hev : ∀ x : X, Continuous fun g : X ≃ᵢ Y => g x := (continuous_iff_eval (fun g => g)).1 continuous_id
  rw [continuous_iff_continuousAt]
  intro g₀
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have h0 : Tendsto (fun g : X ≃ᵢ Y => dist (g (g₀.symm y)) (g₀ (g₀.symm y))) (𝓝 g₀) (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.1 ((hev (g₀.symm y)).tendsto g₀)
  refine h0.congr fun g => ?_
  rw [g₀.apply_symm_apply, ← g.dist_eq (g.symm y) (g₀.symm y), g.apply_symm_apply, dist_comm]

/-- On a proper metric space the isometries form a topological group with a countable basis. -/
theorem isTopologicalGroup_and_secondCountable (Z : Type*) [MetricSpace Z] [ProperSpace Z] :
    @IsTopologicalGroup (Z ≃ᵢ Z) (compactOpenTopology Z Z) _ ∧
      @SecondCountableTopology (Z ≃ᵢ Z) (compactOpenTopology Z Z) :=
  ⟨isTopologicalGroup_compactOpen Z, secondCountableTopology_compactOpen Z⟩

end IsometryEquiv.CompactOpenSanity
