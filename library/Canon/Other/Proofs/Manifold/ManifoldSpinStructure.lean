import Canon.Other.Proofs.Lemmas.Manifold.Hurewicz
import Canon.Other.Proofs.Manifold.Orientation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Spin structures on oriented manifolds

A spin structure on an oriented `n`-manifold is a double cover of its space of positive frames
that is connected over each fibre if `n ≥ 2` and any double cover if `n = 1`, equivalently a class
in the first cohomology with coefficients `ℤ/2` of the frame space whose value on a full turn in a
plane is `1`, a condition that is empty if `n = 1`.

## Main definitions

* `Canon.PositiveFrames o n`: the space of positive frames;
* `Canon.ManifoldSpinStructure o n`: spin structures, with `twist` by a class of `H¹(M; ℤ/2)`.
-/

noncomputable section

open Module
open scoped Manifold

namespace Canon

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- An `n`-tuple of tangent vectors is a positive frame: they have one foot and form a positive
frame of the oriented tangent space there, which is of dimension `n`. -/
def IsPositiveTangentFrame (o : ManifoldOrientation I M) {n : ℕ}
    (e : Fin n → TangentBundle I M) : Prop :=
  ∃ (x : M) (h : finrank ℝ E = n), (∀ i, (e i).proj = x) ∧
    IsPositiveFrame (o.orient x) fun i => ((e (Fin.cast h i)).2 : E)

/-- The space of positive frames of an oriented `n`-manifold, inside the `n`-th power of its
tangent bundle. It is homotopy equivalent to the bundle of oriented orthonormal frames of any
metric. -/
abbrev PositiveFrames (o : ManifoldOrientation I M) (n : ℕ) : Type :=
  {e : Fin n → TangentBundle I M // IsPositiveTangentFrame o e}

/-- The foot of a positive frame of positive length. -/
def PositiveFrames.foot (o : ManifoldOrientation I M) (n : ℕ) [NeZero n] :
    C(PositiveFrames o n, M) :=
  ⟨fun e => (e.1 0).proj, (FiberBundle.continuous_proj E (TangentSpace I)).comp
    ((continuous_apply 0).comp continuous_subtype_val)⟩

/-- The class in singular homology of a closed curve, traversed once anticlockwise. -/
def closedCurveClass {X : Type} [TopologicalSpace X] (γ : C(Circle, X)) : singularHomology 1 X :=
  (Hurewicz.toHomology (γ 1)).hom (abelianizedClass (curveClass γ))

/-- A closed curve of frames is a full turn in a plane: all its frames have the foot of a frame
`e`, the first two vectors are those of `e` turned by the angle `t` and the others are fixed. -/
def IsPlaneTurn {o : ManifoldOrientation I M} {n : ℕ} [NeZero n]
    (γ : C(Circle, PositiveFrames o n)) : Prop :=
  ∃ e : PositiveFrames o n, ∀ (t : ℝ) (i : Fin n),
    ((γ (Circle.exp t)).1 i).proj = (e.1 i).proj ∧
      let v : Fin n → E := fun j => (e.1 j).2
      (((γ (Circle.exp t)).1 i).2 : E) =
        if i = 0 then Real.cos t • v 0 + Real.sin t • v 1
        else if i = 1 then -Real.sin t • v 0 + Real.cos t • v 1
        else v i

/-- A spin structure on an oriented `n`-manifold, up to isomorphism: the monodromy of a double
cover of the space of positive frames that restricts to each fibre as `Spin(n) → SO(n)`, as a
homomorphism from the first homology of that space to `ℤ/2` whose value on every full turn in a
plane is `1`.


-/
@[ext]
structure ManifoldSpinStructure (o : ManifoldOrientation I M) (n : ℕ) [NeZero n] where
  /-- The dimension is that of the manifold. -/
  finrank_eq : finrank ℝ E = n
  /-- The monodromy. -/
  monodromy : singularHomology 1 (PositiveFrames o n) →+ ZMod 2
  /-- The monodromy of a full turn in a plane is `1`. -/
  monodromy_planeTurn : ∀ γ : C(Circle, PositiveFrames o n),
    IsPlaneTurn γ → monodromy (closedCurveClass γ) = 1

/-- A full turn in a plane lies over a single point. -/
theorem IsPlaneTurn.foot_const {o : ManifoldOrientation I M} {n : ℕ} [NeZero n]
    {γ : C(Circle, PositiveFrames o n)} (h : IsPlaneTurn γ) :
    ∃ x, (PositiveFrames.foot o n).comp γ = ContinuousMap.const _ x := by
  obtain ⟨e, he⟩ := h
  refine ⟨(e.1 0).proj, ContinuousMap.ext fun z => ?_⟩
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  exact (he t 0).1

/-- The closed curve class is natural. -/
theorem singularHomologyMap_closedCurveClass {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) (γ : C(Circle, X)) :
    singularHomologyMap 1 f (closedCurveClass γ) = closedCurveClass (f.comp γ) := by
  rw [closedCurveClass, closedCurveClass, Hurewicz.toHomology_naturality]
  rfl

/-- The closed curve class of a constant curve vanishes. -/
theorem closedCurveClass_const {X : Type} [TopologicalSpace X] (x : X) :
    closedCurveClass (ContinuousMap.const Circle x) = 0 := by
  have h : curveClass (ContinuousMap.const Circle x) = 1 :=
    congrArg (Quotient.mk _) (Path.ext (funext fun _ => rfl))
  unfold closedCurveClass
  rw [h]
  exact map_zero _

/-- The action of a class in `H¹(M; ℤ/2)` on spin structures: the monodromy of a curve of frames
is increased by the value of the class on the curve of their feet.


-/
def ManifoldSpinStructure.twist {o : ManifoldOrientation I M} {n : ℕ} [NeZero n]
    (σ : ManifoldSpinStructure o n) (α : singularHomology 1 M →+ ZMod 2) :
    ManifoldSpinStructure o n where
  finrank_eq := σ.finrank_eq
  monodromy := σ.monodromy + α.comp (singularHomologyMap 1 (PositiveFrames.foot o n))
  monodromy_planeTurn γ hγ := by
    obtain ⟨x, hx⟩ := hγ.foot_const
    rw [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, σ.monodromy_planeTurn γ hγ,
      singularHomologyMap_closedCurveClass, hx, closedCurveClass_const, map_zero, add_zero]

end Canon
