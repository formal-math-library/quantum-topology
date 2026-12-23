/-
The connection of a vector bundle that is a direct summand of a trivial bundle.
-/
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic

/-!
# The projection connection

Let a vector bundle `V` be a direct summand of a trivial bundle: there are smooth bundle maps `J`
from `V` to the trivial bundle with fibre `W` and `L` back, with `L ∘ J = 1`.  A section `s` of `V`
becomes a function `J s` with values in `W`, and `∇ s = L (d (J s))` is a connection on `V`.

## Main definitions

* `Published2.ProjectionConnection.Summand I F V W`: the bundle `V` as a direct summand of the
  trivial bundle with fibre `W`.
* `Published2.ProjectionConnection.connection`: the connection `∇ s = L (d (J s))`.
-/

open Bundle
open scoped Manifold ContDiff

noncomputable section

namespace Published2.ProjectionConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] (V : M → Type*)
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] (W : Type*) [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- A vector bundle `V` over `M` **as a direct summand of the trivial bundle** with fibre `W`: a
smooth bundle map `incl` from `V` to the trivial bundle and a smooth bundle map `proj` back which is
a left inverse of it.

See more: standard notion (Crainic, Differential Geometry lecture notes (2016), Chapter 1: Vector bundles and
connections, Exercise 10 (after Narasimhan, Ramanan, 1961)) -/
structure Summand [VectorBundle ℝ F V] where
  /-- The inclusion of the fibres of `V` in `W`. -/
  incl (x : M) : V x →L[ℝ] W
  /-- The projection of `W` to the fibres of `V`. -/
  proj (x : M) : W →L[ℝ] V x
  proj_incl (x : M) (v : V x) : proj x (incl x v) = v
  contMDiff_incl : ContMDiff (I.prod 𝓘(ℝ, F)) 𝓘(ℝ, W) ∞ fun v : TotalSpace F V => incl v.1 v.2
  contMDiff_proj : ContMDiff (I.prod 𝓘(ℝ, W)) (I.prod 𝓘(ℝ, F)) ∞
    fun p : M × W => (⟨p.1, proj p.1 p.2⟩ : TotalSpace F V)

variable {I F V W} [VectorBundle ℝ F V]

/-- The **projection connection** of a direct summand of a trivial bundle: to differentiate a
section, include it in the trivial bundle, differentiate it there as a function, and project the
result back.

See more: standard notion (Crainic, Differential Geometry lecture notes (2016), Chapter 1: Vector bundles and
connections, Exercise 10 (after Narasimhan, Ramanan, 1961)) -/
def connection [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
    (S : Summand I F V W) : CovariantDerivative I F V where
  toFun s x := (S.proj x).comp (mvfderiv I (fun y => S.incl y (s y)) x)
  isCovariantDerivativeOnUniv := by
    have key {s : Π x, V x} {x : M} (hs : MDiffAt (T% s) x) :
        MDifferentiableAt I 𝓘(ℝ, W) (fun y => S.incl y (s y)) x :=
      ((S.contMDiff_incl _).mdifferentiableAt (by simp)).comp x hs
    exact {
      add := fun {s s' x} hs hs' _ => by
        have h : (fun y => S.incl y ((s + s') y)) = (fun y => S.incl y (s y)) +
            fun y => S.incl y (s' y) := funext fun y => map_add _ _ _
        rw [h, mvfderiv_add (key hs) (key hs'), ContinuousLinearMap.comp_add]
      leibniz := fun {s g x} hs hg _ => by
        have h : (fun y => S.incl y ((g • s) y)) = g • fun y => S.incl y (s y) :=
          funext fun y => map_smul _ _ _
        rw [h, mvfderiv_smul hg (key hs)]
        ext v
        simp [S.proj_incl] }

end Published2.ProjectionConnection
