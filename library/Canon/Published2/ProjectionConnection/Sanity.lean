/-
Tests of the projection connection.
-/
import Canon.Lemmas.Links2.ProjectionConnection.Trivial
import Canon.Published2.ProjectionConnection
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Tests of the projection connection

The maps of a direct summand give a smooth family of projections of the fibre of the trivial bundle.
The trivial bundle is a summand of itself, with the derivative as connection.  A line bundle over
the line in the plane with an oblique projection has a connection for which the constant sections
are not parallel.
-/

namespace Published2.ProjectionConnectionSanity

open Bundle ProjectionConnection
open scoped Manifold ContDiff

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The composition the other way round is a projection. -/
theorem incl_proj_incl_proj (S : Summand I F V W) (x : M) (w : W) :
    S.incl x (S.proj x (S.incl x (S.proj x w))) = S.incl x (S.proj x w) := by
  rw [S.proj_incl]

/-- The inclusion of every fibre is injective. -/
theorem incl_injective (S : Summand I F V W) (x : M) : Function.Injective (S.incl x) :=
  Function.LeftInverse.injective (S.proj_incl x)

/-- The projections depend smoothly on the point. -/
theorem contMDiff_projector (S : Summand I F V W) (w : W) :
    ContMDiff I 𝓘(ℝ, W) ∞ fun x => S.incl x (S.proj x w) :=
  S.contMDiff_incl.comp (S.contMDiff_proj.comp (contMDiff_id.prodMk contMDiff_const))

/-- In particular they depend continuously on the point, for a trivial line bundle in a trivial
plane bundle over the line. -/
theorem continuous_projector (S : Summand 𝓘(ℝ, ℝ) ℝ (Trivial ℝ ℝ) (ℝ × ℝ)) (w : ℝ × ℝ) :
    Continuous fun x => S.incl x (S.proj x w) :=
  (contMDiff_projector S w).continuous

/-- The connection of a trivial bundle as a summand of itself is the derivative. -/
theorem connection_id (s : M → F) (x : M) :
    connection (.ofTrivial (I := I) (fun _ => .id ℝ F) (fun _ => .id ℝ F) (fun _ _ => rfl)
      contMDiff_const contMDiff_const) s x = mvfderiv I s x := rfl

/-- The line bundle over the line with the fibre spanned by `(1, x)` in the plane, and the
projection along `(1, x - 1)`, has the connection `∇ s = s' + s`. -/
theorem exists_connection_line : ∃ S : Summand 𝓘(ℝ, ℝ) ℝ (Trivial ℝ ℝ) (ℝ × ℝ),
    (∀ x a, S.incl x a = (a, x * a)) ∧ ∀ s : ℝ → ℝ, Differentiable ℝ s → ∀ x : ℝ,
      connection S s x (1 : ℝ) = deriv s x + s x := by
  refine ⟨.ofTrivial (fun x => .inl ℝ ℝ ℝ + x • .inr ℝ ℝ ℝ)
    (fun x => (1 - x) • .fst ℝ ℝ ℝ + .snd ℝ ℝ ℝ) (fun x v => by simp; ring)
    (ContDiff.contMDiff (by fun_prop)) (ContDiff.contMDiff (by fun_prop)),
    fun x a => by simp [Summand.ofTrivial], fun s hs x => ?_⟩
  have h : HasDerivAt (fun y => (s y, y * s y)) (deriv s x, 1 * s x + x * deriv s x) x :=
    (hs x).hasDerivAt.prodMk ((hasDerivAt_id x).mul (hs x).hasDerivAt)
  have h1 : (fun y => (ContinuousLinearMap.inl ℝ ℝ ℝ + y • ContinuousLinearMap.inr ℝ ℝ ℝ) (s y)) =
      fun y => (s y, y * s y) := by ext <;> simp
  have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun y =>
      (ContinuousLinearMap.inl ℝ ℝ ℝ + y • ContinuousLinearMap.inr ℝ ℝ ℝ) (s y)) x (1 : ℝ) =
      (deriv s x, 1 * s x + x * deriv s x) := by
    rw [h1, mfderiv_eq_fderiv]
    exact (fderiv_apply_one_eq_deriv (𝕜 := ℝ) (F := ℝ × ℝ)).trans h.deriv
  refine (congrArg (fun p : ℝ × ℝ => (1 - x) * p.1 + p.2) h2).trans ?_
  ring

end

end Published2.ProjectionConnectionSanity
