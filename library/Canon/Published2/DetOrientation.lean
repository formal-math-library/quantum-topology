/-
Orientations of the determinant lines of a family of linear operators.
-/
import Canon.InstantonFloer.Framing
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Orientations of the determinant lines of a family

Let `D p` be Fredholm operators that depend continuously on a point `p` of a space `P`.  Their
determinant lines form a real line bundle over `P`.  A framing of `D p`, which is a bijective
extension of `D p` by finitely many unknowns and equations, orients the line at `p`, and every
orientation of the line comes from a framing.  So an orientation of the line at `p` is a sign for
every framing of `D p`, and an orientation of the bundle is a family of such signs that is
continuous, that is transported into itself along all paths of `P`.

## Main definitions

* `Published2.DetOrientation.IsFredholmFamily D U0 T0 Q0`: the operators `D p` are Fredholm and
  depend continuously on `p`.
* `Published2.DetOrientation.IsOrientation D U0 T0 Q0 o`: the signs `o p b` of the framings `b` of
  the operators `D p` are an orientation of the determinant line bundle.
-/

open SingularInstanton Topology

namespace Published2.DetOrientation

/-- The operators `D p` are a **continuous family of Fredholm operators**, with the admitted
unknowns `U0`, right-hand sides `T0` and forms `Q0`.  Each of them is linear on the subspace `U0`,
with right-hand sides in the subspace `T0`, and near every point of `P` they have a framing in
common for which the solution of the extended equation depends continuously on the operator.

See more: bohn-intro-sw-3-manifolds p.139
Convention: wider than norm continuous families of bounded Fredholm operators of Hilbert spaces: linear operators on subspaces `U0`, `T0`; a framing gives them finite kernel and cokernel, and its solutions are continuous as tested by the forms in `Q0`, the bounded ones for Hilbert spaces. -/
structure IsFredholmFamily {P U T : Type*} [TopologicalSpace P] [AddCommGroup U] [Module ℝ U]
    [AddCommGroup T] [Module ℝ T] (D : P → U → T) (U0 : Set U) (T0 : Set T) (Q0 : Set (U → ℝ)) :
    Prop where
  /-- The operators are linear. -/
  isLinearOn : ∀ p, IsLinearOn (D p) U0 T0
  /-- They are Fredholm and depend continuously on the point. -/
  exists_framing : ∀ p, ∃ V ∈ 𝓝 p, ∃ g : Border U T, (∀ q ∈ V, g.IsFraming (D q) U0 T0 Q0) ∧
    ∀ f ∈ T0, ∀ y : Fin g.n → ℝ,
      ContinuousOn (fun q => (Border.solve (D q) U0 g.ψ g.Q g.M (f, y)).2) V ∧
        ∀ φ ∈ Q0, ContinuousOn (fun q => φ (Border.solve (D q) U0 g.ψ g.Q g.M (f, y)).1) V

/-- The signs `o p b` are an **orientation of the determinant line bundle** of the continuous family
of Fredholm operators `D p`.  The sign `o p b` says whether the framing `b` of `D p` gives the
chosen orientation of the determinant line of `D p` or the opposite one, and transport along a path
from `p` to `q` carries the chosen orientation at `p` to the chosen one at `q`.

See more: bohn-intro-sw-3-manifolds p.139
See more: standard textbooks
Convention: the base is locally path connected, so that a section is continuous if transport along paths keeps it; values of `o` on borders that are no framings have no meaning. -/
structure IsOrientation {P U T : Type*} [TopologicalSpace P] [LocallyPathConnectedSpace P]
    [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T] (D : P → U → T) (U0 : Set U)
    (T0 : Set T) (Q0 : Set (U → ℝ)) (o : P → Border U T → ℤ) : Prop
    extends IsFredholmFamily D U0 T0 Q0 where
  /-- Every framing has a sign. -/
  eq_one_or : ∀ p b, b.IsFraming (D p) U0 T0 Q0 → o p b = 1 ∨ o p b = -1
  /-- Framings at the ends of a path that differ by the sign `σ` after transport have signs that
  differ by `σ`. -/
  transport : ∀ (p q : P) (γ : Path p q) (b b' : Border U T) (σ : ℤ),
    b.IsFraming (D p) U0 T0 Q0 → b'.IsFraming (D q) U0 T0 Q0 →
      TransportSign (fun t => D (γ.extend t)) U0 T0 Q0 b b' σ → o q b' = σ * o p b

end Published2.DetOrientation
