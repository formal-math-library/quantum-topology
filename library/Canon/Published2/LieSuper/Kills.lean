/-
Elements of the spaces of Jacobi diagrams that a Lie superalgebra kills.
-/
import Canon.LieSuper.DiagramTensor

/-!
# Diagrams killed by a Lie superalgebra

A Lie superalgebra with an invariant form sends the Jacobi diagrams with `m` numbered legs to
tensors with `m` factors. It kills a combination of diagrams if all these tensors vanish on it, and
detects it otherwise. For `m = 3` this is used for the elements of Vogel's algebra `Λ`.

## Main definition

* `Published2.LieSuper.Kills g u`: the Lie superalgebra `g` kills the element `u`.
-/

namespace Published2.LieSuper

variable {k K : Type*} [CommRing k] [Field K] [Algebra k K] {L : Type*} [AddCommGroup L]
  [Module K L]

/-- The Lie superalgebra `g` **kills** the element `u` of the space of Jacobi diagrams with `m`
numbered legs modulo AS and IHX, if for every form `B` that metrizes `g` the tensor `T_g(u)`
vanishes. If `g` does not kill `u`, then `g` *detects* `u`.

See more: cdm-vassiliev-book p.225
Convention: every invariant form of g is tried, in the coordinates of every finite homogeneous basis, so that g kills everything if it has no such form or infinite dimension; the source has elements of Λ, the case m = 3. -/
def Kills (g : LieSuperalgebraB K L) {m : ℕ} (u : Jacobi.Space k (Fin m)) : Prop :=
  ∀ B : LinearMap.BilinForm K L, g.IsMetrized B →
    ∀ (d : ℕ) (b : g.HomogeneousBasis (Fin d)), g.diagramTensor k B b m u = 0

end Published2.LieSuper
