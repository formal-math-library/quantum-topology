import Mathlib.Topology.Homotopy.Contractible
import Canon.Topology.Homotopy.Basic

universe u

namespace ContinuousMap

variable {X : Type u} [TopologicalSpace X]

/-- A map `r : X → A` onto a subspace `A ⊆ X` is a *retraction* if it restricts to the identity
on `A`: `r a = a` for all `a ∈ A`. Equivalently (Hatcher's formal viewpoint), `i ∘ r : X → X` is
an idempotent map with image `A`.

See more: Friedl, Algebraic Topology I–VI, §15.3, Definition; Adámek–Herrlich–Strecker, Abstract and
Concrete Categories.
Catalogue: ht-def-retraction. -/
def IsRetraction {A : Set X} (r : C(X, A)) : Prop :=
  ∀ a : A, r a = a

/-- A *deformation retraction* of `X` onto the subspace `A`: a family `f_t : X → X`, continuous
in `(t, x)`, with `f₀ = 1_X`, `f₁(X) ⊆ A` and `f_t|A = 1_A` for every `t`. It is recorded as the
final map `r = f₁ : X → A` and the homotopy rel `A` from `1_X` to `i ∘ r`.

See more: Friedl, Algebraic Topology I–VI, §18.3, Definition (2)–(3); Warner, Topics in Topology and
Homotopy Theory, arXiv:2007.02467; Rădulescu-Banu, Cofibrations in homotopy theory,
arXiv:math/0610009.
See more: May, A concise course in algebraic topology, §4.2, unnumbered, prose (p. 35).
See more: Stein, Modular forms: a computational approach, §A.3.6, unnumbered.
Catalogue: ht-def-deformation-retraction. -/
structure DeformationRetraction (A : Set X) where
  /-- The final stage `f₁`, as a map `r : X → A`. -/
  retraction : C(X, A)
  /-- The deformation `f_t`: a homotopy from `1_X` to `i ∘ r` that is the identity on `A` at
  every stage. -/
  homotopy : (ContinuousMap.id X).HomotopyRel (((ContinuousMap.id X).restrict A).comp retraction) A

end ContinuousMap

namespace Set

variable {X : Type u} [TopologicalSpace X]

/-- `X` *retracts onto* the subspace `A` (`A` is a *retract* of `X`): there is a retraction
`r : X → A`.

See more: Friedl, Algebraic Topology I–VI, §15.3, Definition; Adámek–Herrlich–Strecker, Abstract and
Concrete Categories.
Catalogue: ht-def-retraction. -/
def IsRetract (A : Set X) : Prop :=
  ∃ r : C(X, A), r.IsRetraction

/-- `X` *deformation retracts onto* the subspace `A` (`A` is a *deformation retract* of `X`):
there is a deformation retraction of `X` onto `A`.

See more: Friedl, Algebraic Topology I–VI, §18.3, Definition (2)–(3); Warner, Topics in Topology and
Homotopy Theory, arXiv:2007.02467; Rădulescu-Banu, Cofibrations in homotopy theory,
arXiv:math/0610009.
See more: May, A concise course in algebraic topology, §4.2, unnumbered, prose (p. 35).
See more: Stein, Modular forms: a computational approach, §A.3.6, unnumbered.
Catalogue: ht-def-deformation-retraction. -/
def IsDeformationRetract (A : Set X) : Prop :=
  Nonempty (ContinuousMap.DeformationRetraction A)

end Set
