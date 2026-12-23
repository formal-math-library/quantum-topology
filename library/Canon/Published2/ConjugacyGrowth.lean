import Canon.Published2.WordLength
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Data.Real.Basic

/-!
# Growth of conjugacy classes and of loops under iteration

An endomorphism of a finitely generated group acts on the conjugacy classes, and under iteration
their lengths grow at most exponentially. For a self-map of a space the same holds for the free
loops: up to free homotopy they are the conjugacy classes of the fundamental group. For a
pseudo-Anosov homeomorphism of a surface the rate of this growth is the stretch factor.

## Main definitions

* `Published2.ConjugacyGrowthLE θ r`: every conjugacy class grows at most like `r ^ n`.
* `Published2.LoopGrowthLE f r`: every free loop grows at most like `r ^ n`.
-/

namespace Published2

/-- Under iteration of the endomorphism `θ` of a finitely generated group **every conjugacy class
grows at most like `r ^ n`**: for each element `g` there is a constant `C` such that the conjugacy
class of `θ ^ n g` has length at most `C * r ^ n`, for all `n`.

See more: standard textbooks
Convention: the lengths are those for one finite generating set; any other one changes them by a bounded factor only. -/
def ConjugacyGrowthLE {G : Type*} [Group G] (θ : G →* G) (r : ℝ) : Prop :=
  ∃ S : Set G, S.Finite ∧ Subgroup.closure S = ⊤ ∧ ∀ g : G, ∃ C : ℝ, ∀ n : ℕ, ∃ m : ℕ,
    conjugacyLength S (ConjClasses.mk (θ^[n] g)) ≤ m ∧ m ≤ C * r ^ n

/-- Under iteration of the continuous map `f` from the space `X` to itself **every free loop grows
at most like `r ^ n`**: for each loop `γ` there is a constant `C` such that `f ^ n ∘ γ` is freely
homotopic to a product of at most `C * r ^ n` generators of the fundamental group and their
inverses, for all `n`.

See more: standard textbooks
Convention: the generators are those of one finite generating set at one base point, and the free homotopy moves the end of the loop along a path to the base point; so `X` is path-connected with finitely generated fundamental group. -/
def LoopGrowthLE {X : Type*} [TopologicalSpace X] (f : C(X, X)) (r : ℝ) : Prop :=
  ∃ (x : X) (S : Set (FundamentalGroup X x)), S.Finite ∧ Subgroup.closure S = ⊤ ∧
    ∀ (y : X) (γ : Path y y), ∃ C : ℝ, ∀ n : ℕ, ∃ (p : Path (f^[n] y) x) (m : ℕ),
      wordLength S (FundamentalGroup.fundamentalGroupMulEquivOfPath p
        (.fromPath ⟦γ.map (f.continuous.iterate n)⟧)) ≤ m ∧ m ≤ C * r ^ n

end Published2
