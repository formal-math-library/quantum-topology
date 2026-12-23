/-
Finite quotients of finite-index subgroups of mapping class groups: statements.
-/
import Canon.GroupTheory.Involved
import Canon.Surface.ClosedOriented
import Canon.Surface.Homeotopy
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.Data.ZMod.Basic

/-!
# Finite groups involved in mapping class groups

Masbaum and Reid showed that in every genus at least one, every finite group is a quotient of a
subgroup of finite index of the mapping class group of the closed surface.  In genus at least
three the mapping class group itself maps onto `PSL(N, q)` for infinitely many `N` and, for each
of these, infinitely many primes `q`.
-/

open scoped Manifold ContDiff

namespace Surface

/-- **Theorem of Masbaum and Reid.**  Let `S` be a closed connected oriented surface of genus
`g ≥ 1`.  Every finite group is involved in the mapping class group of `S`: it is a quotient of
a subgroup of finite index of the group of orientation-preserving homeomorphisms modulo isotopy.

Catalogue: qt-thm-w-masbaumreid-every-finite-group-is-a-quotient-of
First proved or stated (we believe): Masbaum–Reid (2011), All finite groups are involved in the mapping class group.
See more: masbaum-reid-all-finite-groups p.2 -/
theorem isInvolved_homeoMod_of_finite
    {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] [T2Space S] {g : ℕ} (hg : 1 ≤ g) (Sg : ClosedOriented S g)
    (F : Type*) [Group F] [Finite F] :
    Group.IsInvolved F (HomeoMod Sg.orientation (∅ : Set S)) :=
  sorry

/-- **Theorem of Masbaum and Reid.**  Let `S` be a closed connected oriented surface of genus
`g ≥ 3`.  There is an infinite set of integers `N ≥ 2` such that, for each `N` in it, the
mapping class group of `S` has a surjective homomorphism onto `PSL(N, 𝔽_q)` for infinitely many
primes `q`.

Catalogue: qt-thm-w-masbaumreid-finite-index-subgroups-of-the-mappin
First proved or stated (we believe): Masbaum, Reid (2011), All finite groups are involved in the mapping class group; Funar (2011), Zariski density and finite quotients of mapping class groups [independently, similar results].
See more: masbaum-reid-all-finite-groups p.2 -/
theorem exists_infinite_surjective_projectiveSpecialLinearGroup
    {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] [T2Space S] {g : ℕ} (hg : 3 ≤ g) (Sg : ClosedOriented S g) :
    ∃ 𝒩 : Set ℕ, 𝒩.Infinite ∧ ∀ N ∈ 𝒩, 2 ≤ N ∧
      {q : ℕ | q.Prime ∧
        ∃ f : HomeoMod Sg.orientation (∅ : Set S) →*
          Matrix.ProjectiveSpecialLinearGroup (Fin N) (ZMod q),
            Function.Surjective f}.Infinite :=
  sorry

end Surface
