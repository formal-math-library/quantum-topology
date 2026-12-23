import Canon.Braid.PlaneConfiguration
import Canon.Topology.ConfigurationSpace.Maps
import Canon.Topology.FiberBundle.Classical
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.GroupTheory.Index
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# Fibrations and coverings of configuration spaces

The fibre bundles of Fadell and Neuwirth that forget some points of a configuration on a manifold,
the covering of the unordered configurations of the plane by the ordered ones, and the vanishing
of the higher homotopy groups of the ordered configurations of the plane.

Here `TopCat.configurationSpace (Fin j) X` is the space of `j`-tuples of pairwise distinct points
of `X` and the group structure on a fundamental group is Mathlib's, in which the right factor of a
product runs first.
-/

open Function Set

namespace Canon.Port

universe u

/-- **Fadell–Neuwirth fibrations.** Let `M` be a connected Hausdorff space locally homeomorphic to
open subsets of `ℝᵏ`, with `k ≥ 2`, let `r ≤ n`, and let `Q` be the set of the `m` distinct points
`q`. On the configurations of `n` points of `Qᶜ`:
* keeping the first `r` points is a fibre bundle, whose fibre is the space of configurations of
  `n - r` points off `Q` and `A`, for any set `A` of `r` points of `Qᶜ`;
* if `n > 1`, keeping the first point is a fibre bundle, whose fibre is the space of
  configurations of `n - 1` points off `Q` and `a`, for any point `a` of `Qᶜ`;
* if moreover `m ≥ 1`, keeping the first point has a continuous section.

Catalogue: qt-thm-w-ref-add-fadellneuwirthfibration -/
theorem fadellNeuwirth_fibration {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    {k : ℕ} (hk : 2 ≤ k)
    (hM : ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∃ V : Set (EuclideanSpace ℝ (Fin k)), IsOpen V ∧ Nonempty (U ≃ₜ V))
    {m n r : ℕ} (hr : r ≤ n) (q : Fin m → M) (hq : Injective q) :
    (∀ A : Set M, A ⊆ (range q)ᶜ → A.Finite → A.ncard = r →
      Bundle.IsFiberBundle (TopCat.configurationSpace (Fin (n - r)) ↥(range q ∪ A)ᶜ)
        (fun p : TopCat.configurationSpace (Fin n) ↥(range q)ᶜ =>
          (⟨p.1 ∘ Fin.castLE hr, p.2.comp (Fin.castLE_injective hr)⟩ :
            TopCat.configurationSpace (Fin r) ↥(range q)ᶜ))) ∧
      ∀ hn : 1 < n,
        (∀ a : ↥(range q)ᶜ,
          Bundle.IsFiberBundle (TopCat.configurationSpace (Fin (n - 1)) ↥(range q ∪ {a.1})ᶜ)
            (fun p : TopCat.configurationSpace (Fin n) ↥(range q)ᶜ => p.1 ⟨0, by omega⟩)) ∧
        (1 ≤ m → ∃ s : ↥(range q)ᶜ → TopCat.configurationSpace (Fin n) ↥(range q)ᶜ,
          Continuous s ∧ ∀ x, (s x).1 ⟨0, by omega⟩ = x) := sorry

/-- **The covering by ordered configurations.** Let `n ≥ 1`, let `π` send an ordered
configuration of `n` points of `ℂ` to the unordered one, based at `(1, …, n)`, and let a
permutation `g` act by `(g • x) k = x (g⁻¹ k)`. Then:
* `π` is a covering map with connected source;
* it is invariant under the action, which is transitive on each fibre, and every homeomorphism
  over `π` is the action of exactly one permutation;
* each fibre has `n!` points;
* `π` is injective on fundamental groups, with image of index `n!`;
* a homomorphism onto the permutations sends the half twists to the adjacent transpositions, has
  this image as kernel, and says where lifts of loops end.

Catalogue: qt-thm-w-ref-add-purebraidcovering -/
theorem pureBraid_covering {n : ℕ} (hn : 1 ≤ n) :
    let π : C(TopCat.configurationSpace (Fin n) ℂ, UnorderedConfigurationSpace (Fin n) ℂ) :=
      ⟨fun w => Quot.mk _ w, continuous_quot_mk⟩
    let act : Equiv.Perm (Fin n) → TopCat.configurationSpace (Fin n) ℂ →
        TopCat.configurationSpace (Fin n) ℂ :=
      fun g x => ⟨x.1 ∘ ⇑g⁻¹, x.2.comp g⁻¹.injective⟩
    (IsCoveringMap π ∧ ConnectedSpace (TopCat.configurationSpace (Fin n) ℂ)) ∧
      ((∀ g x, π (act g x) = π x) ∧ (∀ x y, π x = π y → ∃ g, act g x = y) ∧
        ∀ h : TopCat.configurationSpace (Fin n) ℂ ≃ₜ TopCat.configurationSpace (Fin n) ℂ,
          (∀ x, π (h x) = π x) → ∃! g, ∀ x, h x = act g x) ∧
      (∀ b, Nat.card ↥(π ⁻¹' {b}) = n.factorial) ∧
      (Injective (FundamentalGroup.map π (Braid.orderedBase n)) ∧
        (FundamentalGroup.map π (Braid.orderedBase n)).range.index = n.factorial) ∧
      ∃ φ : FundamentalGroup (UnorderedConfigurationSpace (Fin n) ℂ) (Braid.planeBase n) →*
          Equiv.Perm (Fin n),
        Surjective φ ∧
        (∀ j : Fin (n - 1),
          φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Braid.halfTwistLoop j))) =
            Equiv.swap ⟨j, by omega⟩ ⟨j + 1, by omega⟩) ∧
        φ.ker = (FundamentalGroup.map π (Braid.orderedBase n)).range ∧
        ∀ (γ : Path (Braid.planeBase n) (Braid.planeBase n))
          (y : TopCat.configurationSpace (Fin n) ℂ) (δ : Path (Braid.orderedBase n) y),
          (∀ t, π (δ t) = γ t) → ∀ k, y.1 k = (Braid.orderedBase n).1
            (φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) k) := sorry

/-- **Ordered configurations of the plane are aspherical.** If `M` is homeomorphic to the plane,
`n ≥ 1` and `i ≥ 2`, the `i`-th homotopy group of the ordered configurations of `n` points of
`M` is trivial at every base point.

Catalogue: qt-thm-w-ref-add-orderedconfigurationaspherical -/
theorem orderedConfiguration_aspherical {M : Type u} [TopologicalSpace M]
    (hM : Nonempty (M ≃ₜ EuclideanSpace ℝ (Fin 2))) {n i : ℕ} (hn : 1 ≤ n) (hi : 2 ≤ i)
    (x : TopCat.configurationSpace (Fin n) M) :
    Subsingleton (HomotopyGroup (Fin i) (TopCat.configurationSpace (Fin n) M) x) := sorry

end Canon.Port
