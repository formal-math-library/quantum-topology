import Canon.Subfactor.Witnesses.GroupVonNeumann
import Canon.VonNeumann.Hyperfinite
import Canon.Lemmas.VonNeumann.WeakClosure
import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Group von Neumann algebras that are not hyperfinite

A hyperfinite von Neumann algebra moves each vector inside a separable set. The von Neumann
algebra of a group `G` moves the basis vector of `ℓ²(G)` at the unit to every other basis vector,
and these are at distance at least one from each other, so the von Neumann algebra of an
uncountable group is not hyperfinite.

* `GroupVonNeumann.not_isHyperfinite_groupVN_top`: the von Neumann algebra of an uncountable
  group is not hyperfinite.
* `GroupVonNeumann.not_isHyperfinite_groupVN_perm_nat`: the von Neumann algebra of the group of
  all permutations of `ℕ`, a factor of type II₁, is not hyperfinite.
-/

namespace GroupVonNeumann

open scoped Cardinal

variable {G : Type*} [Group G]

/-- The von Neumann algebra of an uncountable group is not hyperfinite: it moves the basis vector
at the unit to all the basis vectors of `ℓ²(G)`, which do not lie in a separable set. -/
theorem not_isHyperfinite_groupVN_top [Uncountable G] :
    ¬ (groupVN (⊤ : Subgroup G)).IsHyperfiniteB := by
  rintro ⟨A, -, hfin, h⟩
  have hsep := WeakClosure.isSeparable_apply_closure
    (fun n => (A n).toSubalgebra.toSubmodule) hfin (delta (1 : G))
  obtain ⟨D, hDc, hD⟩ := hsep
  have hmem : ∀ g : G, delta g ∈ closure D := by
    intro g
    refine hD ⟨leftRegular G g, ?_, by rw [leftRegular_delta, mul_one]⟩
    have hg : ContinuousLinearMapWOT.ofCLM (leftRegular G g) ∈ ContinuousLinearMapWOT.ofCLM ''
        ((groupVN (⊤ : Subgroup G) : VonNeumannAlgebra (GroupL2 G)) :
          Set (GroupL2 G →L[ℂ] GroupL2 G)) :=
      ⟨_, leftRegular_mem_groupVN (Subgroup.mem_top g), rfl⟩
    rw [h] at hg
    exact hg
  have hex : ∀ g : G, ∃ d ∈ D, dist (delta g) d < 1 / 2 := fun g =>
    Metric.mem_closure_iff.1 (hmem g) (1 / 2) (by norm_num)
  choose d hdD hd using hex
  have hinj : Function.Injective fun g : G => (⟨d g, hdD g⟩ : D) := by
    intro g g' hgg
    by_contra hne
    have hdg : d g = d g' := congrArg Subtype.val hgg
    have h1 : dist (delta g) (delta g') < 1 := by
      have h2 := dist_triangle_right (delta g) (delta g') (d g)
      have h3 := hd g
      have h4 := hd g'
      rw [← hdg] at h4
      linarith
    have h5 : (1 : ℝ) ≤ dist (delta g) (delta g') := by
      rw [dist_eq_norm]
      have h6 := lp.norm_apply_le_norm (p := 2) (by norm_num) (delta g - delta g') g
      have h7 : (delta g - delta g') g = 1 := by
        rw [lp.coeFn_sub, Pi.sub_apply, delta_apply_self, delta_apply_ne hne, sub_zero]
      rwa [h7, norm_one] at h6
    linarith
  have := hDc.to_subtype
  exact not_countable hinj.countable

/-- The group of all permutations of `ℕ` is uncountable. -/
theorem uncountable_perm_nat : Uncountable (Equiv.Perm ℕ) := by
  rw [← Cardinal.aleph0_lt_mk_iff, Cardinal.mk_perm_eq_two_power, Cardinal.mk_nat]
  exact Cardinal.cantor _

/-- The von Neumann algebra of the group of all permutations of `ℕ`, a factor of type II₁, is
not hyperfinite. -/
theorem not_isHyperfinite_groupVN_perm_nat :
    ¬ (groupVN (⊤ : Subgroup (Equiv.Perm ℕ))).IsHyperfiniteB :=
  haveI := uncountable_perm_nat
  not_isHyperfinite_groupVN_top

end GroupVonNeumann
