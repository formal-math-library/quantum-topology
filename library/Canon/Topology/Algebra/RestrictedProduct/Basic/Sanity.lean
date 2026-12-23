import Canon.Topology.Algebra.RestrictedProduct.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Instances.Int

open Filter Topology Set

namespace RestrictedProductBasic.Sanity

/-- Concrete computation: the balls of radius `1 / (n + 1)` form a fundamental system of
neighbourhoods of `0` in `ℝ`. Catches a reading requiring the family to consist of all
neighbourhoods, or to be uncountable. Catalogue: nt-def-neighbourhood-basis. -/
theorem hasBasis_ball_inv_nat_succ :
    (𝓝 (0 : ℝ)).HasBasis (fun _ => True) fun n : ℕ => Metric.ball 0 (1 / ((n : ℝ) + 1)) :=
  Metric.nhds_basis_ball_inv_nat_succ

/-- Degenerate case: in a discrete space the singleton `{x}` alone is a fundamental system of
neighbourhoods of `x`. Catches a reading requiring the members to be distinct from `{x}` or the
family to be infinite. Catalogue: nt-def-neighbourhood-basis. -/
theorem hasBasis_singleton_int (x : ℤ) :
    (𝓝 x).HasBasis (fun _ : Unit => True) fun _ => ({x} : Set ℤ) := by
  rw [nhds_discrete]
  exact hasBasis_pure x

/-- Non-instance: the one-member family `{{0}}` is not a fundamental system of neighbourhoods of
`0` in `ℝ`, since `{0}` is not a neighbourhood. Catches a reading dropping the condition that the
members be neighbourhoods (keeping only "every neighbourhood contains a member").
Catalogue: nt-def-neighbourhood-basis. -/
theorem not_hasBasis_singleton_zero :
    ¬ (𝓝 (0 : ℝ)).HasBasis (fun _ : Unit => True) fun _ => ({0} : Set ℝ) := by
  intro h
  have h0 : ({0} : Set ℝ) ∈ 𝓝 (0 : ℝ) := h.mem_of_mem (i := ()) trivial
  exact not_isOpen_singleton (0 : ℝ) <| (isOpen_singleton_iff_nhds_eq_pure _).mpr
    (le_antisymm (le_pure_iff.mpr h0) (pure_le_nhds _))

/-- Characterisation: every projection of the product is continuous. Catches a topology finer
than none but missing continuity of the coordinate maps (e.g. the cofinite or indiscrete-
coordinate readings). Catalogue: nt-def-product-topology. -/
theorem continuous_eval (n : ℕ) : Continuous fun x : ℕ → ℝ => x n :=
  continuous_apply n

/-- Non-instance: the box `Π n, (-1, 1)` in `ℕ → ℝ` is not open (an open set constrains only
finitely many coordinates). Catches the box topology, where every `Π U_i` is open.
Catalogue: nt-def-product-topology. -/
theorem not_isOpen_box : ¬ IsOpen (univ.pi fun _ : ℕ => Ioo (-1 : ℝ) 1) := by
  intro h
  obtain ⟨I, u, hI, hsub⟩ := isOpen_pi_iff.mp h 0 (by simp)
  obtain ⟨m, hm⟩ := I.exists_notMem
  have hx : Function.update (0 : ℕ → ℝ) m 2 ∈ (I : Set ℕ).pi u := by
    intro i hi
    have hne : i ≠ m := fun h => hm (h ▸ hi)
    simpa [Function.update_of_ne hne] using (hI i hi).2
  have := (hsub hx) m (mem_univ m)
  norm_num at this

/-- Degenerate case: over a one-point index the product topology is that of the factor (the
evaluation map is a homeomorphism). Catches a product topology that is not the factor topology
for a single factor. Catalogue: nt-def-product-topology. -/
theorem isHomeomorph_eval_unit : IsHomeomorph fun x : Unit → ℝ => x () :=
  (Homeomorph.funUnique Unit ℝ).isHomeomorph

/-- Concrete computation: the sequence `(1, 0, 0, …)` lies in `Πʳ n, [ℤ, {0}]`. Catches a carrier
requiring `x n ∈ A n` for every `n` (the full product `Π A n`).
Catalogue: nt-con-restricted-product. -/
theorem single_mem :
    ∀ᶠ n in cofinite, (Pi.single 0 1 : ℕ → ℤ) n ∈ ({0} : Set ℤ) := by
  rw [eventually_cofinite]
  refine (finite_singleton 0).subset fun n hn => ?_
  by_contra h
  exact hn (by simp [show n ≠ 0 from h])

/-- Non-instance: the constant sequence `1` does not lie in `Πʳ n, [ℤ, {0}]`. Catches a carrier
equal to the full product `Π R n`, or using a filter other than the cofinite one (e.g. `⊥`).
Catalogue: nt-con-restricted-product. -/
theorem not_const_one_mem :
    ¬ ∀ᶠ n in cofinite, (fun _ : ℕ => (1 : ℤ)) n ∈ ({0} : Set ℤ) := by
  rw [eventually_cofinite]
  simpa using infinite_univ (α := ℕ)

/-- Degenerate case: for a finite index every family lies in the restricted product, which is
the full product. Catches a carrier requiring `x i ∈ A i` for all `i`.
Catalogue: nt-con-restricted-product. -/
theorem eventually_mem_of_finite {n : ℕ} (A : Fin n → Set ℤ) (x : Fin n → ℤ) :
    ∀ᶠ i in cofinite, x i ∈ A i := by
  simp [cofinite_eq_bot]

/-- Characterisation: in `Πʳ n, [ℤ, {0}]` the subset `Π n, {0}` (the zero family) is open.
Catches the subspace topology from `Π n, ℤ`, in which an open set only constrains finitely many
coordinates, so this set (a point) is not open. Catalogue: nt-con-restricted-product. -/
theorem isOpen_forall_eq_zero :
    IsOpen {f : RestrictedProduct (fun _ : ℕ => ℤ) (fun _ => ({0} : Set ℤ)) cofinite |
      ∀ n, f.1 n ∈ ({0} : Set ℤ)} :=
  RestrictedProduct.isOpen_forall_mem fun _ => isOpen_discrete _

end RestrictedProductBasic.Sanity
