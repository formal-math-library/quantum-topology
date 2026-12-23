/-
The union of two disjoint links.
-/
import Canon.Knot.Basic

/-!
# The union of two links

Two links in one manifold that have no point in common form a link together.

## Main definitions

* `Published3.linkUnion L L' h`: the union of the disjoint links `L` and `L'`, the components of
  `L` being numbered before those of `L'`.
-/

open scoped Manifold ContDiff

namespace Published3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {m n : ℕ}

/-- The **union** `L ∪ L'` of two links `L` and `L'` in the manifold `M` that have no point in
common, as one link with `m + n` components: the first `m` of them are the components of `L`, in
their order, and the last `n` the components of `L'`.  All components keep their parametrizations,
hence their orientations.

See more: standard textbooks
Convention: the components of `L` are numbered before those of `L'`. -/
def linkUnion (L : Knot.Link I M m) (L' : Knot.Link I M n) (h : Disjoint L.carrier L'.carrier) :
    Knot.Link I M (m + n) where
  isManifold := L.isManifold
  t2Space := L.t2Space
  toFun := Fin.append L L'
  contMDiff' := Fin.addCases (fun i => by rw [Fin.append_left]; exact L.contMDiff i)
    fun i => by rw [Fin.append_right]; exact L'.contMDiff i
  periodic' := Fin.addCases (fun i => by rw [Fin.append_left]; exact L.periodic i)
    fun i => by rw [Fin.append_right]; exact L'.periodic i
  mfderiv_ne_zero' := Fin.addCases (fun i => by rw [Fin.append_left]; exact L.mfderiv_ne_zero i)
    fun i => by rw [Fin.append_right]; exact L'.mfderiv_ne_zero i
  injective' i j s t hst := by
    have hne (a b s t) : L a s ≠ L' b t := fun e => Set.disjoint_left.1 h
      (Set.mem_iUnion.2 ⟨a, s, rfl⟩) (e ▸ Set.mem_iUnion.2 ⟨b, t, rfl⟩)
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [Fin.append_left, Fin.append_right] at hst
    · exact (L.injective hst).imp_left (congrArg _)
    · exact absurd hst (hne _ _ _ _)
    · exact absurd hst.symm (hne _ _ _ _)
    · exact (L'.injective hst).imp_left (congrArg _)

end Published3
