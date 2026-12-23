import Canon.Published2.DehnTwist.Band

/-!
# Parallel copies of curves on a surface

A multicurve with multiplicities consists of several parallel copies of each curve of a system of
disjoint simple closed curves.  The copies of a curve are drawn side by side in an annular band
around it.

## Main definition

* `Published2.parallelCopies b n`: the multicurve of `n l` parallel copies of the core of each band
  `b l`.
-/

open scoped Manifold ContDiff
open Set

namespace Published2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S] {m : ℕ}

/-- The heights of the copies lie in the unit interval. -/
private theorem height_mem {n : ℕ} (k : Fin n) : ((k : ℝ) + 1) / (n + 1) ∈ Icc (0 : ℝ) 1 :=
  unitInterval.div_mem (by positivity) (by positivity)
    (by exact_mod_cast Nat.succ_le_succ k.isLt.le)

/-- The multicurve of `n l` *parallel copies* of each curve of a system of disjoint simple closed
curves on a surface.  The curves are the cores of the annular bands `b l`.  If the height of the
band `b l` is taken to be `n l + 1`, the copies are the circles at the integer heights `1, …, n l`.

Original citation: Farb, Margalit, A Primer on Mapping Class Groups.
See more: Martínez-Granado and Thurston, From curves to currents, arXiv:2004.01550
Convention: the bands may meet; for disjoint bands the copies are disjoint curves; a band has the height one, in which the copies of its curve are equally spaced; other positions give an isotopic multicurve. -/
noncomputable def parallelCopies (b : Fin m → DehnTwist.AnnularBand I S) (n : Fin m → ℕ) :
    C((Σ l, Fin (n l)) × Circle, S) where
  toFun p := b p.1.1 (p.2, ⟨(p.1.2 + 1) / (n p.1.1 + 1), height_mem p.1.2⟩)
  continuous_toFun := continuous_prod_of_discrete_left.2 fun p =>
    (b p.1).contMDiff.continuous.comp (Continuous.prodMk_left (Subtype.mk _ (height_mem p.2)))

end Published2
