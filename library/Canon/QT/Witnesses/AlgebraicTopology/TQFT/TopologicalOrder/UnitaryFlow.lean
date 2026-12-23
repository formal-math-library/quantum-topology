import Canon.AlgebraicTopology.TQFT.TopologicalOrder.UnitaryFlow
import Mathlib.Analysis.InnerProductSpace.l2Space

open scoped InnerProductSpace lp

noncomputable section

namespace QT.Witnesses.AlgebraicTopology.TQFT.TopologicalOrder.UnitaryFlow

open _root_.InnerProductSpace

variable {κ H : Type*} [Finite κ] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The column coarse-graining of a Hilbert basis on the strip `ℤ × κ`: the site over `n : ℤ` is
the span of the basis vectors `b (n, a)`, `a : κ`. -/
def columnCoarseGraining (b : HilbertBasis (ℤ × κ) ℂ H) : CoarseGraining ℤ H where
  site n := Submodule.span ℂ (Set.range fun a => b (n, a))
  isClosed_site n := by
    have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun a => b (n, a))) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
    exact Submodule.closed_of_finiteDimensional _
  orthogonalFamily := by
    intro i j hij v w
    refine Submodule.IsOrtho.inner_eq ?_ v.2 w.2
    rw [Submodule.isOrtho_span]
    rintro _ ⟨a, rfl⟩ _ ⟨c, rfl⟩
    exact b.orthonormal.2 (by simp [hij])
  top_le_iSup := by
    rw [Submodule.iSup_span]
    have : (⋃ n : ℤ, Set.range fun a => b (n, a)) = Set.range b := by
      ext x
      simp [Prod.exists]
    rw [this]
    exact b.dense_span.ge

/-- The column coarse-graining puts the states `b (n, a)`, `a : κ`, at the site `n`. -/
theorem mem_site_columnCoarseGraining (b : HilbertBasis (ℤ × κ) ℂ H) (n : ℤ) (a : κ) :
    b (n, a) ∈ (columnCoarseGraining b).site n :=
  Submodule.subset_span ⟨a, rfl⟩

/-- Kitaev's two-dimensional system collapsed onto a line (App. C.2): the ladder
`ℓ²(ℤ × Fin 2, ℂ)` with its standard Hilbert basis, coarse-grained into the columns over `ℤ`;
each site is two-dimensional. See more: kitaev-anyons, §C.2, prose, pdf p. 53. -/
def ladderCoarseGraining : CoarseGraining ℤ ℓ²(ℤ × Fin 2, ℂ) :=
  columnCoarseGraining (default : HilbertBasis (ℤ × Fin 2) ℂ ℓ²(ℤ × Fin 2, ℂ))

/-- Every site of the ladder coarse-graining holds two orthonormal states, so the sites are not
single basis lines. -/
theorem finrank_site_ladderCoarseGraining (n : ℤ) :
    Module.finrank ℂ (ladderCoarseGraining.site n) = 2 := by
  have hli : LinearIndependent ℂ fun a : Fin 2 =>
      (default : HilbertBasis (ℤ × Fin 2) ℂ ℓ²(ℤ × Fin 2, ℂ)) (n, a) :=
    ((default : HilbertBasis (ℤ × Fin 2) ℂ ℓ²(ℤ × Fin 2, ℂ)).orthonormal.comp _
      (fun a c h => by simpa using h)).linearIndependent
  change Module.finrank ℂ (Submodule.span ℂ (Set.range fun a : Fin 2 =>
    (default : HilbertBasis (ℤ × Fin 2) ℂ ℓ²(ℤ × Fin 2, ℂ)) (n, a))) = 2
  rw [finrank_span_eq_card hli, Fintype.card_fin]

end QT.Witnesses.AlgebraicTopology.TQFT.TopologicalOrder.UnitaryFlow

