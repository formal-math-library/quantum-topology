import Canon.Other.Proofs.Manifold.FirstHomology
import Canon.Other.Proofs.Manifold.Torsion.ChainComplex
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Topology.CWComplex.Classical.Finite
import Mathlib.Topology.Homotopy.Lifting

/-!
# The cellular chain complex of the maximal abelian covering

For a CW complex `X`, the cells of the maximal abelian covering give a complex of based free
modules over the group ring of `H₁(X)`. Its incidence coefficients are read in Mathlib's singular
chains, relative to the preimages of the skeleta.

## Main definitions

* `MaximalAbelianCover`: the covering with deck group the abelianised fundamental group.
* `CellLift`: a lift of a cell to the maximal abelian covering.
* `CellularChainComplex`: the based cellular chain complex of a maximal abelian covering.
-/

noncomputable section

namespace Canon

open AlgebraicTopology CategoryTheory Topology

/-! ### Singular chains -/

/-- The singular chain complex of a space with coefficients in a commutative ring. -/
abbrev singularChainsOver (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] :
    ChainComplex (ModuleCat.{0} R) ℕ :=
  ((singularChainComplexFunctor (ModuleCat.{0} R)).obj (ModuleCat.of R R)).obj (TopCat.of X)

/-- The singular chain given by one singular simplex with coefficient `1`. -/
def simplexChain (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] {n : ℕ}
    (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) : (singularChainsOver R X).X n :=
  ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := ModuleCat.of R R)
    ((TopCat.toSSetObjEquiv (TopCat.of X) (.op (SimplexCategory.mk n))).symm σ)).hom (1 : R)

/-- The singular chains of degree `n` all of whose simplices lie in a given subset. -/
def chainsSupportedIn (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] (n : ℕ) (A : Set X) :
    Submodule R ((singularChainsOver R X).X n) :=
  Submodule.span R (simplexChain R '' {σ | Set.range σ ⊆ A})

/-! ### The standard parametrisation of a cube by a simplex -/

/-- How far a point of the simplex is from its barycentre: `0` there, `1` on the boundary. -/
def simplexGauge (n : ℕ) (t : stdSimplex ℝ (Fin (n + 1))) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i : Fin (n + 1) => 1 - ((n : ℝ) + 1) * t.1 i

/-- The coordinates of a point of the simplex relative to the barycentre, leaving out the
coordinate of the first vertex. -/
def simplexOffset (n : ℕ) (t : stdSimplex ℝ (Fin (n + 1))) : Fin n → ℝ :=
  fun j => t.1 j.succ - ((n : ℝ) + 1)⁻¹

theorem simplexGauge_nonneg (n : ℕ) (t : stdSimplex ℝ (Fin (n + 1))) : 0 ≤ simplexGauge n t := by
  by_contra h
  have h' : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))), 1 < ((n : ℝ) + 1) * t.1 i := fun i hi => by
    have := Finset.le_sup' (fun i : Fin (n + 1) => 1 - ((n : ℝ) + 1) * t.1 i) hi
    rw [simplexGauge] at h
    linarith
  have := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty h'
  rw [← Finset.mul_sum, t.2.2] at this
  simp at this

theorem simplexGauge_le_one (n : ℕ) (t : stdSimplex ℝ (Fin (n + 1))) : simplexGauge n t ≤ 1 :=
  Finset.sup'_le _ _ fun i _ => by
    have : 0 ≤ ((n : ℝ) + 1) * t.1 i := mul_nonneg (by positivity) (t.2.1 i)
    linarith

theorem continuous_simplexGauge (n : ℕ) : Continuous (simplexGauge n) :=
  Continuous.finset_sup'_apply _ fun i _ =>
    continuous_const.sub (continuous_const.mul ((continuous_apply i).comp continuous_subtype_val))

theorem simplexGauge_eq_zero {n : ℕ} {t : stdSimplex ℝ (Fin (n + 1))}
    (h : simplexOffset n t = 0) : simplexGauge n t = 0 := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hj : ∀ j : Fin n, t.1 j.succ = ((n : ℝ) + 1)⁻¹ := fun j =>
    sub_eq_zero.mp (congrFun h j)
  have h0 : t.1 0 = ((n : ℝ) + 1)⁻¹ := by
    have hs := t.2.2
    rw [Fin.sum_univ_succ] at hs
    simp only [hj, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    field_simp at hs ⊢
    linarith
  have hall : ∀ i, t.1 i = ((n : ℝ) + 1)⁻¹ := Fin.cases h0 hj
  refine le_antisymm (Finset.sup'_le _ _ fun i _ => ?_) (simplexGauge_nonneg n t)
  rw [hall i, mul_inv_cancel₀ hpos.ne']
  simp

theorem div_norm_mul_norm_le {n : ℕ} (t : stdSimplex ℝ (Fin (n + 1))) :
    simplexGauge n t / ‖simplexOffset n t‖ * ‖simplexOffset n t‖ ≤ simplexGauge n t := by
  rcases (norm_nonneg (simplexOffset n t)).eq_or_lt with h | h
  · rw [← h]
    simpa using simplexGauge_nonneg n t
  · rw [div_mul_cancel₀ _ h.ne']

/-- The radial homeomorphism from the `n`-simplex, with its vertices in increasing order, onto
the cube `[-1, 1]ⁿ`, the closed unit ball of `ℝⁿ` for the maximum norm: the barycentre goes to
the centre, and the coordinates of the vertices other than the first give the directions. -/
def simplexToCube (n : ℕ) :
    C(stdSimplex ℝ (Fin (n + 1)), Metric.closedBall (0 : Fin n → ℝ) 1) where
  toFun t := ⟨(simplexGauge n t / ‖simplexOffset n t‖) • simplexOffset n t, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (simplexGauge_nonneg n t) (norm_nonneg _))]
    exact (div_norm_mul_norm_le t).trans (simplexGauge_le_one n t)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_iff_continuousAt.mpr fun t => ?_) _
    have hc : Continuous (simplexOffset n) := continuous_pi fun j =>
      ((continuous_apply j.succ).comp continuous_subtype_val).sub continuous_const
    by_cases h : simplexOffset n t = 0
    · have hle : ∀ s, ‖(simplexGauge n s / ‖simplexOffset n s‖) • simplexOffset n s‖
          ≤ simplexGauge n s := fun s => by
        rw [norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg (simplexGauge_nonneg n s) (norm_nonneg _))]
        exact div_norm_mul_norm_le s
      have hg : Filter.Tendsto (simplexGauge n) (nhds t) (nhds 0) := by
        rw [← simplexGauge_eq_zero h]
        exact (continuous_simplexGauge n).tendsto t
      rw [ContinuousAt, h, smul_zero]
      exact squeeze_zero_norm hle hg
    · exact (((continuous_simplexGauge n).continuousAt.div hc.norm.continuousAt
        (norm_ne_zero_iff.mpr h))).smul hc.continuousAt

/-! ### Cells and their lifts -/

variable {X : Type} [TopologicalSpace X] [CWComplex (Set.univ : Set X)]

variable (X) in
/-- The `n`-cells of the CW complex `X`. -/
abbrev Cell (n : ℕ) : Type := RelCWComplex.cell (Set.univ : Set X) n

/-- The characteristic map of a cell, on the closed cube. -/
def cellMap (n : ℕ) (a : Cell X n) : C(Metric.closedBall (0 : Fin n → ℝ) 1, X) :=
  ⟨_, (RelCWComplex.continuousOn (C := (Set.univ : Set X)) n a).domRestrict⟩

/-- The centre of a cell. -/
def cellCenter (n : ℕ) (a : Cell X n) : X :=
  cellMap n a ⟨0, Metric.mem_closedBall_self zero_le_one⟩

/-- The maximal abelian covering of a space at a base point: a connected covering on which
`H₁(X)`, the abelianised fundamental group, acts as the deck group, so that the lift of a loop
ends at the translate of its start by the class of the loop.


-/
structure MaximalAbelianCover (X : Type) [TopologicalSpace X] (x : X) where
  /-- The total space. -/
  Total : Type
  /-- The topology of the total space. -/
  [topology : TopologicalSpace Total]
  /-- The deck action of the first homology, written multiplicatively. -/
  [action : MulAction (Abelianization (FundamentalGroup X x)) Total]
  /-- The projection. -/
  proj : Total → X
  /-- The projection is the quotient covering map of the deck action. -/
  isQuotientCoveringMap : IsQuotientCoveringMap proj (Abelianization (FundamentalGroup X x))
  /-- The total space is path connected. -/
  pathConnected : PathConnectedSpace Total
  /-- Monodromy along a loop is the deck transformation of its class. -/
  monodromy_eq : ∀ (γ : FundamentalGroup X x) (e : proj ⁻¹' {x}),
    (isQuotientCoveringMap.isCoveringMap.monodromy γ e : Total) = Abelianization.of γ • (e : Total)

instance {X : Type} [TopologicalSpace X] {x : X} (P : MaximalAbelianCover X x) :
    TopologicalSpace P.Total :=
  P.topology

instance {X : Type} [TopologicalSpace X] {x : X} (P : MaximalAbelianCover X x) :
    MulAction (Abelianization (FundamentalGroup X x)) P.Total :=
  P.action

/-- A lift of a cell of `X` to the maximal abelian covering: a lift of its characteristic map.


-/
structure CellLift {x : X} (P : MaximalAbelianCover X x) (n : ℕ) (a : Cell X n) where
  /-- The lifted characteristic map. -/
  map : C(Metric.closedBall (0 : Fin n → ℝ) 1, P.Total)
  /-- It lies over the characteristic map. -/
  proj_map : ∀ v, P.proj (map v) = cellMap n a v

/-- The centre of a lifted cell. -/
def CellLift.center {x : X} {P : MaximalAbelianCover X x} {n : ℕ} {a : Cell X n}
    (L : CellLift P n a) : P.Total :=
  L.map ⟨0, Metric.mem_closedBall_self zero_le_one⟩

/-- The singular simplex of a lifted cell. -/
def CellLift.simplex {x : X} {P : MaximalAbelianCover X x} {n : ℕ} {a : Cell X n}
    (L : CellLift P n a) : C(stdSimplex ℝ (Fin (n + 1)), P.Total) :=
  L.map.comp (simplexToCube n)

namespace MaximalAbelianCover

variable {x : X} (P : MaximalAbelianCover X x)

/-- The singular chain obtained by applying an element of the group ring to a lifted cell: its
translates weighted with the coefficients. -/
def cellChain {n : ℕ} {a : Cell X n} (L : CellLift P n a)
    (c : MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x))) :
    (singularChainsOver ℤ P.Total).X n :=
  c.coeff.sum fun h m => m • simplexChain ℤ
    ((⟨fun e => h • e, P.isQuotientCoveringMap.toContinuousConstSMul.continuous_const_smul h⟩ :
      C(P.Total, P.Total)).comp L.simplex)

variable [T2Space X] in
/-- The part of the covering over the cells of dimension less than `n`. -/
def skeletonPreimage (n : ℕ) : Set P.Total :=
  P.proj ⁻¹' (RelCWComplex.skeletonLT (Set.univ : Set X) n : Set X)

end MaximalAbelianCover

variable [T2Space X]

/-- The cellular chain complex of the maximal abelian covering over `ℤ[H₁(X)]`, based by one
lift of each cell of `X`, with an order and orientations: the boundary of a lifted `(i+1)`-cell
agrees with the combination of lifted `i`-cells given by its column, modulo boundaries in the
preimage of the `i`-skeleton and chains in that of the `(i-1)`-skeleton.


-/
structure CellularChainComplex {x : X} (P : MaximalAbelianCover X x) where
  /-- The based chain complex over the group ring. -/
  complex : BasedChainComplex (MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)))
  /-- The order of the cells in each degree. -/
  order : ∀ i, Fin (complex.rank i) ≃ Cell X i
  /-- The orientations of the cells. -/
  orientation : ∀ i, Fin (complex.rank i) → ℤˣ
  /-- The fundamental family of lifted cells. -/
  lift : ∀ i j, CellLift P i (order i j)
  /-- The differential records the boundaries of the lifted cells. -/
  differential_spec : ∀ i (j : Fin (complex.rank (i + 1))),
    ∃ w ∈ chainsSupportedIn ℤ (i + 1) (P.skeletonPreimage (i + 1)),
      ((singularChainsOver ℤ P.Total).d (i + 1) i).hom
          ((orientation (i + 1) j : ℤ) • simplexChain ℤ (lift (i + 1) j).simplex)
        - ∑ k, (orientation i k : ℤ) • P.cellChain (lift i k) (complex.differential i k j)
        - ((singularChainsOver ℤ P.Total).d (i + 1) i).hom w
      ∈ chainsSupportedIn ℤ i (P.skeletonPreimage i)

variable {x : X} {P : MaximalAbelianCover X x}

/-- The cellular chain complex of `X` with real coefficients, based by the same cells with the
same order and orientations.

-/
def CellularChainComplex.realComplex (K : CellularChainComplex P) : BasedChainComplex ℝ :=
  K.complex.baseChange
    (MonoidAlgebra.lift ℤ ℝ (Abelianization (FundamentalGroup X x)) 1).toRingHom

end Canon
