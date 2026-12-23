/-
Tests for the cellular chains of a free abelian covering over the Laurent polynomials.
-/
import Canon.Published2.AbelianCovering.LaurentChains
import Canon.AlgebraicTopology.CellularBasis.Sanity
import Canon.Lemmas.CWComplex.CircleTorsion

/-!
# Tests for the cellular chains of a free abelian covering over the Laurent polynomials

* The variable `t_i` moves each lifted cell by the covering transformation `b i`.
* The matrices of the boundary maps are those of the complex over the group ring.
* For the line over the circle the boundary of the edge is `t - 1` times the vertex.
-/

namespace Published2.AbelianCoveringLaurentSanity

universe u v w

open CategoryTheory AlgebraicTopology Topology.CWComplex Published2.AbelianCovering

section General

variable {E X : Type u} [TopologicalSpace E] [TopologicalSpace X] [T2Space X]
  [Topology.CWComplex (Set.univ : Set X)] {p : E → X} {G : Type w} [AddCommGroup G] [AddAction G E]
  {ι : Type v}

/-- The vectors of the basis are the classes of the lifted cells, with their orientations. -/
theorem laurentBasis_apply (f : FundamentalFamily p) (hp : IsAddQuotientCoveringMap p G)
    (b : Module.Basis ι ℤ G) (o : ∀ n, cell (Set.univ : Set X) n → ℤˣ) (n : ℕ)
    (j : cell (Set.univ : Set X) n) :
    laurentBasis f hp b o n j = f.cellularBasis hp.toMultiplicative o n j :=
  restrictBasis_apply _ _ j

/-- **The action of the variables.** If a cell of one family is the translate of the cell of another
by the covering transformation `b i`, its class is `t_i` times the class of the other. -/
theorem variable_smul_laurentBasis (f f' : FundamentalFamily p) (hp : IsAddQuotientCoveringMap p G)
    (b : Module.Basis ι ℤ G) (o : ∀ n, cell (Set.univ : Set X) n → ℤˣ) (n : ℕ)
    (j : cell (Set.univ : Set X) n) (i : ι) (h : ∀ x, f'.lift n j x = b i +ᵥ f.lift n j x) :
    laurentBasis f' hp b o n j =
      (AddMonoidAlgebra.single (Finsupp.single i 1) 1 : AddMonoidAlgebra ℤ (ι →₀ ℤ)) •
        laurentBasis f hp b o n j := by
  have := hp.toMultiplicative.toContinuousConstSMul
  have h1 : f'.cellularBasis hp.toMultiplicative o n j =
      MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (b i)) •
        f.cellularBasis hp.toMultiplicative o n j := by
    have h2 : f'.lift n j = (Topology.RelCWComplex.smulMap (Multiplicative G)
        (Multiplicative.ofAdd (b i))).comp (f.lift n j) := ContinuousMap.ext h
    rw [CellularBasisSanity.cellularBasis_apply, CellularBasisSanity.of_smul_cellularBasis, h2]
  refine (restrictBasis_apply _ _ j).trans (h1.trans ?_)
  rw [← laurentEquiv_variable]
  exact congrArg (fun x => laurentEquiv b (AddMonoidAlgebra.single (Finsupp.single i 1) 1) • x)
    (restrictBasis_apply (laurentEquiv b) _ j).symm

/-- **The boundary maps.** The coefficients of the boundary of a chain are those over the group
ring. -/
theorem laurentBasis_repr_d (f : FundamentalFamily p) (hp : IsAddQuotientCoveringMap p G)
    (b : Module.Basis ι ℤ G) (o : ∀ n, cell (Set.univ : Set X) n → ℤˣ) (n : ℕ)
    (j : cell (Set.univ : Set X) (n + 1)) (k : cell (Set.univ : Set X) n) :
    laurentEquiv b ((laurentBasis f hp b o n).repr
      (((laurentComplex hp b).d (n + 1) n).hom (laurentBasis f hp b o (n + 1) j)) k) =
      (f.cellularBasis hp.toMultiplicative o n).repr
        (((coveringCellularChainComplex hp.toMultiplicative).d (n + 1) n).hom
          (f.cellularBasis hp.toMultiplicative o (n + 1) j)) k := by
  have h1 : ((laurentComplex hp b).d (n + 1) n).hom (laurentBasis f hp b o (n + 1) j) =
      ((coveringCellularChainComplex hp.toMultiplicative).d (n + 1) n).hom
        (f.cellularBasis hp.toMultiplicative o (n + 1) j) :=
    congrArg ((coveringCellularChainComplex hp.toMultiplicative).d (n + 1) n).hom
      (restrictBasis_apply (laurentEquiv b) _ j)
  rw [h1]
  exact restrictBasis_repr (laurentEquiv b) (f.cellularBasis hp.toMultiplicative o n) _ k

end General

section Circle

attribute [local instance] UnitAddCircle.cwComplex

variable {G : Type w} [AddCommGroup G] [AddAction G ℝ]

/-- **The circle.** Let an infinite cyclic group with generator `t` act on the line, `t` by the
translation by `1`.  Over `ℤ[t, t⁻¹]` the boundary of the edge `[0, 1]` of the line is `t - 1` times
the vertex `0`. -/
theorem d_edge (hp : IsAddQuotientCoveringMap ((↑) : ℝ → UnitAddCircle) G)
    (b : Module.Basis Unit ℤ G) (hb : ∀ x : ℝ, b () +ᵥ x = x + 1) :
    ((laurentComplex hp b).d 1 0).hom
      (laurentBasis (UnitAddCircle.fundamentalFamily 0 0) hp b 1 1 UnitAddCircle.edge) =
      (AddMonoidAlgebra.single (Finsupp.single () 1) 1 - 1 : AddMonoidAlgebra ℤ (Unit →₀ ℤ)) •
        laurentBasis (UnitAddCircle.fundamentalFamily 0 0) hp b 1 0 UnitAddCircle.vertex := by
  have := hp.toMultiplicative.toContinuousConstSMul
  have h1 := UnitAddCircle.d_equivariantCellClass_edgeLift_of_smul
    (fun g _ => hp.toMultiplicative.map_smul g) ℤ (Multiplicative.ofAdd (b ())) hb 0 0
  have h2 : (UnitAddCircle.fundamentalFamily 0 0).cellularBasis hp.toMultiplicative 1 1
      UnitAddCircle.edge = Topology.RelCWComplex.equivariantCellClass ℤ
        (Set.univ : Set UnitAddCircle) (Multiplicative G)
        (fun g _ => hp.toMultiplicative.map_smul g) 1 (UnitAddCircle.edgeLift 0) :=
    (CellularBasisSanity.cellularBasis_apply _ _ _ _ _).trans (one_smul _ _)
  have h3 : (UnitAddCircle.fundamentalFamily 0 0).cellularBasis hp.toMultiplicative 1 0
      UnitAddCircle.vertex = Topology.RelCWComplex.equivariantCellClass ℤ
        (Set.univ : Set UnitAddCircle) (Multiplicative G)
        (fun g _ => hp.toMultiplicative.map_smul g) 0 (UnitAddCircle.vertexLift 0) :=
    (CellularBasisSanity.cellularBasis_apply _ _ _ _ _).trans (one_smul _ _)
  rw [← h2, ← h3, sub_self, zpow_zero, map_one (MonoidAlgebra.of ℤ (Multiplicative G)),
    mul_one] at h1
  refine (congrArg ((coveringCellularChainComplex hp.toMultiplicative).d 1 0).hom
    (restrictBasis_apply (laurentEquiv b) _ _)).trans (h1.trans ?_)
  rw [← laurentEquiv_variable, ← map_one (laurentEquiv b), ← map_sub]
  exact congrArg
    (fun x => laurentEquiv b (AddMonoidAlgebra.single (Finsupp.single () 1) 1 - 1) • x)
    (restrictBasis_apply (laurentEquiv b) _ _).symm

/-- The group of the translations of the line by integers, for which the line is a covering of the
circle, has such a basis. -/
theorem exists_basis_translations :
    IsAddQuotientCoveringMap ((↑) : ℝ → UnitAddCircle) (AddSubgroup.zmultiples (1 : ℝ)) ∧
      ∃ b : Module.Basis Unit ℤ (AddSubgroup.zmultiples (1 : ℝ)), ∀ x : ℝ, b () +ᵥ x = x + 1 :=
  ⟨AddCircle.isAddQuotientCoveringMap_coe 1, exists_basis_zmultiples_one⟩

end Circle

end Published2.AbelianCoveringLaurentSanity
