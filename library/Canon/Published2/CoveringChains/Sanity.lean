/-
Tests for the change of coefficients in the cellular chains of a covering.
-/
import Canon.Lemmas.CWComplex.CellularBasis
import Canon.Lemmas.CWComplex.CellularCoefficientChange
import Canon.Lemmas.CWComplex.CircleChain
import Canon.Lemmas.CWComplex.CircleCovering
import Canon.Published2.CoveringChains

/-!
# Tests for the change of coefficients of covering chains
-/

namespace Published2.CoveringChainsSanity

open AlgebraicTopology CoveringChains Set Topology.RelCWComplex

universe u u' v v' w

section General

variable {R : Type v} {S : Type v'} [CommRing R] [CommRing S] (ρ : R →+* S) {E : Type u}
  {X : Type u'} [TopologicalSpace E] [TopologicalSpace X] [T2Space X] {p : E → X} {C D : Set X}
  [Topology.RelCWComplex C D] {G : Type w} [Group G] [MulAction G E] [ContinuousConstSMul G E]
  (hp : ∀ (g : G) (e : E), p (g • e) = p e)

/-- Property: the change of coefficients commutes with the differentials. -/
theorem changeCoefficients_d (n : ℕ) (x : (equivariantCellularComplex R C G hp).X (n + 1)) :
    changeCoefficients ρ hp n (((equivariantCellularComplex R C G hp).d (n + 1) n).hom x) =
      ((equivariantCellularComplex S C G hp).d (n + 1) n).hom
        (changeCoefficients ρ hp (n + 1) x) := by
  rw [equivariantCellularComplex_d_hom_apply, equivariantCellularComplex_d_hom_apply]
  exact changeCoeff_cellularDifferential ρ p C n x

/-- Property: along an injective homomorphism every lifted cell is sent to itself. -/
theorem changeCoefficients_equivariantCellClass (hρ : Function.Injective ρ) (n : ℕ)
    (f : C(Metric.closedBall (0 : Fin n → ℝ) 1, E)) :
    changeCoefficients ρ hp n (equivariantCellClass R C G hp n f) =
      equivariantCellClass S C G hp n f :=
  changeCoeff_cellClass ρ p C n hρ f

/-- Property: the identity of the ring of coefficients changes nothing. -/
theorem changeCoefficients_id (n : ℕ) (x : (equivariantCellularComplex R C G hp).X n) :
    changeCoefficients (RingHom.id R) hp n x = x := by
  obtain ⟨y, hy, rfl⟩ := relativeHomology.exists_cycleClass_toRelativeChainComplex
    (liftedSkeletonLT_subset_succ p C n) R x
  have h : singularChainComplexB.changeCoeff (RingHom.id R) (liftedSkeletonLT p C (n + 1)) n =
      AddMonoidHom.id _ :=
    singularChainComplexB.addMonoidHom_ext fun r s => by
      rw [singularChainComplexB.changeCoeff_smul, singularChainComplexB.changeCoeff_ofSimplex]
      rfl
  refine (relativeHomology.changeCoeff_cycleClass (RingHom.id R) _ y hy).trans ?_
  rw [h]
  rfl

private theorem changeCoeff_ofSimplex {A B : Set E} (h : B ⊆ A) {n : ℕ}
    (s : C(stdSimplex ℝ (Fin (n + 1)), E)) (h0 : relativeHomology.ofSimplex R A B h n s ≠ 0) :
    relativeHomology.changeCoeff ρ A B h n (relativeHomology.ofSimplex R A B h n s) =
      relativeHomology.ofSimplex S A B h n s := by
  have hs : ∀ x, s x ∈ A := by
    by_contra hs
    exact h0 (relativeHomology.ofSimplex_of_not_mem R A B h n s hs)
  rw [relativeHomology.ofSimplex_of_mem R A B h n s hs] at h0 ⊢
  have hc : IsCycle R (relativeChainComplex R A B h) n
      (((toRelativeChainComplex R A B h).f n).hom
        (singularChainComplexB.ofSimplex R n (corestrict s A hs))) := by
    by_contra hc
    exact h0 (cycleClass_of_not_isCycle R n _ hc)
  rw [relativeHomology.ofSimplex_of_mem S A B h n s hs,
    relativeHomology.changeCoeff_cycleClass ρ h _ hc, singularChainComplexB.changeCoeff_ofSimplex]

end General

section Cells

variable {R : Type v} {S : Type v'} [CommRing R] [CommRing S] (ρ : R →+* S) {E X : Type u}
  [TopologicalSpace E] [TopologicalSpace X] [T2Space X] [Topology.CWComplex (univ : Set X)]
  {p : E → X} {G : Type w} [Group G] [MulAction G E] [ContinuousConstSMul G E]

/-- Value: for a covering of a CW complex, each lifted cell is sent to itself, along every
homomorphism of rings.  So a basis of cells of the chains over `R[G]` is sent to the basis of the
same cells over `S[G]`. -/
theorem changeCoefficients_lift (hp : IsQuotientCoveringMap p G)
    (f : Topology.CWComplex.FundamentalFamily p) (n : ℕ) (i : cell (univ : Set X) n) :
    changeCoefficients ρ (fun g _ => hp.map_smul g) n (equivariantCellClass R (univ : Set X) G
        (fun g _ => hp.map_smul g) n (f.lift n i)) =
      equivariantCellClass S (univ : Set X) G (fun g _ => hp.map_smul g) n (f.lift n i) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · have hS : Subsingleton S := ρ.codomain_trivial
    have : Subsingleton (MonoidAlgebra S G) := inferInstance
    exact (Module.subsingleton (MonoidAlgebra S G) _).elim _ _
  · obtain ⟨b, hb⟩ := exists_basis_equivariantCellularComplex R hp f n
    exact changeCoeff_ofSimplex ρ (liftedSkeletonLT_subset_succ p univ n) _
      (ne_of_eq_of_ne (hb i).symm (b.ne_zero i))

end Cells

section Circle

open UnitAddCircle

attribute [local instance] UnitAddCircle.cwComplex UnitAddCircle.uniqueCellZero
  UnitAddCircle.uniqueCellOne UnitAddCircle.continuousConstSMul_deck

/-- Example: in the chains of the line over the circle, reduction modulo two does not kill an edge,
but it kills twice the edge. -/
theorem changeCoefficients_edge (b : ℤ) :
    changeCoefficients (Int.castRingHom (ZMod 2)) coe_smul 1
        (equivariantCellClass ℤ (univ : Set UnitAddCircle)
          (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) coe_smul 1 (edgeLift b)) ≠ 0 ∧
      changeCoefficients (Int.castRingHom (ZMod 2)) coe_smul 1
        ((2 : MonoidAlgebra ℤ (Multiplicative (AddSubgroup.zmultiples (1 : ℝ)))) •
          equivariantCellClass ℤ (univ : Set UnitAddCircle)
          (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) coe_smul 1 (edgeLift b)) = 0 := by
  constructor
  · obtain ⟨B, hB⟩ := exists_basis_equivariantCellClass (ZMod 2) 0 b
    have h := changeCoefficients_lift (Int.castRingHom (ZMod 2)) isQuotientCoveringMap_coe
      (fundamentalFamily 0 b) 1 edge
    exact ne_of_eq_of_ne (h.trans (hB 1 edge).symm) ((B 1).ne_zero edge)
  · have h2 : (2 : MonoidAlgebra (ZMod 2) (Multiplicative (AddSubgroup.zmultiples (1 : ℝ)))) = 0 :=
      (map_ofNat (algebraMap (ZMod 2) _) 2).symm.trans (map_zero (algebraMap (ZMod 2) _))
    rw [map_smulₛₗ, map_ofNat, h2, zero_smul]

end Circle

end Published2.CoveringChainsSanity
