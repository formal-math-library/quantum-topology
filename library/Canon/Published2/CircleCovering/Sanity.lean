/-
Tests for the cellular chain complex of the universal covering of the circle.
-/
import Canon.AlgebraicTopology.CellularBasis
import Canon.Lemmas.Links2.CircleCovering
import Canon.Published2.CircleCovering

/-!
# Tests for the cellular chain complex of the universal covering of the circle

* For the covering of the circle `ℝ / ℤ` by the line, the complex is the cellular chain complex of
  the covering space, with the basis given by the vertex `0` and the edge `[0, 1]`.
* The differential is injective if and only if `t` has infinite order.
* The torsion of the complex over a field, in the given basis, is `(t - 1)⁻¹`.
-/

namespace Published2.CircleCovering.Sanity

open CategoryTheory Set Topology.CWComplex

universe u

/-- The differential of the edge is its end minus its start. -/
theorem d_edge (G : Type) [Group G] (t : G) :
    ((chainComplex t).d 1 0).hom (basis t 1 (0 : Fin 1)) =
      MonoidAlgebra.of ℤ G t • basis t 0 (0 : Fin 1) - basis t 0 (0 : Fin 1) := by
  rw [d_basis, sub_smul, one_smul]

section Line

attribute [local instance] UnitAddCircle.cwComplex

/-- **The line over the circle.** The complex is isomorphic to the cellular chain complex of the
line, the universal covering space of the circle `ℝ / ℤ`, as a complex of modules over the group
ring of the translations by integers, and the translation by `1` is `t`.  The basis corresponds to
the vertex `0` and the edge `[0, 1]` of the line. -/
theorem exists_iso_coveringCellularChainComplex :
    ∃ φ : coveringCellularChainComplex UnitAddCircle.isQuotientCoveringMap_coe ≅
        chainComplex (UnitAddCircle.deck 1),
      ∀ n i, (φ.hom.f n).hom ((UnitAddCircle.fundamentalFamily 0 0).cellularBasis
        UnitAddCircle.isQuotientCoveringMap_coe (fun _ _ => 1) n (UnitAddCircle.cellOrder n i)) =
          basis (UnitAddCircle.deck 1) n i := by
  let B := fun n => (UnitAddCircle.fundamentalFamily 0 0).cellularBasis
    UnitAddCircle.isQuotientCoveringMap_coe (fun _ _ => 1) n
  have hB : ∀ n i, B n i = _ := fun n i => (Module.Basis.mk_apply _ _ i).trans (one_smul _ _)
  let e := fun n => (B n).equiv (basis (UnitAddCircle.deck 1) n) (UnitAddCircle.cellOrder n).symm
  refine ⟨HomologicalComplex.Hom.isoOfComponents (fun n => (e n).toModuleIso) ?_, fun n i => ?_⟩
  · rintro i j rfl
    refine ModuleCat.hom_ext ((B (j + 1)).ext fun k => ?_)
    match j, k with
    | 0, k =>
      have h : ((coveringCellularChainComplex UnitAddCircle.isQuotientCoveringMap_coe).d 1 0).hom
          (B 1 k) =
            (MonoidAlgebra.of ℤ _ (UnitAddCircle.deck 1) - 1) • B 0 UnitAddCircle.vertex := by
        rw [hB, hB]
        exact UnitAddCircle.d_equivariantCellClass_edgeLift_self ℤ 0
      change ((chainComplex (UnitAddCircle.deck 1)).d 1 0).hom (e 1 (B 1 k)) =
        e 0 (((coveringCellularChainComplex UnitAddCircle.isQuotientCoveringMap_coe).d 1 0).hom
          (B 1 k))
      rw [h, map_smul, (B 1).equiv_apply, (B 0).equiv_apply]
      exact d_basis (UnitAddCircle.deck 1)
    | j + 1, k => exact (UnitAddCircle.isEmpty_cell_add_two j).elim k
  · exact ((B n).equiv_apply _ _ _).trans (by rw [Equiv.symm_apply_apply])

end Line

/-- The differential is injective, so that the first homology vanishes, if and only if the generator
of the fundamental group of the circle acts with infinite order. -/
theorem injective_d_iff {G : Type u} [Group G] (t : G) :
    Function.Injective ((chainComplex t).d 1 0).hom ↔ ¬ IsOfFinOrder t := by
  rw [injective_iff_map_eq_zero]
  refine ⟨fun h ht => ?_, fun ht x hx => ?_⟩
  · have hN : (∑ i ∈ Finset.range (orderOf t), MonoidAlgebra.of ℤ G t ^ i) *
        (MonoidAlgebra.of ℤ G t - 1) = 0 := by
      rw [geom_sum_mul, ← map_pow, pow_orderOf_eq_one, map_one, sub_self]
    have h0 : ∑ i ∈ Finset.range (orderOf t), MonoidAlgebra.of ℤ G t ^ i = 0 :=
      congrFun (h (fun _ : Fin 1 => ∑ i ∈ Finset.range (orderOf t), MonoidAlgebra.of ℤ G t ^ i)
        ((d_apply t _).trans (funext fun _ => hN))) (0 : Fin 1)
    have h1 := congrArg (MonoidAlgebra.lift ℤ ℤ G 1) h0
    rw [map_sum, map_zero] at h1
    simp [ht.orderOf_pos.ne'] at h1
  · have h0 := congrFun ((d_apply t x).symm.trans hx) (0 : Fin 1)
    refine funext fun i : Fin 1 => ?_
    obtain rfl := Subsingleton.elim i 0
    exact GroupRing.eq_zero_of_mul_of_eq ht (sub_eq_zero.1 ((mul_sub_one _ _).symm.trans h0))

/-- **The torsion of the circle.** For a homomorphism `φ` from the group ring to a field with
`φ(t) ≠ 1` the torsion of the complex, with coefficients in this field, is `(φ(t) - 1)⁻¹`. -/
theorem acyclicTorsion_eq (G : Type) [Group G] (t : G) (F : Type) [Field F]
    (φ : MonoidAlgebra ℤ G →+* F) :
    Torsion.acyclicTorsion (ExtendScalars.complex φ (chainComplex t))
      (fun n => ExtendScalars.basis φ (basis t n)) = (φ (MonoidAlgebra.of ℤ G t) - 1)⁻¹ := by
  refine Torsion.acyclicTorsion_of_rank_one _ _ (fun i hi => ?_) rfl rfl _
    fun (j : Fin 1) (j' : Fin 1) => ?_
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rfl
  · obtain rfl := Subsingleton.elim j 0
    obtain rfl := Subsingleton.elim j' 0
    refine (congrArg (ExtendScalars.map φ ((chainComplex t).d 1 0).hom)
      (ExtendScalars.basis_apply φ (basis t 1) (0 : Fin 1))).trans (Eq.trans ?_
        (congrArg ((φ (MonoidAlgebra.of ℤ G t) - 1) • ·)
          (ExtendScalars.basis_apply φ (basis t 0) (0 : Fin 1))).symm)
    rw [ExtendScalars.map_mk, d_basis, ExtendScalars.mk_smul, map_sub, map_one]

end Published2.CircleCovering.Sanity
