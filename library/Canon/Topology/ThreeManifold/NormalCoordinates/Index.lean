import Canon.Topology.ThreeManifold.NormalCoordinates.DiskType
import Canon.Topology.PiecewiseLinear.CombinatorialManifold
import Mathlib.SetTheory.Cardinal.Finite


namespace Geometry.SimplicialComplex

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

abbrev Tetrahedron (K : SimplicialComplex ℝ E) : Type _ :=
  {σ : Finset E // σ ∈ K.faces ∧ σ.card = 4}

abbrev NormalCoordinateIndex [DecidableEq E] (K : SimplicialComplex ℝ E) : Type _ :=
  Σ σ : K.Tetrahedron, PLManifold.DiskType σ.1

theorem nonempty_normalCoordinateIndex_equiv [DecidableEq E] (K : SimplicialComplex ℝ E) :
    Nonempty (K.NormalCoordinateIndex ≃ K.Tetrahedron × Fin 7) :=
  ⟨(Equiv.sigmaCongrRight fun σ : K.Tetrahedron =>
      Fintype.equivFinOfCardEq (PLManifold.card_diskType_of_card_eq_four σ.2.2)).trans
    (Equiv.sigmaEquivProd _ _)⟩

theorem nat_card_normalCoordinateIndex [DecidableEq E] (K : SimplicialComplex ℝ E) :
    Nat.card K.NormalCoordinateIndex = 7 * Nat.card K.Tetrahedron := by
  obtain ⟨e⟩ := K.nonempty_normalCoordinateIndex_equiv
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card (α := Fin 7), Fintype.card_fin,
    mul_comm]

theorem nonempty_subtype_normalCoordinateIndex_equiv [DecidableEq E]
    (K : SimplicialComplex ℝ E) (P : ∀ σ : K.Tetrahedron, PLManifold.DiskType σ.1 → Prop) :
    Nonempty ({i : K.NormalCoordinateIndex // P i.1 i.2} ≃
      Σ σ : K.Tetrahedron, {d : PLManifold.DiskType σ.1 // P σ d}) :=
  ⟨{ toFun := fun i => ⟨i.1.1, i.1.2, i.2⟩
     invFun := fun j => ⟨⟨j.1, j.2.1⟩, j.2.2⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl }⟩

theorem nat_card_isTriangle_normalCoordinateIndex [DecidableEq E] (K : SimplicialComplex ℝ E) :
    Nat.card {i : K.NormalCoordinateIndex // i.2.IsTriangle} = 4 * Nat.card K.Tetrahedron := by
  obtain ⟨e⟩ := K.nonempty_subtype_normalCoordinateIndex_equiv fun _ d => d.IsTriangle
  let f : ∀ σ : K.Tetrahedron, {d : PLManifold.DiskType σ.1 // d.IsTriangle} ≃ Fin 4 :=
    fun σ => Fintype.equivFinOfCardEq (PLManifold.card_isTriangle_of_card_eq_four σ.2.2)
  rw [Nat.card_congr (e.trans ((Equiv.sigmaCongrRight f).trans (Equiv.sigmaEquivProd _ _))),
    Nat.card_prod, Nat.card_eq_fintype_card (α := Fin 4), Fintype.card_fin, mul_comm]

theorem nat_card_isQuadrilateral_normalCoordinateIndex [DecidableEq E]
    (K : SimplicialComplex ℝ E) :
    Nat.card {i : K.NormalCoordinateIndex // i.2.IsQuadrilateral} =
      3 * Nat.card K.Tetrahedron := by
  obtain ⟨e⟩ := K.nonempty_subtype_normalCoordinateIndex_equiv fun _ d => d.IsQuadrilateral
  let f : ∀ σ : K.Tetrahedron, {d : PLManifold.DiskType σ.1 // d.IsQuadrilateral} ≃ Fin 3 :=
    fun σ => Fintype.equivFinOfCardEq (PLManifold.card_isQuadrilateral_of_card_eq_four σ.2.2)
  rw [Nat.card_congr (e.trans ((Equiv.sigmaCongrRight f).trans (Equiv.sigmaEquivProd _ _))),
    Nat.card_prod, Nat.card_eq_fintype_card (α := Fin 3), Fintype.card_fin, mul_comm]

theorem finite_tetrahedron {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) :
    Finite K.Tetrahedron :=
  (hK.subset fun _ hσ => hσ.1).to_subtype

theorem nonempty_normalCoordinateIndex_equiv_fin [DecidableEq E] (K : SimplicialComplex ℝ E)
    [Finite K.Tetrahedron] :
    Nonempty (K.NormalCoordinateIndex ≃ Fin (7 * Nat.card K.Tetrahedron)) :=
  ⟨(Finite.equivFin _).trans (finCongr K.nat_card_normalCoordinateIndex)⟩

end Geometry.SimplicialComplex

namespace PLManifold

theorem finite_tetrahedron {n : ℕ} {M : Type*} [TopologicalSpace M] (T : PLManifold n M) :
    Finite T.complex.Tetrahedron :=
  Geometry.SimplicialComplex.finite_tetrahedron T.isCombinatorialManifoldWithBoundary.1

end PLManifold
