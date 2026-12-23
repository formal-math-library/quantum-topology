import Canon.Lemmas.StateSum.RankOneModel
import Canon.Published2.StateSum.Weighted
import Canon.StateSum.Invariant

/-!
# Tests of the weighted sum over labellings
-/

namespace Published2.StateSumWeightedTests

universe u v w u₁ v₁

open _root_.Published2.StateSum _root_.StateSum PreAbstractSimplicialComplex CategoryTheory
open MonoidalCategory

/-- Link. The invariant of Barrett and Westbury is the weighted sum over the labellings by the
chosen simple objects, with their dimensions as weights, times a power of the dimension of the
category. -/
theorem invariant_eq {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]
    {J : Set {X : C // IsSimpleObject k X}} {V : Type*} [LT V] [DecidableEq V]
    {M : PreAbstractSimplicialComplex V} {P : Set (Fin 4 → V)} (hM : M.IsSingularManifold)
    (hP : M.IsOrientation P) (hJ : ∀ X : C, IsSimpleObject k X →
      ∃! a : {X : C // IsSimpleObject k X}, a ∈ J ∧ Nonempty (X ≅ (a : C))) :
    StateSum.invariant k J M P = (IsAdditiveSpherical.categoryDim k C)⁻¹ ^ M.vertices.ncard *
      weightedSum (categoryModel k C) (fun a => sphericalTrace k (a : C) (𝟙 _)) M P
        {ℓ | ∀ e, ℓ e ∈ J} := by
  classical
  rw [StateSum.invariant, if_pos ⟨hM, hP, hJ⟩, weightedSum]
  have hL : {ℓ : M.OrdEdge → {X : C // IsSimpleObject k X} | ∀ e, ℓ e ∈ J} =
      Set.range fun (ℓ : M.OrdEdge → J) e => (ℓ e : {X : C // IsSimpleObject k X}) :=
    Set.ext fun ℓ => ⟨fun h => ⟨fun e => ⟨ℓ e, h e⟩, rfl⟩, fun ⟨ℓ', h⟩ e => h ▸ (ℓ' e).2⟩
  rw [hL, finsum_mem_range fun ℓ ℓ' h => funext fun e => Subtype.ext (congrFun h e)]

/-- Value. A model with one label, of weight `d`, and one-dimensional state spaces: on the boundary
of the 4-simplex, with ten edges, three positive and two negative tetrahedra, the state sum is
`p³ n² d¹⁰`. -/
theorem weightedSum_rankOne {k : Type u} [Field k] (p n d : k) :
    weightedSum (rankOneModel (fun _ _ _ _ _ _ : Unit => p) fun _ _ _ _ _ _ => n) (fun _ => d)
      (skeleton (Fin 5) 3) (simplexBoundaryOrientation 4) = p ^ 3 * n ^ 2 * d ^ 10 := by
  let e : (skeleton (Fin 5) 3).OrdEdge ≃ {p : Fin 5 × Fin 5 // p.1 < p.2} :=
    Equiv.subtypeEquivRight fun p => and_iff_left_of_imp fun h =>
      ⟨Finset.insert_nonempty _ _, (Finset.card_le_two).trans (by decide)⟩
  have hd : ∏ᶠ _ : (skeleton (Fin 5) 3).OrdEdge, d = d ^ 10 := by
    rw [finprod_eq_of_bijective (g := fun _ => d) e e.bijective fun _ => rfl,
      finprod_eq_prod_of_fintype, Finset.prod_const]
    congr 1
  rw [weightedSum, finsum_mem_univ, finsum_unique, hd]
  congr 1
  rw [show (default : (skeleton (Fin 5) 3).OrdEdge → Unit) = fun _ => () from rfl]
  have h := simplicialInvariant_rankOneModel_sphere (fun _ _ _ _ _ _ : Unit => p)
    (fun _ _ _ _ _ _ => n) fun _ _ => ()
  rw [h]
  ring

end Published2.StateSumWeightedTests
