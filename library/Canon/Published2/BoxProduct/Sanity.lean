/-
Tests for the box product of simplicial sets.
-/
import Canon.Published2.BoxProduct
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.CategoryTheory.Monoidal.ExternalProduct.Basic

/-!
# Tests for the box product of simplicial sets

* The box product of two simplicial sets is their external product in Mathlib. On its diagonal the
  sides are the subcomplex `A × Y ∪ X × B` of the product `X × Y`.
* The box product of standard simplices is representable, and the sides of their boundaries consist
  of the families with an operator that is not surjective.
* With one factor the sides are the subcomplex itself, and without factors there are none.
-/

namespace Published2.BoxProduct.BoxSanity

universe u

open CategoryTheory MonoidalCategory Opposite Simplicial

variable {n : ℕ}

/-! ### Two factors -/

/-- The functor sending two simplices to the multi-index with these two entries. -/
def pairFunctor : SimplexCategory × SimplexCategory ⥤ (Fin 2 → SimplexCategory) :=
  Functor.pi' (Fin.cases (CategoryTheory.Prod.fst _ _) fun _ => CategoryTheory.Prod.snd _ _)

/-- Link.  The box product of two simplicial sets is their external product. -/
theorem nonempty_boxProduct_pair_iso (Y : Fin 2 → SSet.{u}) :
    Nonempty ((prodOpEquiv SimplexCategory).inverse ⋙ pairFunctor.op ⋙ boxProduct Y ≅
      externalProduct (Y 0) (Y 1)) :=
  ⟨NatIso.ofComponents (fun k => (piFinTwoEquiv fun i =>
    (Y i).obj (op (pairFunctor.obj (k.1.unop, k.2.unop) i))).toIso) fun _ => rfl⟩

/-- Link.  On the diagonal, the sides of a box product of two simplicial sets are the subcomplex of
their product that the two subcomplexes generate. -/
theorem mem_sides_pair_iff {Y : Fin 2 → SSet.{u}} (A : ∀ i, (Y i).Subcomplex)
    {m : SimplexCategory} (y : ∀ i, (Y i).obj (op m)) :
    y ∈ (sides A).obj (op fun _ => m) ↔ (y 0, y 1) ∈ ((A 0).unionProd (A 1)).obj (op m) :=
  (Fin.exists_fin_two (p := fun i => y i ∈ (A i).obj (op m))).trans
    (or_comm.trans (SSet.Subcomplex.mem_unionProd_iff (A 0) (A 1)
      ((y 0, y 1) : (Y 0 ⊗ Y 1).obj (op m))).symm)

/-! ### Simplices -/

/-- Value.  The box product of standard simplices is the n-uple simplicial set represented by the
multi-index of their dimensions. -/
theorem nonempty_boxProduct_stdSimplex_iso (m : Fin n → ℕ) :
    Nonempty (boxProduct (fun i => (Δ[m i] : SSet.{0})) ≅ yoneda.obj fun i => ⦋m i⦌) :=
  ⟨NatIso.ofComponents (fun _ => (Equiv.piCongrRight fun _ =>
    SSet.stdSimplex.objEquiv).toIso) fun _ => rfl⟩

/-- Value.  In a box of simplices the sides of the boundaries are the families with at least one
operator that is not surjective. -/
theorem mem_sides_boundary_iff (m : Fin n → ℕ) {k : Fin n → SimplexCategory}
    (θ : ∀ i, k i ⟶ ⦋m i⦌) :
    (fun i => SSet.stdSimplex.objEquiv.symm (θ i)) ∈
        (sides fun i => (∂Δ[m i] : (Δ[m i] : SSet.{u}).Subcomplex)).obj (op k) ↔
      ∃ i, ¬ Function.Surjective (θ i).toOrderHom :=
  Iff.rfl

/-! ### One factor and none -/

/-- Value.  With one factor the sides are the subcomplex. -/
theorem mem_sides_one_iff {Y : Fin 1 → SSet.{u}} (A : ∀ i, (Y i).Subcomplex)
    {k : Fin 1 → SimplexCategory} (y : ∀ i, (Y i).obj (op (k i))) :
    y ∈ (sides A).obj (op k) ↔ y 0 ∈ (A 0).obj (op (k 0)) :=
  ⟨fun ⟨i, hi⟩ => by obtain rfl := Subsingleton.elim i 0; exact hi, fun h => ⟨0, h⟩⟩

/-- Value.  Without factors the box product is a point and has no sides. -/
theorem unique_and_isEmpty_zero {Y : Fin 0 → SSet.{u}} (A : ∀ i, (Y i).Subcomplex)
    (k : (Fin 0 → SimplexCategory)ᵒᵖ) :
    Nonempty (Unique ((boxProduct Y).obj k)) ∧ (sides A).obj k = ∅ :=
  ⟨⟨⟨⟨finZeroElim⟩, fun _ => funext finZeroElim⟩⟩, Set.eq_empty_of_forall_notMem fun _ ⟨i, _⟩ =>
    i.elim0⟩

end Published2.BoxProduct.BoxSanity
