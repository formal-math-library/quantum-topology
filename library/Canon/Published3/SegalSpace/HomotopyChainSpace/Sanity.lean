import Canon.HigherCat.MappingSpace.Sanity
import Canon.Lemmas.HigherCat.VertexFibre
import Canon.Lemmas.Links3.SegalSpace.MappingSpace
import Canon.Lemmas.Links3.SegalSpace.VertexFibreNerve
import Canon.Published3.SegalSpace.HomotopyChainSpace

/-!
# Tests for the chains through given objects as homotopy fibres

* For the nerve of a category they are the strings of composable arrows through the objects
  (`nonempty_equiv_composableArrows`), in their order (`nonempty_zero_one`, `isEmpty_one_zero`) and
  through every one of them (`isEmpty_zero_one_zero`).
* For two objects they are the arrows (`eq_mappingSpace`); in a space, as a constant diagram, these
  are the paths (`nonempty_const_iff`).
* Where taking vertices is a fibration the strict fibre is equivalent (`exists_isWeakEquivalence`).
* In a Segal space chains are determined by the arrows between consecutive objects
  (`isWeakEquivalence_lift`, `isWeakEquivalence_toPoint`).
-/

namespace Published3.SegalSpace.HomotopyChainSpaceSanity

universe v u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
  CartesianMonoidalCategory

/-- The nerve of a category, its sets of simplices regarded as discrete spaces, has as its chains
through given objects the strings of composable arrows through these objects. -/
theorem nonempty_equiv_composableArrows (C : Type u) [Category.{v} C] {a : ℕ}
    (x : Fin (a + 1) → C) :
    Nonempty ((homotopyChainSpace (n := 0) (discreteSpace.obj (nerve C))
      fun i => nerveEquiv.symm (x i)).Obj ≃ {s : ComposableArrows C a // ∀ i, s.obj i = x i}) :=
  ⟨(vertexFibreEquiv (nerve C) fun i => nerveEquiv.symm (x i)).trans
    (Equiv.subtypeEquivRight fun _ => forall_congr' fun _ =>
      ⟨fun h => congrArg (fun t : ComposableArrows C 0 => t.obj 0) h,
        fun h => ComposableArrows.ext₀ h⟩)⟩

/-- In the order `0 < 1` there is a chain from `0` to `1`. -/
theorem nonempty_zero_one :
    Nonempty (homotopyChainSpace (n := 0) (discreteSpace.obj (nerve (Fin 2)))
      fun i => nerveEquiv.symm (![0, 1] i)).Obj := by
  obtain ⟨e⟩ := nonempty_equiv_composableArrows (Fin 2) ![0, 1]
  exact ⟨e.symm ⟨ComposableArrows.mk₁ (homOfLE (by decide) : (0 : Fin 2) ⟶ 1),
    Fin.forall_fin_two.2 ⟨rfl, rfl⟩⟩⟩

/-- In the order `0 < 1` there is no chain from `1` to `0`. -/
theorem isEmpty_one_zero :
    IsEmpty (homotopyChainSpace (n := 0) (discreteSpace.obj (nerve (Fin 2)))
      fun i => nerveEquiv.symm (![1, 0] i)).Obj := by
  obtain ⟨e⟩ := nonempty_equiv_composableArrows (Fin 2) ![1, 0]
  refine ⟨fun p => ?_⟩
  have h := leOfHom ((e p).1.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))
  rw [(e p).2 0, (e p).2 1] at h
  exact absurd h (by decide)

/-- In the order `0 < 1` there is no chain from `0` through `1` to `0`. -/
theorem isEmpty_zero_one_zero :
    IsEmpty (homotopyChainSpace (n := 0) (discreteSpace.obj (nerve (Fin 2)))
      fun i => nerveEquiv.symm (![0, 1, 0] i)).Obj := by
  obtain ⟨e⟩ := nonempty_equiv_composableArrows (Fin 2) ![0, 1, 0]
  refine ⟨fun p => ?_⟩
  have h := leOfHom ((e p).1.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)))
  rw [(e p).2 1, (e p).2 2] at h
  exact absurd h (by decide)

/-- A Kan complex, as a constant diagram, has a chain through two points exactly when they lie in
one path component. -/
theorem nonempty_const_iff (n : ℕ) (K : SSet.{u}) [SSet.KanComplex K] (x y : K _⦋0⦌) :
    Nonempty (homotopyChainSpace (n := n) (NUpleSimplicialSpace.const (n + 1) K) ![x, y]).Obj ↔
      SSet.π₀.mk x = SSet.π₀.mk y :=
  MappingSpaceSanity.nonempty_obj_mappingSpace_const_iff_π₀_mk_eq n K x y

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)}

/-- The chains through two objects are the arrows between them. -/
theorem eq_mappingSpace (x y : X.Obj) : homotopyChainSpace X ![x, y] = X.mappingSpace x y :=
  rfl

open SSet.modelCategoryQuillen in
/-- A simplex with the given objects as its vertices is a chain through them, and where taking
vertices is a Kan fibration, as it is in a Reedy fibrant Segal space, these simplices form a weakly
equivalent space. -/
theorem exists_isWeakEquivalence {a : ℕ} (x : Fin (a + 1) → X.Obj) :
    ∃ c : chainSpace X x ⟶ homotopyChainSpace X x, ∀ k,
      c.app k ≫ hoPullback.fst ((X.vertices a).app k) ((X.vertexPoint x).app k) =
        (chainSpace.ι x).app k ∧
      (HomotopicalAlgebra.Fibration ((X.vertices a).app k) → IsWeakEquivalence (c.app k)) :=
  ⟨toVertexFibre x, fun k => ⟨hoPullback.lift_fst (isPullback_chainSpace x k).w,
    fun _ => isWeakEquivalence_toVertexFibre x k⟩⟩

/-- In a Segal space a chain is determined up to homotopy by its first arrow and the rest. -/
theorem isWeakEquivalence_lift (hX : IsNFoldSegal X) {a : ℕ} (x : Fin (a + 3) → X.Obj)
    (k : (Fin n → SimplexCategory)ᵒᵖ) :
    ∃ (f : homotopyChainSpace X x ⟶ homotopyChainSpace X ![x 0, x 1])
      (g : homotopyChainSpace X x ⟶ homotopyChainSpace X fun i => x i.succ),
      IsWeakEquivalence (lift (f.app k) (g.app k)) :=
  ⟨_, _, hX.isWeakEquivalence_lift_vertexFibreMap (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    (fun _ => rfl) k⟩

/-- In a Segal space the chains through one object form a contractible space. -/
theorem isWeakEquivalence_toPoint (hX : IsNFoldSegal X) (x : Fin 1 → X.Obj)
    (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((toPoint (homotopyChainSpace X x)).app k) :=
  isWeakEquivalence_toPoint_vertexFibre hX x k

end Published3.SegalSpace.HomotopyChainSpaceSanity
