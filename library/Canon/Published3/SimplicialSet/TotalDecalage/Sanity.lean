import Canon.AlgebraicTopology.Quasicategory.JoinSlice.Sanity
import Canon.Lemmas.Links3.SimplicialSet.SliceDecalage
import Canon.Published3.SimplicialSet.TotalDecalage

/-!
# Tests of the total décalage

The simplices of bidegree `(k, n)` are the maps `Δ[k] ⋆ Δ[n] ⟶ Y`, with the operators acting by
composition.  The value at `[0]` forgets the last face of `Y`, and the fibres of the value at `[n]`
over the `n`-simplices of `Y` are the slices over them.
-/

namespace Published3.TotalDecalageSanity

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite
open AugmentedSimplexCategory (equivAugmentedSimplicialObject inclusion tensorObjOf tensorHomOf
  inl' inr' inl_comp_tensorHom inr_comp_tensorHom)
open SliceDecalage SSet.JoinSliceSanity

/-! ### Maps out of the join with a simplex -/

/-- The family of the restriction of a map `Δ[n] ⋆ L ⟶ C` along a map into `L`. -/
lemma sliceHomEquiv_restrict (n : SimplexCategory) {K L C : SSet.{u}} (i : K ⟶ L)
    (g : SSet.join.obj (SSet.stdSimplex.obj n, L) ⟶ C) :
    sliceHomEquiv n K C (SSet.join.map (𝟙 (SSet.stdSimplex.obj n), i) ≫ g) =
      equivAugmentedSimplicialObject.inverse.map
        ((SimplicialObject.trivAugmentation _).map i) ≫ sliceHomEquiv n L C g := by
  refine NatTrans.ext (funext fun b ↦ ConcreteCategory.hom_ext _ _ fun y ↦ ?_)
  let F := SimplicialObject.trivAugmentation (Type u) ⋙ equivAugmentedSimplicialObject.inverse
  let φ := (externalProductBifunctor _ _ (Type u)).map
    ((F.map (𝟙 (SSet.stdSimplex.{u}.obj n)), F.map i) :
      (F.obj (SSet.stdSimplex.{u}.obj n), F.obj K) ⟶ (F.obj (SSet.stdSimplex.{u}.obj n), F.obj L))
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    ((tensor AugmentedSimplexCategoryᵒᵖ).lanUnit.naturality φ) (op (WithInitial.of n), b))
      (extPair (idPt n) y)
  have hφ : φ.app (op (WithInitial.of n), b) (extPair (idPt n) y) =
      extPair (idPt n) ((F.map i).app b y) := by
    refine Prod.ext ?_ rfl
    change (F.map (𝟙 (SSet.stdSimplex.{u}.obj n))).app (op (WithInitial.of n)) (idPt n) = idPt n
    rw [CategoryTheory.Functor.map_id]
    rfl
  refine Eq.trans (congrArg (fun k ↦ k.app (op (WithInitial.of n ⊗ b.unop))
    (SSet.Augmented.presheafJoinι (F.obj (SSet.stdSimplex.{u}.obj n)) (F.obj K) (op (.of n)) b
      (extPair (idPt n) y)))
      (dropHomEquiv_comp ((tensor AugmentedSimplexCategoryᵒᵖ).lan.map φ) g)) ?_
  exact congrArg (fun z ↦ (dropHomEquiv _ C g).app (op (WithInitial.of n ⊗ b.unop)) z)
    (h.symm.trans (congrArg (SSet.Augmented.presheafJoinι _ _ _ _) hφ))

/-- The simplex of bidegree `(k, n)` given by a map `Δ[k] ⋆ Δ[n] ⟶ Y`. -/
noncomputable def joinEquiv (Y : SSet.{u}) (k n : SimplexCategory) :
    (SSet.join.obj (SSet.stdSimplex.obj k, SSet.stdSimplex.obj n) ⟶ Y) ≃
      ((totalDecalage Y).obj (op n)).obj (op k) :=
  (sliceHomEquiv k (SSet.stdSimplex.obj n) Y).trans (familyEquiv n _)

/-- The simplices of bidegree `(k, n)` are the maps `Δ[k] ⋆ Δ[n] ⟶ Y`, and the operators act by
composition with the joins of the maps of simplices. -/
theorem joinEquiv_natural (Y : SSet.{u}) {k l m n : SimplexCategory} (f : k ⟶ l) (g : m ⟶ n)
    (φ : SSet.join.obj (SSet.stdSimplex.obj l, SSet.stdSimplex.obj n) ⟶ Y) :
    joinEquiv Y k m (SSet.join.map (SSet.stdSimplex.map f, SSet.stdSimplex.map g) ≫ φ) =
      ((totalDecalage Y).map g.op).app (op k)
        (((totalDecalage Y).obj (op n)).map f.op (joinEquiv Y l n φ)) := by
  let a : (SSet.stdSimplex.{u}.obj k, SSet.stdSimplex.{u}.obj n) ⟶
    (SSet.stdSimplex.obj l, SSet.stdSimplex.obj n) := (SSet.stdSimplex.map f, 𝟙 _)
  let b : (SSet.stdSimplex.{u}.obj k, SSet.stdSimplex.{u}.obj m) ⟶
    (SSet.stdSimplex.obj k, SSet.stdSimplex.obj n) := (𝟙 _, SSet.stdSimplex.map g)
  have hab : b ≫ a = (SSet.stdSimplex.map f, SSet.stdSimplex.map g) :=
    Prod.ext (Category.id_comp _) (Category.comp_id _)
  rw [← hab, Functor.map_comp, Category.assoc]
  refine (congrArg (familyEquiv m _)
    (sliceHomEquiv_restrict k (SSet.stdSimplex.map g) (SSet.join.map a ≫ φ))).trans ?_
  have hg : (SSet.stdSimplex.{u}.map g).app (op m) (SSet.stdSimplex.objEquiv.symm (𝟙 m)) =
      (SSet.stdSimplex.{u}.obj n).map g.op (SSet.stdSimplex.objEquiv.symm (𝟙 n)) :=
    congrArg SSet.stdSimplex.objEquiv.symm ((Category.id_comp g).trans (Category.comp_id g).symm)
  refine (congrArg ((sliceHomEquiv k _ Y (SSet.join.map a ≫ φ)).app (op (.of m))) hg).trans ?_
  refine (NatTrans.naturality_apply (sliceHomEquiv k _ Y (SSet.join.map a ≫ φ))
    (inclusion.map g).op (idSimplex n)).trans ?_
  exact congrArg (Y.map (tensorHomOf (𝟙 k) g).op)
    (sliceHomEquiv_naturality f φ (op (.of n)) (idSimplex n))

/-! ### Faces -/

/-- The first summand of `[k] ⊕ [0]` is the face opposite to the last vertex. -/
lemma inl'_eq_δ (k : ℕ) : inl' ⦋k⦌ ⦋0⦌ = SimplexCategory.δ (Fin.last (k + 1)) := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ Fin.ext ?_))
  exact (congrArg Fin.val (AugmentedSimplexCategory.inl'_eval ⦋k⦌ ⦋0⦌ i)).trans
    (congrArg Fin.val (Fin.succAbove_last_apply i)).symm

/-- The sum of a face of `[k + 1]` with `[0]`. -/
lemma tensorHomOf_δ (k : ℕ) (i : Fin (k + 2)) :
    (tensorHomOf (SimplexCategory.δ i) (𝟙 ⦋0⦌) : ⦋k + 1⦌ ⟶ ⦋k + 2⦌) =
      SimplexCategory.δ i.castSucc := by
  refine AugmentedSimplexCategory.tensorObj_hom_ext (x := .of ⦋k⦌) (y := .of ⦋0⦌)
    (z := .of ⦋k + 2⦌) _ _ ?_ ?_
  · refine (inl_comp_tensorHom (x₁ := .of ⦋k⦌) (y₁ := .of ⦋k + 1⦌) (SimplexCategory.δ i)
      (𝟙 (WithInitial.of ⦋0⦌))).trans ?_
    change SimplexCategory.δ i ≫ inl' ⦋k + 1⦌ ⦋0⦌ = inl' ⦋k⦌ ⦋0⦌ ≫ SimplexCategory.δ i.castSucc
    rw [inl'_eq_δ, inl'_eq_δ]
    exact SimplexCategory.δ_comp_δ (Fin.le_last i)
  · refine (inr_comp_tensorHom (x₁ := .of ⦋k⦌) (y₁ := .of ⦋k + 1⦌) (SimplexCategory.δ i)
      (𝟙 (WithInitial.of ⦋0⦌))).trans ?_
    change 𝟙 _ ≫ inr' ⦋k + 1⦌ ⦋0⦌ = inr' ⦋k⦌ ⦋0⦌ ≫ SimplexCategory.δ i.castSucc
    refine SimplexCategory.Hom.ext_zero_left _ _ ?_
    have h (m : ℕ) : (inr' ⦋m⦌ ⦋0⦌).toOrderHom 0 = Fin.last (m + 1) :=
      Fin.ext (congrArg Fin.val (AugmentedSimplexCategory.inr'_eval ⦋m⦌ ⦋0⦌ 0))
    exact (h (k + 1)).trans ((Fin.succAbove_ne_last_last (Fin.castSucc_lt_last i).ne).symm.trans
      (congrArg (SimplexCategory.δ i.castSucc).toOrderHom (h k)).symm)

/-- The value at `[0]` has the faces of `Y` except the last: the `k + 2` faces of a
`(k + 1)`-simplex are the first `k + 2` faces of the `(k + 2)`-simplex of `Y` that it is. -/
theorem δ_row_zero (Y : SSet.{u}) (k : ℕ) (i : Fin (k + 2)) (y : Y _⦋k + 2⦌) :
    ((totalDecalage Y).obj (op ⦋0⦌)).δ i y = Y.δ i.castSucc y :=
  congrArg (fun f : ⦋k + 1⦌ ⟶ ⦋k + 2⦌ ↦ Y.map f.op y) (tensorHomOf_δ k i)

/-- A triangle of `Y` is an edge of the value at `[0]`: from its side between the vertices `0` and
`2` to its side between `1` and `2`. -/
theorem edge_row_zero (Y : SSet.{u}) (y : Y _⦋2⦌) :
    ((totalDecalage Y).obj (op ⦋0⦌)).δ (n := 0) 1 y = Y.δ 1 y ∧
      ((totalDecalage Y).obj (op ⦋0⦌)).δ (n := 0) 0 y = Y.δ 0 y :=
  ⟨δ_row_zero Y 0 1 y, δ_row_zero Y 0 0 y⟩

/-- A triangle of `Y` is a vertex of the value at `[1]`; its faces in the other direction are its
sides from the vertex `0` to the vertices `1` and `2`. -/
theorem vertex_row_one (Y : SSet.{u}) (y : Y _⦋2⦌) :
    ((totalDecalage Y).δ (n := 0) 1).app (op ⦋0⦌) y = Y.δ 2 y ∧
      ((totalDecalage Y).δ (n := 0) 0).app (op ⦋0⦌) y = Y.δ 1 y := by
  constructor
  · exact congrArg (fun f : ⦋1⦌ ⟶ ⦋2⦌ ↦ Y.map f.op y) (by ext i; fin_cases i <;> rfl)
  · exact congrArg (fun f : ⦋1⦌ ⟶ ⦋2⦌ ↦ Y.map f.op y) (by ext i; fin_cases i <;> rfl)

/-! ### Slices -/

/-- The value at `[n]` projects to the `n`-simplices of `Y` by the last face, and its fibre over
an `n`-simplex `p` is the slice of `Y` over `p`. -/
theorem exists_slice_mono (Y : SSet.{u}) (n : SimplexCategory) (p : SSet.stdSimplex.obj n ⟶ Y) :
    ∃ j : SSet.sliceOver p ⟶ (totalDecalage Y).obj (op n), Mono j ∧
      ∀ (k : SimplexCategory) (τ : Y.obj (op (tensorObjOf k n))),
        (∃ s, j.app (op k) s = τ) ↔ Y.map (inr' k n).op τ = SSet.yonedaEquiv p := by
  refine ⟨toDecalage p, ?_, fun k τ ↦ ⟨?_, exists_toDecalage_eq p τ⟩⟩
  · have (k : SimplexCategoryᵒᵖ) : Mono ((toDecalage p).app k) :=
      (mono_iff_injective _).2 (toDecalage_injective p k.unop)
    exact NatTrans.mono_of_mono_app _
  · rintro ⟨s, rfl⟩
    exact toDecalage_face p s

end Published3.TotalDecalageSanity
