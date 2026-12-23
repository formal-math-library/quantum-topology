import Canon.HigherCat.DwyerKan.Witnesses.DwyerKanComplete
import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.Lemmas.HigherCat.FirstDirection
import Canon.Lemmas.HigherCat.HomSpaceKan
import Canon.Lemmas.HigherCat.PathHom
import Canon.Lemmas.HigherCat.UnderlyingSegalGlobular
import Canon.PrTensor.Presentation.Proofs.Model4.Small.Delooping
import Canon.PrTensor.Presentation.Proofs.Model4.Small.FullSubspace
import Canon.PrTensor.Presentation.Proofs.Model4.Small.HoPullback
import Canon.PrTensor.Presentation.Proofs.Model4.Small.PointFibres

/-!
# Levels of complete fold Segal spaces with small classes of cells

In a complete fold Segal space whose classes of cells are `w`-small in every dimension all levels
are homotopically `w`-small. By induction on the number of directions: the space of objects has the
spaces of paths of invertible arrows, the level `X_{1, k}` lies over two copies of it with the
spaces of arrows as homotopy fibres, and the other levels are iterated homotopy fibre products.

## Main definitions and results

* `BraidedDualizability.BrTensModel.Small.HasSmallClasses`
* `BraidedDualizability.BrTensModel.Small.isHoSmall_level`
-/

universe w v

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite HigherCat
  HigherCat.NUpleSimplicialSpace

namespace BraidedDualizability.BrTensModel.Small

/-- The classes of cells of `X` are `w`-small in every dimension: a `w`-small set of path
components of objects, for every two components the same for the arrows between some of their
points, and homotopically `w`-small spaces in the last dimension. -/
def HasSmallClasses : {n : ℕ} → NUpleSimplicialSpace.{v} n → Prop
  | 0, X => IsHoSmall.{w} (X.obj (op (zeroIndex 0)))
  | n + 1, X => _root_.Small.{w} (SSet.π₀ (X.obj (op (zeroIndex (n + 1))))) ∧
      ∀ x y : X.Obj, ∃ x' y' : X.Obj, SSet.π₀.mk x' = SSet.π₀.mk x ∧
        SSet.π₀.mk y' = SSet.π₀.mk y ∧ HasSmallClasses (X.homSpace x' y')

variable {n : ℕ}

/-- The degeneracy from the zero multi-index to the zero multi-index with `0` put in front is an
isomorphism. -/
theorem isIso_map_toZero_cons (X : NUpleSimplicialSpace.{v} (n + 1)) :
    IsIso (X.map (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op) := by
  let g : zeroIndex (n + 1) ⟶ (consFunctor n).obj (⦋0⦌, zeroIndex n) :=
    fun i => Fin.cases (𝟙 _) (fun _ => 𝟙 _) i
  refine ⟨X.map g.op, ?_, ?_⟩ <;> rw [← X.map_comp, ← op_comp, ← X.map_id]
  · exact congrArg (fun t => X.map (Quiver.Hom.op t)) (hom_zeroIndex_ext _ _)
  · refine congrArg (fun t => X.map (Quiver.Hom.op t)) (funext fun i => ?_)
    induction i using Fin.cases with
    | zero => exact Subsingleton.elim (α := (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌) _ _
    | succ i => exact Subsingleton.elim (α := (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌) _ _

variable {X : NUpleSimplicialSpace.{v} (n + 1)}

/-- Homotopical smallness of a level of a space of arrows depends only on the path components of
the two ends. -/
theorem isHoSmall_homSpace_congr (hX : IsCompleteNFoldSegal X) {x x' y y' : X.Obj}
    (hx : SSet.π₀.mk x = SSet.π₀.mk x') (hy : SSet.π₀.mk y = SSet.π₀.mk y')
    (K : (Fin n → SimplexCategory)ᵒᵖ) (h : IsHoSmall.{w} ((X.homSpace x y).obj K)) :
    IsHoSmall.{w} ((X.homSpace x' y').obj K) := by
  have kX : ∀ M, SSet.KanComplex (X.obj M) := fun M => hX.2.1 M.unop
  have : SSet.KanComplex ((X.curry _⦋0⦌).obj K) := kX _
  have : SSet.KanComplex ((X.curry _⦋1⦌).obj K) := kX _
  have : SSet.KanComplex ((X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).obj K) :=
    kanComplex_tensor ((X.curry _⦋0⦌).obj K) ((X.curry _⦋0⦌).obj K)
  let t : X.obj (op (zeroIndex (n + 1))) ⟶ (X.curry _⦋0⦌).obj K :=
    X.map (toZero ((consFunctor n).obj (⦋0⦌, K.unop))).op
  have ex : SSet.π₀.mk (t.app _ x) = SSet.π₀.mk (t.app _ x') := by
    rw [← SSet.mapπ₀_mk, hx, SSet.mapπ₀_mk]
  have ey : SSet.π₀.mk (t.app _ y) = SSet.π₀.mk (t.app _ y') := by
    rw [← SSet.mapπ₀_mk, hy, SSet.mapπ₀_mk]
  let f : (X.curry _⦋1⦌).obj K ⟶ (X.curry _⦋0⦌).obj K ⊗ (X.curry _⦋0⦌).obj K :=
    (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app K
  have := kanComplex_tensor ((X.curry _⦋0⦌).obj K) ((X.curry _⦋0⦌).obj K)
  have key : ∀ a b : X.Obj, (lift (X.objPoint a) (X.objPoint b)).app K =
      (SSet.const ((t.app _ a, t.app _ b) :
        ((X.curry _⦋0⦌).obj K ⊗ (X.curry _⦋0⦌).obj K : SSet.{v}) _⦋0⦌) : Δ[0] ⟶ _) := fun a b => by
    rfl
  change IsHoSmall.{w} (hoPullback f ((lift (X.objPoint x) (X.objPoint y)).app K)) at h
  change IsHoSmall.{w} (hoPullback f ((lift (X.objPoint x') (X.objPoint y')).app K))
  rw [key] at h ⊢
  exact isHoSmall_hoFibre_congr f (π₀_mk_pair_eq ex ey) h

/-- In a complete fold Segal space with small classes of objects and homotopically small spaces of
arrows, the space of objects is homotopically small. -/
theorem isHoSmall_zeroSlice (hX : IsCompleteNFoldSegal X)
    (h₀ : _root_.Small.{w} (SSet.π₀ (X.obj (op (zeroIndex (n + 1))))))
    (h₁ : ∀ x y : X.Obj, IsHoSmall.{w} ((X.homSpace x y).obj (op (zeroIndex n)))) :
    IsHoSmall.{w} (X.zeroSlice _⦋0⦌) := by
  let Z := X.zeroSlice
  have hZ : IsCompleteSegalSpace Z := isCompleteSegalSpace_zeroSlice hX
  have hK := hZ.1.1
  have := isIso_map_toZero_cons X
  have hsurj : ∀ a : (Z _⦋0⦌) _⦋0⦌, ∃ x : X.Obj, X.objZero x = a := fun a => by
    refine ⟨(inv (X.map (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op)).app _ a, ?_⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id
      (X.map (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op)) _) a
  have : SSet.KanComplex (Δ[0] : SSet.{v}) := kanComplex_stdSimplex_zero
  have hK : ∀ m : ℕ, SSet.KanComplex (Z _⦋m⦌) := hK
  have := hK 0
  have := hK 1
  have := kanComplex_tensor (Z _⦋0⦌) (Z _⦋0⦌)
  have := kanComplex_invSpace hK
  have hP : ∀ a b : (Z _⦋0⦌) _⦋0⦌,
      IsHoSmall.{w} (hoPullback (SSet.const a : Δ[0] ⟶ _) (SSet.const b : Δ[0] ⟶ _)) := by
    intro a b
    obtain ⟨x, rfl⟩ := hsurj a
    obtain ⟨y, rfl⟩ := hsurj b
    let d := lift (Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
    let p : (Δ[0] : SSet.{v}) ⟶ Z _⦋0⦌ ⊗ Z _⦋0⦌ :=
      lift (SSet.const (X.objZero x)) (SSet.const (X.objZero y))
    have h : IsHoSmall.{w} (hoPullback ((invSpace Z).ι ≫ d) p) :=
      IsHoSmall.hoPullback_invSpace hK d p (h₁ x y)
    have hd : toInvSpace Z ≫ (invSpace Z).ι ≫ d =
        lift (𝟙 (Z _⦋0⦌)) (𝟙 (Z _⦋0⦌)) := by
      rw [toInvSpace_ι_assoc]
      have e : ∀ j : Fin 2, SimplexCategory.const ⦋0⦌ ⦋1⦌ j ≫ SimplexCategory.σ 0 = 𝟙 ⦋0⦌ :=
        fun j => Subsingleton.elim _ _
      ext : 1 <;> simp [d, SimplicialObject.σ, ← Functor.map_comp, ← op_comp, e]
    have := kanComplex_hoPullback ((invSpace Z).ι ≫ d) p
    have := kanComplex_hoPullback (toInvSpace Z ≫ (invSpace Z).ι ≫ d) p
    have h' := (isHoSmall_congr
      (isWeakEquivalence_hoPullback_map_fst hZ.2 ((invSpace Z).ι ≫ d) p)).2 h
    rw [hd] at h'
    have := kanComplex_hoPullback (lift (𝟙 (Z _⦋0⦌)) (𝟙 (Z _⦋0⦌))) p
    let a : (Δ[0] : SSet.{v}) ⟶ Z _⦋0⦌ := SSet.const (X.objZero x)
    let b : (Δ[0] : SSet.{v}) ⟶ Z _⦋0⦌ := SSet.const (X.objZero y)
    have := kanComplex_hoPullback a b
    exact (isHoSmall_congr (isWeakEquivalence_pathToDiagonalFibre a b)).2 h'
  refine isHoSmall_of_paths ?_ hP
  refine small_of_surjective (f := SSet.mapπ₀
    (X.map (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op)) fun c => ?_
  obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨x, rfl⟩ := hsurj a
  exact ⟨SSet.π₀.mk x, SSet.mapπ₀_mk _ _⟩

/-- In a complete fold Segal space all levels are homotopically small as soon as the space of
objects and all levels of the spaces of arrows are. -/
theorem isHoSmall_curry (hX : IsCompleteNFoldSegal X) (h₀ : IsHoSmall.{w} (X.zeroSlice _⦋0⦌))
    (h₁ : ∀ (x y : X.Obj) (K : (Fin n → SimplexCategory)ᵒᵖ),
      IsHoSmall.{w} ((X.homSpace x y).obj K))
    (a : ℕ) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsHoSmall.{w} ((X.curry _⦋a⦌).obj K) := by
  have kX : ∀ M, SSet.KanComplex (X.obj M) := fun M => hX.2.1 M.unop
  have : SSet.KanComplex (Δ[0] : SSet.{v}) := kanComplex_stdSimplex_zero
  have hc : IsEssentiallyConstant (X.curry _⦋0⦌) := hX.1.isEssentiallyConstant_curry_zero
  have hw : IsWeakEquivalence ((X.curry _⦋0⦌).map (toZero K.unop).op) := hc _
  have : SSet.KanComplex ((X.curry _⦋0⦌).obj K) := kX _
  have : SSet.KanComplex ((X.curry _⦋0⦌).obj (op (zeroIndex n))) := kX _
  have h0K : IsHoSmall.{w} ((X.curry _⦋0⦌).obj K) := (isHoSmall_congr hw).1 h₀
  have h1K : IsHoSmall.{w} ((X.curry _⦋1⦌).obj K) := by
    have : SSet.KanComplex ((X.curry _⦋1⦌).obj K) := kX _
    have := kanComplex_tensor ((X.curry _⦋0⦌).obj K) ((X.curry _⦋0⦌).obj K)
    let f := (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app K
    have : SSet.KanComplex ((X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).obj K) :=
      kanComplex_tensor ((X.curry _⦋0⦌).obj K) ((X.curry _⦋0⦌).obj K)
    refine IsHoSmall.of_hoFibres f (IsHoSmall.tensor h0K h0K) fun z => ?_
    -- some pair of objects has its degenerate image in the component of `z`
    obtain ⟨z₀, z₁⟩ := z
    have hs : ∀ t : ((X.curry _⦋0⦌).obj K) _⦋0⦌, ∃ x : X.Obj,
        SSet.π₀.mk t = SSet.π₀.mk ((X.map (toZero ((consFunctor n).obj
          (⦋0⦌, K.unop))).op).app _ x) := fun t => by
      obtain ⟨c, hc'⟩ := (IsWeakEquivalence.bijective_mapπ₀ hw).2 (SSet.π₀.mk t)
      obtain ⟨s, rfl⟩ := SSet.π₀.mk_surjective c
      have := isIso_map_toZero_cons X
      let x := (inv (X.map (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op)).app _ s
      refine ⟨x, hc'.symm.trans ?_⟩
      rw [SSet.mapπ₀_mk]
      refine congrArg SSet.π₀.mk ?_
      have hx : (X.map (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op).app _ x = s :=
        ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id
          (X.map (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op)) _) s
      rw [← hx]
      change (X.map _ ≫ X.map _).app _ x = _
      rw [← X.map_comp]
      congr 3
    obtain ⟨x, hx⟩ := hs z₀
    obtain ⟨y, hy⟩ := hs z₁
    exact isHoSmall_hoFibre_congr f (π₀_mk_pair_eq hx hy).symm (h₁ x y K)
  induction a with
  | zero => exact h0K
  | succ a ih =>
    cases a with
    | zero => exact h1K
    | succ m =>
      have hS := hX.1.1.isSegalSpace_curry_comp_evaluation K.unop
      have := hS.1 (m + 1)
      have := hS.1 1
      have := hS.1 0
      have := hS.1 (m + 1 + 1)
      have hw' := (hS.2 (m + 1) 1).isWeakEquivalence_lift
      have := kanComplex_hoPullback
        ((X.curry ⋙ (evaluation _ _).obj K).map
          (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op)
        ((X.curry ⋙ (evaluation _ _).obj K).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      have : SSet.KanComplex ((X.curry _⦋m + 1⦌).obj K) := kX _
      have : SSet.KanComplex ((X.curry _⦋1⦌).obj K) := kX _
      have : SSet.KanComplex ((X.curry _⦋0⦌).obj K) := kX _
      exact (isHoSmall_congr hw').2 (IsHoSmall.hoPullback ih h1K h0K _ _)

/-- In a complete fold Segal space with small classes of cells all levels are homotopically
small. -/
theorem isHoSmall_level : ∀ {n : ℕ} {X : NUpleSimplicialSpace.{v} n}, IsCompleteNFoldSegal X →
    HasSmallClasses.{w} X → ∀ K : (Fin n → SimplexCategory)ᵒᵖ, IsHoSmall.{w} (X.obj K)
  | 0, X, _, h, K => by
    obtain rfl : K = op (zeroIndex 0) := congrArg op (funext fun i => i.elim0)
    exact h
  | n + 1, X, hX, h, K => by
    have ih : ∀ (x y : X.Obj) (L : (Fin n → SimplexCategory)ᵒᵖ),
        IsHoSmall.{w} ((X.homSpace x y).obj L) := fun x y L => by
      obtain ⟨x', y', hx, hy, h'⟩ := h.2 x y
      exact isHoSmall_homSpace_congr hX hx hy L
        (isHoSmall_level (isCompleteNFoldSegal_homSpace hX x' y') h' L)
    have h₀ := isHoSmall_zeroSlice hX h.1 fun x y => ih x y _
    have hK : (consFunctor n).obj (K.unop 0, fun i => K.unop i.succ) = K.unop :=
      funext fun i => Fin.cases rfl (fun _ => rfl) i
    obtain ⟨k⟩ := K
    rw [← show (consFunctor n).obj (k 0, fun i => k i.succ) = k from hK]
    exact isHoSmall_curry hX h₀ ih (k 0).len (op fun i => k i.succ)

end BraidedDualizability.BrTensModel.Small
