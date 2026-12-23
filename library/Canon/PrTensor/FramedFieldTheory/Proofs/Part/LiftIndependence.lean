/-
Lifts of cells to spaces of arrows.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reduction.FirstCells
import Canon.Bridge.Proofs.HigherCat.Duals.Reflect
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Induction.Iterated
import Canon.CobordismGeneral.DualPart.Proofs.CellsLevels
import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.Lemmas.HigherCat.LoopingPath
import Canon.Lemmas.HigherCat.PathSpaceRetract
import Canon.Lemmas.HigherCat.VertexPower
import Canon.Lemmas.HigherCat.LoopDelooping
import Canon.PrTensor.Presentation

/-!
# Lifts of cells to spaces of arrows do not depend on the ends

A point of a level `X_{1, k}` lifts to spaces of arrows between various pairs of objects. Two
lifts of points in one component are joined by levelwise weak equivalences of the two spaces of
arrows into a third space, the homotopy fibre over the paths out of the first pair. Hence a
property invariant under such equivalences, such as having adjoint cells, does not depend on the
lift, also for spaces of arrows between arrows.

* `BraidedDualizability.FFT.exists_cospan_of_lifts`: the cospan.
* `BraidedDualizability.FFT.hasAdjointCells_of_lifts`: adjoints of cells of spaces of arrows
  between arrows are independent of the lift.
-/

universe v

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace BraidedDualizability.FFT

open HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open TensorCat.TCPresentation (homSpaceArrow)

variable {n : ℕ} (X : NUpleSimplicialSpace.{v} (n + 1))

/-- The degeneracy from the space of objects to all the levels `X_{0, k}`. -/
def objDegeneracy : (Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj
    (X.obj (op (zeroIndex (n + 1)))) ⟶ X.curry _⦋0⦌ where
  app k := X.map (toZero ((consFunctor n).obj (⦋0⦌, k.unop))).op
  naturality k k' φ := by
    refine (Category.id_comp _).trans ?_
    change _ = X.map _ ≫ X.map _
    rw [← X.map_comp]
    exact congrArg X.map (Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _))

/-- The source and target of the arrows. -/
noncomputable abbrev arrowEnds : X.curry _⦋1⦌ ⟶ X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌ :=
  lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)

/-- The degenerate images of pairs of objects. -/
noncomputable abbrev pairDegeneracy : (Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj
    (X.obj (op (zeroIndex (n + 1))) ⊗ X.obj (op (zeroIndex (n + 1)))) ⟶
      X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌ :=
  lift ((Functor.const _).map (fst _ _) ≫ objDegeneracy X)
    ((Functor.const _).map (snd _ _) ≫ objDegeneracy X)

/-- A pair of objects, as a point. -/
noncomputable abbrev objPairPoint (x y : X.Obj) :
    (Δ[0] : SSet.{v}) ⟶ X.obj (op (zeroIndex (n + 1))) ⊗ X.obj (op (zeroIndex (n + 1))) :=
  lift (SSet.const x) (SSet.const y)

/-- The degenerate images of two objects are those of their pair. -/
theorem lift_objPoint_eq (x y : X.Obj) :
    lift (X.objPoint x) (X.objPoint y) =
      (Functor.const _).map (objPairPoint X x y) ≫ pairDegeneracy X := by
  have h : ∀ z : X.Obj, X.objPoint z =
      (Functor.const _).map (SSet.const z) ≫ objDegeneracy X := fun z => by
    ext K : 2
    exact (SSet.const_comp _ _).symm
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [lift_fst, Category.assoc, lift_fst, ← Category.assoc, ← Functor.map_comp, lift_fst]
    exact h x
  · rw [lift_snd, Category.assoc, lift_snd, ← Category.assoc, ← Functor.map_comp, lift_snd]
    exact h y

variable {X} (kX : ∀ M, SSet.KanComplex (X.obj M))
  (hX : ∀ k, IsWeakEquivalence (X.map (toZero ((consFunctor n).obj (⦋0⦌, k))).op))

include kX hX in
/-- **The cospan of two lifts.** Two lifts of points in one component of a level `X_{1, k}` are
joined by levelwise weak equivalences of their spaces of arrows into a third space. -/
theorem exists_cospan_of_lifts {x y x' y' : X.Obj} {K : (Fin n → SimplexCategory)ᵒᵖ}
    (z : ((X.homSpace x y).obj K) _⦋0⦌) (z' : ((X.homSpace x' y').obj K) _⦋0⦌)
    (h : SSet.π₀.mk (((homSpaceArrow X x y).app K).app (op ⦋0⦌) z) =
      SSet.π₀.mk (((homSpaceArrow X x' y').app K).app (op ⦋0⦌) z')) :
    ∃ (W : NUpleSimplicialSpace.{v} n) (u : X.homSpace x y ⟶ W) (u' : X.homSpace x' y' ⟶ W),
      (∀ L, SSet.KanComplex (W.obj L)) ∧ (∀ L, IsWeakEquivalence (u.app L)) ∧
        (∀ L, IsWeakEquivalence (u'.app L)) ∧
          SSet.π₀.mk ((u.app K).app (op ⦋0⦌) z) = SSet.π₀.mk ((u'.app K).app (op ⦋0⦌) z') := by
  let O := X.obj (op (zeroIndex (n + 1)))
  have : SSet.KanComplex O := kX _
  have : SSet.KanComplex (O ⊗ O) := kanComplex_tensor O O
  have kΔ : SSet.KanComplex (Δ[0] : SSet.{v}) := kanComplex_stdSimplex_zero
  have k₁ : ∀ L, SSet.KanComplex ((X.curry _⦋1⦌).obj L) := fun L => kX _
  have k₀ : ∀ L, SSet.KanComplex ((X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).obj L) := fun L =>
    have : SSet.KanComplex ((X.curry _⦋0⦌).obj L) := kX _
    kanComplex_tensor ((X.curry _⦋0⦌).obj L) ((X.curry _⦋0⦌).obj L)
  let f := arrowEnds X
  let g := pairDegeneracy X
  -- a lift is a point of the arrows with a pair of objects under its ends
  let toE : ∀ a b, (X.homSpace a b).obj K ⟶ hoPullback (f.app K) (g.app K) := fun a b =>
    hoPullback.map (𝟙 _) (objPairPoint X a b) (𝟙 _) ((Category.comp_id _).trans
      (Category.id_comp _).symm) ((Category.comp_id _).trans
        (congrArg (fun t => t.app K) (lift_objPoint_eq X a b)))
  have : SSet.KanComplex (hoPullback (f.app K) (g.app K)) :=
    have := k₁ K; have := k₀ K
    have : SSet.KanComplex (((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj (O ⊗ O)).obj K) :=
      kanComplex_tensor O O
    kanComplex_hoPullback _ _
  have hg : IsWeakEquivalence (g.app K) :=
    have : SSet.KanComplex (((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj O).obj K) := kX _
    have : SSet.KanComplex ((X.curry _⦋0⦌).obj K) := kX _
    isWeakEquivalence_tensorHom_of_kanComplex (α := (objDegeneracy X).app K)
      (β := (objDegeneracy X).app K) (hX K.unop) (hX K.unop)
  have hfst : IsWeakEquivalence (hoPullback.fst (f.app K) (g.app K)) :=
    have := k₁ K; have := k₀ K
    have : SSet.KanComplex (((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj (O ⊗ O)).obj K) :=
      kanComplex_tensor O O
    isWeakEquivalence_hoPullback_fst_of_isWeakEquivalence _ hg
  have hE : ∀ a b (w : ((X.homSpace a b).obj K) _⦋0⦌),
      (hoPullback.fst (f.app K) (g.app K)).app (op ⦋0⦌) ((toE a b).app (op ⦋0⦌) w) =
        ((homSpaceArrow X a b).app K).app (op ⦋0⦌) w := fun a b w =>
    congrArg (fun t => t.app (op ⦋0⦌) w)
      ((hoPullback.map_fst _ _ _ _ _).trans (Category.comp_id _))
  obtain ⟨ed⟩ := nonempty_edge_of_π₀_mk_eq _
    (hfst.bijective_mapπ₀.1 (a₁ := SSet.π₀.mk ((toE x y).app (op ⦋0⦌) z))
      (a₂ := SSet.π₀.mk ((toE x' y').app (op ⦋0⦌) z')) (by
        rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, hE, hE]
        exact h))
  let e : Δ[1] ⟶ hoPullback (f.app K) (g.app K) := SSet.yonedaEquiv.symm ed.edge
  let γ : Δ[1] ⟶ O ⊗ O := e ≫ hoPullback.snd _ _
  have e₀ : intervalVertex 0 ≫ e = SSet.const ((toE x y).app (op ⦋0⦌) z) :=
    intervalVertex_zero_comp_edge ed
  have e₁ : intervalVertex 1 ≫ e = SSet.const ((toE x' y').app (op ⦋0⦌) z') :=
    intervalVertex_one_comp_edge ed
  have hsnd : ∀ a b (w : ((X.homSpace a b).obj K) _⦋0⦌),
      SSet.const ((toE a b).app (op ⦋0⦌) w) ≫ hoPullback.snd (f.app K) (g.app K) =
        objPairPoint X a b := fun a b w =>
    calc SSet.const ((toE a b).app (op ⦋0⦌) w) ≫ hoPullback.snd (f.app K) (g.app K)
        = (SSet.const w ≫ toE a b) ≫ hoPullback.snd (f.app K) (g.app K) := by
          rw [SSet.const_comp w (toE a b)]
      _ = (SSet.const w ≫ hoPullback.snd _ _) ≫ objPairPoint X a b :=
          (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hoPullback.map_snd _ _ _ _ _)).trans
            (Category.assoc _ _ _).symm)
      _ = objPairPoint X a b :=
          (congrArg (· ≫ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ (𝟙 _))).trans
            (Category.id_comp _)
  have γ₀ : intervalVertex 0 ≫ γ = objPairPoint X x y :=
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) e₀)).trans (hsnd x y z)
  have γ₁ : intervalVertex 1 ≫ γ = objPairPoint X x' y' :=
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) e₁)).trans (hsnd x' y' z')
  -- the paths out of the first pair
  let b : (Δ[0] : SSet.{v}) ⟶ O ⊗ O := objPairPoint X x y
  let P := hoPullback b (𝟙 (O ⊗ O))
  have : SSet.KanComplex P := kanComplex_hoPullback _ _
  have hP : IsWeakEquivalence (hoPullback.fst b (𝟙 (O ⊗ O))) :=
    isWeakEquivalence_hoPullback_fst_of_isIso b (𝟙 _)
  let s : Δ[1] ⟶ P := hoPullback.mk (SSet.stdSimplex.isTerminalObj₀.from _) γ
    (MonoidalClosed.curry (intervalMin ≫ γ))
    (by
      rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, pathSpace.incl, ← Category.assoc,
        lift_const_zero_id_intervalMin]
      exact (congrArg (_ ≫ ·) γ₀.symm).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ γ) (SSet.comp_const _ _))))
    (by
      rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, pathSpace.incl, ← Category.assoc,
        lift_const_one_id_intervalMin, Category.id_comp, Category.comp_id])
  have hs : ∀ i, IsWeakEquivalence (intervalVertex i ≫ s) := fun i =>
    IsWeakEquivalence.of_comp_right hP (by
      rw [SSet.stdSimplex.isTerminalObj₀.hom_ext ((intervalVertex i ≫ s) ≫ hoPullback.fst b _)
        (𝟙 _)]
      exact isWeakEquivalence_id _)
  let g' : (Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj P ⟶
      X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌ :=
    (Functor.const _).map (hoPullback.snd b (𝟙 _)) ≫ g
  let W := hoPullbackFunctor f g'
  have hpt : ∀ i a c, intervalVertex i ≫ γ = objPairPoint X a c →
      lift (X.objPoint a) (X.objPoint c) ≫ 𝟙 _ =
        (Functor.const _).map (intervalVertex i ≫ s) ≫ g' := fun i a c hac => by
    rw [Category.comp_id, lift_objPoint_eq, ← Category.assoc, ← Functor.map_comp,
      Category.assoc, hoPullback.mk_snd, hac]
  let toW : ∀ i a c, intervalVertex i ≫ γ = objPairPoint X a c → (X.homSpace a c ⟶ W) :=
    fun i a c hac => hoPullbackFunctor.map (𝟙 _) ((Functor.const _).map (intervalVertex i ≫ s))
      (𝟙 _) ((Category.comp_id _).trans (Category.id_comp _).symm) (hpt i a c hac)
  have htoW : ∀ i a c hac L, IsWeakEquivalence ((toW i a c hac).app L) := fun i a c hac L => by
    have := k₁ L; have := k₀ L
    have : SSet.KanComplex (((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj
        (Δ[0] : SSet.{v})).obj L) := kΔ
    have : SSet.KanComplex (((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj P).obj L) :=
      kanComplex_hoPullback _ _
    dsimp only [toW, hoPullbackFunctor.map]
    exact isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id _) (hs i)
      (isWeakEquivalence_id _) _ _
  refine ⟨W, toW 0 x y γ₀, toW 1 x' y' γ₁, fun L => ?_, htoW 0 x y γ₀, htoW 1 x' y' γ₁, ?_⟩
  · have := k₁ L; have := k₀ L
    have : SSet.KanComplex (((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj P).obj L) :=
      kanComplex_hoPullback _ _
    exact kanComplex_hoPullback _ _
  -- the path between the lifts, over the paths out of the first pair
  have hp₁ : (s ≫ hoPullback.snd b (𝟙 _)) ≫ g.app K =
      (e ≫ hoPullback.path _ _) ≫ pathSpace.ev _ 1 := by
    rw [hoPullback.mk_snd, Category.assoc, Category.assoc]
    exact congrArg (e ≫ ·) (hoPullback.condition₁ _ _)
  let eW : Δ[1] ⟶ hoPullback (f.app K) (g'.app K) :=
    hoPullback.mk (e ≫ hoPullback.fst _ _) s (e ≫ hoPullback.path _ _)
      (by rw [Category.assoc, Category.assoc, hoPullback.condition₀])
      ((Category.assoc _ _ _).symm.trans hp₁)
  have key : ∀ i a c (hac : intervalVertex i ≫ γ = objPairPoint X a c)
      (w : ((X.homSpace a c).obj K) _⦋0⦌),
      intervalVertex i ≫ e = SSet.const ((toE a c).app (op ⦋0⦌) w) →
      intervalVertex i ≫ eW = SSet.const (((toW i a c hac).app K).app (op ⦋0⦌) w) := by
    intro i a c hac w hw
    rw [← SSet.const_comp w] at hw ⊢
    refine (hoPullback.comp_mk _ _ _ _ _ _).trans ?_
    have h₁ : (toW i a c hac).app K ≫ hoPullback.fst (f.app K) (g'.app K) =
        hoPullback.fst _ _ ≫ 𝟙 _ := by
      dsimp only [toW, hoPullbackFunctor.map]
      exact hoPullback.map_fst _ _ _ _ _
    have h₂ : (toW i a c hac).app K ≫ hoPullback.snd (f.app K) (g'.app K) =
        hoPullback.snd _ _ ≫ intervalVertex i ≫ s := by
      dsimp only [toW, hoPullbackFunctor.map]
      exact hoPullback.map_snd _ _ _ _ _
    have h₃ : (toW i a c hac).app K ≫ hoPullback.path (f.app K) (g'.app K) =
        hoPullback.path _ _ ≫ (ihom Δ[1]).map (𝟙 _) := by
      dsimp only [toW, hoPullbackFunctor.map]
      exact hoPullback.map_path _ _ _ _ _
    refine hoPullback.hom_ext ?_ ?_ ?_
    · rw [hoPullback.mk_fst]
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hw)).trans ?_
      exact (Category.assoc _ _ _).trans ((congrArg (SSet.const w ≫ ·)
        ((hoPullback.map_fst _ _ _ _ _).trans h₁.symm)).trans (Category.assoc _ _ _).symm)
    · rw [hoPullback.mk_snd]
      exact (((Category.assoc _ _ _).trans (congrArg (SSet.const w ≫ ·) h₂)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ intervalVertex i ≫ s)
          (SSet.stdSimplex.isTerminalObj₀.hom_ext _ (𝟙 _))).trans (Category.id_comp _)))).symm
    · rw [hoPullback.mk_path]
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hw)).trans ?_
      exact (Category.assoc _ _ _).trans ((congrArg (SSet.const w ≫ ·)
        ((hoPullback.map_path _ _ _ _ _).trans h₃.symm)).trans (Category.assoc _ _ _).symm)
  refine SSet.π₀.sound (SSet.Edge.mk (SSet.yonedaEquiv eW) ?_ ?_)
  · refine ((SSet.stdSimplex.yonedaEquiv_δ_comp eW 1).symm.trans ?_)
    rw [SSet.stdSimplex.δ_one_eq_const]
    exact (congrArg SSet.yonedaEquiv (key 0 x y γ₀ z e₀)).trans (SSet.yonedaEquiv_const _)
  · refine ((SSet.stdSimplex.yonedaEquiv_δ_comp eW 0).symm.trans ?_)
    rw [SSet.stdSimplex.δ_zero_eq_const]
    exact (congrArg SSet.yonedaEquiv (key 1 x' y' γ₁ z' e₁)).trans (SSet.yonedaEquiv_const _)

section Nested

open PrTensor.BrTensPresentation (arrowsOver)

/-- The degeneracies of objects of a complete space are weak equivalences. -/
theorem isWeakEquivalence_objDegeneracy {N : ℕ} {Y : NUpleSimplicialSpace.{v} (N + 1)}
    (hY : IsCompleteNFoldSegal Y) (k : Fin N → SimplexCategory) :
    IsWeakEquivalence (Y.map (toZero ((consFunctor N).obj (⦋0⦌, k))).op) :=
  CobordismGeneral.DualPart.isWeakEquivalence_map_of_globular (i := (0 : Fin (N + 1)))
    (hY.1.2 0) _ (fun i hi => absurd hi (Fin.not_lt_zero i)) rfl rfl

/-- **The cospan of two lifts to arrows between arrows**, of a 4-fold space. -/
theorem exists_cospan_of_nested_lifts {X : NUpleSimplicialSpace.{v} 4}
    (hX : IsCompleteNFoldSegal X) {x y x' y' : X.Obj}
    {c d : (X.homSpace x y).Obj} {c' d' : (X.homSpace x' y').Obj}
    {K : (Fin 2 → SimplexCategory)ᵒᵖ}
    (z : (((X.homSpace x y).homSpace c d).obj K) _⦋0⦌)
    (z' : (((X.homSpace x' y').homSpace c' d').obj K) _⦋0⦌)
    (h : SSet.π₀.mk (((arrowsOver (homSpaceArrow X x y) c d).app K).app (op ⦋0⦌) z) =
      SSet.π₀.mk (((arrowsOver (homSpaceArrow X x' y') c' d').app K).app (op ⦋0⦌) z')) :
    ∃ (W₁ W₂ W₃ : NUpleSimplicialSpace.{v} 2) (u : (X.homSpace x y).homSpace c d ⟶ W₁)
      (u' : (X.homSpace x' y').homSpace c' d' ⟶ W₂) (w : W₁ ⟶ W₃) (w' : W₂ ⟶ W₃),
      (∀ L, SSet.KanComplex (W₁.obj L) ∧ SSet.KanComplex (W₂.obj L) ∧
        SSet.KanComplex (W₃.obj L)) ∧
      (∀ L, IsWeakEquivalence (u.app L) ∧ IsWeakEquivalence (u'.app L) ∧
        IsWeakEquivalence (w.app L) ∧ IsWeakEquivalence (w'.app L)) ∧
      SSet.π₀.mk ((w.app K).app (op ⦋0⦌) ((u.app K).app (op ⦋0⦌) z)) =
        SSet.π₀.mk ((w'.app K).app (op ⦋0⦌) ((u'.app K).app (op ⦋0⦌) z')) := by
  let H := X.homSpace x y
  let H' := X.homSpace x' y'
  have kX : ∀ M, SSet.KanComplex (X.obj M) := fun M => hX.2.1 M.unop
  have kH : ∀ M, SSet.KanComplex (H.obj M) := kanComplex_homSpace_obj kX x y
  have kH' : ∀ M, SSet.KanComplex (H'.obj M) := kanComplex_homSpace_obj kX x' y'
  let K₁ : (Fin 3 → SimplexCategory)ᵒᵖ := op ((consFunctor 2).obj (⦋1⦌, K.unop))
  obtain ⟨W, u, u', kW, hu, hu', e⟩ := exists_cospan_of_lifts kX
    (isWeakEquivalence_objDegeneracy hX) (K := K₁)
    (((homSpaceArrow H c d).app K).app (op ⦋0⦌) z)
    (((homSpaceArrow H' c' d').app K).app (op ⦋0⦌) z') h
  have hW : ∀ k, IsWeakEquivalence (W.map (toZero ((consFunctor 2).obj (⦋0⦌, k))).op) := fun k =>
    (hu _).of_comp_left (by
      rw [← u.naturality]
      exact (isWeakEquivalence_objDegeneracy (isCompleteNFoldSegal_homSpace hX x y) k).comp (hu _))
  have hz : ((homSpaceArrow W _ _).app K).app (op ⦋0⦌)
        (((homSpaceMap u c d).app K).app (op ⦋0⦌) z) =
      (u.app K₁).app (op ⦋0⦌) (((homSpaceArrow H c d).app K).app (op ⦋0⦌) z) :=
    congrArg (fun t => (t.app K).app (op ⦋0⦌) z) (homSpaceMapOfEq_comp_fst u rfl rfl)
  have hz' : ((homSpaceArrow W _ _).app K).app (op ⦋0⦌)
        (((homSpaceMap u' c' d').app K).app (op ⦋0⦌) z') =
      (u'.app K₁).app (op ⦋0⦌) (((homSpaceArrow H' c' d').app K).app (op ⦋0⦌) z') :=
    congrArg (fun t => (t.app K).app (op ⦋0⦌) z') (homSpaceMapOfEq_comp_fst u' rfl rfl)
  obtain ⟨W₃, w, w', kW₃, hw, hw', e'⟩ := exists_cospan_of_lifts kW hW
    (((homSpaceMap u c d).app K).app (op ⦋0⦌) z)
    (((homSpaceMap u' c' d').app K).app (op ⦋0⦌) z') (by rw [hz, hz']; exact e)
  exact ⟨_, _, W₃, homSpaceMap u c d, homSpaceMap u' c' d', w, w',
    fun L => ⟨kanComplex_homSpace_obj kW _ _ L, kanComplex_homSpace_obj kW _ _ L, kW₃ L⟩,
    fun L => ⟨isWeakEquivalence_homSpaceMapOfEq_app u rfl rfl kH kW hu L,
      isWeakEquivalence_homSpaceMapOfEq_app u' rfl rfl kH' kW hu' L, hw L, hw' L⟩, e'⟩

/-- **Adjoint cells do not depend on the lift**, for cells of spaces of arrows between
arrows. -/
theorem hasAdjointCells_of_lifts {X : NUpleSimplicialSpace.{v} 4} (hX : IsCompleteNFoldSegal X)
    {x y x' y' : X.Obj} {c d : (X.homSpace x y).Obj} {c' d' : (X.homSpace x' y').Obj}
    (z : levelPoint (((X.homSpace x y).homSpace c d).cells 1) 1)
    (z' : levelPoint (((X.homSpace x' y').homSpace c' d').cells 1) 1)
    (h : SSet.π₀.mk (((arrowsOver (homSpaceArrow X x y) c d).app _).app (op ⦋0⦌) z) =
      SSet.π₀.mk (((arrowsOver (homSpaceArrow X x' y') c' d').app _).app (op ⦋0⦌) z'))
    (hz : HasAdjointCells (((X.homSpace x y).homSpace c d).cells 1) z) :
    HasAdjointCells (((X.homSpace x' y').homSpace c' d').cells 1) z' := by
  obtain ⟨W₁, W₂, W₃, u, u', w, w', kW, hw, e⟩ := exists_cospan_of_nested_lifts hX z z' h
  have kH : ∀ M, SSet.KanComplex (((X.homSpace x' y').homSpace c' d').obj M) :=
    kanComplex_homSpace_obj (kanComplex_homSpace_obj (fun M => hX.2.1 M.unop) x' y') c' d'
  refine HasAdjointCells.of_map (cellsMap 1 u') (fun _ _ => kH _) (fun _ _ => (kW _).2.1)
    (fun _ _ => (hw _).2.1) ?_
  refine HasAdjointCells.of_map (cellsMap 1 w') (fun _ _ => (kW _).2.1) (fun _ _ => (kW _).2.2)
    (fun _ _ => (hw _).2.2.2) ?_
  exact (((hz.map (cellsMap 1 u))).map (cellsMap 1 w)).congr e

end Nested

end BraidedDualizability.FFT
