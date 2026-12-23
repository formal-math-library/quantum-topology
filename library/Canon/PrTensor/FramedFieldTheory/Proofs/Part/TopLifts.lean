/-
3-cells whose lifts to spaces of arrows between arrows have adjoints.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.AdjointArrows
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.PinnedComposition
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.LiftIndependence

/-!
# Cells whose lifts have adjoints

A point of the level `(1, 1, 1, 0)` of a complete 4-fold Segal space has an adjointable lift when
some, equivalently every, lift of it to a space of arrows between arrows has adjoints up to
paths. Images, degenerate points and composites in each direction keep this.

## Main results

* `BraidedDualizability.FramedPart.HasAdjointLift`, `HasAdjointLiftAt`: the property.
* `BraidedDualizability.FramedPart.hasAdjointLift_iff`: it is read at any lift.
* `BraidedDualizability.FramedPart.HasAdjointLift.map`, `hasAdjointLiftAt_of_flat`,
  `hasAdjointLift_third`, `hasAdjointLiftAt_comp`: its closure.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart
open TensorCat.TCPresentation (homSpaceArrow)
open PrTensor.BrTensPresentation (arrowsOver)
open BraidedDualizability.Reading

namespace BraidedDualizability.FramedPart

/-- The index of 1-cells of a 2-fold space. -/
abbrev cellShape : Fin 2 → SimplexCategory :=
  (cellIndexFunctor 1 2).obj (⦋1⦌, ⦋0⦌)

/-- The index `(1, 1, 0)`. -/
abbrev arrowShape : Fin 3 → SimplexCategory :=
  (consFunctor 2).obj (⦋1⦌, cellShape)

/-- The index `(1, 1, 1, 0)`. -/
abbrev threeShape : Fin 4 → SimplexCategory :=
  (consFunctor 3).obj (⦋1⦌, arrowShape)

/-- Some lift of a point of the level `(1, 1, 0)` to a space of arrows has adjoints up to
paths. -/
def HasAdjointArrowLift (H : NUpleSimplicialSpace.{u} 3)
    (w : (H.obj (op arrowShape)) _⦋0⦌) : Prop :=
  ∃ (c d : H.Obj) (z : levelPoint ((H.homSpace c d).cells 1) 1),
    SSet.π₀.mk (((homSpaceArrow H c d).app (op cellShape)).app (op ⦋0⦌) z) = SSet.π₀.mk w ∧
      HasAdjointCells _ z

/-- Some lift of a point of the level `(1, 1, 1, 0)` to a space of arrows between arrows has
adjoints up to paths. -/
def HasAdjointLift (X : NUpleSimplicialSpace.{u} 4) (w : (X.obj (op threeShape)) _⦋0⦌) : Prop :=
  ∃ (x y : X.Obj) (z : ((X.homSpace x y).obj (op arrowShape)) _⦋0⦌),
    SSet.π₀.mk (((homSpaceArrow X x y).app (op arrowShape)).app (op ⦋0⦌) z) = SSet.π₀.mk w ∧
      HasAdjointArrowLift (X.homSpace x y) z

/-- `HasAdjointLift` at an index equal to `(1, 1, 1, 0)`. -/
def HasAdjointLiftAt (X : NUpleSimplicialSpace.{u} 4) (σ : Fin 4 → SimplexCategory)
    (w : (X.obj (op σ)) _⦋0⦌) : Prop :=
  ∀ e : threeShape = σ, HasAdjointLift X ((X.map (eqToHom e).op).app (op ⦋0⦌) w)

/-- A component of an identification of indices. -/
theorem eqToHom_component {N : ℕ} {a b : Fin N → SimplexCategory} (e : a = b) (j : Fin N) :
    (eqToHom e : a ⟶ b) j = eqToHom (congrFun e j) := by
  subst e
  rfl

/-- Two restrictions in succession. -/
theorem map_map_point {N : ℕ} (Z : NUpleSimplicialSpace.{u} N) {a b c : Fin N → SimplexCategory}
    (f : a ⟶ b) (g : b ⟶ c) (z : (Z.obj (op c)) _⦋0⦌) :
    (Z.map f.op).app (op ⦋0⦌) ((Z.map g.op).app (op ⦋0⦌) z) =
      (Z.map (f ≫ g).op).app (op ⦋0⦌) z := by
  rw [op_comp, Functor.map_comp, NatTrans.comp_app_apply]

theorem HasAdjointArrowLift.congr {H : NUpleSimplicialSpace.{u} 3}
    {w w' : (H.obj (op arrowShape)) _⦋0⦌} (e : SSet.π₀.mk w = SSet.π₀.mk w')
    (h : HasAdjointArrowLift H w) : HasAdjointArrowLift H w' := by
  obtain ⟨c, d, z, hz, ha⟩ := h
  exact ⟨c, d, z, hz.trans e, ha⟩

/-- The property only depends on the path component. -/
theorem HasAdjointLift.congr {X : NUpleSimplicialSpace.{u} 4}
    {w w' : (X.obj (op threeShape)) _⦋0⦌} (e : SSet.π₀.mk w = SSet.π₀.mk w')
    (h : HasAdjointLift X w) : HasAdjointLift X w' := by
  obtain ⟨x, y, z, hz, ha⟩ := h
  exact ⟨x, y, z, hz.trans e, ha⟩

/-- The property only depends on the path component. -/
theorem hasAdjointLiftAt_congr {X : NUpleSimplicialSpace.{u} 4} {σ : Fin 4 → SimplexCategory}
    {w w' : (X.obj (op σ)) _⦋0⦌} (e : SSet.π₀.mk w = SSet.π₀.mk w')
    (h : HasAdjointLiftAt X σ w) : HasAdjointLiftAt X σ w' :=
  fun he => (h he).congr (π₀_mk_app_eq _ e)

/-- Every object of a complete space is equivalent to one among all. -/
theorem exists_mem_univ {n : ℕ} {X : NUpleSimplicialSpace.{u} n}
    (hX : IsCompleteNFoldSegal X) (x : X.Obj) :
    ∃ r ∈ (Set.univ : Set X.Obj), IsEquivalentObj X r x :=
  ⟨x, Set.mem_univ x, (isEquivalentObj_iff_of_isCompleteNFoldSegal hX x x).2 rfl⟩

/-- The property at a lift to a space of arrows. -/
theorem hasAdjointArrowLift_iff {H : NUpleSimplicialSpace.{u} 3} (hH : IsCompleteNFoldSegal H)
    {c d : H.Obj} (z : levelPoint ((H.homSpace c d).cells 1) 1) :
    HasAdjointArrowLift H (((homSpaceArrow H c d).app (op cellShape)).app (op ⦋0⦌) z) ↔
      HasAdjointCells _ z := by
  refine ⟨fun ⟨c', d', z', e, hz'⟩ => ?_, fun hz => ⟨c, d, z, rfl, hz⟩⟩
  have kH : ∀ M, SSet.KanComplex (H.obj M) := fun M => hH.2.1 M.unop
  obtain ⟨W, v, v', kW, -, hv', e'⟩ := FFT.exists_cospan_of_lifts kH
    (FFT.isWeakEquivalence_objDegeneracy hH) (K := op cellShape) z' z e
  exact HasAdjointCells.of_map (cellsMap 1 v') (fun _ _ => kanComplex_homSpace_obj kH c d _)
    (fun _ _ => kW _) (fun _ _ => hv' _) ((hz'.map (cellsMap 1 v)).congr e')

variable {X : NUpleSimplicialSpace.{u} 4}

/-- The property at a lift to a space of arrows between arrows. -/
theorem hasAdjointLift_iff (hX : IsCompleteNFoldSegal X) {x y : X.Obj}
    {c d : (X.homSpace x y).Obj}
    (z : levelPoint (((X.homSpace x y).homSpace c d).cells 1) 1) :
    HasAdjointLift X (((homSpaceArrow X x y).app (op arrowShape)).app (op ⦋0⦌)
        (((homSpaceArrow _ c d).app (op cellShape)).app (op ⦋0⦌) z)) ↔
      HasAdjointCells _ z := by
  refine ⟨fun ⟨x', y', w, e, c', d', z', e', hz'⟩ => ?_,
    fun hz => ⟨x, y, _, rfl, c, d, z, rfl, hz⟩⟩
  exact FFT.hasAdjointCells_of_lifts hX z' z
    ((π₀_mk_app_eq ((homSpaceArrow X x' y').app (op arrowShape)) e').trans e) hz'

/-- The property at a lift to a space of arrows. -/
theorem hasAdjointLift_iff_arrowLift (hX : IsCompleteNFoldSegal X) {x y : X.Obj}
    (w : ((X.homSpace x y).obj (op arrowShape)) _⦋0⦌) :
    HasAdjointLift X (((homSpaceArrow X x y).app (op arrowShape)).app (op ⦋0⦌) w) ↔
      HasAdjointArrowLift (X.homSpace x y) w := by
  refine ⟨fun h => ?_, fun h => ⟨x, y, w, rfl, h⟩⟩
  have hH := isCompleteNFoldSegal_homSpace hX x y
  obtain ⟨c, -, d, -, z, hz⟩ := exists_homSpace_lift hH Set.univ (exists_mem_univ hH) cellShape w
  subst hz
  exact ⟨c, d, z, rfl, (hasAdjointLift_iff hX z).1 h⟩

section Maps

/-- Maps carry the property to the images. -/
theorem HasAdjointArrowLift.map {H H' : NUpleSimplicialSpace.{u} 3} (F : H ⟶ H')
    {w : (H.obj (op arrowShape)) _⦋0⦌} (h : HasAdjointArrowLift H w) :
    HasAdjointArrowLift H' ((F.app (op arrowShape)).app (op ⦋0⦌) w) := by
  obtain ⟨c, d, z, hz, ha⟩ := h
  refine ⟨_, _, ((homSpaceMap F c d).app (op cellShape)).app (op ⦋0⦌) z, ?_,
    ha.map (cellsMap 1 (homSpaceMap F c d))⟩
  refine Eq.trans (congrArg SSet.π₀.mk ?_) (π₀_mk_app_eq (F.app (op arrowShape)) hz)
  exact congrArg (fun t => t.app (op ⦋0⦌) z) (homSpaceMap_app_comp_fst F c d (op cellShape))

/-- Maps carry the property to the images. -/
theorem HasAdjointLift.map {X' : NUpleSimplicialSpace.{u} 4} (F : X ⟶ X')
    {w : (X.obj (op threeShape)) _⦋0⦌} (h : HasAdjointLift X w) :
    HasAdjointLift X' ((F.app (op threeShape)).app (op ⦋0⦌) w) := by
  obtain ⟨x, y, z, hz, ha⟩ := h
  refine ⟨_, _, _, ?_, ha.map (homSpaceMap F x y)⟩
  refine Eq.trans (congrArg SSet.π₀.mk ?_) (π₀_mk_app_eq (F.app (op threeShape)) hz)
  exact congrArg (fun t => t.app (op ⦋0⦌) z) (homSpaceMap_app_comp_fst F x y (op arrowShape))

/-- Maps carry the property to the images, at any index. -/
theorem HasAdjointLiftAt.map {X' : NUpleSimplicialSpace.{u} 4} (F : X ⟶ X')
    {σ : Fin 4 → SimplexCategory} {w : (X.obj (op σ)) _⦋0⦌} (h : HasAdjointLiftAt X σ w) :
    HasAdjointLiftAt X' σ ((F.app (op σ)).app (op ⦋0⦌) w) := fun e => by
  have := (h e).map F
  refine this.congr (congrArg SSet.π₀.mk ?_)
  exact congrArg (fun t => t.app (op ⦋0⦌) w) (F.naturality (eqToHom e).op)

/-- The property passes along the third leg of a pair span. -/
theorem hasAdjointArrowLift_third {P A B C : NUpleSimplicialSpace.{u} 3} {α : P ⟶ A}
    {β : P ⟶ B} (hP : IsCompleteNFoldSegal P) (h : IsPairSpan α β) (γ : P ⟶ C)
    (t : (P.obj (op arrowShape)) _⦋0⦌)
    (hα : HasAdjointArrowLift A ((α.app (op arrowShape)).app (op ⦋0⦌) t))
    (hβ : HasAdjointArrowLift B ((β.app (op arrowShape)).app (op ⦋0⦌) t)) :
    HasAdjointArrowLift C ((γ.app (op arrowShape)).app (op ⦋0⦌) t) := by
  obtain ⟨c, -, d, -, z, hz⟩ := exists_homSpace_lift hP Set.univ (exists_mem_univ hP) cellShape t
  subst hz
  have side : ∀ {E : NUpleSimplicialSpace.{u} 3} (δ : P ⟶ E),
      ((homSpaceArrow E _ _).app (op cellShape)).app (op ⦋0⦌)
          (((homSpaceMap δ c d).app (op cellShape)).app (op ⦋0⦌) z) =
        (δ.app (op arrowShape)).app (op ⦋0⦌)
          (((homSpaceArrow P c d).app (op cellShape)).app (op ⦋0⦌) z) :=
    fun δ => congrArg (fun s => s.app (op ⦋0⦌) z) (homSpaceMap_app_comp_fst δ c d (op cellShape))
  rw [← side] at hα hβ ⊢
  exact ⟨_, _, _, rfl, IsPairSpan.hasAdjointCells_third (n := 0) (h.homSpace c d)
      (homSpaceMap γ c d) z
    ((hasAdjointArrowLift_iff h.fst_complete _).1 hα)
    ((hasAdjointArrowLift_iff h.snd_complete _).1 hβ)⟩

/-- The property passes along the third leg of a pair span. -/
theorem hasAdjointLift_third {P A B C : NUpleSimplicialSpace.{u} 4} {α : P ⟶ A}
    {β : P ⟶ B} (hP : IsCompleteNFoldSegal P) (h : IsPairSpan α β) (γ : P ⟶ C)
    (t : (P.obj (op threeShape)) _⦋0⦌)
    (hα : HasAdjointLift A ((α.app (op threeShape)).app (op ⦋0⦌) t))
    (hβ : HasAdjointLift B ((β.app (op threeShape)).app (op ⦋0⦌) t)) :
    HasAdjointLift C ((γ.app (op threeShape)).app (op ⦋0⦌) t) := by
  obtain ⟨x, -, y, -, z, hz⟩ := exists_homSpace_lift hP Set.univ (exists_mem_univ hP) arrowShape t
  subst hz
  have side : ∀ {E : NUpleSimplicialSpace.{u} 4} (δ : P ⟶ E),
      ((homSpaceArrow E _ _).app (op arrowShape)).app (op ⦋0⦌)
          (((homSpaceMap δ x y).app (op arrowShape)).app (op ⦋0⦌) z) =
        (δ.app (op threeShape)).app (op ⦋0⦌)
          (((homSpaceArrow P x y).app (op arrowShape)).app (op ⦋0⦌) z) :=
    fun δ => congrArg (fun s => s.app (op ⦋0⦌) z) (homSpaceMap_app_comp_fst δ x y (op arrowShape))
  rw [← side] at hα hβ ⊢
  exact ⟨_, _, _, rfl, hasAdjointArrowLift_third (isCompleteNFoldSegal_homSpace hP x y)
    (h.homSpace x y) (homSpaceMap γ x y) z
    ((hasAdjointLift_iff_arrowLift h.fst_complete _).1 hα)
    ((hasAdjointLift_iff_arrowLift h.snd_complete _).1 hβ)⟩

end Maps

section Composites

/-- Every point of a level `X_{2, k}` of a complete space lifts to a space of composition
witnesses. -/
theorem exists_compSpace_lift {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)}
    (hX : IsCompleteNFoldSegal X) (k : Fin n → SimplexCategory)
    (p : ((X.curry _⦋2⦌).obj (op k)) _⦋0⦌) :
    ∃ (x y z : X.Obj) (t : ((X.compSpace x y z).obj (op k)) _⦋0⦌),
      (hoPullback.fst _ _).app (op ⦋0⦌) t = p := by
  let O := (X.curry _⦋0⦌).obj (op k)
  have : SSet.KanComplex O := hX.2.1 _
  have : SSet.KanComplex (O ⊗ O) := kanComplex_tensor O O
  have : SSet.KanComplex (O ⊗ (O ⊗ O)) := kanComplex_tensor O (O ⊗ O)
  have : SSet.KanComplex ((X.curry _⦋0⦌ ⊗ (X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌)).obj (op k)) := this
  obtain ⟨x, -, ex⟩ := exists_objPoint_π₀_eq hX Set.univ (exists_mem_univ hX) k
    (((X.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op).app (op k)).app (op ⦋0⦌) p)
  obtain ⟨y, -, ey⟩ := exists_objPoint_π₀_eq hX Set.univ (exists_mem_univ hX) k
    (((X.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op).app (op k)).app (op ⦋0⦌) p)
  obtain ⟨z, -, ez⟩ := exists_objPoint_π₀_eq hX Set.univ (exists_mem_univ hX) k
    (((X.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op).app (op k)).app (op ⦋0⦌) p)
  have point : ∀ w : X.Obj,
      ((X.objPoint w).app (op k)).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))) =
        (X.map (toZero ((consFunctor n).obj (⦋0⦌, k))).op).app (op ⦋0⦌) w := fun w =>
    (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv (Category.id_comp _)).trans (SSet.yonedaEquiv_const _))
  obtain ⟨t, ht⟩ := exists_hoPullback_point
    ((lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op)
      (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op)
        (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op))).app (op k))
    ((lift (X.objPoint x) (lift (X.objPoint y) (X.objPoint z))).app (op k))
    (a := p) (b := SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))
    (π₀_mk_prod_eq (A := O) (B := O ⊗ O)
      (ex.symm.trans (congrArg SSet.π₀.mk (point x).symm))
      (π₀_mk_prod_eq (A := O) (B := O) (ey.symm.trans (congrArg SSet.π₀.mk (point y).symm))
        (ez.symm.trans (congrArg SSet.π₀.mk (point z).symm))))
  exact ⟨x, y, z, t, ht⟩

variable {n : ℕ} (Z : NUpleSimplicialSpace.{u} (n + 1)) (a b e : Z.Obj)
  (K : (Fin n → SimplexCategory)ᵒᵖ)

/-- The first side of a witness. -/
theorem homSpaceArrow_compFirst :
    (Z.compFirst a b e).app K ≫ (homSpaceArrow Z a b).app K =
      hoPullback.fst _ _ ≫ (Z.curry.δ 2).app K :=
  congrArg (fun t => NatTrans.app t K) (hoPullbackFunctor.map_fst _ _ _ _ _)

/-- The second side of a witness. -/
theorem homSpaceArrow_compSecond :
    (Z.compSecond a b e).app K ≫ (homSpaceArrow Z b e).app K =
      hoPullback.fst _ _ ≫ (Z.curry.δ 0).app K :=
  congrArg (fun t => NatTrans.app t K) (hoPullbackFunctor.map_fst _ _ _ _ _)

/-- The composite of a witness. -/
theorem homSpaceArrow_compComposite :
    (Z.compComposite a b e).app K ≫ (homSpaceArrow Z a e).app K =
      hoPullback.fst _ _ ≫ (Z.curry.δ 1).app K :=
  congrArg (fun t => NatTrans.app t K) (hoPullbackFunctor.map_fst _ _ _ _ _)

end Composites

/-- Composites in the first direction of the spaces of arrows keep the property. -/
theorem hasAdjointArrowLift_comp {H : NUpleSimplicialSpace.{u} 3} (hH : IsCompleteNFoldSegal H)
    (p : ((H.curry _⦋2⦌).obj (op cellShape)) _⦋0⦌)
    (h₂ : HasAdjointArrowLift H (((H.curry.δ 2).app (op cellShape)).app (op ⦋0⦌) p))
    (h₀ : HasAdjointArrowLift H (((H.curry.δ 0).app (op cellShape)).app (op ⦋0⦌) p)) :
    HasAdjointArrowLift H (((H.curry.δ 1).app (op cellShape)).app (op ⦋0⦌) p) := by
  obtain ⟨a, b, e, t, ht⟩ := exists_compSpace_lift hH cellShape p
  have e₂ := congrArg (fun s => s.app (op ⦋0⦌) t) (homSpaceArrow_compFirst H a b e (op cellShape))
  have e₀ := congrArg (fun s => s.app (op ⦋0⦌) t) (homSpaceArrow_compSecond H a b e (op cellShape))
  have e₁ := congrArg (fun s => s.app (op ⦋0⦌) t)
    (homSpaceArrow_compComposite H a b e (op cellShape))
  replace e₂ := e₂.trans (congrArg (((H.curry.δ 2).app (op cellShape)).app (op ⦋0⦌)) ht)
  replace e₀ := e₀.trans (congrArg (((H.curry.δ 0).app (op cellShape)).app (op ⦋0⦌)) ht)
  replace e₁ := e₁.trans (congrArg (((H.curry.δ 1).app (op cellShape)).app (op ⦋0⦌)) ht)
  rw [← e₂] at h₂
  rw [← e₀] at h₀
  exact ⟨a, e, _, congrArg SSet.π₀.mk e₁,
    IsPairSpan.hasAdjointCells_third (n := 0) (isPairSpan_comp hH a b e) (H.compComposite a b e) t
      ((hasAdjointArrowLift_iff hH _).1 h₂) ((hasAdjointArrowLift_iff hH _).1 h₀)⟩

/-- The composite of a triangle of 1-cells with adjoints has adjoints. -/
theorem hasAdjointCells_triangle {H : NUpleSimplicialSpace.{u} 2} (hH : IsCompleteNFoldSegal H)
    (t : levelPoint (H.cells 1) 2)
    (h₂ : HasAdjointCells (H.cells 1) ((((H.cells 1).δ 2).app (op ⦋0⦌)).app (op ⦋0⦌) t))
    (h₀ : HasAdjointCells (H.cells 1) ((((H.cells 1).δ 0).app (op ⦋0⦌)).app (op ⦋0⦌) t)) :
    HasAdjointCells (H.cells 1) ((((H.cells 1).δ 1).app (op ⦋0⦌)).app (op ⦋0⦌) t) := by
  let I := fun a => simplexIndexIso 0 a
  let q : ((H.curry _⦋2⦌).obj (op (zeroIndex 1))) _⦋0⦌ :=
    (H.map (I ⦋2⦌).inv.op).app (op ⦋0⦌) t
  obtain ⟨a, b, e, t', ht⟩ := exists_compSpace_lift hH (zeroIndex 1) q
  have key : ∀ j : Fin 3, (H.map (I ⦋1⦌).hom.op).app (op ⦋0⦌)
      (((H.curry.δ j).app (op (zeroIndex 1))).app (op ⦋0⦌) q) =
        (((H.cells 1).δ j).app (op ⦋0⦌)).app (op ⦋0⦌) t := fun j => by
    change (H.map (I ⦋1⦌).hom.op).app (op ⦋0⦌)
      ((H.map ((consFunctor 1).map ((SimplexCategory.δ j, 𝟙 (zeroIndex 1)) :
        ((⦋1⦌, zeroIndex 1) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶
          (⦋2⦌, zeroIndex 1))).op).app (op ⦋0⦌) ((H.map (I ⦋2⦌).inv.op).app (op ⦋0⦌) t)) =
      (H.map ((cellIndexFunctor 1 2).map ((SimplexCategory.δ j, 𝟙 ⦋0⦌) :
        ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋2⦌, ⦋0⦌))).op).app (op ⦋0⦌) t
    refine (congrArg ((H.map (I ⦋1⦌).hom.op).app (op ⦋0⦌)) (map_map_point H _ _ t)).trans
      ((map_map_point H _ _ t).trans ?_)
    refine congrArg (fun s => (H.map (Quiver.Hom.op s)).app (op ⦋0⦌) t) (funext fun i => ?_)
    refine Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0) i <;> rfl
  have side : ∀ (j : Fin 3) {u v : H.Obj} (g : H.compSpace a b e ⟶ H.homSpace u v),
      g.app (op (zeroIndex 1)) ≫ (homSpaceArrow H u v).app (op (zeroIndex 1)) =
          hoPullback.fst _ _ ≫ (H.curry.δ j).app (op (zeroIndex 1)) →
        cellOfArrow (n := 0) (objMap g t') = (((H.cells 1).δ j).app (op ⦋0⦌)).app (op ⦋0⦌) t :=
    fun j u v g hg => by
      refine (congrArg ((H.map (I ⦋1⦌).hom.op).app (op ⦋0⦌)) ?_).trans (key j)
      exact (congrArg (fun s => s.app (op ⦋0⦌) t') hg).trans
        (congrArg (((H.curry.δ j).app (op (zeroIndex 1))).app (op ⦋0⦌)) ht)
  rw [← side 2 _ (homSpaceArrow_compFirst H a b e _)] at h₂
  rw [← side 0 _ (homSpaceArrow_compSecond H a b e _)] at h₀
  rw [← side 1 _ (homSpaceArrow_compComposite H a b e _)]
  exact hasAdjointCells_of_comp_eq (n := 0) hH (hoCat.homMk_comp t') h₂ h₀

/-- The index map of a face in the second direction of the spaces of arrows. -/
def secondFace (j : Fin 3) : arrowShape ⟶
    (consFunctor 2).obj (⦋1⦌, (cellIndexFunctor 1 2).obj (⦋2⦌, ⦋0⦌)) :=
  (consFunctor 2).map ((𝟙 ⦋1⦌, (cellIndexFunctor 1 2).map
    ((SimplexCategory.δ j, 𝟙 ⦋0⦌) :
      ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋2⦌, ⦋0⦌))) :
    ((⦋1⦌, _) : SimplexCategory × (Fin 2 → SimplexCategory)) ⟶ (⦋1⦌, _))

/-- Composites in the second direction of the spaces of arrows keep the property. -/
theorem hasAdjointArrowLift_comp_second {H : NUpleSimplicialSpace.{u} 3}
    (hH : IsCompleteNFoldSegal H)
    (p : (H.obj (op ((consFunctor 2).obj (⦋1⦌, (cellIndexFunctor 1 2).obj (⦋2⦌, ⦋0⦌))))) _⦋0⦌)
    (h₂ : HasAdjointArrowLift H ((H.map (secondFace 2).op).app (op ⦋0⦌) p))
    (h₀ : HasAdjointArrowLift H ((H.map (secondFace 0).op).app (op ⦋0⦌) p)) :
    HasAdjointArrowLift H ((H.map (secondFace 1).op).app (op ⦋0⦌) p) := by
  obtain ⟨c, -, d, -, t, ht⟩ := exists_homSpace_lift hH Set.univ (exists_mem_univ hH)
    ((cellIndexFunctor 1 2).obj (⦋2⦌, ⦋0⦌)) p
  subst ht
  have e : ∀ j : Fin 3, (H.map (secondFace j).op).app (op ⦋0⦌)
      (((homSpaceArrow H c d).app (op ((cellIndexFunctor 1 2).obj (⦋2⦌, ⦋0⦌)))).app (op ⦋0⦌) t) =
    ((homSpaceArrow H c d).app (op cellShape)).app (op ⦋0⦌)
      (((H.homSpace c d).map ((cellIndexFunctor 1 2).map ((SimplexCategory.δ j, 𝟙 ⦋0⦌) :
        ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋2⦌, ⦋0⦌))).op).app (op ⦋0⦌) t) :=
    fun j => (congrArg (fun s => s.app (op ⦋0⦌) t) ((homSpaceArrow H c d).naturality
      ((cellIndexFunctor 1 2).map ((SimplexCategory.δ j, 𝟙 ⦋0⦌) :
        ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋2⦌, ⦋0⦌))).op)).symm
  rw [e] at h₀ h₂ ⊢
  exact (hasAdjointArrowLift_iff hH _).2 (hasAdjointCells_triangle
    (isCompleteNFoldSegal_homSpace hH c d) t ((hasAdjointArrowLift_iff hH _).1 h₂)
    ((hasAdjointArrowLift_iff hH _).1 h₀))

section Directions

variable (hX : IsCompleteNFoldSegal X)

include hX

/-- Composites in the first direction keep the property. -/
theorem hasAdjointLift_comp_zero (p : ((X.curry _⦋2⦌).obj (op arrowShape)) _⦋0⦌)
    (h₂ : HasAdjointLift X (((X.curry.δ 2).app (op arrowShape)).app (op ⦋0⦌) p))
    (h₀ : HasAdjointLift X (((X.curry.δ 0).app (op arrowShape)).app (op ⦋0⦌) p)) :
    HasAdjointLift X (((X.curry.δ 1).app (op arrowShape)).app (op ⦋0⦌) p) := by
  obtain ⟨x, y, z, t, ht⟩ := exists_compSpace_lift hX arrowShape p
  have e₂ := congrArg (fun s => s.app (op ⦋0⦌) t) (homSpaceArrow_compFirst X x y z (op arrowShape))
  have e₀ := congrArg (fun s => s.app (op ⦋0⦌) t) (homSpaceArrow_compSecond X x y z (op arrowShape))
  have e₁ := congrArg (fun s => s.app (op ⦋0⦌) t)
    (homSpaceArrow_compComposite X x y z (op arrowShape))
  replace e₂ := e₂.trans (congrArg (((X.curry.δ 2).app (op arrowShape)).app (op ⦋0⦌)) ht)
  replace e₀ := e₀.trans (congrArg (((X.curry.δ 0).app (op arrowShape)).app (op ⦋0⦌)) ht)
  replace e₁ := e₁.trans (congrArg (((X.curry.δ 1).app (op arrowShape)).app (op ⦋0⦌)) ht)
  rw [← e₂] at h₂
  rw [← e₀] at h₀
  exact ⟨x, z, _, congrArg SSet.π₀.mk e₁,
    hasAdjointArrowLift_third (isCompleteNFoldSegal_compSpace hX x y z) (isPairSpan_comp hX x y z)
      (X.compComposite x y z) t ((hasAdjointLift_iff_arrowLift hX _).1 h₂)
      ((hasAdjointLift_iff_arrowLift hX _).1 h₀)⟩

/-- Composites in the second direction keep the property. -/
theorem hasAdjointLift_comp_one
    (p : (((X.curry _⦋1⦌).curry _⦋2⦌).obj (op cellShape)) _⦋0⦌)
    (h₂ : HasAdjointLift X ((((X.curry _⦋1⦌).curry.δ 2).app (op cellShape)).app (op ⦋0⦌) p))
    (h₀ : HasAdjointLift X ((((X.curry _⦋1⦌).curry.δ 0).app (op cellShape)).app (op ⦋0⦌) p)) :
    HasAdjointLift X ((((X.curry _⦋1⦌).curry.δ 1).app (op cellShape)).app (op ⦋0⦌) p) := by
  obtain ⟨x, -, y, -, w, hw⟩ := exists_homSpace_lift hX Set.univ (exists_mem_univ hX)
    ((consFunctor 2).obj (⦋2⦌, cellShape)) p
  subst hw
  have e : ∀ j : Fin 3, (((X.curry _⦋1⦌).curry.δ j).app (op cellShape)).app (op ⦋0⦌)
      (((homSpaceArrow X x y).app (op ((consFunctor 2).obj (⦋2⦌, cellShape)))).app (op ⦋0⦌) w) =
    ((homSpaceArrow X x y).app (op arrowShape)).app (op ⦋0⦌)
      ((((X.homSpace x y).curry.δ j).app (op cellShape)).app (op ⦋0⦌) w) := fun j =>
    (congrArg (fun s => s.app (op ⦋0⦌) w) ((homSpaceArrow X x y).naturality
      ((consFunctor 2).map ((SimplexCategory.δ j, 𝟙 cellShape) :
        ((⦋1⦌, cellShape) : SimplexCategory × (Fin 2 → SimplexCategory)) ⟶
          (⦋2⦌, cellShape))).op)).symm
  rw [e] at h₀ h₂ ⊢
  exact (hasAdjointLift_iff_arrowLift hX _).2 (hasAdjointArrowLift_comp
    (isCompleteNFoldSegal_homSpace hX x y) w ((hasAdjointLift_iff_arrowLift hX _).1 h₂)
    ((hasAdjointLift_iff_arrowLift hX _).1 h₀))

/-- The index map of a face in the third direction. -/
def thirdFace (j : Fin 3) : threeShape ⟶
    (consFunctor 3).obj (⦋1⦌, (consFunctor 2).obj (⦋1⦌, (cellIndexFunctor 1 2).obj (⦋2⦌, ⦋0⦌))) :=
  (consFunctor 3).map ((𝟙 ⦋1⦌, secondFace j) :
    ((⦋1⦌, _) : SimplexCategory × (Fin 3 → SimplexCategory)) ⟶ (⦋1⦌, _))

/-- Composites in the third direction keep the property. -/
theorem hasAdjointLift_comp_two (p : (X.obj (op ((consFunctor 3).obj
      (⦋1⦌, (consFunctor 2).obj (⦋1⦌, (cellIndexFunctor 1 2).obj (⦋2⦌, ⦋0⦌)))))) _⦋0⦌)
    (h₂ : HasAdjointLift X ((X.map (thirdFace 2).op).app (op ⦋0⦌) p))
    (h₀ : HasAdjointLift X ((X.map (thirdFace 0).op).app (op ⦋0⦌) p)) :
    HasAdjointLift X ((X.map (thirdFace 1).op).app (op ⦋0⦌) p) := by
  obtain ⟨x, -, y, -, w, hw⟩ := exists_homSpace_lift hX Set.univ (exists_mem_univ hX)
    ((consFunctor 2).obj (⦋1⦌, (cellIndexFunctor 1 2).obj (⦋2⦌, ⦋0⦌))) p
  subst hw
  have e : ∀ j : Fin 3, (X.map (thirdFace j).op).app (op ⦋0⦌)
      (((homSpaceArrow X x y).app (op _)).app (op ⦋0⦌) w) =
    ((homSpaceArrow X x y).app (op arrowShape)).app (op ⦋0⦌)
      (((X.homSpace x y).map (secondFace j).op).app (op ⦋0⦌) w) :=
    fun j => (congrArg (fun s => s.app (op ⦋0⦌) w)
        ((homSpaceArrow X x y).naturality (secondFace j).op)).symm
  rw [e] at h₀ h₂ ⊢
  exact (hasAdjointLift_iff_arrowLift hX _).2 (hasAdjointArrowLift_comp_second
    (isCompleteNFoldSegal_homSpace hX x y) w ((hasAdjointLift_iff_arrowLift hX _).1 h₂)
    ((hasAdjointLift_iff_arrowLift hX _).1 h₀))

/-- **Composites keep the property**: the closure of a part in every direction. -/
theorem hasAdjointLiftAt_comp (i : Fin 4) (σ : Fin 4 → SimplexCategory) (hσ : σ i = ⦋1⦌)
    (z : (X.obj (op ((sliceFunctor i σ).obj ⦋2⦌))) _⦋0⦌)
    (h₂ : HasAdjointLiftAt X ((sliceFunctor i σ).obj ⦋1⦌)
      ((X.map ((sliceFunctor i σ).map (SimplexCategory.δ 2)).op).app (op ⦋0⦌) z))
    (h₀ : HasAdjointLiftAt X ((sliceFunctor i σ).obj ⦋1⦌)
      ((X.map ((sliceFunctor i σ).map (SimplexCategory.δ 0)).op).app (op ⦋0⦌) z)) :
    HasAdjointLiftAt X ((sliceFunctor i σ).obj ⦋1⦌)
      ((X.map ((sliceFunctor i σ).map (SimplexCategory.δ 1)).op).app (op ⦋0⦌) z) := by
  intro e
  have hs : (sliceFunctor i σ).obj ⦋1⦌ = σ := funext fun j => by
    by_cases h : j = i
    · subst h
      show (if j = j then 𝟭 SimplexCategory
        else (Functor.const SimplexCategory).obj (σ j)).obj ⦋1⦌ = σ j
      rw [if_pos rfl, hσ]
      rfl
    · show (if j = i then 𝟭 SimplexCategory
        else (Functor.const SimplexCategory).obj (σ j)).obj ⦋1⦌ = σ j
      rw [if_neg h]
      rfl
  obtain rfl : σ = threeShape := hs.symm.trans e.symm
  have conv : ∀ {K : Fin 4 → SimplexCategory} (J : K ⟶ (sliceFunctor i threeShape).obj ⦋2⦌)
      (f : Fin 3 → (threeShape ⟶ K)),
      (∀ j, f j ≫ J = eqToHom e ≫ (sliceFunctor i threeShape).map (SimplexCategory.δ j)) →
      ∀ j, (X.map (f j).op).app (op ⦋0⦌) ((X.map J.op).app (op ⦋0⦌) z) =
        (X.map (eqToHom e).op).app (op ⦋0⦌)
          ((X.map ((sliceFunctor i threeShape).map (SimplexCategory.δ j)).op).app (op ⦋0⦌) z) :=
    fun J f hf j => by
      rw [← NatTrans.comp_app_apply, ← Functor.map_comp, ← op_comp, hf, op_comp, Functor.map_comp,
        NatTrans.comp_app_apply]
  have H₂ := h₂ e
  have H₀ := h₀ e
  fin_cases i
  · let J : (consFunctor 3).obj (⦋2⦌, arrowShape) ⟶ (sliceFunctor 0 threeShape).obj ⦋2⦌ :=
      Fin.cases (𝟙 _) (Fin.cases (𝟙 _) (Fin.cases (𝟙 _) (Fin.cases (𝟙 _) fun j => j.elim0)))
    have c := conv J (fun j => (consFunctor 3).map ((SimplexCategory.δ j, 𝟙 arrowShape) :
        ((⦋1⦌, arrowShape) : SimplexCategory × (Fin 3 → SimplexCategory)) ⟶ (⦋2⦌, arrowShape)))
      fun j => funext (Fin.cases (by rw [Pi.comp_apply, Pi.comp_apply, eqToHom_component]; rfl)
        (Fin.cases (by rw [Pi.comp_apply, Pi.comp_apply, eqToHom_component]; rfl)
          (Fin.cases (by rw [Pi.comp_apply, Pi.comp_apply, eqToHom_component]; rfl)
            (Fin.cases (by rw [Pi.comp_apply, Pi.comp_apply, eqToHom_component]; rfl)
              fun j => j.elim0))))
    rw [← c] at H₂ H₀ ⊢
    exact hasAdjointLift_comp_zero hX _ H₂ H₀
  · let J : (consFunctor 3).obj (⦋1⦌, (consFunctor 2).obj (⦋2⦌, cellShape)) ⟶
        (sliceFunctor 1 threeShape).obj ⦋2⦌ :=
      Fin.cases (𝟙 _) (Fin.cases (𝟙 _) (Fin.cases (𝟙 _) (Fin.cases (𝟙 _) fun j => j.elim0)))
    have c := conv J (fun j => (consFunctor 3).map ((𝟙 ⦋1⦌,
        (consFunctor 2).map ((SimplexCategory.δ j, 𝟙 cellShape) :
          ((⦋1⦌, cellShape) : SimplexCategory × (Fin 2 → SimplexCategory)) ⟶ (⦋2⦌, cellShape))) :
        ((⦋1⦌, _) : SimplexCategory × (Fin 3 → SimplexCategory)) ⟶ (⦋1⦌, _)))
      fun j => funext (Fin.cases (by rw [Pi.comp_apply, Pi.comp_apply, eqToHom_component]; rfl)
        (Fin.cases (by rw [Pi.comp_apply, Pi.comp_apply, eqToHom_component]; rfl)
          (Fin.cases (by rw [Pi.comp_apply, Pi.comp_apply, eqToHom_component]; rfl)
            (Fin.cases (by rw [Pi.comp_apply, Pi.comp_apply, eqToHom_component]; rfl)
              fun j => j.elim0))))
    rw [← c] at H₂ H₀ ⊢
    exact hasAdjointLift_comp_one hX _ H₂ H₀
  · let J : (consFunctor 3).obj (⦋1⦌, (consFunctor 2).obj (⦋1⦌,
          (cellIndexFunctor 1 2).obj (⦋2⦌, ⦋0⦌))) ⟶ (sliceFunctor 2 threeShape).obj ⦋2⦌ :=
      Fin.cases (𝟙 _) (Fin.cases (𝟙 _) (Fin.cases (𝟙 _) (Fin.cases (𝟙 _) fun j => j.elim0)))
    have c := conv J thirdFace
      fun j => funext (Fin.cases (by rw [Pi.comp_apply, Pi.comp_apply, eqToHom_component]; rfl)
        (Fin.cases (by rw [Pi.comp_apply, Pi.comp_apply, eqToHom_component]; rfl)
          (Fin.cases (by rw [Pi.comp_apply, Pi.comp_apply, eqToHom_component]; rfl)
            (Fin.cases (by rw [Pi.comp_apply, Pi.comp_apply, eqToHom_component]; rfl)
              fun j => j.elim0))))
    rw [← c] at H₂ H₀ ⊢
    exact hasAdjointLift_comp_two hX _ H₂ H₀
  · exact absurd (congrArg SimplexCategory.len hσ) Nat.zero_ne_one

/-- The index `(1, 1, 0, 0)`. -/
abbrev flatShape : Fin 4 → SimplexCategory :=
  (consFunctor 3).obj (⦋1⦌, (consFunctor 2).obj (⦋1⦌, (cellIndexFunctor 1 2).obj (⦋0⦌, ⦋0⦌)))

/-- A degenerate point in the third direction has the property. -/
theorem hasAdjointLift_map_of_two {σ' : Fin 4 → SimplexCategory} (v : threeShape ⟶ σ')
    (hσ' : σ' 2 = ⦋0⦌) (z : (X.obj (op σ')) _⦋0⦌) :
    HasAdjointLift X ((X.map v.op).app (op ⦋0⦌) z) := by
  let κ : cellShape ⟶ (cellIndexFunctor 1 2).obj (⦋0⦌, ⦋0⦌) :=
    (cellIndexFunctor 1 2).map ((SimplexCategory.const ⦋1⦌ ⦋0⦌ 0, 𝟙 ⦋0⦌) :
      ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋0⦌, ⦋0⦌))
  let π : threeShape ⟶ flatShape := (consFunctor 3).map ((𝟙 ⦋1⦌,
      (consFunctor 2).map ((𝟙 ⦋1⦌, κ) :
        ((⦋1⦌, _) : SimplexCategory × (Fin 2 → SimplexCategory)) ⟶ (⦋1⦌, _))) :
      ((⦋1⦌, _) : SimplexCategory × (Fin 3 → SimplexCategory)) ⟶ (⦋1⦌, _))
  let v' : flatShape ⟶ σ' := Fin.cases (v 0) (Fin.cases (v 1)
    (Fin.cases (eqToHom hσ'.symm) (Fin.cases (v 3) fun j => j.elim0)))
  have hv : π ≫ v' = v := funext (Fin.cases (Category.id_comp (v 0))
    (Fin.cases (Category.id_comp (v 1))
      (Fin.cases ((cancel_mono (eqToHom hσ')).1 (SimplexCategory.isTerminalZero.hom_ext _ _))
        (Fin.cases (Category.id_comp (v 3)) fun j => j.elim0))))
  rw [← hv, op_comp, Functor.map_comp, NatTrans.comp_app_apply]
  generalize (X.map v'.op).app (op ⦋0⦌) z = s
  obtain ⟨x, -, y, -, w, hw⟩ := exists_homSpace_lift hX Set.univ (exists_mem_univ hX)
    ((consFunctor 2).obj (⦋1⦌, (cellIndexFunctor 1 2).obj (⦋0⦌, ⦋0⦌))) s
  have hH := isCompleteNFoldSegal_homSpace hX x y
  obtain ⟨c, -, d, -, o, ho⟩ := exists_homSpace_lift hH Set.univ (exists_mem_univ hH)
    ((cellIndexFunctor 1 2).obj (⦋0⦌, ⦋0⦌)) w
  subst ho hw
  refine HasAdjointLift.congr (congrArg SSet.π₀.mk ?_) ((hasAdjointLift_iff hX
    (degenerateSimplex (((X.homSpace x y).homSpace c d).cells 1) 1 o)).2
      ⟨⟨_, unitCounitCell_degenerateSimplex o,
          congrArg SSet.π₀.mk (HigherCat.edgeOf_degenerateSimplex
              (((X.homSpace x y).homSpace c d).cells 1)
            (n := 4) o 1 2)⟩,
        ⟨_, unitCounitCell_degenerateSimplex o,
          congrArg SSet.π₀.mk (HigherCat.edgeOf_degenerateSimplex
              (((X.homSpace x y).homSpace c d).cells 1)
            (n := 4) o 2 3)⟩⟩)
  exact congrArg (fun t => t.app (op ⦋0⦌) o)
    ((arrowsOver (homSpaceArrow X x y) c d).naturality κ.op)

/-- **Degenerate points have the property**: restrictions of points with an entry `0` among the
first three. -/
theorem hasAdjointLiftAt_of_flat {σ σ' : Fin 4 → SimplexCategory} (v : σ ⟶ σ')
    (hσ' : σ' 0 = ⦋0⦌ ∨ σ' 1 = ⦋0⦌ ∨ σ' 2 = ⦋0⦌) (z : (X.obj (op σ')) _⦋0⦌) :
    HasAdjointLiftAt X σ ((X.map v.op).app (op ⦋0⦌) z) := by
  intro e
  subst e
  rw [eqToHom_refl, op_id, CategoryTheory.Functor.map_id]
  change HasAdjointLift X ((X.map v.op).app (op ⦋0⦌) z)
  have slide : ∀ {K L : Fin 4 → SimplexCategory} (i : Fin 4) (p : threeShape ⟶ K) (f : K ⟶ L)
      (v' : K ⟶ σ'), p ≫ v' = v → (∀ m, m < i → IsIso (f m)) → K i = ⦋0⦌ → L i = ⦋0⦌ →
      L 2 = ⦋0⦌ → HasAdjointLift X ((X.map v.op).app (op ⦋0⦌) z) := by
    intro K L i p f v' hp hf hK hL h2
    obtain ⟨q, hq⟩ := (CobordismGeneral.DualPart.isWeakEquivalence_map_of_globular
      (hX.1.2 i) f hf hK hL).bijective_mapπ₀.2 (SSet.π₀.mk ((X.map v'.op).app (op ⦋0⦌) z))
    obtain ⟨s, rfl⟩ := q.mk_surjective
    rw [SSet.mapπ₀_mk] at hq
    refine (hasAdjointLift_map_of_two hX (p ≫ f) h2 s).congr ?_
    rw [op_comp, Functor.map_comp, NatTrans.comp_app_apply, ← hp, op_comp, Functor.map_comp,
      NatTrans.comp_app_apply]
    exact π₀_mk_app_eq _ hq
  rcases hσ' with h | h | h
  · let K := (consFunctor 3).obj (⦋0⦌, arrowShape)
    let L := (consFunctor 3).obj
      (⦋0⦌, (consFunctor 2).obj (⦋1⦌, (cellIndexFunctor 1 2).obj (⦋0⦌, ⦋0⦌)))
    refine slide (K := K) (L := L) 0
      (Fin.cases (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) fun j => 𝟙 _)
      (Fin.cases (𝟙 _) (Fin.cases (𝟙 _) (Fin.cases (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
        (Fin.cases (𝟙 _) fun j => j.elim0))))
      (Fin.cases (eqToHom h.symm) fun j => v j.succ) ?_ (fun m hm => absurd hm (Fin.not_lt_zero m))
      rfl rfl rfl
    exact funext (Fin.cases
        ((cancel_mono (eqToHom h)).1 (SimplexCategory.isTerminalZero.hom_ext _ _))
      fun j => Category.id_comp (v j.succ))
  · let K := (consFunctor 3).obj (⦋1⦌, (consFunctor 2).obj (⦋0⦌, cellShape))
    let L := (consFunctor 3).obj
      (⦋1⦌, (consFunctor 2).obj (⦋0⦌, (cellIndexFunctor 1 2).obj (⦋0⦌, ⦋0⦌)))
    refine slide (K := K) (L := L) 1
      (Fin.cases (𝟙 _) (Fin.cases (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) fun j => 𝟙 _))
      (Fin.cases (𝟙 _) (Fin.cases (𝟙 _) (Fin.cases (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
        (Fin.cases (𝟙 _) fun j => j.elim0))))
      (Fin.cases (v 0) (Fin.cases (eqToHom h.symm) fun j => v j.succ.succ)) ?_ (fun m hm => ?_)
      rfl rfl rfl
    · exact funext (Fin.cases (Category.id_comp (v 0)) (Fin.cases
        ((cancel_mono (eqToHom h)).1 (SimplexCategory.isTerminalZero.hom_ext _ _))
          fun j => Category.id_comp (v j.succ.succ)))
    · obtain rfl : m = 0 := Fin.ext (by simpa using hm)
      exact inferInstanceAs (IsIso (𝟙 (⦋1⦌ : SimplexCategory)))
  · exact hasAdjointLift_map_of_two hX v h z

end Directions

end BraidedDualizability.FramedPart
