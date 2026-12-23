/-
Maps out of extensions and maps into truncations.
-/
import Canon.HigherCat.MonoidalFun
import Canon.HigherCat.Truncation
import Canon.PrTensor.FramedFieldTheory.Proofs.Engine.Reindex

/-!
# Maps out of extensions and maps into truncations

Symmetric monoidal maps out of an extended Γ-object are, up to homotopy, those into the
truncation of the target.

## Main definitions and results

* `BraidedDualizability.FFTEngine.fromTrunc A`: the objects of the truncation as objects of `A`.
* `BraidedDualizability.FFTEngine.down`, `BraidedDualizability.FFTEngine.up`: the two passages.
* `BraidedDualizability.FFTEngine.π₀_mk_down_up`
-/

universe v

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory HigherCat

namespace BraidedDualizability.FFTEngine

variable (n : ℕ)

/-- The indices of the diagrams of Γ-objects of n-uple simplicial spaces. -/
abbrev Index : Type :=
  SegalGamma × (Fin n → SimplexCategory)ᵒᵖ

/-- Forgetting the last direction. -/
abbrev forgetIndex : Index (n + 1) ⥤ Index n :=
  (𝟭 SegalGamma).prod (initFunctor n).op

/-- Appending a zero in a new last direction. -/
abbrev appendIndex : Index n ⥤ Index (n + 1) :=
  (𝟭 SegalGamma).prod (appendZeroFunctor n 1).op

/-- The degeneracies of the last direction. -/
def degeneracy : forgetIndex n ⋙ appendIndex n ⟶ 𝟭 (Index (n + 1)) where
  app d := Prod.mkHom (𝟙 _) ((collapseLast n).app d.2.unop).op
  naturality d d' f := Prod.ext ((Category.comp_id f.1).trans (Category.id_comp f.1).symm)
    (Quiver.Hom.unop_inj ((collapseLast n).naturality f.2.unop).symm)

/-- The walking cell of the zero multi-index is a point. -/
theorem subsingleton_cellZero (d : (Fin n → SimplexCategory)ᵒᵖ) (q : SimplexCategoryᵒᵖ) :
    Subsingleton ((((NUpleSimplicialSpace.cell.{v} n).obj (zeroIndex n)).obj d).obj q) :=
  have : Subsingleton (Quot (NUpleSimplicialSpace.CellRel (l := d.unop) (k := zeroIndex n))) :=
    ⟨fun a b => Quot.induction_on₂ a b fun f g =>
      congrArg (Quot.mk _) (funext fun _ => Subsingleton.elim _ _)⟩
  ⟨fun a b => ULift.ext _ _ (this.elim _ _)⟩

/-- The point of the walking cell of the zero multi-index at a level. -/
def cellPt (d : (Fin n → SimplexCategory)ᵒᵖ) (q : SimplexCategoryᵒᵖ) :
    (((NUpleSimplicialSpace.cell.{v} n).obj (zeroIndex n)).obj d).obj q :=
  ULift.up (Quot.mk _ (toZero _))

/-- The map to the walking cell of the zero multi-index at a level. -/
def toCellPt (d : (Fin n → SimplexCategory)ᵒᵖ) (W : SSet.{v}) :
    W ⟶ ((NUpleSimplicialSpace.cell.{v} n).obj (zeroIndex n)).obj d where
  app q := ↾fun (_ : W.obj q) => cellPt n d q
  naturality _ q' _ :=
    ConcreteCategory.hom_ext _ _ fun _ => (subsingleton_cellZero n d q').elim _ _

variable {n}

/-- The source diagram of the space of maps out of a Γ-object. -/
abbrev sourceDiagram {k : ℕ} (X : SegalGamma ⥤ NUpleSimplicialSpace.{v} k) :
    Index k ⥤ SSet.{v} :=
  Functor.uncurry.obj X ⊗ (CategoryTheory.Prod.snd SegalGamma (Fin k → SimplexCategory)ᵒᵖ ⋙
    (NUpleSimplicialSpace.cell.{v} k).obj (zeroIndex k))

variable (X : SegalGamma ⥤ NUpleSimplicialSpace.{v} n)

/-- The source of an extension is pulled back from the source. -/
def sourceDown : sourceDiagram (X ⋙ NUpleSimplicialSpace.extensionFunctor n) ⟶
    forgetIndex n ⋙ sourceDiagram X where
  app d := lift (fst _ _) (toCellPt n _ _)
  naturality d d' f := by
    ext q a
    exact Prod.ext rfl ((subsingleton_cellZero n _ q).elim _ _)

/-- The entries of a multi-index with a zero appended, without the new one. -/
def initAppend : 𝟭 (Fin n → SimplexCategory)ᵒᵖ ⟶
    (appendZeroFunctor n 1).op ⋙ (initFunctor n).op :=
  NatTrans.op (eqToHom (appendZeroFunctor_comp_initFunctor n))

/-- The source is the restriction of the source of the extension. -/
def sourceUp : sourceDiagram X ⟶
    appendIndex n ⋙ sourceDiagram (X ⋙ NUpleSimplicialSpace.extensionFunctor n) where
  app d := lift (fst _ _ ≫ (X.obj d.1).map (initAppend.app d.2)) (toCellPt (n + 1) _ _)
  naturality d d' f := SSet.hom_ext fun q => ConcreteCategory.hom_ext _ _ fun a => by
    refine Prod.ext ?_ ((subsingleton_cellZero (n + 1) _ q).elim _ _)
    change ((X.obj d'.1).map (initAppend.app d'.2)).app q (((X.map f.1).app d.2 ≫
        (X.obj d'.1).map f.2).app q a.1) =
      ((X.map f.1).app _ ≫ (X.obj d'.1).map
        ((initFunctor n).map ((appendZeroFunctor n 1).map f.2.unop)).op).app q
          (((X.obj d.1).map (initAppend.app d.2)).app q a.1)
    refine ConcreteCategory.congr_hom (NatTrans.congr_app (show ((X.map f.1).app d.2 ≫
      (X.obj d'.1).map f.2) ≫ (X.obj d'.1).map (initAppend.app d'.2) =
        (X.obj d.1).map (initAppend.app d.2) ≫ ((X.map f.1).app _ ≫ (X.obj d'.1).map
          ((initFunctor n).map ((appendZeroFunctor n 1).map f.2.unop)).op) from ?_) q) a.1
    rw [Category.assoc, ← Functor.map_comp]
    refine Eq.trans ?_ ((congrArg (· ≫ _) ((X.map f.1).naturality (initAppend.app d.2)).symm).trans
      (Category.assoc _ _ _))
    rw [Category.assoc, ← Functor.map_comp]
    exact congrArg (fun e => (X.map f.1).app d.2 ≫ (X.obj d'.1).map e)
      (initAppend.naturality f.2)

variable (A : SegalGamma ⥤ NUpleSimplicialSpace.{v} (n + 1))

/-- The truncation of a target. -/
abbrev trunc : SegalGamma ⥤ NUpleSimplicialSpace.{v} n :=
  A ⋙ NUpleSimplicialSpace.truncation n 1

/-- The objects of the truncation as objects of the target. -/
def fromTrunc : ((trunc A).obj (1 : ℕ)).core ⟶ (A.obj (1 : ℕ)).core :=
  (A.obj (1 : ℕ)).map ((collapseLast n).app (zeroIndex (n + 1))).op

theorem isIso_fromTrunc : IsIso (fromTrunc A) := by
  have h : (appendZeroFunctor n 1).obj (zeroIndex n) = zeroIndex (n + 1) := by
    funext i
    induction i using Fin.lastCases with
    | last => exact appendZeroFunctor_obj_last n _
    | cast i => exact appendZeroFunctor_obj_castSucc n _ i
  have hh : zeroIndex (n + 1) = (appendZeroFunctor n 1).obj
      ((initFunctor n).obj (zeroIndex (n + 1))) := h.symm
  have key : ∀ (K : Fin (n + 1) → SimplexCategory) (g : zeroIndex (n + 1) ⟶ K),
      zeroIndex (n + 1) = K → IsIso ((A.obj (1 : ℕ)).map g.op) := by
    rintro K g rfl
    rw [show g = 𝟙 _ from funext fun _ => Subsingleton.elim _ _, op_id, CategoryTheory.Functor.map_id]
    infer_instance
  exact key _ _ hh

variable {X} {A}

/-- A map into the truncation as a map out of the extension. -/
def down : (symmMonoidalFun X (trunc A)).core ⟶
    (symmMonoidalFun (X ⋙ NUpleSimplicialSpace.extensionFunctor n) A).core :=
  reindex (forgetIndex n) (sourceDiagram X) (Functor.uncurry.obj (trunc A)) ≫
    coherentNat.precomp (sourceDown X) _ ≫
      coherentNat.postcomp _ (Functor.whiskerRight (degeneracy n) (Functor.uncurry.obj A))

/-- A map out of an extension as a map into the truncation. -/
def up : (symmMonoidalFun (X ⋙ NUpleSimplicialSpace.extensionFunctor n) A).core ⟶
    (symmMonoidalFun X (trunc A)).core :=
  reindex (appendIndex n) _ (Functor.uncurry.obj A) ≫
    coherentNat.precomp (sourceUp X) (Functor.uncurry.obj (trunc A))

theorem eqToHom_comp_app_apply {C : Type*} [Category C] {P : Type*} [Category P]
    {F G : C ⥤ (Fin n → P)} (h : F = G) (Y : C) (j : Fin n) {a : P} (h₁ : a = F.obj Y j) :
    eqToHom h₁ ≫ (eqToHom h).app Y j = eqToHom (h₁.trans (by rw [h])) := by
  subst h h₁
  simp

theorem sourceDown_sourceUp :
    (sourceDown X ≫ Functor.whiskerLeft (forgetIndex n) (sourceUp X)) ≫
      Functor.whiskerRight (degeneracy n)
        (sourceDiagram (X ⋙ NUpleSimplicialSpace.extensionFunctor n)) = 𝟙 _ := by
  ext d q a
  refine Prod.ext ?_ ((subsingleton_cellZero (n + 1) _ q).elim _ _)
  change ((X.map (𝟙 d.1)).app _ ≫ (X.obj d.1).map
      ((initFunctor n).map ((collapseLast n).app d.2.unop)).op).app q
        (((X.obj d.1).map (initAppend.app (op ((initFunctor n).obj d.2.unop)))).app q a.1) = a.1
  have e : initAppend.app (op ((initFunctor n).obj d.2.unop)) ≫
      ((initFunctor n).map ((collapseLast n).app d.2.unop)).op = 𝟙 _ := by
    refine Quiver.Hom.unop_inj (funext fun j => ?_)
    simp [initAppend, collapseLast, initFunctor]
    exact eqToHom_comp_app_apply (C := Fin n → SimplexCategory) (P := SimplexCategory) _ _ j _
  rw [X.map_id, NatTrans.id_app, Category.id_comp]
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app
    (((X.obj d.1).map_comp _ _).symm.trans ((congrArg _ e).trans ((X.obj d.1).map_id _))) q) a.1)

/-- Going up and then down changes a map only by a homotopy. -/
theorem π₀_mk_down_up
    (Z : (symmMonoidalFun (X ⋙ NUpleSimplicialSpace.extensionFunctor n) A).Obj) :
    SSet.π₀.mk ((down (X := X) (A := A)).app (op ⦋0⦌) ((up (X := X) (A := A)).app (op ⦋0⦌) Z)) =
      SSet.π₀.mk Z := by
  let F' := sourceDiagram (X ⋙ NUpleSimplicialSpace.extensionFunctor n)
  let α := sourceDown X ≫ Functor.whiskerLeft (forgetIndex n) (sourceUp X)
  obtain ⟨e⟩ := nonempty_edge_reindex (degeneracy n) (F := F') (G := Functor.uncurry.obj A) Z
  have h := congrArg (SSet.mapπ₀ (coherentNat.precomp α (Functor.uncurry.obj A)))
    (SSet.π₀.sound e)
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h
  refine Eq.trans ?_ (h.trans ?_)
  · rfl
  · refine congrArg SSet.π₀.mk (Subtype.ext ?_)
    refine (CoherentFamily.precomp_comp α (Functor.whiskerRight (degeneracy n) F') _).symm.trans ?_
    rw [sourceDown_sourceUp]
    exact CoherentFamily.precomp_id _

theorem reindex_precomp_evalAt {D D' : Type} [SmallCategory D] [SmallCategory D'] (P : D' ⥤ D)
    {F G : D ⥤ SSet.{v}} {F' : D' ⥤ SSet.{v}} (α : F' ⟶ P ⋙ F) (d : D') (x : F'.obj d _⦋0⦌) :
    reindex P F G ≫ coherentNat.precomp α (P ⋙ G) ≫ coherentNat.evalAt d x =
      coherentNat.evalAt (P.obj d) ((α.app d).app _ x) := by
  rw [coherentNat.precomp_evalAt]
  exact reindex_evalAt P d _

theorem reindex_postcomp_evalAt {D D' : Type} [SmallCategory D] [SmallCategory D'] (P : D' ⥤ D)
    {F G : D ⥤ SSet.{v}} {F' G' : D' ⥤ SSet.{v}} (α : F' ⟶ P ⋙ F) (β : P ⋙ G ⟶ G') (d : D')
    (x : F'.obj d _⦋0⦌) :
    (reindex P F G ≫ coherentNat.precomp α (P ⋙ G) ≫ coherentNat.postcomp F' β) ≫
        coherentNat.evalAt d x =
      coherentNat.evalAt (P.obj d) ((α.app d).app _ x) ≫ β.app d := by
  rw [Category.assoc, Category.assoc, coherentNat.postcomp_evalAt,
    ← reindex_precomp_evalAt P α d x]
  simp only [Category.assoc]

theorem evalAt_of_eq {D : Type} [SmallCategory D] {F G : D ⥤ SSet.{v}} {d d' : D} (h : d = d')
    (x : F.obj d _⦋0⦌) :
    coherentNat.evalAt (G := G) d' ((F.map (eqToHom h)).app _ x) =
      coherentNat.evalAt d x ≫ G.map (eqToHom h) := by
  subst h
  simp

/-- Going down commutes with evaluation at an object. -/
theorem down_evalObj (p : (X.obj (1 : ℕ)).Obj) :
    down (X := X) (A := A) ≫
        symmMonoidalFun.evalObj (A := X ⋙ NUpleSimplicialSpace.extensionFunctor n) A p =
      symmMonoidalFun.evalObj (trunc A) p ≫ fromTrunc A := by
  have h₁ := symmMonoidalFun.evalObj_eq (A := X ⋙ NUpleSimplicialSpace.extensionFunctor n) A p
  have h₂ := symmMonoidalFun.evalObj_eq (A := X) (trunc A) p
  refine Eq.trans (congrArg (fun t => down (X := X) (A := A) ≫ t) h₁) ?_
  refine Eq.trans ?_ (congrArg (fun t => t ≫ fromTrunc A) h₂.symm)
  refine (reindex_postcomp_evalAt (G := Functor.uncurry.obj (trunc A)) (forgetIndex n)
    (sourceDown X) (Functor.whiskerRight (degeneracy n) (Functor.uncurry.obj A)) _ _).trans ?_
  refine congrArg₂ (· ≫ ·) ?_ ?_
  · exact congrArg (coherentNat.evalAt _) (Prod.ext rfl
      ((subsingleton_cellZero n _ _).elim _ _))
  · change (A.map (@CategoryStruct.id SegalGamma _ (1 : ℕ))).app _ ≫ _ = _
    rw [A.map_id]
    rfl

theorem appendIndex_zero :
    (appendIndex n).obj (((1 : ℕ), op (zeroIndex n)) : Index n) =
      (((1 : ℕ), op (zeroIndex (n + 1))) : Index (n + 1)) :=
  Prod.ext rfl (congrArg op (funext fun i =>
    Fin.lastCases (appendZeroFunctor_obj_last n _)
      (fun j => appendZeroFunctor_obj_castSucc n _ j) i))

theorem fst_eqToHom_zero :
    (eqToHom (appendIndex_zero (n := n))).1 = @CategoryStruct.id SegalGamma _ (1 : ℕ) := by
  have : ∀ {d d' : Index (n + 1)} (h : d = d'),
      (eqToHom h).1 = eqToHom (congrArg Prod.fst h) := by
    rintro _ _ rfl
    rfl
  exact (this _).trans rfl

/-- A map of indices into the one of objects is unique when it does not move the point. -/
theorem hom_ext_zero {d : Index (n + 1)}
    {f g : d ⟶ (((1 : ℕ), op (zeroIndex (n + 1))) : Index (n + 1))} (h : f.1 = g.1)
    (e : d.2 = op (zeroIndex (n + 1))) : f = g := by
  refine Prod.ext h (Quiver.Hom.unop_inj ?_)
  obtain ⟨m, K⟩ := d
  subst e
  exact funext fun _ => Subsingleton.elim _ _

/-- Going up commutes with evaluation at an object. -/
theorem up_evalObj (p : (X.obj (1 : ℕ)).Obj) :
    up (X := X) (A := A) ≫ symmMonoidalFun.evalObj (trunc A) p ≫ fromTrunc A =
      symmMonoidalFun.evalObj (A := X ⋙ NUpleSimplicialSpace.extensionFunctor n) A p := by
  have h₁ := symmMonoidalFun.evalObj_eq (A := X ⋙ NUpleSimplicialSpace.extensionFunctor n) A p
  have h₂ := symmMonoidalFun.evalObj_eq (A := X) (trunc A) p
  refine Eq.trans (congrArg (fun t => up (X := X) (A := A) ≫ t ≫ fromTrunc A) h₂) ?_
  refine Eq.trans ?_ h₁.symm
  refine Eq.trans (Category.assoc _ _ _).symm ?_
  unfold up coherentHom.evalAt
  refine Eq.trans (congrArg (fun t => t ≫ fromTrunc A)
    ((Category.assoc _ _ _).trans (reindex_precomp_evalAt (G := Functor.uncurry.obj A)
      (appendIndex n) (sourceUp X) _ _))) ?_
  have hG : fromTrunc A =
      (Functor.uncurry.obj A).map (eqToHom (appendIndex_zero (n := n))) := by
    rw [hom_ext_zero (f := eqToHom (appendIndex_zero (n := n)))
      (g := Prod.mkHom (𝟙 _) ((collapseLast n).app (zeroIndex (n + 1))).op) ?_ ?_]
    · change _ = (A.map (@CategoryStruct.id SegalGamma _ (1 : ℕ))).app _ ≫ _
      rw [A.map_id]
      rfl
    · exact fst_eqToHom_zero
    · exact congrArg Prod.snd (appendIndex_zero (n := n))
  refine Eq.trans (congrArg (fun t => _ ≫ t) hG) ((evalAt_of_eq (appendIndex_zero (n := n))
    _).symm.trans (congrArg (coherentNat.evalAt _) ?_))
  refine Prod.ext ?_ ((subsingleton_cellZero (n + 1) _ _).elim _ _)
  have key : ∀ (K : (Fin n → SimplexCategory)ᵒᵖ) (φ : K ⟶ op (zeroIndex n))
      (ψ : op (zeroIndex n) ⟶ K),
      ((X.obj (1 : ℕ)).map φ).app _ (((X.obj (1 : ℕ)).map ψ).app _ p) = p := by
    intro K φ ψ
    have e : ψ ≫ φ = 𝟙 _ := Quiver.Hom.unop_inj (funext fun _ => Subsingleton.elim _ _)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (((X.obj (1 : ℕ)).map_comp ψ φ).symm.trans ((congrArg _ e).trans
        ((X.obj (1 : ℕ)).map_id _))) _) p
  have hF : ∀ (d : Index (n + 1)) (g : (((1 : ℕ), d.2) : Index (n + 1)) ⟶
      (((1 : ℕ), op (zeroIndex (n + 1))) : Index (n + 1))), g.1 = 𝟙 _ → ∀ y,
      ((Functor.uncurry.obj (X ⋙ NUpleSimplicialSpace.extensionFunctor n)).map g).app (op ⦋0⦌) y =
        ((X.obj (1 : ℕ)).map ((initFunctor n).map g.2.unop).op).app (op ⦋0⦌) y := by
    rintro d ⟨g₁, g₂⟩ (rfl : g₁ = _) y
    change ((X.map (@CategoryStruct.id SegalGamma _ (1 : ℕ))).app _ ≫ _).app _ y = _
    rw [X.map_id]
    rfl
  exact (hF ((appendIndex n).obj (((1 : ℕ), op (zeroIndex n)) : Index n)) _ fst_eqToHom_zero _).trans
    (key _ _ _)

end BraidedDualizability.FFTEngine
