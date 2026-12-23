import Canon.TangleGeneral.Values.Proofs.BaseStep.LoopSquare
import Canon.TangleGeneral.Values.Proofs.Hemispheres.BandStrict
import Canon.TangleGeneral.Values.Proofs.Pointed.CubeElements
import Canon.TangleGeneral.Values.Proofs.Pointed.SolidBottom
import Canon.TangleGeneral.Values.Proofs.Pointed.UniversalDetection

/-!
# Values in the bottom plane of the based solid

A value in a based plane is, in the target, the value of the map at the simplex of the cube, and
the based planes of the based solid and of the truncation sit in the target compatibly.

## Main definitions

* `TangleGeneral.Values.valueAt z X`: the value of maps at a simplex.
* `TangleGeneral.Values.basedSolidIncl j X x`: the based solid in the solid.

## Main results

* `TangleGeneral.Values.basedValue_incl`: values in the based plane are values at simplices.
* `TangleGeneral.Values.bottomPlaneBasedSolidIso_incl`, `basedPlane_succ_incl`
-/

open CategoryTheory Simplicial Opposite Limits HigherCat
open CobordismLow.DimensionTwo (DualPart.cellIndex)
open CobordismGeneral.Values (consIndex)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

/-- Two isomorphisms between multi-indices are equal. -/
theorem indexIso_unique {N : ℕ} {a b : Fin N → SimplexCategory} (f g : a ≅ b) : f = g :=
  Iso.ext (funext fun i ↦ by
    have h : IsIso ((f.hom ≫ g.inv) i) :=
      ⟨(g.hom ≫ f.inv) i, congrFun (show (f.hom ≫ g.inv) ≫ g.hom ≫ f.inv = 𝟙 _ by simp) i,
        congrFun (show (g.hom ≫ f.inv) ≫ f.hom ≫ g.inv = 𝟙 _ by simp) i⟩
    have e : (f.hom ≫ g.inv) ≫ g.hom = f.hom := by simp
    exact (congrFun e i).symm.trans
      ((congrArg (· ≫ g.hom i) (SimplexCategory.eq_id_of_isIso ((f.hom ≫ g.inv) i))).trans
        (Category.id_comp _)))

/-- The maps of levels along isomorphisms of multi-indices agree. -/
theorem map_indexIso {N : ℕ} (X : Local.Diagram N) {a b : (Fin N → SimplexCategory)ᵒᵖ}
    (f g : a ⟶ b) [IsIso f] [IsIso g] : X.map f = X.map g :=
  congrArg (fun t : a.unop ≅ b.unop ↦ X.map t.inv.op)
    (indexIso_unique (asIso f.unop).symm (asIso g.unop).symm)

section Element

variable {N : ℕ} {A : Local.Diagram N} {d : (Fin N → SimplexCategory)ᵒᵖ}

/-- **The value of maps at a simplex.** -/
def valueAt (z : (A.obj d) _⦋0⦌) (X : Local.Diagram N) : mapSpace A X ⟶ X.obj d :=
  mapSpace.precomp (elementHom z) X ≫ (mapSpace.evalCorep d X).hom

/-- It is natural in the index. -/
theorem valueAt_map (z : (A.obj d) _⦋0⦌) (X : Local.Diagram N)
    {d' : (Fin N → SimplexCategory)ᵒᵖ} (a : d ⟶ d') :
    valueAt z X ≫ X.map a = valueAt ((A.map a).app (op ⦋0⦌) z) X :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (mapSpace.precomp_corepMap a X).symm).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      ((mapSpace.precomp_comp _ _ _).symm.trans
        (congrArg (mapSpace.precomp · X) (corepMap_elementHom a z))))))

/-- Transposed maps are read at the simplices moved by the unit. -/
theorem adjointIso_valueAt (X : Local.Diagram (N + 1)) (z : (A.obj d) _⦋0⦌) :
    (mapSpace.adjointIso ((appendInitAdjunction N).whiskerLeft SSet.{0}) A X).inv ≫
        valueAt z ((NUpleSimplicialSpace.truncation N 1).obj X) =
      valueAt (A := (initFunctor N).op ⋙ A) (d := (appendZeroFunctor N 1).op.obj d)
        ((A.map ((appendInitAdjunction N).unit.app d)).app (op ⦋0⦌) z) X := by
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun φ ↦ ?_
  refine congrArg (((φ : _ ⟶ X).app _).app l) (Prod.ext ?_ rfl)
  change (A.map _).app l ((A.obj d).map _ ((A.map (𝟙 d)).app (op ⦋0⦌) z)) =
    (A.obj _).map _ ((A.map ((initFunctor N).op.map (𝟙 _))).app (op ⦋0⦌) _)
  rw [NatTrans.naturality_apply, A.map_id, CategoryTheory.Functor.map_id, A.map_id]
  rfl

end Element

/-- Evaluation of spread maps is evaluation. -/
theorem spreadMaps_evalCorep {n : ℕ} (q : SimplexCategory) (K : Fin n → SimplexCategory)
    (X : Local.Diagram (n + 1)) :
    (spreadMaps q (mapSpace.corep (op K)) X).hom ≫ (mapSpace.evalCorep (op K) _).hom =
      mapSpace.precomp (spreadCorep q K).inv X ≫
        (mapSpace.evalCorep (op ((consIndex q n).obj K)) X).hom := by
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun φ ↦ ?_
  refine congrArg (((φ : _ ⟶ X).app _).app l) (Prod.ext ?_ rfl)
  exact Prod.ext rfl rfl

/-- Evaluation of maps out of cubes is evaluation. -/
theorem cubeMaps_evalCorep (j : ℕ) (K : Fin 2 → SimplexCategory) (X : Local.Diagram (j + 2)) :
    (cubeMaps j (mapSpace.corep (op K)) X).hom ≫ (mapSpace.evalCorep (op K) (plane j X)).hom =
      mapSpace.precomp (cubeCorep j K).inv X ≫
        (mapSpace.evalCorep (op ((planeIndex j).obj K)) X).hom := by
  induction j with
  | zero =>
    refine (Category.id_comp _).trans (Eq.symm ?_)
    exact (congrArg (· ≫ _) (mapSpace.precomp_id _ X)).trans (Category.id_comp _)
  | succ j ih =>
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (ih ((consIndex ⦋1⦌ (j + 2)).op ⋙ X))).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (spreadMaps_precomp _ _ _)).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (spreadMaps_evalCorep _ _ _)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)))))))
    exact (mapSpace.precomp_comp _ _ _).symm

/-- Based maps out of cubes are the based maps read in the plane. -/
theorem basedEmb_eq (j : ℕ) (X : Local.Diagram (j + 2)) (x : NUpleSimplicialSpace.Obj X)
    (W : Local.Diagram 2) :
    basedEmb j X x W = mapSpace.postcomp W (basedPlaneIncl j X x) ≫ (cubeMaps j W X).inv := by
  induction j with
  | zero =>
    refine Eq.symm ((Category.comp_id _).trans ?_)
    exact mapSpace.postcomp_id W X
  | succ j ih =>
    let B := (consIndex ⦋1⦌ (j + 2)).op ⋙ X
    change basedEmb j _ _ W ≫ mapSpace.postcomp _ (loopSub X x).ι ≫ (spreadMaps ⦋1⦌ _ X).inv =
      mapSpace.postcomp W (basedPlaneIncl j (loopFibre X x) (loopPoint X x) ≫
        Functor.whiskerLeft (planeIndex j).op (loopSub X x).ι) ≫
          (cubeMaps j W B).inv ≫ (spreadMaps ⦋1⦌ _ X).inv
    rw [ih, mapSpace.postcomp_comp]
    simp only [Category.assoc]
    refine congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ?_).trans
      (Category.assoc _ _ _)))
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact cubeMaps_postcomp j W (loopSub X x).ι

/-- **Values in the based plane are the values at simplices.** -/
theorem basedValue_incl {j : ℕ} {K : Fin 2 → SimplexCategory}
    (S : Local.Sub (mapSpace.corep (op K))) {A₀ A : Local.Diagram (j + 2)} {i : A₀ ⟶ A}
    (z : (A.obj (op ((planeIndex j).obj K))) _⦋0⦌) (g₀ : (cubeSides j S).toDiagram ⟶ A₀)
    (w : g₀ ≫ i = (cubeSides j S).ι ≫ cubeElement j z)
    (X : Local.Diagram (j + 2)) (x : NUpleSimplicialSpace.Obj X) :
    basedValue S (cubeElement j z) g₀ w X x ≫ (basedPlaneIncl j X x).app (op K) =
      pullback.fst _ _ ≫ valueAt z X := by
  rw [basedValue, Category.assoc, ← mapSpace.postcomp_evalCorep,
    show mapSpace.postcomp _ (basedPlaneIncl j X x) =
      basedEmb j X x (mapSpace.corep (op K)) ≫ (cubeMaps j _ X).hom by
        rw [basedEmb_eq, Category.assoc, Iso.inv_hom_id, Category.comp_id],
    Category.assoc, ← Category.assoc, basedReading_basedEmb, Category.assoc, cubeMaps_evalCorep]
  refine congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_))
  rw [cubeElement, ← mapSpace.precomp_comp, Iso.inv_hom_id_assoc]

/-- **The based solid in the solid.** -/
def basedSolidIncl (j : ℕ) (X : Local.Diagram (j + 3)) (x : NUpleSimplicialSpace.Obj X) :
    basedSolid j X x ⟶ solid j X :=
  match j, X, x with
  | 0, X, _ => 𝟙 X
  | j + 1, X, x => basedSolidIncl j (loopFibre X x) (loopPoint X x) ≫
      Functor.whiskerLeft (solidIndex j).op (loopSub X x).ι

/-- The based fibres of isomorphic diagrams in the diagrams. -/
theorem loopFibreCongr_hom_ι {N : ℕ} {A B : Local.Diagram (N + 1)} (e : A ≅ B)
    {a : NUpleSimplicialSpace.Obj A} {b : NUpleSimplicialSpace.Obj B}
    (h : (e.hom.app (op (zeroIndex (N + 1)))).app (op ⦋0⦌) a = b)
    (K : (Fin N → SimplexCategory)ᵒᵖ) :
    (loopFibreCongr e h).hom.app K ≫ (loopSub B b).ι.app K =
      (loopSub A a).ι.app K ≫ e.hom.app ((consIndex ⦋1⦌ N).op.obj K) :=
  SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦
    congrArg ((e.hom.app _).app l) (ConcreteCategory.congr_hom (NatTrans.congr_app
      ((congrArg A.map (Quiver.Hom.unop_inj rfl)).trans (A.map_id _)) l) z.1)

/-- The based planes of isomorphic diagrams in their planes. -/
theorem basedPlaneCongr_incl (j : ℕ) {A B : Local.Diagram (j + 2)} (e : A ≅ B)
    {a : NUpleSimplicialSpace.Obj A} {b : NUpleSimplicialSpace.Obj B}
    (h : (e.hom.app (op (zeroIndex (j + 2)))).app (op ⦋0⦌) a = b)
    (K : (Fin 2 → SimplexCategory)ᵒᵖ) :
    (basedPlaneCongr j e h).hom.app K ≫ (basedPlaneIncl j B b).app K =
      (basedPlaneIncl j A a).app K ≫ e.hom.app ((planeIndex j).op.obj K) := by
  induction j with
  | zero => exact (Category.comp_id _).trans (Category.id_comp _).symm
  | succ j ih =>
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (ih (loopFibreCongr e h) (loopFibreCongr_loopPoint e h))).trans
      ((Category.assoc _ _ _).trans ?_))
    exact (congrArg (_ ≫ ·) (loopFibreCongr_hom_ι e h _)).trans (Category.assoc _ _ _).symm

/-- Based fibres of truncations in the truncations. -/
theorem truncationLoopIso_hom_ι {n : ℕ} (X : Local.Diagram (n + 2))
    (x : NUpleSimplicialSpace.Obj X) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    ∃ a : (consIndex ⦋1⦌ (n + 1)).op.obj ((appendZeroFunctor n 1).op.obj K) ≅
        (appendZeroFunctor (n + 1) 1).op.obj ((consIndex ⦋1⦌ n).op.obj K),
      (truncationLoopIso X x).hom.app K ≫
        (loopSub ((NUpleSimplicialSpace.truncation (n + 1) 1).obj X) (truncationBase X x)).ι.app K =
        (loopSub X x).ι.app ((appendZeroFunctor n 1).op.obj K) ≫ X.map a.hom :=
  ⟨((eqToIso (consFunctor_comp_appendZero n)).app (⦋1⦌, K.unop)).op,
    SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl⟩

/-- **The bottom plane of the based solid in the target.** -/
theorem bottomPlaneBasedSolidIso_incl (j : ℕ) (X : Local.Diagram (j + 3))
    (x : NUpleSimplicialSpace.Obj X) (K : (Fin 2 → SimplexCategory)ᵒᵖ) :
    ∃ a : (solidIndex j).op.obj ((appendZeroFunctor 2 1).op.obj K) ≅
        (appendZeroFunctor (j + 2) 1).op.obj ((planeIndex j).op.obj K),
      (bottomPlaneBasedSolidIso j X x).hom.app K ≫
          (basedPlaneIncl j ((NUpleSimplicialSpace.truncation (j + 2) 1).obj X)
            (truncationBase X x)).app K =
        (basedSolidIncl j X x).app ((appendZeroFunctor 2 1).op.obj K) ≫ X.map a.hom := by
  induction j with
  | zero =>
    exact ⟨Iso.refl _, congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id X _).symm⟩
  | succ j ih =>
    obtain ⟨a, ha⟩ := ih (loopFibre X x) (loopPoint X x)
    obtain ⟨b, hb⟩ := truncationLoopIso_hom_ι X x ((planeIndex j).op.obj K)
    refine ⟨(consIndex ⦋1⦌ (j + 3)).op.mapIso a ≪≫ b, ?_⟩
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (basedPlaneCongr_incl j _ _ K)).trans ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) hb))))).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ha).trans ?_)
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ X.map b.hom)
      ((loopSub X x).ι.naturality a.hom)).trans ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (X.map_comp _ _).symm)))

/-- **The based plane in the target, as the based fibre of the based solid.** -/
theorem basedPlane_succ_incl (j : ℕ) (X : Local.Diagram (j + 3))
    (x : NUpleSimplicialSpace.Obj X) (K : (Fin 2 → SimplexCategory)ᵒᵖ) :
    ∃ a : (planeIndex (j + 1)).op.obj K ≅
        (solidIndex j).op.obj ((consIndex ⦋1⦌ 2).op.obj K),
      (eqToHom (basedPlane_succ j X x)).app K ≫
          (loopSub (basedSolid j X x) (basedSolidPoint j X x)).ι.app K ≫
            (basedSolidIncl j X x).app ((consIndex ⦋1⦌ 2).op.obj K) =
        (basedPlaneIncl (j + 1) X x).app K ≫ X.map a.hom := by
  induction j with
  | zero =>
    refine ⟨Iso.refl _, ?_⟩
    change 𝟙 _ ≫ (loopSub X x).ι.app K ≫ 𝟙 _ = (𝟙 _ ≫ (loopSub X x).ι.app K) ≫ X.map (𝟙 _)
    rw [X.map_id]
    rfl
  | succ j ih =>
    obtain ⟨a, ha⟩ := ih (loopFibre X x) (loopPoint X x)
    refine ⟨(consIndex ⦋1⦌ (j + 3)).op.mapIso a, ?_⟩
    refine Eq.trans ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans
      (Category.assoc _ _ _).symm) ((congrArg (· ≫ _) ha).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      ((loopSub X x).ι.naturality a.hom)).trans (Category.assoc _ _ _).symm)

end TangleGeneral.Values

end
