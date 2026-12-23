import Canon.TangleGeneral.Values.Proofs.Pointed.CubeReading
import Canon.TangleGeneral.Values.Proofs.Pointed.EndPlane
import Canon.TangleGeneral.Values.Proofs.Pointed.Solid

/-!
# Values of the based plane and solid as values of the target

The based plane and the based solid are parts of the target with the earlier entries at `⦋1⦌`.
A value read from maps constant on a base is, as a value of the target, that of the maps at the
cell of the cube.

## Main definitions

* `TangleGeneral.Values.planeVal`, `solidVal`: values of the based plane and solid as values of
  the target.

## Main results

* `TangleGeneral.Values.basedValue_planeVal`: values of readings are values of maps.
* `TangleGeneral.Values.planeVal_succ`: the based plane inside the based solid.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat
open CobordismGeneral.Values (consIndex)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

/-- A value of the based plane as a value of the target. -/
def planeVal (j : ℕ) (X : Local.Diagram (j + 2)) (x : NUpleSimplicialSpace.Obj X)
    (K : (Fin 2 → SimplexCategory)ᵒᵖ) :
    (basedPlane j X x).obj K ⟶ X.obj ((planeIndex j).op.obj K) :=
  match j, X, x with
  | 0, _, _ => 𝟙 _
  | j + 1, X, x =>
      planeVal j (loopFibre X x) (loopPoint X x) K ≫ (loopSub X x).ι.app ((planeIndex j).op.obj K)

/-- A value of the based solid as a value of the target. -/
def solidVal (j : ℕ) (X : Local.Diagram (j + 3)) (x : NUpleSimplicialSpace.Obj X)
    (K : (Fin 3 → SimplexCategory)ᵒᵖ) :
    (basedSolid j X x).obj K ⟶ X.obj ((solidIndex j).op.obj K) :=
  match j, X, x with
  | 0, _, _ => 𝟙 _
  | j + 1, X, x =>
      solidVal j (loopFibre X x) (loopPoint X x) K ≫ (loopSub X x).ι.app ((solidIndex j).op.obj K)

/-- A value of the based solid is determined by that of the target. -/
theorem mono_solidVal (j : ℕ) (X : Local.Diagram (j + 3)) (x : NUpleSimplicialSpace.Obj X)
    (K : (Fin 3 → SimplexCategory)ᵒᵖ) : Mono (solidVal j X x K) := by
  induction j with
  | zero => exact inferInstanceAs (Mono (𝟙 _))
  | succ j ih =>
    have : Mono (solidVal j (loopFibre X x) (loopPoint X x) K) := ih _ _
    exact @mono_comp _ _ _ _ _ _ this _
      ((NatTrans.mono_iff_mono_app (loopSub X x).ι).1 inferInstance _)

/-- Values of the based solid are natural. -/
theorem solidVal_naturality (j : ℕ) (X : Local.Diagram (j + 3)) (x : NUpleSimplicialSpace.Obj X)
    {K K' : (Fin 3 → SimplexCategory)ᵒᵖ} (a : K ⟶ K') :
    (basedSolid j X x).map a ≫ solidVal j X x K' =
      solidVal j X x K ≫ X.map ((solidIndex j).op.map a) := by
  induction j with
  | zero => exact (Category.comp_id _).trans (Category.id_comp _).symm
  | succ j ih =>
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (ih (loopFibre X x) (loopPoint X x))).trans ((Category.assoc _ _ _).trans
        ((congrArg (solidVal j _ _ K ≫ ·) ((loopSub X x).ι.naturality _)).trans
          (Category.assoc _ _ _).symm)))

/-- Fixing the first entry, the cell of a cube is the cell of the cube one lower. -/
theorem spreadMaps_inv_evalCube (j : ℕ) (X : Local.Diagram (j + 3)) (K : Fin 2 → SimplexCategory) :
    (spreadMaps ⦋1⦌ ((cube j).obj (Canon.mapSpace.corep (op K))) X).inv ≫
        mapSpace.precomp (cubeCorep (j + 1) K).inv X ≫
          (mapSpace.evalCorep (op ((planeIndex (j + 1)).obj K)) X).hom =
      mapSpace.precomp (cubeCorep j K).inv ((consIndex ⦋1⦌ (j + 2)).op ⋙ X) ≫
        (mapSpace.evalCorep (op ((planeIndex j).obj K)) ((consIndex ⦋1⦌ (j + 2)).op ⋙ X)).hom := by
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun φ ↦ ?_
  change (X.map (headMapOf ((consIndex ⦋1⦌ (j + 2)).op.obj (op ((planeIndex j).obj K)))
    (𝟙 ⦋1⦌))).app l _ = _
  rw [headMapOf_self]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_id _) l) _

/-- The based plane inside the maps out of cubes, at a cell. -/
theorem basedEmb_planeVal (j : ℕ) (X : Local.Diagram (j + 2)) (x : NUpleSimplicialSpace.Obj X)
    (K : Fin 2 → SimplexCategory) :
    basedEmb j X x (Canon.mapSpace.corep (op K)) ≫ mapSpace.precomp (cubeCorep j K).inv X ≫
        (mapSpace.evalCorep (op ((planeIndex j).obj K)) X).hom =
      (mapSpace.evalCorep (op K) (basedPlane j X x)).hom ≫ planeVal j X x (op K) := by
  induction j with
  | zero =>
    refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun φ ↦ ?_
    rfl
  | succ j ih =>
    change (basedEmb j _ _ _ ≫ mapSpace.postcomp _ (loopSub X x).ι ≫ _) ≫ _ = _
    refine (Category.assoc _ _ _).trans ((congrArg (basedEmb j _ _ _ ≫ ·)
      ((Category.assoc _ _ _).trans (congrArg (mapSpace.postcomp _ (loopSub X x).ι ≫ ·)
        (spreadMaps_inv_evalCube j X K)))).trans ?_)
    refine (congrArg (basedEmb j _ _ _ ≫ ·) (?_ : _ = (mapSpace.precomp (cubeCorep j K).inv
      (loopFibre X x) ≫ (mapSpace.evalCorep (op ((planeIndex j).obj K)) (loopFibre X x)).hom) ≫
        (loopSub X x).ι.app (op ((planeIndex j).obj K)))).trans ?_
    · rfl
    · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        (ih (loopFibre X x) (loopPoint X x))).trans (Category.assoc _ _ _))

/-- **A value of a reading is the value of the maps at the cell of the cube.** -/
theorem basedValue_planeVal {j : ℕ} {K : Fin 2 → SimplexCategory}
    (S : Local.Sub (Canon.mapSpace.corep (op K))) {A₀ A : Local.Diagram (j + 2)} {i : A₀ ⟶ A}
    (g : (cube j).obj (Canon.mapSpace.corep (op K)) ⟶ A) (g₀ : (cubeSides j S).toDiagram ⟶ A₀)
    (w : g₀ ≫ i = (cubeSides j S).ι ≫ g) (X : Local.Diagram (j + 2))
    (x : NUpleSimplicialSpace.Obj X) :
    basedValue S g g₀ w X x ≫ planeVal j X x (op K) =
      pullback.fst _ _ ≫ mapSpace.precomp ((cubeCorep j K).inv ≫ g) X ≫
        (mapSpace.evalCorep (op ((planeIndex j).obj K)) X).hom := by
  rw [basedValue, Category.assoc, ← basedEmb_planeVal, ← Category.assoc, basedReading_basedEmb,
    mapSpace.precomp_comp]
  simp only [Category.assoc]

/-- **The based plane inside the based solid.** -/
theorem planeVal_succ (j : ℕ) (X : Local.Diagram (j + 3)) (x : NUpleSimplicialSpace.Obj X)
    (K : Fin 2 → SimplexCategory) :
    (basedPlaneToEdgePlane j X x).app (op K) ≫ solidVal j X x ((consIndex ⦋1⦌ 2).op.obj (op K)) =
      planeVal (j + 1) X x (op K) ≫
        X.map (eqToHom (congrArg (fun F ↦ op (F.obj K)) (planeIndex_succ j))) := by
  induction j with
  | zero =>
    change _ ≫ 𝟙 _ = (𝟙 _ ≫ _) ≫ X.map (𝟙 _)
    refine (Category.comp_id _).trans (Eq.trans ?_ ((congrArg₂ (· ≫ ·)
      (Category.id_comp ((loopSub X x).ι.app _)) (X.map_id _)).trans (Category.comp_id _)).symm)
    exact congrArg (fun t ↦ NatTrans.app t (op K)) (Category.id_comp (loopSub X x).ι)
  | succ j ih =>
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _) (ih (loopFibre X x) (loopPoint X x))).trans ?_
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine congrArg (planeVal (j + 1) _ _ _ ≫ ·) ?_
    refine ((loopSub X x).ι.naturality _).trans (congrArg (_ ≫ ·) ?_)
    exact congrArg X.map (eqToHom_map (consIndex ⦋1⦌ (j + 3)).op _)

end TangleGeneral.Values
