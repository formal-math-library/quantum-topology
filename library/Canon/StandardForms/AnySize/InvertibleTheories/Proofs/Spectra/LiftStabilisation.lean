import Canon.Lemmas.Links2.FreeSpectrum.Suspension
import Canon.StandardForms.AnySize.InvertibleTheories.Proofs.Spectra.LiftSpectrum

/-!
# Stabilisation of lifted spectra

The loops of a lifted simplicial set are the lifted loops, and the lift keeps colimits, so the
lift of spectra to a larger universe commutes with stabilisation.

## Main definitions

* `StandardForms.AnySize.loopLiftIso`: the lift commutes with loops.
* `StandardForms.AnySize.stabilisationLiftIso`: it commutes with stabilisation.
-/

universe w

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
open CobordismLurie.AnyUniverse CobordismProgram CobordismProgram.SimplicialStabilisation
open SSet (loopEval loopLevel_hom_ext)
open SSet.SymmetricSpectrum (loopLevel)

noncomputable section

namespace StandardForms.AnySize

section Loops

variable {L L' : SSet.{0}} {ℓ : 𝟙_ SSet.{0} ⟶ L} {ℓ' : 𝟙_ SSet.{0} ⟶ L'}

variable (ℓ) in
/-- **The loops of a lifted simplicial set are the lifted loops.** -/
def loopLiftIso : SSet.uliftFunctor.{w, 0}.obj (loopLevel L ℓ) ≅
    loopLevel (SSet.uliftFunctor.{w, 0}.obj L) (liftBase ℓ) :=
  NatIso.ofComponents (fun k => Equiv.toIso
    { toFun := fun F => ⟨
        { app := fun l => ↾fun p => ULift.up
            (F.down.1.app l (simplexLift.symm p.1, simplexLift.symm p.2))
          naturality := fun _ _ θ => by
            ext p
            exact congrArg ULift.up (NatTrans.naturality_apply F.down.1 θ
              ((simplexLift.symm p.1, simplexLift.symm p.2) :
                (SSet.stdSimplex.obj k.unop ⊗ Δ[1] : SSet.{0}).obj _)) }, by
        ext l p
        exact congrArg ULift.up (congrArg (fun φ => φ.app l
          (simplexLift.symm p.1, ⟨simplexLift.symm p.2.1, p.2.2⟩)) F.down.2)⟩
      invFun := fun F => ULift.up ⟨
        { app := fun l => ↾fun p => (F.1.app l (simplexLift p.1, simplexLift p.2)).down
          naturality := fun _ _ θ => ConcreteCategory.hom_ext _ _ fun p =>
            congrArg ULift.down (NatTrans.naturality_apply F.1 θ
              ((simplexLift p.1, simplexLift p.2) :
                (SSet.stdSimplex.obj k.unop ⊗ Δ[1] : SSet.{w}).obj _)) }, by
        ext l p
        exact congrArg ULift.down (congrArg (fun φ => φ.app l
          (simplexLift p.1, ⟨simplexLift p.2.1, p.2.2⟩)) F.2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl })
    fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- Evaluation of the lifted loops. -/
theorem loopLiftIso_eval : ((loopLiftIso.{w} ℓ).hom ▷ Δ[1]) ≫ loopEval = liftCylinder loopEval :=
  rfl

/-- Lifted cylinders and maps of their sources. -/
theorem map_liftCylinder {K K' : SSet.{0}} (f : K' ⟶ K) (G : K ⊗ Δ[1] ⟶ L) :
    (SSet.uliftFunctor.{w, 0}.map f ▷ Δ[1]) ≫ liftCylinder.{w} G = liftCylinder (f ▷ Δ[1] ≫ G) :=
  rfl

/-- The comparison of loops is natural. -/
theorem map_loopLiftIso (f : L ⟶ L') (hf : ℓ ≫ f = ℓ')
    (hf' : liftBase.{w} ℓ ≫ SSet.uliftFunctor.{w, 0}.map f = liftBase ℓ') :
    SSet.uliftFunctor.{w, 0}.map (LoopLevel.map f hf) ≫ (loopLiftIso ℓ').hom =
      (loopLiftIso ℓ).hom ≫ LoopLevel.map (SSet.uliftFunctor.{w, 0}.map f) hf' :=
  loopLevel_hom_ext (by
    rw [LoopLevel.comp_map_loopEval, comp_whiskerRight, Category.assoc, loopLiftIso_eval,
      loopLiftIso_eval, map_liftCylinder, LoopLevel.map_loopEval]
    rfl)

/-- The comparison of loops keeps the constant loop. -/
theorem liftBase_baseLoop :
    liftBase.{w} (baseLoop ℓ) ≫ (loopLiftIso ℓ).hom = baseLoop (liftBase ℓ) :=
  loopLevel_hom_ext (by
    rw [baseLoop_eval, comp_whiskerRight, Category.assoc, loopLiftIso_eval]
    ext k p
    exact congrArg ULift.up
      (congrArg (fun φ => φ.app k (PUnit.unit, simplexLift.symm p.2)) (baseLoop_eval ℓ)))

end Loops

variable (X : SSet.Spectrum.{0})

/-- The lifted adjoint structure map. -/
theorem map_adjointStructureMap (m : ℕ) :
    SSet.uliftFunctor.{w, 0}.map (X.adjointStructureMap m) ≫ (loopLiftIso (X.base (m + 1))).hom =
      (liftSSetSpectrum.{w}.obj X).adjointStructureMap m :=
  loopLevel_hom_ext (by
    refine Eq.trans ?_ (adjointStructureMap_eval (liftSSetSpectrum.obj X) m).symm
    rw [comp_whiskerRight, Category.assoc, loopLiftIso_eval, map_liftCylinder,
      adjointStructureMap_eval]
    rfl)

/-- The comparison of a stage. -/
def stageLift (r m : ℕ) :
    {φ : SSet.uliftFunctor.{w, 0}.obj (stage X r m).1 ⟶
        (stage (liftSSetSpectrum.{w}.obj X) r m).1 //
      liftBase (stage X r m).2 ≫ φ = (stage (liftSSetSpectrum.{w}.obj X) r m).2} :=
  match r with
  | 0 => ⟨𝟙 _, rfl⟩
  | r + 1 => ⟨(loopLiftIso (stage X r (m + 1)).2).hom ≫
      LoopLevel.map (stageLift r (m + 1)).1 (stageLift r (m + 1)).2,
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) liftBase_baseLoop).trans (baseLoop_map _ (stageLift r (m + 1)).2))⟩

/-- The comparison of a stage is an isomorphism. -/
theorem isIso_stageLift (r m : ℕ) : IsIso (stageLift.{w} X r m).1 :=
  match r with
  | 0 => inferInstanceAs (IsIso (𝟙 _))
  | r + 1 => by
    have := isIso_stageLift r (m + 1)
    have hb : (stage (liftSSetSpectrum.{w}.obj X) r (m + 1)).2 ≫ inv (stageLift X r (m + 1)).1 =
        liftBase (stage X r (m + 1)).2 :=
      (IsIso.comp_inv_eq _).2 (stageLift X r (m + 1)).2.symm
    have : IsIso (LoopLevel.map (stageLift.{w} X r (m + 1)).1 (stageLift X r (m + 1)).2) :=
      ⟨LoopLevel.map (inv (stageLift X r (m + 1)).1) hb,
        (LoopLevel.map_map _ _ _ hb (IsIso.hom_inv_id _) (Category.comp_id _)).trans
          LoopLevel.map_id,
        (LoopLevel.map_map _ _ hb _ (IsIso.inv_hom_id _) (Category.comp_id _)).trans
          LoopLevel.map_id⟩
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ (loopLiftIso (stage X r (m + 1)).2).isIso_hom this

/-- The lift of a based map is based. -/
theorem liftBase_comp {L L' : SSet.{0}} {ℓ : 𝟙_ SSet.{0} ⟶ L} {ℓ' : 𝟙_ SSet.{0} ⟶ L'} {f : L ⟶ L'}
    (hf : ℓ ≫ f = ℓ') : liftBase.{w} ℓ ≫ SSet.uliftFunctor.{w, 0}.map f = liftBase ℓ' :=
  hf ▸ rfl

/-- The comparison of the next stage after a lifted map of loops. -/
theorem map_stageLift {X Y : SSet.Spectrum.{0}} {r s m : ℕ}
    (f : (stage X r (m + 1)).1 ⟶ (stage Y s (m + 1)).1)
    (hf : (stage X r (m + 1)).2 ≫ f = (stage Y s (m + 1)).2)
    (g : (stage (liftSSetSpectrum.{w}.obj X) r (m + 1)).1 ⟶
      (stage (liftSSetSpectrum.{w}.obj Y) s (m + 1)).1)
    (hg : (stage (liftSSetSpectrum.{w}.obj X) r (m + 1)).2 ≫ g =
      (stage (liftSSetSpectrum.{w}.obj Y) s (m + 1)).2)
    (h : SSet.uliftFunctor.{w, 0}.map f ≫ (stageLift Y s (m + 1)).1 =
      (stageLift X r (m + 1)).1 ≫ g) :
    SSet.uliftFunctor.{w, 0}.map (LoopLevel.map f hf) ≫ (stageLift Y (s + 1) m).1 =
      (stageLift X (r + 1) m).1 ≫ LoopLevel.map g hg := by
  have hb : liftBase.{w} (stage X r (m + 1)).2 ≫ (stageLift X r (m + 1)).1 ≫ g =
      (stage (liftSSetSpectrum.{w}.obj Y) s (m + 1)).2 :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g) (stageLift X r (m + 1)).2).trans hg)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (map_loopLiftIso f hf (liftBase_comp hf))).trans ((Category.assoc _ _ _).trans ?_))
  refine Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm
  exact (LoopLevel.map_map _ _ (liftBase_comp hf) (stageLift Y s (m + 1)).2 h hb).trans
    (LoopLevel.map_map _ _ (stageLift X r (m + 1)).2 hg rfl hb).symm

/-- The comparisons of stages commute with the steps. -/
theorem stageLift_step (r m : ℕ) :
    SSet.uliftFunctor.{w, 0}.map (step X r m).1 ≫ (stageLift X (r + 1) m).1 =
      (stageLift X r m).1 ≫ (step (liftSSetSpectrum.{w}.obj X) r m).1 :=
  match r with
  | 0 => (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (map_adjointStructureMap X m)).trans
      ((congrArg (_ ≫ ·) LoopLevel.map_id).trans
        ((Category.comp_id _).trans (Category.id_comp _).symm)))
  | r + 1 => map_stageLift _ (step X r (m + 1)).2 _ (step (liftSSetSpectrum.{w}.obj X) r (m + 1)).2
      (stageLift_step r (m + 1))

/-- The comparisons of stages are natural. -/
theorem stageLift_naturality {X Y : SSet.Spectrum.{0}} (f : X ⟶ Y) (r m : ℕ) :
    SSet.uliftFunctor.{w, 0}.map (stageMap f r m).1 ≫ (stageLift Y r m).1 =
      (stageLift X r m).1 ≫ (stageMap (liftSSetSpectrum.{w}.map f) r m).1 :=
  match r with
  | 0 => (Category.comp_id _).trans (Category.id_comp _).symm
  | r + 1 => map_stageLift _ (stageMap f r (m + 1)).2 _
      (stageMap (liftSSetSpectrum.{w}.map f) r (m + 1)).2 (stageLift_naturality f r (m + 1))

/-- The comparison of the sequences of stages. -/
def systemLift (m : ℕ) :
    system X m ⋙ SSet.uliftFunctor.{w, 0} ⟶ system (liftSSetSpectrum.{w}.obj X) m :=
  NatTrans.ofSequence (fun r => (stageLift X r m).1) fun r =>
    (congrArg (fun φ => SSet.uliftFunctor.{w, 0}.map φ ≫ _) (trans_succ X m r)).trans
      ((stageLift_step X r m).trans
        (congrArg (_ ≫ ·) (trans_succ (liftSSetSpectrum.{w}.obj X) m r).symm))

instance (m : ℕ) : IsIso (systemLift.{w} X m) :=
  have : ∀ r, IsIso ((systemLift.{w} X m).app r) := fun r => isIso_stageLift X r m
  NatIso.isIso_of_isIso_app _

/-- A lifted level of the stabilisation is the colimit of the lifted stages. -/
def isColimitLift (m : ℕ) :
    IsColimit (SSet.uliftFunctor.{w, 0}.mapCocone (colimit.cocone (system X m))) :=
  isColimitOfPreserves _ (colimit.isColimit _)

/-- The comparison of the levels of the stabilisations. -/
def levelLift (m : ℕ) :
    SSet.uliftFunctor.{w, 0}.obj (level X m) ≅ level (liftSSetSpectrum.{w}.obj X) m :=
  (isColimitLift X m).coconePointsIsoOfNatIso (colimit.isColimit _) (asIso (systemLift X m))

/-- The comparison of levels on a stage. -/
theorem map_incl_levelLift (r m : ℕ) :
    SSet.uliftFunctor.{w, 0}.map (incl X r m) ≫ (levelLift X m).hom =
      (stageLift X r m).1 ≫ incl (liftSSetSpectrum.{w}.obj X) r m :=
  IsColimit.comp_coconePointsIsoOfNatIso_hom (isColimitLift X m) (colimit.isColimit _)
    (asIso (systemLift X m)) r

/-- The comparison of levels keeps the base points. -/
theorem base_levelLift (m : ℕ) :
    liftBase.{w} (base X m) ≫ (levelLift X m).hom = base (liftSSetSpectrum.{w}.obj X) m :=
  (Category.assoc (liftBase (stage X 0 m).2) (SSet.uliftFunctor.map (incl X 0 m)) _).trans
    ((congrArg (_ ≫ ·) (map_incl_levelLift X 0 m)).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (stageLift X 0 m).2)))

/-- The comparison of levels on the loops of a stage. -/
theorem map_inclLoop_levelLift (r m : ℕ) :
    SSet.uliftFunctor.{w, 0}.map (inclLoop X r m) ≫ (loopLiftIso (base X (m + 1))).hom ≫
        LoopLevel.map (levelLift X (m + 1)).hom (base_levelLift X (m + 1)) =
      (stageLift X (r + 1) m).1 ≫ inclLoop (liftSSetSpectrum.{w}.obj X) r m := by
  have hb := base_incl X r (m + 1)
  have hb' : liftBase.{w} (stage X r (m + 1)).2 ≫
      (stageLift X r (m + 1)).1 ≫ incl (liftSSetSpectrum.{w}.obj X) r (m + 1) =
        base (liftSSetSpectrum.{w}.obj X) (m + 1) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (stageLift X r (m + 1)).2).trans
      (base_incl (liftSSetSpectrum.{w}.obj X) r (m + 1)))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (map_loopLiftIso _ hb (liftBase_comp hb))).trans ((Category.assoc _ _ _).trans ?_))
  refine Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm
  exact (LoopLevel.map_map _ _ (liftBase_comp hb) (base_levelLift X (m + 1))
    (map_incl_levelLift X r (m + 1)) hb').trans
      (LoopLevel.map_map _ _ (stageLift X r (m + 1)).2
        (base_incl (liftSSetSpectrum.{w}.obj X) r (m + 1)) rfl hb').symm

/-- The comparison of levels commutes with the adjoint structure maps. -/
theorem levelLift_adjoint (m : ℕ) :
    SSet.uliftFunctor.{w, 0}.map (adjoint X m) ≫ (loopLiftIso (base X (m + 1))).hom ≫
        LoopLevel.map (levelLift X (m + 1)).hom (base_levelLift X (m + 1)) =
      (levelLift X m).hom ≫ adjoint (liftSSetSpectrum.{w}.obj X) m := by
  refine (isColimitLift X m).hom_ext fun r => ?_
  have h : SSet.uliftFunctor.{w, 0}.map (incl X r m) ≫ SSet.uliftFunctor.{w, 0}.map (adjoint X m) =
      SSet.uliftFunctor.{w, 0}.map (step X r m).1 ≫ SSet.uliftFunctor.{w, 0}.map (inclLoop X r m) :=
    congrArg SSet.uliftFunctor.{w, 0}.map (incl_adjoint X r m)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (map_inclLoop_levelLift X r m)).trans ?_)))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (stageLift_step X r m)).trans
    ((Category.assoc _ _ _).trans ?_))
  refine (congrArg (_ ≫ ·) (incl_adjoint (liftSSetSpectrum.{w}.obj X) r m).symm).trans ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (map_incl_levelLift X r m).symm).trans
    (Category.assoc _ _ _))

/-- The comparison of the stabilisations. -/
def spectrumLift : liftSSetSpectrum.{w}.obj (spectrum X) ⟶ spectrum (liftSSetSpectrum.{w}.obj X) :=
  SSet.Spectrum.Hom.mk (fun m => (levelLift X m).hom) (base_levelLift X) fun m => by
    have h := LoopLevel.comp_map_loopEval
      (SSet.uliftFunctor.{w, 0}.map (adjoint X m) ≫ (loopLiftIso (base X (m + 1))).hom)
      (levelLift X (m + 1)).hom (base_levelLift X (m + 1))
    refine h.symm.trans ?_
    refine (congrArg (fun φ => (φ ▷ Δ[1]) ≫ loopEval) ((Category.assoc _ _ _).trans
      (levelLift_adjoint X m))).trans ?_
    rw [comp_whiskerRight, Category.assoc]
    rfl

/-- The comparison of levels is natural. -/
theorem levelLift_naturality {X Y : SSet.Spectrum.{0}} (f : X ⟶ Y) (m : ℕ) :
    SSet.uliftFunctor.{w, 0}.map (colimMap (systemMap f m)) ≫ (levelLift Y m).hom =
      (levelLift X m).hom ≫ colimMap (systemMap (liftSSetSpectrum.{w}.map f) m) := by
  refine (isColimitLift X m).hom_ext fun r => ?_
  have h : SSet.uliftFunctor.{w, 0}.map (incl X r m) ≫
      SSet.uliftFunctor.{w, 0}.map (colimMap (systemMap f m)) =
        SSet.uliftFunctor.{w, 0}.map (stageMap f r m).1 ≫
          SSet.uliftFunctor.{w, 0}.map (incl Y r m) :=
    congrArg SSet.uliftFunctor.{w, 0}.map (incl_colimMap f r m)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (map_incl_levelLift Y r m)).trans ?_)))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (stageLift_naturality f r m)).trans
    ((Category.assoc _ _ _).trans ?_))
  refine (congrArg (_ ≫ ·) (incl_colimMap (liftSSetSpectrum.{w}.map f) r m).symm).trans ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (map_incl_levelLift X r m).symm).trans
    (Category.assoc _ _ _))

/-- **Stabilisation commutes with the lift of spectra.** -/
def stabilisationLiftIso : SimplicialStabilisation.functor ⋙ liftSSetSpectrum.{w} ≅
    liftSSetSpectrum.{w} ⋙ SimplicialStabilisation.functor :=
  NatIso.ofComponents (fun X => @asIso _ _ _ _ (spectrumLift X)
      (Published2.FreeSpectrum.isIso_of_isIso_app _ fun m => (levelLift X m).isIso_hom))
    fun f => SSet.Spectrum.Hom.ext (funext fun m => levelLift_naturality f m)


end StandardForms.AnySize
