import Canon.Lemmas.StandardForms.AnySize.PairComponents
import Canon.StandardForms.AnySize.Proofs.CoherentAlong
import Canon.StandardForms.AnySize.Proofs.PairsReduction

/-!
# Pairs of a theory on curves and a family over the round discs, as a construction

The theories on the lifted 0- and 1-manifolds, the families over the lifted round discs and the
pairs of both with the same values on the circles and on the empty 1-manifolds are constructions
with small support on the targets, and sending a theory on the noncompact surfaces to such a pair is
natural in the target.

## Main definitions

* `StandardForms.AnySize.agreementFrom f g`: pairs of elements of two constructions that agree.
* `StandardForms.AnySize.discPairsFrom E`: the pairs of `StandardForms.AnySize.fillingPairs`.
* `StandardForms.AnySize.evalDiscsNat E`: the evaluation on the discs, natural in the target.
* `StandardForms.AnySize.discPairsLift E Z hZ`: the pairs at the lift of a small target.

## Main results

* `StandardForms.AnySize.hasSmallSupport_discPairsFrom`
* `StandardForms.AnySize.liftIso_evalFillings`: the evaluation at the lift of a small target.
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherBord Bundle CobordismProgram Limits
open CobordismLurie (liftGamma liftSSet)
open CobordismLurie.AnyUniverse

noncomputable section

namespace StandardForms.AnySize

section Agreement

variable {n : ℕ} {F G H : (SegalGamma ⥤ NUpleSimplicialSpace.{w} n) ⥤ SSet.{w}}
  (f : Fin 2 → (F ⟶ H)) (g : Fin 2 → (G ⟶ H))

/-- The pairs of elements of two constructions whose two images in a third agree. -/
def agreementFrom : (SegalGamma ⥤ NUpleSimplicialSpace.{w} n) ⥤ SSet.{w} where
  obj C := (agreement (fun j => (f j).app C) fun j => (g j).app C : SSet.{w})
  map {C C'} i :=
    { app := fun m => ↾fun p => ⟨((F.map i).app m p.1.1, (G.map i).app m p.1.2), fun j =>
        (congrArg (fun t => t.app m p.1.1) ((f j).naturality i)).trans
          ((congrArg ((H.map i).app m) (p.2 j)).trans
            (congrArg (fun t => t.app m p.1.2) ((g j).naturality i)).symm)⟩
      naturality := fun m m' θ => by
        refine ConcreteCategory.hom_ext _ _ fun p => Subtype.ext ?_
        exact Prod.ext (NatTrans.naturality_apply (F.map i) θ _)
          (NatTrans.naturality_apply (G.map i) θ _) }
  map_id C := by
    refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun p => Subtype.ext ?_
    exact Prod.ext (congrArg (fun t => t.app m p.1.1) (F.map_id C))
      (congrArg (fun t => t.app m p.1.2) (G.map_id C))
  map_comp i i' := by
    refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun p => Subtype.ext ?_
    exact Prod.ext (congrArg (fun t => t.app m p.1.1) (F.map_comp i i'))
      (congrArg (fun t => t.app m p.1.2) (G.map_comp i i'))

/-- The first element of a pair. -/
def agreementFst : agreementFrom f g ⟶ F where
  app _ := { app := fun _ => ↾fun p => p.1.1 }

/-- The second element of a pair. -/
def agreementSnd : agreementFrom f g ⟶ G where
  app _ := { app := fun _ => ↾fun p => p.1.2 }

/-- The pairs that agree form a fibre product. -/
theorem isPullback_agreement {A B S : SSet.{w}} (f : Fin 2 → (A ⟶ S)) (g : Fin 2 → (B ⟶ S)) :
    IsPullback ((agreement f g).ι ≫ fst A B) ((agreement f g).ι ≫ snd A B) (Pi.lift f)
      (Pi.lift g) := by
  refine ⟨⟨Pi.hom_ext _ _ fun j => ?_⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => agreement.lift s.fst s.snd fun j => ?_) (fun s => ?_) (fun s => ?_)
    fun s m h₁ h₂ => ?_⟩⟩
  · rw [Category.assoc, Category.assoc, Category.assoc, Pi.lift_π, Category.assoc, Pi.lift_π]
    exact SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun p => p.2 j
  · simpa using s.condition =≫ Pi.π _ j
  · rfl
  · rfl
  · rw [← cancel_mono (agreement f g).ι]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, h₁]
      rfl
    · rw [Category.assoc, h₂]
      rfl

variable {f g}

/-- Pairs of elements of two constructions with small support have small support. -/
theorem HasSmallSupport.agreementFrom (hF : HasSmallSupport F) (hG : HasSmallSupport G)
    (hH : HasSmallSupport H) : HasSmallSupport (agreementFrom f g) :=
  .of_isPullback hF hG (.pi fun _ : Fin 2 => hH) (fst := agreementFst f g) (snd := agreementSnd f g)
    (f := piConstruction.lift f) (g := piConstruction.lift g) fun _ => isPullback_agreement _ _

end Agreement

section Lift

variable {P A B S : SSet.{0}} {A' B' S' : SSet.{w}} {p : P ⟶ A} {q : P ⟶ B} {f : Fin 2 → (A ⟶ S)}
  {g : Fin 2 → (B ⟶ S)} {f' : Fin 2 → (A' ⟶ S')} {g' : Fin 2 → (B' ⟶ S')}

/-- A lifted fibre product of pairs of maps as the pairs that agree in a larger universe. -/
def agreementLift (h : IsPullback p q (lift (f 0) (f 1)) (lift (g 0) (g 1)))
    (α : SSet.uliftFunctor.{w, 0}.obj A ≅ A') (β : SSet.uliftFunctor.{w, 0}.obj B ≅ B')
    (γ : SSet.uliftFunctor.{w, 0}.obj S ≅ S')
    (hf : ∀ j, α.hom ≫ f' j = SSet.uliftFunctor.{w, 0}.map (f j) ≫ γ.hom)
    (hg : ∀ j, β.hom ≫ g' j = SSet.uliftFunctor.{w, 0}.map (g j) ≫ γ.hom) :
    SSet.uliftFunctor.{w, 0}.obj P ≅ (agreement f' g' : SSet.{w}) :=
  have hw : ∀ j, p ≫ f j = q ≫ g j := fun j => by
    have h₀ := h.w =≫ fst _ _
    have h₁ := h.w =≫ snd _ _
    revert j
    simp only [Fin.forall_fin_two]
    simpa using ⟨h₀, h₁⟩
  let φ : SSet.uliftFunctor.{w, 0}.obj P ⟶ (agreement f' g' : SSet.{w}) :=
    agreement.lift (SSet.uliftFunctor.{w, 0}.map p ≫ α.hom)
      (SSet.uliftFunctor.{w, 0}.map q ≫ β.hom) fun j => by
        rw [Category.assoc, Category.assoc, hf, hg, ← Category.assoc, ← Category.assoc,
          ← Functor.map_comp, ← Functor.map_comp, hw]
  have : IsIso φ := by
    have : ∀ m, IsIso (φ.app m) := fun m => by
      have hm := h.map ((evaluation _ _).obj m)
      have hα := (isIso_iff_bijective (α.hom.app m)).1 inferInstance
      have hβ := (isIso_iff_bijective (β.hom.app m)).1 inferInstance
      have hγ := (isIso_iff_bijective (γ.hom.app m)).1 inferInstance
      refine (isIso_iff_bijective _).2 ⟨fun a b hab => ?_, fun b => ?_⟩
      · have h₁ := hα.1 (congrArg (fun t => t.1.1) hab)
        have h₂ := hβ.1 (congrArg (fun t => t.1.2) hab)
        exact ULift.ext _ _ (Types.ext_of_isPullback hm (congrArg ULift.down h₁)
          (congrArg ULift.down h₂))
      · obtain ⟨a, ha⟩ := hα.2 b.1.1
        obtain ⟨c, hc⟩ := hβ.2 b.1.2
        have hj : ∀ j, (f j).app m a.down = (g j).app m c.down := fun j =>
          congrArg ULift.down (hγ.1 (((congrArg (fun t => t.app m a) (hf j)).symm.trans
            ((congrArg ((f' j).app m) ha).trans (b.2 j))).trans
              ((congrArg ((g' j).app m) hc).symm.trans (congrArg (fun t => t.app m c) (hg j)))))
        obtain ⟨x, hx₁, hx₂⟩ := Types.exists_of_isPullback hm a.down c.down
          (Prod.ext (hj 0) (hj 1))
        refine ⟨ULift.up x, Subtype.ext (Prod.ext ?_ ?_)⟩
        · exact (congrArg (fun t => α.hom.app m (ULift.up t)) hx₁).trans ha
        · exact (congrArg (fun t => β.hom.app m (ULift.up t)) hx₂).trans hc
    exact NatIso.isIso_of_isIso_app _
  asIso φ

end Lift

variable {X : Type} [TopologicalSpace X] (E : X → Type) [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]

/-- Values on the circles or the empty 1-manifolds, natural in the target. -/
def boundaryValuesNat (j : Fin 2) :
    coherentAlong lowIndex (objectsDiagram (liftGamma.{w} (oneDimensional E))) ⟶
      coherentAlong (unitalArrowIndex ⋙ lowIndex)
        ((Functor.const UnitalArrowShape).obj (liftSSet.{w} (roundDiscs E : SSet.{0}))) where
  app C := boundaryValues E C j
  naturality _ _ _ := rfl

/-- Sources or targets of families of 2-morphisms, natural in the target. -/
def cellEndsNat (K : SSet.{w}) (j : Fin 2) :
    coherentAlong unitalCellIndex ((Functor.const (Ends × UnitalArrowShape)).obj K) ⟶
      coherentAlong (unitalArrowIndex ⋙ lowIndex) ((Functor.const UnitalArrowShape).obj K) where
  app C := cellEnds C K j
  naturality _ _ i := by
    refine SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun φ => Subtype.ext (funext fun m =>
      funext fun σ => SSet.hom_ext fun q => ConcreteCategory.hom_ext _ _ fun a => ?_)
    exact (congrArg (fun t => t.app q
      (((φ.1 m (σ ⋙ Prod.sectR (C := Ends) (some j) UnitalArrowShape)).app q) a))
        ((Functor.uncurry.map i).naturality ((heightFace j).app (σ.obj (Fin.last m))))).symm

/-- The pairs of a theory on the lifted 0- and 1-manifolds and a family over the round discs, as a
construction on targets. -/
def discPairsFrom : (SegalGamma ⥤ NUpleSimplicialSpace.{w} (1 + 1)) ⥤ SSet.{w} :=
  agreementFrom (boundaryValuesNat E) (cellEndsNat (liftSSet.{w} (roundDiscs E : SSet.{0})))

/-- Sending a theory on the lifted noncompact part to its pair is natural in the target. -/
def evalDiscsNat : functorsFrom.{w} (ncPart E) ⟶ discPairsFrom.{w} E where
  app C := evalFillings E C
  naturality _ _ _ := rfl

/-- The lifted space of round discs is small. -/
theorem isSmallDiagram_roundDiscs {D : Type} [SmallCategory D] :
    IsSmallDiagram ((Functor.const D).obj (liftSSet.{w} (roundDiscs E : SSet.{0}))) := fun _ m =>
  inferInstanceAs (Small.{0} (ULift.{w} ((roundDiscs E : SSet.{0}).obj m)))

/-- The pairs have small support. -/
theorem hasSmallSupport_discPairsFrom : HasSmallSupport (discPairsFrom.{w} E) :=
  .agreementFrom
    (.coherentAlong _ (isSmallDiagram_tensor_cell (isSmallDiagram_liftGamma (oneDimensional E))
      (zeroIndex 1)))
    (.coherentAlong _ (isSmallDiagram_roundDiscs E))
    (.coherentAlong _ (isSmallDiagram_roundDiscs E))

variable (Z : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)) (hZ : IsSymmetricMonoidalComplete Z)

/-- The pairs for a small target, in a larger universe. -/
def discPairsLift : SSet.uliftFunctor.{w, 0}.obj (circleLifts E Z hZ) ≅
    fillingPairs E (liftGamma.{w} Z) :=
  agreementLift (IsPullback.of_hasPullback _ _).flip
    ((symmMonoidalFunLiftIso (oneDimensional E) (Z ⋙ NUpleSimplicialSpace.truncation 1 1)).app _)
    (coherentAlongLift unitalCellIndex (Functor.constComp _ _ _).symm Z)
    (coherentAlongLift (unitalArrowIndex ⋙ lowIndex) (Functor.constComp _ _ _).symm Z)
    (fun _ => rfl) (fun _ => rfl)

/-- At the lift of a small target the evaluation on the discs is the lifted one. -/
theorem liftIso_evalFillings :
    ((symmMonoidalFunLiftIso (ncPart E) Z).app (op (zeroIndex 2))).hom ≫
        evalFillings E (liftGamma.{w} Z) =
      SSet.uliftFunctor.{w, 0}.map (evalDiscs E Z hZ) ≫ (discPairsLift E Z hZ).hom := by
  have h₁ : evalDiscs E Z hZ ≫ circleLifts.theory E Z hZ = CobordismProgram.theoryRestrict E Z :=
    pullback.lift_snd _ _ _
  have h₂ : evalDiscs E Z hZ ≫ circleLifts.family E Z hZ = CobordismProgram.discValues E Z :=
    pullback.lift_fst _ _ _
  refine (cancel_mono (agreement (boundaryValues E (liftGamma.{w} Z))
    (cellEnds (liftGamma.{w} Z) _)).ι).1 (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · refine Eq.trans (b := SSet.uliftFunctor.{w, 0}.map (CobordismProgram.theoryRestrict E Z) ≫
      ((symmMonoidalFunLiftIso (oneDimensional E)
        (Z ⋙ NUpleSimplicialSpace.truncation 1 1)).app _).hom) rfl ?_
    rw [← h₁]
    rfl
  · refine Eq.trans (b := SSet.uliftFunctor.{w, 0}.map (CobordismProgram.discValues E Z) ≫
      (coherentAlongLift unitalCellIndex (Functor.constComp _ _ _).symm Z).hom) rfl ?_
    rw [← h₂]
    rfl

end StandardForms.AnySize
