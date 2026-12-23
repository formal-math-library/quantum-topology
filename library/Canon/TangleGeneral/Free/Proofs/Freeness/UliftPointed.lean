import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.Comparison.UliftWeakEquivalence
import Canon.HigherCat.PointedEvaluation
import Canon.Lemmas.HigherCat.PathArrow
import Canon.TangleGeneral.Free.Proofs.Freeness.PointedTarget
import Canon.TangleGeneral.Free.Proofs.Freeness.Ulift.Spaces

/-!
# Pointed maps in a larger universe and along isomorphisms of the target

Homotopy coherent transformations between lifted diagrams are the lifted transformations, so the
space of pointed maps between lifted spaces is the lifted one, compatibly with evaluation. An
isomorphism of targets gives an isomorphism of the spaces of pointed maps. Hence the property
that evaluation at a vertex is a weak equivalence is kept by lifting and by isomorphisms.

## Main results

* `TangleGeneral.Freeness.isWeakEquivalence_evalAt_uliftFunctor`
* `TangleGeneral.Freeness.isWeakEquivalence_evalAt_of_iso`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat

noncomputable section

namespace TangleGeneral.Freeness

section Coherent

variable {D : Type} [SmallCategory D] (F G : D ⥤ SSet.{0})

/-- A point of a product of a lifted space with two simplices, read in the small universe. -/
private def downPoint {S : SSet.{0}} {a b : SimplexCategory} {m : SimplexCategoryᵒᵖ}
    (p : (SSet.uliftFunctor.{u, 0}.obj S ⊗ SSet.stdSimplex.{u}.obj a ⊗
      SSet.stdSimplex.{u}.obj b).obj m) :
    (S ⊗ SSet.stdSimplex.{0}.obj a ⊗ SSet.stdSimplex.{0}.obj b).obj m :=
  ((p.1 : ULift.{u} (S.obj m)).down,
    SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv p.2.1),
    SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv p.2.2))

/-- A point of a product with two simplices, lifted. -/
private def upPoint {S : SSet.{0}} {a b : SimplexCategory} {m : SimplexCategoryᵒᵖ}
    (p : (S ⊗ SSet.stdSimplex.{0}.obj a ⊗ SSet.stdSimplex.{0}.obj b).obj m) :
    (SSet.uliftFunctor.{u, 0}.obj S ⊗ SSet.stdSimplex.{u}.obj a ⊗
      SSet.stdSimplex.{u}.obj b).obj m :=
  ((ULift.up p.1 : ULift.{u} (S.obj m)),
    SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv p.2.1),
    SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv p.2.2))

/-- A map out of a product with two simplices, lifted. -/
private def upHom {S T : SSet.{0}} {a b : SimplexCategory}
    (f : S ⊗ SSet.stdSimplex.{0}.obj a ⊗ SSet.stdSimplex.{0}.obj b ⟶ T) :
    SSet.uliftFunctor.{u, 0}.obj S ⊗ SSet.stdSimplex.{u}.obj a ⊗ SSet.stdSimplex.{u}.obj b ⟶
      SSet.uliftFunctor.{u, 0}.obj T where
  app m := ↾fun p ↦ (ULift.up (f.app m (downPoint p)) : ULift.{u} (T.obj m))
  naturality _ _ g := by
    refine ConcreteCategory.hom_ext _ _ fun p ↦ ?_
    exact congrArg ULift.up (NatTrans.naturality_apply f g (downPoint p))

/-- A map between lifted spaces out of a product with two simplices, in the small universe. -/
private def downHom {S T : SSet.{0}} {a b : SimplexCategory}
    (f : SSet.uliftFunctor.{u, 0}.obj S ⊗ SSet.stdSimplex.{u}.obj a ⊗
      SSet.stdSimplex.{u}.obj b ⟶ SSet.uliftFunctor.{u, 0}.obj T) :
    S ⊗ SSet.stdSimplex.{0}.obj a ⊗ SSet.stdSimplex.{0}.obj b ⟶ T where
  app m := ↾fun p ↦ (f.app m (upPoint p) : ULift.{u} (T.obj m)).down
  naturality _ _ g := by
    refine ConcreteCategory.hom_ext _ _ fun p ↦ ?_
    exact congrArg ULift.down (NatTrans.naturality_apply f g (upPoint p))

/-- Coherent families between lifted diagrams are the lifted coherent families. -/
def coherentFamilyUliftEquiv (l : SimplexCategory) :
    { φ : CoherentFamily F G (SSet.stdSimplex.obj l) // φ.IsCoherent } ≃
      { φ : CoherentFamily (F ⋙ SSet.uliftFunctor.{u, 0}) (G ⋙ SSet.uliftFunctor.{u, 0})
          (SSet.stdSimplex.obj l) // φ.IsCoherent } where
  toFun φ := ⟨fun n σ ↦ upHom (φ.1 n σ),
    fun k n θ σ ↦ by
      refine SSet.hom_ext fun m ↦ ?_
      refine ConcreteCategory.hom_ext _ _ fun p ↦ ?_
      exact congrArg ULift.up
        (ConcreteCategory.congr_hom (congr_app (φ.2 k n θ σ) m) (downPoint p))⟩
  invFun φ := ⟨fun n σ ↦ downHom (φ.1 n σ),
    fun k n θ σ ↦ by
      refine SSet.hom_ext fun m ↦ ?_
      refine ConcreteCategory.hom_ext _ _ fun p ↦ ?_
      exact congrArg ULift.down
        (ConcreteCategory.congr_hom (congr_app (φ.2 k n θ σ) m) (upPoint p))⟩
  left_inv _ := Subtype.ext (funext fun _ ↦ funext fun _ ↦ SSet.hom_ext fun _ ↦
    ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)
  right_inv _ := Subtype.ext (funext fun _ ↦ funext fun _ ↦ SSet.hom_ext fun _ ↦
    ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)

/-- Homotopy coherent transformations commute with the larger universe. -/
def coherentNatUliftIso :
    SSet.uliftFunctor.{u, 0}.obj (coherentNat F G) ≅
      coherentNat (F ⋙ SSet.uliftFunctor.{u, 0}) (G ⋙ SSet.uliftFunctor.{u, 0}) :=
  NatIso.ofComponents
    (fun l ↦ (Equiv.ulift.trans (coherentFamilyUliftEquiv F G l.unop)).toIso) fun _ ↦ by
      refine ConcreteCategory.hom_ext _ _ fun _ ↦ ?_
      exact Subtype.ext (funext fun _ ↦ funext fun _ ↦
        SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)

variable {F G}

/-- The identification is natural in the source. -/
theorem coherentNatUliftIso_precomp {F' : D ⥤ SSet.{0}} (α : F' ⟶ F) :
    SSet.uliftFunctor.{u, 0}.map (coherentNat.precomp α G) ≫ (coherentNatUliftIso F' G).hom =
      (coherentNatUliftIso F G).hom ≫
        coherentNat.precomp (Functor.whiskerRight α SSet.uliftFunctor.{u, 0})
          (G ⋙ SSet.uliftFunctor.{u, 0}) :=
  by
  refine SSet.hom_ext fun _ ↦ ?_
  refine ConcreteCategory.hom_ext _ _ fun _ ↦ ?_
  exact Subtype.ext (funext fun _ ↦ funext fun _ ↦ SSet.hom_ext fun _ ↦
    ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)

/-- The identification is compatible with evaluation. -/
theorem coherentNatUliftIso_evalAt (d : D) (x : F.obj d _⦋0⦌) :
    (coherentNatUliftIso F G).hom ≫
        coherentNat.evalAt (F := F ⋙ SSet.uliftFunctor.{u, 0}) d (ULift.up x) =
      SSet.uliftFunctor.{u, 0}.map (coherentNat.evalAt d x) := by
  refine SSet.hom_ext fun _ ↦ ?_
  refine ConcreteCategory.hom_ext _ _ fun _ ↦ ?_
  rfl

end Coherent

variable {N : ℕ}

/-- Lifting keeps the property that evaluation at a vertex is a weak equivalence of pointed
maps. -/
theorem isWeakEquivalence_evalAt_uliftFunctor {A₀ A : NUpleSimplicialSpace.{0} N} (j : A₀ ⟶ A)
    (Z : NUpleSimplicialSpace.{0} N) (z : Z.Obj) (K : (Fin N → SimplexCategory)ᵒᵖ)
    (a : A.obj K _⦋0⦌) (h : IsWeakEquivalence (pointedMapSpace.evalAt j Z z K a)) :
    IsWeakEquivalence (pointedMapSpace.evalAt (Functor.whiskerRight j SSet.uliftFunctor.{u, 0})
      (Z ⋙ SSet.uliftFunctor.{u, 0}) (ULift.up z) K (ULift.up a)) := by
  let f := coherentNat.precomp j Z
  let g : Δ[0] ⟶ coherentNat A₀ Z := SSet.const (coherentNat.ofNatTrans (A₀.constAt z))
  let m := hoPullback.map (f := SSet.uliftFunctor.{u, 0}.map f)
    (g := SSet.uliftFunctor.{u, 0}.map g)
    (f' := coherentNat.precomp (Functor.whiskerRight j SSet.uliftFunctor.{u, 0})
      (Z ⋙ SSet.uliftFunctor.{u, 0}))
    (g' := (SSet.const (coherentNat.ofNatTrans (NUpleSimplicialSpace.constAt
      (A₀ ⋙ SSet.uliftFunctor.{u, 0}) (C := Z ⋙ SSet.uliftFunctor.{u, 0}) (ULift.up z))) :
        Δ[0] ⟶ coherentNat (A₀ ⋙ SSet.uliftFunctor.{u, 0}) (Z ⋙ SSet.uliftFunctor.{u, 0})))
    (coherentNatUliftIso A Z).hom (SSet.stdSimplexUliftIso 0).hom
    (coherentNatUliftIso A₀ Z).hom (coherentNatUliftIso_precomp j)
    (by
      refine SSet.hom_ext fun _ ↦ ?_
      refine ConcreteCategory.hom_ext _ _ fun _ ↦ ?_
      exact Subtype.ext (funext fun _ ↦ funext fun _ ↦ SSet.hom_ext fun _ ↦
        ConcreteCategory.hom_ext _ _ fun _ ↦ rfl))
  have : IsIso m := hoPullback.isIso_map _ _ _ _ _
  have := isIso_hoPullbackUlift.{u} f g
  refine IsWeakEquivalence.of_comp_left
    (isWeakEquivalence_of_isIso (hoPullbackUlift.{u} f g ≫ m)) ?_
  have e : (hoPullbackUlift.{u} f g ≫ m) ≫
      pointedMapSpace.evalAt (Functor.whiskerRight j SSet.uliftFunctor.{u, 0})
        (Z ⋙ SSet.uliftFunctor.{u, 0}) (ULift.up z) K (ULift.up a) =
        SSet.uliftFunctor.{u, 0}.map (pointedMapSpace.evalAt j Z z K a) := by
    unfold pointedMapSpace.evalAt pointedMapSpace.forget
    simp only [m, Category.assoc]
    rw [hoPullback.map_fst_assoc, hoPullbackUlift, hoPullback.mk_fst_assoc,
      coherentNatUliftIso_evalAt, ← Functor.map_comp]
  rw [e]
  exact CobordismGeneral.Localisation.isWeakEquivalence_uliftFunctor_map h

/-- An isomorphism of targets keeps the property that evaluation at a vertex is a weak
equivalence of pointed maps. -/
theorem isWeakEquivalence_evalAt_of_iso {A₀ A X X' : NUpleSimplicialSpace.{u} N} (j : A₀ ⟶ A)
    (e : X ≅ X') (x : X.Obj) (K : (Fin N → SimplexCategory)ᵒᵖ) (a : A.obj K _⦋0⦌)
    (h : IsWeakEquivalence (pointedMapSpace.evalAt j X x K a)) :
    IsWeakEquivalence (pointedMapSpace.evalAt j X' (NUpleSimplicialSpace.objMap e.hom x) K a) := by
  have hiso : ∀ B : NUpleSimplicialSpace.{u} N, IsIso (coherentNat.postcomp B e.hom) := fun B ↦
    ⟨coherentNat.postcomp B e.inv, by
      constructor <;> rw [← coherentNat.postcomp_comp] <;>
        simp [coherentNat.postcomp_id]⟩
  have := hiso A
  have := hiso A₀
  have : IsIso (pointedTarget j e.hom x) := hoPullback.isIso_map _ _ _ _ _
  refine IsWeakEquivalence.of_comp_left (isWeakEquivalence_of_isIso (pointedTarget j e.hom x)) ?_
  have eq : pointedTarget j e.hom x ≫
      pointedMapSpace.evalAt j X' (NUpleSimplicialSpace.objMap e.hom x) K a =
        pointedMapSpace.evalAt j X x K a ≫ e.hom.app K :=
    pointedTarget_evalAt j e.hom x K a
  rw [eq]
  exact h.comp (isWeakEquivalence_of_isIso _)

end TangleGeneral.Freeness
