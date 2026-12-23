import Canon.CobordismLurie.AnyUniverse.Proofs.Assembly.FdPieces
import Canon.CobordismProgram.UnitSourceArrows
import Canon.StandardForms.AnySize.FreeBoundary.Proofs.TwoPathPullback
import Canon.StandardForms.AnySize.Proofs.CellEvaluation
import Canon.StandardForms.AnySize.Proofs.LiftedConstruction

/-!
# The 1-morphisms that start at the unit, for targets of any size

The space of 1-morphisms with source identified with the unit, evaluation of lifted theories at a
lifted 1-morphism whose source is a unit, and the comparison with the homotopy fibre over one unit
object are natural in the target and compatible with lifts.  So the last two are weak equivalences
for a target with duals in any universe as soon as they are for all small ones.

## Main results

* `StandardForms.AnySize.isWeakEquivalence_unitSourceEval_of_small`
* `StandardForms.AnySize.isWeakEquivalence_ofFiber_of_small`
* `StandardForms.AnySize.unitSource_classification_of_small`: both, and that theories form an
  `∞`-groupoid.
-/

universe w u

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat
open CobordismLurie CobordismLurie.AnyUniverse CobordismProgram

noncomputable section

namespace StandardForms.AnySize

section Edge

variable {D : Type} [SmallCategory D] {F G G' : D ⥤ SSet.{u}} {d d' : D}

/-- Composition of coherent transformations maps the paths of an edge. -/
theorem postcomp_evalEdge (β : G ⟶ G') (a : d ⟶ d') (x : (F.obj d) _⦋0⦌) :
    coherentNat.postcomp F β ≫ evalEdge a x = evalEdge a x ≫ (ihom Δ[1]).map (β.app d') := by
  rw [evalEdge, evalEdge, ← MonoidalClosed.curry_natural_left,
    ← MonoidalClosed.curry_natural_right]
  refine congrArg MonoidalClosed.curry ?_
  ext l ⟨t, φ⟩
  rfl

end Edge

variable {n : ℕ}

section Construction

/-- The source of a 1-morphism, natural in the target. -/
def sourceOf (n : ℕ) :
    levelOf.{w} (1 : ℕ) (op (arrowIndex n)) ⟶ levelOf.{w} (1 : ℕ) (op (zeroIndex (n + 1))) where
  app C := sourceMap (C.obj (1 : ℕ))
  naturality _ _ i := ((i.app (1 : ℕ)).naturality (sourceHom n).op).symm

/-- The unit, natural in the target. -/
def unitOf (n : ℕ) :
    levelOf.{w} (0 : ℕ) (op (zeroIndex n)) ⟶ levelOf.{w} (1 : ℕ) (op (zeroIndex n)) where
  app C := unitMap C
  naturality _ _ i := congrArg (fun t => t.app (op (zeroIndex n)))
    (i.naturality (SegalGamma.unitHom (1 : ℕ))).symm

/-- The object of an object identified with the unit, natural in the target. -/
def nearUnitOf (n : ℕ) :
    hoPullbackFunctor (unitOf.{w} n) (𝟙 _) ⟶ levelOf.{w} (1 : ℕ) (op (zeroIndex n)) where
  app C := hoPullback.snd (unitMap C) (𝟙 (C.obj (1 : ℕ)).core)
  naturality _ _ _ := by
    dsimp only [hoPullbackFunctor]
    exact hoPullback.map_snd ..

/-- The 1-morphisms with source identified with the unit, as a construction on `Γ`-objects. -/
def unitSourceOf (n : ℕ) : (SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1)) ⥤ SSet.{w} :=
  hoPullbackFunctor (sourceOf n) (nearUnitOf (n + 1))

/-- The 1-morphisms with source identified with the unit have small support. -/
theorem hasSmallSupport_unitSourceOf (n : ℕ) : HasSmallSupport (unitSourceOf.{w} n) :=
  .hoPullback (.levelOf _ _)
    (.hoPullback (.levelOf _ _) (.levelOf _ _) (.levelOf _ _) _ _) (.levelOf _ _) _ _

/-- They form a Kan complex for a target with Kan levels. -/
theorem keepsKan_unitSourceOf (n : ℕ) : KeepsKan (unitSourceOf.{w} n) :=
  .hoPullback (.levelOf _ _)
    (.hoPullback (.levelOf _ _) (.levelOf _ _) (.levelOf _ _) _ _) (.levelOf _ _) _ _

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1)}

/-- Evaluation at a 1-morphism whose source is a unit, natural in the target. -/
def unitSourceEvalOf (f : ((A.obj (1 : ℕ)).obj (op (arrowIndex n))) _⦋0⦌) (p : (A.obj (0 : ℕ)).Obj)
    (h : (sourceMap (A.obj (1 : ℕ))).app _ f = (unitMap A).app _ p) :
    coherentFrom (objectsDiagram A) ⟶ unitSourceOf n where
  app C := unitSourceEval C f p h
  naturality _ _ i :=
    twoPathPullback.comp_mk_eq_mk_comp_map ((sourceOf n).naturality i).symm
      ((unitOf (n + 1)).naturality i).symm
      (coherentNat.postcomp_evalAt _ _ _) (coherentNat.postcomp_evalAt _ _ _)
      (coherentNat.postcomp_evalAt _ _ _) (postcomp_evalEdge _ _ _) (postcomp_evalEdge _ _ _)

end Construction

section Lift

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)}
  (Z : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1))
  {d d' : SegalGamma × (Fin (n + 1) → SimplexCategory)ᵒᵖ}

/-- Functors into a small target, lifted to a larger universe. -/
abbrev objectsLift (A Z : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)) :
    SSet.uliftFunctor.{w, 0}.obj (coherentNat (objectsDiagram A) (Functor.uncurry.obj Z)) ≅
      coherentNat (objectsDiagram (liftGamma.{w} A)) (Functor.uncurry.obj (liftGamma.{w} Z)) :=
  coherentLift (sourceLiftIso.{w} A (op (zeroIndex (n + 1)))) Z

/-- A vertex of a small `Γ`-object paired with the one cell, lifted to a larger universe. -/
abbrev vertexLift (x : (objectsDiagram A).obj d _⦋0⦌) :
    (objectsDiagram (liftGamma.{w} A)).obj d _⦋0⦌ :=
  ((sourceLiftIso.{w} A (op (zeroIndex (n + 1)))).inv.app d).app _ (ULift.up x)

/-- The paths on an arrow of functors between lifts are the lifted paths. -/
theorem objectsLift_evalEdge (a : d ⟶ d') (x : (objectsDiagram A).obj d _⦋0⦌) :
    @CategoryStruct.comp SSet _ _ _
        (pathSpace (SSet.uliftFunctor.{w, 0}.obj ((Functor.uncurry.obj Z).obj d')))
        (objectsLift.{w} A Z).hom (evalEdge (F := objectsDiagram (liftGamma.{w} A))
          (G := Functor.uncurry.obj (liftGamma.{w} Z)) a (vertexLift x)) =
      SSet.uliftFunctor.{w, 0}.map (evalEdge (F := objectsDiagram A) a x) ≫ pathUlift _ := by
  apply MonoidalClosed.uncurry_injective
  refine Eq.trans ?_ (uncurry_map_comp_pathUlift _).symm
  refine (MonoidalClosed.uncurry_natural_left _ _).trans ?_
  refine (congrArg (_ ≫ ·) (MonoidalClosed.uncurry_curry _)).trans (Eq.trans ?_
    (congrArg (fun t => _ ≫ SSet.uliftFunctor.{w, 0}.map t) (MonoidalClosed.uncurry_curry _).symm))
  exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

variable (f : ((A.obj (1 : ℕ)).obj (op (arrowIndex n))) _⦋0⦌) (p : (A.obj (0 : ℕ)).Obj)
  (h : (sourceMap (A.obj (1 : ℕ))).app _ f = (unitMap A).app _ p)
  (h' : (sourceMap ((liftGamma.{w} A).obj (1 : ℕ))).app _ (ULift.up f) =
    (unitMap (liftGamma.{w} A)).app _ (ULift.up p))

/-- Evaluation of functors between lifts at a lifted 1-morphism is the lifted evaluation. -/
theorem objectsLift_unitSourceEval :
    (objectsLift.{w} A Z).hom ≫
        unitSourceEval (A := liftGamma.{w} A) (liftGamma.{w} Z) (ULift.up f) (ULift.up p) h' =
      SSet.uliftFunctor.{w, 0}.map (unitSourceEval Z f p h) ≫
        twoPathPullback.uliftMap.{w} (sourceMap (Z.obj (1 : ℕ))) (unitMap Z) := by
  refine twoPathPullback.comp_mk_eq_map_comp_uliftMap (f := sourceMap (Z.obj (1 : ℕ)))
    (g := unitMap Z) (k := (objectsLift.{w} A Z).hom) ?_ ?_ ?_ ?_ ?_
  · exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl
  · exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl
  · exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl
  · exact objectsLift_evalEdge Z (sourceArrow n) (withCell f)
  · exact objectsLift_evalEdge Z (unitArrow n) (withCell p)

variable {Z}

/-- Evaluation at a lifted 1-morphism is a weak equivalence at the lift of a target when the small
evaluation is. -/
theorem isWeakEquivalence_unitSourceEval_liftGamma
    (hw : IsWeakEquivalence (unitSourceEval Z f p h)) :
    IsWeakEquivalence
      (unitSourceEval (A := liftGamma.{w} A) (liftGamma.{w} Z) (ULift.up f) (ULift.up p) h') := by
  refine IsWeakEquivalence.of_comp_left (isWeakEquivalence_of_isIso (objectsLift.{w} A Z).hom) ?_
  refine (congrArg IsWeakEquivalence (objectsLift_unitSourceEval Z f p h h')).mpr ?_
  exact (CobordismGeneral.Localisation.isWeakEquivalence_uliftFunctor_map hw).comp
    (@isWeakEquivalence_of_isIso _ _ _ (twoPathPullback.isIso_uliftMap _ _))

/-- **Evaluation at a 1-morphism that starts at the unit is decided on small targets.** -/
theorem isWeakEquivalence_unitSourceEval_of_small
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1)} (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C)
    (hw : ∀ Z : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1), IsSymmetricMonoidalComplete Z →
      HasDuals Z → IsWeakEquivalence (unitSourceEval Z f p h)) :
    IsWeakEquivalence (unitSourceEval (A := liftGamma.{w} A) C (ULift.up f) (ULift.up p) h') := by
  refine (HasSmallSupport.coherentFrom
    (isSmallDiagram_tensor_cell (isSmallDiagram_liftGamma A) _)).isWeakEquivalence_app
    (hasSmallSupport_unitSourceOf n) (unitSourceEvalOf (A := liftGamma.{w} A) _ _ h') hC
    fun Z hZ hd => ?_
  have hK := hasKanLevels_liftGamma.{w} (hasKanLevels_of_complete hZ)
  exact ⟨KeepsKan.coherentFrom _ _ hK, keepsKan_unitSourceOf n _ hK,
    isWeakEquivalence_unitSourceEval_liftGamma f p h h' (hw Z hZ (hd hD))⟩

end Lift

section Fibre

variable {B C : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1)}

/-- The map of homotopy fibres over unit objects given by a map of targets. -/
def unitFiberMap (i : B ⟶ C) {b : (B.obj (0 : ℕ)).Obj} {e : (C.obj (0 : ℕ)).Obj}
    (h : NUpleSimplicialSpace.objMap (i.app (0 : ℕ)) b = e) :
    unitFiberArrows B b ⟶ unitFiberArrows C e :=
  hoPullback.map ((i.app (1 : ℕ)).app _) (𝟙 _) ((i.app (1 : ℕ)).app _)
    ((sourceOf n).naturality i).symm
    ((SSet.const_comp _ _).trans ((congrArg SSet.const
      (objMap_app_gammaBase_of_eq i h (1 : ℕ))).trans (Category.id_comp _).symm))

/-- The comparison with the homotopy fibre over a unit object is natural in the target. -/
theorem unitFiberMap_comp_ofFiber (i : B ⟶ C) {b : (B.obj (0 : ℕ)).Obj} {e : (C.obj (0 : ℕ)).Obj}
    (h : NUpleSimplicialSpace.objMap (i.app (0 : ℕ)) b = e) :
    unitFiberMap i h ≫ unitSourceArrows.ofFiber C e =
      unitSourceArrows.ofFiber B b ≫ (unitSourceOf n).map i :=
  twoPathPullback.map_comp_ofFibre (b := SSet.const b) (c := SSet.const (gammaBase B b (1 : ℕ)))
    (b' := SSet.const e) (c' := SSet.const (gammaBase C e (1 : ℕ)))
    ((sourceOf n).naturality i).symm ((unitOf (n + 1)).naturality i).symm
    ((SSet.const_comp _ _).trans ((congrArg SSet.const h).trans (Category.id_comp _).symm)) _ _ _

/-- The homotopy fibres over unit objects are Kan complexes for a target with Kan levels. -/
theorem kanComplex_unitFiberArrows (hC : HasKanLevels C) (e : (C.obj (0 : ℕ)).Obj) :
    SSet.KanComplex (unitFiberArrows C e) :=
  have := hC (1 : ℕ) (op (arrowIndex n))
  have : SSet.KanComplex (C.obj (1 : ℕ)).core := hC (1 : ℕ) (op (zeroIndex (n + 1)))
  have : SSet.KanComplex (Δ[0] : SSet.{w}) := kanComplex_stdSimplex_zero
  kanComplex_hoPullback _ _

/-- That the comparison with the fibre over a unit object is a weak equivalence passes along an
isomorphism of targets. -/
theorem isWeakEquivalence_ofFiber_of_iso (i : B ≅ C) {b : (B.obj (0 : ℕ)).Obj}
    {e : (C.obj (0 : ℕ)).Obj} (h : NUpleSimplicialSpace.objMap (i.hom.app (0 : ℕ)) b = e)
    (hw : IsWeakEquivalence (unitSourceArrows.ofFiber B b)) :
    IsWeakEquivalence (unitSourceArrows.ofFiber C e) := by
  have : IsIso (unitFiberMap i.hom h) := @hoPullback.isIso_map _ _ _ _ _ _ _ _ _ _ _ _ _
    ((i.app (1 : ℕ)).app _).isIso_hom inferInstance ((i.app (1 : ℕ)).app _).isIso_hom _ _
  refine IsWeakEquivalence.of_comp_left (isWeakEquivalence_of_isIso (unitFiberMap i.hom h)) ?_
  refine (congrArg IsWeakEquivalence (unitFiberMap_comp_ofFiber i.hom h)).mpr ?_
  exact hw.comp (@isWeakEquivalence_of_isIso _ _ _ ((unitSourceOf n).mapIso i).isIso_hom)

/-- The lifted point is the point. -/
def pointLift : SSet.uliftFunctor.{w, 0}.obj Δ[0] ≅ (Δ[0] : SSet.{w}) :=
  NatIso.ofComponents (fun _ => (Equiv.ulift.trans simplexLift).toIso) fun _ => rfl

/-- The comparison with the fibre over a unit object is a weak equivalence at the lift of a target
when the small one is. -/
theorem isWeakEquivalence_ofFiber_liftGamma {Z : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)}
    {z : (Z.obj (0 : ℕ)).Obj} (hw : IsWeakEquivalence (unitSourceArrows.ofFiber Z z)) :
    IsWeakEquivalence (unitSourceArrows.ofFiber (liftGamma.{w} Z) (ULift.up z)) := by
  let f := sourceMap (Z.obj (1 : ℕ))
  let c : Δ[0] ⟶ (Z.obj (1 : ℕ)).core := SSet.const (gammaBase Z z (1 : ℕ))
  let c' : (Δ[0] : SSet.{w}) ⟶ SSet.uliftFunctor.{w, 0}.obj (Z.obj (1 : ℕ)).core :=
    SSet.const (ULift.up (gammaBase Z z (1 : ℕ)))
  have hf : SSet.uliftFunctor.{w, 0}.map f ≫ 𝟙 _ = 𝟙 _ ≫ SSet.uliftFunctor.{w, 0}.map f :=
    (Category.comp_id _).trans (Category.id_comp _).symm
  have hc : SSet.uliftFunctor.{w, 0}.map c ≫ 𝟙 _ = pointLift.{w}.hom ≫ c' :=
    SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl
  have := isIso_hoPullbackUlift.{w} f c
  have := hoPullback.isIso_map (𝟙 _) pointLift.{w}.hom (𝟙 _) hf hc
  refine IsWeakEquivalence.of_comp_left (isWeakEquivalence_of_isIso
    (hoPullbackUlift.{w} f c ≫ hoPullback.map (𝟙 _) pointLift.{w}.hom (𝟙 _) hf hc)) ?_
  refine (congrArg IsWeakEquivalence (twoPathPullback.comp_ofFibre_eq_map_comp_uliftMap (f := f)
    (g := unitMap Z) (b := SSet.const z) (b' := SSet.const (ULift.up z)) hf
    (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl) hc
    ((SSet.const_comp _ _).trans (Category.comp_id _).symm) _)).mpr ?_
  exact (CobordismGeneral.Localisation.isWeakEquivalence_uliftFunctor_map hw).comp
    (@isWeakEquivalence_of_isIso _ _ _ (twoPathPullback.isIso_uliftMap _ _))

/-- An object over `⟨0⟩` lies in every subdiagram above some small one. -/
theorem exists_small_objMap_eq (e : (C.obj (0 : ℕ)).Obj) :
    ∃ T : SubDiagram (Functor.uncurry.obj C), T.IsSmall ∧ ∀ Y, T ≤ Y →
      ∃ b : NUpleSimplicialSpace.Obj (Y.curried.obj (0 : ℕ)),
        NUpleSimplicialSpace.objMap (Y.curriedIncl.app (0 : ℕ)) b = e := by
  obtain ⟨T, hT, he⟩ := exists_small_subDiagram_mem (X := Functor.uncurry.obj C)
    (fun _ : Unit => ((((0 : ℕ), op (zeroIndex (n + 1))) :
      SegalGamma × (Fin (n + 1) → SimplexCategory)ᵒᵖ), op ⦋0⦌)) fun _ => e
  exact ⟨T, hT, fun Y hY => ⟨⟨e, hY _ (he ())⟩, rfl⟩⟩

/-- A map from a small simplicial set to the fibre over a unit object comes from every subdiagram
with that unit object above some small one. -/
theorem exists_unitFiber_support (e : (C.obj (0 : ℕ)).Obj) {K : SSet.{w}}
    (hK : ∀ m, Small.{0} (K.obj m)) (s : K ⟶ unitFiberArrows C e) :
    ∃ T : SubDiagram (Functor.uncurry.obj C), T.IsSmall ∧ ∀ Y, T ≤ Y →
      ∀ (b : NUpleSimplicialSpace.Obj (Y.curried.obj (0 : ℕ)))
        (h : NUpleSimplicialSpace.objMap (Y.curriedIncl.app (0 : ℕ)) b = e),
        ∃ s' : K ⟶ unitFiberArrows Y.curried b, s' ≫ unitFiberMap Y.curriedIncl h = s := by
  have hz := HasSmallSupport.levelOf.{w} (1 : ℕ) (op (zeroIndex (n + 1)))
  obtain ⟨T₁, hT₁, h₁⟩ := (HasSmallSupport.levelOf.{w} (1 : ℕ) (op (arrowIndex n))).exists_support
    C K hK (s ≫ hoPullback.fst _ _)
  obtain ⟨T₂, hT₂, h₂⟩ := hz.exists_path_support hK (s ≫ hoPullback.path _ _)
  refine ⟨T₁ ⊔ T₂, hT₁.sup hT₂, fun Y hY b h => ?_⟩
  obtain ⟨a, ha⟩ := h₁ Y (le_sup_left.trans hY)
  obtain ⟨p, hp⟩ := h₂ Y (le_sup_right.trans hY)
  exact exists_comp_hoPullback_map (hz.mono C Y) _ _ s ha (Category.comp_id _) hp

/-- **The comparison with the fibre over a unit object is decided on small targets.** -/
theorem isWeakEquivalence_ofFiber_of_small (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C)
    (hw : ∀ Z : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1), IsSymmetricMonoidalComplete Z →
      HasDuals Z → ∀ z, IsWeakEquivalence (unitSourceArrows.ofFiber Z z))
    (e : (C.obj (0 : ℕ)).Obj) : IsWeakEquivalence (unitSourceArrows.ofFiber C e) := by
  have hK := hasKanLevels_of_complete hC
  have := kanComplex_unitFiberArrows hK e
  have : SSet.KanComplex ((unitSourceOf n).obj C) := keepsKan_unitSourceOf n C hK
  obtain ⟨T₀, hT₀, he⟩ := exists_small_objMap_eq e
  refine isWeakEquivalence_of_subDiagrams (X := Functor.uncurry.obj C)
    (B := (unitSourceOf n).obj C) (unitSourceArrows.ofFiber C e)
    (fun Y => ∃ b : NUpleSimplicialSpace.Obj (Y.curried.obj (0 : ℕ)),
      NUpleSimplicialSpace.objMap (Y.curriedIncl.app (0 : ℕ)) b = e)
    (fun Y hY => unitFiberArrows Y.curried hY.choose) (fun Y _ => (unitSourceOf n).obj Y.curried)
    (fun Y hY => unitSourceArrows.ofFiber Y.curried hY.choose)
    (fun Y hY => unitFiberMap Y.curriedIncl hY.choose_spec)
    (fun Y _ => (unitSourceOf n).map Y.curriedIncl)
    (fun Y hY => ?_) (fun Y _ m => ?_) (fun K hK s => ?_) (fun K hK s => ?_) fun T hT => ?_
  · exact unitFiberMap_comp_ofFiber Y.curriedIncl hY.choose_spec
  · have := (hasSmallSupport_unitSourceOf n).mono C Y
    exact (CategoryTheory.mono_iff_injective _).1
      (inferInstance : Mono (((unitSourceOf n).map Y.curriedIncl).app m))
  · obtain ⟨T, hT, hY⟩ := exists_unitFiber_support e hK s
    exact ⟨T, hT, fun Y h hle => hY Y hle _ h.choose_spec⟩
  · obtain ⟨T, hT, hY⟩ := (hasSmallSupport_unitSourceOf n).exists_support C K hK s
    exact ⟨T, hT, fun Y _ hle => hY Y hle⟩
  · obtain ⟨Y, Z, i, hle, hKY, hZ, hd⟩ := exists_small_piece hC (T₀ ⊔ T) (hT₀.sup hT)
    refine ⟨Y, he Y (le_sup_left.trans hle), le_sup_right.trans hle,
      kanComplex_unitFiberArrows hKY _, keepsKan_unitSourceOf n _ hKY, ?_⟩
    generalize (he Y (le_sup_left.trans hle)).choose = b
    refine isWeakEquivalence_ofFiber_of_iso i
      (b := ULift.up (ULift.down (NUpleSimplicialSpace.objMap (i.inv.app (0 : ℕ)) b))) ?_
      (isWeakEquivalence_ofFiber_liftGamma (hw Z hZ (hd hD) _))
    exact congrArg (fun t => NUpleSimplicialSpace.objMap (t.app (0 : ℕ)) b) i.inv_hom_id

end Fibre

/-- **That theories are classified by their value at a 1-morphism that starts at the unit is decided
on small targets.** -/
theorem unitSource_classification_of_small {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)}
    (f : ((A.obj (1 : ℕ)).obj (op (arrowIndex n))) _⦋0⦌) (p : (A.obj (0 : ℕ)).Obj)
    (h : (sourceMap (A.obj (1 : ℕ))).app _ f = (unitMap A).app _ p)
    (h' : (sourceMap ((liftGamma.{w} A).obj (1 : ℕ))).app _ (ULift.up f) =
      (unitMap (liftGamma.{w} A)).app _ (ULift.up p))
    (hw : ∀ Z : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1), IsSymmetricMonoidalComplete Z →
      HasDuals Z → IsEssentiallyConstant (symmMonoidalFun A Z) ∧
        IsWeakEquivalence (unitSourceEval Z f p h) ∧
          ∀ e, IsWeakEquivalence (unitSourceArrows.ofFiber Z e))
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1)} (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C) :
    IsEssentiallyConstant (symmMonoidalFun (liftGamma.{w} A) C) ∧
      IsWeakEquivalence (unitSourceEval (A := liftGamma.{w} A) C (ULift.up f) (ULift.up p) h') ∧
        ∀ e, IsWeakEquivalence (unitSourceArrows.ofFiber C e) :=
  ⟨isEssentiallyConstant_symmMonoidalFun_of_small hC fun Z hZ hd => (hw Z hZ (hd hD)).1,
    isWeakEquivalence_unitSourceEval_of_small f p h h' hC hD fun Z hZ hd => (hw Z hZ hd).2.1,
    isWeakEquivalence_ofFiber_of_small hC hD fun Z hZ hd => (hw Z hZ hd).2.2⟩

end StandardForms.AnySize
