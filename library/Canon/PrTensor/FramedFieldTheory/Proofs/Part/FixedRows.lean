/-
The part of a labelled simplicial space with constant labels.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.HoPoint
import Canon.Lemmas.CobordismProgram.SequentialWeakEquivalence
import Canon.Lemmas.HigherCat.HoPullbackSegal
import Canon.Lemmas.HigherCat.SegalSpaceInvariance
import Canon.Lemmas.HigherCat.Suspension
import Canon.Lemmas.HigherCat.VertexPowerSegal
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.FibreComparison

/-!
# Fixing the labels of vertices

Let the simplices of a Segal space be labelled at their vertices by simplices of a space `Q`, by
fibrations, the labels of the objects being an equivalence. The part with constant labels is a
Segal space whose objects are equivalent to the vertices of `Q` and whose inclusion is bijective
on points and on morphisms of homotopy categories.

## Main definitions and results

* `BraidedDualizability.FramedPart.fixedRows`, `fixedι`, `fixedLabels`
* `isSegalSpace_fixedRows`, `isWeakEquivalence_fixedObjects`
* `bijective_obj_fixedι`, `bijective_map_fixedι`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat Limits MonoidalCategory
  CartesianMonoidalCategory HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace BraidedDualizability.FramedPart

variable {Z : SimplicialObject SSet.{u}} {Q : SSet.{u}} (d : Z ⟶ vertexPower.flip.obj Q)

/-- The vertices of a space, as a discrete space mapped to it. -/
abbrev pointsInclusion (Q : SSet.{u}) : discrete.obj (Q _⦋0⦌) ⟶ Q :=
  discreteVertexMap id

/-- The powers of the vertices, mapped to the powers. -/
abbrev pointsPower (Q : SSet.{u}) :
    vertexPower.flip.obj (discrete.obj (Q _⦋0⦌)) ⟶ vertexPower.flip.obj Q :=
  vertexPower.flip.map (pointsInclusion Q)

/-- The part with constant labels. -/
def fixedRows : SimplicialObject SSet.{u} :=
  pullback d (pointsPower Q)

/-- Its inclusion. -/
def fixedι : fixedRows d ⟶ Z :=
  pullback.fst _ _

/-- Its labels. -/
def fixedLabels : fixedRows d ⟶ vertexPower.flip.obj (discrete.obj (Q _⦋0⦌)) :=
  pullback.snd _ _

/-- The labels of the part are the labels. -/
theorem fixedι_comp : fixedι d ≫ d = fixedLabels d ≫ pointsPower Q :=
  pullback.condition

/-- Each level is the pullback. -/
theorem isPullback_fixedRows (a : SimplexCategoryᵒᵖ) :
    IsPullback ((fixedι d).app a) ((fixedLabels d).app a) (d.app a) ((pointsPower Q).app a) :=
  (IsPullback.of_hasPullback d (pointsPower Q)).map ((evaluation _ _).obj a)

/-- The label of an object. -/
abbrev objectLabel : Z _⦋0⦌ ⟶ Q :=
  d.app (op ⦋0⦌) ≫ vertexPower.π (op ⦋0⦌) Q 0

/-- The fixed label of an object. -/
abbrev fixedObjects : (fixedRows d) _⦋0⦌ ⟶ discrete.obj (Q _⦋0⦌) :=
  (fixedLabels d).app (op ⦋0⦌) ≫ vertexPower.π (op ⦋0⦌) _ 0

variable [SSet.KanComplex Q] [hd : ∀ a, Fibration (d.app a)]

omit [SSet.KanComplex Q] in
/-- The levels are spaces. -/
theorem kanComplex_fixedRows (a : SimplexCategoryᵒᵖ) : SSet.KanComplex ((fixedRows d).obj a) := by
  have := discrete_kanComplex (Q _⦋0⦌)
  have : SSet.KanComplex ((vertexPower.flip.obj (discrete.obj (Q _⦋0⦌))).obj a) :=
    kanComplex_vertexPower a _
  have : Fibration ((fixedLabels d).app a) := fibration_of_isPullback (isPullback_fixedRows d a)
  exact CobordismProgram.kanComplex_of_fibration ((fixedLabels d).app a)

/-- The part of a Segal space is a Segal space. -/
theorem isSegalSpace_fixedRows (hZ : IsSegalSpace Z) : IsSegalSpace (fixedRows d) := by
  have := discrete_kanComplex (Q _⦋0⦌)
  let L := hoPullbackFunctor.lift (fixedι_comp d)
  have hL : ∀ m : ℕ, IsWeakEquivalence (L.app (op ⦋m⦌)) := fun m =>
    isWeakEquivalence_hoPullback_lift_of_fibration_fst (isPullback_fixedRows d (op ⦋m⦌))
  have hH : IsSegalSpace (hoPullbackFunctor d (pointsPower Q)) :=
    isSegalSpace_hoPullbackFunctor _ _ hZ (isSegalSpace_vertexPower_flip_obj Q)
      (isSegalSpace_vertexPower_flip_obj _)
  exact (isSegalSpace_iff_of_isWeakEquivalence L hL (fun m => kanComplex_fixedRows d _) hH.1).2 hH

variable {d}

/-- The objects of the part are equivalent to the vertices of `Q`. -/
theorem isWeakEquivalence_fixedObjects (hZ : IsSegalSpace Z)
    (hν : IsWeakEquivalence (objectLabel d)) : IsWeakEquivalence (fixedObjects d) := by
  have := discrete_kanComplex (Q _⦋0⦌)
  have := hZ.1 0
  have := isIso_vertexPower_π_zero Q
  have := isIso_vertexPower_π_zero (discrete.obj (Q _⦋0⦌))
  have : SSet.KanComplex ((vertexPower.flip.obj Q).obj (op ⦋0⦌)) := kanComplex_vertexPower _ _
  have : SSet.KanComplex ((vertexPower.flip.obj (discrete.obj (Q _⦋0⦌))).obj (op ⦋0⦌)) :=
    kanComplex_vertexPower _ _
  have h₀ : IsWeakEquivalence (d.app (op ⦋0⦌)) :=
    IsWeakEquivalence.of_comp_right (isWeakEquivalence_of_isIso (vertexPower.π (op ⦋0⦌) Q 0)) hν
  have h := (isWeakEquivalence_hoPullback_lift_of_fibration_fst
    (isPullback_fixedRows d (op ⦋0⦌))).comp
      (isWeakEquivalence_hoPullback_snd_of_isWeakEquivalence h₀ ((pointsPower Q).app (op ⦋0⦌)))
  rw [hoPullback.lift_snd] at h
  exact h.comp (isWeakEquivalence_of_isIso _)

omit [SSet.KanComplex Q] hd in
/-- The labels of vertices are constant at a point. -/
theorem app_fixedι_injective (a : SimplexCategoryᵒᵖ) :
    Function.Injective (((fixedι d).app a).app (op ⦋0⦌)) := by
  intro x y e
  have sq := (isPullback_fixedRows d a).map ((evaluation _ _).obj (op ⦋0⦌))
  refine Types.ext_of_isPullback sq e ?_
  have h := congrArg (fun φ => φ.app (op ⦋0⦌)) (isPullback_fixedRows d a).w
  have h' := (ConcreteCategory.congr_hom h x).symm.trans
    ((congrArg ((d.app a).app (op ⦋0⦌)) e).trans (ConcreteCategory.congr_hom h y))
  funext v
  exact ((discreteVertexMap_app_zero id _).symm.trans (congrFun h' v)).trans
    (discreteVertexMap_app_zero id _)

omit [SSet.KanComplex Q] hd in
/-- Every point of a level lies in the part. -/
theorem app_fixedι_surjective (a : SimplexCategoryᵒᵖ) :
    Function.Surjective (((fixedι d).app a).app (op ⦋0⦌)) := by
  intro z
  have sq := (isPullback_fixedRows d a).map ((evaluation _ _).obj (op ⦋0⦌))
  obtain ⟨w, hw, -⟩ := Types.exists_of_isPullback sq z ((d.app a).app (op ⦋0⦌) z)
    (funext fun v => (discreteVertexMap_app_zero id _).symm)
  exact ⟨w, hw⟩

/-- The pairing of a power by the vertices of the interval. -/
def pairIso (A : SSet.{u}) : (vertexPower.obj (op ⦋1⦌)).obj A ≅ A ⊗ A where
  hom := lift (vertexPower.π (op ⦋1⦌) A (0 : Fin 2)) (vertexPower.π (op ⦋1⦌) A (1 : Fin 2))
  inv := vertexPower.lift (op ⦋1⦌) (![fst A A, snd A A] : Fin 2 → (A ⊗ A ⟶ A))
  hom_inv_id := vertexPower.hom_ext fun v => by
    rw [Category.assoc, vertexPower.lift_π, Category.id_comp]
    revert v
    exact Fin.forall_fin_two.2 ⟨lift_fst _ _, lift_snd _ _⟩
  inv_hom_id := by
    rw [comp_lift, vertexPower.lift_π, vertexPower.lift_π]
    exact lift_fst_snd

omit [SSet.KanComplex Q] hd in
/-- The labels of an edge are those of its ends. -/
theorem app_one_pairIso {S : SSet.{u}} {W : SimplicialObject SSet.{u}}
    (ℓ : W ⟶ vertexPower.flip.obj S) :
    ℓ.app (op ⦋1⦌) ≫ (pairIso S).hom =
      endLabels (ℓ.app (op ⦋0⦌) ≫ vertexPower.π (op ⦋0⦌) S 0) := by
  have key : ∀ v : Fin 2, ℓ.app (op ⦋1⦌) ≫ vertexPower.π (op ⦋1⦌) S v =
      W.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op ≫ ℓ.app (op ⦋0⦌) ≫
        vertexPower.π (op ⦋0⦌) S 0 := fun v => by
    rw [← Category.assoc, ℓ.naturality, Category.assoc, vertexPower.flip_obj_map_π]
    rfl
  refine (comp_lift _ _ _).trans ?_
  exact congrArg₂ lift (key 0) (key 1)

/-- **The inclusion of the part is bijective on components of arrows.** -/
theorem bijective_mapπ₀_fixedι (hZ : IsSegalSpace Z) (hν : IsWeakEquivalence (objectLabel d))
    (x y : ((fixedRows d) _⦋0⦌) _⦋0⦌) :
    Function.Bijective (SSet.mapπ₀ (mapSpace.map (fixedι d) x y)) := by
  have := discrete_kanComplex (Q _⦋0⦌)
  have sq : IsPullback ((fixedι d).app (op ⦋1⦌)) (endLabels (fixedObjects d))
      (endLabels (objectLabel d)) (pointsInclusion Q ⊗ₘ pointsInclusion Q) := by
    refine (isPullback_fixedRows d (op ⦋1⦌)).of_iso (Iso.refl _) (Iso.refl _) (pairIso _)
      (pairIso Q) (by simp) ?_ ?_ ?_
    · exact (app_one_pairIso (fixedLabels d)).trans (Category.id_comp _).symm
    · exact (app_one_pairIso d).trans (Category.id_comp _).symm
    · exact (comp_lift _ _ _).trans (Eq.trans (congrArg₂ lift (vertexPower.map_π _ _)
        (vertexPower.map_π _ _)) (lift_map _ _ _ _).symm)
  have : Fibration (endLabels (objectLabel d)) := by
    rw [← app_one_pairIso d]
    infer_instance
  refine bijective_mapπ₀_mapSpace_of_isPullback (isSegalSpace_fixedRows d hZ) hZ (fixedι d)
    (isWeakEquivalence_fixedObjects hZ hν) hν ?_ sq x y
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ vertexPower.π (op ⦋0⦌) Q 0)
    (isPullback_fixedRows d (op ⦋0⦌)).w).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (vertexPower.map_π _ _)).trans (Category.assoc _ _ _).symm)))

omit [SSet.KanComplex Q] hd in
/-- The functor of the inclusion of the part is bijective on objects. -/
theorem bijective_obj_fixedι {hW : IsSegalSpace (fixedRows d)} {hZ : IsSegalSpace Z} :
    Function.Bijective (HoPoint.map (hZ := hW) (hZ' := hZ) (fixedι d)).obj :=
  ⟨fun p q e => by
    obtain ⟨x⟩ := p
    obtain ⟨y⟩ := q
    exact congrArg HoPoint.mk (app_fixedι_injective _ (congrArg HoPoint.point e)),
    fun ⟨z⟩ => let ⟨w, hw⟩ := app_fixedι_surjective (d := d) (op ⦋0⦌) z
      ⟨⟨w⟩, congrArg HoPoint.mk hw⟩⟩

/-- **The functor of the inclusion of the part is bijective on morphisms.** -/
theorem bijective_map_fixedι {hW : IsSegalSpace (fixedRows d)} {hZ : IsSegalSpace Z}
    (hν : IsWeakEquivalence (objectLabel d)) (p q : HoPoint hW) :
    Function.Bijective fun c : p ⟶ q => (HoPoint.map (hZ' := hZ) (fixedι d)).map c :=
  bijective_mapπ₀_fixedι hZ hν p.point q.point

end BraidedDualizability.FramedPart

end
