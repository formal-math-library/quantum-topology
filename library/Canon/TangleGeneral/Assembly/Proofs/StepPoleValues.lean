import Canon.TangleGeneral.Assembly.Proofs.StepPoleConfigurations
import Canon.TangleGeneral.Assembly.Proofs.StepRegularInputs
import Canon.TangleGeneral.Values.Proofs.BaseStep.CapValues
import Canon.TangleGeneral.Values.Proofs.Hemispheres.BandStrict

/-!
# Values of configurations at a pole

Theories on the slice at a vertex, as configurations over it, are compared in the truncation with
the configurations of their transposes.  So their value at a point of the band over the vertex is
the value at the point of the slice of the transposed theory.

## Main definitions

* `TangleGeneral.poleTheories q π t C x`: theories on the slice, in the truncation.
* `TangleGeneral.Descent.pointFibre`: values at a point, as the fibre over a simplex of its planes.

## Main results

* `TangleGeneral.poleConfigurations_bandCompare`: their comparison with the band in the truncation.
* `TangleGeneral.poleConfigurations_bandValue`: **their values at a point of the band.**
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open HigherBord HigherTangle HigherCat TangleGeneral.Labels
open TangleGeneral.Slices (forgetTime)
open TangleGeneral.Values (strictBased)
open TangleGeneral.Local (Diagram prism singMap)
open TangleGeneral.Glued
open TangleGeneral.Descent (singularSpace singPlanes pointVertex)
open Canon (mapSpace)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral

namespace Descent

variable {r e n : ℕ} {Z : Diagram (e + n)} (c : HigherBord.IntN (e + n) ⟶ Z) {X : Type}
  [TopologicalSpace X] (π : C(X, Planes r e n))

/-- The values of theories at a point of the space are those of their restrictions to it. -/
theorem vertex_readingValue (w : C(PUnit, X)) :
    lift (SSet.const ((TopCat.toSSet.map (TopCat.ofHom w)).app _ pointVertex)) (𝟙 _) ≫
        readingValue c π =
      restrictTheories c w (π := π.comp w) (fun _ ↦ rfl) ≫ pointValue c (π.comp w) ≫
        valueMap c w (π := π.comp w) fun _ ↦ rfl := by
  have h := congrArg (fun g ↦ lift (SSet.const pointVertex) (𝟙 (theories c π)) ≫
    MonoidalClosed.uncurry g) (reading_naturality c w (π := π.comp w) fun _ ↦ rfl)
  simp only [reading, pullback.lift_fst_assoc] at h
  rw [← MonoidalClosed.curry_natural_right, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_pre_app,
    MonoidalClosed.uncurry_curry] at h
  refine Eq.trans ?_ (h.symm.trans ?_)
  · rw [← Category.assoc (lift _ _)]
    refine congrArg (· ≫ readingValue c π) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · simp only [Category.assoc, lift_fst, whiskerRight_fst, lift_fst_assoc, SSet.const_comp]
    · simp only [Category.assoc, lift_snd, whiskerRight_snd]
  · simp only [pointValue, ← Category.assoc]
    refine congrArg (· ≫ valueMap c w _) (congrArg (· ≫ readingValue c _)
      (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_))
    all_goals simp

variable {E : SSet.{0}} (k : E ⟶ planeSimplices r e n) (a : E _⦋0⦌) {π₀ : C(PUnit, Planes r e n)}
  (hk : k.app _ a = (singPlanes π₀).app _ pointVertex)

/-- **The values at a point, as the fibre over a simplex with its planes.** -/
def pointFibre : valueSpace c π₀ ⟶
    pullback (pullback.snd (proj r c) k) (SSet.const (X := Δ[0]) a) :=
  pullback.map _ _ _ _ (𝟙 _)
      (isTerminalSingularPoint.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀).hom (𝟙 _)
      (by simp)
      (by
        rw [Category.comp_id, SSet.const_comp, hk, ← SSet.const_comp, ← Category.assoc]
        refine (Category.id_comp (singPlanes π₀)).symm.trans (congrArg (· ≫ singPlanes π₀) ?_)
        exact isTerminalSingularPoint.hom_ext _ _) ≫
    (pullbackLeftPullbackSndIso (proj r c) k (SSet.const (X := Δ[0]) a)).inv

/-- It is an isomorphism. -/
instance isIso_pointFibre : IsIso (pointFibre c k a hk) := by
  unfold pointFibre
  infer_instance

/-- It keeps the theories. -/
theorem pointFibre_fst :
    pointFibre c k a hk ≫ pullback.fst _ _ ≫ pullback.fst _ _ = pullback.fst _ _ := by
  simp [pointFibre, pullback.map, pullback.lift_fst]

end Descent

section Band

variable {r e n : ℕ} {T E : SSet.{0}} {P B : Type} [TopologicalSpace P] [TopologicalSpace B]
  (q : T ⟶ singularSpace P) (π : C(P × B, Descent.Planes r e n)) {X : Type} [TopologicalSpace X]
  (πX : C(X, Descent.Planes r e n)) (b : C(P × B, X)) (hb : ∀ z, πX (b z) = π z)
  {Z : Diagram (e + n)} (c : HigherBord.IntN (e + n) ⟶ Z)
  (u : E ⟶ singularSpace B ⊗ T) {p : E ⟶ T} (hp : p = u ≫ snd (singularSpace B) T)
  {ψ : E ⟶ singularSpace X} (hψ : ψ = u ≫ bandSimplices q b)

include hb hp hψ in
/-- The simplices of planes at a point of the band over its parameter. -/
theorem band_point_planes (a : E _⦋0⦌) (w : C(PUnit, B))
    (hw : (TopCat.toSSet.map (TopCat.ofHom w)).app _ pointVertex = (u.app _ a).1) :
    (ψ ≫ singPlanes πX).app _ a =
      (singPlanes ((slicePlanes q π (p.app _ a)).comp w)).app _
        pointVertex := by
  have ht : vertexSimplex (p.app _ a) (op ⦋0⦌) = p.app (op ⦋0⦌) a := by
    rw [vertexSimplex, Subsingleton.elim ((op ⦋0⦌).unop.const ⦋0⦌ 0) (𝟙 _)]
    exact T.map_id_apply _ _
  have hu : u.app _ a = ((TopCat.toSSet.map (TopCat.ofHom w)).app _ pointVertex,
      vertexSimplex (p.app _ a) (op ⦋0⦌)) := by
    rw [ht, hw]
    refine Prod.ext rfl ?_
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hp (op ⦋0⦌)) a).symm
  have h := bandPlaneSimplices_vertex q π πX b hb (p.app _ a) (op ⦋0⦌)
    ((TopCat.toSSet.map (TopCat.ofHom w)).app _ pointVertex)
  rw [← hu] at h
  subst hψ
  exact h.trans rfl

/-- **Configurations of theories on a slice, read at a point of it,** are the values of the
theories at the point. -/
theorem sliceToBand_bandHom (a : E _⦋0⦌) (w : C(PUnit, B))
    (hw : (TopCat.toSSet.map (TopCat.ofHom w)).app _ pointVertex = (u.app _ a).1)
    {A : SSet.{0}} (g : A ⟶ Descent.theories c (slicePlanes q π (p.app _ a)))
    (l : A ⟶ overBand c (baseOver (bandBase q π)) p)
    (h₁ : l ≫ pullback.fst _ _ = g ≫ sliceToBand q π c (p.app _ a))
    (h₂ : l ≫ pullback.snd _ _ = SSet.const a) :
    l ≫ bandHom c (baseOver (bandBase q π)) p (ψ ≫ singPlanes πX)
        (bandMembersAlong q π πX b hb u hp hψ)
        (membersBase_bandMembersAlong q π πX b hb u hp hψ) =
      g ≫ Descent.restrictTheories c w (π := (slicePlanes q π (p.app _ a)).comp w) (fun _ ↦ rfl) ≫
        Descent.pointValue c _ ≫ pullback.fst _ _ := by
  subst hp hψ
  let t := (u ≫ snd (singularSpace B) T).app _ a
  let σ := (TopCat.toSSet.map (TopCat.ofHom w)).app _ pointVertex
  let sq := (IsPullback.of_hasPullback (configurationsLabel c (baseOver (bandBase q π)))
    (snd (singularSpace B) T)).flip
  have e₁ : slicePoint sq ≫ pullback.snd _ _ =
      singularSpace B ◁ configurationsLabel c (baseOver (bandBase q π)) := sq.lift_fst _ _ _
  have e₂ : slicePoint sq ≫ pullback.fst _ _ = snd (singularSpace B) (bandFibre q π c) :=
    sq.lift_snd _ _ _
  have hl : l ≫ overBandAlong q π c u =
      g ≫ lift (SSet.const σ) (𝟙 _) ≫ singularSpace B ◁ sliceToBand q π c t ≫ slicePoint sq := by
    refine sq.hom_ext ?_ ?_
    · simp only [Category.assoc, overBandAlong, pullback.map, pullback.lift_snd]
      erw [e₁]
      rw [reassoc_of% h₂, SSet.const_comp]
      refine Eq.trans ?_ (congrArg (g ≫ lift (SSet.const σ) (𝟙 _) ≫ ·)
        ((MonoidalCategory.whiskerLeft_comp _ _ _).symm.trans
          (congrArg (singularSpace B ◁ ·) (sliceToBand_label q π c t))).symm)
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [Category.assoc, whiskerLeft_fst, SSet.comp_const, SSet.const_comp]
        exact congrArg SSet.const hw.symm
      · simp only [Category.assoc, whiskerLeft_snd, SSet.comp_const, SSet.const_comp]
        rfl
    · simp only [Category.assoc, overBandAlong, pullback.map, pullback.lift_fst,
        Category.comp_id]
      erw [e₂]
      rw [h₁]
      exact congrArg (g ≫ ·) ((Category.id_comp _).symm.trans
        ((congrArg (· ≫ sliceToBand q π c t) (lift_snd _ _).symm).trans
          ((Category.assoc _ _ _).trans
          (congrArg (lift _ _ ≫ ·) (whiskerLeft_snd _ _).symm))))
  rw [bandHom_along, ← Category.assoc, hl]
  simp only [Category.assoc]
  rw [sliceConfigurations_read]
  have h := congrArg (· ≫ pullback.fst _ _) (Descent.vertex_readingValue c (slicePlanes q π t) w)
  simp only [Category.assoc, Descent.valueMap, pullback.map, pullback.lift_fst, Category.comp_id,
    Descent.readingValue] at h
  exact congrArg (g ≫ ·) h

variable {Conf : SSet.{0}} {label : Conf ⟶ T}
  (g : Conf ⟶ configurationsOver c (baseOver (bandBase q π)))
  (hg : g ≫ configurationsLabel c (baseOver (bandBase q π)) = label)

/-- Configurations over the parameter of a point of the band which compare with theories on the
slice have as their values at the point those of the theories. -/
theorem toBandValues_fibre (a : E _⦋0⦌) (w : C(PUnit, B))
    (hw : (TopCat.toSSet.map (TopCat.ofHom w)).app _ pointVertex = (u.app _ a).1)
    {A : SSet.{0}} (θ : A ⟶ Descent.theories c (slicePlanes q π (p.app _ a)))
    (f : A ⟶ pullback label (SSet.const (X := Δ[0]) (p.app _ a)))
    (hf : f ≫ pullback.fst _ _ ≫ g = θ ≫ sliceToBand q π c (p.app _ a))
    (v : pullback label (SSet.const (X := Δ[0]) (p.app (op ⦋0⦌) a)) ⟶
      pullback (pullback.snd (Descent.proj r c) (ψ ≫ singPlanes πX)) (SSet.const (X := Δ[0]) a))
    (hv : Values.bandFibre (pullback.condition (f := label) (g := p)).symm a ≫ v =
      pullback.map _ _ _ _
        (toBandValues c (baseOver (bandBase q π)) p (ψ ≫ singPlanes πX)
          (bandMembersAlong q π πX b hb u hp hψ)
          (membersBase_bandMembersAlong q π πX b hb u hp hψ) g hg)
        (𝟙 _) (𝟙 _) ((Category.comp_id _).trans (toBandValues_snd _ _ _ _ _ _ _ _).symm)
        (by simp)) :
    f ≫ v = θ ≫ Descent.restrictTheories c w
          (π := (slicePlanes q π (p.app _ a)).comp w) (fun _ ↦ rfl) ≫
        Descent.pointValue c _ ≫
          Descent.pointFibre c _ a (band_point_planes q π πX b hb u hp hψ a w hw) := by
  let l : A ⟶ pullback label p := pullback.lift (f ≫ pullback.fst _ _) (SSet.const a) (by
    rw [Category.assoc, pullback.condition, SSet.const_comp, ← Category.assoc, SSet.comp_const])
  let l' : A ⟶ pullback (pullback.snd label p) (SSet.const (X := Δ[0]) a) :=
    pullback.lift l (SSet.stdSimplex.isTerminalObj₀.from _)
      ((pullback.lift_snd _ _ _).trans (SSet.comp_const _ _).symm)
  have hl : l' ≫ Values.bandFibre (pullback.condition (f := label) (g := p)).symm a = f := by
    refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    simp only [Category.assoc, pullback.lift_fst, l', pullback.lift_fst_assoc, l]
  rw [← hl, Category.assoc, hv]
  refine pullback.hom_ext (pullback.hom_ext ?_ ?_) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  swap
  · simp only [Category.assoc, pullback.condition, SSet.comp_const]
  simp only [Category.assoc, Descent.pointFibre_fst, pullback.lift_fst_assoc, l', l, toBandValues,
    bandValue, pullback.lift_fst]
  rw [← Category.assoc]
  refine sliceToBand_bandHom q π πX b hb c u hp hψ a w hw θ _ ?_ ?_
  · rw [toOverBand, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc]
    exact hf
  · rw [toOverBand, Category.assoc, pullback.lift_snd, Category.comp_id, pullback.lift_snd]

end Band

variable {k n : ℕ} {T : SSet.{0}} {P B : Type} [TopologicalSpace P] [TopologicalSpace B]
  (q : T ⟶ ContinuousMap.yonedaPresheaf extSimplexTop P) (π : C(P × B, Descent.Planes 0 k n))
  (t : T _⦋0⦌) (C : NUpleSimplicialSpace.{0} (k + (n + 1))) (x : C.Obj)

/-- **Theories on the slice at a vertex, in the truncation.** -/
def poleTheories :
    strictBased (Functor.whiskerLeft (forgetTime k n)
        (emptyLabelled (pathStart (extSlicePlanes q π t))))
      (Canon.InjectiveReplacement.obj C) (imageObj (Canon.InjectiveReplacement.unit C) x) ⟶
      Descent.theories (truncatedBase (e := k) (n := n) C x)
        (slicePlanes (q ≫ extSing.toSing P) π t) :=
  Values.strictTranspose (emptyLabelled (pathStart (extSlicePlanes q π t)))
    (Canon.InjectiveReplacement.obj C) (imageObj (Canon.InjectiveReplacement.unit C) x)

/-- They are all the theories there. -/
instance isIso_poleTheories : IsIso (poleTheories q π t C x) :=
  Values.isIso_strictTranspose (emptyLabelled (pathStart (extSlicePlanes q π t)))
    (Canon.InjectiveReplacement.obj C) (imageObj (Canon.InjectiveReplacement.unit C) x)

/-- **Compared in the truncation, theories on the slice are the configurations of their
transposes.** -/
theorem poleConfigurations_bandCompare :
    poleConfigurations q π t C x ≫ pullback.fst _ _ ≫ bandCompare q π C x =
      poleTheories q π t C x ≫
        sliceToBand (q ≫ extSing.toSing P) π (truncatedBase (e := k) (n := n) C x) t := by
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  have h₁ : (poleConfigurations q π t C x ≫ pullback.fst _ _ ≫ bandCompare q π C x) ≫
      bandFibreι (q ≫ extSing.toSing P) π _ =
      (poleConfigurations q π t C x ≫ pullback.fst _ _ ≫ timedFibreι q π C x) ≫
        singOverTranspose (readAdjunction k n) (bandMember q π) _ := by
    simp only [Category.assoc]
    exact congrArg (poleConfigurations q π t C x ≫ pullback.fst _ _ ≫ ·) (pullback.lift_fst _ _ _)
  refine h₁.trans ?_
  rw [poleConfigurations_incl]
  have h₂ : poleTheories q π t C x ≫ Descent.theoriesι (truncatedBase (e := k) (n := n) C x)
      (slicePlanes (q ≫ extSing.toSing P) π t) = pullback.fst _ _ ≫
        (mapSpace.adjointIso (readAdjunction k n)
          (Labelled (pathStart (extSlicePlanes q π t))) (Canon.InjectiveReplacement.obj C)).inv :=
    pullback.lift_fst _ _ _
  refine Eq.trans ?_ ((congrArg (poleTheories q π t C x ≫ ·)
    (sliceToBand_fst (q ≫ extSing.toSing P) π (truncatedBase (e := k) (n := n) C x) t)).symm.trans
      (Category.assoc _ _ _).symm)
  rw [reassoc_of% h₂]
  simp only [Category.assoc]
  refine Eq.trans (congrArg (pullback.fst _ _ ≫ ·) ?_) (Category.assoc _ _ _).symm
  refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun φ ↦ ?_
  refine OverSimplex.ext' rfl ((OverSimplex.read_id _ _).trans ?_)
  change (readAdjunction k n).homEquiv _ _ (_ ≫ _) =
    _ ≫ (readAdjunction k n).homEquiv _ _ _
  refine Eq.trans (congrArg ((readAdjunction k n).homEquiv _ _) ?_)
    ((readAdjunction k n).homEquiv_naturality_left _ _)
  exact diagram_hom_ext fun _ _ _ ↦ rfl

section Value

variable {E : SSet.{0}} {X : Type} [TopologicalSpace X] (πX : C(X, Descent.Planes 0 k n))
  (b : C(P × B, X)) (hb : ∀ z, πX (b z) = π z) (u : E ⟶ singularSpace B ⊗ T) {p : E ⟶ T}
  (hp : p = u ≫ snd (singularSpace B) T) {ψ : E ⟶ singularSpace X}
  (hψ : ψ = u ≫ bandSimplices (q ≫ extSing.toSing P) b)

/-- **The values of configurations at a pole** are the values at the point of the theories on
the slice. -/
theorem poleConfigurations_bandValue (a : E _⦋0⦌) (w : C(PUnit, B))
    (hw : (TopCat.toSSet.map (TopCat.ofHom w)).app _ pointVertex = (u.app _ a).1)
    (v : pullback (timedFibreLabel q π C x) (SSet.const (X := Δ[0]) (p.app (op ⦋0⦌) a)) ⟶
      pullback (pullback.snd (Descent.proj 0 (truncatedBase (e := k) (n := n) C x))
        (ψ ≫ singPlanes πX)) (SSet.const (X := Δ[0]) a))
    (hv : Values.bandFibre (pullback.condition (f := timedFibreLabel q π C x) (g := p)).symm a ≫
        v =
      pullback.map _ _ _ _
        (toBandValues (truncatedBase (e := k) (n := n) C x)
          (baseOver (bandBase (q ≫ extSing.toSing P) π)) p (ψ ≫ singPlanes πX)
          (bandMembersAlong (q ≫ extSing.toSing P) π πX b hb u hp hψ)
          (membersBase_bandMembersAlong (q ≫ extSing.toSing P) π πX b hb u hp hψ)
          (bandCompare q π C x) (bandCompare_label q π C x))
        (𝟙 _) (𝟙 _) ((Category.comp_id _).trans (toBandValues_snd _ _ _ _ _ _ _ _).symm)
        (by simp)) :
    poleConfigurations q π (p.app _ a) C x ≫ v =
      poleTheories q π (p.app _ a) C x ≫
        Descent.restrictTheories _ w
          (π := (slicePlanes (q ≫ extSing.toSing P) π (p.app _ a)).comp w) (fun _ ↦ rfl) ≫
        Descent.pointValue _ _ ≫
        Descent.pointFibre _ _ a
          (band_point_planes (q ≫ extSing.toSing P) π πX b hb u hp hψ a w hw) :=
  toBandValues_fibre (q ≫ extSing.toSing P) π πX b hb _ u hp hψ (bandCompare q π C x)
    (bandCompare_label q π C x) a w hw (poleTheories q π (p.app _ a) C x)
    (poleConfigurations q π (p.app _ a) C x)
    (poleConfigurations_bandCompare q π (p.app _ a) C x) v hv

end Value

end TangleGeneral
