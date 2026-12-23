import Canon.TangleGeneral.Local.Proofs.Subdiagram
import Canon.TangleGeneral.Local.Proofs.Ends
import Canon.HigherCat.Cell
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.MultiPower
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.ClosedComponents
import Mathlib.CategoryTheory.Limits.Types.Pushouts

/-!
# External products with an inner anodyne factor

The external product of simplicial sets, one for each direction, is a discrete diagram.  Given a
subcomplex in each factor, the simplices with a coordinate in its subcomplex form the union of
the sides.  When one of the subcomplexes includes by an inner anodyne map, this union includes
locally: the product is obtained from it by a cobase change of that inclusion times the union in
the other places.  In particular the maps into a multi-index that miss an end in some direction
include locally in its representable as soon as one of its lengths is at least two.

## Main definitions

* `TangleGeneral.Local.nonSpanning`: the maps into a multi-index that miss an end in some
  direction.

## Main results

* `TangleGeneral.Local.isLocal_gridSides`: locality of the union of the sides.
* `TangleGeneral.Local.isLocal_nonSpanning`: locality of the maps missing an end.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen Canon Canon.MultiSimplicialSpace
open Canon.SimplicialSpace (restrictionEquivalences_of_innerAnodyne)

noncomputable section

namespace TangleGeneral.Local

variable {k : ℕ} (S : Fin k → SSet.{0})

/-- The external product of all factors but one, constant in that direction. -/
def otherProduct (i : Fin k) : Diagram k where
  obj K := discreteSSet (∀ j : {j // j ≠ i}, (S j.1).obj (op (K.unop j.1)))
  map u := (Functor.const SimplexCategoryᵒᵖ).map (↾fun s j ↦ (S j.1).map (u.unop j.1).op (s j))
  map_id K := by
    ext l s : 4
    funext j
    exact ConcreteCategory.congr_hom ((S j.1).map_id (op (K.unop j.1))) (s j)
  map_comp u v := by
    ext l s : 4
    funext j
    exact ConcreteCategory.congr_hom ((S j.1).map_comp (u.unop j.1).op (v.unop j.1).op) (s j)

variable {S}

/-- A simplicial set mapped to one factor, spread in its direction, times the product of the other
factors, as a map to the external product. -/
def glue (i : Fin k) {T : SSet.{0}} (c : T ⟶ S i) :
    (alongDirection i fun _ ↦ ⦋0⦌).obj (discreteSpace T) ⊗ otherProduct S i ⟶ gridProduct S where
  app K :=
    { app := fun l ↦ ↾fun p ↦ (Equiv.piSplitAt i fun j ↦ (S j).obj (op (K.unop j))).symm
        (c.app _ p.1.2, p.2)
      naturality := fun _ _ _ ↦ rfl }
  naturality {K K'} u := by
    refine SSet.hom_ext fun l ↦ ?_
    ext ⟨⟨g, t⟩, w⟩
    refine (Equiv.piSplitAt i fun j ↦ (S j).obj (op (K'.unop j))).symm_apply_eq.2 ?_
    refine Prod.ext ?_ (funext fun j ↦ ?_)
    · change c.app _ (T.map (u.unop i).op t) = (S i).map (u.unop i).op _
      rw [NatTrans.naturality_apply]
      exact congrArg ((S i).map (u.unop i).op) (congrArg Prod.fst
        ((Equiv.piSplitAt i fun j ↦ (S j).obj (op (K.unop j))).apply_symm_apply
          (c.app _ t, w))).symm
    · exact congrArg ((S j.1).map (u.unop j.1).op) (congrFun (congrArg Prod.snd
        ((Equiv.piSplitAt i fun j ↦ (S j).obj (op (K.unop j))).apply_symm_apply
          (c.app _ t, w))) j).symm

/-- The glued map has the mapped coordinate in its direction. -/
theorem glue_apply_self (i : Fin k) {T : SSet.{0}} (c : T ⟶ S i) {K : (Fin k → SimplexCategory)ᵒᵖ}
    {l : SimplexCategoryᵒᵖ} (p) :
    ((glue i c).app K).app l p i = c.app _ p.1.2 :=
  congrArg Prod.fst
    ((Equiv.piSplitAt i fun j ↦ (S j).obj (op (K.unop j))).apply_symm_apply (c.app _ p.1.2, p.2))

/-- The glued map keeps the other coordinates. -/
theorem glue_apply_of_ne (i : Fin k) {T : SSet.{0}} (c : T ⟶ S i)
    {K : (Fin k → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ} (p) (j : {j // j ≠ i}) :
    ((glue i c).app K).app l p j.1 = p.2 j :=
  congrFun (congrArg Prod.snd
    ((Equiv.piSplitAt i fun j ↦ (S j).obj (op (K.unop j))).apply_symm_apply (c.app _ p.1.2, p.2))) j

/-- Simplices with equal image under the glued map of an injective map are equal. -/
theorem glue_injective (i : Fin k) {T : SSet.{0}} (c : T ⟶ S i) [Mono c]
    (K : (Fin k → SimplexCategory)ᵒᵖ) (l : SimplexCategoryᵒᵖ) :
    Function.Injective (((glue i c).app K).app l) := by
  intro p p' e
  have hc : Function.Injective (c.app (op (K.unop i))) :=
    (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app c).1 ‹_› _)
  refine Prod.ext (Prod.ext (ULift.ext _ _ (funext fun _ ↦ Subsingleton.elim _ _)) (hc ?_))
    (funext fun j ↦ ?_)
  · exact (glue_apply_self i c p).symm.trans ((congrFun e i).trans (glue_apply_self i c p'))
  · exact (glue_apply_of_ne i c p j).symm.trans ((congrFun e j.1).trans (glue_apply_of_ne i c p' j))

/-- A simplex of the product whose coordinate comes from the mapped simplicial set is glued. -/
theorem exists_glue_eq (i : Fin k) {T : SSet.{0}} (c : T ⟶ S i)
    {K : (Fin k → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (s : ((gridProduct S).obj K).obj l) {t} (ht : c.app (op (K.unop i)) t = s i) :
    ∃ p, ((glue i c).app K).app l p = s ∧ ∀ j : {j // j ≠ i}, p.2 j = s j.1 := by
  refine ⟨((⟨fun _ ↦ SimplexCategory.const _ _ 0⟩, t), fun j ↦ s j.1), ?_, fun _ ↦ rfl⟩
  refine (Equiv.piSplitAt i fun j ↦ (S j).obj (op (K.unop j))).symm_apply_eq.2 ?_
  exact Prod.ext ht rfl

/-- A map of multi-simplicial spaces injective on all simplices is a monomorphism. -/
theorem mono_of_injective {X Y : Diagram k} (f : X ⟶ Y)
    (h : ∀ K l, Function.Injective ((f.app K).app l)) : Mono f :=
  have : ∀ K, Mono (f.app K) := fun K ↦
    have : ∀ l, Mono ((f.app K).app l) := fun l ↦ (mono_iff_injective _).2 (h K l)
    NatTrans.mono_of_mono_app _
  NatTrans.mono_of_mono_app _

variable (S) (A : ∀ i, (S i).Subcomplex)

/-- The simplices of the product of the factors but one with a coordinate in its subcomplex. -/
def otherSides (i : Fin k) : Sub (otherProduct S i) :=
  Sub.ofMem (fun {K _} w ↦ ∃ j : {j // j ≠ i}, w j ∈ (A j.1).obj (op (K.unop j.1)))
    (fun _ _ h ↦ h) fun a _ _ ⟨j, hj⟩ ↦ ⟨j, (A j.1).map (a.unop j.1).op hj⟩

variable {S A}

/-- **An inner anodyne factor.** If one of the subcomplexes includes by an inner anodyne map,
the union of the sides includes locally in the external product. -/
theorem isLocal_gridSides {i : Fin k} (hA : SSet.innerAnodyneExtensions (A i).ι) :
    IsLocal (gridSides A).ι := by
  have : Mono (discreteSpaceMap (A i).ι) := mono_discreteSpaceMap (A i).ι
  let f := (alongDirection i fun _ ↦ ⦋0⦌).map (discreteSpaceMap (A i).ι)
  have hf : ∀ V, IsLocal (f ▷ V) := fun V Z hZ ↦
    mapSpace.isWeakEquivalence_precomp_whiskerRight hZ.fibrant (fun ⟨l⟩ ↦
      (isWeakEquivalence_precomp_alongCorep_iff i hZ.fibrant (A i).ι l).2
        (restrictionEquivalences_of_innerAnodyne (isDiscretelyFibrant_direction hZ.fibrant i l)
          (hZ.segal.isSegal i l) (hA.whiskerLeft _))) V
  -- the union in the other places
  let V := otherSides S A i
  let v := V.ι
  let p₁ := Sub.lift (glue i (A i).ι) (gridSides A) fun {K l} p ↦
    ⟨i, (glue_apply_self i (A i).ι p).symm ▸ p.1.2.2⟩
  let p₂ := Sub.lift ((_ ◁ v) ≫ glue i (𝟙 (S i))) (gridSides A) fun {K l} p ↦ by
    obtain ⟨j, hj⟩ := p.2.2
    exact ⟨j.1, (glue_apply_of_ne i (𝟙 (S i)) ((_ ◁ v).app K |>.app l p) j).symm ▸ hj⟩
  have : Mono (f ▷ V.toDiagram) :=
    mono_of_injective _ fun K l p p' e ↦
      Prod.ext (Prod.ext (congrArg (fun q ↦ q.1.1) e :)
        (Subtype.ext (congrArg (fun q ↦ q.1.2) e :))) (congrArg Prod.snd e :)
  have sq : IsPushout (_ ◁ v) (f ▷ _) p₁ p₂ := by
    have w : (_ ◁ v) ≫ p₁ = (f ▷ _) ≫ p₂ := rfl
    refine Sub.isPushout_of_app w fun K l ↦ ?_
    have : Mono ((p₁.app K).app l) := (mono_iff_injective _).2 fun q q' e ↦
      glue_injective i (A i).ι K l (congrArg Subtype.val e :)
    refine Types.isPushout_of_isPullback_of_mono' ?_ ?_ fun q q' _ _ e ↦ ?_
    · refine (Types.isPullback_iff _ _ _ _).2 ⟨rfl, fun q q' e ↦ ?_, fun q q' e ↦ ?_⟩
      · refine Prod.ext (congrArg Prod.fst e.1 :) (Subtype.ext (congrArg Prod.snd e.1 :))
      · have e' : ((glue i (A i).ι).app K).app l q =
            ((glue i (𝟙 (S i))).app K).app l (q'.1, q'.2.1) := congrArg Subtype.val e
        have h₁ : q.1.2.1 = q'.1.2 := (glue_apply_self i (A i).ι q).symm.trans
          ((congrFun e' i).trans (glue_apply_self i (𝟙 (S i)) (q'.1, q'.2.1)))
        have h₂ : q.2 = q'.2.1 := funext fun j ↦ (glue_apply_of_ne i (A i).ι q j).symm.trans
          ((congrFun e' j.1).trans (glue_apply_of_ne i (𝟙 (S i)) (q'.1, q'.2.1) j))
        exact ⟨(q.1, q'.2), Prod.ext rfl h₂.symm,
          Prod.ext (Prod.ext (ULift.ext _ _ (funext fun _ ↦ Subsingleton.elim _ _)) h₁) rfl⟩
    · refine Set.eq_univ_of_forall fun z ↦ ?_
      obtain ⟨j, hj⟩ := z.2
      rcases eq_or_ne j i with rfl | hji
      · obtain ⟨q, hq, -⟩ := exists_glue_eq j (A j).ι z.1 (t := ⟨z.1 j, hj⟩) rfl
        exact Or.inl ⟨q, Subtype.ext hq⟩
      · obtain ⟨q, hq, hq₂⟩ := exists_glue_eq (S := S) i (𝟙 (S i)) z.1 (t := z.1 i) rfl
        exact Or.inr ⟨(q.1, ⟨q.2, ⟨j, hji⟩, (hq₂ ⟨j, hji⟩).symm ▸ hj⟩), Subtype.ext hq⟩
    · have := glue_injective i (𝟙 (S i)) K l (congrArg Subtype.val e :)
      exact Prod.ext (congrArg Prod.fst this :) (Subtype.ext (congrArg Prod.snd this :))
  have : IsIso (glue i (𝟙 (S i))) := isIso_of_bijective _ fun K l ↦
    ⟨glue_injective i _ K l, fun s ↦
      let ⟨q, hq, _⟩ := exists_glue_eq (S := S) i (𝟙 (S i)) s (t := s i) rfl; ⟨q, hq⟩⟩
  have e : p₁ ≫ (gridSides A).ι = (f ▷ otherProduct S i) ≫ glue i (𝟙 (S i)) := rfl
  have h : IsLocal (p₁ ≫ (gridSides A).ι) := by
    rw [e]
    exact (hf _).comp (isLocal_of_isIso _)
  exact IsLocal.of_comp_left ((hf V.toDiagram).of_isPushout sq) h

variable (L : Fin k → SimplexCategory)

/-- The maps into a multi-index that miss the first or the last vertex in some direction, as a
subdiagram of its representable. -/
def nonSpanning : Sub (HigherCat.representable.{0} L) :=
  Sub.ofMem
    (fun {K _} f ↦ ∃ i, (ULift.down (α := K.unop ⟶ L) f i).toOrderHom 0 ≠ 0 ∨
      (ULift.down (α := K.unop ⟶ L) f i).toOrderHom (Fin.last _) ≠ Fin.last _)
    (fun _ _ h ↦ h) fun {K _} _ {_} f ⟨i, h⟩ ↦ ⟨i, h.imp
      (fun h e ↦ h (le_antisymm (((ULift.down (α := K.unop ⟶ L) f i).toOrderHom.monotone
        (Fin.zero_le _)).trans e.le) (Fin.zero_le _)))
      fun h e ↦ h (le_antisymm (Fin.le_last _) (e.ge.trans
        ((ULift.down (α := K.unop ⟶ L) f i).toOrderHom.monotone (Fin.le_last _))))⟩

/-- The external product of the standard simplices of a multi-index, mapped to its
representable. -/
def gridToRepresentable :
    gridProduct (fun i ↦ Δ[(L i).len]) ⟶ HigherCat.representable.{0} L where
  app _ := (Functor.const SimplexCategoryᵒᵖ).map
    (↾fun z ↦ ULift.up fun i ↦ SSet.stdSimplex.objEquiv (z i))
  naturality _ _ _ := rfl

/-- The external product of the standard simplices of a multi-index is its representable. -/
theorem isIso_gridToRepresentable : IsIso (gridToRepresentable L) :=
  isIso_of_bijective _ fun _ _ ↦
    ⟨fun _ _ e ↦ funext fun i ↦
      SSet.stdSimplex.objEquiv.injective (congrFun (congrArg ULift.down e) i),
      fun f ↦ ⟨fun i ↦ SSet.stdSimplex.objEquiv.symm (ULift.down f i),
        ULift.ext _ _ (funext fun _ ↦ SSet.stdSimplex.objEquiv.apply_symm_apply _)⟩⟩

variable {L}

/-- **Maps missing an end.** If one of the lengths of a multi-index is at least two, the maps
that miss an end in some direction include locally in its representable. -/
theorem isLocal_nonSpanning {i : Fin k} (h : 2 ≤ (L i).len) : IsLocal (nonSpanning L).ι := by
  let A : ∀ j, (Δ[(L j).len] : SSet.{0}).Subcomplex := fun j ↦
    SSet.stdSimplex.face {0}ᶜ ⊔ SSet.stdSimplex.face {Fin.last _}ᶜ
  have := isIso_gridToRepresentable L
  have hbij : ∀ K l, Function.Bijective (((gridToRepresentable L).app K).app l) := fun K l ↦
    (isIso_iff_bijective _).1 inferInstance
  have hA : ∀ {j : Fin k} {n : SimplexCategoryᵒᵖ} (x : (Δ[(L j).len] : SSet.{0}).obj n),
      x ∈ (A j).obj n ↔ (SSet.stdSimplex.objEquiv x).toOrderHom 0 ≠ 0 ∨
        (SSet.stdSimplex.objEquiv x).toOrderHom (Fin.last _) ≠ Fin.last _ := by
    intro j n x
    refine or_congr ((SSet.stdSimplex.mem_face_iff _ _).trans ?_)
      ((SSet.stdSimplex.mem_face_iff _ _).trans ?_)
    · simp only [Finset.mem_compl, Finset.mem_singleton]
      refine ⟨fun h ↦ h 0, fun h j e ↦ h (le_antisymm ?_ (Fin.zero_le _))⟩
      exact ((SSet.stdSimplex.objEquiv x).toOrderHom.monotone (Fin.zero_le j)).trans e.le
    · simp only [Finset.mem_compl, Finset.mem_singleton]
      refine ⟨fun h ↦ h (Fin.last _), fun h j e ↦ h (le_antisymm (Fin.le_last _) ?_)⟩
      exact e.ge.trans ((SSet.stdSimplex.objEquiv x).toOrderHom.monotone (Fin.le_last j))
  let φ := Sub.lift ((gridSides A).ι ≫ gridToRepresentable L) (nonSpanning L)
    fun z ↦ z.2.imp fun j hj ↦ (hA _).1 hj
  have : IsIso φ := by
    refine Sub.isIso_lift _ _ _ (fun {K l} ↦ (hbij K l).1.comp Subtype.val_injective)
      fun {K l} f hf ↦ ?_
    obtain ⟨z, rfl⟩ := (hbij K l).2 f
    exact ⟨⟨z, hf.imp fun j hj ↦ (hA _).2 hj⟩, rfl⟩
  have e : φ ≫ (nonSpanning L).ι = (gridSides A).ι ≫ gridToRepresentable L := rfl
  have hφ : IsLocal (φ ≫ (nonSpanning L).ι) := by
    rw [e]
    exact (isLocal_gridSides (A := A) (innerAnodyne_ends h)).comp (isLocal_of_isIso _)
  exact IsLocal.of_comp_left (isLocal_of_isIso φ) hφ

end TangleGeneral.Local
