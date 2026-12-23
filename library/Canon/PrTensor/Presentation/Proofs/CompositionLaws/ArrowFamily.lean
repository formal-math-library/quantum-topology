import Canon.PrTensor.Presentation.Proofs.CompositionLaws.MovedEnds
import Canon.PrTensor.Presentation.Proofs.CompositionLaws.SpanFunctor

/-!
# Families of 2-morphisms between arrows of witnesses

Let `α : P ⟶ A` and `β : P ⟶ B` be a pair span of complete 2-fold Segal spaces with a third map
`γ : P ⟶ C`. Between the spaces of all arrows there is again a functor of two variables. When it
carries the first two 2-morphisms of a family to the third, naturally, then the 2-morphisms are
images of 2-morphisms between given arrows of witnesses, and these can be chosen functorially.

## Main definitions

* `BraidedDualizability.Reading.IsPairSpan.arrowThirdSide`: the functor of two variables on the
  spaces of all arrows.
* `BraidedDualizability.Reading.CarriesArrowTriples`: such a functor carries the first two arrows of
  a family to the third, naturally.

## Main results

* `BraidedDualizability.Reading.IsPairSpan.exists_isSpanFamily_arrows`: functorial families of
  2-morphisms between given arrows of witnesses.
-/

noncomputable section

universe v

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace
open PrTensor.TensPresentation (IsSpanFamily)
open TensorCat (IsCompositeArrow)
open TensorCat.TCPresentation (homSpaceArrow)
open BraidedDualizability.TensModel BraidedDualizability.BrTensModel

namespace BraidedDualizability.Reading

/-- The spaces of all arrows of a pair span form a pair span. -/
theorem isPairSpan_curryMap_app {n : ℕ} {P A B : NUpleSimplicialSpace.{v} (n + 1)} {α : P ⟶ A}
    {β : P ⟶ B} (h : IsPairSpan α β) (k : SimplexCategory) :
    IsPairSpan ((curryMap α).app (op k)) ((curryMap β).app (op k)) :=
  ⟨h.segal.curry_obj k, isCompleteNFoldSegal_arrows h.fst_complete k,
    isCompleteNFoldSegal_arrows h.snd_complete k,
    fun l => h.weak (op ((consFunctor n).obj (k, l.unop)))⟩

section Moved

variable {𝒲 𝒜 𝒜₀ 𝒜₁ : Type*} [Category* 𝒲] [Category* 𝒜] [Category* 𝒜₀] [Category* 𝒜₁]
  {K : 𝒲 ⥤ 𝒜₀} {Φ : 𝒜 ⥤ 𝒜₀} {L₀ : 𝒜₀ ⥤ 𝒜₁} {L : 𝒜 ⥤ 𝒜₁} {N : 𝒲 ⥤ 𝒜₁} (ψ : Φ ⋙ L₀ ≅ L)
  (ν : K ⋙ L₀ ≅ N)

/-- An identification of the image of an object with a moved object, further along. -/
def identifyMoved (p : 𝒲) {f : 𝒜} (e : K.obj p ≅ Φ.obj f) : N.obj p ≅ L.obj f :=
  ν.symm.app p ≪≫ L₀.mapIso e ≪≫ ψ.app f

/-- These identifications are natural. -/
theorem identifyMoved_natural {p p' : 𝒲} (w : p ⟶ p') {f f' : 𝒜} {e : K.obj p ≅ Φ.obj f}
    {e' : K.obj p' ≅ Φ.obj f'} {m : f ⟶ f'} (h : K.map w ≫ e'.hom = e.hom ≫ Φ.map m) :
    N.map w ≫ (identifyMoved ψ ν p' e').hom = (identifyMoved ψ ν p e).hom ≫ L.map m := by
  have hν : N.map w ≫ ν.inv.app p' = ν.inv.app p ≫ L₀.map (K.map w) := ν.inv.naturality w
  have hψ : L₀.map (Φ.map m) ≫ ψ.hom.app f' = ψ.hom.app f ≫ L.map m := ψ.hom.naturality m
  have hL : L₀.map (K.map w) ≫ L₀.map e'.hom = L₀.map e.hom ≫ L₀.map (Φ.map m) := by
    rw [← Functor.map_comp, ← Functor.map_comp, h]
  show N.map w ≫ ν.inv.app p' ≫ L₀.map e'.hom ≫ ψ.hom.app f' =
    (ν.inv.app p ≫ L₀.map e.hom ≫ ψ.hom.app f) ≫ L.map m
  rw [reassoc_of% hν, reassoc_of% hL, hψ, Category.assoc, Category.assoc]

end Moved

/-- A composition functor that carries first two images to third ones does so after a map. -/
def precomposeSidesIso {m : ℕ} {Q P A B C : NUpleSimplicialSpace.{v} (m + 1)} (σ : Q ⟶ P)
    {α : P ⟶ A} {β : P ⟶ B} {γ : P ⟶ C} {G : hoCat A × hoCat B ⥤ hoCat C}
    (κ : Functor.prod' (hoCat.map α) (hoCat.map β) ⋙ G ≅ hoCat.map γ) :
    Functor.prod' (hoCat.map (σ ≫ α)) (hoCat.map (σ ≫ β)) ⋙ G ≅ hoCat.map (σ ≫ γ) :=
  eqToIso (by rw [hoCat.map_comp, hoCat.map_comp]; rfl) ≪≫
    Functor.isoWhiskerLeft (hoCat.map σ) κ ≪≫ eqToIso (hoCat.map_comp σ γ).symm

variable {P A B C : NUpleSimplicialSpace.{v} 2} {α : P ⟶ A} {β : P ⟶ B}

/-- The functor of two variables of a pair span and a third map, on the spaces of all arrows. -/
def IsPairSpan.arrowThirdSide (h : IsPairSpan α β) (γ : P ⟶ C) :
    hoCat (A.curry.obj (op ⦋1⦌)) × hoCat (B.curry.obj (op ⦋1⦌)) ⥤ hoCat (C.curry.obj (op ⦋1⦌)) :=
  (isPairSpan_curryMap_app h ⦋1⦌).thirdSide ((curryMap γ).app (op ⦋1⦌))

/-- A functor `G` of two variables on the spaces of all arrows carries, in each triple `F i` of
arrows between given ends, the first two to the third, by isomorphisms that are natural in the
2-morphisms `Fm s` between these triples. -/
def CarriesArrowTriples
    (G : hoCat (A.curry.obj (op ⦋1⦌)) × hoCat (B.curry.obj (op ⦋1⦌)) ⥤
      hoCat (C.curry.obj (op ⦋1⦌)))
    {x x' : A.Obj} {y y' : B.Obj} {z z' : C.Obj} {T : Type*} {S : T → T → Type*}
    (F : T → (A.homSpace x x').Obj × (B.homSpace y y').Obj × (C.homSpace z z').Obj)
    (Fm : ∀ {i j : T}, S i j → ((A.homSpace x x').homSpace (F i).1 (F j).1).Obj ×
      ((B.homSpace y y').homSpace (F i).2.1 (F j).2.1).Obj ×
        ((C.homSpace z z').homSpace (F i).2.2 (F j).2.2).Obj) : Prop :=
  CarriesTriples G (S := S)
    (fun i => (objMap (homSpaceArrow A x x') (F i).1, objMap (homSpaceArrow B y y') (F i).2.1,
      objMap (homSpaceArrow C z z') (F i).2.2))
    (fun s => (objMap (homSpaceMap (homSpaceArrow A x x') _ _) (Fm s).1,
      objMap (homSpaceMap (homSpaceArrow B y y') _ _) (Fm s).2.1,
      objMap (homSpaceMap (homSpaceArrow C z z') _ _) (Fm s).2.2))

/-- Arrows between two objects are carried to the spaces of all arrows in two equal ways. -/
def homSpaceMapArrowIso (α : P ⟶ A) (t t' : P.Obj) :
    hoCat.map (homSpaceMap α t t') ⋙ hoCat.map (homSpaceArrow A (objMap α t) (objMap α t')) ≅
      hoCat.map (homSpaceArrow P t t' ≫ (curryMap α).app (op ⦋1⦌)) :=
  eqToIso (by
    rw [← hoCat.map_comp, ← homSpaceMapOfEq_homSpaceArrow α rfl rfl, homSpaceMapOfEq_rfl])

/-- **Functorial 2-morphisms between arrows of witnesses.** Let `v i` be arrows between two
witnesses whose first two images correspond to given arrows `(f i).1` and `(f i).2.1`. When the
functor of two variables on the spaces of all arrows carries the first two members of the diagram
`f`, with the 2-morphisms `m`, to the third, then the `v i` have 2-morphisms between them with the
given images, which respect composites and identities. -/
theorem IsPairSpan.exists_isSpanFamily_arrows (h : IsPairSpan α β) (hC : IsCompleteNFoldSegal C)
    {γ : P ⟶ C} {t t' : P.Obj} {x x' : A.Obj} {y y' : B.Obj} {z z' : C.Obj}
    {a : hoCat.mk (objMap α t) ≅ hoCat.mk x} {a' : hoCat.mk (objMap α t') ≅ hoCat.mk x'}
    {b : hoCat.mk (objMap β t) ≅ hoCat.mk y} {b' : hoCat.mk (objMap β t') ≅ hoCat.mk y'}
    (MA : MovedEnds a a') (MB : MovedEnds b b') {J : Type*} [Category* J]
    (f : J → (A.homSpace x x').Obj × (B.homSpace y y').Obj × (C.homSpace z z').Obj)
    (m : ∀ {i j : J}, (i ⟶ j) → ((A.homSpace x x').homSpace (f i).1 (f j).1).Obj ×
      ((B.homSpace y y').homSpace (f i).2.1 (f j).2.1).Obj ×
        ((C.homSpace z z').homSpace (f i).2.2 (f j).2.2).Obj)
    (hG : CarriesArrowTriples (h.arrowThirdSide γ) (S := fun i j : J => i ⟶ j) f m)
    (v : J → (P.homSpace t t').Obj)
    (hv : ∀ i, hoCat.homMk (objMap (homSpaceMap α t t') (v i)) ≫ a'.hom =
        a.hom ≫ hoCat.homMk (f i).1 ∧
      hoCat.homMk (objMap (homSpaceMap β t t') (v i)) ≫ b'.hom = b.hom ≫ hoCat.homMk (f i).2.1)
    (hm : ∀ {i j l : J} (s : i ⟶ j) (s' : j ⟶ l),
      hoCat.homMk (m s).1 ≫ hoCat.homMk (m s').1 = hoCat.homMk (m (s ≫ s')).1 ∧
        hoCat.homMk (m s).2.1 ≫ hoCat.homMk (m s').2.1 = hoCat.homMk (m (s ≫ s')).2.1)
    (hm' : ∀ i : J, hoCat.homMk (m (𝟙 i)).1 = 𝟙 _ ∧ hoCat.homMk (m (𝟙 i)).2.1 = 𝟙 _) :
    ∃ w : ∀ {i j : J}, (i ⟶ j) → ((P.homSpace t t').homSpace (v i) (v j)).Obj,
      IsSpanFamily (homSpaceArrow P t t' ≫ (curryMap α).app (op ⦋1⦌))
        (homSpaceArrow P t t' ≫ (curryMap β).app (op ⦋1⦌))
        (homSpaceArrow P t t' ≫ (curryMap γ).app (op ⦋1⦌)) (T := J) (S := fun i j => i ⟶ j)
        (fun i => (objMap (homSpaceArrow A x x') (f i).1, objMap (homSpaceArrow B y y') (f i).2.1,
          objMap (homSpaceArrow C z z') (f i).2.2))
        (fun s => (objMap (homSpaceMap (homSpaceArrow A x x') _ _) (m s).1,
          objMap (homSpaceMap (homSpaceArrow B y y') _ _) (m s).2.1,
          objMap (homSpaceMap (homSpaceArrow C z z') _ _) (m s).2.2)) v w ∧
      (∀ {i j l : J} (s : i ⟶ j) (s' : j ⟶ l),
        IsCompositeArrow (P.homSpace t t') (w s) (w s') (w (s ≫ s'))) ∧
      ∀ i : J, IsEquivalentObj _ (w (𝟙 i)) ((P.homSpace t t').idHom (v i)) := by
  have h₀ := h.homSpace t t'
  have := h₀.isEquivalence
  have hA₁ := isCompleteNFoldSegal_arrows h.fst_complete ⦋1⦌
  have hB₁ := isCompleteNFoldSegal_arrows h.snd_complete ⦋1⦌
  have hC₁ := isCompleteNFoldSegal_arrows hC ⦋1⦌
  obtain ⟨φ, hφ⟩ := hG
  let ε := fun i => (MA.nonempty_iso _ _ (hv i).1).some
  let ζ := fun i => (MB.nonempty_iso _ _ (hv i).2).some
  have hw : ∀ {i j : J} (s : i ⟶ j), ∃ w : ((P.homSpace t t').homSpace (v i) (v j)).Obj,
      hoCat.homMk (objMap (homSpaceMap (homSpaceMap α t t') (v i) (v j)) w) =
          ((ε i).hom ≫ MA.functor.map (hoCat.homMk (m s).1)) ≫ (ε j).inv ∧
        hoCat.homMk (objMap (homSpaceMap (homSpaceMap β t t') (v i) (v j)) w) =
          ((ζ i).hom ≫ MB.functor.map (hoCat.homMk (m s).2.1)) ≫ (ζ j).inv := by
    intro i j s
    obtain ⟨w, hw⟩ := (Functor.prod' (hoCat.map (homSpaceMap α t t'))
      (hoCat.map (homSpaceMap β t t'))).map_surjective (X := hoCat.mk (v i)) (Y := hoCat.mk (v j))
      (Prod.mkHom (((ε i).hom ≫ MA.functor.map (hoCat.homMk (m s).1)) ≫ (ε j).inv)
        (((ζ i).hom ≫ MB.functor.map (hoCat.homMk (m s).2.1)) ≫ (ζ j).inv))
    obtain ⟨w, rfl⟩ := hoCat.exists_homMk_eq h₀.segal.isSegalSpace_zeroSlice w
    exact ⟨w, (hoCat.map_map_homMk _ w).symm.trans (congrArg Prod.fst hw),
      (hoCat.map_map_homMk _ w).symm.trans (congrArg Prod.snd hw)⟩
  choose w hw₁ hw₂ using @hw
  have hwa : ∀ {i j : J} (s : i ⟶ j),
      (hoCat.map (homSpaceMap α t t')).map (hoCat.homMk (w s)) ≫ (ε j).hom =
        (ε i).hom ≫ MA.functor.map (hoCat.homMk (m s).1) := fun {i j} s =>
    (Iso.eq_comp_inv (ε j)).1 ((hoCat.map_map_homMk _ (w s)).trans (hw₁ s))
  have hwb : ∀ {i j : J} (s : i ⟶ j),
      (hoCat.map (homSpaceMap β t t')).map (hoCat.homMk (w s)) ≫ (ζ j).hom =
        (ζ i).hom ≫ MB.functor.map (hoCat.homMk (m s).2.1) := fun {i j} s =>
    (Iso.eq_comp_inv (ζ j)).1 ((hoCat.map_map_homMk _ (w s)).trans (hw₂ s))
  let a₁ := fun i => identifyMoved MA.arrowIso (homSpaceMapArrowIso α t t') (hoCat.mk (v i)) (ε i)
  let b₁ := fun i => identifyMoved MB.arrowIso (homSpaceMapArrowIso β t t') (hoCat.mk (v i)) (ζ i)
  have ha₁ := fun {i j : J} (s : i ⟶ j) =>
    (identifyMoved_natural MA.arrowIso (homSpaceMapArrowIso α t t') _ (hwa s)).trans
      (congrArg ((a₁ i).hom ≫ ·) (hoCat.map_map_homMk (homSpaceArrow A x x') (m s).1))
  have hb₁ := fun {i j : J} (s : i ⟶ j) =>
    (identifyMoved_natural MB.arrowIso (homSpaceMapArrowIso β t t') _ (hwb s)).trans
      (congrArg ((b₁ i).hom ≫ ·) (hoCat.map_map_homMk (homSpaceArrow B y y') (m s).2.1))
  let κ := precomposeSidesIso (homSpaceArrow P t t')
    ((isPairSpan_curryMap_app h ⦋1⦌).thirdSideIso ((curryMap γ).app (op ⦋1⦌)))
  let c₁ := fun i => identifyThird κ (hoCat.mk (v i)) (a₁ i) (b₁ i) (φ i)
  have hc₁ := fun {i j : J} (s : i ⟶ j) =>
    identifyThird_natural κ (hoCat.homMk (w s)) (a := a₁ i) (a' := a₁ j) (b := b₁ i) (b' := b₁ j)
      (φ := φ i) (φ' := φ j) (ha₁ s) (hb₁ s) (hφ s)
  choose a₂ ha₂ ha₂' using fun i => exists_isInvertibleArrow hA₁ (a₁ i)
  choose b₂ hb₂ hb₂' using fun i => exists_isInvertibleArrow hB₁ (b₁ i)
  choose c₂ hc₂ hc₂' using fun i => exists_isInvertibleArrow hC₁ (c₁ i)
  refine ⟨@w, ⟨a₂, b₂, c₂, fun i => ⟨ha₂ i, hb₂ i, hc₂ i⟩, fun {i j} s =>
    ⟨isCommutingSquare_of_homMk_comp_eq hA₁ ?_, isCommutingSquare_of_homMk_comp_eq hB₁ ?_,
      isCommutingSquare_of_homMk_comp_eq hC₁ ?_⟩⟩, fun {i j l} s s' => ?_, fun i => ?_⟩
  · exact (congrArg₂ (fun p q => p ≫ q) (hoCat.map_map_homMk _ (w s)).symm (ha₂' j)).trans
      ((ha₁ s).trans (congrArg (· ≫ _) (ha₂' i).symm))
  · exact (congrArg₂ (fun p q => p ≫ q) (hoCat.map_map_homMk _ (w s)).symm (hb₂' j)).trans
      ((hb₁ s).trans (congrArg (· ≫ _) (hb₂' i).symm))
  · exact (congrArg₂ (fun p q => p ≫ q) (hoCat.map_map_homMk _ (w s)).symm (hc₂' j)).trans
      ((hc₁ s).trans (congrArg (· ≫ _) (hc₂' i).symm))
  · refine isCompositeArrow_of_pair h₀ rfl rfl rfl rfl rfl rfl ?_ ?_
    · rw [homSpaceMapOfEq_rfl, homSpaceMapOfEq_rfl, homSpaceMapOfEq_rfl, hw₁, hw₁, hw₁,
        ← (hm s s').1, Functor.map_comp]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
    · rw [homSpaceMapOfEq_rfl, homSpaceMapOfEq_rfl, homSpaceMapOfEq_rfl, hw₂, hw₂, hw₂,
        ← (hm s s').2, Functor.map_comp]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
  · refine isEquivalentObj_idHom_of_pair h₀ rfl rfl ?_ ?_
    · rw [homSpaceMapOfEq_rfl, hw₁, (hm' i).1, CategoryTheory.Functor.map_id, Category.comp_id,
        Iso.hom_inv_id]
    · rw [homSpaceMapOfEq_rfl, hw₂, (hm' i).2, CategoryTheory.Functor.map_id, Category.comp_id,
        Iso.hom_inv_id]

end BraidedDualizability.Reading

end
