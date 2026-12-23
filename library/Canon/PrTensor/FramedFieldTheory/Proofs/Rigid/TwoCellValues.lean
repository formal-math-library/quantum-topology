/-
Values of arrows between arrows from equalities in a comparison bicategory.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.CellValues
import Canon.PrTensor.Presentation

/-!
# Values of arrows between arrows from a comparison

Whiskering by an invertible arrow keeps the component of an arrow between arrows in the space of
all of them: the witnesses over it are triangles with a degenerate short side. So an arrow
between arrows whose image is a conjugate of that of another, whiskered by equivalences, is
equivalent to it in that space.

* `BraidedDualizability.FFT.π₀_cellVertex_compFunctor_left`, `…_right`: whiskering.
* `BraidedDualizability.FFT.isEquivalentObj_arrowsOver_of_eq`: values of arrows between arrows.
-/

noncomputable section

universe v w w' u'

open CategoryTheory Simplicial Opposite Bicategory HigherCat HigherCat.NUpleSimplicialSpace
open TensorCat.TCPresentation (homSpaceArrow)
open PrTensor.BrTensPresentation (arrowsOver)

namespace BraidedDualizability.FFT

open Reading

/-- A conjugate of a morphism read along a natural isomorphism. -/
theorem conj_eq_of_natural {D : Type*} [Category D] {a a' b b' c c' d d' : D} (e : a ≅ b)
    (e' : a' ≅ b') (i : c ≅ b) (i' : c' ≅ b') (α : c ≅ d) (α' : c' ≅ d') (Φ : b ⟶ b')
    (G : d ⟶ d') (h : (i.hom ≫ Φ ≫ i'.inv) ≫ α'.hom = α.hom ≫ G) :
    e.hom ≫ Φ ≫ e'.inv =
      (e ≪≫ i.symm ≪≫ α).hom ≫ G ≫ (α'.symm ≪≫ i' ≪≫ e'.symm).hom := by
  simp [← reassoc_of% h]

variable {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 2)} (hX : IsCompleteNFoldSegal X)
  {x y z : X.Obj}

/-- Whiskering by isomorphic 1-morphisms, as a conjugate. -/
theorem whiskerLeft_whiskerRight_conj {B : Type u'} [Bicategory.{w, w'} B] {a b c d : B}
    {p q : a ⟶ b} (i : p ≅ q) {g g' : b ⟶ c} (m : g ⟶ g') {r t : c ⟶ d} (j : r ≅ t) :
    q ◁ (m ▷ t) = i.inv ▷ (g ≫ t) ≫ p ◁ (g ◁ j.inv ≫ m ▷ r ≫ g' ◁ j.hom) ≫
      i.hom ▷ (g' ≫ t) := by
  rw [whisker_exchange_assoc, ← Bicategory.whiskerLeft_comp g', j.inv_hom_id,
    Bicategory.whiskerLeft_id, Category.comp_id, whisker_exchange, ← Category.assoc,
    ← comp_whiskerRight, i.inv_hom_id, id_whiskerRight, Category.id_comp]

/-- The level of arrows between arrows. -/
abbrev arrowsLevel (n : ℕ) : (Fin (n + 1) → SimplexCategory)ᵒᵖ :=
  op ((consFunctor n).obj (⦋1⦌, zeroIndex n))

/-- The point of the level of arrows between arrows under one of them. -/
abbrev cellVertex {g g' : (X.homSpace x y).Obj} (u : ((X.homSpace x y).homSpace g g').Obj) :
    ((X.curry _⦋1⦌).obj (arrowsLevel n)) _⦋0⦌ :=
  objMap (arrowsOver (homSpaceArrow X x y) g g') u

/-- The point under an arrow between witnesses. -/
abbrev witnessCellVertex {t t' : (X.compSpace x y z).Obj}
    (u : ((X.compSpace x y z).homSpace t t').Obj) :
    ((X.curry _⦋2⦌).obj (arrowsLevel n)) _⦋0⦌ :=
  (hoPullback.fst _ _ : (X.compSpace x y z).obj (arrowsLevel n) ⟶ _).app (op ⦋0⦌) (arrowVertex u)

/-- The vertex of an identity arrow is the degenerate one. -/
theorem arrowVertex_idHom_eq_map {m : ℕ} {Y : NUpleSimplicialSpace.{v} (m + 1)} (g : Y.Obj) :
    arrowVertex (Y.idHom g) =
      (Y.map (toZero ((consFunctor m).obj (⦋1⦌, zeroIndex m))).op).app (op ⦋0⦌) g := by
  rw [arrowVertex_idHom, hom_zeroIndex_ext (toZero _) ((consFunctor m).map
      (((SimplexCategory.σ 0 : ⦋1⦌ ⟶ ⦋0⦌), 𝟙 _) :
        ((⦋1⦌, zeroIndex m) : SimplexCategory × (Fin m → SimplexCategory)) ⟶ (⦋0⦌, zeroIndex m)) ≫
      toZero ((consFunctor m).obj (⦋0⦌, zeroIndex m))), op_comp, CategoryTheory.Functor.map_comp]
  refine congrArg (fun a => ((Y.curry.σ 0).app (op (zeroIndex m))).app (op ⦋0⦌) a) ?_
  exact (SSet.yonedaEquiv_comp (𝟙 Δ[0]) _).symm.trans
    ((congrArg SSet.yonedaEquiv (Category.id_comp _)).trans (SSet.yonedaEquiv_const _))

/-- The vertex of the image of an arrow is the image of its vertex. -/
theorem arrowVertex_homSpaceMap {m : ℕ} {Y Y' : NUpleSimplicialSpace.{v} (m + 1)} (f : Y ⟶ Y')
    {a b : Y.Obj} (u : (Y.homSpace a b).Obj) :
    arrowVertex (objMap (homSpaceMap f a b) u) =
      (((curryMap f).app (op ⦋1⦌)).app (op (zeroIndex m))).app (op ⦋0⦌) (arrowVertex u) :=
  congrArg (fun t => t.app (op ⦋0⦌) u) (homSpaceMap_app_comp_fst f a b _)

/-- The first side of a witness lies over the face opposite the last vertex, at every level. -/
theorem compFirst_app_comp_fst (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    (X.compFirst x y z).app K ≫ (homSpaceArrow X x y).app K =
      hoPullback.fst _ _ ≫ (X.curry.δ 2).app K := by
  dsimp only [compFirst, hoPullbackFunctor.map, homSpaceArrow]
  exact hoPullback.map_fst _ _ _ _ _

/-- The second side of a witness lies over the face opposite the first vertex, at every level. -/
theorem compSecond_app_comp_fst (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    (X.compSecond x y z).app K ≫ (homSpaceArrow X y z).app K =
      hoPullback.fst _ _ ≫ (X.curry.δ 0).app K := by
  dsimp only [compSecond, hoPullbackFunctor.map, homSpaceArrow]
  exact hoPullback.map_fst _ _ _ _ _

/-- The long side of a witness lies over the face opposite the middle vertex, at every level. -/
theorem compComposite_app_comp_fst (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    (X.compComposite x y z).app K ≫ (homSpaceArrow X x z).app K =
      hoPullback.fst _ _ ≫ (X.curry.δ 1).app K := by
  dsimp only [compComposite, hoPullbackFunctor.map, homSpaceArrow]
  exact hoPullback.map_fst _ _ _ _ _

/-- The point under the first side. -/
theorem cellVertex_compFirst {t t' : (X.compSpace x y z).Obj}
    (u : ((X.compSpace x y z).homSpace t t').Obj) :
    cellVertex (objMap (homSpaceMap (X.compFirst x y z) t t') u) =
      ((X.curry.δ 2).app (arrowsLevel n)).app (op ⦋0⦌) (witnessCellVertex u) :=
  (congrArg (fun a => ((homSpaceArrow X x y).app (arrowsLevel n)).app (op ⦋0⦌) a)
      (arrowVertex_homSpaceMap (X.compFirst x y z) u)).trans
    (congrArg (fun t => t.app (op ⦋0⦌) (arrowVertex u))
      (compFirst_app_comp_fst (arrowsLevel n)))

/-- The point under the second side. -/
theorem cellVertex_compSecond {t t' : (X.compSpace x y z).Obj}
    (u : ((X.compSpace x y z).homSpace t t').Obj) :
    cellVertex (objMap (homSpaceMap (X.compSecond x y z) t t') u) =
      ((X.curry.δ 0).app (arrowsLevel n)).app (op ⦋0⦌) (witnessCellVertex u) :=
  (congrArg (fun a => ((homSpaceArrow X y z).app (arrowsLevel n)).app (op ⦋0⦌) a)
      (arrowVertex_homSpaceMap (X.compSecond x y z) u)).trans
    (congrArg (fun t => t.app (op ⦋0⦌) (arrowVertex u))
      (compSecond_app_comp_fst (arrowsLevel n)))

/-- The point under the long side. -/
theorem cellVertex_compComposite {t t' : (X.compSpace x y z).Obj}
    (u : ((X.compSpace x y z).homSpace t t').Obj) :
    cellVertex (objMap (homSpaceMap (X.compComposite x y z) t t') u) =
      ((X.curry.δ 1).app (arrowsLevel n)).app (op ⦋0⦌) (witnessCellVertex u) :=
  (congrArg (fun a => ((homSpaceArrow X x z).app (arrowsLevel n)).app (op ⦋0⦌) a)
      (arrowVertex_homSpaceMap (X.compComposite x y z) u)).trans
    (congrArg (fun t => t.app (op ⦋0⦌) (arrowVertex u))
      (compComposite_app_comp_fst (arrowsLevel n)))

/-- The point under the identity of an arrow is the degenerate one on its vertex. -/
theorem cellVertex_idHom (g : (X.homSpace x y).Obj) :
    cellVertex ((X.homSpace x y).idHom g) =
      ((X.curry _⦋1⦌).map (toZero (arrowsLevel n).unop).op).app (op ⦋0⦌) (arrowVertex g) := by
  have h := arrowVertex_idHom_eq_map (Y := X.homSpace x y) g
  refine (congrArg (fun a => ((homSpaceArrow X x y).app (arrowsLevel n)).app (op ⦋0⦌) a) h).trans ?_
  exact congrArg (fun t => t.app (op ⦋0⦌) g)
    ((homSpaceArrow X x y).naturality (toZero (arrowsLevel n).unop).op)

section Whiskering

include hX

/-- Composing with invertible arrows between arrows keeps the component. -/
theorem π₀_cellVertex_conj {g g' h h' : (X.homSpace x y).Obj}
    {u : ((X.homSpace x y).homSpace g g').Obj} {u' : ((X.homSpace x y).homSpace h h').Obj}
    (i : (hoCat.mk g : hoCat (X.homSpace x y)) ≅ hoCat.mk h)
    (j : (hoCat.mk h' : hoCat (X.homSpace x y)) ≅ hoCat.mk g')
    (e : hoCat.homMk u = i.hom ≫ hoCat.homMk u' ≫ j.hom) :
    SSet.π₀.mk (cellVertex u) = SSet.π₀.mk (cellVertex u') := by
  have hY := isCompleteNFoldSegal_homSpace hX x y
  have hS := (isCompleteSegalSpace_zeroSlice hY).1
  obtain ⟨a, ha⟩ := hoCat.exists_homMk_eq hS i.hom
  obtain ⟨b, hb⟩ := hoCat.exists_homMk_eq hS j.hom
  rw [← ha, ← hb] at e
  have : IsIso (hoCat.homMk a) := by rw [ha]; infer_instance
  have : IsIso (hoCat.homMk b) := by rw [hb]; infer_instance
  exact congrArg (SSet.mapπ₀ ((homSpaceArrow X x y).app (arrowsLevel n)))
    (π₀_arrowVertex_conj hY a u' b e)

/-- Over an invertible arrow, an invertible arrow between arrows lies under a degenerate one. -/
theorem exists_π₀_cellVertex_eq_σ (a : (X.homSpace x y).Obj) [IsIso (hoCat.homMk a)]
    {a' : (X.homSpace x y).Obj} (u : ((X.homSpace x y).homSpace a a').Obj)
    [IsIso (hoCat.homMk u)] :
    ∃ p : ((X.curry _⦋0⦌).obj (arrowsLevel n)) _⦋0⦌, SSet.π₀.mk (cellVertex u) =
      SSet.π₀.mk (((X.curry.σ 0).app (arrowsLevel n)).app (op ⦋0⦌) p) := by
  obtain ⟨q, hq⟩ := exists_π₀_arrowVertex_eq_σ hX a
  refine ⟨((X.curry _⦋0⦌).map (toZero (arrowsLevel n).unop).op).app (op ⦋0⦌) q, ?_⟩
  refine (π₀_cellVertex_conj hX (Iso.refl _) (asIso (hoCat.homMk u))
    (u' := (X.homSpace x y).idHom a) (by simp [hoCat.homMk_idHom])).trans ?_
  rw [cellVertex_idHom]
  refine (congrArg (SSet.mapπ₀ ((X.curry _⦋1⦌).map (toZero (arrowsLevel n).unop).op)) hq).trans ?_
  exact congrArg SSet.π₀.mk (congrArg (fun t => t.app (op ⦋0⦌) q)
    ((X.curry.σ 0).naturality (toZero (arrowsLevel n).unop).op)).symm

/-- An arrow between witnesses over given arrows between the two sides, and the long side. -/
theorem exists_witnessArrow {p p' : (X.homSpace x y).Obj} {q q' : (X.homSpace y z).Obj}
    (φ : (hoCat.mk p : hoCat (X.homSpace x y)) ⟶ hoCat.mk p')
    (ψ : (hoCat.mk q : hoCat (X.homSpace y z)) ⟶ hoCat.mk q') {c c' : (X.homSpace x z).Obj}
    (w : ((X.homSpace x z).homSpace c c').Obj)
    (e : hoCat.mk c ≅ (compFunctor hX x y z).obj (hoCat.mk p, hoCat.mk q))
    (e' : hoCat.mk c' ≅ (compFunctor hX x y z).obj (hoCat.mk p', hoCat.mk q'))
    (h : hoCat.homMk w = e.hom ≫ (compFunctor hX x y z).map (Prod.mkHom φ ψ) ≫ e'.inv) :
    ∃ (t t' : (X.compSpace x y z).Obj) (u : ((X.compSpace x y z).homSpace t t').Obj)
      (i : (hoCat.mk (objMap (X.compFirst x y z) t) : hoCat (X.homSpace x y)) ≅ hoCat.mk p)
      (i' : (hoCat.mk (objMap (X.compFirst x y z) t') : hoCat (X.homSpace x y)) ≅ hoCat.mk p')
      (j : (hoCat.mk (objMap (X.compSecond x y z) t) : hoCat (X.homSpace y z)) ≅ hoCat.mk q)
      (j' : (hoCat.mk (objMap (X.compSecond x y z) t') : hoCat (X.homSpace y z)) ≅ hoCat.mk q'),
      hoCat.homMk (objMap (homSpaceMap (X.compFirst x y z) t t') u) = i.hom ≫ φ ≫ i'.inv ∧
      hoCat.homMk (objMap (homSpaceMap (X.compSecond x y z) t t') u) = j.hom ≫ ψ ≫ j'.inv ∧
      SSet.π₀.mk (cellVertex w) =
        SSet.π₀.mk (cellVertex (objMap (homSpaceMap (X.compComposite x y z) t t') u)) := by
  let Q := Functor.prod' (hoCat.map (X.compFirst x y z)) (hoCat.map (X.compSecond x y z))
  have := isEquivalence_sidesFunctor hX x y z
  obtain ⟨t, ht⟩ := hoCat.mk_bijective.2 (Q.objPreimage (hoCat.mk p, hoCat.mk q))
  obtain ⟨t', ht'⟩ := hoCat.mk_bijective.2 (Q.objPreimage (hoCat.mk p', hoCat.mk q'))
  let I : Q.obj (hoCat.mk t) ≅ (hoCat.mk p, hoCat.mk q) :=
    Q.mapIso (eqToIso ht) ≪≫ Q.objObjPreimageIso _
  let I' : Q.obj (hoCat.mk t') ≅ (hoCat.mk p', hoCat.mk q') :=
    Q.mapIso (eqToIso ht') ≪≫ Q.objObjPreimageIso _
  obtain ⟨f, hf⟩ := Q.map_surjective (I.hom ≫ Prod.mkHom φ ψ ≫ I'.inv)
  obtain ⟨u, rfl⟩ := hoCat.exists_homMk_eq (isCompleteSegalSpace_zeroSlice
    (isCompleteNFoldSegal_compSpace hX x y z)).1 f
  refine ⟨t, t', u, (CategoryTheory.Prod.fst _ _).mapIso I, (CategoryTheory.Prod.fst _ _).mapIso I',
    (CategoryTheory.Prod.snd _ _).mapIso I, (CategoryTheory.Prod.snd _ _).mapIso I',
    (hoCat.map_map_homMk (X.compFirst x y z) u).symm.trans (congrArg (fun r => r.1) hf),
    (hoCat.map_map_homMk (X.compSecond x y z) u).symm.trans (congrArg (fun r => r.2) hf), ?_⟩
  let F := compFunctor hX x y z
  let α := compFunctorIso hX x y z
  refine π₀_cellVertex_conj hX (e ≪≫ F.mapIso I.symm ≪≫ α.app _)
    ((α.app _).symm ≪≫ F.mapIso I' ≪≫ e'.symm) ?_
  refine h.trans (Eq.trans ?_ (congrArg (fun r => _ ≫ r ≫ _)
    (hoCat.map_map_homMk (X.compComposite x y z) u)))
  refine conj_eq_of_natural e e' (F.mapIso I) (F.mapIso I') (α.app _) (α.app _) _ _ ?_
  have nat : F.map (Q.map (hoCat.homMk u)) ≫ (α.app (hoCat.mk t')).hom =
      (α.app (hoCat.mk t)).hom ≫ (hoCat.map (X.compComposite x y z)).map (hoCat.homMk u) :=
    α.hom.naturality (hoCat.homMk u)
  rw [hf, F.map_comp, F.map_comp] at nat
  exact nat

/-- Whiskering on the left by an invertible arrow keeps the component. -/
theorem π₀_cellVertex_compFunctor_left {p p' : (X.homSpace x y).Obj} [IsIso (hoCat.homMk p)]
    (φ : (hoCat.mk p : hoCat (X.homSpace x y)) ⟶ hoCat.mk p') [IsIso φ]
    {q q' : (X.homSpace y z).Obj} (v : ((X.homSpace y z).homSpace q q').Obj)
    {c c' : (X.homSpace x z).Obj} (w : ((X.homSpace x z).homSpace c c').Obj)
    (e : hoCat.mk c ≅ (compFunctor hX x y z).obj (hoCat.mk p, hoCat.mk q))
    (e' : hoCat.mk c' ≅ (compFunctor hX x y z).obj (hoCat.mk p', hoCat.mk q'))
    (h : hoCat.homMk w = e.hom ≫ (compFunctor hX x y z).map (Prod.mkHom φ (hoCat.homMk v)) ≫
      e'.inv) :
    SSet.π₀.mk (cellVertex w) = SSet.π₀.mk (cellVertex v) := by
  obtain ⟨t, t', u, i, i', j, j', h₁, h₂, h₃⟩ := exists_witnessArrow hX φ _ w e e' h
  have : IsIso (hoCat.homMk (objMap (X.compFirst x y z) t)) := by
    rw [hoCat.homMk_eq_of_isEquivalentObj
      (isEquivalentObj_of_hoCat_iso (isCompleteNFoldSegal_homSpace hX x y) i)]
    infer_instance
  have : IsIso (hoCat.homMk (objMap (homSpaceMap (X.compFirst x y z) t t') u)) := by
    rw [h₁]; infer_instance
  obtain ⟨d, hd⟩ := exists_π₀_cellVertex_eq_σ hX (objMap (X.compFirst x y z) t)
    (objMap (homSpaceMap (X.compFirst x y z) t t') u)
  refine h₃.trans (Eq.trans ?_ (π₀_cellVertex_conj hX j j'.symm h₂))
  rw [cellVertex_compComposite, cellVertex_compSecond]
  rw [cellVertex_compFirst] at hd
  exact π₀_δ_one_eq_δ_zero (Z := X.curry ⋙ (evaluation _ _).obj (arrowsLevel n))
    (hX.1.1.isSegalSpace_curry_comp_evaluation _) (witnessCellVertex u) hd

/-- Whiskering on the right by an invertible arrow keeps the component. -/
theorem π₀_cellVertex_compFunctor_right {p p' : (X.homSpace x y).Obj}
    (v : ((X.homSpace x y).homSpace p p').Obj) {q q' : (X.homSpace y z).Obj}
    [IsIso (hoCat.homMk q)]
    (ψ : (hoCat.mk q : hoCat (X.homSpace y z)) ⟶ hoCat.mk q') [IsIso ψ]
    {c c' : (X.homSpace x z).Obj} (w : ((X.homSpace x z).homSpace c c').Obj)
    (e : hoCat.mk c ≅ (compFunctor hX x y z).obj (hoCat.mk p, hoCat.mk q))
    (e' : hoCat.mk c' ≅ (compFunctor hX x y z).obj (hoCat.mk p', hoCat.mk q'))
    (h : hoCat.homMk w = e.hom ≫ (compFunctor hX x y z).map (Prod.mkHom (hoCat.homMk v) ψ) ≫
      e'.inv) :
    SSet.π₀.mk (cellVertex w) = SSet.π₀.mk (cellVertex v) := by
  obtain ⟨t, t', u, i, i', j, j', h₁, h₂, h₃⟩ := exists_witnessArrow hX _ ψ w e e' h
  have : IsIso (hoCat.homMk (objMap (X.compSecond x y z) t)) := by
    rw [hoCat.homMk_eq_of_isEquivalentObj
      (isEquivalentObj_of_hoCat_iso (isCompleteNFoldSegal_homSpace hX y z) j)]
    infer_instance
  have : IsIso (hoCat.homMk (objMap (homSpaceMap (X.compSecond x y z) t t') u)) := by
    rw [h₂]; infer_instance
  obtain ⟨d, hd⟩ := exists_π₀_cellVertex_eq_σ hX (objMap (X.compSecond x y z) t)
    (objMap (homSpaceMap (X.compSecond x y z) t t') u)
  refine h₃.trans (Eq.trans ?_ (π₀_cellVertex_conj hX i i'.symm h₁))
  rw [cellVertex_compComposite, cellVertex_compFirst]
  rw [cellVertex_compSecond] at hd
  exact π₀_δ_one_eq_δ_two (Z := X.curry ⋙ (evaluation _ _).obj (arrowsLevel n))
    (hX.1.1.isSegalSpace_curry_comp_evaluation _) (witnessCellVertex u) hd

end Whiskering

variable {hX} {B : Type u'} [Bicategory.{w, w'} B] (C : Comparison hX B)
  [∀ x y, (C.hom x y).EssSurj]

/-- **An arrow between arrows that is a conjugate of a whiskered one is equivalent to it among
all arrows between arrows.** -/
theorem isEquivalentObj_arrowsOver_of_eq {x' y' : X.Obj} {g₁ g₂ : (X.homSpace x y).Obj}
    {g₁' g₂' : (X.homSpace x' y').Obj} (u : Bicategory.Equivalence (C.obj x') (C.obj x))
    (v : Bicategory.Equivalence (C.obj y') (C.obj y))
    (e₁ : (C.hom x y).obj (hoCat.mk g₁) ≅ u.inv ≫ (C.hom x' y').obj (hoCat.mk g₁') ≫ v.hom)
    (e₂ : (C.hom x y).obj (hoCat.mk g₂) ≅ u.inv ≫ (C.hom x' y').obj (hoCat.mk g₂') ≫ v.hom)
    (s : ((X.homSpace x y).homSpace g₁ g₂).Obj)
    (s' : ((X.homSpace x' y').homSpace g₁' g₂').Obj)
    (h : (C.hom x y).map (hoCat.homMk s) = e₁.hom ≫
      u.inv ◁ ((C.hom x' y').map (hoCat.homMk s') ▷ v.hom) ≫ e₂.inv) :
    IsEquivalentObj ((X.curry.obj (op ⦋1⦌)).curry.obj (op ⦋1⦌))
      (objMap (arrowsOver (homSpaceArrow X x y) g₁ g₂) s)
      (objMap (arrowsOver (homSpaceArrow X x' y') g₁' g₂') s') := by
  obtain ⟨-, a, _, ⟨ia⟩⟩ := exists_isIso_arrow C u
  obtain ⟨⟨b, _, ⟨ib⟩⟩, -⟩ := exists_isIso_arrow C v
  have := C.full
  have := C.faithful
  let K := compFunctor hX x x' y
  let K' := compFunctor hX x' y' y
  obtain ⟨c₁, hc₁⟩ := hoCat.mk_bijective.2 (K'.obj (hoCat.mk g₁', hoCat.mk b))
  obtain ⟨c₂, hc₂⟩ := hoCat.mk_bijective.2 (K'.obj (hoCat.mk g₂', hoCat.mk b))
  let j₁ := eqToIso hc₁
  let j₂ := eqToIso hc₂
  obtain ⟨s₁, hs₁⟩ := hoCat.exists_homMk_eq (isCompleteSegalSpace_zeroSlice
    (isCompleteNFoldSegal_homSpace hX x' y)).1
    (j₁.hom ≫ K'.map (Prod.mkHom (hoCat.homMk s') (𝟙 (hoCat.mk b))) ≫ j₂.inv)
  let f : ∀ {g : (X.homSpace x y).Obj} {g' : (X.homSpace x' y').Obj} {c : (X.homSpace x' y).Obj}
      (_ : (C.hom x y).obj (hoCat.mk g) ≅ u.inv ≫ (C.hom x' y').obj (hoCat.mk g') ≫ v.hom)
      (_ : (hoCat.mk c : hoCat (X.homSpace x' y)) ≅ K'.obj (hoCat.mk g', hoCat.mk b)),
      (C.hom x y).obj (hoCat.mk g) ≅ (C.hom x y).obj (K.obj (hoCat.mk a, hoCat.mk c)) :=
    fun e j => e ≪≫ whiskerRightIso ia.symm _ ≪≫
      whiskerLeftIso _ (whiskerLeftIso _ ib.symm ≪≫ (C.compIso _ _).symm ≪≫
        (C.hom x' y).mapIso j.symm) ≪≫ (C.compIso _ _).symm
  let k₁ := (C.hom x y).preimageIso (f e₁ j₁)
  let k₂ := (C.hom x y).preimageIso (f e₂ j₂)
  have hs : hoCat.homMk s =
      k₁.hom ≫ K.map (Prod.mkHom (𝟙 (hoCat.mk a)) (hoCat.homMk s₁)) ≫ k₂.inv := by
    apply (C.hom x y).map_injective
    have n₁ := C.compIso_natural (𝟙 (hoCat.mk a)) (hoCat.homMk s₁)
    have n₂ := C.compIso_natural (hoCat.homMk s') (𝟙 (hoCat.mk b))
    rw [← Iso.eq_comp_inv] at n₁ n₂
    simp only [Functor.map_comp, k₁, k₂, Functor.preimageIso_hom, Functor.preimageIso_inv,
      Functor.map_preimage]
    rw [h, whiskerLeft_whiskerRight_conj ia ((C.hom x' y').map (hoCat.homMk s')) ib, n₁, hs₁]
    simp only [Functor.map_comp]
    rw [n₂]
    simp [f]
  refine (isEquivalentObj_iff_of_isCompleteNFoldSegal (BrTensModel.isCompleteNFoldSegal_arrows
    (BrTensModel.isCompleteNFoldSegal_arrows hX ⦋1⦌) ⦋1⦌) _ _).2 ?_
  exact (π₀_cellVertex_compFunctor_left hX (𝟙 _) s₁ s k₁ k₂ hs).trans
    (π₀_cellVertex_compFunctor_right hX s' (𝟙 _) s₁ j₁ j₂ hs₁)

end BraidedDualizability.FFT

end
