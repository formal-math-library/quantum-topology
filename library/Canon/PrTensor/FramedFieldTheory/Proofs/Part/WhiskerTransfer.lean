/-
Cells between arrows moved along invertible arrows of their ends.
-/
import Canon.Lemmas.HigherCat.HomSpaceProduct
import Canon.Lemmas.HigherCat.TensorComplete
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.ArrowTransfer
import Canon.PrTensor.Presentation

/-!
# Cells between arrows moved along invertible arrows

In a complete fold Segal space a cell between two arrows with common ends gives, by whiskering
with an invertible arrow, a cell between two composites that lies in the same component among
all cells, and whose faces that are 2-morphisms have the whiskered classes.

* `BraidedDualizability.FFT.exists_whiskerLeft`, `BraidedDualizability.FFT.exists_whiskerRight`.
-/

universe v

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace BraidedDualizability.FFT

open HigherCat HigherCat.NUpleSimplicialSpace Reading
open TensorCat.TCPresentation (homSpaceArrow)
open PrTensor.BrTensPresentation (arrowsOver)

variable {n : ℕ}

/-- The arrow under the image of a cell of a space of arrows. -/
theorem homSpaceArrow_homSpaceMap {Y Z : NUpleSimplicialSpace.{v} (n + 1)} (φ : Y ⟶ Z)
    {p q : Y.Obj} {K : (Fin n → SimplexCategory)ᵒᵖ} (u : ((Y.homSpace p q).obj K) _⦋0⦌) :
    ((homSpaceArrow Z (objMap φ p) (objMap φ q)).app K).app (op ⦋0⦌)
        (((homSpaceMap φ p q).app K).app (op ⦋0⦌) u) =
      (((curryMap φ).app (op ⦋1⦌)).app K).app (op ⦋0⦌)
        (((homSpaceArrow Y p q).app K).app (op ⦋0⦌) u) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    (homSpaceMapOfEq_comp_fst φ (x := p) (y := q) rfl rfl) K) (op ⦋0⦌)) u

/-- The arrow under a degenerate identity arrow is the degenerate object. -/
theorem homSpaceArrow_degen_idHom {Y : NUpleSimplicialSpace.{v} (n + 1)} (a : Y.Obj)
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    ((homSpaceArrow Y a a).app K).app (op ⦋0⦌) ((degen (Y.homSpace a a) K).app (op ⦋0⦌)
        (Y.idHom a)) =
      (degen Y (op ((consFunctor n).obj (⦋1⦌, K.unop)))).app (op ⦋0⦌) a := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    ((homSpaceArrow Y a a).naturality (toZero K.unop).op) (op ⦋0⦌)) (Y.idHom a)).trans ?_
  refine (congrArg (fun v => ((Y.curry.obj (op ⦋1⦌)).map (toZero K.unop).op).app (op ⦋0⦌) v)
    (arrowVertex_idHom a)).trans ?_
  have e : ((Y.objPoint a).app (op (zeroIndex n))).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 Δ[0])) =
      (Y.map (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op).app (op ⦋0⦌) a := by
    exact const_app_vertex _ _
  rw [e]
  change (Y.map _).app (op ⦋0⦌) ((Y.map _).app (op ⦋0⦌) ((Y.map _).app (op ⦋0⦌) a)) = _
  rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, ← Y.map_comp, ← Y.map_comp]
  exact congrArg (fun f => (Y.map f).app (op ⦋0⦌) a)
    (Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _))

/-- The class of a face that is an arrow of a cell of a space of arrows. -/
noncomputable abbrev faceClass (Y : NUpleSimplicialSpace.{v} (n + 1)) {p q : Y.Obj}
    {K : (Fin n → SimplexCategory)ᵒᵖ} (φ : K ⟶ op (zeroIndex n))
    (u : ((Y.homSpace p q).obj K) _⦋0⦌) : hoCat.mk p ⟶ hoCat.mk q :=
  hoCat.homMk (((Y.homSpace p q).map φ).app (op ⦋0⦌) u)

/-- Faces that are arrows map to the faces of the image. -/
theorem map_faceClass {Y Z : NUpleSimplicialSpace.{v} (n + 1)} (m : Y ⟶ Z) {p q : Y.Obj}
    {K : (Fin n → SimplexCategory)ᵒᵖ} (φ : K ⟶ op (zeroIndex n))
    (u : ((Y.homSpace p q).obj K) _⦋0⦌) :
    (hoCat.map m).map (faceClass Y φ u) =
      faceClass Z φ (((homSpaceMap m p q).app K).app (op ⦋0⦌) u) :=
  (hoCat.map_map_homMk m _).trans (congrArg hoCat.homMk (ConcreteCategory.congr_hom
    (NatTrans.congr_app ((homSpaceMap m p q).naturality φ) (op ⦋0⦌)) u))

/-- Faces that are arrows of the image along a composite. -/
theorem faceClass_comp {Y Y' Z : NUpleSimplicialSpace.{v} (n + 1)} (m : Y ⟶ Y') (m' : Y' ⟶ Z)
    {p q : Y.Obj} {K : (Fin n → SimplexCategory)ᵒᵖ} (φ : K ⟶ op (zeroIndex n))
    (u : ((Y.homSpace p q).obj K) _⦋0⦌) :
    (hoCat.map (m ≫ m')).map (faceClass Y φ u) =
      (hoCat.map m').map (faceClass Y' φ (((homSpaceMap m p q).app K).app (op ⦋0⦌) u)) := by
  rw [map_faceClass, map_faceClass, homSpaceMap_comp]
  rfl

/-- A pair of cells, each between two arrows, lifted along a levelwise weak equivalence onto a
product of complete spaces, up to isomorphisms of the ends. -/
theorem exists_pairCell {S A B : NUpleSimplicialSpace.{v} (n + 1)}
    (kS : ∀ M, SSet.KanComplex (S.obj M)) (hA : IsCompleteNFoldSegal A)
    (hB : IsCompleteNFoldSegal B) (E : S ⟶ A ⊗ B) (hE : ∀ M, IsWeakEquivalence (E.app M))
    {p p' : A.Obj} {q q' : B.Obj} {K : (Fin n → SimplexCategory)ᵒᵖ}
    (u : ((A.homSpace p p').obj K) _⦋0⦌) (v : ((B.homSpace q q').obj K) _⦋0⦌) :
    ∃ (f g : S.Obj) (t : ((S.homSpace f g).obj K) _⦋0⦌)
      (α₁ : hoCat.mk (X := A) (objMap (E ≫ fst A B) f) ≅ hoCat.mk (X := A) p)
      (α₂ : hoCat.mk (X := B) (objMap (E ≫ snd A B) f) ≅ hoCat.mk (X := B) q)
      (β₁ : hoCat.mk (X := A) p' ≅ hoCat.mk (X := A) (objMap (E ≫ fst A B) g))
      (β₂ : hoCat.mk (X := B) q' ≅ hoCat.mk (X := B) (objMap (E ≫ snd A B) g)),
      SSet.π₀.mk (((arrowsOver (E ≫ fst A B) f g).app K).app (op ⦋0⦌) t) =
        SSet.π₀.mk (((homSpaceArrow A p p').app K).app (op ⦋0⦌) u) ∧
      SSet.π₀.mk (((arrowsOver (E ≫ snd A B) f g).app K).app (op ⦋0⦌) t) =
        SSet.π₀.mk (((homSpaceArrow B q q').app K).app (op ⦋0⦌) v) ∧
      ∀ φ : K ⟶ op (zeroIndex n),
        (hoCat.map (E ≫ fst A B)).map (faceClass S φ t) =
            α₁.hom ≫ faceClass A φ u ≫ β₁.hom ∧
          (hoCat.map (E ≫ snd A B)).map (faceClass S φ t) =
            α₂.hom ≫ faceClass B φ v ≫ β₂.hom := by
  have cP : IsCompleteNFoldSegal (A ⊗ B) := hA.tensor hB
  have kP : ∀ M, SSet.KanComplex ((A ⊗ B).obj M) := cP.1.kanComplex_level
  have ends : ∀ (a : A.Obj) (b : B.Obj), ∃ f : S.Obj,
      Nonempty (hoCat.mk (X := A ⊗ B) (objMap E f) ≅ hoCat.mk (X := A ⊗ B) (a, b)) :=
    fun a b => by
    obtain ⟨c, hc⟩ := (hE (op (zeroIndex (n + 1)))).bijective_mapπ₀.2
      (SSet.π₀.mk (X := (A ⊗ B).obj _) (a, b))
    obtain ⟨f, rfl⟩ := SSet.π₀.mk_surjective c
    rw [SSet.mapπ₀_mk] at hc
    have := kP (op (zeroIndex (n + 1)))
    exact ⟨f, hoCat.nonempty_iso_of_edge (nonempty_edge_of_π₀_mk_eq _ hc).some⟩
  obtain ⟨f, ⟨α⟩⟩ := ends p q
  obtain ⟨g, ⟨β⟩⟩ := ends p' q'
  let P : (A ⊗ B).Obj := (p, q)
  let P' : (A ⊗ B).Obj := (p', q')
  let l := lift ((homSpaceMap (fst A B) P P').app K) ((homSpaceMap (snd A B) P P').app K)
  have : IsIso l := isIso_lift_homSpaceMap_app _ _ (isIso_lift_fst_snd_app A B) _ _ _
  let uv : ((A.homSpace (objMap (fst A B) P) (objMap (fst A B) P')).obj K ⊗
      (B.homSpace (objMap (snd A B) P) (objMap (snd A B) P')).obj K) _⦋0⦌ := (u, v)
  let w : (((A ⊗ B).homSpace P P').obj K) _⦋0⦌ := (inv l).app (op ⦋0⦌) uv
  have hw : l.app (op ⦋0⦌) w = uv :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id l) (op ⦋0⦌)) uv
  have hw₁ : ((homSpaceMap (fst A B) P P').app K).app (op ⦋0⦌) w = u := congrArg Prod.fst hw
  have hw₂ : ((homSpaceMap (snd A B) P P').app K).app (op ⦋0⦌) w = v := congrArg Prod.snd hw
  obtain ⟨w', hw', cw⟩ := exists_conj cP α w β.symm
  have hm := isWeakEquivalence_homSpaceMapOfEq_app E (x := f) (x' := g) rfl rfl kS kP hE K
  rw [homSpaceMapOfEq_rfl] at hm
  obtain ⟨c, hc⟩ := hm.bijective_mapπ₀.2 (SSet.π₀.mk w')
  obtain ⟨t, rfl⟩ := SSet.π₀.mk_surjective c
  rw [SSet.mapπ₀_mk] at hc
  have hE' : SSet.π₀.mk ((((curryMap E).app (op ⦋1⦌)).app K).app (op ⦋0⦌)
        (((homSpaceArrow S f g).app K).app (op ⦋0⦌) t)) =
      SSet.π₀.mk (((homSpaceArrow (A ⊗ B) P P').app K).app (op ⦋0⦌) w) := by
    rw [← homSpaceArrow_homSpaceMap]
    exact ((SSet.mapπ₀_mk _ _).symm.trans ((congrArg (SSet.mapπ₀ _) hc).trans
      (SSet.mapπ₀_mk _ _))).trans hw'
  refine ⟨f, g, t, (hoCat.map (fst A B)).mapIso α, (hoCat.map (snd A B)).mapIso α,
    (hoCat.map (fst A B)).mapIso β.symm, (hoCat.map (snd A B)).mapIso β.symm, ?_, ?_, fun φ => ?_⟩
  · refine (congrArg (fun m => SSet.π₀.mk (((NatTrans.app m (op ⦋1⦌)).app K).app (op ⦋0⦌)
      (((homSpaceArrow S f g).app K).app (op ⦋0⦌) t))) (curryMap_comp E (fst A B))).trans ?_
    let m := ((curryMap (fst A B)).app (op ⦋1⦌)).app K
    refine ((SSet.mapπ₀_mk m _).symm.trans ((congrArg (SSet.mapπ₀ m) hE').trans
      (SSet.mapπ₀_mk m _))).trans (congrArg SSet.π₀.mk ?_)
    exact (homSpaceArrow_homSpaceMap (fst A B) w).symm.trans
      (congrArg (fun r => ((homSpaceArrow A p p').app K).app (op ⦋0⦌) r) hw₁)
  · refine (congrArg (fun m => SSet.π₀.mk (((NatTrans.app m (op ⦋1⦌)).app K).app (op ⦋0⦌)
      (((homSpaceArrow S f g).app K).app (op ⦋0⦌) t))) (curryMap_comp E (snd A B))).trans ?_
    let m := ((curryMap (snd A B)).app (op ⦋1⦌)).app K
    refine ((SSet.mapπ₀_mk m _).symm.trans ((congrArg (SSet.mapπ₀ m) hE').trans
      (SSet.mapπ₀_mk m _))).trans (congrArg SSet.π₀.mk ?_)
    exact (homSpaceArrow_homSpaceMap (snd A B) w).symm.trans
      (congrArg (fun r => ((homSpaceArrow B q q').app K).app (op ⦋0⦌) r) hw₂)
  · have side : ∀ {H : NUpleSimplicialSpace.{v} (n + 1)} (p₀ : A ⊗ B ⟶ H),
        (hoCat.map (E ≫ p₀)).map (faceClass S φ t) =
          (hoCat.map p₀).map α.hom ≫
            faceClass H φ (((homSpaceMap p₀ P P').app K).app (op ⦋0⦌) w) ≫
              (hoCat.map p₀).map β.inv := by
      intro H p₀
      have h : faceClass (A ⊗ B) φ (((homSpaceMap E f g).app K).app (op ⦋0⦌) t) =
          α.hom ≫ faceClass (A ⊗ B) φ w ≫ β.inv := (homMk_map_congr cP hc φ).trans (cw φ)
      refine (faceClass_comp E p₀ φ t).trans ((congrArg (hoCat.map p₀).map h).trans ?_)
      refine ((hoCat.map p₀).map_comp _ _).trans (congrArg ((hoCat.map p₀).map α.hom ≫ ·) ?_)
      exact ((hoCat.map p₀).map_comp _ _).trans
        (congrArg (· ≫ (hoCat.map p₀).map β.inv) (map_faceClass p₀ φ w))
    have h₁ := side (fst A B)
    have h₂ := side (snd A B)
    rw [hw₁] at h₁
    rw [hw₂] at h₂
    exact ⟨h₁, h₂⟩

variable {X : NUpleSimplicialSpace.{v} (n + 2)} (hX : IsCompleteNFoldSegal X) {x y z : X.Obj}
  {K : (Fin n → SimplexCategory)ᵒᵖ}

include hX

/-- A pair of cells between pairs of composable arrows gives a cell of witnesses, with the
composite classes on its long side. -/
theorem exists_witnessCell {p p' : (X.homSpace x y).Obj} {q q' : (X.homSpace y z).Obj}
    (u : (((X.homSpace x y).homSpace p p').obj K) _⦋0⦌)
    (v : (((X.homSpace y z).homSpace q q').obj K) _⦋0⦌) :
    ∃ (f g : (X.compSpace x y z).Obj)
      (t : (((X.compSpace x y z).homSpace f g).obj K) _⦋0⦌)
      (γ : (compFunctor hX x y z).obj
          (hoCat.mk (X := X.homSpace x y) p, hoCat.mk (X := X.homSpace y z) q) ≅
        hoCat.mk (X := X.homSpace x z) (objMap (X.compComposite x y z) f))
      (δ : (compFunctor hX x y z).obj
          (hoCat.mk (X := X.homSpace x y) p', hoCat.mk (X := X.homSpace y z) q') ≅
        hoCat.mk (X := X.homSpace x z) (objMap (X.compComposite x y z) g)),
      SSet.π₀.mk (((arrowsOver (X.compFirst x y z) f g).app K).app (op ⦋0⦌) t) =
        SSet.π₀.mk (((homSpaceArrow (X.homSpace x y) p p').app K).app (op ⦋0⦌) u) ∧
      SSet.π₀.mk (((arrowsOver (X.compSecond x y z) f g).app K).app (op ⦋0⦌) t) =
        SSet.π₀.mk (((homSpaceArrow (X.homSpace y z) q q').app K).app (op ⦋0⦌) v) ∧
      ∀ φ : K ⟶ op (zeroIndex n),
        γ.hom ≫ faceClass (X.homSpace x z) φ
            (((homSpaceMap (X.compComposite x y z) f g).app K).app (op ⦋0⦌) t) =
          (compFunctor hX x y z).map (Prod.mkHom (faceClass (X.homSpace x y) φ u)
            (faceClass (X.homSpace y z) φ v)) ≫ δ.hom := by
  have key := exists_pairCell (hX.1.compSpace x y z).kanComplex_level
    (isCompleteNFoldSegal_homSpace hX x y) (isCompleteNFoldSegal_homSpace hX y z)
    (X.compEdges x y z) (isWeakEquivalence_compEdges hX x y z) u v
  rw [show X.compEdges x y z ≫ fst _ _ = X.compFirst x y z from lift_fst _ _,
    show X.compEdges x y z ≫ snd _ _ = X.compSecond x y z from lift_snd _ _] at key
  obtain ⟨f, g, t, α₁, α₂, β₁, β₂, h₁, h₂, hφ⟩ := key
  refine ⟨f, g, t,
    (compFunctor hX x y z).mapIso (α₁.symm.prod α₂.symm) ≪≫
      (compFunctorIso hX x y z).app (hoCat.mk f),
    (compFunctor hX x y z).mapIso (β₁.prod β₂) ≪≫ (compFunctorIso hX x y z).app (hoCat.mk g),
    h₁, h₂, fun φ => ?_⟩
  obtain ⟨e₁, e₂⟩ := hφ φ
  have nat := (compFunctorIso hX x y z).hom.naturality (faceClass (X.compSpace x y z) φ t)
  rw [← map_faceClass]
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) nat.symm).trans ?_)
  rw [Functor.comp_map, Functor.prod'_map]
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  refine congrArg (· ≫ _) ((((compFunctor hX x y z).map_comp _ _).symm.trans
    (Eq.trans ?_ ((compFunctor hX x y z).map_comp _ _))))
  exact congrArg (compFunctor hX x y z).map (Prod.ext
    ((congrArg (α₁.inv ≫ ·) e₁).trans (Iso.inv_hom_id_assoc _ _))
    ((congrArg (α₂.inv ≫ ·) e₂).trans (Iso.inv_hom_id_assoc _ _)))

/-- The component of the long side of a cell of witnesses with an invertible first side. -/
theorem π₀_arrowsOver_compComposite_left {a : (X.homSpace x y).Obj} [IsIso (hoCat.homMk a)]
    {f g : (X.compSpace x y z).Obj} (t : (((X.compSpace x y z).homSpace f g).obj K) _⦋0⦌)
    (h : SSet.π₀.mk (((arrowsOver (X.compFirst x y z) f g).app K).app (op ⦋0⦌) t) =
      SSet.π₀.mk (((homSpaceArrow (X.homSpace x y) a a).app K).app (op ⦋0⦌)
        ((degen ((X.homSpace x y).homSpace a a) K).app (op ⦋0⦌) ((X.homSpace x y).idHom a)))) :
    SSet.π₀.mk (((arrowsOver (homSpaceArrow X x z) (objMap (X.compComposite x y z) f)
        (objMap (X.compComposite x y z) g)).app K).app (op ⦋0⦌)
          (((homSpaceMap (X.compComposite x y z) f g).app K).app (op ⦋0⦌) t)) =
      SSet.π₀.mk (((homSpaceArrow X y z).app (op ((consFunctor n).obj (⦋1⦌, K.unop)))).app (op ⦋0⦌)
        (((arrowsOver (X.compSecond x y z) f g).app K).app (op ⦋0⦌) t)) := by
  obtain ⟨w, hw⟩ := exists_π₀_degen_eq_σ hX a (op ((consFunctor n).obj (⦋1⦌, K.unop)))
  rw [homSpaceArrow_degen_idHom] at h
  let m := (homSpaceArrow X x y).app (op ((consFunctor n).obj (⦋1⦌, K.unop)))
  have h' := ((SSet.mapπ₀_mk m _).symm.trans
    ((congrArg (SSet.mapπ₀ m) h).trans (SSet.mapπ₀_mk m _))).trans hw
  refine Eq.trans (congrArg SSet.π₀.mk ?_) (π₀_compComposite_eq_compSecond hX.1.1
    (K := op ((consFunctor n).obj (⦋1⦌, K.unop)))
    (((homSpaceArrow (X.compSpace x y z) f g).app K).app (op ⦋0⦌) t) h')
  exact congrArg
    (fun r => ((homSpaceArrow X x z).app (op ((consFunctor n).obj (⦋1⦌, K.unop)))).app (op ⦋0⦌) r)
    (homSpaceArrow_homSpaceMap (X.compComposite x y z) t)

/-- **A cell between two arrows whiskered on the left by an invertible arrow.** -/
theorem exists_whiskerLeft (a : (X.homSpace x y).Obj) [IsIso (hoCat.homMk a)]
    {c c' : (X.homSpace y z).Obj} (v : (((X.homSpace y z).homSpace c c').obj K) _⦋0⦌) :
    ∃ (d d' : (X.homSpace x z).Obj) (w : (((X.homSpace x z).homSpace d d').obj K) _⦋0⦌)
      (γ : (compFunctor hX x y z).obj
          (hoCat.mk (X := X.homSpace x y) a, hoCat.mk (X := X.homSpace y z) c) ≅
        hoCat.mk (X := X.homSpace x z) d)
      (δ : (compFunctor hX x y z).obj
          (hoCat.mk (X := X.homSpace x y) a, hoCat.mk (X := X.homSpace y z) c') ≅
        hoCat.mk (X := X.homSpace x z) d'),
      SSet.π₀.mk (((arrowsOver (homSpaceArrow X x z) d d').app K).app (op ⦋0⦌) w) =
        SSet.π₀.mk (((arrowsOver (homSpaceArrow X y z) c c').app K).app (op ⦋0⦌) v) ∧
      ∀ φ : K ⟶ op (zeroIndex n), γ.hom ≫ faceClass (X.homSpace x z) φ w =
        (compFunctor hX x y z).map (Prod.mkHom (𝟙 (hoCat.mk (X := X.homSpace x y) a))
          (faceClass (X.homSpace y z) φ v)) ≫ δ.hom := by
  obtain ⟨f, g, t, γ, δ, h₁, h₂, hφ⟩ := exists_witnessCell hX
    ((degen ((X.homSpace x y).homSpace a a) K).app (op ⦋0⦌) ((X.homSpace x y).idHom a)) v
  refine ⟨_, _, ((homSpaceMap (X.compComposite x y z) f g).app K).app (op ⦋0⦌) t, γ, δ, ?_,
    fun φ => ?_⟩
  · refine (π₀_arrowsOver_compComposite_left hX t h₁).trans ?_
    exact (SSet.mapπ₀_mk _ _).symm.trans ((congrArg (SSet.mapπ₀ _) h₂).trans (SSet.mapπ₀_mk _ _))
  · have h := hφ φ
    have e : faceClass (X.homSpace x y) φ
        ((degen ((X.homSpace x y).homSpace a a) K).app (op ⦋0⦌) ((X.homSpace x y).idHom a)) =
          𝟙 _ := (congrArg hoCat.homMk (map_degen_apply φ _)).trans (hoCat.homMk_idHom _)
    rwa [e] at h

/-- The component of the long side of a cell of witnesses with an invertible second side. -/
theorem π₀_arrowsOver_compComposite_right {b : (X.homSpace y z).Obj} [IsIso (hoCat.homMk b)]
    {f g : (X.compSpace x y z).Obj} (t : (((X.compSpace x y z).homSpace f g).obj K) _⦋0⦌)
    (h : SSet.π₀.mk (((arrowsOver (X.compSecond x y z) f g).app K).app (op ⦋0⦌) t) =
      SSet.π₀.mk (((homSpaceArrow (X.homSpace y z) b b).app K).app (op ⦋0⦌)
        ((degen ((X.homSpace y z).homSpace b b) K).app (op ⦋0⦌) ((X.homSpace y z).idHom b)))) :
    SSet.π₀.mk (((arrowsOver (homSpaceArrow X x z) (objMap (X.compComposite x y z) f)
        (objMap (X.compComposite x y z) g)).app K).app (op ⦋0⦌)
          (((homSpaceMap (X.compComposite x y z) f g).app K).app (op ⦋0⦌) t)) =
      SSet.π₀.mk (((homSpaceArrow X x y).app (op ((consFunctor n).obj (⦋1⦌, K.unop)))).app (op ⦋0⦌)
        (((arrowsOver (X.compFirst x y z) f g).app K).app (op ⦋0⦌) t)) := by
  obtain ⟨w, hw⟩ := exists_π₀_degen_eq_σ hX b (op ((consFunctor n).obj (⦋1⦌, K.unop)))
  rw [homSpaceArrow_degen_idHom] at h
  let m := (homSpaceArrow X y z).app (op ((consFunctor n).obj (⦋1⦌, K.unop)))
  have h' := ((SSet.mapπ₀_mk m _).symm.trans
    ((congrArg (SSet.mapπ₀ m) h).trans (SSet.mapπ₀_mk m _))).trans hw
  refine Eq.trans (congrArg SSet.π₀.mk ?_) (π₀_compComposite_eq_compFirst hX.1.1
    (K := op ((consFunctor n).obj (⦋1⦌, K.unop)))
    (((homSpaceArrow (X.compSpace x y z) f g).app K).app (op ⦋0⦌) t) h')
  exact congrArg
    (fun r => ((homSpaceArrow X x z).app (op ((consFunctor n).obj (⦋1⦌, K.unop)))).app (op ⦋0⦌) r)
    (homSpaceArrow_homSpaceMap (X.compComposite x y z) t)

/-- **A cell between two arrows whiskered on the right by an invertible arrow.** -/
theorem exists_whiskerRight {c c' : (X.homSpace x y).Obj}
    (v : (((X.homSpace x y).homSpace c c').obj K) _⦋0⦌) (b : (X.homSpace y z).Obj)
    [IsIso (hoCat.homMk b)] :
    ∃ (d d' : (X.homSpace x z).Obj) (w : (((X.homSpace x z).homSpace d d').obj K) _⦋0⦌)
      (γ : (compFunctor hX x y z).obj
          (hoCat.mk (X := X.homSpace x y) c, hoCat.mk (X := X.homSpace y z) b) ≅
        hoCat.mk (X := X.homSpace x z) d)
      (δ : (compFunctor hX x y z).obj
          (hoCat.mk (X := X.homSpace x y) c', hoCat.mk (X := X.homSpace y z) b) ≅
        hoCat.mk (X := X.homSpace x z) d'),
      SSet.π₀.mk (((arrowsOver (homSpaceArrow X x z) d d').app K).app (op ⦋0⦌) w) =
        SSet.π₀.mk (((arrowsOver (homSpaceArrow X x y) c c').app K).app (op ⦋0⦌) v) ∧
      ∀ φ : K ⟶ op (zeroIndex n), γ.hom ≫ faceClass (X.homSpace x z) φ w =
        (compFunctor hX x y z).map (Prod.mkHom (faceClass (X.homSpace x y) φ v)
          (𝟙 (hoCat.mk (X := X.homSpace y z) b))) ≫ δ.hom := by
  obtain ⟨f, g, t, γ, δ, h₁, h₂, hφ⟩ := exists_witnessCell hX v
    ((degen ((X.homSpace y z).homSpace b b) K).app (op ⦋0⦌) ((X.homSpace y z).idHom b))
  refine ⟨_, _, ((homSpaceMap (X.compComposite x y z) f g).app K).app (op ⦋0⦌) t, γ, δ, ?_,
    fun φ => ?_⟩
  · refine (π₀_arrowsOver_compComposite_right hX t h₂).trans ?_
    exact (SSet.mapπ₀_mk _ _).symm.trans ((congrArg (SSet.mapπ₀ _) h₁).trans (SSet.mapπ₀_mk _ _))
  · have h := hφ φ
    have e : faceClass (X.homSpace y z) φ
        ((degen ((X.homSpace y z).homSpace b b) K).app (op ⦋0⦌) ((X.homSpace y z).idHom b)) =
          𝟙 _ := (congrArg hoCat.homMk (map_degen_apply φ _)).trans (hoCat.homMk_idHom _)
    rwa [e] at h

end BraidedDualizability.FFT
