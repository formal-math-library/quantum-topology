/-
The fold of points, valid pointings and good 2-morphisms.
-/
import Canon.BraidedDualizability.Base.Proofs.Product
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.AdjointPairs
import Canon.Lemmas.BraidedDualizability.TensorFunctor
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.Chain
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PairImages
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.PairProducts
import Canon.PrTensor.Presentation.Proofs.DualLabels.PointProduct

/-!
# Products of pointed cells of a presented space

In a presented space `A` the product of two points is a point: the product clause of the
presentation carries the points of two objects to the point of their product, up to invertible
1-morphisms, and those at the unit move past the point. Hence, over a sub-4-category with the
closure laws, the fold of a 1-morphism out of the unit of `A⟨2⟩`, of a 2-morphism out of one and
of a 2-morphism between two of these is a point, valid or good as soon as both Segal images are.

* `BraidedDualizability.RigidField.isPoint_fold`: products of points.
* `BraidedDualizability.RigidField.isValid_fold`: products of valid pointings.
* `BraidedDualizability.RigidField.isGood_fold`: products of good 2-morphisms.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

noncomputable section

universe v u

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace PrTensor
open CobordismLow.DimensionTwo.DualPart
open Canon.Bridge.PrTensorCells
open TensorCat (foldMorphism)

namespace BraidedDualizability.FramedPart

open Reading

variable {n : ℕ}

/-- An invertible class of arrows gives an invertible 1-morphism. -/
theorem exists_invertible_markedHom {X : NUpleSimplicialSpace.{v} (n + 2)}
    (hX : IsCompleteNFoldSegal X) {x y : X.Obj} (i : hoCat.mk x ≅ hoCat.mk y) :
    ∃ a : (X.homSpace x y).Obj, hoCat.homMk a = i.hom ∧
      IsInvertible ((markedHom hX x y).obj (hoCat.mk a)) := by
  obtain ⟨a, ha⟩ := hoCat.exists_homMk_eq hX.1.isSegalSpace_zeroSlice i.hom
  obtain ⟨b, hb⟩ := hoCat.exists_homMk_eq hX.1.isSegalSpace_zeroSlice i.inv
  obtain ⟨η⟩ := nonempty_markedHom_comp_iso hX (a := a) (b := b) (c := X.idHom x)
    (by rw [ha, hb, Iso.hom_inv_id, hoCat.homMk_idHom])
  obtain ⟨ε⟩ := nonempty_markedHom_comp_iso hX (a := b) (b := a) (c := X.idHom y)
    (by rw [ha, hb, Iso.inv_hom_id, hoCat.homMk_idHom])
  obtain ⟨i'⟩ := nonempty_iso_id_markedHom_idHom hX x
  obtain ⟨j'⟩ := nonempty_iso_id_markedHom_idHom hX y
  exact ⟨a, ha, _, ⟨(η ≪≫ i').symm⟩, ⟨ε ≪≫ j'⟩⟩

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} (n + 2)} (hA : IsSymmetricMonoidal A)

/-- A square of the homotopy category gives one of the homotopy bicategory. -/
theorem exists_image_square (hC : ∀ m, IsCompleteNFoldSegal (A.obj m)) {m m' : SegalGamma}
    (φ : m ⟶ m') {t t' : (A.obj m).Obj} (u : ((A.obj m).homSpace t t').Obj)
    {x x' : (A.obj m').Obj} (α : (hoCat.map (A.map φ)).obj (hoCat.mk t) ≅ hoCat.mk x)
    (β : (hoCat.map (A.map φ)).obj (hoCat.mk t') ≅ hoCat.mk x')
    (g : ((A.obj m').homSpace x x').Obj)
    (h : (hoCat.map (A.map φ)).map (hoCat.homMk u) ≫ β.hom = α.hom ≫ hoCat.homMk g)
    (e : (gammaMarkMap hA φ).obj (markedObj (hC m) t) = markedObj (hC m') (objMap (A.map φ) t))
    (e' : (gammaMarkMap hA φ).obj (markedObj (hC m) t') =
      markedObj (hC m') (objMap (A.map φ) t')) :
    ∃ (j : markedObj (hC m') (objMap (A.map φ) t) ⟶ markedObj (hC m') x)
      (j' : markedObj (hC m') (objMap (A.map φ) t') ⟶ markedObj (hC m') x'),
      IsInvertible j ∧ IsInvertible j' ∧
        Nonempty ((imageHom (gammaMarkMap hA φ) e e').obj
            ((markedHom (hC m) t t').obj (hoCat.mk u)) ≫ j' ≅
          j ≫ (markedHom (hC m') x x').obj (hoCat.mk g)) := by
  obtain ⟨a, ha, hia⟩ := exists_invertible_markedHom (hC m') (x := objMap (A.map φ) t) α
  obtain ⟨b, hb, hib⟩ := exists_invertible_markedHom (hC m') (x := objMap (A.map φ) t') β
  rw [hoCat.map_map_homMk] at h
  obtain ⟨c, hc⟩ := hoCat.exists_homMk_eq (hC m').1.isSegalSpace_zeroSlice
    (hoCat.homMk a ≫ hoCat.homMk g)
  obtain ⟨i⟩ := nonempty_markedHom_comp_iso (hC m') (a := a) (b := g) hc.symm
  obtain ⟨i'⟩ := nonempty_markedHom_comp_iso (hC m') (a := objMap (homSpaceMap (A.map φ) t t') u)
    (b := b) (c := c) (by rw [hb, hc, ha]; exact h)
  have he : (imageHom (gammaMarkMap hA φ) e e').obj ((markedHom (hC m) t t').obj (hoCat.mk u)) =
      (markedHom (hC m') _ _).obj (hoCat.mk (objMap (homSpaceMap (A.map φ) t t') u)) :=
    FFT.markedArr_ext (mapPoint_edge_markedHom (hC m) (hC m') (A.map φ) u)
  exact ⟨_, _, hia, hib, ⟨whiskerRightIso (eqToIso he) _ ≪≫ i' ≪≫ i.symm⟩⟩

/-- The image of a composite of two 1-morphisms. -/
theorem nonempty_image_comp_iso {m m' : SegalGamma} (φ : m ⟶ m') {a b c : gammaBicat hA m}
    {a' b' c' : gammaBicat hA m'} (ha : (gammaMarkMap hA φ).obj a = a')
    (hb : (gammaMarkMap hA φ).obj b = b') (hc : (gammaMarkMap hA φ).obj c = c') (f : a ⟶ b)
    (g : b ⟶ c) :
    Nonempty ((imageHom (gammaMarkMap hA φ) ha hc).obj (f ≫ g) ≅
      (imageHom (gammaMarkMap hA φ) ha hb).obj f ≫ (imageHom (gammaMarkMap hA φ) hb hc).obj g) := by
  obtain ⟨i⟩ := nonempty_imageHom_postcomp_iso (gammaMarkMap hA φ) ha hb hc g
  exact ⟨i.app f⟩

end BraidedDualizability.FramedPart

namespace BraidedDualizability.RigidField

open Reading LevelOne FramedPart

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  (P : BrTensPresentation (⊤ : SubBrTens k) A)

/-- The object over the unit in `A⟨1⟩`. -/
abbrev unitObject : gammaBicat P.symmetricMonoidal (1 : ℕ) :=
  labelObj P (markedComparison P.complete) (vectObj P (markedComparison P.complete))

variable {o₂ : gammaBicat P.symmetricMonoidal (2 : ℕ)}
  (ho : ∀ i, (gammaMarkMap P.symmetricMonoidal (SegalGamma.insertion i)).obj (unitObject P) = o₂)
  (y : gammaBicat P.symmetricMonoidal (2 : ℕ))

/-- The Segal images of the 1-morphisms out of the unit. -/
abbrev factorHom (i : Fin 2) : (o₂ ⟶ y) ⥤
    (unitObject P ⟶
      (gammaMarkMap P.symmetricMonoidal (SegalGamma.segalMorphism 2 i)).obj y) :=
  imageHom (gammaMarkMap P.symmetricMonoidal (SegalGamma.segalMorphism 2 i))
    ((obj_eq_of_insertion P.symmetricMonoidal ho).1 i) rfl

/-- The folds of the 1-morphisms out of the unit. -/
abbrev foldHom : (o₂ ⟶ y) ⥤
    (unitObject P ⟶ (gammaMarkMap P.symmetricMonoidal foldMorphism).obj y) :=
  imageHom (gammaMarkMap P.symmetricMonoidal foldMorphism)
    (obj_eq_of_insertion P.symmetricMonoidal ho).2 rfl

/-- With either factor fixed, the fold is composition with a 1-morphism. -/
theorem isComposedLeg_fold :
    IsComposedLeg P (markedComparison P.complete) (factorHom P ho y 0) (factorHom P ho y 1)
        (foldHom P ho y) ∧
      IsComposedLeg P (markedComparison P.complete) (factorHom P ho y 1) (factorHom P ho y 0)
        (foldHom P ho y) := by
  let hA := P.symmetricMonoidal
  obtain ⟨hs, hμ⟩ := obj_eq_of_insertion hA ho
  constructor
  · have : ((factorHom P ho y 0).prod' (factorHom P ho y 1)).IsEquivalence :=
      isEquivalence_imageHom_pair _ _ _ _ _ _ (isEquivalence_segalPair hA o₂ y)
    refine isComposedLeg_of_sections fun t₂ => ?_
    obtain ⟨ι, G, -, h₁, h₂, h₃⟩ := exists_section hA
      (SegalGamma.insertion_comp_segalMorphism_self 0)
      (SegalGamma.insertion_comp_segalMorphism_of_ne (by decide)) (insertion_comp_fold 0)
      (isEquivalence_segalPair hA) (ho 0) (hs 0) (hs 1) hμ rfl rfl rfl t₂
    exact ⟨ι, G, h₁, h₂, h₃⟩
  · have : ((factorHom P ho y 1).prod' (factorHom P ho y 0)).IsEquivalence :=
      isEquivalence_imageHom_pair _ _ _ _ _ _ (isEquivalence_segalPair_swap hA o₂ y)
    refine isComposedLeg_of_sections fun t₂ => ?_
    obtain ⟨ι, G, -, h₁, h₂, h₃⟩ := exists_section hA
      (SegalGamma.insertion_comp_segalMorphism_self 1)
      (SegalGamma.insertion_comp_segalMorphism_of_ne (by decide)) (insertion_comp_fold 1)
      (isEquivalence_segalPair_swap hA) (ho 1) (hs 1) (hs 0) hμ rfl rfl rfl t₂
    exact ⟨ι, G, h₁, h₂, h₃⟩

variable {P ho y} {R : SubBrTens k}

/-- **Products of points are points.** -/
theorem isPoint_fold {q : o₂ ⟶ y}
    (h₀ : IsPoint P (markedComparison P.complete) R ((factorHom P ho y 0).obj q))
    (h₁ : IsPoint P (markedComparison P.complete) R ((factorHom P ho y 1).obj q)) :
    IsPoint P (markedComparison P.complete) R ((foldHom P ho y).obj q) := by
  let hA := P.symmetricMonoidal
  obtain ⟨hs, hμ⟩ := obj_eq_of_insertion hA ho
  obtain ⟨b₀⟩ := h₀
  obtain ⟨b₁⟩ := h₁
  let X₀ : (⊤ : SubBrTens k).Obj := b₀.obj.val
  let X₁ : (⊤ : SubBrTens k).Obj := b₁.obj.val
  obtain ⟨Z, ⟨π⟩⟩ := exists_brProduct X₀.1 X₁.1
  let W : (⊤ : SubBrTens k).Obj := ⟨Z, trivial⟩
  let V : (⊤ : SubBrTens k).Obj := ⟨BrTensCat.vect k, trivial⟩
  obtain ⟨p⟩ := DualLabels.nonempty_product_point_point π (V := vectTensorProduct k)
  obtain ⟨t, a, b, c, hu, -⟩ := P.matchesProduct.1.2
  obtain ⟨u, hu₀, hu₁, hu₂⟩ := hu (τ := ⟨(V, V, V), vectTensorProduct k⟩)
    (τ' := ⟨(X₀, X₁, W), π⟩)
    ⟨(⟨algBack (Objects.point X₀.1), trivial⟩, ⟨algBack (Objects.point X₁.1), trivial⟩,
      ⟨algBack (Objects.point Z), trivial⟩), p⟩
  -- representatives
  obtain ⟨T, hT⟩ := hoCat.mk_bijective.2 (t ⟨(V, V, V), vectTensorProduct k⟩)
  obtain ⟨T', hT'⟩ := hoCat.mk_bijective.2 (t ⟨(X₀, X₁, W), π⟩)
  revert u
  generalize a ⟨(V, V, V), vectTensorProduct k⟩ = av, b ⟨(V, V, V), vectTensorProduct k⟩ = bv,
    c ⟨(V, V, V), vectTensorProduct k⟩ = cv, a ⟨(X₀, X₁, W), π⟩ = ax,
    b ⟨(X₀, X₁, W), π⟩ = bx, c ⟨(X₀, X₁, W), π⟩ = cx
  revert av bv cv ax bx cx
  rw [← hT, ← hT']
  intro av bv cv ax bx cx u hu₀ hu₁ hu₂
  obtain ⟨u, rfl⟩ := hoCat.exists_homMk_eq (P.complete_values (2 : ℕ)).1.isSegalSpace_zeroSlice u
  have obj : ∀ (φ : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)) z,
      (gammaMarkMap hA φ).obj (markedObj (P.complete_values (2 : ℕ)) z) =
        markedObj (P.complete_values (1 : ℕ)) (objMap (A.map φ) z) := fun φ z =>
    congrArg MarkedBicat.mk (mapPoint_levelObject (A.map φ) z)
  obtain ⟨j₀, j₀', hj₀, hj₀', ⟨i₀⟩⟩ := exists_image_square hA P.complete_values
    (SegalGamma.segalMorphism 2 0) u av ax _ hu₀ (obj _ _) (obj _ _)
  obtain ⟨j₁, j₁', hj₁, hj₁', ⟨i₁⟩⟩ := exists_image_square hA P.complete_values
    (SegalGamma.segalMorphism 2 1) u bv bx _ hu₁ (obj _ _) (obj _ _)
  obtain ⟨jμ, jμ', hjμ, hjμ', ⟨iμ⟩⟩ := exists_image_square hA P.complete_values
    foldMorphism u cv cx _ hu₂ (obj _ _) (obj _ _)
  obtain ⟨v₀, ⟨η₀⟩, ⟨ε₀⟩⟩ := hj₀
  obtain ⟨v₁, ⟨η₁⟩, ⟨ε₁⟩⟩ := hj₁
  obtain ⟨vμ', ⟨ημ'⟩, ⟨εμ'⟩⟩ := hjμ'
  -- the 1-morphisms at the two ends
  have hpair := isEquivalence_segalPair hA
  let To : gammaBicat hA (2 : ℕ) := markedObj (P.complete_values (2 : ℕ)) T
  let Tx : gammaBicat hA (2 : ℕ) := markedObj (P.complete_values (2 : ℕ)) T'
  let U : To ⟶ Tx := (markedHom (P.complete_values (2 : ℕ)) T T').obj (hoCat.mk u)
  have := hpair o₂ To
  obtain ⟨J, ⟨iJ⟩⟩ := exists_imageHom_pair_iso _ _ (hs 0) (obj _ T) (hs 1) (obj _ T)
    (hpair o₂ To).essSurj v₀ v₁
  obtain ⟨K, ⟨iK⟩⟩ := exists_imageHom_pair_iso _ _ (obj (SegalGamma.segalMorphism 2 0) T') rfl
    (obj (SegalGamma.segalMorphism 2 1) T') rfl (hpair Tx y).essSurj (j₀' ≫ b₀.equiv.hom)
    (j₁' ≫ b₁.equiv.hom)
  let J₀ := (CategoryTheory.Prod.fst _ _).mapIso iJ
  let J₁ := (CategoryTheory.Prod.snd _ _).mapIso iJ
  let K₀ := (CategoryTheory.Prod.fst _ _).mapIso iK
  let K₁ := (CategoryTheory.Prod.snd _ _).mapIso iK
  have hJ : IsInvertible J := by
    refine isInvertible_of_images _ _ hpair ((isInvertible_imageHom_iff _ (hs 0) (obj _ T) J).1 ?_)
      ((isInvertible_imageHom_iff _ (hs 1) (obj _ T) J).1 ?_)
    · exact IsInvertible.of_iso ⟨j₀, ⟨ε₀.symm⟩, ⟨η₀.symm⟩⟩ J₀.symm
    · exact IsInvertible.of_iso ⟨j₁, ⟨ε₁.symm⟩, ⟨η₁.symm⟩⟩ J₁.symm
  have hK : IsInvertible K := by
    refine isInvertible_of_images _ _ hpair
      ((isInvertible_imageHom_iff _ (obj _ T') rfl K).1 ?_)
      ((isInvertible_imageHom_iff _ (obj _ T') rfl K).1 ?_)
    · exact (hj₀'.comp ⟨_, ⟨b₀.equiv.unit⟩, ⟨b₀.equiv.counit⟩⟩).of_iso K₀.symm
    · exact (hj₁'.comp ⟨_, ⟨b₁.equiv.unit⟩, ⟨b₁.equiv.counit⟩⟩).of_iso K₁.symm
  obtain ⟨c₀⟩ := nonempty_image_comp_iso hA _ (hs 0) (obj _ T) rfl J (U ≫ K)
  obtain ⟨d₀⟩ := nonempty_image_comp_iso hA _ (obj (SegalGamma.segalMorphism 2 0) T) (obj _ T')
    rfl U K
  obtain ⟨c₁⟩ := nonempty_image_comp_iso hA _ (hs 1) (obj _ T) rfl J (U ≫ K)
  obtain ⟨d₁⟩ := nonempty_image_comp_iso hA _ (obj (SegalGamma.segalMorphism 2 1) T) (obj _ T')
    rfl U K
  obtain ⟨cμ⟩ := nonempty_image_comp_iso hA _ hμ (obj _ T) rfl J (U ≫ K)
  obtain ⟨dμ⟩ := nonempty_image_comp_iso hA _ (obj foldMorphism T) (obj _ T') rfl U K
  have : ((factorHom P ho y 0).prod' (factorHom P ho y 1)).IsEquivalence :=
    isEquivalence_imageHom_pair _ _ _ _ _ _ (hpair o₂ y)
  let E : J ≫ U ≫ K ≅ q := ((factorHom P ho y 0).prod' (factorHom P ho y 1)).preimageIso
    ((c₀ ≪≫ whiskerLeftIso _ (d₀ ≪≫ whiskerLeftIso _ K₀ ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso i₀ _ ≪≫ α_ _ _ _) ≪≫ whiskerRightIso J₀ _ ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso ε₀ _ ≪≫ λ_ _ ≪≫ b₀.iso).prod
      (c₁ ≪≫ whiskerLeftIso _ (d₁ ≪≫ whiskerLeftIso _ K₁ ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso i₁ _ ≪≫ α_ _ _ _) ≪≫ whiskerRightIso J₁ _ ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso ε₁ _ ≪≫ λ_ _ ≪≫ b₁.iso))
  let Jμ := (imageHom (gammaMarkMap hA foldMorphism) hμ (obj _ T)).obj J
  let Kμ := (imageHom (gammaMarkMap hA foldMorphism) (obj _ T')
    (rfl : (gammaMarkMap hA foldMorphism).obj y = _)).obj K
  obtain ⟨E₀, hE₀, ⟨s⟩⟩ := exists_iso_comp_of_invertible hA ho
    ((isInvertible_imageHom _ hμ (obj _ T) hJ).comp hjμ)
    (labelHom P (markedComparison P.complete)
      (pointLabel P (markedComparison P.complete) ⟨W⟩))
  have hvμ' : IsInvertible vμ' := ⟨jμ', ⟨εμ'.symm⟩, ⟨ημ'.symm⟩⟩
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := hE₀.comp (IsInvertible.comp hvμ'
    (isInvertible_imageHom (gammaMarkMap hA foldMorphism) (obj _ T')
      (rfl : (gammaMarkMap hA foldMorphism).obj y = _) hK))
  exact ⟨{ obj := ⟨W⟩
           mem := R.obj_product π b₀.mem b₁.mem
           equiv := Bicategory.Equivalence.mkOfAdjointifyCounit η ε
           iso := (α_ _ E₀ (vμ' ≫ Kμ)).symm ≪≫ whiskerRightIso s.symm (vμ' ≫ Kμ) ≪≫
             whiskerRightIso (α_ Jμ jμ _ ≪≫ whiskerLeftIso Jμ iμ.symm) (vμ' ≫ Kμ) ≪≫
             α_ Jμ _ _ ≪≫ whiskerLeftIso Jμ (α_ _ jμ' _ ≪≫ whiskerLeftIso _ ((α_ jμ' vμ' Kμ).symm ≪≫
               whiskerRightIso ημ'.symm Kμ ≪≫ λ_ Kμ) ≪≫ dμ.symm) ≪≫ cμ.symm ≪≫
             (foldHom P ho y).mapIso E }⟩

/-- **Products of valid pointings are valid.** -/
theorem isValid_fold (hC : Closed P (markedComparison P.complete) R) {q t : o₂ ⟶ y} {π : q ⟶ t}
    (h₀ : IsValid P (markedComparison P.complete) R ((factorHom P ho y 0).map π))
    (h₁ : IsValid P (markedComparison P.complete) R ((factorHom P ho y 1).map π)) :
    IsValid P (markedComparison P.complete) R ((foldHom P ho y).map π) :=
  have : ((factorHom P ho y 0).prod' (factorHom P ho y 1)).IsEquivalence :=
    isEquivalence_imageHom_pair _ _ _ _ _ _ (isEquivalence_segalPair P.symmetricMonoidal o₂ y)
  isValid_product (isComposedLeg_fold P ho y).1 (isComposedLeg_fold P ho y).2 hC
    (isPoint_fold h₀.isPoint h₁.isPoint) h₀ h₁

/-- **Products of good 2-morphisms are good.** -/
theorem isGood_fold (hC : Closed P (markedComparison P.complete) R) {q t t' : o₂ ⟶ y}
    {π : q ⟶ t} {π' : q ⟶ t'} {μ : t ⟶ t'}
    (h₀ : IsGood P (markedComparison P.complete) R ((factorHom P ho y 0).map π)
      ((factorHom P ho y 0).map π') ((factorHom P ho y 0).map μ))
    (h₁ : IsGood P (markedComparison P.complete) R ((factorHom P ho y 1).map π)
      ((factorHom P ho y 1).map π') ((factorHom P ho y 1).map μ)) :
    IsGood P (markedComparison P.complete) R ((foldHom P ho y).map π) ((foldHom P ho y).map π')
      ((foldHom P ho y).map μ) :=
  have : ((factorHom P ho y 0).prod' (factorHom P ho y 1)).IsEquivalence :=
    isEquivalence_imageHom_pair _ _ _ _ _ _ (isEquivalence_segalPair P.symmetricMonoidal o₂ y)
  isGood_product (isComposedLeg_fold P ho y).1 (isComposedLeg_fold P ho y).2 hC
    (isPoint_fold h₀.source.isPoint h₁.source.isPoint) h₀.source.isPoint h₁.source.isPoint h₀ h₁

end BraidedDualizability.RigidField

end
