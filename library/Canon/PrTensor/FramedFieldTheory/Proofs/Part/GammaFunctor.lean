/-
Monoidal functors of maps of diagrams of categories over Segal's category.
-/
import Canon.Lemmas.HigherCat.GammaDiagramMonoidal
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Maps of Segal diagrams are monoidal at `⟨1⟩`

A natural transformation of diagrams of categories over Segal's category with invertible Segal
functors gives, at `⟨1⟩`, a monoidal functor: its comparisons fold one pair of morphisms on both
sides. Applied to the homotopy categories on points of a map of symmetric monoidal Segal spaces
it carries exact pairings and zigzags from the source to the target.

* `BraidedDualizability.FramedPart.tensorComparison`, `unitComparison`: the comparisons.
* `BraidedDualizability.FramedPart.monoidalGammaFunctor`: the monoidal structure.
-/

noncomputable section

universe v u

open CategoryTheory MonoidalCategory CategoryTheory.Prod HigherCat HigherCat.SegalDiagram

namespace BraidedDualizability.FramedPart

variable {P P' : SegalGamma ⥤ Cat.{v, u}} (α : P ⟶ P') {m k : ℕ}

/-- The functor of a map of diagrams at `⟨m⟩`. -/
abbrev gammaFunctor (m : ℕ) : gammaLevel P m ⥤ gammaLevel P' m :=
  (α.app m).toFunctor

/-- The functors of a map of diagrams commute with the maps of the diagrams. -/
theorem gammaFunctor_naturality (f : @Quiver.Hom SegalGamma _ m k) :
    gammaPr P f ⋙ gammaFunctor α k = gammaFunctor α m ⋙ gammaPr P' f :=
  congrArg Cat.Hom.toFunctor (α.naturality f)

/-- The image of an image is the image of the image. -/
theorem gammaFunctor_obj (f : @Quiver.Hom SegalGamma _ m k) (W : gammaLevel P m) :
    (gammaFunctor α k).obj ((gammaPr P f).obj W) =
      (gammaPr P' f).obj ((gammaFunctor α m).obj W) :=
  Functor.congr_obj (gammaFunctor_naturality α f) W

/-- The functors commute with images of morphisms. -/
theorem gammaFunctor_map (f : @Quiver.Hom SegalGamma _ m k) {W W' : gammaLevel P m}
    (φ : W ⟶ W') :
    (gammaFunctor α k).map ((gammaPr P f).map φ) = eqToHom (gammaFunctor_obj α f W) ≫
      (gammaPr P' f).map ((gammaFunctor α m).map φ) ≫
        eqToHom (gammaFunctor_obj α f W').symm :=
  Functor.congr_hom (gammaFunctor_naturality α f) φ

/-- A morphism into an image, carried to one into the image of the image. -/
abbrev carry {a : @Quiver.Hom SegalGamma _ m (1 : ℕ)} {W : gammaLevel P m} {x : gammaLevel P 1}
    (i : x ⟶ (gammaPr P a).obj W) :
    (gammaFunctor α 1).obj x ⟶ (gammaPr P' a).obj ((gammaFunctor α m).obj W) :=
  (gammaFunctor α 1).map i ≫ eqToHom (gammaFunctor_obj α a W)

/-- Carrying commutes with morphisms of objects over `⟨m⟩`. -/
theorem carry_comp_map {a : @Quiver.Hom SegalGamma _ m (1 : ℕ)} {W W' : gammaLevel P m}
    {x : gammaLevel P 1} (i : x ⟶ (gammaPr P a).obj W) (φ : W ⟶ W') :
    carry α (i ≫ (gammaPr P a).map φ) =
      carry α i ≫ (gammaPr P' a).map ((gammaFunctor α m).map φ) := by
  simp [carry, gammaFunctor_map]

variable (hP : SegalDiagram P) (hP' : SegalDiagram P')

section

variable {a b c : @Quiver.Hom SegalGamma _ m (1 : ℕ)}

/-- The folding of the images of two morphisms, at the image. -/
def imageFold (s : GammaSplit a b c) {W : gammaLevel P m} {x y : gammaLevel P 1}
    (ix : x ⟶ (gammaPr P a).obj W) (iy : y ⟶ (gammaPr P b).obj W) :
    hP'.tensorFunctor.obj ((gammaFunctor α 1).obj x, (gammaFunctor α 1).obj y) ⟶
      (gammaFunctor α 1).obj ((gammaPr P c).obj W) :=
  hP'.fold s (carry α ix) (carry α iy) ≫ eqToHom (gammaFunctor_obj α c W).symm

end

variable (x y : gammaLevel P 1)

/-- The comparison of the tensor products: both fold the lift of the pair. -/
def tensorComparison :
    hP'.tensorFunctor.obj ((gammaFunctor α 1).obj x, (gammaFunctor α 1).obj y) ≅
      (gammaFunctor α 1).obj (hP.tensorFunctor.obj (x, y)) :=
  hP'.foldIso split₂
      ((gammaFunctor α 1).mapIso (hP.fstIso x y) ≪≫ eqToIso (gammaFunctor_obj α _ _))
      ((gammaFunctor α 1).mapIso (hP.sndIso x y) ≪≫ eqToIso (gammaFunctor_obj α _ _)) ≪≫
    eqToIso (gammaFunctor_obj α gammaFold _).symm ≪≫
      ((gammaFunctor α 1).mapIso (hP.foldIso split₂ (hP.fstIso x y) (hP.sndIso x y))).symm

variable {x y}

/-- The comparison carries every folding to the folding of the images. -/
theorem tensorComparison_fold {a b c : @Quiver.Hom SegalGamma _ m (1 : ℕ)}
    (s : GammaSplit a b c) {W : gammaLevel P m} (ix : x ⟶ (gammaPr P a).obj W)
    (iy : y ⟶ (gammaPr P b).obj W) :
    (tensorComparison α hP hP' x y).hom ≫ (gammaFunctor α 1).map (hP.fold s ix iy) =
      imageFold α hP' s ix iy := by
  let jx := hP.fstIso x y
  let jy := hP.sndIso x y
  obtain ⟨φ, hφ, -⟩ := hP.existsUnique_map (W := hP.lift ![x, y])
    (W' := (gammaPr P s.map).obj W)
    (Fin.cons (jx.inv ≫ ix ≫ ((SegalDiagram.cmp s.map _ s.fst_eq).app W).hom)
      (Fin.cons (jy.inv ≫ iy ≫ ((SegalDiagram.cmp s.map _ s.snd_eq).app W).hom) fun i =>
        i.elim0))
  have h₀ : jx.hom ≫ (gammaPr P (SegalGamma.segalMorphism 2 0)).map φ =
      ix ≫ ((SegalDiagram.cmp s.map _ s.fst_eq).app W).hom :=
    (congrArg (jx.hom ≫ ·) (hφ 0)).trans (jx.hom_inv_id_assoc _)
  have h₁ : jy.hom ≫ (gammaPr P (SegalGamma.segalMorphism 2 1)).map φ =
      iy ≫ ((SegalDiagram.cmp s.map _ s.snd_eq).app W).hom :=
    (congrArg (jy.hom ≫ ·) (hφ 1)).trans (jy.hom_inv_id_assoc _)
  have e : hP.fold split₂ jx.hom jy.hom ≫ (gammaPr P gammaFold).map φ =
      hP.fold s ix iy ≫ ((SegalDiagram.cmp s.map _ s.fold_eq).app W).hom := by
    rw [hP.fold_comp_map, h₀, h₁, hP.fold_comp split₂ s.map s.fst_eq s.snd_eq s.fold_eq]
  have hW := gammaFunctor_obj α s.map W
  rw [← cancel_mono ((gammaFunctor α 1).map ((SegalDiagram.cmp s.map _ s.fold_eq).app W).hom),
    Category.assoc,
    ← Functor.map_comp, ← e, Functor.map_comp, gammaFunctor_map]
  simp only [tensorComparison, imageFold, foldIso, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_inv, Functor.mapIso_hom, eqToIso.hom, asIso_inv, asIso_hom, Category.assoc]
  rw [Functor.map_inv, IsIso.inv_hom_id_assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, ← Category.assoc, hP'.fold_comp_map, ← carry_comp_map, ← carry_comp_map,
    h₀, h₁]
  rw [← cancel_mono (eqToHom (gammaFunctor_obj α gammaFold ((gammaPr P s.map).obj W)) ≫
      (gammaPr P' gammaFold).map (eqToHom hW))]
  have hc : eqToHom (gammaFunctor_obj α c W).symm ≫
      (gammaFunctor α 1).map ((SegalDiagram.cmp s.map _ s.fold_eq).app W).hom ≫
        eqToHom (gammaFunctor_obj α gammaFold ((gammaPr P s.map).obj W)) ≫
          (gammaPr P' gammaFold).map (eqToHom hW) =
      ((SegalDiagram.cmp s.map _ s.fold_eq).app ((gammaFunctor α m).obj W)).hom := by
    simp [SegalDiagram.cmp, eqToHom_app, eqToHom_map]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [hc, hP'.fold_comp_map, hP'.fold_comp split₂ s.map s.fst_eq s.snd_eq s.fold_eq]
  congr 1 <;> simp [carry, SegalDiagram.cmp, eqToHom_app, eqToHom_map]

/-- The comparison of tensor products is natural. -/
theorem tensorComparison_natural {x' y' : gammaLevel P 1} (f : x ⟶ x') (g : y ⟶ y') :
    hP'.tensorFunctor.map ((gammaFunctor α 1).map f ×ₘ (gammaFunctor α 1).map g) ≫
        (tensorComparison α hP hP' x' y').hom =
      (tensorComparison α hP hP' x y).hom ≫
        (gammaFunctor α 1).map (hP.tensorFunctor.map (f ×ₘ g)) := by
  rw [← cancel_mono ((gammaFunctor α 1).map
      (hP.foldIso split₂ (hP.fstIso x' y') (hP.sndIso x' y')).hom)]
  simp only [foldIso, asIso_hom, Category.assoc, ← Functor.map_comp, tensorComparison_fold,
    hP.map_comp_fold, imageFold]
  rw [← Category.assoc, hP'.map_comp_fold]
  simp [carry]

/-- The comparisons are associative. -/
theorem tensorComparison_assoc (z : gammaLevel P 1) :
    hP'.tensorFunctor.map ((tensorComparison α hP hP' x y).hom ×ₘ 𝟙 _) ≫
        (tensorComparison α hP hP' (hP.tensorFunctor.obj (x, y)) z).hom ≫
          (gammaFunctor α 1).map (hP.assocIso x y z).hom =
      (hP'.assocIso _ _ _).hom ≫
        hP'.tensorFunctor.map (𝟙 _ ×ₘ (tensorComparison α hP hP' y z).hom) ≫
          (tensorComparison α hP hP' x (hP.tensorFunctor.obj (y, z))).hom := by
  rw [← cancel_mono ((gammaFunctor α 1).map (hP.foldIso split₁₂₃' (hP.tripleIso₁ x y z)
      (hP.foldIso split₂₃ (hP.tripleIso₂ x y z) (hP.tripleIso₃ x y z))).hom)]
  simp only [foldIso, asIso_hom, Category.assoc, ← Functor.map_comp,
    hP.assocIso_fold split₁₂ split₂₃ split₁₂₃ split₁₂₃', tensorComparison_fold,
    imageFold]
  rw [← Category.assoc, hP'.map_comp_fold, ← Category.assoc (hP'.tensorFunctor.map _),
    hP'.map_comp_fold, ← Category.assoc, ← Category.assoc]
  simp only [carry, ← Category.assoc]
  simp only [tensorComparison_fold, imageFold, Category.assoc, eqToHom_trans, eqToHom_refl,
    Category.comp_id, Category.id_comp]
  rw [← Category.assoc ((hP'.assocIso _ _ _).hom),
    hP'.assocIso_fold split₁₂ split₂₃ split₁₂₃ split₁₂₃']

/-- The comparison of the units. -/
def unitComparison : hP'.unitObj ≅ (gammaFunctor α 1).obj hP.unitObj :=
  (gammaPr P' gammaFromZero).mapIso
      (hP'.zeroIso _ ((gammaFunctor α 0).obj (hP.lift Fin.elim0))) ≪≫
    eqToIso (gammaFunctor_obj α gammaFromZero _).symm

/-- The comparison of units carries the comparison of the unit to that of the image. -/
theorem unitComparison_baseIso (W : gammaLevel P m) :
    (unitComparison α hP hP').hom ≫ carry α (hP.baseIso W).hom =
      (hP'.baseIso ((gammaFunctor α m).obj W)).hom := by
  rw [hP'.baseIso_hom_of_eq _ (gammaFunctor_obj α (gammaToZero m) W)]
  simp only [unitComparison, carry, baseIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    Iso.app_inv, eqToIso.hom, SegalDiagram.cmp, eqToIso.inv, eqToHom_app, Functor.map_comp,
    eqToHom_map,
    gammaFunctor_map, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]
  rw [← Category.assoc, ← Functor.map_comp]
  exact congrArg (fun t => (gammaPr P' gammaFromZero).map t ≫ _) (hP'.zero_hom_ext _ _)

variable (x)

/-- The comparisons are left unital. -/
theorem unitComparison_left :
    (hP'.leftIso ((gammaFunctor α 1).obj x)).hom =
      hP'.tensorFunctor.map ((unitComparison α hP hP').hom ×ₘ 𝟙 _) ≫
        (tensorComparison α hP hP' hP.unitObj x).hom ≫
          (gammaFunctor α 1).map (hP.leftIso x).hom := by
  rw [← cancel_mono ((gammaFunctor α 1).map (hP.liftIso₁ x).hom), Category.assoc,
    Category.assoc,
    ← Functor.map_comp, hP.leftIso_fold (GammaSplit.unitLeft _), tensorComparison_fold, imageFold,
    ← Category.assoc, hP'.map_comp_fold, unitComparison_baseIso, Category.id_comp,
    ← hP'.leftIso_fold]
  simp [carry]

/-- The comparisons are right unital. -/
theorem unitComparison_right :
    (hP'.rightIso ((gammaFunctor α 1).obj x)).hom =
      hP'.tensorFunctor.map (𝟙 _ ×ₘ (unitComparison α hP hP').hom) ≫
        (tensorComparison α hP hP' x hP.unitObj).hom ≫
          (gammaFunctor α 1).map (hP.rightIso x).hom := by
  rw [← cancel_mono ((gammaFunctor α 1).map (hP.liftIso₁ x).hom), Category.assoc,
    Category.assoc,
    ← Functor.map_comp, hP.rightIso_fold (GammaSplit.unitRight _), tensorComparison_fold,
    imageFold,
    ← Category.assoc, hP'.map_comp_fold, unitComparison_baseIso, Category.id_comp,
    ← hP'.rightIso_fold]
  simp [carry]

/-- **A map of Segal diagrams is monoidal at `⟨1⟩`**: the comparisons as a monoidal structure. -/
@[instance_reducible]
def monoidalGammaFunctor :
    letI := hP.monoidalCategory
    letI := hP'.monoidalCategory
    (gammaFunctor α 1).Monoidal :=
  letI := hP.monoidalCategory
  letI := hP'.monoidalCategory
  Functor.CoreMonoidal.toMonoidal
    { εIso := unitComparison α hP hP'
      μIso := tensorComparison α hP hP'
      μIso_hom_natural_left := fun f z =>
        (congrArg (fun t => hP'.tensorFunctor.map (_ ×ₘ t) ≫ _)
          ((gammaFunctor α 1).map_id z).symm).trans (tensorComparison_natural α hP hP' f (𝟙 z))
      μIso_hom_natural_right := fun z f =>
        (congrArg (fun t => hP'.tensorFunctor.map (t ×ₘ _) ≫ _)
          ((gammaFunctor α 1).map_id z).symm).trans (tensorComparison_natural α hP hP' (𝟙 z) f)
      associativity := fun x y z => tensorComparison_assoc α hP hP' z
      left_unitality := fun x => unitComparison_left α hP hP' x
      right_unitality := fun x => unitComparison_right α hP hP' x }

end BraidedDualizability.FramedPart

end
