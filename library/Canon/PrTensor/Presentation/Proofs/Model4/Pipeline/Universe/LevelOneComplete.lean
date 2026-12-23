import Canon.Other.Proofs.Lemmas.HigherCategory.Diagram.Product
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalGamma.Level
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AllDirections
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Invariance
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Segal conditions and completeness from the level at one point

Restrictions which are trivial fibrations for every factor of a product are so for the product, so
products of injectively fibrant Segal spaces, or complete ones, are of the same kind. Hence the
levels of an injectively fibrant diagram with invertible Segal maps are Segal spaces in a
direction when that at one point is, and a symmetric monoidal `n`-fold Segal space of this kind is
complete at every level when it is at one point.
-/

universe w

open CategoryTheory Limits MonoidalCategory Simplicial Opposite

universe u

namespace BraidedDualizability.BrTensModel.Universe

open Canon

/-- A restriction of mapping spaces is a trivial fibration into a product when it is one into every
factor. -/
theorem mapSpace.rlp_precomp_of_isLimit {J : Type} [SmallCategory J] {ι : Type}
    {F : ι → J ⥤ SSet.{u}} {Y : J ⥤ SSet.{u}} {π : ∀ β, Y ⟶ F β}
    (hY : IsLimit (Fan.mk Y π)) {K L : J ⥤ SSet.{u}} (c : K ⟶ L)
    (h : ∀ β, (MorphismProperty.monomorphisms SSet.{u}).rlp (mapSpace.precomp c (F β))) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (mapSpace.precomp c Y) := by
  intro A B i hi
  refine ⟨fun {u v} sq ↦ ?_⟩
  have ext : ∀ {T : SSet.{u}} {M : J ⥤ SSet.{u}} (f g : T ⟶ mapSpace M Y),
      (∀ β, f ≫ mapSpace.postcomp M (π β) = g ≫ mapSpace.postcomp M (π β)) → f = g :=
    fun f g e ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦
      Fan.IsLimit.hom_ext hY _ _ fun β ↦ ConcreteCategory.congr_hom (NatTrans.congr_app (e β) l) x
  have sqs : ∀ β, CommSq (u ≫ mapSpace.postcomp L (π β)) i (mapSpace.precomp c (F β))
      (v ≫ mapSpace.postcomp K (π β)) := fun β ↦ ⟨by
    rw [← Category.assoc i, ← sq.w, Category.assoc, Category.assoc]
    rfl⟩
  have := fun β ↦ h β i hi
  let w : B ⟶ mapSpace L Y :=
    { app := fun l ↦ ↾fun x ↦ Fan.IsLimit.lift hY fun β ↦ (sqs β).lift.app l x
      naturality := fun l l' f ↦ ConcreteCategory.hom_ext _ _ fun x ↦
        Fan.IsLimit.hom_ext hY _ _ fun β ↦ (Fan.IsLimit.fac hY _ β).trans
          ((NatTrans.naturality_apply (sqs β).lift f x).trans
            ((congrArg (Functor.whiskerLeft L
            ((tensoringRight SSet.{u}).map (SSet.stdSimplex.map f.unop)) ≫ ·)
              (Fan.IsLimit.fac hY (fun β ↦ (sqs β).lift.app l x) β).symm).trans
              (Category.assoc _ _ _).symm)) }
  have hw : ∀ β, w ≫ mapSpace.postcomp L (π β) = (sqs β).lift := fun β ↦
    SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Fan.IsLimit.fac hY _ β
  refine CommSq.HasLift.mk' ⟨w, ext _ _ fun β ↦ ?_, ext _ _ fun β ↦ ?_⟩
  · rw [Category.assoc, hw, (sqs β).fac_left]
  · rw [Category.assoc, show mapSpace.precomp c Y ≫ mapSpace.postcomp K (π β) =
      mapSpace.postcomp L (π β) ≫ mapSpace.precomp c (F β) from rfl, ← Category.assoc, hw,
      (sqs β).fac_right]

namespace MultiSimplicialSpace

open Canon.MultiSimplicialSpace

variable {n : ℕ} {ι : Type} {F : ι → MultiSimplicialSpace.{w} n}

/-- A product of injectively fibrant Segal spaces is a Segal space. -/
theorem isSegalSpace_direction_pi (hF : ∀ β, IsInjectivelyFibrant (F β)) (i : Fin n)
    (k : MultiSimplex n) (h : ∀ β, ((F β).direction i k).IsSegalSpace) :
    (direction (∏ᶜ F) i k).IsSegalSpace := by
  have hP := isInjectivelyFibrant_pi hF
  have hd := isDiscretelyFibrant_direction hP i k
  refine ⟨fun _ ↦ hP.kanComplex_obj _, fun m l ↦ ?_⟩
  obtain ⟨e⟩ := SimplicialSpace.nonempty_arrowIso_spineMap (direction (∏ᶜ F) i k) m l
  refine (hd.isHomotopyPullback_iff (fun _ ↦ hP.kanComplex_obj _) m l).2
    (((MorphismProperty.rlp _).arrow_mk_iso_iff e).1 ?_)
  exact mapSpace.rlp_precomp_of_isLimit
    (isLimitFanMkObjOfIsLimit
      ((Functor.whiskeringLeft _ _ SSet.{w}).obj (directionFunctor i k).op) F (Pi.π F)
      (productIsProduct F)) _
    fun β ↦ SimplicialSpace.restrictionEquivalences_of_innerAnodyne
      (isDiscretelyFibrant_direction (hF β) i k) (h β) (SimplicialSpace.innerAnodyne_spine m l)

/-- A product of injectively fibrant complete Segal spaces is complete where it is Segal. -/
theorem isCompleteSegalSpace_direction_pi (hF : ∀ β, IsInjectivelyFibrant (F β)) (i : Fin n)
    (k : MultiSimplex n) (h : ∀ β, ((F β).direction i k).IsCompleteSegalSpace)
    (hS : (direction (∏ᶜ F) i k).IsSegalSpace) :
    (direction (∏ᶜ F) i k).IsCompleteSegalSpace := by
  rw [(isDiscretelyFibrant_direction (isInjectivelyFibrant_pi hF) i k).isCompleteSegalSpace_iff hS]
  exact mapSpace.rlp_precomp_of_isLimit
    (isLimitFanMkObjOfIsLimit
      ((Functor.whiskeringLeft _ _ SSet.{w}).obj (directionFunctor i k).op) F (Pi.π F)
      (productIsProduct F)) _
    fun β ↦ ((isDiscretelyFibrant_direction (hF β) i k).isCompleteSegalSpace_iff
      (h β).toIsSegalSpace).1 (h β)

end MultiSimplicialSpace

namespace GammaSpace

open Canon.GammaSpace

variable {n : ℕ} {A : GammaSpace.{w} n}

/-- The Segal maps of a level as one map of diagrams. -/
theorem isLevelwiseWeakEquivalence_toPower {A : GammaSpace.{u} n} (m : ℕ)
    (h : ∀ k, IsWeakEquivalence (A.segalMap m k)) :
    IsLevelwiseWeakEquivalence
      (Pi.lift fun β ↦ A.levelMap (SegalGamma.proj m β) :
        A.level m ⟶ ∏ᶜ fun _ : Fin m ↦ A.level 1) := fun j ↦ by
  let s : A.level m ⟶ ∏ᶜ fun _ : Fin m ↦ A.level 1 :=
    Pi.lift fun β ↦ A.levelMap (SegalGamma.proj m β)
  have e : A.segalMap m j = s.app j ≫ (piObjIso (fun _ : Fin m ↦ A.level 1) j).hom := by
    refine Pi.hom_ext _ _ fun β ↦ ?_
    rw [Category.assoc, piObjIso_hom_comp_π, ← NatTrans.comp_app, Pi.lift_π]
    exact Pi.lift_π _ _
  have h' := h j
  rw [e] at h'
  exact (IsWeakEquivalence.comp_iff_left (IsWeakEquivalence.of_isIso _)).1 h'

/-- With invertible Segal maps the levels of an injectively fibrant diagram are Segal spaces in a
direction when that at one point is. -/
theorem isSegalSpace_direction_of_one (hA : IsInjectivelyFibrant A)
    (h : ∀ m k, IsWeakEquivalence (A.segalMap m k)) {i : Fin n} {k : MultiSimplex n}
    (h₁ : ((A.level 1).direction i k).IsSegalSpace) (m : ℕ) :
    ((A.level m).direction i k).IsSegalSpace :=
  (MultiSimplicialSpace.isSegalSpace_direction_pi (fun _ ↦ hA.gammaLevel _) i k
    fun _ ↦ h₁).of_levelwise_target
      (MultiSimplicialSpace.isLevelwiseWeakEquivalence_direction
        (isLevelwiseWeakEquivalence_toPower m (h m)) i k)
      fun _ ↦ (hA.gammaLevel (SegalGamma.mk m)).kanComplex_obj _

/-- An injectively fibrant symmetric monoidal `n`-fold Segal space whose level at one point is
complete is complete. -/
theorem IsSymmetricMonoidalNFoldSegalSpace.isComplete_of_one
    (hA : A.IsSymmetricMonoidalNFoldSegalSpace) (hA' : IsInjectivelyFibrant A)
    (h₁ : (A.level 1).IsCompleteNFoldSegalSpace) :
    A.IsSymmetricMonoidalCompleteNFoldSegalSpace := by
  refine ⟨hA, fun m ↦ ⟨hA.isNFold m, fun i k hk ↦ ?_⟩⟩
  have hL : IsInjectivelyFibrant (A.level 1) := hA'.gammaLevel _
  exact (MultiSimplicialSpace.isCompleteSegalSpace_direction_pi (fun _ ↦ hL) i k
    (fun _ ↦ h₁.isComplete i k hk)
    (MultiSimplicialSpace.isSegalSpace_direction_pi (fun _ ↦ hL) i k
      fun _ ↦ (hA.isNFold 1).isSegal i k)).of_levelwise_target
      (MultiSimplicialSpace.isLevelwiseWeakEquivalence_direction
        (isLevelwiseWeakEquivalence_toPower m (hA.segal m)) i k) fun _ ↦ (hA.isNFold m).isKan _

end GammaSpace

end BraidedDualizability.BrTensModel.Universe
