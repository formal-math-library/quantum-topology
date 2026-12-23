/-
Sub-4-categories closed under opposite labels and categories of their 1-morphisms.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.FactorFree
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.PointAdjunctions
import Canon.BraidedDualizability.CentralAdjunction.Proofs.Pairing
import Canon.BraidedDualizability.RigidBrTens.Proofs.LowCells
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.FreeClass
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.Values

/-!
# Closure under opposites and carriers

A sub-4-category is closed under carriers when points of its objects are among its 1-morphisms,
so is every 1-morphism between its objects on the opposite of the tensor category of one out of
the vector spaces, and every 2-morphism whose category is that of one of its 1-morphisms is one
of its 2-morphisms. A class between two of its 1-morphisms then is one of its 2-morphisms as soon
as it becomes free on one side after composition with a class free on the other.

* `BraidedDualizability.RigidField.CarrierClosed`: the closure; `CarrierClosed.of_rigid`: it
  holds for `RigidBrTens`.
* `BraidedDualizability.RigidField.CarrierClosed.isTwoIn_of_hasLeftGenerator`,
  `isTwoIn_of_hasRightGenerator`: the two criteria.
* `BraidedDualizability.RigidField.exists_hasLeftGenerator_pointLabel`: classes to the point.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace PrTensor
open Canon.Bridge.PrTensorCells

namespace BraidedDualizability.RigidField

open Reading LevelOne

attribute [local instance] brBraided CentralAlg.leftAction CentralAlg.rightAction
  CenteredBimod.leftAction CenteredBimod.rightAction CentralAlg.Composite.monoidal

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  (P : BrTensPresentation (⊤ : SubBrTens k) A) {B : Type u'} [Bicategory.{w, w'} B]
  (C₀ : Comparison P.complete B) (R : SubBrTens k)

/-- Points, opposites of 1-morphisms out of the vector spaces and 2-morphisms with the category of
a 1-morphism are in the sub-4-category. -/
structure CarrierClosed : Prop where
  point (i : (oneLabels P).Bicat C₀) (hi : R.obj i.val.1) :
    IsOneIn P C₀ R (pointLabel P C₀ i)
  opposite {i j : (oneLabels P).Bicat C₀} {D : vectObj P C₀ ⟶ j} {G : j ⟶ i}
    (hi : R.obj i.val.1) (hD : IsOneIn P C₀ R D)
    (h : ((oneLabels P).label C₀ G).1.toTensCat =
      (mopAlg ((oneLabels P).label C₀ D).1).toTensCat) : IsOneIn P C₀ R G
  two {i j : (oneLabels P).Bicat C₀} {f g h : i ⟶ j} (hf : IsOneIn P C₀ R f)
    (hg : IsOneIn P C₀ R g) (hh : IsOneIn P C₀ R h)
    (M : (⊤ : SubBrTens k).Two (X := i.val) (Y := j.val) ((oneLabels P).label C₀ f)
      ((oneLabels P).label C₀ g))
    (E : ((oneLabels P).label C₀ h).1.carrier ⥤ M.1.carrier) [E.IsEquivalence]
    (hE : IsCocontinuousLinear k E) : R.two M.1

variable {P C₀ R}

/-- `RigidBrTens` is closed under carriers. -/
theorem CarrierClosed.of_rigid (hR : R.IsRigidBrTens) : CarrierClosed P C₀ R where
  point := point_isOneIn hR
  opposite {i j D G} hi hD h := by
    refine (hR.2.1 (X := ⟨_, R.obj_target hD⟩) (Y := ⟨_, hi⟩) _).2 ?_
    change IsCpRigid k ((oneLabels P).label C₀ G).1.toTensCat.carrier
    rw [h]
    exact (hR.2.1 (X := ⟨_, R.obj_target hD⟩) (Y := ⟨_, R.obj_vect⟩) _).1
      (RigidCells.one_mopAlg hR (X := ⟨_, R.obj_vect⟩) (Y := ⟨_, R.obj_target hD⟩) ⟨_, hD⟩)
  two {i j f g h} hf hg hh M E _ hE := by
    have hi : R.obj i.val.1 := R.obj_source hf
    have hj : R.obj j.val.1 := R.obj_target hf
    refine (hR.2.2.1 (X := ⟨_, hi⟩) (Y := ⟨_, hj⟩) (C := ⟨_, hf⟩) (D := ⟨_, hg⟩) M.1).2 ?_
    have := hE.1
    have := hE.2.1
    exact PrTensorLemmas.hasEnoughCompactProjectives_of_isEquivalence k E
      ((hR.2.1 (X := ⟨_, hi⟩) (Y := ⟨_, hj⟩) _).1 hh).hasEnoughCompactProjectives

variable {i j : (oneLabels P).Bicat C₀} {f g h : i ⟶ j} {φ : f ⟶ g} {ψ : g ⟶ h}

/-- A class is in a sub-4-category closed under carriers when, after a class with a right
generator, it has a left generator. -/
theorem CarrierClosed.isTwoIn_of_hasLeftGenerator (hR : CarrierClosed P C₀ R)
    (hf : IsOneIn P C₀ R f) (hg : IsOneIn P C₀ R g) (hh : IsOneIn P C₀ R h)
    (hφ : HasRightGenerator P φ) (hc : HasLeftGenerator P (φ ≫ ψ)) :
    IsTwoIn P C₀ R ψ := by
  obtain ⟨M, rfl, m, hm⟩ := hφ
  obtain ⟨N, rfl⟩ := exists_twoMor_eq P ψ
  let Z := (twoComposite M N).1.2.2.1
  let c : BimodCatB.Composite M.1.toBimodCatB N.1.toBimodCatB Z.toBimodCatB :=
    (twoComposite M N).2.toComposite
  obtain ⟨q, hq⟩ := hc.generator (twoMor_comp P (twoComposite M N).2).symm
  refine ⟨N, rfl, ?_⟩
  have := N.1.toBimodCatB.isLocallyPresentable
  have : ((MonoidalRightAction.curriedAction ((oneLabels P).label C₀ g).1.toTensCat.carrier
    M.1.toBimodCatB.carrier).flip.obj m).IsEquivalence := hm
  have : (c.functor.functor.obj m).IsEquivalence :=
    isEquivalence_obj_generator c.isRelativeDeligneKellyProduct
      M.1.toBimodCatB.rightAction_bilinear N.1.toBimodCatB.leftAction_bilinear m
  let F := (MonoidalLeftAction.curriedAction ((oneLabels P).label C₀ f).1.carrier
    Z.carrier).flip.obj q
  have : F.IsEquivalence := hq
  exact hR.two hg hh hf N (F ⋙ (c.functor.functor.obj m).inv)
    ((Z.toBimodCatB.leftAction_bilinear.2 q).comp k
      (isCocontinuousLinear_inv (c.isRelativeDeligneKellyProduct.isCocontinuousBilinear.1 m)))

/-- A class is in a sub-4-category closed under carriers when, before a class with a left
generator, it has a right generator. -/
theorem CarrierClosed.isTwoIn_of_hasRightGenerator (hR : CarrierClosed P C₀ R)
    (hf : IsOneIn P C₀ R f) (hg : IsOneIn P C₀ R g) (hh : IsOneIn P C₀ R h)
    (hψ : HasLeftGenerator P ψ) (hc : HasRightGenerator P (φ ≫ ψ)) :
    IsTwoIn P C₀ R φ := by
  obtain ⟨N, rfl, n, hn⟩ := hψ
  obtain ⟨M, rfl⟩ := exists_twoMor_eq P φ
  let Z := (twoComposite M N).1.2.2.1
  let c : BimodCatB.Composite M.1.toBimodCatB N.1.toBimodCatB Z.toBimodCatB :=
    (twoComposite M N).2.toComposite
  obtain ⟨q, hq⟩ := hc.generator (twoMor_comp P (twoComposite M N).2).symm
  refine ⟨M, rfl, ?_⟩
  have := M.1.toBimodCatB.isLocallyPresentable
  have := N.1.toBimodCatB.isLocallyPresentable
  have : ((MonoidalLeftAction.curriedAction ((oneLabels P).label C₀ g).1.toTensCat.carrier
    N.1.toBimodCatB.carrier).flip.obj n).IsEquivalence := hn
  have : (c.functor.functor.flip.obj n).IsEquivalence :=
    isEquivalence_flip_obj_generator c.isRelativeDeligneKellyProduct
      M.1.toBimodCatB.rightAction_bilinear N.1.toBimodCatB.leftAction_bilinear n
  let F := (MonoidalRightAction.curriedAction ((oneLabels P).label C₀ h).1.carrier
    Z.carrier).flip.obj q
  have : F.IsEquivalence := hq
  exact hR.two hf hg hh M (F ⋙ (c.functor.functor.flip.obj n).inv)
    ((Z.toBimodCatB.rightAction_bilinear.2 q).comp k
      (isCocontinuousLinear_inv (c.isRelativeDeligneKellyProduct.isCocontinuousBilinear.2 n)))

section Generators

variable {l : (oneLabels P).Bicat C₀}

/-- Whiskering on the right keeps left generators. -/
theorem hasLeftGenerator_whiskerRight (hφ : HasLeftGenerator P φ) (t : j ⟶ l) :
    HasLeftGenerator P (φ ▷ t) := by
  obtain ⟨M, rfl, m, hm⟩ := hφ
  obtain ⟨Q, ⟨c⟩, e⟩ := exists_whiskerRight P C₀ M t
  exact ⟨Q, e.symm, _, hcomposite_left_generator_of_generators c m
    (𝟙_ ((oneLabels P).label C₀ t).1.carrier) hm
    (@Functor.isEquivalence_of_iso _ _ _ _ _ _
      (rightUnitorNatIso ((oneLabels P).label C₀ t).1.carrier).symm
      CategoryTheory.Equivalence.refl.isEquivalence_functor)⟩

/-- When the second inclusion is an equivalence, free along the second factor out of a composite
means free. -/
theorem hasLeftGenerator_of_freeOutOfSnd {a : i ⟶ j} {b : j ⟶ l} {r : i ⟶ l}
    [h : ((labelComposite a b).balanced.functor.obj (𝟙_ _)).IsEquivalence]
    {χ : a ≫ b ⟶ r} (hχ : FreeOutOfSnd χ) : HasLeftGenerator P χ :=
  let ⟨M, m, e, hm⟩ := hχ
  ⟨M, e, m, @Functor.isEquivalence_of_comp_left _ _ _ _ _ _ _ _ h hm⟩

/-- Every labelled 1-morphism out of the vector spaces has a class with a left generator to the
point of its target. -/
theorem exists_hasLeftGenerator_pointLabel (D : vectObj P C₀ ⟶ j) :
    ∃ χ : D ⟶ pointLabel P C₀ j, HasLeftGenerator P χ := by
  let L := ((oneLabels P).label C₀ D).1
  obtain ⟨π, ⟨i⟩⟩ := exists_productAlg_iso_point j.val.1
  obtain ⟨e⟩ := TwoCells.nonempty_pairExtension_productAlg π L
  let t := i.trans (algBackIso (Objects.point j.val.1)).symm
  let M : CenteredBimod L (algBack (Objects.point j.val.1)) :=
    centeredBack (t.target (centered (TwoCells.restrictRight e (CenteredBimod.regular L))))
  exact ⟨twoMor P C₀ (f := D) (g := pointLabel P C₀ j) ⟨M, trivial⟩, ⟨M, trivial⟩, rfl,
    𝟙_ L.carrier, @Functor.isEquivalence_of_iso _ _ _ _ _ _
      (rightUnitorNatIso L.carrier).symm CategoryTheory.Equivalence.refl.isEquivalence_functor⟩

end Generators

end BraidedDualizability.RigidField

end
