import Canon.Lemmas.Dichromatic.RepInclusion
import Canon.Lemmas.TensorCat.LinearTwistModular
import Canon.Lemmas.TensorCat.PivotalTwistBalanced
import Canon.Lemmas.TensorCat.PivotalTwistSpherical
import Canon.Lemmas.TensorCat.VecG.FermionInclusion
import Canon.Lemmas.TensorCat.VecG.FluxInclusion
import Canon.Lemmas.TensorCat.VecG.ToricModular
import Canon.QuantumInvariant.Dichromatic.DoubleTwist
import Canon.TensorCat.Modular.Sanity

/-!
# Tests for the twist of the double and for the inclusions of representations

* The twist of `Z(Vec_G)` is a twist, it makes the centre modular of dimension `|G|²`, its
  pivotal structure is the inherited one, the dimension of an object is the number of its basis
  vectors, and it is the identity on the objects of degree `1`.
* For the group with two elements it takes the values `1, 1, 1, -1` of the toric code on the four
  simple objects.
* Forgetting the action is a full ribbon inclusion for the trivial group; it is not one for the
  group with two elements, nor is the identity of its representations.
* An inclusion exists; its image holds exactly the objects of degree `1`, so
  for a group with two elements or more it misses the group algebra under conjugation.
* For the group with two elements the fluxes give a full ribbon inclusion with another image.
* An infinite group has no inclusion, even where forgetting the action is fully faithful.
* A full faithful linear monoidal functor into a modular category with trivial twist on its values
  need not be an inclusion: the fermion with dimension `-1` does not respect the braiding.  Nor need
  one that respects the braiding, when the twist is not trivial, or one that is not linear.
-/

namespace Dichromatic

open CategoryTheory MonoidalCategory TensorCat TensorCat.VecG groupCohomology

variable (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (G : Type) [Group G] [Finite G]

omit [CharZero k] [IsAlgClosed k] [Finite G] in
/-- Property. It is a twist. -/
theorem isTwist_doubleTwist : IsTwist (doubleTwist k G) :=
  isTwist_pivotalTwist _

omit [CharZero k] [IsAlgClosed k] [Finite G] in
/-- Property. The pivotal structure of the twist is the one inherited from `Vec_G`. -/
theorem twistPivotal_doubleTwist :
    twistPivotal (doubleTwist k G) (isTwist_doubleTwist k G) =
      (inferInstance : PivotalCategoryB (DrinfeldCenter (VecG k (1 : mulCocycles₃ G kˣ)))) :=
  twistPivotal_pivotalTwist

/-- Value. With it the centre is modular, of dimension `|G|²`. -/
theorem isModular_and_premodularDim_doubleTwist :
    IsModular k (doubleTwist k G) ∧
      premodularDim k (doubleTwist k G) = (Nat.card G : k) ^ 2 :=
  ⟨isModular_doubleTwist k G, premodularDim_doubleTwist k G⟩

omit [CharZero k] [IsAlgClosed k] [Finite G] in
/-- Value. The dimension of an object is the number of its basis vectors. -/
theorem ribbonScalarDim_doubleTwist_eq
    (Y : DrinfeldCenter (VecG k (1 : mulCocycles₃ G kˣ))) :
    ribbonScalarDim k (doubleTwist k G) Y = (Fintype.card (centerι Y) : k) :=
  ribbonScalarDim_doubleTwist Y

/-- Value. It is the identity on the objects of degree `1`, the unit among them. -/
theorem doubleTwist_app_degreeOne {Z : DrinfeldCenter (VecG k (1 : mulCocycles₃ G kˣ))}
    (hZ : centerDegreeOne k (1 : mulCocycles₃ G kˣ) Z) :
    (doubleTwist k G).hom.app Z = 𝟙 Z :=
  doubleTwist_app_eq_id_of_centerDegreeOne hZ

/-- Example. An inclusion exists. -/
theorem isUnitDegreeInclusion_exists :
    ∃ (F : FDRep k G ⥤ DrinfeldCenter (VecG k (1 : mulCocycles₃ G kˣ))) (_ : F.Monoidal),
      IsUnitDegreeInclusion F :=
  exists_isUnitDegreeInclusion k G

/-- Example. So the double of a finite group is a modular category into which its representations
have a full ribbon inclusion. -/
theorem exists_isRepInclusion_double :
    ∃ (F : FDRep k G ⥤ DrinfeldCenter (VecG k (1 : mulCocycles₃ G kˣ))) (_ : F.Monoidal),
      IsRepInclusion (doubleTwist k G) F :=
  let ⟨F, m, h⟩ := isUnitDegreeInclusion_exists k G
  ⟨F, m, h.toIsRepInclusion⟩

variable {k G} {F : FDRep k G ⥤ DrinfeldCenter (VecG k (1 : mulCocycles₃ G kˣ))} [F.Monoidal]

omit [CharZero k] [IsAlgClosed k] [Finite G] in
/-- Property. The image holds exactly the objects whose basis vectors all have degree `1`. -/
theorem IsUnitDegreeInclusion.essImage_eq_degreeOne (hF : IsUnitDegreeInclusion F)
    (Z : DrinfeldCenter (VecG k (1 : mulCocycles₃ G kˣ))) :
    F.essImage Z ↔ ∀ i : centerι Z, centerDeg Z i = 1 :=
  hF.essImage_iff Z

omit [CharZero k] [IsAlgClosed k] [Finite G] in
/-- What fails. For a group with two elements or more the group algebra with the conjugation is
not in the image. -/
theorem IsUnitDegreeInclusion.not_essImage_adCenter [Fintype G] [DecidableEq G] [Nontrivial G]
    (hF : IsUnitDegreeInclusion F) : ¬ F.essImage (adCenter k G) := fun h => by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  exact hg ((hF.essImage_iff _).1 h g)

/-- Value. For the group with two elements the twists of the four simple objects are those of
the toric code, `1, 1, 1, -1`. -/
theorem exists_toric_twist :
    ∃ X : ZMod 2 × ZMod 2 →
        DrinfeldCenter (VecG ℂ (1 : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)),
      (∀ t, Simple (X t)) ∧
      (∀ Y : DrinfeldCenter (VecG ℂ (1 : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)),
        Simple Y → ∃! t, Nonempty (Y ≅ X t)) ∧
      ∀ t, (doubleTwist ℂ (Multiplicative (ZMod 2))).hom.app (X t) =
        ((-1 : ℂ) ^ (t.1.val * t.2.val)) • 𝟙 (X t) := by
  obtain ⟨X, hs, hu, -, -, ht, -⟩ := exists_toric_modular_data ℂ two_ne_zero
  exact ⟨X, hs, hu, ht⟩

section General

/-- Example. Forgetting the action is, for the trivial group, a full ribbon inclusion into vector
spaces. -/
theorem isRepInclusion_forget_trivial :
    IsRepInclusion (Iso.refl (𝟭 (FGModuleCat.{0} ℚ))) (Action.forget (FGModuleCat.{0} ℚ) Unit) where
  finite := inferInstance
  isModular := ModularSanity.isModular_vec ℚ
  additive := inferInstance
  linear := inferInstance
  full := ⟨fun f => ⟨⟨f, fun g => by
    obtain rfl : g = 1 := Subsingleton.elim _ _
    rw [map_one, map_one]; exact (Category.id_comp f).trans (Category.comp_id f).symm⟩, rfl⟩⟩
  faithful := inferInstance
  map_braiding _ _ := Functor.LaxBraided.braided _ _
  twist_obj _ := rfl

/-- What fails. The identity of the representations of the group with two elements is no
inclusion into a modular category. -/
theorem not_isRepInclusion_id :
    ¬ IsRepInclusion (Iso.refl (𝟭 (FDRep ℚ ℤˣ))) (𝟭 (FDRep ℚ ℤˣ)) := fun h =>
  ModularSanity.not_isModular_rep h.isModular

/-- What fails. Forgetting the action of a group with two elements is not full. -/
theorem not_isRepInclusion_forget :
    ¬ IsRepInclusion (Iso.refl (𝟭 (FGModuleCat.{0} ℚ)))
      (Action.forget (FGModuleCat.{0} ℚ) ℤˣ) := fun h => by
  have := h.full
  let T : FDRep ℚ ℤˣ := FDRep.of (Representation.trivial ℚ ℤˣ ℚ)
  let S : FDRep ℚ ℤˣ := FDRep.of
    ((Algebra.lsmul ℚ ℚ ℚ).toMonoidHom.comp
      (({ toFun := fun u => ((u : ℤ) : ℚ), map_one' := by simp, map_mul' := by simp }) : ℤˣ →* ℚ))
  obtain ⟨f, hf⟩ := (Action.forget (FGModuleCat.{0} ℚ) ℤˣ).map_surjective
    (X := T) (Y := S) (𝟙 (FGModuleCat.of ℚ ℚ))
  have h1 := congrArg (fun u => u.hom (1 : ℚ)) (f.comm (-1))
  change f.hom = _ at hf
  rw [hf] at h1
  simp [T, S] at h1
  change (1 : ℚ) = -1 at h1
  norm_num at h1

/-- What fails. The group of rational numbers acts trivially on every vector space over the field
with two elements, yet forgetting the action is no inclusion: the group is not finite. -/
theorem not_isRepInclusion_forget_rat :
    ¬ IsRepInclusion (Iso.refl (𝟭 (FGModuleCat.{0} (ZMod 2))))
      (Action.forget (FGModuleCat.{0} (ZMod 2)) (Multiplicative ℚ)) := fun h =>
  not_finite_iff_infinite.2 (inferInstance : Infinite (Multiplicative ℚ)) h.finite

/-- What fails. In the double of the group with two elements the fluxes give a full ribbon
inclusion whose image is not the class of the objects of degree `1`. -/
theorem exists_isRepInclusion_not_unitDegree :
    ∃ (F : FDRep ℂ (Multiplicative (ZMod 2)) ⥤
        DrinfeldCenter (VecG ℂ (1 : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))) (_ : F.Monoidal),
      IsRepInclusion (doubleTwist ℂ (Multiplicative (ZMod 2))) F ∧
        ¬ IsUnitDegreeInclusion F := by
  obtain ⟨F, m, hA, hL, hf, hfa, hb, ht, Z, hZ, hdeg⟩ := exists_fluxInclusion ℂ
  exact ⟨F, m, ⟨inferInstance, isModular_doubleTwist ℂ _, hA, hL, hf, hfa, hb, ht⟩,
    fun h => hdeg ((h.essImage_iff Z).1 hZ)⟩

/-- What fails. Respecting the braiding does not follow from the other conditions: some full,
faithful, linear monoidal functor from the representations of the group with two elements into a
modular category has trivial twist on its values and is no inclusion. -/
theorem exists_not_isRepInclusion_of_modular :
    ∃ (θ : 𝟭 (VecG ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ))) ≅ 𝟭 _)
      (F : FDRep ℂ GroupTwo ⥤ VecG ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ)))
      (_ : F.Monoidal),
      IsModular ℂ θ ∧ F.Additive ∧ F.Linear ℂ ∧ F.Full ∧ F.Faithful ∧
        (∀ X, θ.hom.app (F.obj X) = 𝟙 (F.obj X)) ∧ ¬ IsRepInclusion θ F := by
  obtain ⟨θ, F, m, hm, hA, hL, hf, hfa, ht, X, Y, hXY⟩ := exists_fermionInclusion
  exact ⟨θ, F, m, hm, hA, hL, hf, hfa, ht, fun h => hXY (h.map_braiding X Y)⟩

/-- What fails. A trivial twist on the values does not follow either: a boson of twist `-1` carries
the representations of the group with two elements, with their symmetry, and is no inclusion. -/
theorem exists_not_isRepInclusion_of_braided :
    ∃ (θ : 𝟭 (VecG ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ))) ≅ 𝟭 _)
      (F : FDRep ℂ GroupTwo ⥤ VecG ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ)))
      (_ : F.Braided), IsModular ℂ θ ∧ F.Additive ∧ F.Linear ℂ ∧ F.Full ∧ F.Faithful ∧
        ¬ IsRepInclusion θ F := by
  obtain ⟨θ, F, m, hm, hA, hL, hf, hfa, X, hX⟩ := exists_bosonInclusion
  exact ⟨θ, F, m, hm, hA, hL, hf, hfa, fun h => hX (h.twist_obj X)⟩

/-- What fails. Nor does being linear: the complex vector spaces stay modular when their scalars act
through complex conjugation, and the identity functor to them is no inclusion. -/
theorem not_isRepInclusion_conj :
    IsModular ℂ (Iso.refl (𝟭 (LinearTwist (starRingEnd ℂ) (FGModuleCat.{0} ℂ)))) ∧
      ¬ IsRepInclusion (Iso.refl (𝟭 (LinearTwist (starRingEnd ℂ) (FGModuleCat.{0} ℂ))))
        (Action.forget (FGModuleCat.{0} ℂ) Unit ⋙ LinearTwist.toTwist (starRingEnd ℂ) _) := by
  have hm := LinearTwist.isModular (starRingAut : ℂ ≃+* ℂ) (ModularSanity.isModular_vec ℂ)
  refine ⟨hm, fun h => ?_⟩
  have h1 := h.linear.map_smul (𝟙 (FDRep.of (Representation.trivial ℂ Unit ℂ))) Complex.I
  have h2 := congrArg (fun m => (m.hom.hom (1 : ℂ)).im) h1
  change (Complex.I * 1).im = (starRingEnd ℂ Complex.I * 1).im at h2
  norm_num at h2

end General

end Dichromatic
