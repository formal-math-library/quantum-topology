import Canon.Lemmas.PrTensor.CentralFunctor
import Canon.Lemmas.Published5.BosonMap
import Canon.Lemmas.Published5.BraidedCentre
import Canon.Lemmas.Published5.CentralModuleLinear
import Canon.Lemmas.Published5.CentreColimit
import Canon.Lemmas.Published5.Schauenburg
import Canon.Lemmas.TensorCat.GroupTheoretical.CentralAlgebra
import Canon.Lemmas.TensorCat.LocalModule.FreeFunctor
import Canon.Lemmas.TensorCat.ToricRep
import Canon.Published5.BosonAlgebra.Sanity
import Canon.Published5.LocalBosonAlgebra
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Tests for the algebra of a local boson

Let `M` be a local boson over a commutative algebra `A` of the Drinfeld centre, and `F(M)` the
object of the Drinfeld centre of the category of modules that it defines.

* `isBosonSum_localBosonAlgebra`, `nonempty_bosonAlgebra_iso_localBosonAlgebra`: the algebra is the
  algebra `𝟙 ⊕ F(M)` of the boson `F(M)`.
* `nonempty_localBosonAlgebra_iso_of_isBosonSum`: a commutative algebra that is the sum of its unit
  and of `F(M)`, whose square is the unit, is isomorphic to it; and `M` must be a boson.
* `nonempty_localBosonAlgebra_iso`: the underlying object is the sum of those underlying `A` and
  `M`.
* `isCondensable_localBosonAlgebra`: the algebra is étale and connected if `A` is connected.
* `finrank_localBosonAlgebra_sign`, `finrank_hom_localBosonAlgebra_sign`: for the representations of
  `ℤ/2 × ℤ/2`, the functions on the first factor and the sign of the second factor, the algebra has
  dimension four, and its invariants are the scalars.
-/

namespace Published5

open CategoryTheory MonoidalCategory MonObj Limits TensorCat

universe w v u

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts
  preservesColimits_tensorLeft_center preservesColimits_tensorRight_center

/-- The endomorphisms of a connected algebra, as a local module over itself, are scalars, and the
identity is not zero. -/
theorem exists_eq_smul_id_of_connected {C : Type u} [Category.{v} C] [Preadditive C]
    [MonoidalCategory C] [MonoidalPreadditive C] [BraidedCategory C] [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] {A : C} [MonObj A] [IsCommMonObj A]
    {k : Type w} [Field k] [Linear k C] [MonoidalLinear k C]
    (hA : Module.finrank k (𝟙_ C ⟶ A) = 1) : 𝟙 (𝟙_ (LocalMod A)) ≠ 0 ∧
      ∀ f : 𝟙_ (LocalMod A) ⟶ 𝟙_ (LocalMod A), ∃ c : k, f = c • 𝟙 (𝟙_ (LocalMod A)) := by
  have h0 : 𝟙 A ≠ 0 := fun h0 => by
    have : Subsingleton (𝟙_ C ⟶ A) := ⟨fun f g => by
      rw [← Category.comp_id f, ← Category.comp_id g, h0, comp_zero, comp_zero]⟩
    exact one_ne_zero (hA.symm.trans Module.finrank_zero_of_subsingleton)
  have hη : η[A] ≠ 0 := fun hη => h0 <| by
    rw [← (λ_ A).inv_hom_id, ← MonObj.one_mul, hη, MonoidalPreadditive.zero_whiskerRight, zero_comp,
      comp_zero]
  have key : ∀ g : A ⟶ A, μ[A] ≫ g = g ▷ A ≫ μ[A] → ∃ c : k, g = c • 𝟙 A := fun g hg => by
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' η[A] hη).1 hA (η[A] ≫ g)
    refine ⟨c, (cancel_epi (λ_ A).hom).1 ?_⟩
    rw [← MonObj.one_mul, Category.assoc, hg, ← comp_whiskerRight_assoc, ← hc,
      MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, Category.comp_id]
  exact ⟨fun h => h0 (congrArg Subtype.val h), fun f => (key f.1 f.2).imp fun _ => Subtype.ext⟩

section General

open CentralMod

variable {D : Type u} [Category.{v} D] [Preadditive D] [MonoidalCategory D] [MonoidalPreadditive D]
variable [HasFiniteBiproducts D] [HasCoequalizers D]
variable [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
variable [∀ X : DrinfeldCenter D, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : DrinfeldCenter D, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
variable {A : DrinfeldCenter D} [MonObj A] [IsCommMonObj A]
variable (M : LocalMod A) (ε : M ⊗ M ≅ 𝟙_ (LocalMod A)) (h : (β_ M M).hom = 𝟙 (M ⊗ M))

/-- In the Drinfeld centre of the category of modules the algebra is the sum of its unit and of the
boson `M`, as an object `F(M)` of the centre, whose square is the unit. -/
theorem isBosonSum_localBosonAlgebra :
    IsBosonSum (localBosonAlgebra M ε h).X
      ((localCentre A).map (biprod.inr : M ⟶ 𝟙_ (LocalMod A) ⊞ M))
      ((localCentre A).map (biprod.fst : 𝟙_ (LocalMod A) ⊞ M ⟶ 𝟙_ (LocalMod A)) ≫
        Functor.OplaxMonoidal.η (localCentre A))
      ((localCentre A).map (biprod.snd : 𝟙_ (LocalMod A) ⊞ M ⟶ M))
      (mapSquare (localCentre A) ε) :=
  isBosonSum_map (localCentre A) (isBosonSum_bosonAlgebra ε h)

/-- The Drinfeld centre of the category of modules has sums of two objects. -/
instance : HasBinaryBiproducts (Center (CentralMod A)) := by
  have := isEquivalence_localCentre (A := A)
  have := hasBinaryProducts_of_hasBinaryBiproducts (C := LocalMod A)
  have : HasBinaryProducts (Center (CentralMod A)) :=
    Adjunction.hasLimitsOfShape_of_equivalence (localCentre A).inv
  exact HasBinaryBiproducts.of_hasBinaryProducts

/-- The algebra is the algebra `𝟙 ⊕ F(M)` of the boson `F(M)` of the Drinfeld centre. -/
theorem nonempty_bosonAlgebra_iso_localBosonAlgebra :
    Nonempty (bosonAlgebra ((localCentre A).obj M) (mapSquare (localCentre A) ε)
      (braiding_obj_eq_id (localCentre A) h) ≅ localBosonAlgebra M ε h) :=
  (nonempty_bosonAlgebra_iso _ (isBosonSum_localBosonAlgebra M ε h)).2

variable {ε} in
/-- Let a commutative algebra of the Drinfeld centre be the sum of its unit and of `F(M)`, whose
square is the unit.  Then the braiding of `M` with itself is the identity, and the algebra is
isomorphic to that of the boson `M`. -/
theorem nonempty_localBosonAlgebra_iso_of_isBosonSum {B : CommMon (Center (CentralMod A))}
    {r : (localCentre A).obj M ⟶ B.X} {p : B.X ⟶ 𝟙_ (Center (CentralMod A))}
    {q : B.X ⟶ (localCentre A).obj M}
    (hB : IsBosonSum B.X r p q (mapSquare (localCentre A) ε)) :
    ∃ h : (β_ M M).hom = 𝟙 (M ⊗ M), Nonempty (localBosonAlgebra M ε h ≅ B) := by
  have := faithful_localCentre (A := A)
  obtain ⟨hF, ⟨i⟩⟩ := nonempty_bosonAlgebra_iso _ hB
  have h : (β_ M M).hom = 𝟙 (M ⊗ M) := (localCentre A).map_injective <| by
    simp [Functor.map_braiding, hF]
  obtain ⟨j⟩ := nonempty_bosonAlgebra_iso_localBosonAlgebra M ε h
  exact ⟨h, ⟨j.symm ≪≫ i⟩⟩

/-- The object of `D` underlying the algebra is the sum of those underlying `A` and `M`. -/
theorem nonempty_localBosonAlgebra_iso : Nonempty ((localBosonAlgebra M ε h).X.1.X ≅
    (DrinfeldCenter.forget D).obj A ⊞ (DrinfeldCenter.forget D).obj M.X) := by
  have := DrinfeldCenter.forget_additive (C := D)
  have := preservesBinaryBiproduct_of_preservesBiproduct
    (LocalMod.forget A ⋙ DrinfeldCenter.forget D) (𝟙_ (LocalMod A)) M
  exact ⟨(LocalMod.forget A ⋙ DrinfeldCenter.forget D).mapBiprod (𝟙_ (LocalMod A)) M⟩

/-- If `2` is invertible, `A` is connected and there is no morphism from `A` to the boson, the
algebra is étale and connected. -/
theorem isCondensable_localBosonAlgebra (k : Type w) [Field k] [Linear k D] [MonoidalLinear k D]
    (h2 : (2 : k) ≠ 0) (hA : Module.finrank k (𝟙_ (DrinfeldCenter D) ⟶ A) = 1)
    (hM : ∀ f : 𝟙_ (LocalMod A) ⟶ M, f = 0) : IsCondensable k (localBosonAlgebra M ε h).X := by
  have := CenterBiproduct.hasFiniteBiproducts (C := D)
  have := LocalMod.hasFiniteBiproducts A
  have := full_localCentre (A := A)
  have := faithful_localCentre (A := A)
  obtain ⟨h1, hU⟩ := exists_eq_smul_id_of_connected hA
  obtain ⟨-, hs, hc⟩ := isCondensable_bosonAlgebra ε h k h2 h1 hU hM
  refine ⟨(localBosonAlgebra M ε h).comm,
    GroupTheoretical.isSeparableAlgebra_obj (localCentre A) _ hs, ?_⟩
  let l := (localCentre A).mapLinearMap k (X := 𝟙_ (LocalMod A))
    (Y := (bosonAlgebra M ε h).X)
  have hl : Function.Bijective l := ⟨(localCentre A).map_injective,
    (localCentre A).map_surjective⟩
  exact (Linear.homCongr k (Functor.Monoidal.εIso (localCentre A))
    (Iso.refl _)).finrank_eq.trans ((LinearEquiv.ofBijective l hl).finrank_eq.symm.trans hc)

end General

/-! ### Representations of `ℤ/2 × ℤ/2` -/

section Sign

open ToricRep

/-- The category of complex representations of `ℤ/2 × ℤ/2`, with its symmetric braiding. -/
abbrev PairRep : Type 1 :=
  Rep.{0} ℂ (ℤˣ × ℤˣ)

instance : HasFiniteBiproducts PairRep :=
  HasFiniteBiproducts.of_hasFiniteCoproducts

/-- The functions on the first factor `ℤ/2`. -/
noncomputable abbrev pointAlg : PairRep :=
  Rep.of chargeRep

noncomputable instance : MonObj pointAlg :=
  repMonObj _ chargeRep_one chargeRep_mul

instance : IsCommMonObj pointAlg :=
  ⟨braiding_comp_repMul chargeRep chargeRep chargeRep chargeRep_mul chargeRep_mul⟩

/-- The sign of the second factor `ℤ/2`. -/
noncomputable abbrev signRep : PairRep :=
  Rep.of (scalarRep chi₂ ℂ)

/-- The product of two signs is trivial. -/
theorem trivial_mul_sign (g : ℤˣ × ℤˣ) (x y : ℂ) :
    Representation.trivial ℂ (ℤˣ × ℤˣ) ℂ g (x * y) =
      scalarRep chi₂ ℂ g x * scalarRep chi₂ ℂ g y := by
  rcases Int.units_eq_one_or g.2 with h | h <;> simp [scalarRep_apply, chi₂_apply, h]

/-- The multiplication `ℂ ⊗ ℂ ≅ ℂ`, as an isomorphism from the square of the sign to the unit
object. -/
noncomputable def signSquare : signRep ⊗ signRep ≅ 𝟙_ PairRep :=
  Rep.mkIso (k := ℂ) (G := ℤˣ × ℤˣ) (ρ := (scalarRep chi₂ ℂ).tprod (scalarRep chi₂ ℂ))
    (σ := Representation.trivial ℂ (ℤˣ × ℤˣ) ℂ) <| .mk (TensorProduct.lid ℂ ℂ) fun g =>
      (repMul _ _ _ trivial_mul_sign).hom.isIntertwining' g

theorem braiding_sign : (β_ signRep signRep).hom = 𝟙 _ := by
  rw [← cancel_mono signSquare.hom, Category.id_comp]
  exact braiding_comp_repMul _ _ _ trivial_mul_sign trivial_mul_sign

/-- The representations in their Drinfeld centre. -/
noncomputable def pairCentre : PairRep ⥤ DrinfeldCenter PairRep :=
  Center.ofBraided PairRep

noncomputable instance : pairCentre.Braided :=
  PrTensorLemmas.ofBraidedBraided PairRep

theorem centralize_pairCentre (X : PairRep) :
    Centralize (pairCentre.obj X) (toCentre pointAlg) :=
  DrinfeldCenter.hom_ext (SymmetricCategory.symmetry X pointAlg)

/-- The free local modules over the functions on the first factor, regarded in the centre. -/
noncomputable def freePair : PairRep ⥤ LocalMod (toCentre pointAlg) :=
  LocalMod.freeFunctor pairCentre centralize_pairCentre

noncomputable instance : freePair.Braided :=
  LocalMod.freeFunctorBraided pairCentre centralize_pairCentre

/-- The dimension of a sum of two representations. -/
theorem finrank_biprod (V W : PairRep) [Module.Finite ℂ V] [Module.Finite ℂ W] :
    Module.finrank ℂ ((V ⊞ W : PairRep) : Type) = Module.finrank ℂ V + Module.finrank ℂ W := by
  have := preservesBinaryBiproduct_of_preservesBiproduct (forget₂ PairRep (ModuleCat ℂ)) V W
  exact ((forget₂ PairRep (ModuleCat ℂ)).mapBiprod V W ≪≫
    ModuleCat.biprodIsoProd _ _).toLinearEquiv.finrank_eq.trans Module.finrank_prod

/-- For the functions on the first factor `ℤ/2` and the sign of the second factor, the algebra has
dimension four. -/
theorem finrank_localBosonAlgebra_sign :
    Module.finrank ℂ ((localBosonAlgebra (freePair.obj signRep) (mapSquare freePair signSquare)
      (braiding_obj_eq_id freePair braiding_sign)).X.1.X : PairRep) = 4 := by
  obtain ⟨i⟩ := nonempty_localBosonAlgebra_iso (freePair.obj signRep)
    (mapSquare freePair signSquare) (braiding_obj_eq_id freePair braiding_sign)
  have : Module.Finite ℂ (signRep ⊗ pointAlg : PairRep) :=
    inferInstanceAs (Module.Finite ℂ (TensorProduct ℂ ℂ (ℂ × ℂ)))
  have h1 : Module.finrank ℂ (signRep ⊗ pointAlg : PairRep) = 2 :=
    (Module.finrank_tensorProduct (R := ℂ) (S := ℂ) (M := ℂ) (M' := ℂ × ℂ)).trans (by simp)
  have h2 : Module.finrank ℂ pointAlg = 2 :=
    (Module.finrank_prod (R := ℂ) (M := ℂ) (M' := ℂ)).trans (by simp)
  refine ((forget₂ PairRep (ModuleCat ℂ)).mapIso i).toLinearEquiv.finrank_eq.trans
    ((finrank_biprod pointAlg (signRep ⊗ pointAlg)).trans ?_)
  rw [h1, h2]

/-- Morphisms from the unit object to a sum whose second summand has no invariants. -/
theorem finrank_hom_biprod {V W : PairRep} (h : ∀ f : 𝟙_ PairRep ⟶ W, f = 0) :
    Module.finrank ℂ (𝟙_ PairRep ⟶ V ⊞ W) = Module.finrank ℂ (𝟙_ PairRep ⟶ V) :=
  (LinearEquiv.ofBijective (Linear.rightComp ℂ (𝟙_ PairRep) (biprod.fst : V ⊞ W ⟶ V))
    ⟨fun _ _ hfg => biprod.hom_ext _ _ hfg ((h _).trans (h _).symm), fun g =>
      ⟨g ≫ biprod.inl, by simp⟩⟩).finrank_eq

/-- The free module on the sign of the second factor has no invariants. -/
theorem hom_sign_eq_zero (f : 𝟙_ PairRep ⟶ signRep ⊗ pointAlg) : f = 0 := by
  have h := Rep.applyAsHom_comm f ((1, -1) : ℤˣ × ℤˣ)
  rw [applyAsHom_eq_neg_id (signRep ⊗ pointAlg) _ (LinearMap.congr_fun (f := TensorProduct.map
      (scalarRep chi₂ ℂ (1, -1)) (chargeRep (1, -1))) (g := -LinearMap.id) <|
        TensorProduct.ext' fun x y => by simp [scalarRep_apply, chi₂_apply, chargeRep_apply,
          TensorProduct.neg_tmul]),
    applyAsHom_eq_id (𝟙_ PairRep) _ fun x => rfl, Preadditive.comp_neg, Category.comp_id,
    Category.id_comp] at h
  have h2 : (2 : ℂ) • f = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h]
    exact neg_add_cancel f
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- For the functions on the first factor `ℤ/2` and the sign of the second factor, the invariants of
the algebra are the scalars. -/
theorem finrank_hom_localBosonAlgebra_sign :
    Module.finrank ℂ (𝟙_ PairRep ⟶ (localBosonAlgebra (freePair.obj signRep)
      (mapSquare freePair signSquare) (braiding_obj_eq_id freePair braiding_sign)).X.1.X) = 1 := by
  obtain ⟨i⟩ := nonempty_localBosonAlgebra_iso (freePair.obj signRep)
    (mapSquare freePair signSquare) (braiding_obj_eq_id freePair braiding_sign)
  exact (Linear.homCongr ℂ (Iso.refl (𝟙_ PairRep)) i).finrank_eq.trans
    ((finrank_hom_biprod hom_sign_eq_zero).trans
      (finrank_hom_unit_permAlg (MonoidHom.fst ℤˣ ℤˣ) (-1, 1) (by decide)))

end Sign

end Published5
