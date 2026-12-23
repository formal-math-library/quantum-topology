/-
Tests for the completion of a linear monoidal category under finite direct sums.
-/
import Canon.TensorCat.AdditiveCompletion
import Canon.TensorCat.LinearMonoidalCat.Sanity
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Order.Field.Rat
import Canon.Lemmas.CategoryTheory.MatMonoidal.Symmetric
import Canon.Lemmas.TensorCat.PointedPivotal
import Canon.Lemmas.TensorCat.PointedExamples
import Canon.Lemmas.CategoryTheory.MatMonoidal.Loop

/-!
# Tests: completion under finite direct sums

* The entries of scalar multiples, tensor products, braidings and induced twists are those of `C`;
  the dual of a family is the family of the duals, with the evaluations of the members as
  entries of its evaluation.
* The inclusion is linear and monoidal, preserves duals and the induced twists; symmetry
  transfers, and odd lines anticommute.
* On families of even and odd lines the twist induced by the sign of the parity is `1` on even
  and `-1` on odd members, and the loop of one even and one odd line is `2` with this twist and
  `0` with the identity in its place.
* Every family is the direct sum of its members, and over vector spaces over `ℚ` the empty family
  is not isomorphic to the unit.
-/

noncomputable section

namespace TensorCat.AdditiveCompletionTest

open CategoryTheory MonoidalCategory

universe w v u

attribute [local instance] CategoryTheory.Mat_.instMonoidalCategoryStruct_canon
  CategoryTheory.Mat_.instMonoidalCategory_canon

variable {k : Type w} [Field k] {C : LinearMonoidalCat.{w, v, u} k}

/-- The entry of a morphism of families. -/
abbrev entry {M N : additiveCompletion C} (f : M ⟶ N) (i : Mat_.ι (C := C) M)
    (j : Mat_.ι (C := C) N) : Mat_.X (C := C) M i ⟶ Mat_.X (C := C) N j :=
  (f : (M : Mat_ C.carrier) ⟶ N) i j

/-- The family with one member. -/
abbrev one (X : C) : additiveCompletion C :=
  (additiveCompletion.embedding C).obj X

/-- The inclusion has the object as the one member and the morphism as the one entry. -/
theorem embedding_entry {X Y : C} (f : X ⟶ Y) :
    Mat_.X (C := C) (one X) PUnit.unit = X ∧
      entry ((additiveCompletion.embedding C).map f) PUnit.unit PUnit.unit = f :=
  ⟨rfl, rfl⟩

/-- The inclusion is bijective on morphisms. -/
theorem embedding_map_bijective (X Y : C) :
    Function.Bijective fun f : X ⟶ Y => (additiveCompletion.embedding C).map f :=
  (embeddingHomLinearEquiv (k := k) C.carrier X Y).bijective

/-- The inclusion is linear and monoidal, and braided when `C` is braided. -/
theorem embedding_monoidal :
    (∀ {X Y : C} (r : k) (f : X ⟶ Y), (additiveCompletion.embedding C).map (r • f) =
        r • (additiveCompletion.embedding C).map f) ∧
      Nonempty (additiveCompletion.embedding C).Monoidal ∧
      ∀ [BraidedCategory C], Nonempty (additiveCompletion.embedding C).Braided :=
  ⟨fun r f => (embeddingHomLinearEquiv (k := k) C.carrier _ _).map_smul r f,
    ⟨Mat_.embeddingFunctorMonoidal (C := C.carrier)⟩,
    fun {_} => ⟨Mat_.embeddingBraided (C := C.carrier)⟩⟩

/-- Universal property of the inclusion: an additive functor to a category with finite direct
sums extends along it, uniquely up to isomorphism. -/
theorem embedding_extension {D : Type u} [Category.{v} D] [Preadditive D]
    [Limits.HasFiniteBiproducts D] (F : C.carrier ⥤ D) [F.Additive] :
    ∃ G : additiveCompletion C ⥤ D, Nonempty (additiveCompletion.embedding C ⋙ G ≅ F) ∧
      ∀ (G' : additiveCompletion C ⥤ D) [G'.Additive],
        (additiveCompletion.embedding C ⋙ G' ≅ F) → Nonempty (G' ≅ G) :=
  ⟨Mat_.lift F, ⟨Mat_.embeddingLiftIso F⟩,
    fun G' hG' α => ⟨@Mat_.liftUnique _ _ _ _ _ _ _ F _ G' hG' α⟩⟩

/-- Scalar multiples are taken entry by entry. -/
theorem smul_entry {M N : additiveCompletion C} (r : k) (f : M ⟶ N) (i : Mat_.ι (C := C) M)
    (j : Mat_.ι (C := C) N) : entry (r • f) i j = r • entry f i j :=
  rfl

/-- The members of a tensor product are the tensor products of the members. -/
theorem tensor_member (M N : additiveCompletion C) (i : Mat_.ι (C := C) M)
    (j : Mat_.ι (C := C) N) :
    Mat_.X (C := C) (M ⊗ N) (i, j) = Mat_.X (C := C) M i ⊗ Mat_.X (C := C) N j :=
  rfl

/-- The entries of a tensor product of morphisms are the tensor products of the entries. -/
theorem tensor_entry {M M' N N' : additiveCompletion C} (f : M ⟶ M') (g : N ⟶ N')
    (i : Mat_.ι (C := C) M) (j : Mat_.ι (C := C) N) (i' : Mat_.ι (C := C) M')
    (j' : Mat_.ι (C := C) N') :
    entry (f ⊗ₘ g) (i, j) (i', j') = entry f i i' ⊗ₘ entry g j j' :=
  rfl

/-- The unit is the unit of `C` alone. -/
theorem unit_member : Mat_.X (C := C) (𝟙_ (additiveCompletion C)) PUnit.unit = 𝟙_ C :=
  rfl

/-- The braiding of two families has the braidings of the members as entries. -/
theorem braiding_entry [BraidedCategory C] (M N : additiveCompletion C)
    (i : Mat_.ι (C := C) M) (j : Mat_.ι (C := C) N) :
    entry (β_ M N).hom (i, j) (j, i) = (β_ (Mat_.X (C := C) M i) (Mat_.X (C := C) N j)).hom :=
  Mat_.mono_apply_self (M := Mat_.tensorObj (C := C.carrier) M N)
    (N := Mat_.tensorObj (C := C.carrier) N M) (fun p => (p.2, p.1))
    (fun p => (β_ (Mat_.X (C := C) M p.1) (Mat_.X (C := C) N p.2)).hom) (i, j)

/-- Symmetry transfers: the completion of a symmetric category is symmetric. -/
theorem braiding_symmetry [BraidedCategory C]
    (h : ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y)) (M N : additiveCompletion C) :
    (β_ M N).hom ≫ (β_ N M).hom = 𝟙 (M ⊗ N) :=
  letI : SymmetricCategory C.carrier := { symmetry := h }
  (Mat_.symmetricCategory (C := C.carrier)).symmetry M N

/-- Even and odd lines over `ℚ`, with the sign braiding. -/
abbrev superLines : LinearMonoidalCat.{0, 0, 0} ℚ where
  carrier := Pointed (Pointed.superBicharacter ℚ)

/-- The family of one even and one odd line. -/
abbrev evenOdd : additiveCompletion superLines :=
  (⟨Bool, fun i => ⟨if i then 1 else 0⟩⟩ : Mat_ (Pointed (Pointed.superBicharacter ℚ)))

/-- Value: exchanging two such families costs a sign exactly when both members are odd. -/
theorem superLines_braiding_value :
    Pointed.scalar (entry (β_ evenOdd evenOdd).hom (true, true) (true, true)) = -1 ∧
      Pointed.scalar (entry (β_ evenOdd evenOdd).hom (true, false) (false, true)) = 1 ∧
      Pointed.scalar (entry (β_ evenOdd evenOdd).hom (false, false) (false, false)) = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [braiding_entry (C := superLines)] <;>
    exact (Pointed.scalar_braiding_hom _ _).trans (by
      simp [Pointed.superBicharacter, Bicharacter.ofSign_toFun, Pointed.superSign])

/-- The dual of a family is the family of the duals. -/
theorem rightDual_member [RightRigidCategory C] (M : additiveCompletion C)
    (i : Mat_.ι (C := C) M) :
    Mat_.X (C := C) (Mᘁ : additiveCompletion C) i = ((Mat_.X (C := C) M i)ᘁ : C) :=
  rfl

/-- The evaluation of a family has the evaluations of the members on the diagonal and zero off
it. -/
theorem evaluation_entry [RightRigidCategory C] (M : additiveCompletion C)
    (i : Mat_.ι (C := C) M) :
    entry (ε_ M (Mᘁ : additiveCompletion C)) (i, i) PUnit.unit =
        ε_ (Mat_.X (C := C) M i) ((Mat_.X (C := C) M i)ᘁ) ∧
      ∀ j, i ≠ j → entry (ε_ M (Mᘁ : additiveCompletion C)) (i, j) PUnit.unit = 0 :=
  ⟨Mat_.evaluation_apply_self (M : Mat_ C.carrier) i,
    fun _ h => Mat_.evaluation_apply_of_ne (M : Mat_ C.carrier) h⟩

/-- The induced automorphism has the components of `θ` on the diagonal. -/
theorem additiveTwist_entry (θ : 𝟭 C ≅ 𝟭 C) (M : additiveCompletion C)
    (i : Mat_.ι (C := C) M) :
    entry ((additiveTwist θ).hom.app M) i i = θ.hom.app (Mat_.X (C := C) M i) ∧
      entry ((additiveTwist θ).inv.app M) i i = θ.inv.app (Mat_.X (C := C) M i) :=
  ⟨Mat_.mono_apply_self (M := (M : Mat_ C.carrier)) (N := M) id
      (fun j => θ.hom.app (Mat_.X (C := C) M j)) i,
    Mat_.mono_apply_self (M := (M : Mat_ C.carrier)) (N := M) id
      (fun j => θ.inv.app (Mat_.X (C := C) M j)) i⟩

/-- The inclusion preserves duals: the dual of a family with one member is the family of the dual,
paired by the evaluation and coevaluation of the member. -/
theorem embedding_rightDual [RightRigidCategory C] (X : C) :
    ((one X)ᘁ : additiveCompletion C) = one (Xᘁ : C) ∧
      entry (ε_ (one X) ((one X)ᘁ : additiveCompletion C)) (PUnit.unit, PUnit.unit) PUnit.unit =
          ε_ X (Xᘁ : C) ∧
      entry (η_ (one X) ((one X)ᘁ : additiveCompletion C)) PUnit.unit (PUnit.unit, PUnit.unit) =
          η_ X (Xᘁ : C) :=
  ⟨rfl, Mat_.evaluation_apply_self (one X : Mat_ C.carrier) PUnit.unit,
    Mat_.coevaluation_apply_self (one X : Mat_ C.carrier) PUnit.unit⟩

/-- The coevaluation of a family has the coevaluations of the members on the diagonal and zero
off it. -/
theorem coevaluation_entry [RightRigidCategory C] (M : additiveCompletion C)
    (i : Mat_.ι (C := C) M) :
    entry (η_ M (Mᘁ : additiveCompletion C)) PUnit.unit (i, i) =
        η_ (Mat_.X (C := C) M i) ((Mat_.X (C := C) M i)ᘁ) ∧
      ∀ j, i ≠ j → entry (η_ M (Mᘁ : additiveCompletion C)) PUnit.unit (i, j) = 0 :=
  ⟨Mat_.coevaluation_apply_self (M : Mat_ C.carrier) i,
    fun _ h => Mat_.coevaluation_apply_of_ne (M : Mat_ C.carrier) h⟩

/-- On a family with one member the induced automorphism is the image of `θ`. -/
theorem additiveTwist_embedding (θ : 𝟭 C ≅ 𝟭 C) (X : C) :
    (additiveTwist θ).hom.app (one X) =
      (additiveCompletion.embedding C).map (θ.hom.app X) :=
  Mat_.hom_ext _ _ fun i j => by
    obtain ⟨⟩ := i
    obtain ⟨⟩ := j
    exact Mat_.mono_apply_self (M := (one X : Mat_ C.carrier)) (N := one X) id
      (fun _ => θ.hom.app X) PUnit.unit

/-- A ribbon structure induces a ribbon structure. -/
theorem additiveTwist_isRibbon [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
    (h : IsRibbon θ) : IsRibbon (additiveTwist θ) :=
  isRibbon_additiveTwist h

/-- The sign of the parity, a ribbon structure on even and odd lines. -/
abbrev parityTwist : 𝟭 superLines ≅ 𝟭 superLines :=
  Pointed.quadraticTwist (Pointed.superBicharacter ℚ)

/-- Values: the parity twist of one even and one odd line is `1` on the even line, `-1` on the
odd one and zero between the two; it is a ribbon structure of the completion. -/
theorem additiveTwist_value :
    Pointed.scalar (entry ((additiveTwist parityTwist).hom.app evenOdd) false false) = 1 ∧
      Pointed.scalar (entry ((additiveTwist parityTwist).hom.app evenOdd) true true) = -1 ∧
      entry ((additiveTwist parityTwist).hom.app evenOdd) true false = 0 ∧
      IsRibbon (additiveTwist parityTwist) := by
  refine ⟨?_, ?_, Mat_.mono_apply_of_ne (M := (evenOdd : Mat_ superLines.carrier)) (N := evenOdd)
    id (fun i => parityTwist.hom.app (Mat_.X (C := superLines) evenOdd i))
    (i := true) (j := false) (fun h : true = false => Bool.noConfusion h),
    additiveTwist_isRibbon (Pointed.isRibbon_quadraticTwist _)⟩ <;>
    rw [(additiveTwist_entry parityTwist evenOdd _).1] <;>
    refine (Pointed.scalar_autOfUnits_hom_app _ _).trans ?_ <;>
    simp [Bicharacter.quadratic, Pointed.superBicharacter, Bicharacter.ofSign_toFun,
      Pointed.superSign]

/-- The loop of a family of lines: its coevaluation, an automorphism of the identity, the braiding
and its evaluation. -/
def loop (θ : 𝟭 superLines ≅ 𝟭 superLines) (M : additiveCompletion superLines) :
    𝟙_ (additiveCompletion superLines) ⟶ 𝟙_ (additiveCompletion superLines) :=
  η_ M (Mᘁ : additiveCompletion superLines) ≫
    ((additiveTwist θ).hom.app M ⊗ₘ 𝟙 (Mᘁ : additiveCompletion superLines)) ≫
      (β_ M (Mᘁ : additiveCompletion superLines)).hom ≫ ε_ M (Mᘁ : additiveCompletion superLines)

/-- The loop of a line of degree `x`: the scalar of the automorphism times that of the braiding
with the dual line. -/
theorem scalar_loop (θ : 𝟭 (Pointed (Pointed.superBicharacter ℚ)) ≅ 𝟭 _)
    (x : Pointed (Pointed.superBicharacter ℚ)) :
    Pointed.scalar (η_ x (xᘁ) ≫ θ.hom.app x ▷ (xᘁ : Pointed (Pointed.superBicharacter ℚ)) ≫
        (β_ x (xᘁ : Pointed (Pointed.superBicharacter ℚ))).hom ≫ ε_ x (xᘁ)) =
      Pointed.scalar (θ.hom.app x) * (Pointed.superBicharacter ℚ).toFun x.deg (-x.deg) := by
  simp [mul_comm]

/-- Values: one even and one odd line have dimension `2` for the parity twist, and their loop is
`0` with the identity in place of the twist. -/
theorem loop_value :
    Pointed.scalar (entry (loop parityTwist evenOdd) PUnit.unit PUnit.unit) = 2 ∧
      Pointed.scalar (entry (loop (Iso.refl _) evenOdd) PUnit.unit PUnit.unit) = 0 := by
  refine ⟨?_, ?_⟩ <;>
    refine (congrArg Pointed.scalar (Mat_.loop_apply (C := superLines.carrier) _
      (evenOdd : Mat_ superLines.carrier))).trans ?_ <;>
    erw [Fintype.sum_bool, Pointed.scalar_add, scalar_loop, scalar_loop]
  · norm_num [Pointed.quadraticTwist, Bicharacter.quadratic, Pointed.superBicharacter,
      Bicharacter.ofSign_toFun, Pointed.superSign]
  · norm_num [Pointed.superBicharacter, Bicharacter.ofSign_toFun, Pointed.superSign]

/-- Every family is the direct sum of its members. -/
theorem exists_bicone (M : additiveCompletion C) :
    ∃ (n : ℕ) (a : Fin n → C.carrier)
      (b : Limits.Bicone fun i => (Mat_.embedding C.carrier).obj (a i)),
      Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ (M : Mat_ C.carrier)) :=
  exists_bicone_embedding (M : Mat_ C.carrier)

/-- Over vector spaces over `ℚ` the empty family is not isomorphic to the unit. -/
theorem vect_empty_not_iso_unit :
    IsEmpty ((⟨PEmpty, PEmpty.elim⟩ : Mat_ (LinearMonoidalCatSanity.vect ℚ).carrier) ≅
      (𝟙_ (additiveCompletion (LinearMonoidalCatSanity.vect ℚ)) :
        Mat_ (LinearMonoidalCatSanity.vect ℚ).carrier)) := by
  refine ⟨fun f => ?_⟩
  let e : (⟨PEmpty, PEmpty.elim⟩ : Mat_ (LinearMonoidalCatSanity.vect ℚ).carrier) ≅
      Mat_.unitSingle := f
  have h0 : e.inv = 0 := by
    ext i j
    exact j.elim
  have h := e.inv_hom_id
  rw [h0, Limits.zero_comp] at h
  have h' : (0 : (𝟙_ (ModuleCat.{0} ℚ)) ⟶ 𝟙_ _) = 𝟙 _ :=
    (congrFun (congrFun h PUnit.unit) PUnit.unit).trans (Mat_.id_apply_self _ _)
  exact one_ne_zero (α := ℚ)
    (congrArg (fun f : 𝟙_ (ModuleCat.{0} ℚ) ⟶ 𝟙_ _ => f.hom (1 : ℚ)) h'.symm)

end TensorCat.AdditiveCompletionTest

end
