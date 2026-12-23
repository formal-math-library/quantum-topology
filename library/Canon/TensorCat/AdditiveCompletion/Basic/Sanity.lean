/-
Tests for the completion of a linear monoidal category under finite direct sums.
-/
import Canon.TensorCat.AdditiveCompletion.Basic
import Canon.TensorCat.LinearMonoidalCat.Sanity
import Canon.Lemmas.TensorCat.PointedExamples
import Canon.Lemmas.TensorCat.PointedPivotal
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Order.Field.Rat

/-!
# Tests: completion under finite direct sums

* The entries of scalar multiples, tensor products, unitors and associators are those of `C`, and
  linear functors to categories with finite direct sums extend.
* Every two objects have a direct sum, every family is the direct sum of its members, and over
  vector spaces over `ℚ` the empty family is not isomorphic to the unit.
* The inclusion by families with one member is fully faithful and monoidal.
* The completion of the even and the odd line over `ℚ`: the space of morphisms between two
  families has a dimension counting the pairs of members of equal degree, so one even and one odd
  line have a two-dimensional algebra of endomorphisms and are no single line, and their square
  has a four-dimensional space of morphisms to them.
-/

noncomputable section

namespace TensorCat.AdditiveCompletion.BasicTest

open CategoryTheory MonoidalCategory

universe w v u

attribute [local instance] CategoryTheory.Mat_.instMonoidalCategoryStruct_canon
  CategoryTheory.Mat_.instMonoidalCategory_canon matCompletionLinear

variable {k : Type w} [Field k] {C : LinearMonoidalCat.{w, v, u} k}

/-- The entry of a morphism of families. -/
abbrev entry {M N : additiveCompletion C} (f : M ⟶ N) (i : Mat_.ι (C := C) M)
    (j : Mat_.ι (C := C) N) : Mat_.X (C := C) M i ⟶ Mat_.X (C := C) N j :=
  (f : (M : Mat_ C.carrier) ⟶ N) i j

/-- Scalar multiples are taken entry by entry. -/
theorem smul_entry {M N : additiveCompletion C} (r : k) (f : M ⟶ N) (i : Mat_.ι (C := C) M)
    (j : Mat_.ι (C := C) N) : entry (r • f) i j = r • entry f i j :=
  rfl

/-- The members of a tensor product are the tensor products of the members. -/
theorem tensor_member (M N : additiveCompletion C) (i : Mat_.ι (C := C) M)
    (j : Mat_.ι (C := C) N) :
    Mat_.X (C := C) (M ⊗ N : additiveCompletion C) (i, j) =
      Mat_.X (C := C) M i ⊗ Mat_.X (C := C) N j :=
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

/-- Two objects of the completion have a direct sum. -/
theorem hasBinaryBiproduct (M N : additiveCompletion C) : Limits.HasBinaryBiproduct M N :=
  haveI : Limits.HasFiniteBiproducts (additiveCompletion C) :=
    inferInstanceAs (Limits.HasFiniteBiproducts (Mat_ C.carrier))
  haveI := Limits.hasBinaryBiproducts_of_finite_biproducts (additiveCompletion C)
  inferInstance

/-- The empty family is a zero object of every completion. -/
theorem hasZeroObject (C : LinearMonoidalCat.{w, v, u} k) :
    Limits.HasZeroObject (additiveCompletion C) :=
  (inferInstance : Limits.HasZeroObject (Mat_ C.carrier))

/-- Objects and morphisms are those of Mathlib's category of matrices over `C`. -/
theorem eq_mat (C : LinearMonoidalCat.{w, v, u} k) :
    (additiveCompletion C : Type max u 1) = Mat_ C.carrier ∧
      HEq (additiveCompletion C).category (inferInstance : Category (Mat_ C.carrier)) :=
  ⟨rfl, HEq.rfl⟩

/-- The unitors and the associator of families have those of the members as entries. -/
theorem leftUnitor_entry (M : additiveCompletion C) (i : Mat_.ι (C := C) M) :
    entry (λ_ M).hom (PUnit.unit, i) i = (λ_ (Mat_.X (C := C) M i)).hom :=
  Mat_.leftUnitor_hom_apply_self (M : Mat_ C.carrier) (PUnit.unit, i)

/-- The associator of families has that of the members as entries. -/
theorem associator_entry (M N K : additiveCompletion C) (i : Mat_.ι (C := C) M)
    (j : Mat_.ι (C := C) N) (l : Mat_.ι (C := C) K) :
    entry (α_ M N K).hom ((i, j), l) (i, (j, l)) =
      (α_ (Mat_.X (C := C) M i) (Mat_.X (C := C) N j) (Mat_.X (C := C) K l)).hom :=
  Mat_.associator_hom_apply_self (M : Mat_ C.carrier) N K ((i, j), l)

/-- Universal property: an additive linear functor to a category with finite direct sums extends
to an additive linear functor on the completion, uniquely up to isomorphism. -/
theorem exists_linear_extension {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
    [Limits.HasFiniteBiproducts D] (F : C.carrier ⥤ D) [F.Additive] [F.Linear k] :
    ∃ G : additiveCompletion C ⥤ D, G.Additive ∧
      (∀ {M N : additiveCompletion C} (r : k) (f : M ⟶ N), G.map (r • f) = r • G.map f) ∧
      Nonempty ((show C.carrier ⥤ additiveCompletion C from Mat_.embedding C.carrier) ⋙ G ≅ F) ∧
      ∀ (G' : additiveCompletion C ⥤ D) [G'.Additive],
        ((show C.carrier ⥤ additiveCompletion C from Mat_.embedding C.carrier) ⋙ G' ≅ F) →
          Nonempty (G' ≅ G) := by
  suffices hlin : ∀ {M N : Mat_ C.carrier} (r : k) (f : M ⟶ N),
      (Mat_.lift F).map (r • f) = r • (Mat_.lift F).map f from
    ⟨Mat_.lift F, Mat_.lift_additive F, hlin, ⟨Mat_.embeddingLiftIso F⟩,
      fun G' hG' α => ⟨@Mat_.liftUnique _ _ _ _ _ _ _ F _ G' hG' α⟩⟩
  intro M N r f
  refine Limits.biproduct.hom_ext _ _ fun j => Limits.biproduct.hom_ext' _ _ fun i => ?_
  simp only [Mat_.lift, Limits.biproduct.matrix_π, Limits.biproduct.ι_desc]
  erw [Linear.smul_comp, Linear.comp_smul, Limits.biproduct.matrix_π, Limits.biproduct.ι_desc]
  exact F.map_smul r (f i j)

/-- The inclusion by families with one member is fully faithful. -/
theorem inclusion_map_bijective (X Y : C) :
    Function.Bijective fun f : X ⟶ Y =>
      (show C.carrier ⥤ additiveCompletion C from Mat_.embedding C.carrier).map f :=
  (embeddingHomLinearEquiv (k := k) C.carrier X Y).bijective

/-- The inclusion by families with one member is linear and monoidal. -/
theorem inclusion_monoidal :
    (∀ {X Y : C} (r : k) (f : X ⟶ Y),
        (show C.carrier ⥤ additiveCompletion C from Mat_.embedding C.carrier).map (r • f) =
          r • (show C.carrier ⥤ additiveCompletion C from Mat_.embedding C.carrier).map f) ∧
      Nonempty (show C.carrier ⥤ additiveCompletion C from Mat_.embedding C.carrier).Monoidal :=
  ⟨fun r f => (embeddingHomLinearEquiv (k := k) C.carrier _ _).map_smul r f,
    ⟨Mat_.embeddingFunctorMonoidal (C := C.carrier)⟩⟩

/-- The even and the odd line over `ℚ`. -/
abbrev lines : LinearMonoidalCat.{0, 0, 0} ℚ where
  carrier := Pointed (Pointed.superBicharacter ℚ)

/-- The degree of a member of a family of lines. -/
abbrev degree (M : additiveCompletion lines) (i : Mat_.ι (C := lines) M) : ZMod 2 :=
  (Mat_.X (C := lines) M i : Pointed (Pointed.superBicharacter ℚ)).deg

/-- A morphism between families of lines is a scalar for each pair of members of equal degree. -/
def homEquiv (M N : additiveCompletion lines) :
    (M ⟶ N) ≃ₗ[ℚ]
      ({p : Mat_.ι (C := lines) M × Mat_.ι (C := lines) N //
        degree M p.1 = degree N p.2} → ℚ) where
  toFun f p := Pointed.scalar (entry f p.1.1 p.1.2)
  invFun g i j := ⟨if h : degree M i = degree N j then g ⟨(i, j), h⟩ else 0, fun h => dif_neg h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := by
    funext i j
    refine Pointed.hom_ext ?_
    show dite _ _ _ = _
    by_cases h : degree M i = degree N j
    · exact dif_pos h
    · exact (dif_neg h).trans (Pointed.scalar_eq_zero (entry f i j) h).symm
  right_inv g := funext fun p => dif_pos p.2

/-- The family of one even and one odd line. -/
abbrev evenOdd : additiveCompletion lines :=
  (⟨Bool, fun i => ⟨if i then 1 else 0⟩⟩ : Mat_ (Pointed (Pointed.superBicharacter ℚ)))

/-- A family of lines has finitely many members. -/
@[instance_reducible]
def indexFintype (M : additiveCompletion lines) : Fintype (Mat_.ι (C := lines) M) :=
  Mat_.fintype (M : Mat_ (Pointed (Pointed.superBicharacter ℚ)))

attribute [local instance] indexFintype

/-- The dimension of a space of morphisms between families of lines. -/
theorem finrank_hom (M N : additiveCompletion lines) :
    Module.finrank ℚ (M ⟶ N) =
      Fintype.card {p : Mat_.ι (C := lines) M × Mat_.ι (C := lines) N //
        degree M p.1 = degree N p.2} :=
  (homEquiv M N).finrank_eq.trans (Module.finrank_fintype_fun_eq_card ℚ)

/-- Values: one even and one odd line have two dimensions of endomorphisms, their tensor square
has four of morphisms to them, and the unit has one of endomorphisms. -/
theorem finrank_values :
    Module.finrank ℚ (evenOdd ⟶ evenOdd) = 2 ∧
      Module.finrank ℚ (evenOdd ⊗ evenOdd ⟶ evenOdd) = 4 ∧
      Module.finrank ℚ (𝟙_ (additiveCompletion lines) ⟶ 𝟙_ (additiveCompletion lines)) = 1 := by
  simp only [finrank_hom]
  exact ⟨rfl, rfl, rfl⟩

/-- One even and one odd line are no single line. -/
theorem evenOdd_not_iso_single (X : lines) :
    IsEmpty (evenOdd ≅
      (show lines.carrier ⥤ additiveCompletion lines from Mat_.embedding lines.carrier).obj X) := by
  refine ⟨fun e => ?_⟩
  have h := (Linear.homCongr ℚ e e).finrank_eq
  rw [finrank_values.1, finrank_hom] at h
  have h1 : Fintype.card {p : PUnit.{1} × PUnit.{1} // X.deg = X.deg} = 1 := by simp
  exact absurd (h.trans h1) (by decide)

/-- The vector spaces graded by the permutations of three letters. -/
abbrev permGraded : LinearMonoidalCat.{0, 0, 1} ℂ where
  carrier := VecG ℂ (1 : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) ℂˣ)

/-- The family with one member, the line in the degree of a transposition. -/
abbrev swapFamily (a b : Fin 3) : additiveCompletion permGraded :=
  (⟨PUnit, fun _ => (VecG.single ℂ 1 (Equiv.swap a b) : permGraded)⟩ : Mat_ permGraded.carrier)

/-- The families of the lines in the degrees of two transpositions multiply to the family of the
line in the degree of their product, in this order. -/
theorem graded_tensor_member :
    Nonempty (Mat_.X (C := permGraded)
      (swapFamily 0 1 ⊗ swapFamily 1 2 : additiveCompletion permGraded)
      (PUnit.unit, PUnit.unit) ≅
      VecG.single ℂ 1 (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2)) :=
  ⟨VecG.monoIso (Equiv.prodPUnit PUnit) (fun _ => rfl) (fun _ => 1)⟩

end TensorCat.AdditiveCompletion.BasicTest

end
