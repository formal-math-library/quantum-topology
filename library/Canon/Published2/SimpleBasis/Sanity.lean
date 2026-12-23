import Canon.Published2.SimpleBasis
import Canon.Lemmas.Links2.FiniteSemisimple.SimpleBasis
import Canon.Lemmas.TensorCat.SimpleClass
import Canon.Lemmas.Export.Invariant.SimpleRepresentatives
import Canon.CategoryTheory.Linear.FiniteSemisimple.Sanity
import Canon.CategoryTheory.Monoidal.Fusion.Dualizable
import Canon.TensorCat.SplittingFamily
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Tests for bases of simple objects

* Every finite semisimple category has a basis of simple objects, and any two differ by a bijection
  and isomorphisms.  A basis is finite, and every object is a direct sum of members.
* A basis is a complete family of simple objects without isomorphic members, as the library has it,
  in a finite semisimple category.
* In an abelian category with finite-dimensional spaces of morphisms the bases are the finite
  families of nonzero objects, without morphisms between different ones, whose finite direct sums
  are all objects.
* Over an algebraically closed field a basis is a splitting family of simple objects.
* The line is a basis of the finite-dimensional vector spaces.  The complex line is one of the
  complex vector spaces over the real numbers, with a larger algebra of endomorphisms.
* The line taken twice and the empty family are no bases of the vector spaces, and the real line is
  none over the rational numbers.
-/

namespace Published2.FiniteSemisimple.Sanity

open CategoryTheory Limits TensorCat

universe w v u

section General

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  {ι : Type*} {S : ι → C}

/-- A basis of simple objects is a finite family, and every object is a direct sum of finitely many
of its members. -/
theorem finite_and_exists_bicone (h : IsSimpleBasis k S) :
    Finite ι ∧ ∀ X : C, ∃ (n : ℕ) (a : Fin n → ι) (b : Bicone fun m => S (a m)),
      Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ X) :=
  ⟨h.finite, h.exists_bicone⟩

/-- Every finite semisimple category has a basis of simple objects: the chosen representatives of
the isomorphism classes of simple objects are one. -/
theorem isSimpleBasis_out (hC : Linear.IsFiniteSemisimple k C) :
    IsSimpleBasis k fun a : TensorCat.SimpleClass C => a.out where
  isFiniteSemisimple := hC
  simple _ := inferInstance
  eq_of_iso e := TensorCat.SimpleClass.eq_of_nonempty_out_iso ⟨e⟩
  exists_iso T hT := TensorCat.SimpleClass.exists_nonempty_iso_out T hT

/-- Two bases of simple objects differ by a bijection of the index sets and isomorphisms. -/
theorem exists_equiv (h : IsSimpleBasis k S) {κ : Type*} {T : κ → C} (h' : IsSimpleBasis k T) :
    ∃ e : ι ≃ κ, ∀ i, Nonempty (S i ≅ T (e i)) := by
  choose F hF using fun i => have := h.simple i; h'.exists_iso (S i)
  choose G hG using fun i => have := h'.simple i; h.exists_iso (T i)
  exact ⟨⟨F, G, fun i => h.eq_of_iso ((hG _).some.symm ≪≫ (hF i).some.symm),
    fun i => h'.eq_of_iso ((hF _).some.symm ≪≫ (hG i).some.symm)⟩, hF⟩

/-- A family is a basis of simple objects exactly when the category is finite semisimple and the
family is a complete family of simple objects in which different members are not isomorphic. -/
theorem iff_isSimpleRepresentativeFamily :
    IsSimpleBasis k S ↔ Linear.IsFiniteSemisimple k C ∧ IsSimpleRepresentativeFamily S :=
  ⟨fun h => ⟨h.1, h.simple, fun _ _ ⟨e⟩ => h.eq_of_iso e, fun X _ => h.exists_iso X⟩,
    fun ⟨hC, h⟩ => ⟨hC, h.simple, fun e => h.injective _ _ ⟨e⟩, fun T hT => h.complete T hT⟩⟩

end General

section Abelian

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  {ι : Type*} {S : ι → C}

/-- In an abelian category a basis of simple objects is the same as a finite family of nonzero
objects, without nonzero morphisms between different ones, such that every object is a direct sum
of finitely many of them, if the spaces of morphisms are finite-dimensional. -/
theorem iff_of_homFinite (hC : ∀ X Y : C, Module.Finite k (X ⟶ Y)) [Finite ι] :
    IsSimpleBasis k S ↔ (∀ i, ¬ IsZero (S i)) ∧ (∀ i j, i ≠ j → ∀ f : S i ⟶ S j, f = 0) ∧
      ∀ X : C, ∃ (n : ℕ) (a : Fin n → ι) (b : Bicone fun m => S (a m)),
        Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ X) :=
  isSimpleBasis_iff.trans ⟨fun h => h.2.2, fun h => ⟨inferInstance, hC, h⟩⟩

/-- Over an algebraically closed field a basis of simple objects of an abelian category is a
splitting family of simple objects: the endomorphisms of its members are the scalars, and the
morphisms between two objects are decomposed by composition through the members. -/
theorem isSimpleSplittingFamily [IsAlgClosed k] (h : IsSimpleBasis k S) :
    IsSimpleSplittingFamily k S := by
  have : TensorCat.IsSemisimple C := ⟨fun X =>
    have ⟨n, T, b, hT, hb, ⟨e⟩⟩ := h.isFiniteSemisimple.1.isSemisimpleObject X
    ⟨n, T, b, hT, hb, ⟨e.symm⟩⟩⟩
  have hS : ∀ i, IsSimpleObject k (S i) := fun i => by
    have := h.simple i
    have := h.isFiniteSemisimple.2.1 (S i) (S i)
    have : Nontrivial (End (S i)) := ⟨𝟙 _, 0, id_nonzero _⟩
    exact ⟨(algebraMap k (End (S i))).injective, fun f => endomorphism_simple_eq_smul_id k f⟩
  exact ⟨hS, Export.isSplittingFamily_of_representatives hS fun X _ =>
    have ⟨i, ⟨e⟩⟩ := h.exists_iso X
    ⟨i, ⟨e⟩, fun j ⟨e'⟩ => h.eq_of_iso (e'.symm ≪≫ e)⟩⟩

end Abelian

section Examples

/-- The line is a basis of simple objects of the finite-dimensional vector spaces over a field. -/
theorem isSimpleBasis_fgModuleCat (k : Type) [Field k] :
    IsSimpleBasis k fun _ : Unit => FGModuleCat.of k k where
  isFiniteSemisimple := ⟨FGModuleCat.isSemisimpleCategory k, fun _ _ => inferInstance,
    {FGModuleCat.of k k}, fun T _ =>
      ⟨_, Finset.mem_singleton_self _, FGModuleCat.nonempty_iso_self_of_simple T⟩⟩
  simple _ := FGModuleCat.simple_self k
  eq_of_iso _ := rfl
  exists_iso T _ := ⟨(), FGModuleCat.nonempty_iso_self_of_simple T⟩

/-- The finite-dimensional complex vector spaces, as a linear category over the real numbers, have
the complex line as a basis of simple objects. Its endomorphisms are the complex numbers, a real
algebra of dimension two. -/
theorem isSimpleBasis_complex :
    IsSimpleBasis ℝ (fun _ : Unit => FGModuleCat.of ℂ ℂ) ∧
      Module.finrank ℝ (FGModuleCat.of ℂ ℂ ⟶ FGModuleCat.of ℂ ℂ) = 2 := by
  refine ⟨{ isFiniteSemisimple := ⟨FGModuleCat.isSemisimpleCategory ℂ, fun X Y => ?_,
              {FGModuleCat.of ℂ ℂ}, fun T _ =>
                ⟨_, Finset.mem_singleton_self _, FGModuleCat.nonempty_iso_self_of_simple T⟩⟩
            simple _ := FGModuleCat.simple_self ℂ
            eq_of_iso _ := rfl
            exists_iso T _ := ⟨(), FGModuleCat.nonempty_iso_self_of_simple T⟩ }, ?_⟩
  · have : IsScalarTower ℝ ℂ (X ⟶ Y) := ⟨fun r c f => by
      ext x
      exact smul_assoc r c (f.hom.hom x)⟩
    exact Module.Finite.trans ℂ (X ⟶ Y)
  · let e : (FGModuleCat.of ℂ ℂ ⟶ FGModuleCat.of ℂ ℂ) ≃ₗ[ℝ] ℂ :=
      { toFun := fun f => f.hom.hom (1 : ℂ)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun z => FGModuleCat.ofHom (LinearMap.toSpanSingleton ℂ ℂ z)
        left_inv := fun f => by
          ext
          exact one_smul ℂ _
        right_inv := fun z => one_smul ℂ z }
    rw [e.finrank_eq, Complex.finrank_real_complex]

/-- The finite-dimensional real vector spaces, as a linear category over the rational numbers, have
no basis of simple objects, although the real line is, up to isomorphism, their only simple object:
its endomorphisms have infinite dimension. -/
theorem not_isSimpleBasis_rat : ¬ IsSimpleBasis ℚ fun _ : Unit => FGModuleCat.of ℝ ℝ := fun h =>
  not_isFiniteSemisimple_rat_fgModuleCat_real h.isFiniteSemisimple

/-- The line taken twice is no basis of simple objects: its class would occur twice. -/
theorem not_isSimpleBasis_twice (k : Type) [Field k] :
    ¬ IsSimpleBasis k fun _ : Bool => FGModuleCat.of k k := fun h =>
  Bool.noConfusion (h.eq_of_iso (i := true) (j := false) (Iso.refl _))

/-- The empty family is no basis of simple objects of the vector spaces: the line is missing. -/
theorem not_isSimpleBasis_empty (k : Type) [Field k] :
    ¬ IsSimpleBasis k fun a : Empty => (a.elim : FGModuleCat.{0} k) := fun h =>
  have := FGModuleCat.simple_self k
  (h.exists_iso (FGModuleCat.of k k)).elim fun a _ => a.elim

end Examples

end Published2.FiniteSemisimple.Sanity
