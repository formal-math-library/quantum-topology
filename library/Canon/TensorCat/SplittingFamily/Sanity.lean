import Canon.TensorCat.SplittingFamily
import Canon.Lemmas.Export.Invariant.SimpleRepresentatives
import Canon.Lemmas.TensorCat.SemisimpleSpherical
import Canon.Lemmas.TensorCat.SphericalExamples

/-!
# Tests for splitting families of simple objects

Finite-dimensional vector spaces are split by the ground field alone, and neither by no object,
by the field taken twice nor by the field and the plane.  The pointed category of a group is
split by one object of each degree and not by the unit alone when the group is not trivial.  In a
semisimple category with kernels a family with one member for each simple object, all with scalar
endomorphisms, is such a family, and conversely every simple object with scalar endomorphisms
occurs exactly once.
-/

namespace CategoryTheory

namespace SplittingFamilySanity

open TensorCat

universe w v u

section General

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  {ι : Type*} {J : ι → C}

/-- Every member is simple, so that requiring this is no restriction on a splitting family. -/
theorem isSimpleSplittingFamily_iff_isSplittingFamily :
    IsSimpleSplittingFamily k J ↔ IsSplittingFamily k J :=
  ⟨fun h => h.2, fun h => ⟨h.isSimpleObject, h⟩⟩

/-- Every object with scalar endomorphisms is isomorphic to exactly one member. -/
theorem existsUnique_iso (h : IsSimpleSplittingFamily k J) {X : C} (hX : IsSimpleObject k X) :
    ∃! a, Nonempty (X ≅ J a) :=
  h.2.existsUnique_iso hX

/-- There is no non-zero morphism between two different members. -/
theorem eq_zero_of_ne (h : IsSimpleSplittingFamily k J) {a b : ι} (hab : a ≠ b)
    (f : J a ⟶ J b) : f = 0 :=
  h.2.eq_zero_of_ne hab f

/-- One object with scalar endomorphisms for each isomorphism class of simple objects of a
semisimple category is a splitting family of simple objects. -/
theorem of_representatives [IsSemisimple C] [Limits.HasKernels C]
    (hsimple : ∀ a, IsSimpleObject k (J a))
    (hrep : ∀ X : C, Simple X → ∃! a, Nonempty (X ≅ J a)) : IsSimpleSplittingFamily k J :=
  ⟨hsimple, Export.isSplittingFamily_of_representatives hsimple hrep⟩

end General

/-- The ground field alone is a splitting family of simple objects of the category of
finite-dimensional vector spaces. -/
theorem isSimpleSplittingFamily_fgModuleCat (k : Type u) [Field k] :
    IsSimpleSplittingFamily k fun _ : Unit => FGModuleCat.of k k := by
  refine ⟨fun _ => (fgModuleCat_bijective_algebraMap_end_iff _).2 (Module.finrank_self k), ?_⟩
  exact isSplittingFamily_iff.2
    ⟨fun _ => (fgModuleCat_bijective_algebraMap_end_iff _).2 (Module.finrank_self k),
      fun i j hij => absurd (Subsingleton.elim i j) hij,
      fgModuleCat_exists_sum_comp_eq_id _ () (Iso.refl _)⟩

/-- No object at all is no splitting family of vector spaces. -/
theorem not_isSimpleSplittingFamily_empty :
    ¬ IsSimpleSplittingFamily ℚ (fun a : Empty => (a.elim : FGModuleCat.{0} ℚ)) := fun h =>
  (h.2.existsUnique_iso ((fgModuleCat_bijective_algebraMap_end_iff
    (FGModuleCat.of ℚ ℚ)).2 (Module.finrank_self ℚ))).exists.elim fun a _ => a.elim

/-- The ground field taken twice is no splitting family: its class would occur twice. -/
theorem not_isSimpleSplittingFamily_twice :
    ¬ IsSimpleSplittingFamily ℚ (fun _ : Bool => FGModuleCat.of ℚ ℚ) := fun h =>
  Bool.noConfusion (h.2.2.1 true false ⟨Iso.refl _⟩)

/-- The ground field and the plane are no splitting family: the plane is not simple. -/
theorem not_isSimpleSplittingFamily_pair : ¬ IsSimpleSplittingFamily ℚ (fgModuleCatPair ℚ) := by
  intro h
  have h2 := (fgModuleCat_bijective_algebraMap_end_iff _).1 (h.1 false)
  change Module.finrank ℚ (Fin 2 → ℚ) = 1 at h2
  rw [Module.finrank_fin_fun] at h2
  omega

section Pointed

variable {G : Type u} {k : Type v} [AddCommGroup G] [Field k] (c : Bicharacter G k)

/-- The objects of the pointed category, one of each degree, are a splitting family of simple
objects. -/
theorem isSimpleSplittingFamily_pointed :
    IsSimpleSplittingFamily k fun g : G => (⟨g⟩ : Pointed c) :=
  ⟨fun _ => Pointed.bijective_algebraMap_end _, isSplittingFamily_iff.2
    ⟨fun _ => Pointed.bijective_algebraMap_end _,
      fun i j hij f => Pointed.eq_zero_of_deg_ne f hij,
      fun z => ⟨1, fun _ => ⟨z.deg, 𝟙 z, 𝟙 z⟩, by simp⟩⟩⟩

/-- The unit alone does not split the pointed category of a non-trivial group. -/
theorem not_isSimpleSplittingFamily_pointed_unit [Nontrivial G] :
    ¬ IsSimpleSplittingFamily k fun _ : Unit => (⟨0⟩ : Pointed c) := by
  intro h
  obtain ⟨g, hg⟩ := exists_ne (0 : G)
  obtain ⟨-, ⟨e⟩⟩ := (existsUnique_iso h
    (Pointed.bijective_algebraMap_end (⟨g⟩ : Pointed c))).exists
  exact Pointed.id_ne_zero (⟨g⟩ : Pointed c) (by
    rw [← e.hom_inv_id, Pointed.eq_zero_of_deg_ne e.hom hg, Limits.zero_comp])

end Pointed

end SplittingFamilySanity

end CategoryTheory
