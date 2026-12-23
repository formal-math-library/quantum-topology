import Canon.Published3.Category.SemisimpleAbelian
import Canon.CategoryTheory.Linear.Semisimple.Sanity
import Mathlib.CategoryTheory.Limits.Shapes.StrongEpi

/-!
# The abelian structure of a semisimple category, tested

* The additive structure is the given one, and on a semisimple category that is abelian to begin
  with the abelian structure is the given one; the finite-dimensional vector spaces are an example.
* A semisimple category has no other abelian structure.
* Every monomorphism of a semisimple category has a retraction and every epimorphism a section.
* The category of finitely generated free abelian groups is not abelian, as doubling is a
  monomorphism and an epimorphism without inverse. So it is not semisimple.
-/

namespace Published3.SemisimpleAbelianSanity

universe v u

open CategoryTheory Limits

/-- The abelian groups of morphisms are the given ones. -/
theorem toPreadditive_eq (C : Type u) [Category.{v} C] [p : Preadditive C]
    [IsSemisimpleCategory C] : (semisimpleAbelian C).toPreadditive = p :=
  rfl

/-- On a semisimple category that is abelian already, nothing changes. -/
theorem eq_given (C : Type u) [Category.{v} C] [A : Abelian C] [IsSemisimpleCategory C] :
    semisimpleAbelian C = A :=
  rfl

/-- On finite-dimensional vector spaces it is the usual abelian structure. -/
theorem eq_fgModuleCat (k : Type) [Field k] :
    letI := isSemisimpleCategory_fgModuleCat k
    semisimpleAbelian (FGModuleCat.{0} k) = inferInstanceAs (Abelian (FGModuleCat.{0} k)) :=
  rfl

/-- There is no other abelian structure on a semisimple category. -/
theorem eq_semisimpleAbelian (C : Type u) [Category.{v} C] [Preadditive C] [IsSemisimpleCategory C]
    (A : Abelian C) : A = semisimpleAbelian C := by
  have := HasBinaryBiproducts.of_hasBinaryProducts (C := C)
  have h : A.toPreadditive = (semisimpleAbelian C).toPreadditive := Subsingleton.elim _ _
  generalize semisimpleAbelian C = B at h ⊢
  cases A
  cases B
  subst h
  rfl

/-- In a semisimple category a monomorphism has a retraction. -/
theorem exists_retraction {C : Type u} [Category.{v} C] [Preadditive C] [IsSemisimpleCategory C]
    {X Y : C} (f : X ⟶ Y) [Mono f] : ∃ r : Y ⟶ X, f ≫ r = 𝟙 X := by
  obtain ⟨g, hg⟩ := exists_regular f
  exact ⟨g, (cancel_mono f).1 (by rw [Category.assoc, hg, Category.id_comp])⟩

/-- In a semisimple category an epimorphism has a section. -/
theorem exists_section {C : Type u} [Category.{v} C] [Preadditive C] [IsSemisimpleCategory C]
    {X Y : C} (f : X ⟶ Y) [Epi f] : ∃ s : Y ⟶ X, s ≫ f = 𝟙 Y := by
  obtain ⟨g, hg⟩ := exists_regular f
  exact ⟨g, (cancel_epi f).1 (by rw [hg, Category.comp_id])⟩

/-- In an abelian category a monomorphism that is an epimorphism is invertible. -/
theorem balanced_of_abelian (C : Type u) [Category.{v} C] (_ : Abelian C) : Balanced C :=
  inferInstance

/-- The category of finitely generated free abelian groups. -/
abbrev FreeAb : Type 1 :=
  ObjectProperty.FullSubcategory fun M : ModuleCat.{0} ℤ => Module.Free ℤ M ∧ Module.Finite ℤ M

/-- The group of integers as a finitely generated free abelian group. -/
abbrev integers : FreeAb :=
  ⟨ModuleCat.of ℤ ℤ, inferInstance, inferInstance⟩

/-- The finitely generated free abelian groups do not form an abelian category: multiplication by
two on the integers is a monomorphism and an epimorphism, and it is not invertible. -/
theorem isEmpty_abelian_freeAb : IsEmpty (Abelian FreeAb) := by
  refine ⟨fun A => ?_⟩
  let d : integers ⟶ integers := ObjectProperty.homMk (ModuleCat.ofHom (2 • LinearMap.id))
  have hmono : Mono d := ⟨fun {Z} g h hgh => by
    ext z
    have h2 : (2 : ℕ) • (g.hom.hom z : ℤ) = (2 : ℕ) • (h.hom.hom z : ℤ) :=
      congrArg (fun t : Z ⟶ integers => t.hom.hom z) hgh
    exact smul_right_injective ℤ two_ne_zero h2⟩
  have hepi : Epi d := ⟨fun {Z} g h hgh => by
    ext
    have := Z.property.1
    have h2 : g.hom.hom ((2 : ℕ) • (1 : ℤ)) = h.hom.hom ((2 : ℕ) • (1 : ℤ)) :=
      congrArg (fun t : integers ⟶ Z => t.hom.hom (1 : ℤ)) hgh
    rw [map_nsmul, map_nsmul] at h2
    rw [← Nat.cast_smul_eq_nsmul ℤ, ← Nat.cast_smul_eq_nsmul ℤ] at h2
    exact smul_right_injective Z.obj (two_ne_zero (α := ℤ)) h2⟩
  have := balanced_of_abelian FreeAb A
  have := isIso_of_mono_of_epi d
  have h1 : (2 : ℕ) • ((inv d).hom.hom (1 : ℤ) : ℤ) = 1 :=
    congrArg (fun t : integers ⟶ integers => t.hom.hom (1 : ℤ)) (IsIso.inv_hom_id d)
  exact absurd ((nsmul_eq_mul _ _).symm.trans h1) (by lia)

/-- So the category of finitely generated free abelian groups is not semisimple. -/
theorem not_isSemisimpleCategory_freeAb : ¬ IsSemisimpleCategory FreeAb := fun _ =>
  isEmpty_abelian_freeAb.false (semisimpleAbelian FreeAb)

end Published3.SemisimpleAbelianSanity
