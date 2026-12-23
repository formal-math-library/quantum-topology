/-
Modules whose endomorphisms are the multiples of the identity.
-/
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Modules whose endomorphisms are the multiples of the identity

A cyclic module over a commutative ring has no other endomorphisms than the multiples of the
identity. Among the modules killed by a maximal ideal `m` there are no others: these modules are the
vector spaces over `R ⧸ m`, and the ones of finite dimension are direct sums of copies of `R ⧸ m`.
The endomorphisms of the ring itself, the unit object of the tensor product, are its elements.

## Main results

* `Supplements.SemisimpleClass.bijective_smul_id_tensorUnit`: the endomorphisms of the unit.
* `Supplements.SemisimpleClass.span_id_of_cyclic`: the endomorphisms of a cyclic module.
* `Supplements.SemisimpleClass.exists_smul_eq`: conversely, where a maximal ideal acts by zero.
* `Supplements.SemisimpleClass.nonempty_iso_of_ne_zero`: the morphisms between such modules.
* `Supplements.SemisimpleClass.exists_bicone_quotient`: direct sums of copies of `R ⧸ m`.
-/

namespace Supplements.SemisimpleClass

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u

variable {R : Type u} [CommRing R]

/-- The endomorphisms of the unit object of the category of modules over a commutative ring are the
elements of the ring. -/
theorem bijective_smul_id_tensorUnit (R : Type u) [CommRing R] :
    Function.Bijective fun a : R => a • 𝟙 (𝟙_ (ModuleCat.{u} R)) :=
  ⟨fun a b h => by simpa using congrArg (fun f => f.hom (1 : R)) h,
    fun f => ⟨f.hom (1 : R), ModuleCat.hom_ext (LinearMap.ext_ring (by simp))⟩⟩

/-- The endomorphisms of a cyclic module are the multiples of the identity. -/
theorem span_id_of_cyclic {V : ModuleCat.{u} R} (hV : ∃ v : V, ∀ w, ∃ a : R, a • v = w) :
    Submodule.span R {𝟙 V} = ⊤ := by
  obtain ⟨v, hv⟩ := hV
  refine (Submodule.span_singleton_eq_top_iff _ _).2 fun f => ?_
  obtain ⟨a, ha⟩ := hv (f.hom v)
  refine ⟨a, ModuleCat.hom_ext (LinearMap.ext fun w => ?_)⟩
  obtain ⟨c, rfl⟩ := hv w
  rw [map_smul f.hom, ← ha]
  exact smul_comm a c v

/-- The quotients of the ring are cyclic modules. -/
theorem exists_smul_one_eq (J : Ideal R) (w : R ⧸ J) : ∃ a : R, a • (1 : R ⧸ J) = w := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective w
  exact ⟨a, by rw [Algebra.smul_def, mul_one]; rfl⟩

/-- Where a maximal ideal acts by zero, a module without other endomorphisms than the multiples of
the identity is spanned by each of its non-zero elements. -/
theorem exists_smul_eq {m : Ideal R} (hm : m.IsMaximal) {V : ModuleCat.{u} R}
    (h0 : ∀ a ∈ m, ∀ x : V, a • x = 0) (hs : Submodule.span R {𝟙 V} = ⊤) {v : V} (hv : v ≠ 0)
    (u : V) : ∃ a : R, a • v = u := by
  let _ := Ideal.Quotient.field m
  have ht : Module.IsTorsionBySet R V (m : Set R) := fun x a => h0 a a.2 x
  let _ := ht.module
  have := ht.isScalarTower (S := R)
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual (R ⧸ m) V, φ v ≠ 0 := by
    by_contra! h
    exact hv ((Module.forall_dual_apply_eq_zero_iff (R ⧸ m) v).1 h)
  let p : V ⟶ V := ModuleCat.ofHom ((φ.smulRight ((φ v)⁻¹ • u)).restrictScalars R)
  obtain ⟨a, ha⟩ := (Submodule.span_singleton_eq_top_iff _ _).1 hs p
  refine ⟨a, Eq.trans (congrArg (fun f : V ⟶ V => f.hom v) ha) ?_⟩
  simp [p, smul_smul, hφ]

/-- Where a maximal ideal acts by zero, two modules without other endomorphisms than the multiples
of the identity are isomorphic if there is a non-zero morphism between them. -/
theorem nonempty_iso_of_ne_zero {m : Ideal R} (hm : m.IsMaximal) {V W : ModuleCat.{u} R}
    (h0 : ∀ a ∈ m, ∀ x : V, a • x = 0) (h0' : ∀ a ∈ m, ∀ x : W, a • x = 0)
    (hs : Submodule.span R {𝟙 V} = ⊤) (hs' : Submodule.span R {𝟙 W} = ⊤) {f : V ⟶ W} (hf : f ≠ 0) :
    Nonempty (V ≅ W) := by
  obtain ⟨v, hv⟩ : ∃ v, f.hom v ≠ 0 := by
    by_contra! h
    exact hf (ModuleCat.hom_ext (LinearMap.ext h))
  have hv0 : v ≠ 0 := by
    rintro rfl
    exact hv (map_zero _)
  refine ⟨(LinearEquiv.ofBijective f.hom ⟨?_, fun w => ?_⟩).toModuleIso⟩
  · refine (injective_iff_map_eq_zero f.hom).2 fun x hx => ?_
    obtain ⟨a, rfl⟩ := exists_smul_eq hm h0 hs hv0 x
    by_cases ha : a ∈ m
    · exact h0 a ha v
    · obtain ⟨c, i, hi, hc⟩ := hm.exists_inv ha
      refine absurd ?_ hv
      rw [← one_smul R (f.hom v), ← hc, add_smul, mul_smul, ← map_smul, hx, smul_zero, h0' i hi,
        zero_add]
  · obtain ⟨a, ha⟩ := exists_smul_eq hm h0' hs' hv w
    exact ⟨a • v, (map_smul _ _ _).trans ha⟩

/-- A finitely generated module killed by a maximal ideal `m` is a direct sum of copies of
`R ⧸ m`. -/
theorem exists_bicone_quotient {m : Ideal R} (hm : m.IsMaximal) {V : ModuleCat.{u} R}
    [Module.Finite R V] (h0 : ∀ a ∈ m, ∀ x : V, a • x = 0) :
    ∃ (n : ℕ) (b : Bicone fun _ : Fin n => ModuleCat.of R (R ⧸ m)),
      b.pt = V ∧ Nonempty b.IsBilimit := by
  let _ := Ideal.Quotient.field m
  have ht : Module.IsTorsionBySet R V (m : Set R) := fun x a => h0 a a.2 x
  let _ := ht.module
  have := ht.isScalarTower (S := R)
  have : Module.Finite (R ⧸ m) V := .of_restrictScalars_finite R _ _
  let b := Module.finBasis (R ⧸ m) V
  refine ⟨_, ⟨V, fun i => ModuleCat.ofHom ((b.coord i).restrictScalars R),
    fun i => ModuleCat.ofHom ((LinearMap.toSpanSingleton (R ⧸ m) V (b i)).restrictScalars R),
    fun i j => ?_⟩, rfl, ⟨isBilimitOfTotal _ ?_⟩⟩
  · refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    split_ifs with h
    · subst h
      simp
    · simp [h]
  · refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    refine Eq.trans ?_ (b.sum_repr x)
    simp [ModuleCat.hom_sum]

/-- Where `a` divides `b`, the module `R ⧸ (a)` is killed by `b`. -/
theorem smul_quotient_eq_zero {a b : R} (h : a ∣ b) (x : R ⧸ Ideal.span {a}) : b • x = 0 := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact (Ideal.Quotient.eq_zero_iff_dvd _ _).2 (dvd_mul_of_dvd_left h x)

end Supplements.SemisimpleClass
