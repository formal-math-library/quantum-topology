import Canon.RingTheory.Koszul
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.TensorProduct.Basic

noncomputable section

open CategoryTheory TensorProduct

universe w u

namespace DerivedCategory

variable {A : Type u} [CommRing A] [HasDerivedCategory.{w} (ModuleCat.{u} A)]

/-- `K ∈ D(A)` is derived `I`-complete: `Hom_{D(A)}(A_f, K[n]) = 0` for every `f ∈ I` and every
`n : ℤ`, i.e. `RHom_A(A_f, K) = 0`. For `I = 0` every object is complete.
See more: Bhatt–Scholze, Prisms and prismatic cohomology, §1, unnumbered (before §2).
Catalogue: nt-not-i-complete-derived-category. -/
def IsDerivedComplete (I : Ideal A) (K : DerivedCategory (ModuleCat.{u} A)) : Prop :=
  ∀ f ∈ I, ∀ n : ℤ,
    ∀ φ : (singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A (Localization.Away f)) ⟶ K⟦n⟧,
      φ = 0

/-- `D_{I-comp}(A)`: the full subcategory of `D(A)` spanned by the derived `I`-complete objects.
See more: Bhatt–Scholze, Prisms and prismatic cohomology, §1, unnumbered (before §2).
Catalogue: nt-not-i-complete-derived-category. -/
abbrev DerivedComplete (I : Ideal A) : Type _ :=
  ObjectProperty.FullSubcategory (IsDerivedComplete (A := A) I)

end DerivedCategory

namespace Module.Dual

variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]

/-- The cycles `Z_i = ker(φ⌋) ∩ ⋀^i M` of the Koszul complex of `φ`, inside `⋀ M`; `φ⌋` on `⋀^i M`
is `koszulDifferential`, and `Z_0 = ⋀^0 M = R`.
See more: Bhatt–Scholze, Prisms and prismatic cohomology, Definition 2.42.
Catalogue: nt-def-i-completely-regular-sequence-relative-to-a. -/
def koszulCycles (φ : Module.Dual R M) (i : ℕ) : Submodule R (ExteriorAlgebra R M) :=
  ⋀[R]^i M ⊓ LinearMap.ker (CliffordAlgebra.contractLeft (Q := 0) φ)

/-- The Koszul homology `H_i = Z_i / φ⌋(⋀^{i+1} M)` of the Koszul complex of `φ`.
See more: Bhatt–Scholze, Prisms and prismatic cohomology, Definition 2.42.
Catalogue: nt-def-i-completely-regular-sequence-relative-to-a. -/
abbrev koszulHomology (φ : Module.Dual R M) (i : ℕ) : Type u :=
  φ.koszulCycles i ⧸ ((⋀[R]^(i + 1) M).map (CliffordAlgebra.contractLeft (Q := 0) φ)).comap
    (φ.koszulCycles i).subtype

end Module.Dual

namespace RingTheory

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] {n r : ℕ}

/-- The sequence `(f, x) = (f_1, …, f_n, x_1, …, x_r)` of elements of `B`.
See more: Bhatt–Scholze, Prisms and prismatic cohomology, Definition 2.42.
Catalogue: nt-def-i-completely-regular-sequence-relative-to-a. -/
def appendSeq {A} {B} [CommRing A] [CommRing B] [Algebra A B] (f : Fin n → A) (x : Fin r → B) :
    Fin (n + r) → B :=
  Fin.append (fun j => algebraMap A B (f j)) x

/-- The `A`-linear map `Aⁿ → B^{n+r}`, `v ↦ (v, 0)`, underlying `Kos(A; f) → Kos(B; f, x)`.
See more: Bhatt–Scholze, Prisms and prismatic cohomology, Definition 2.42.
Catalogue: nt-def-i-completely-regular-sequence-relative-to-a. -/
def koszulInclusion (n r : ℕ) : (Fin n → A) →ₗ[A] (Fin (n + r) → B) where
  toFun v := Fin.append (fun j => algebraMap A B (v j)) 0
  map_add' v w := by
    ext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp only [Pi.add_apply, map_add, Fin.append_left, Fin.append_right, Pi.zero_apply, add_zero]
  map_smul' a v := by
    ext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, Fin.append_left, Fin.append_right,
        Pi.zero_apply, RingHom.id_apply, Algebra.smul_def, mul_zero]

/-- The `A`-algebra map `⋀_A Aⁿ → ⋀_B B^{n+r}` induced by `koszulInclusion`.
See more: Bhatt–Scholze, Prisms and prismatic cohomology, Definition 2.42.
Catalogue: nt-def-i-completely-regular-sequence-relative-to-a. -/
def koszulBaseChange (n r : ℕ) :
    ExteriorAlgebra A (Fin n → A) →ₐ[A] ExteriorAlgebra B (Fin (n + r) → B) :=
  ExteriorAlgebra.lift A ⟨((ExteriorAlgebra.ι B).restrictScalars A).comp
    (koszulInclusion A B n r), fun _ => ExteriorAlgebra.ι_sq_zero _⟩

variable {A B}

/-- The map `H_i(Kos(A; f)) → H_i(Kos(B; f, x))` induced by `Kos(A; f) → Kos(B; f, x)`.
See more: Bhatt–Scholze, Prisms and prismatic cohomology, Definition 2.42.
Catalogue: nt-def-i-completely-regular-sequence-relative-to-a. -/
def koszulHomologyMap (f : Fin n → A) (x : Fin r → B) (i : ℕ) :
    Module.Dual.koszulHomology (Fintype.linearCombination A f) i →ₗ[A]
      Module.Dual.koszulHomology (Fintype.linearCombination B (appendSeq f x)) i :=
  have mem : ∀ (p : ℕ) (y : ExteriorAlgebra A (Fin n → A)), y ∈ ⋀[A]^p (Fin n → A) →
      koszulBaseChange A B n r y ∈ ⋀[B]^p (Fin (n + r) → B) := by
    intro p
    induction p with
    | zero =>
      intro y hy
      change y ∈ LinearMap.range (ExteriorAlgebra.ι A : _ →ₗ[A] _) ^ 0 at hy
      change _ ∈ LinearMap.range (ExteriorAlgebra.ι B : _ →ₗ[B] _) ^ 0
      rw [pow_zero] at hy ⊢
      obtain ⟨a, rfl⟩ := Submodule.mem_one.1 hy
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply A B (ExteriorAlgebra B (Fin (n + r) → B))]
      exact Submodule.algebraMap_mem _
    | succ p ih =>
      intro y hy
      change y ∈ LinearMap.range (ExteriorAlgebra.ι A : _ →ₗ[A] _) ^ (p + 1) at hy
      change _ ∈ LinearMap.range (ExteriorAlgebra.ι B : _ →ₗ[B] _) ^ (p + 1)
      rw [pow_succ'] at hy ⊢
      induction hy using Submodule.mul_induction_on' with
      | mem_mul_mem m hm z hz =>
        obtain ⟨v, rfl⟩ := hm
        rw [map_mul, show koszulBaseChange A B n r (ExteriorAlgebra.ι A v) =
          ExteriorAlgebra.ι B (koszulInclusion A B n r v) from ExteriorAlgebra.lift_ι_apply A _ _ _]
        exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) (ih z hz)
      | add y _ z _ hy hz => rw [map_add]; exact add_mem hy hz
  have hform : ∀ v, Fintype.linearCombination B (appendSeq f x) (koszulInclusion A B n r v) =
      algebraMap A B (Fintype.linearCombination A f v) := fun v => by
    simp only [appendSeq, koszulInclusion, LinearMap.coe_mk, AddHom.coe_mk,
      Fintype.linearCombination_apply, smul_eq_mul, Fin.sum_univ_add, Fin.append_left,
      Fin.append_right, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, map_sum, map_mul]
  have hd : ∀ y, CliffordAlgebra.contractLeft (Q := 0)
      (Fintype.linearCombination B (appendSeq f x)) (koszulBaseChange A B n r y) =
      koszulBaseChange A B n r (CliffordAlgebra.contractLeft (Q := 0)
        (Fintype.linearCombination A f) y) := fun y => by
    induction y using CliffordAlgebra.left_induction with
    | algebraMap a =>
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply A B (ExteriorAlgebra B (Fin (n + r) → B)),
        CliffordAlgebra.contractLeft_algebraMap, CliffordAlgebra.contractLeft_algebraMap, map_zero]
    | add y z hy hz => simp only [map_add, hy, hz]
    | ι_mul y v hy =>
      have hι : koszulBaseChange A B n r (ExteriorAlgebra.ι A v) =
          ExteriorAlgebra.ι B (koszulInclusion A B n r v) := ExteriorAlgebra.lift_ι_apply A _ _ _
      rw [map_mul (koszulBaseChange A B n r), CliffordAlgebra.contractLeft_ι_mul, map_sub,
        map_smul, map_mul (koszulBaseChange A B n r), ← hy, hι, CliffordAlgebra.contractLeft_ι_mul,
        hform, algebraMap_smul]
  let cyc : Module.Dual.koszulCycles (Fintype.linearCombination A f) i →ₗ[A]
      Module.Dual.koszulCycles (Fintype.linearCombination B (appendSeq f x)) i :=
    { toFun := fun z => ⟨koszulBaseChange A B n r z, Submodule.mem_inf.2
        ⟨mem i _ (Submodule.mem_inf.1 z.2).1, LinearMap.mem_ker.2 ((hd z.1).trans
          ((congrArg _ (LinearMap.mem_ker.1 (Submodule.mem_inf.1 z.2).2)).trans (map_zero _)))⟩⟩
      map_add' := fun y z => Subtype.ext (map_add _ _ _)
      map_smul' := fun a y => Subtype.ext (map_smul (koszulBaseChange A B n r) a y.1) }
  Submodule.liftQ _ ((Submodule.mkQ _).restrictScalars A ∘ₗ cyc) (by
    intro z hz
    obtain ⟨y, hy, hyz⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 hz)
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.mem_comap.2 (Submodule.mem_map.2
      ⟨koszulBaseChange A B n r y, mem (i + 1) y hy, (hd y).trans (congrArg _ hyz)⟩))

/-- The comparison `B ⊗_A H_i(Kos(A; f)) → H_i(Kos(B; f, x))`, the `B`-linear extension of
`koszulHomologyMap`.
See more: Bhatt–Scholze, Prisms and prismatic cohomology, Definition 2.42.
Catalogue: nt-def-i-completely-regular-sequence-relative-to-a. -/
def koszulComparison (f : Fin n → A) (x : Fin r → B) (i : ℕ) :
    B ⊗[A] Module.Dual.koszulHomology (Fintype.linearCombination A f) i →ₗ[B]
      Module.Dual.koszulHomology (Fintype.linearCombination B (appendSeq f x)) i :=
  (koszulHomologyMap f x i).liftBaseChange B

/-- `x ∈ B^r` is `I`-completely regular relative to `A`, where `I = (f_1, …, f_n)`: `B` is
derived `I`-complete and `Kos(A; f) → Kos(B; f, x)` is flat, i.e. `A/I → B/(f, x)` is flat and
`H_i(Kos(A; f)) ⊗_{A/I} B/(f, x) ≅ H_i(Kos(B; f, x))` for all `i` via the natural map.
See more: Bhatt–Scholze, Prisms and prismatic cohomology, Definition 2.42.
Catalogue: nt-def-i-completely-regular-sequence-relative-to-a. -/
structure IsCompletelyRegular [HasDerivedCategory.{w} (ModuleCat.{u} A)] (f : Fin n → A)
    (x : Fin r → B) : Prop where
  isDerivedComplete : DerivedCategory.IsDerivedComplete (Ideal.span (Set.range f))
    ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A B))
  flat : (Ideal.quotientMap (I := Ideal.span (Set.range f))
    (Ideal.span (Set.range (appendSeq f x))) (algebraMap A B) (Ideal.span_le.2 (by
      rintro _ ⟨j, rfl⟩
      exact Ideal.subset_span ⟨Fin.castAdd r j, by simp only [appendSeq, Fin.append_left]⟩))).Flat
  koszulHomology_baseChange : ∀ i, Function.Surjective (koszulComparison f x i) ∧
    LinearMap.ker (koszulComparison f x i) = Ideal.span (Set.range (appendSeq f x)) • ⊤

end RingTheory
