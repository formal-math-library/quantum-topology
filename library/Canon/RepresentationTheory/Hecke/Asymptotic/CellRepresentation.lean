import Canon.RepresentationTheory.Hecke.Asymptotic
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RingTheory.TensorProduct.Basic

noncomputable section

open LaurentPolynomial TensorProduct

namespace Module.Basis

variable {W H : Type*} [Ring H] [Algebra ℤ[T;T⁻¹] H] (c : Module.Basis W ℤ[T;T⁻¹] H)

/-- The cell module of `Γ ⊆ W`: `h ∈ H` acts on `⊕_{y ∈ Γ} A c_y` (coordinates `Γ →₀ A`) by left
multiplication in `H` followed by the projection onto `⊕_{z ∈ Γ} A c_z`, so that
`c_x · c_y = Σ_{z ∈ Γ} h_{x,y,z} c_z`. For `Γ` a left cell this is Lusztig's `H`-module.
See more: Lusztig, *Hecke algebras with unequal parameters*, §21.1, p. 101.
Catalogue: rt-con-kazhdan-lusztig-cell-representation. -/
def cellAction (Γ : Set W) : H →ₗ[ℤ[T;T⁻¹]] Module.End ℤ[T;T⁻¹] (Γ →₀ ℤ[T;T⁻¹]) where
  toFun h := Finsupp.lsubtypeDomain Γ ∘ₗ c.repr.toLinearMap ∘ₗ LinearMap.mul ℤ[T;T⁻¹] H h ∘ₗ
    c.repr.symm.toLinearMap ∘ₗ Finsupp.lmapDomain ℤ[T;T⁻¹] ℤ[T;T⁻¹] Subtype.val
  map_add' h h' := by simp only [map_add, LinearMap.add_comp, LinearMap.comp_add]
  map_smul' a h := by
    simp only [map_smul, LinearMap.smul_comp, LinearMap.comp_smul, RingHom.id_apply]

/-- The cell module after change of scalars `A → K`: `h` acts on `K ⊗_A (⊕_{y ∈ Γ} A c_y)` by
`1 ⊗ (h ·)`. With `K = ℂ` and `v ↦ 1` (`LaurentPolynomial.specializationAlgebra ℂ 1`) and `Γ` a
left cell this is Lusztig's `[Γ]`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §21.1, p. 101.
Catalogue: rt-con-kazhdan-lusztig-cell-representation. -/
def specializedCellAction (Γ : Set W) (K : Type*) [CommRing K] [Algebra ℤ[T;T⁻¹] K] :
    H →ₗ[ℤ[T;T⁻¹]] Module.End K (K ⊗[ℤ[T;T⁻¹]] (Γ →₀ ℤ[T;T⁻¹])) :=
  (Module.End.baseChangeHom ℤ[T;T⁻¹] K (Γ →₀ ℤ[T;T⁻¹])).toLinearMap ∘ₗ c.cellAction Γ

variable [Group W] (τ : H →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹]) (A : Type*) [CommRing A]

open Classical in
/-- The trace `τ : J_A → A`: `τ(t_x) = n_x` if `x ∈ D` and `τ(t_x) = 0` otherwise. On
`J_C^{Γ∩Γ⁻¹}`, with `Γ ∩ D = {d}`, it is `τ(t_x) = n_d δ_{x,d}`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §21.8, p. 102.
Catalogue: rt-con-subalgebra-jc-1-trace-bilinear-form. -/
def asymptoticTrace : c.AsymptoticRing A →ₗ[A] A :=
  (c.asymptoticBasis A).constr A fun x ↦
    if x ∈ c.distinguishedInvolutions τ then (c.lusztigDeltaCoeff τ x : A) else 0

/-- The bilinear form `(a, a') = τ(a a')` on `J_A`; restricted to `J_C^{Γ∩Γ⁻¹}` it is Lusztig's
`(,)`, with `(t_x, t_y) = δ_{xy,1}`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §21.8, p. 102.
Catalogue: rt-con-subalgebra-jc-1-trace-bilinear-form. -/
def asymptoticTraceForm : LinearMap.BilinForm A (c.AsymptoticRing A) :=
  (LinearMap.mul A (c.AsymptoticRing A)).compr₂ (c.asymptoticTrace τ A)

end Module.Basis

/-- `τ : A → R` is a trace form: `(a, a') = τ(a a')` is non-degenerate and symmetric,
`τ(a a') = τ(a' a)`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §19.1, p. 91.
Catalogue: rt-def-semisimple-split-algebra-trace-form. -/
structure LinearMap.IsTraceForm {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (τ : A →ₗ[R] R) : Prop where
  /-- The form `(a, a') = τ(a a')` is non-degenerate. -/
  nondegenerate : ((LinearMap.mul R A).compr₂ τ).Nondegenerate
  /-- `τ(a a') = τ(a' a)`. -/
  map_mul_comm : ∀ a a' : A, τ (a * a') = τ (a' * a)

/-- `A` is a finite-dimensional, semisimple, split `R`-algebra: every `A`-endomorphism of every
simple `A`-module `A/m` (`m` a maximal left ideal) is multiplication by a scalar of `R`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §19.1, p. 91.
Catalogue: rt-def-semisimple-split-algebra-trace-form. -/
structure Algebra.IsSplitSemisimple (R A : Type*) [Field R] [Ring A] [Algebra R A] : Prop where
  /-- `A` is finite-dimensional over `R`. -/
  finiteDimensional : FiniteDimensional R A
  /-- `A` is semisimple. -/
  isSemisimpleRing : IsSemisimpleRing A
  /-- `End_A(A/m) = R` for every maximal left ideal `m`. -/
  endomorphism_scalar : ∀ m : Submodule A A, IsCoatom m →
    ∀ f : Module.End A (A ⧸ m), ∃ r : R, ∀ x, f x = r • x

/-- The specialisation `v ↦ v₀`: `K` as a `ℤ[v, v⁻¹]`-algebra through `v ↦ v₀ ∈ Kˣ`; for an
`A`-algebra `H`, `H_{v₀}` is `K ⊗_A H` for this structure.
See more: Lusztig, *Hecke algebras with unequal parameters*, §26.1, unnumbered, p. 123.
Catalogue: rt-con-specialization-v-set-i-simple-modules. -/
@[instance_reducible]
def LaurentPolynomial.specializationAlgebra (K : Type*) [CommRing K] (v₀ : Kˣ) :
    Algebra ℤ[T;T⁻¹] K :=
  (eval₂ (Int.castRingHom K) v₀).toAlgebra

/-- `Irr B`, the isomorphism classes of simple left `B`-modules, as the maximal left ideals `m`
modulo `B/m ≅ B/m'` (every simple module is `≅ B/m`).
See more: Lusztig, *Hecke algebras with unequal parameters*, §26.1, unnumbered, p. 123.
Catalogue: rt-con-specialization-v-set-i-simple-modules. -/
def Module.SimpleIsoClasses (B : Type*) [Ring B] : Type _ :=
  Quotient (α := {m : Submodule B B // IsCoatom m})
    ⟨fun m m' ↦ Nonempty ((B ⧸ m.1) ≃ₗ[B] B ⧸ m'.1),
      ⟨fun _ ↦ ⟨LinearEquiv.refl _ _⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e⟩ ⟨e'⟩ ↦ ⟨e.trans e'⟩⟩⟩

/-- Lusztig's set `I = (⊔_{(J,E)} Irr (H(W,J,E) ⊗_A A[Ω^{u,J}])_{v₀}) / Ω^u`, for a family
`H i` of `A`-algebras indexed by the pairs `(J, E)`, the specialisation being the `A`-algebra
structure on `K`, and a given action of `Ω` on the disjoint union.
See more: Lusztig, *Hecke algebras with unequal parameters*, §26.1, unnumbered, p. 123.
Catalogue: rt-con-specialization-v-set-i-simple-modules. -/
def LaurentPolynomial.SpecializedSimpleModules (K : Type*) [CommRing K] [Algebra ℤ[T;T⁻¹] K]
    {ι : Type*} (H : ι → Type*) [∀ i, Ring (H i)] [∀ i, Algebra ℤ[T;T⁻¹] (H i)] (Ω : Type*)
    [Group Ω] [MulAction Ω (Σ i, Module.SimpleIsoClasses (K ⊗[ℤ[T;T⁻¹]] H i))] : Type _ :=
  MulAction.orbitRel.Quotient Ω (Σ i, Module.SimpleIsoClasses (K ⊗[ℤ[T;T⁻¹]] H i))
