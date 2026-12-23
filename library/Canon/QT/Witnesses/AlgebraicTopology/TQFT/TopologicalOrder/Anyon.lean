import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Anyon
import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Anyon.Boundary
import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Anyon.Sanity
import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Anyon.Boundary.Sanity
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.RingTheory.SimpleModule.Rank

noncomputable section

open CategoryTheory MonoidalCategory Limits

namespace QT.Witnesses.AlgebraicTopology.TQFT.TopologicalOrder.Anyon

section Simples

/-- Every simple object of `Vec_ℂ` is one-dimensional. -/
theorem finrank_eq_one_of_simple (Z : ModuleCat.{0} ℂ) [Simple Z] : Module.finrank ℂ Z = 1 :=
  isSimpleModule_iff_finrank_eq_one.mp ((simple_iff_isSimpleModule' Z).mp inferInstance)

/-- A simple object of `Vec_ℂ` is isomorphic to the unit `ℂ`. -/
def isoUnitOfSimple (Z : ModuleCat.{0} ℂ) [Simple Z] : Z ≅ 𝟙_ (ModuleCat.{0} ℂ) :=
  have : Module.Finite ℂ Z := Module.finite_of_finrank_eq_succ (finrank_eq_one_of_simple Z)
  let e : Z ≃ₗ[ℂ] ℂ :=
    LinearEquiv.ofFinrankEq Z ℂ (by rw [finrank_eq_one_of_simple Z, Module.finrank_self])
  { hom := ModuleCat.ofHom (e : Z →ₗ[ℂ] ℂ)
    inv := ModuleCat.ofHom (e.symm : ℂ →ₗ[ℂ] Z)
    hom_inv_id := by ext; simp
    inv_hom_id := by ext; simp }

/-- The unit `ℂ` of `Vec_ℂ` is simple. -/
instance simple_unit : Simple (𝟙_ (ModuleCat.{0} ℂ)) :=
  (simple_iff_isSimpleModule' _).mpr (inferInstanceAs (IsSimpleModule ℂ ℂ))

/-- The class of the unit `ℂ` in `O(Vec_ℂ)`. -/
def unitClass : SimpleClass (ModuleCat.{0} ℂ) :=
  ⟨_root_.Quotient.mk _ (𝟙_ (ModuleCat.{0} ℂ)), Simple.of_iso
    (Nonempty.some (α := _ ≅ 𝟙_ (ModuleCat.{0} ℂ))
      (_root_.Quotient.mk_out (s := isIsomorphicSetoid _) (𝟙_ (ModuleCat.{0} ℂ))))⟩

/-- `Vec_ℂ` has exactly one simple class. -/
theorem simpleClass_eq (a b : SimpleClass (ModuleCat.{0} ℂ)) : a = b := by
  have := a.2; have := b.2
  apply Subtype.ext
  rw [← _root_.Quotient.out_equiv_out]
  exact Nonempty.intro ((isoUnitOfSimple a.1.out).trans (isoUnitOfSimple b.1.out).symm)

/-- `O(Vec_ℂ)` is a one-element type (rank 1). -/
instance uniqueSimpleClass : Unique (SimpleClass (ModuleCat.{0} ℂ)) where
  default := unitClass
  uniq a := simpleClass_eq a unitClass

/-- `End(𝟙) = ℂ` is one-dimensional. -/
theorem finrank_hom_unit :
    Module.finrank ℂ (𝟙_ (ModuleCat.{0} ℂ) ⟶ 𝟙_ (ModuleCat.{0} ℂ)) = 1 := by
  have h := (ModuleCat.homLinearEquiv (S := ℂ) (M := 𝟙_ (ModuleCat.{0} ℂ))
    (N := 𝟙_ (ModuleCat.{0} ℂ))).finrank_eq
  exact h.trans ((Module.finrank_linearMap_self ℂ ℂ ℂ).trans (Module.finrank_self ℂ))

/-- `Hom(Z, W)` is one-dimensional for simple `Z`, `W` (Schur, `Vec_ℂ`). -/
theorem finrank_hom_simple (Z W : ModuleCat.{0} ℂ) [Simple Z] [Simple W] :
    Module.finrank ℂ (Z ⟶ W) = 1 :=
  (Linear.homCongr ℂ (isoUnitOfSimple Z) (isoUnitOfSimple W)).finrank_eq.trans finrank_hom_unit

end Simples

section FPDim

/-- The multiplicity `[X ⊗ Y : Z] = 1` for `X ≅ 𝟙` and simple classes `Y`, `Z` of `Vec_ℂ`. -/
theorem multiplicity_eq_one (X : ModuleCat.{0} ℂ) (e : X ≅ 𝟙_ (ModuleCat.{0} ℂ))
    (Z Y : SimpleClass (ModuleCat.{0} ℂ)) :
    Linear.multiplicity ℂ Z.1.out (X ⊗ Y.1.out) = 1 := by
  have := Z.2; have := Y.2
  have h1 : Module.finrank ℂ (Z.1.out ⟶ X ⊗ Y.1.out) = 1 :=
    (Linear.homCongr ℂ (Iso.refl _) (whiskerRightIso e _ ≪≫ λ_ _)).finrank_eq.trans
      (finrank_hom_simple _ _)
  have h2 : Module.finrank ℂ (Z.1.out ⟶ Z.1.out) = 1 := finrank_hom_simple _ _
  show Module.finrank ℂ (Z.1.out ⟶ X ⊗ Y.1.out) / Module.finrank ℂ (Z.1.out ⟶ Z.1.out) = 1
  rw [h1, h2]

/-- The Frobenius–Perron root of a `1 × 1` matrix `(1)` is `1`. -/
theorem perronRoot_unique_one {ι : Type*} [Unique ι] (A : Matrix ι ι ℝ)
    (hA : A default default = 1) : Matrix.perronRoot A = 1 := by
  have hs : {r : ℝ | 0 ≤ r ∧ ∃ v : ι → ℝ, v ≠ 0 ∧ ∀ i, ∑ᶠ j, A i j * v j = r * v i} = {1} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨-, v, hv, h⟩
      have h0 := h default
      rw [finsum_unique, hA, one_mul] at h0
      have hv0 : v default ≠ 0 := fun h' =>
        hv (funext fun i => by rw [Subsingleton.elim i default, h']; rfl)
      have : r * v default = 1 * v default := by rw [one_mul]; exact h0.symm
      exact mul_right_cancel₀ hv0 this
    · rintro rfl
      refine ⟨zero_le_one, fun _ => 1, fun h => one_ne_zero (congr_fun h default), fun i => ?_⟩
      rw [finsum_unique, Subsingleton.elim i default, hA]
  rw [Matrix.perronRoot, hs, csSup_singleton]

/-- `FPdim(X) = 1` for every `X ≅ 𝟙` in `Vec_ℂ`. -/
theorem frobeniusPerronDim_eq_one (X : ModuleCat.{0} ℂ) (e : X ≅ 𝟙_ (ModuleCat.{0} ℂ)) :
    frobeniusPerronDim ℂ X = 1 := by
  apply perronRoot_unique_one
  simp only [multiplicity_eq_one X e, Nat.cast_one]

/-- `FPdim(Vec_ℂ) = Σ_{X ∈ O(Vec_ℂ)} FPdim(X)² = 1`. -/
theorem frobeniusPerronDimCat_eq_one : frobeniusPerronDimCat ℂ (ModuleCat.{0} ℂ) = 1 := by
  show ∑ᶠ X : SimpleClass (ModuleCat.{0} ℂ), frobeniusPerronDim ℂ X.1.out ^ 2 = 1
  rw [finsum_unique]
  have := (default : SimpleClass (ModuleCat.{0} ℂ)).2
  rw [frobeniusPerronDim_eq_one _ (isoUnitOfSimple _), one_pow]

end FPDim

section Lagrangian

/-- Degenerate witness (rank 1, the trivial phase): the vacuum `𝟙 = ℂ` is a Lagrangian algebra of
`Vec_ℂ` — commutative, connected, separable (`isLagrangianAlgebra_unit_iff`) with
`FPdim(𝟙)² = 1 = FPdim(Vec_ℂ)`. -/
theorem unitLagrangian : BraidedCategory.IsLagrangianAlgebra (𝟙_ (ModuleCat.{0} ℂ)) :=
  (BraidedCategory.isLagrangianAlgebra_unit_iff finrank_hom_unit).mpr
    (by rw [frobeniusPerronDim_eq_one _ (Iso.refl _), frobeniusPerronDimCat_eq_one, one_pow])

end Lagrangian

section Localization

open ZeroObject

/-- `0^{⊗(n+1)} = 0^{⊗n} ⊗ 0` is a zero object (`⊗` is additive in each variable). -/
theorem isZero_tensorPow_succ (n : ℕ) : IsZero (tensorPow (0 : ModuleCat.{0} ℂ) (n + 1)) := by
  rw [IsZero.iff_id_eq_zero]
  show 𝟙 (tensorPow (0 : ModuleCat.{0} ℂ) n ⊗ (0 : ModuleCat.{0} ℂ)) = 0
  rw [← MonoidalCategory.whiskerLeft_id, (isZero_zero _).eq_of_src (𝟙 (0 : ModuleCat.{0} ℂ)) 0,
    MonoidalPreadditive.whiskerLeft_zero]

/-- `⊕_a Hom(a, 0^{⊗(n+1)}) = 0`. -/
theorem subsingleton_anyonSpace_succ (n : ℕ) : Subsingleton
    (∀ a : SimpleClass (ModuleCat.{0} ℂ), anyonSpace (0 : ModuleCat.{0} ℂ) a.1.out (n + 1)) :=
  ⟨fun _ _ => funext fun _ => (isZero_tensorPow_succ n).eq_of_tgt _ _⟩

/-- `End(⊕_a Hom(a, 0^{⊗(n+1)}))` is the zero algebra. -/
theorem subsingleton_end_succ (n : ℕ) : Subsingleton (Module.End ℂ
    (∀ a : SimpleClass (ModuleCat.{0} ℂ), anyonSpace (0 : ModuleCat.{0} ℂ) a.1.out (n + 1))) :=
  have := subsingleton_anyonSpace_succ n
  ⟨fun _ _ => LinearMap.ext fun _ => Subsingleton.elim _ _⟩

/-- Matrices indexed by `Fin m → Fin 0`, `m ≥ 1` (an empty type), form the zero ring. -/
theorem subsingleton_matrix (m : ℕ) (hm : 0 < m) :
    Subsingleton (Matrix (Fin m → Fin 0) (Fin m → Fin 0) ℂ) :=
  have : IsEmpty (Fin m → Fin 0) := ⟨fun f => (f ⟨0, hm⟩).elim0⟩
  inferInstanceAs (Subsingleton ((Fin m → Fin 0) → (Fin m → Fin 0) → ℂ))

/-- The unique algebra map into a zero algebra. -/
def algHomToSubsingleton {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B] [Algebra R A]
    [Algebra R B] [Subsingleton B] : A →ₐ[R] B where
  toFun _ := 0
  map_one' := Subsingleton.elim _ _
  map_mul' _ _ := Subsingleton.elim _ _
  map_zero' := Subsingleton.elim _ _
  map_add' _ _ := Subsingleton.elim _ _
  commutes' _ := Subsingleton.elim _ _

/-- `B_0` has no generators: `ρ_0(g) = 1` on `⊕_a Hom(a, 𝟙)`. -/
theorem braidStatisticsTotal_zero_eq_one (g : FreeGroup (Fin (0 - 1))) :
    braidStatisticsTotal (0 : ModuleCat.{0} ℂ) 0 g = 1 := by
  have : IsEmpty (Fin (0 - 1)) := ⟨fun i => i.elim0⟩
  rw [Subsingleton.elim g 1]
  exact braidStatisticsTotal_one _ _

/-- The algebra generated by `ρ_0(B_0)` is `ℂ · 1`. -/
theorem adjoin_zero_eq_bot :
    Algebra.adjoin ℂ (Set.range (braidStatisticsTotal (0 : ModuleCat.{0} ℂ) 0)) = ⊥ := by
  refine le_antisymm (Algebra.adjoin_le ?_) bot_le
  rintro _ ⟨g, rfl⟩
  rw [braidStatisticsTotal_zero_eq_one]
  exact one_mem _

/-- `⊕_a Hom(a, 𝟙) ≠ 0`: the one simple class of `Vec_ℂ` is that of `𝟙` itself. -/
theorem nontrivial_anyonSpace_zero : Nontrivial
    (∀ a : SimpleClass (ModuleCat.{0} ℂ), anyonSpace (0 : ModuleCat.{0} ℂ) a.1.out 0) := by
  have : ∀ a : SimpleClass (ModuleCat.{0} ℂ),
      Nonempty (anyonSpace (0 : ModuleCat.{0} ℂ) a.1.out 0) := fun _ => ⟨0⟩
  have : Nontrivial
      (anyonSpace (0 : ModuleCat.{0} ℂ) (default : SimpleClass (ModuleCat.{0} ℂ)).1.out 0) := by
    have := (default : SimpleClass (ModuleCat.{0} ℂ)).2
    have h1 : Nontrivial (𝟙_ (ModuleCat.{0} ℂ) ⟶ 𝟙_ (ModuleCat.{0} ℂ)) :=
      Module.nontrivial_of_finrank_eq_succ finrank_hom_unit
    exact (Linear.homCongr ℂ (isoUnitOfSimple (default : SimpleClass (ModuleCat.{0} ℂ)).1.out)
      (Iso.refl (𝟙_ (ModuleCat.{0} ℂ)))).toEquiv.nontrivial
  exact Pi.nontrivial

/-- `τ_0`: the algebra `ℂ · 1` generated by `ρ_0(B_0)` embedded into `End(W^{⊗0}) = ℂ`. -/
def τZero : Algebra.adjoin ℂ (Set.range (braidStatisticsTotal (0 : ModuleCat.{0} ℂ) 0)) →ₐ[ℂ]
    Matrix (Fin 0 → Fin 0) (Fin 0 → Fin 0) ℂ :=
  have := nontrivial_anyonSpace_zero
  (Algebra.ofId ℂ _).comp ((Algebra.botEquiv ℂ _).toAlgHom.comp
    (Subalgebra.equivOfEq _ _ adjoin_zero_eq_bot).toAlgHom)

theorem τZero_injective : Function.Injective τZero := by
  have := nontrivial_anyonSpace_zero
  intro x y h
  change algebraMap ℂ (Matrix (Fin 0 → Fin 0) (Fin 0 → Fin 0) ℂ)
      ((Algebra.botEquiv ℂ _) ((Subalgebra.equivOfEq _ _ adjoin_zero_eq_bot) x)) =
    algebraMap ℂ _ ((Algebra.botEquiv ℂ _) ((Subalgebra.equivOfEq _ _ adjoin_zero_eq_bot) y)) at h
  exact (Subalgebra.equivOfEq _ _ adjoin_zero_eq_bot).injective
    ((Algebra.botEquiv ℂ _).injective ((algebraMap ℂ _).injective h))

/-- Degenerate witness: the zero anyon of `Vec_ℂ` localised on the zero-dimensional qudit
(`d = 0`, `R = 0`): `τ_0 = id_ℂ` and `τ_n = 0` between zero algebras for `n ≥ 1`. -/
def zeroLocalization : AnyonLocalization (0 : ModuleCat.{0} ℂ) 0 where
  R := 0
  R_mem_unitaryGroup := by
    have := subsingleton_matrix 2 (Nat.succ_pos 1)
    rw [Matrix.mem_unitaryGroup_iff]
    exact Subsingleton.elim _ _
  yangBaxter := by
    have := subsingleton_matrix 3 (Nat.succ_pos 2)
    exact Subsingleton.elim _ _
  τ n := match n with
    | 0 => τZero
    | n + 1 =>
      have := subsingleton_matrix (n + 1) n.succ_pos
      algHomToSubsingleton
  τ_injective n := by
    cases n with
    | zero => exact τZero_injective
    | succ n =>
      have := subsingleton_end_succ n
      exact Function.injective_of_subsingleton _
  τ_of n i := by
    cases n with
    | zero => exact i.elim0
    | succ n =>
      have := subsingleton_matrix (n + 1) n.succ_pos
      exact Subsingleton.elim _ _

end Localization

end QT.Witnesses.AlgebraicTopology.TQFT.TopologicalOrder.Anyon
