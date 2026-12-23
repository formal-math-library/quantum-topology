import Canon.RepresentationTheory.Homological.GroupCohomology.Fox
import Mathlib.Tactic.Module
import Mathlib.Analysis.Quaternion
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.Perm.Fin

universe u v

open MonoidAlgebra CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace FoxSanity

section Bar

variable {k G : Type u} [CommRing k] [Group G]

/-- `∂(a, b) = a - ab + b` for `a, b ∈ G`. -/
theorem barBoundary₂_barPair_of (a b : G) :
    groupHomology.barBoundary₂ (groupHomology.barPair (of k G a) (of k G b)) =
      of k G a - of k G (a * b) + of k G b := by
  apply MonoidAlgebra.coeff_injective
  simp [groupHomology.barBoundary₂, groupHomology.barPair, groupHomology.d₂₁, single_mul_single,
    coeff_sub, coeff_add]
  abel

/-- Characterisation: `∂(a, b) = a ε(b) - ab + ε(a) b` for all `a, b ∈ k[G]`. -/
theorem barBoundary₂_barPair (a b : MonoidAlgebra k G) :
    groupHomology.barBoundary₂ (groupHomology.barPair a b) =
      Coalgebra.counit (R := k) b • a - a * b + Coalgebra.counit (R := k) a • b := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp [groupHomology.barPair]
  | add x y hx hy =>
    simp only [groupHomology.barPair, map_add, add_mul] at hx hy ⊢
    rw [hx, hy]; simp only [smul_add, add_smul]; abel
  | single g r =>
    induction b using MonoidAlgebra.induction_linear with
    | zero => simp [groupHomology.barPair]
    | add x y hx hy =>
      simp only [groupHomology.barPair, map_add, mul_add] at hx hy ⊢
      rw [hx, hy]; simp only [smul_add, add_smul]; abel
    | single h s =>
      apply MonoidAlgebra.coeff_injective
      simp [groupHomology.barBoundary₂, groupHomology.barPair, groupHomology.d₂₁,
        single_mul_single, coeff_sub, coeff_add, mul_comm]
      abel

end Bar

section Cap

variable {k G : Type u} [CommRing k] [Group G] {A₁ A₂ : Rep k G} {C : Type*} [AddCommGroup C]
  [Module k C] (B : A₁ →ₗ[k] A₂ →ₗ[k] C)

/-- Evaluation of the cap pairing on a basis chain. -/
theorem capPairing_single {n : ℕ} (f : (Fin n → G) → A₂) (x : Fin n → G) (a : A₁) :
    groupCohomology.capPairing B n f (Finsupp.single x a) = B a (f x) := by
  simp [groupCohomology.capPairing]

/-- Invariance moved across the pairing. -/
theorem cap_inv (hB : ∀ g a m, B (A₁.ρ g a) (A₂.ρ g m) = B a m) (g : G) (a : A₁) (m : A₂) :
    B a (A₂.ρ g m) = B (A₁.ρ g⁻¹ a) m := by
  rw [← hB g⁻¹ a (A₂.ρ g m), Representation.inv_self_apply]

/-- `⟨δm, c⟩ = ⟨m, ∂c⟩` in degree 0 for an invariant pairing (Mathlib's `d₀₁`, `d₁₀`). -/
theorem capPairing_compat_zero (hB : ∀ g a m, B (A₁.ρ g a) (A₂.ρ g m) = B a m) (m : A₂)
    (x : Fin 1 → G) (a : A₁) :
    groupCohomology.capPairing B 1 (fun y => A₂.ρ (y 0) m - m) (Finsupp.single x a) =
      B (A₁.ρ (x 0)⁻¹ a - a) m := by
  simp [capPairing_single, cap_inv B hB]

/-- `⟨δf, c⟩ = ⟨f, ∂c⟩` in degree 1 for an invariant pairing (Mathlib's `d₁₂`, `d₂₁`). -/
theorem capPairing_compat_one (hB : ∀ g a m, B (A₁.ρ g a) (A₂.ρ g m) = B a m) (f : G → A₂)
    (g h : G) (a : A₁) :
    groupCohomology.capPairing B 2 (fun y => A₂.ρ (y 0) (f (y 1)) - f (y 0 * y 1) + f (y 0))
        (Finsupp.single ![g, h] a) =
      groupCohomology.capPairing B 1 (fun y => f (y 0))
        (Finsupp.single ![h] (A₁.ρ g⁻¹ a) - Finsupp.single ![g * h] a + Finsupp.single ![g] a) := by
  simp [capPairing_single, cap_inv B hB]

/-- Characterisation: for an invariant `B`, `⟨δf, c⟩ = ⟨f, ∂c⟩` in every degree, for Mathlib's
inhomogeneous differentials `inhomogeneousCochains.d` and `inhomogeneousChains.d`. -/
theorem capPairing_d (hB : ∀ g a m, B (A₁.ρ g a) (A₂.ρ g m) = B a m) (n : ℕ)
    (f : (Fin n → G) → A₂) (c : (Fin (n + 1) → G) →₀ A₁) :
    groupCohomology.capPairing B (n + 1) (inhomogeneousCochains.d A₂ n f) c =
      groupCohomology.capPairing B n f (groupHomology.inhomogeneousChains.d A₁ n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single g a =>
    rw [groupHomology.inhomogeneousChains.d_single]
    simp only [capPairing_single, inhomogeneousCochains.d_hom_apply, map_add, map_sum, map_smul,
      Finsupp.smul_single, LinearMap.smul_apply, add_left_inj]
    rw [← hB (g 0)⁻¹ a, Representation.inv_self_apply]

/-- `capPairing_d` for the differentials `d i j` of the two complexes, zero unless `j = i + 1`. -/
theorem capPairing_complex_d (hB : ∀ g a m, B (A₁.ρ g a) (A₂.ρ g m) = B a m) (i j : ℕ)
    (f : (Fin i → G) → A₂) (c : (Fin j → G) →₀ A₁) :
    groupCohomology.capPairing B j ((groupCohomology.inhomogeneousCochains A₂).d i j f) c =
      groupCohomology.capPairing B i f ((groupHomology.inhomogeneousChains A₁).d j i c) := by
  by_cases h : i + 1 = j
  · subst h
    rw [groupCohomology.inhomogeneousCochains.d_def, groupHomology.inhomogeneousChains.d_def]
    exact capPairing_d B hB i f c
  · rw [HomologicalComplex.shape _ i j h, HomologicalComplex.shape _ j i h]
    simp only [ModuleCat.hom_zero, LinearMap.zero_apply, map_zero]

/-- A cocycle pairs to zero with every boundary. -/
theorem capPairing_iCocycles_d (hB : ∀ g a m, B (A₁.ρ g a) (A₂.ρ g m) = B a m) (n j : ℕ)
    (f : groupCohomology.cocycles A₂ n) (x : (groupHomology.inhomogeneousChains A₁).X j) :
    groupCohomology.capPairing B n (groupCohomology.iCocycles A₂ n f)
      ((groupHomology.inhomogeneousChains A₁).d j n x) = 0 := by
  rw [← capPairing_complex_d B hB, ← ModuleCat.comp_apply, HomologicalComplex.iCycles_d]
  simp only [ModuleCat.hom_zero, LinearMap.zero_apply, map_zero]

/-- Every coboundary pairs to zero with a cycle. -/
theorem capPairing_d_iCycles (hB : ∀ g a m, B (A₁.ρ g a) (A₂.ρ g m) = B a m) (n j : ℕ)
    (f : (groupCohomology.inhomogeneousCochains A₂).X j) (c : groupHomology.cycles A₁ n) :
    groupCohomology.capPairing B n ((groupCohomology.inhomogeneousCochains A₂).d j n f)
      (groupHomology.iCycles A₁ n c) = 0 := by
  rw [capPairing_complex_d B hB, ← ModuleCat.comp_apply, HomologicalComplex.iCycles_d]
  simp only [ModuleCat.hom_zero, LinearMap.zero_apply, map_zero]

section Descent

variable {C : Type u} [AddCommGroup C] [Module k C] (B : A₁ →ₗ[k] A₂ →ₗ[k] C)
  (hB : ∀ g a m, B (A₁.ρ g a) (A₂.ρ g m) = B a m)

/-- The descended pairing on classes is the cochain pairing of representatives. -/
theorem capPairingH_π (n : ℕ) (f : groupCohomology.cocycles A₂ n)
    (c : groupHomology.cycles A₁ n) :
    groupCohomology.capPairingH B hB n (groupCohomology.π A₂ n f) (groupHomology.π A₁ n c) =
      groupCohomology.capPairing B n (groupCohomology.iCocycles A₂ n f)
        (groupHomology.iCycles A₁ n c) := by
  have h₁ (S : ShortComplex (ModuleCat.{u} k)) (M : ModuleCat.{u} k) (φ : S.cycles ⟶ M) (hφ)
      (y : S.cycles) : (S.descHomology φ hφ).hom (S.homologyπ.hom y) = φ.hom y := by
    rw [← ModuleCat.comp_apply, S.π_descHomology]
  exact (LinearMap.congr_fun (h₁ _ _ _ _ f) _).trans (h₁ _ _ _ _ c)

/-- Helper, not a test of `capPairingH`: the class of a coboundary `δg` (Mathlib's
`inhomogeneousCochains.d`) pairs to zero. The class is `0`, so this holds for every bilinear map. -/
theorem capPairingH_coboundary (n : ℕ) (g : (Fin n → G) → A₂)
    (c : groupHomology.cycles A₁ (n + 1)) :
    groupCohomology.capPairingH B hB (n + 1)
      (groupCohomology.π A₂ (n + 1) (groupCohomology.cocyclesMk (inhomogeneousCochains.d A₂ n g)
        (by rw [← ModuleCat.comp_apply, groupCohomology.inhomogeneousCochains.d_comp_d]; rfl)))
      (groupHomology.π A₁ (n + 1) c) = 0 := by
  rw [capPairingH_π, groupCohomology.iCocycles_mk, ← groupCohomology.inhomogeneousCochains.d_def]
  exact capPairing_d_iCycles B hB (n + 1) n g c

/-- Helper, not a test of `capPairingH`: every class pairs to zero with the class of a boundary
`∂b` (Mathlib's `inhomogeneousChains.d`). The class is `0`, so this holds for every bilinear map. -/
theorem capPairingH_boundary (n : ℕ) (x : groupCohomology A₂ (n + 1))
    (b : (Fin (n + 2) → G) →₀ A₁) :
    groupCohomology.capPairingH B hB (n + 1) x (groupHomology.π A₁ (n + 1)
      (groupHomology.cyclesMk (n + 1) n (by simp)
        (groupHomology.inhomogeneousChains.d A₁ (n + 1) b)
        (by rw [groupHomology.inhomogeneousChains.d_def, ← ModuleCat.comp_apply,
          groupHomology.inhomogeneousChains.d_comp_d]; rfl))) = 0 := by
  induction x using groupCohomology_induction_on with
  | h f =>
    rw [capPairingH_π, groupHomology.iCycles_mk, ← groupHomology.inhomogeneousChains.d_def]
    exact capPairing_iCocycles_d B hB (n + 1) (n + 2) f b

/-- Degree 0: `⟨[m], [a]⟩ = B(a, m)` for an invariant `m ∈ A₂^G = H⁰(G, A₂)` (Mathlib's `H0Iso`)
and the class of `a ∈ A₁` in `H₀(G, A₁)` (Mathlib's `H0π`). -/
theorem capPairingH_H0 (m : A₂.ρ.invariants) (a : A₁) :
    groupCohomology.capPairingH B hB 0 ((groupCohomology.H0Iso A₂).inv m)
      (groupHomology.H0π A₁ a) = B a m := by
  have e₁ : (groupCohomology.H0Iso A₂).inv m =
      groupCohomology.π A₂ 0 ((groupCohomology.cocyclesIso₀ A₂).inv m) := by
    conv_lhs => rw [← (groupCohomology.cocyclesIso₀ A₂).inv_hom_id_apply m,
      ← groupCohomology.π_comp_H0Iso_hom_apply]
    exact (groupCohomology.H0Iso A₂).hom_inv_id_apply _
  have e₂ : groupHomology.H0π A₁ a =
      groupHomology.π A₁ 0 ((groupHomology.cyclesIso₀ A₁).inv a) := rfl
  have h₁ (S : ShortComplex (ModuleCat.{u} k)) (M : ModuleCat.{u} k) (φ : S.cycles ⟶ M) (hφ)
      (y : S.cycles) : (S.descHomology φ hφ).hom (S.homologyπ.hom y) = φ.hom y := by
    rw [← ModuleCat.comp_apply, S.π_descHomology]
  have hπ (f : groupCohomology.cocycles A₂ 0) (c : groupHomology.cycles A₁ 0) :
      groupCohomology.capPairingH B hB 0 (groupCohomology.π A₂ 0 f) (groupHomology.π A₁ 0 c) =
        groupCohomology.capPairing B 0 (groupCohomology.iCocycles A₂ 0 f)
          (groupHomology.iCycles A₁ 0 c) :=
    (LinearMap.congr_fun (h₁ _ _ _ _ f) _).trans (h₁ _ _ _ _ c)
  rw [e₁, e₂, hπ, groupCohomology.cocyclesIso₀_inv_comp_iCocycles_apply,
    groupHomology.cyclesIso₀_inv_comp_iCycles_apply]
  simp [groupCohomology.cochainsIso₀, groupHomology.chainsIso₀, groupCohomology.shortComplexH0,
    capPairing_single]
  rfl

end Descent

end Cap

section CapComplex

variable {k G : Type u} [CommRing k] [Group G] {A₁ A₂ : Rep k G} {C : Type u} [AddCommGroup C]
  [Module k C] (B : A₁ →ₗ[k] A₂ →ₗ[k] C) (hB : ∀ g a m, B (A₁.ρ g a) (A₂.ρ g m) = B a m)

/-- Characterisation: the descended pairing on classes is the pairing of representatives. -/
theorem pairingDesc_π {K : CochainComplex (ModuleCat.{u} k) ℕ}
    {L : ChainComplex (ModuleCat.{u} k) ℕ} (φ : ∀ n, K.X n →ₗ[k] L.X n →ₗ[k] C)
    (hd : ∀ i j (f : K.X i) (c : L.X j), φ j (K.d i j f) c = φ i f (L.d j i c)) (n : ℕ)
    (f : K.cycles n) (c : L.cycles n) :
    groupCohomology.pairingDesc φ hd n (K.homologyπ n f) (L.homologyπ n c) =
      φ n (K.iCycles n f) (L.iCycles n c) := by
  have h₁ (S : ShortComplex (ModuleCat.{u} k)) (M : ModuleCat.{u} k) (ψ : S.cycles ⟶ M) (hψ)
      (y : S.cycles) : (S.descHomology ψ hψ).hom (S.homologyπ.hom y) = ψ.hom y := by
    rw [← ModuleCat.comp_apply, S.π_descHomology]
  exact (LinearMap.congr_fun (h₁ _ _ _ _ f) _).trans (h₁ _ _ _ _ c)

/-- Helper, the chain level of the comparison: on the bar complex, `capPairingCx` read through
Mathlib's `inhomogeneousCochainsIso` and `inhomogeneousChainsIso` is `capPairing`. -/
theorem capPairingCx_barComplex [DecidableEq G] (n : ℕ) (f : (Fin n → G) → A₂)
    (c : (Fin n → G) →₀ A₁) :
    groupCohomology.capPairingCx B hB (Rep.barComplex k G) n
        ((groupCohomology.inhomogeneousCochainsIso A₂).hom.f n f)
        ((groupHomology.inhomogeneousChainsIso A₁).hom.f n c) =
      groupCohomology.capPairing B n f c := by
  induction c using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single x a =>
    change groupCohomology.capPairingCx B hB (Rep.barComplex k G) n
      ((Rep.freeLiftLEquiv k G _ A₂).symm f)
      ((A₁.coinvariantsTensorFreeLEquiv (Fin n → G)).symm (Finsupp.single x a)) = _
    rw [Rep.coinvariantsTensorFreeLEquiv_symm_apply, Rep.finsuppToCoinvariantsTensorFree_single]
    change B a (((Rep.freeLiftLEquiv k G _ A₂).symm f).hom _) = _
    simp only [groupCohomology.capPairing, LinearMap.coe_comp, LinearEquiv.coe_coe,
      Function.comp_apply, LinearMap.compLeft_apply, Finsupp.lsum_single, LinearMap.flip_apply]
    congr 1
    simp only [LinearEquiv.trans_symm, LinearEquiv.symm_mk, Rep.homEquiv, Equiv.invFun_as_coe,
      Equiv.symm_mk, Equiv.coe_fn_mk, Equiv.toFun_as_coe, LinearMap.coe_mk, AddHom.coe_mk,
      LinearEquiv.trans_apply, Representation.freeLiftLEquiv_symm_apply, Representation.freeLift,
      LinearEquiv.coe_mk, ConcreteCategory.hom_ofHom, Representation.IntertwiningMap.coe_mk,
      LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, coeffLinearEquiv_apply,
      coeff_single, Finsupp.curryLinearEquiv_symm_apply, Finsupp.uncurry_single,
      Finsupp.linearCombination_single, map_one, Module.End.one_apply, one_smul]

/-- Comparison (the bar case): `capPairingH` is `capPairingCxH` of Mathlib's bar complex, read
through Mathlib's `inhomogeneousCochainsIso` and `inhomogeneousChainsIso`.
Catalogue: qt-con-cap-product-pairing-of-group-co-homology. -/
theorem capPairingH_eq_capPairingCxH_barComplex [DecidableEq G] (n : ℕ)
    (x : groupCohomology A₂ n) (y : groupHomology A₁ n) :
    groupCohomology.capPairingH B hB n x y = groupCohomology.capPairingCxH B hB
      (Rep.barComplex k G) n
      (HomologicalComplex.homologyMap (groupCohomology.inhomogeneousCochainsIso A₂).hom n x)
      (HomologicalComplex.homologyMap (groupHomology.inhomogeneousChainsIso A₁).hom n y) := by
  induction x using groupCohomology_induction_on with
  | h f =>
  induction y using groupHomology_induction_on with
  | h c =>
  rw [FoxSanity.capPairingH_π B hB]
  rw [← FoxSanity.capPairingCx_barComplex B hB]
  erw [← ModuleCat.comp_apply (groupCohomology.π A₂ n), HomologicalComplex.homologyπ_naturality,
    ← ModuleCat.comp_apply (groupHomology.π A₁ n), HomologicalComplex.homologyπ_naturality]
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply]
  erw [FoxSanity.pairingDesc_π]
  have e₁ := congrArg (fun φ => ModuleCat.Hom.hom φ f)
    (HomologicalComplex.cyclesMap_i (groupCohomology.inhomogeneousCochainsIso A₂).hom n)
  have e₂ := congrArg (fun φ => ModuleCat.Hom.hom φ c)
    (HomologicalComplex.cyclesMap_i (groupHomology.inhomogeneousChainsIso A₁).hom n)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e₁ e₂
  erw [e₁, e₂]

end CapComplex

section NonAbelian

variable {Γ A : Type*} [Group Γ] [Group A] [MulDistribMulAction Γ A]

/-- Principal cocycles `g ↦ a g(a)⁻¹` are cocycles. -/
theorem isNonAbelianCocycle₁_principal (a : A) :
    groupCohomology.IsNonAbelianCocycle₁ (fun g : Γ => a * (g • a)⁻¹) := fun g h => by
  dsimp only
  rw [mul_smul, smul_mul', smul_inv']; group

/-- Principal cocycles represent the base point of `H¹(Γ, A)`. -/
theorem nonAbelianH1_principal (a : A) :
    (Quotient.mk (groupCohomology.nonAbelianCohomologous Γ A)
      ⟨fun g : Γ => a * (g • a)⁻¹, isNonAbelianCocycle₁_principal a⟩ :
        groupCohomology.NonAbelianH1 Γ A) = (1 : groupCohomology.NonAbelianH1 Γ A) :=
  Quotient.sound ⟨a⁻¹, fun g => by show (1 : A) = _; rw [smul_inv']; group⟩

/-- Test (abelian `A`): non-abelian cocycles are Mathlib's multiplicative 1-cocycles. -/
theorem isNonAbelianCocycle₁_iff {Γ A : Type*} [Group Γ] [CommGroup A]
    [MulDistribMulAction Γ A] (f : Γ → A) :
    groupCohomology.IsNonAbelianCocycle₁ f ↔ groupCohomology.IsMulCocycle₁ f := by
  simp only [groupCohomology.IsNonAbelianCocycle₁, groupCohomology.IsMulCocycle₁, mul_comm]

/-- Test (abelian `A`): a class is trivial iff the cocycle is a coboundary. -/
theorem nonAbelianH1_eq_one_iff {Γ A : Type*} [Group Γ] [CommGroup A] [MulDistribMulAction Γ A]
    (f : groupCohomology.NonAbelianCocycles₁ Γ A) :
    (Quotient.mk (groupCohomology.nonAbelianCohomologous Γ A) f :
        groupCohomology.NonAbelianH1 Γ A) = (1 : groupCohomology.NonAbelianH1 Γ A) ↔
      groupCohomology.IsMulCoboundary₁ f.1 := by
  show Quotient.mk _ f = Quotient.mk _ 1 ↔ _
  refine Quotient.eq.trans ⟨fun ⟨a, h⟩ => ⟨a, fun g => ?_⟩, fun ⟨a, h⟩ => ⟨a, fun g => ?_⟩⟩
  · have h1 : (1 : A) = a * f.1 g * (g • a)⁻¹ := h g
    rw [eq_mul_inv_iff_mul_eq, one_mul] at h1
    rw [div_eq_iff_eq_mul, h1, mul_comm]
  · show (1 : A) = a * f.1 g * (g • a)⁻¹
    rw [← h g, eq_mul_inv_iff_mul_eq, one_mul, div_eq_mul_inv, mul_comm a, mul_assoc,
      inv_mul_cancel, mul_one]

/-- Test (abelian `A`), relation form: two cocycles have the same class iff their quotient is a
multiplicative coboundary (Mathlib's `IsMulCoboundary₁`), so `H¹(Γ, A) = Z¹/B¹`. -/
theorem nonAbelianH1_mk_eq_mk_iff {Γ A : Type*} [Group Γ] [CommGroup A]
    [MulDistribMulAction Γ A] (f f' : groupCohomology.NonAbelianCocycles₁ Γ A) :
    (Quotient.mk (groupCohomology.nonAbelianCohomologous Γ A) f :
        groupCohomology.NonAbelianH1 Γ A) = Quotient.mk _ f' ↔
      groupCohomology.IsMulCoboundary₁ (fun g => f'.1 g / f.1 g) := by
  refine Quotient.eq.trans ⟨fun ⟨a, h⟩ => ⟨a⁻¹, fun g => ?_⟩, fun ⟨x, h⟩ => ⟨x⁻¹, fun g => ?_⟩⟩
  · show g • a⁻¹ / a⁻¹ = f'.1 g / f.1 g
    rw [h g, smul_inv']
    generalize f.1 g = u
    generalize g • a = v
    rw [div_eq_iff_eq_mul, div_mul_eq_mul_div, eq_div_iff_mul_eq',
      mul_right_comm (a * u), mul_right_comm a, mul_inv_cancel, one_mul, mul_comm]
  · have h' : g • x / x = f'.1 g / f.1 g := h g
    show f'.1 g = x⁻¹ * f.1 g * (g • x⁻¹)⁻¹
    rw [smul_inv', inv_inv]
    generalize f'.1 g = u' at h' ⊢
    generalize f.1 g = u at h' ⊢
    generalize g • x = v at h' ⊢
    rw [div_eq_div_iff_mul_eq_mul] at h'
    rw [mul_assoc, eq_inv_mul_iff_mul_eq, mul_comm x, mul_comm u, h']

/-- Degenerate: `H¹(1, A)` is the single class of the trivial cocycle. -/
theorem nonAbelianH1_punit {A : Type*} [Group A] [MulDistribMulAction PUnit A] :
    Subsingleton (groupCohomology.NonAbelianH1 PUnit A) := by
  have hc : ∀ f : groupCohomology.NonAbelianCocycles₁ PUnit A, f = 1 := by
    rintro ⟨f, hf⟩
    have h := hf 1 1
    simp only [mul_one, left_eq_mul] at h
    refine Subtype.ext (funext fun g => ?_)
    change f g = 1
    rw [Subsingleton.elim g 1]
    exact (@one_smul PUnit A _ MulDistribMulAction.toMulAction (f 1)).symm.trans h
  refine ⟨fun x y => Quotient.inductionOn₂ x y fun f f' => ?_⟩
  rw [hc f, hc f']

end NonAbelian

section Word

/-- Substitution: `(x₀ x₁⁻¹)(g) = g₀ g₁⁻¹` (not `g₁⁻¹ g₀`). -/
theorem wordMap_of_mul_inv {G : Type*} [Group G] (g : Fin 2 → G) :
    FreeGroup.wordMap (FreeGroup.of 0 * (FreeGroup.of 1)⁻¹) g = g 0 * (g 1)⁻¹ := by
  simp [FreeGroup.wordMap]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]

/-- Right translations are differentiable. -/
theorem mdiffAt_mul_right (a b : G) : MDifferentiableAt I I (fun h : G => h * a) b :=
  (contMDiffAt_mul_right (n := ∞)).mdifferentiableAt (by simp)

/-- Left translations are differentiable. -/
theorem mdiffAt_mul_left (a b : G) : MDifferentiableAt I I (fun h : G => a * h) b :=
  (contMDiffAt_mul_left (n := ∞)).mdifferentiableAt (by simp)

omit [Group G] [LieGroup I ∞ G] in
/-- Chain rule for three maps, applied. -/
theorem mfderiv_comp₃_apply {f₁ f₂ f₃ : G → G} {p q r : G} (h₁ : MDifferentiableAt I I f₁ p)
    (h₂ : MDifferentiableAt I I f₂ q) (h₃ : MDifferentiableAt I I f₃ r) (hq : f₁ p = q)
    (hr : f₂ q = r) (v : TangentSpace I p) :
    mfderiv I I f₃ r (mfderiv I I f₂ q (mfderiv I I f₁ p v)) =
      mfderiv I I (f₃ ∘ f₂ ∘ f₁) p v := by
  subst hq hr
  rw [mfderiv_comp p h₃ (h₂.comp p h₁), mfderiv_comp p h₂ h₁]
  rfl

omit [LieGroup I ∞ G] in
/-- Degenerate: the trivial word has differential `0`. -/
theorem wordMapDifferential_one {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι → G) :
    LieGroup.wordMapDifferential I G (1 : FreeGroup ι) g = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  have e : (fun h : G => FreeGroup.wordMap (1 : FreeGroup ι) (Function.update g i h)) =
      fun _ => 1 := by
    ext h; simp [FreeGroup.wordMap]
  rw [e, mfderiv_const]
  exact ContinuousLinearMap.ext fun v =>
    map_zero (LieGroup.rightTrivialization I G (FreeGroup.wordMap (1 : FreeGroup ι) g))

/-- For `n = 1`, `w = x₁`, the differential is the identity of `𝔤`. -/
theorem wordMapDifferential_of (g : Fin 1 → G) (X : Fin 1 → GroupLieAlgebra I G) :
    LieGroup.wordMapDifferential I G (FreeGroup.of 0) g X = X 0 := by
  have e₂ : (fun h : G => FreeGroup.wordMap (FreeGroup.of (0 : Fin 1)) (Function.update g 0 h)) =
      fun h => h := by
    ext h; simp [FreeGroup.wordMap]
  have h₂ : MDifferentiableAt I I
      (fun h : G => FreeGroup.wordMap (FreeGroup.of (0 : Fin 1)) (Function.update g 0 h))
      (g 0) := by
    rw [e₂]; exact mdifferentiableAt_id
  have e : (fun h : G => h * (FreeGroup.wordMap (FreeGroup.of (0 : Fin 1)) g)⁻¹) ∘
      (fun h : G => FreeGroup.wordMap (FreeGroup.of (0 : Fin 1)) (Function.update g 0 h)) ∘
      (fun h : G => h * g 0) = id := by
    ext h; simp [FreeGroup.wordMap]
  have key := mfderiv_comp₃_apply (mdiffAt_mul_right (g 0) 1) h₂
    (mdiffAt_mul_right (FreeGroup.wordMap (FreeGroup.of (0 : Fin 1)) g)⁻¹
      (FreeGroup.wordMap (FreeGroup.of (0 : Fin 1)) g)) (one_mul _)
    (by simp [FreeGroup.wordMap]) (X 0)
  rw [e, mfderiv_id] at key
  simp only [LieGroup.wordMapDifferential, Fin.sum_univ_one]
  exact key

/-- Fox formula instance: for `w = x₀ x₁`, `dw(X) = X₀ + Ad(g₀) X₁`. -/
theorem wordMapDifferential_of_mul (g : Fin 2 → G) (X : Fin 2 → GroupLieAlgebra I G) :
    LieGroup.wordMapDifferential I G (FreeGroup.of 0 * FreeGroup.of 1) g X =
      X 0 + LieGroup.adjoint I G (g 0) (X 1) := by
  have e₀ : (fun h : G => FreeGroup.wordMap (FreeGroup.of (0 : Fin 2) * FreeGroup.of 1)
      (Function.update g 0 h)) = fun h => h * g 1 := by
    ext h; simp [FreeGroup.wordMap]
  have e₁ : (fun h : G => FreeGroup.wordMap (FreeGroup.of (0 : Fin 2) * FreeGroup.of 1)
      (Function.update g 1 h)) = fun h => g 0 * h := by
    ext h; simp [FreeGroup.wordMap]
  have h₀ : MDifferentiableAt I I (fun h : G => FreeGroup.wordMap
      (FreeGroup.of (0 : Fin 2) * FreeGroup.of 1) (Function.update g 0 h)) (g 0) := by
    rw [e₀]; exact mdiffAt_mul_right _ _
  have h₁ : MDifferentiableAt I I (fun h : G => FreeGroup.wordMap
      (FreeGroup.of (0 : Fin 2) * FreeGroup.of 1) (Function.update g 1 h)) (g 1) := by
    rw [e₁]; exact mdiffAt_mul_left _ _
  have c₀ : (fun h : G => h * (FreeGroup.wordMap (FreeGroup.of (0 : Fin 2) * FreeGroup.of 1) g)⁻¹) ∘
      (fun h : G => FreeGroup.wordMap (FreeGroup.of (0 : Fin 2) * FreeGroup.of 1)
        (Function.update g 0 h)) ∘ (fun h : G => h * g 0) = id := by
    ext h
    simp [FreeGroup.wordMap]
    group
  have c₁ : (fun h : G => h * (FreeGroup.wordMap (FreeGroup.of (0 : Fin 2) * FreeGroup.of 1) g)⁻¹) ∘
      (fun h : G => FreeGroup.wordMap (FreeGroup.of (0 : Fin 2) * FreeGroup.of 1)
        (Function.update g 1 h)) ∘ (fun h : G => h * g 1) = fun h => g 0 * h * (g 0)⁻¹ := by
    ext h
    simp [FreeGroup.wordMap]
    group
  have k₀ := mfderiv_comp₃_apply (mdiffAt_mul_right (g 0) 1) h₀
    (mdiffAt_mul_right (FreeGroup.wordMap (FreeGroup.of (0 : Fin 2) * FreeGroup.of 1) g)⁻¹
      (FreeGroup.wordMap (FreeGroup.of (0 : Fin 2) * FreeGroup.of 1) g)) (one_mul _)
    (by simp [FreeGroup.wordMap]) (X 0)
  have k₁ := mfderiv_comp₃_apply (mdiffAt_mul_right (g 1) 1) h₁
    (mdiffAt_mul_right (FreeGroup.wordMap (FreeGroup.of (0 : Fin 2) * FreeGroup.of 1) g)⁻¹
      (FreeGroup.wordMap (FreeGroup.of (0 : Fin 2) * FreeGroup.of 1) g)) (one_mul _)
    (by simp [FreeGroup.wordMap]) (X 1)
  rw [c₀, mfderiv_id] at k₀
  rw [c₁] at k₁
  simp only [LieGroup.wordMapDifferential, Fin.sum_univ_two]
  exact congrArg₂ (· + ·) k₀ k₁

end Word

section Concrete

open scoped Quaternion

/-- The Eilenberg–MacLane pair `(1, t)` in `ℤ[ℤ × ℤ]` (`t` the generator) is the basis
element `(1, t)`, first argument in the first slot. Catches a pair built in the opposite order. Catalogue: qt-def-bar-resolution-chain-complex-of-a-group-low-degrees. -/
theorem barPair_of_one_ofAdd_one :
    groupHomology.barPair (of ℤ (Multiplicative ℤ) 1) (of ℤ _ (Multiplicative.ofAdd 1)) =
      of ℤ (Multiplicative ℤ × Multiplicative ℤ) (1, Multiplicative.ofAdd 1) := by
  simp [groupHomology.barPair]

/-- The Eilenberg–MacLane pair `(t, 1)` in `ℤ[ℤ × ℤ]` is the basis element `(t, 1)`: the
first argument is carried into the first slot and not into the second. -/
theorem barPair_ofAdd_one_of_one :
    groupHomology.barPair (of ℤ (Multiplicative ℤ) (Multiplicative.ofAdd 1)) (of ℤ _ 1) =
      of ℤ (Multiplicative ℤ × Multiplicative ℤ) (Multiplicative.ofAdd 1, 1) := by
  simp [groupHomology.barPair]

/-- `∂(1, 1) = 1·ε(1) - 1·1 + ε(1)·1 = 1` in `ℤ[ℤ]`. Catches a sign flip of the
boundary. Catalogue: qt-def-bar-resolution-chain-complex-of-a-group-low-degrees. -/
theorem barBoundary₂_of_one_one :
    groupHomology.barBoundary₂ (of ℤ (Multiplicative ℤ × Multiplicative ℤ) (1, 1)) =
      of ℤ (Multiplicative ℤ) 1 := by
  apply MonoidAlgebra.coeff_injective
  simp [groupHomology.barBoundary₂, groupHomology.d₂₁]

/-- For `G = ℤ`, trivial coefficients `ℤ` and `B` the product, the 2-cochain
`f(g₀, g₁) = g₀` pairs with the chain `1 ⊗ (1, t)` to `B(1, f(1, t)) = 0`. Catches a pairing that
evaluates the cochain on the reversed tuple (where the value is `f(t, 1) = 1`).
Catalogue: qt-con-cap-product-pairing-of-group-co-homology. -/
theorem capPairing_two_single_int :
    groupCohomology.capPairing (k := ℤ) (A₁ := Rep.trivial ℤ (Multiplicative ℤ) ℤ)
      (A₂ := Rep.trivial ℤ (Multiplicative ℤ) ℤ) (LinearMap.mul ℤ ℤ) 2
      (fun y => Multiplicative.toAdd (y 0)) (Finsupp.single ![1, Multiplicative.ofAdd 1] 1) =
      0 := by
  simp [groupCohomology.capPairing]

/-- Test (degree 0): for `G = ℤ`, trivial coefficients `ℤ` and `B` the product, the class of an
invariant `m` pairs with the class of `1 ∈ H₀` to `B(1, m) = m`. Catches a descended pairing with
the wrong sign. Catalogue: qt-con-cap-product-pairing-of-group-co-homology. -/
theorem capPairingH_H0_trivial_int
    (hB : ∀ (g : Multiplicative ℤ) (a m : ℤ),
      LinearMap.mul ℤ ℤ ((Rep.trivial ℤ (Multiplicative ℤ) ℤ).ρ g a)
        ((Rep.trivial ℤ (Multiplicative ℤ) ℤ).ρ g m) = LinearMap.mul ℤ ℤ a m)
    (m : (Rep.trivial ℤ (Multiplicative ℤ) ℤ).ρ.invariants) :
    groupCohomology.capPairingH (A₁ := Rep.trivial ℤ (Multiplicative ℤ) ℤ)
      (A₂ := Rep.trivial ℤ (Multiplicative ℤ) ℤ) (LinearMap.mul ℤ ℤ) hB 0
      ((groupCohomology.H0Iso (Rep.trivial ℤ (Multiplicative ℤ) ℤ)).inv m)
      (groupHomology.H0π (Rep.trivial ℤ (Multiplicative ℤ) ℤ) 1) = (m : ℤ) := by
  rw [capPairingH_H0]
  exact one_mul _

/-- For `S₄` acting on itself by conjugation, the principal cocycle `g ↦ a g(a)⁻¹` of
`a = (0 1)` satisfies `f(gh) = f(g) g(f(h))`. Catches the cocycle identity written in the
abelian order `f(gh) = g(f(h)) f(g)`, which fails here at `g = (0 2)`, `h = (0 3)` (the
values lie in `A₄`, which is not abelian; in `S₃` they would lie in the abelian `A₃`).
Catalogue: qt-def-non-abelian-group-cohomology-h-1-g-a. -/
theorem isNonAbelianCocycle₁_conj_principal :
    groupCohomology.IsNonAbelianCocycle₁ (fun g : ConjAct (Equiv.Perm (Fin 4)) =>
      Equiv.swap 0 1 * (g • Equiv.swap (0 : Fin 4) 1)⁻¹) :=
  isNonAbelianCocycle₁_principal _

/-- For `S₃` acting on itself by conjugation, a cocycle equal to the principal cocycle
`g ↦ a g(a)⁻¹` of `a = (0 1)` has the trivial class in `H¹`. Catches cohomologous cocycles defined
by plain conjugation `a f(g) a⁻¹`, forgetting the action: that relation does not make this
nonconstant cocycle trivial. Catalogue: qt-def-non-abelian-group-cohomology-h-1-g-a. -/
theorem nonAbelianH1_conj_principal
    (f : groupCohomology.NonAbelianCocycles₁ (ConjAct (Equiv.Perm (Fin 3))) (Equiv.Perm (Fin 3)))
    (hf : ∀ g, f.1 g = Equiv.swap 0 1 * (g • Equiv.swap (0 : Fin 3) 1)⁻¹) :
    (Quotient.mk (groupCohomology.nonAbelianCohomologous (ConjAct (Equiv.Perm (Fin 3)))
        (Equiv.Perm (Fin 3))) f :
      groupCohomology.NonAbelianH1 (ConjAct (Equiv.Perm (Fin 3))) (Equiv.Perm (Fin 3))) =
      (1 : groupCohomology.NonAbelianH1 (ConjAct (Equiv.Perm (Fin 3))) (Equiv.Perm (Fin 3))) := by
  have e : f = ⟨_, isNonAbelianCocycle₁_principal (Equiv.swap (0 : Fin 3) 1)⟩ :=
    Subtype.ext (funext hf)
  rw [e]
  exact nonAbelianH1_principal _

/-- Substituting `(0 1), (1 2)` into `x₀ x₁` gives `(0 1)(1 2)` in `S₃`, not `(1 2)(0 1)`.
Catches substitution in the opposite order.
Catalogue: qt-con-word-map-on-a-lie-group-and-right-invariant-identification-o. -/
theorem wordMap_of_mul_of_perm :
    FreeGroup.wordMap (FreeGroup.of 0 * FreeGroup.of 1)
      ![Equiv.swap (0 : Fin 3) 1, Equiv.swap 1 2] = Equiv.swap 0 1 * Equiv.swap 1 2 := by
  simp [FreeGroup.wordMap]

/-- In the Lie group `ℍˣ` of unit quaternions, the differential of the word `w = x₀` at
any `g` is the identity of `𝔤 = ℍ` under the right-invariant identification. `ℍˣ` is not
abelian, so this catches a left-invariant identification (where the value is `g⁻¹ X g`) and inputs
moved by left translation (where the value is `g X g⁻¹`).
Catalogue: qt-con-word-map-on-a-lie-group-and-right-invariant-identification-o. -/
theorem wordMapDifferential_of_quaternion (u : ℍˣ) (X : ℍ) :
    LieGroup.wordMapDifferential 𝓘(ℝ, ℍ) ℍˣ (FreeGroup.of (0 : Fin 1)) ![u] ![X] = X :=
  wordMapDifferential_of (E := ℍ) (H := ℍ) (I := 𝓘(ℝ, ℍ)) (G := ℍˣ) ![u] ![X]

/-- Example (chain level): for `G = ℤˣ`, the sign representation `S` of `ℤˣ` on `ℚ`, `B` the
product and the complex `P` with `ℚ[ℤˣ]` in degree 0, the cochain `f = (ℚ[ℤˣ] → S, 1 ↦ 1)` pairs
with the chain `[1 ⊗ 1]` to `B(1, f(1)) = 1`. Catches a negated evaluation (value `-1`).
Catalogue: qt-con-cap-product-pairing-of-group-co-homology. -/
theorem capPairingCx_single₀_leftRegular_sign
    (hB : ∀ (g : ℤˣ) (a m : ℚ),
      LinearMap.mul ℚ ℚ ((Rep.of (Representation.ofDistribMulAction ℚ ℤˣ ℚ)).ρ g a)
        ((Rep.of (Representation.ofDistribMulAction ℚ ℤˣ ℚ)).ρ g m) = LinearMap.mul ℚ ℚ a m) :
    groupCohomology.capPairingCx (A₁ := Rep.of (Representation.ofDistribMulAction ℚ ℤˣ ℚ))
      (A₂ := Rep.of (Representation.ofDistribMulAction ℚ ℤˣ ℚ)) (LinearMap.mul ℚ ℚ) hB
      ((ChainComplex.single₀ (Rep ℚ ℤˣ)).obj (Rep.leftRegular ℚ ℤˣ)) 0
      (Rep.leftRegularHom (Rep.of (Representation.ofDistribMulAction ℚ ℤˣ ℚ)) (1 : ℚ))
      (Rep.coinvariantsTensorMk (Rep.of (Representation.ofDistribMulAction ℚ ℤˣ ℚ))
        (Rep.leftRegular ℚ ℤˣ) (1 : ℚ) (MonoidAlgebra.single 1 1)) = 1 := by
  change (1 : ℚ) * ((Rep.leftRegularHom (Rep.of (Representation.ofDistribMulAction ℚ ℤˣ ℚ))
    (1 : ℚ)).hom (MonoidAlgebra.single 1 1)) = 1
  rw [one_mul]
  erw [Rep.leftRegularHom_hom_single]
  simp only [map_one, Module.End.one_apply, one_smul]

/-- Test (telling the complex-level pairing from the bar one): for `G = ℤˣ`, the sign
representation `S` of `ℤˣ` on `ℚ`, `B` the product and the complex `P` with `ℚ[ℤˣ]` in degree 0,
there are classes of `H⁰(Hom_G(P, S))` and `H₀((S ⊗ P)_G)` that pair to `1` (here the pairing is
`B` itself). On the bar complex the same data pair to `0` (`capPairingH_sign_H0_zero`). Catches
the pairing cut down to what the bar text could say there, `0`.
Catalogue: qt-con-cap-product-pairing-of-group-co-homology. -/
theorem capPairingCxH_single₀_leftRegular_sign
    (hB : ∀ (g : ℤˣ) (a m : ℚ),
      LinearMap.mul ℚ ℚ ((Rep.of (Representation.ofDistribMulAction ℚ ℤˣ ℚ)).ρ g a)
        ((Rep.of (Representation.ofDistribMulAction ℚ ℤˣ ℚ)).ρ g m) = LinearMap.mul ℚ ℚ a m) :
    ∃ x y, groupCohomology.capPairingCxH
      (A₁ := Rep.of (Representation.ofDistribMulAction ℚ ℤˣ ℚ))
      (A₂ := Rep.of (Representation.ofDistribMulAction ℚ ℤˣ ℚ)) (LinearMap.mul ℚ ℚ) hB
      ((ChainComplex.single₀ (Rep ℚ ℤˣ)).obj (Rep.leftRegular ℚ ℤˣ)) 0 x y = 1 := by
  set S := Rep.of (Representation.ofDistribMulAction ℚ ℤˣ ℚ)
  set P := (ChainComplex.single₀ (Rep ℚ ℤˣ)).obj (Rep.leftRegular ℚ ℤˣ)
  let f : P.X 0 ⟶ S := Rep.leftRegularHom S (1 : ℚ)
  have hf : (P.linearYonedaObj ℚ S).d 0 1 f = 0 := by
    rw [ChainComplex.linearYonedaObj_d, HomologicalComplex.single_obj_d]
    exact (Limits.zero_comp : (0 : P.X 1 ⟶ P.X 0) ≫ f = 0)
  let c : (P.coinvariantsTensorObj S).X 0 :=
    Rep.coinvariantsTensorMk S (Rep.leftRegular ℚ ℤˣ) 1 (MonoidAlgebra.single 1 1)
  have hc : (P.coinvariantsTensorObj S).d 0 0 c = 0 := by
    rw [HomologicalComplex.shape _ 0 0 (Nat.succ_ne_zero 0)]
    rfl
  refine ⟨(P.linearYonedaObj ℚ S).homologyπ 0
      ((P.linearYonedaObj ℚ S).cyclesMk f 1 (CochainComplex.next ℕ 0) hf),
    (P.coinvariantsTensorObj S).homologyπ 0
      ((P.coinvariantsTensorObj S).cyclesMk c 0 ChainComplex.next_nat_zero hc), ?_⟩
  erw [groupCohomology.capPairingCxH, FoxSanity.pairingDesc_π]
  have e₁ : (P.linearYonedaObj ℚ S).iCycles 0
      ((P.linearYonedaObj ℚ S).cyclesMk f 1 (CochainComplex.next ℕ 0) hf) = f :=
    (P.linearYonedaObj ℚ S).i_cyclesMk (i := 0) f 1 (CochainComplex.next ℕ 0) hf
  have e₂ : (P.coinvariantsTensorObj S).iCycles 0
      ((P.coinvariantsTensorObj S).cyclesMk c 0 ChainComplex.next_nat_zero hc) = c :=
    (P.coinvariantsTensorObj S).i_cyclesMk (i := 0) c 0 ChainComplex.next_nat_zero hc
  erw [e₁, e₂]
  exact FoxSanity.capPairingCx_single₀_leftRegular_sign hB

/-- The bar case on the same data: `H⁰(ℤˣ, S) = S^{ℤˣ} = 0` for the sign representation `S` of
`ℤˣ` on `ℚ`, so `capPairingH` vanishes in degree 0, against the value `1` of
`capPairingCxH_single₀_leftRegular_sign` on the complex with `ℚ[ℤˣ]` in degree 0.
Catalogue: qt-con-cap-product-pairing-of-group-co-homology. -/
theorem capPairingH_sign_H0_zero
    (hB : ∀ (g : ℤˣ) (a m : ℚ),
      LinearMap.mul ℚ ℚ ((Rep.of (Representation.ofDistribMulAction ℚ ℤˣ ℚ)).ρ g a)
        ((Rep.of (Representation.ofDistribMulAction ℚ ℤˣ ℚ)).ρ g m) = LinearMap.mul ℚ ℚ a m)
    (x : groupCohomology (Rep.of (Representation.ofDistribMulAction ℚ ℤˣ ℚ)) 0)
    (y : groupHomology (Rep.of (Representation.ofDistribMulAction ℚ ℤˣ ℚ)) 0) :
    groupCohomology.capPairingH (A₁ := Rep.of (Representation.ofDistribMulAction ℚ ℤˣ ℚ))
      (A₂ := Rep.of (Representation.ofDistribMulAction ℚ ℤˣ ℚ)) (LinearMap.mul ℚ ℚ) hB 0 x y =
      0 := by
  have h0 : ((groupCohomology.H0Iso
      (Rep.of (Representation.ofDistribMulAction ℚ ℤˣ ℚ))).hom x : ℚ) = 0 := by
    have hm := ((groupCohomology.H0Iso
      (Rep.of (Representation.ofDistribMulAction ℚ ℤˣ ℚ))).hom x).2 (-1)
    change (-1 : ℤˣ) • ((groupCohomology.H0Iso
      (Rep.of (Representation.ofDistribMulAction ℚ ℤˣ ℚ))).hom x : ℚ) = _ at hm
    rw [Units.neg_smul, one_smul] at hm
    linarith
  have hx : x = 0 := by
    rw [← (groupCohomology.H0Iso
      (Rep.of (Representation.ofDistribMulAction ℚ ℤˣ ℚ))).hom_inv_id_apply x]
    erw [show (groupCohomology.H0Iso
      (Rep.of (Representation.ofDistribMulAction ℚ ℤˣ ℚ))).hom x = 0 from Subtype.ext h0,
      map_zero]
  rw [hx, map_zero, LinearMap.zero_apply]

end Concrete

section CapZMod4Helpers

/-- For `G = ℤ` and the trivial representation `ℤ/4`, the 1-cochain `t^m ↦ m mod 4` is a
cocycle (a homomorphism `ℤ → ℤ/4`). -/
theorem trivialZMod4_cochain_d :
    inhomogeneousCochains.d (Rep.trivial (ZMod 4) (Multiplicative ℤ) (ZMod 4)) 1
      (fun y => ((Multiplicative.toAdd (y 0) : ℤ) : ZMod 4)) = 0 := by
  funext g
  change (inhomogeneousCochains.d (Rep.trivial (ZMod 4) (Multiplicative ℤ) (ZMod 4)) 1).hom
    (fun y => ((Multiplicative.toAdd (y 0) : ℤ) : ZMod 4)) g = 0
  rw [inhomogeneousCochains.d_hom_apply]
  simp [Fin.sum_univ_two]
  rw [Fin.contractNth_apply_of_eq _ _ _ _ rfl, Fin.contractNth_apply_of_lt _ _ _ _ (by decide),
    toAdd_mul]
  push_cast
  ring

/-- For `G = ℤ` and the trivial representation `ℤ/4`, the 1-chain `1 ⊗ (t)` (`t` the
generator) is a cycle. -/
theorem trivialZMod4_chain_d :
    (groupHomology.inhomogeneousChains (Rep.trivial (ZMod 4) (Multiplicative ℤ) (ZMod 4))).d 1 0
      (Finsupp.single ![Multiplicative.ofAdd 1] 1) = 0 := by
  change groupHomology.inhomogeneousChains.d (Rep.trivial (ZMod 4) (Multiplicative ℤ) (ZMod 4)) 0
    (Finsupp.single ![Multiplicative.ofAdd 1] 1) = 0
  rw [groupHomology.inhomogeneousChains.d_single]
  simp
  rw [Subsingleton.elim (Fin.contractNth 0 (fun x1 x2 => x1 * x2) ![Multiplicative.ofAdd 1])
    (fun _ => Multiplicative.ofAdd 1), add_neg_cancel]

/-- For `ℤˣ` acting on `ℤ/4` by sign, the element `2` is invariant, since `-2 = 2`. -/
theorem signZMod4_two_mem_invariants :
    (2 : ZMod 4) ∈
      (Rep.of (Representation.ofDistribMulAction (ZMod 4) ℤˣ (ZMod 4))).ρ.invariants := by
  refine (Representation.mem_invariants _ _).2 fun g => ?_
  change g • (2 : ZMod 4) = 2
  rcases Int.units_eq_one_or g with rfl | rfl
  · exact one_smul _ _
  · rw [Units.neg_smul, one_smul]
    decide

end CapZMod4Helpers

section CapZMod4

/-- Test (degree one, a value `v ≠ -v`): for `G = ℤ`, the trivial representation `ℤ/4` and `B`
the product, the class of the cocycle `t^m ↦ m mod 4` pairs with the class of the cycle `1 ⊗ (t)`
to `B(1, 1) = 1`, and `1 ≠ -1` in `ℤ/4`. A pairing that changes the sign gives `-1 = 3` here.
Catalogue: qt-con-cap-product-pairing-of-group-co-homology. -/
theorem capPairingH_one_trivial_zmod4
    (hB : ∀ (g : Multiplicative ℤ) (a m : ZMod 4),
      LinearMap.mul (ZMod 4) (ZMod 4) ((Rep.trivial (ZMod 4) (Multiplicative ℤ) (ZMod 4)).ρ g a)
        ((Rep.trivial (ZMod 4) (Multiplicative ℤ) (ZMod 4)).ρ g m) =
        LinearMap.mul (ZMod 4) (ZMod 4) a m) :
    groupCohomology.capPairingH (A₁ := Rep.trivial (ZMod 4) (Multiplicative ℤ) (ZMod 4))
      (A₂ := Rep.trivial (ZMod 4) (Multiplicative ℤ) (ZMod 4))
      (LinearMap.mul (ZMod 4) (ZMod 4)) hB 1
      (groupCohomology.π (Rep.trivial (ZMod 4) (Multiplicative ℤ) (ZMod 4)) 1
        (groupCohomology.cocyclesMk _ trivialZMod4_cochain_d))
      (groupHomology.π (Rep.trivial (ZMod 4) (Multiplicative ℤ) (ZMod 4)) 1
        (groupHomology.cyclesMk 1 0 (ComplexShape.next_eq' _ rfl) _ trivialZMod4_chain_d)) =
      1 := by
  rw [capPairingH_π, groupCohomology.iCocycles_mk, groupHomology.iCycles_mk]
  simp [groupCohomology.capPairing]

/-- Test (degree zero, the invariance used): for `G = ℤˣ` acting on `ℤ/4` by sign and `B` the
product, the class of the invariant `2` in `H⁰` pairs with the class of `1` in `H₀` to
`B(1, 2) = 2 ≠ 0`. Here `hB` is not vacuous: `B(-a, -m) = B(a, m)`. It detects no sign, since
`2 = -2` in `ℤ/4`.
Catalogue: qt-con-cap-product-pairing-of-group-co-homology. -/
theorem capPairingH_zero_sign_zmod4
    (hB : ∀ (g : ℤˣ) (a m : ZMod 4),
      LinearMap.mul (ZMod 4) (ZMod 4)
        ((Rep.of (Representation.ofDistribMulAction (ZMod 4) ℤˣ (ZMod 4))).ρ g a)
        ((Rep.of (Representation.ofDistribMulAction (ZMod 4) ℤˣ (ZMod 4))).ρ g m) =
        LinearMap.mul (ZMod 4) (ZMod 4) a m) :
    groupCohomology.capPairingH
      (A₁ := Rep.of (Representation.ofDistribMulAction (ZMod 4) ℤˣ (ZMod 4)))
      (A₂ := Rep.of (Representation.ofDistribMulAction (ZMod 4) ℤˣ (ZMod 4)))
      (LinearMap.mul (ZMod 4) (ZMod 4)) hB 0
      ((groupCohomology.H0Iso _).inv ⟨2, signZMod4_two_mem_invariants⟩)
      (groupHomology.H0π _ 1) =
      2 := by
  rw [capPairingH_H0]
  exact one_mul _

end CapZMod4

end FoxSanity
