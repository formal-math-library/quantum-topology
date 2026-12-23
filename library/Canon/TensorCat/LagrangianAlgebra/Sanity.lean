import Canon.Lemmas.QuantumSl2.WeaklyIntegralValues
import Canon.Lemmas.TensorCat.CyclicAlgebraNotSeparable
import Canon.Lemmas.TensorCat.LocalModule.BosonAlgebra
import Canon.Lemmas.TensorCat.VecG.Pointed
import Canon.Lemmas.TensorCat.VecG.SingleBraiding
import Canon.Lemmas.TensorCat.VecG.SuperModels
import Canon.TensorCat.Condensable.Sanity
import Canon.TensorCat.LagrangianAlgebra
import Canon.Lemmas.Checks.TensorCat.LagrangianLocalModules
import Canon.Lemmas.TensorCat.WittGroup.CenterLagrangian

/-!
# Tests for Lagrangian algebras

* A Lagrangian algebra is connected étale and its dimension is the square root of that of the
  category; so a category with the unit object as Lagrangian algebra has dimension `1`.
* In a non-degenerate category a connected étale algebra is Lagrangian exactly when its local
  modules are the finite-dimensional vector spaces.
* Example: the Drinfeld centre of every fusion category has a Lagrangian algebra.
* Example: in finite-dimensional vector spaces the unit object is Lagrangian.
* Example: in the toric code, a non-degenerate category of dimension `4`, there is a Lagrangian
  algebra `𝟙 ⊕ e` of dimension `2`, for the boson `e`.
* Non-examples in the toric code: the unit object, which is connected étale of dimension `1`;
  no algebra `𝟙 ⊕ 𝟙`, which has dimension `2` and is not connected, and there is a commutative
  separable one; the square-zero extension `𝟙 ⊕ e`, commutative and connected of dimension `2`
  but not separable; the algebra `𝟙 ⊕ f` on the fermion, separable and connected of dimension `2`
  but not commutative.
-/

namespace TensorCat

namespace LagrangianAlgebraSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj groupCohomology VecG
open BraidRep (tensorPow)
open FrobeniusSchur (tensorPowShift)

universe w v u

section General

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [IsFusion k C]

/-- Property. A Lagrangian algebra is commutative, separable and connected. -/
theorem isCondensable_of_isLagrangianAlgebra {A : C} [MonObj A] (h : IsLagrangianAlgebra k A) :
    IsCommMonObj A ∧ IsSeparableAlgebra A ∧ Module.finrank k (𝟙_ C ⟶ A) = 1 :=
  h.1

/-- Value. The dimension of a Lagrangian algebra is the positive square root of the dimension
of the category. -/
theorem FPdim_eq_sqrt {A : C} [MonObj A] (h : IsLagrangianAlgebra k A) :
    FPdim A = Real.sqrt (FPdimCat k C) := by
  rw [← h.2, Real.sqrt_sq (FrobeniusPerron.FPdim_nonneg A)]

/-- Value. The unit object is a Lagrangian algebra exactly in the fusion categories of
Frobenius–Perron dimension `1`. -/
theorem isLagrangianAlgebra_unit_iff :
    IsLagrangianAlgebra k (𝟙_ C) ↔ FPdimCat k C = 1 := by
  have h1 : Module.finrank k (𝟙_ C ⟶ 𝟙_ C) = 1 := by
    have hb := IsFusion.unit_end (k := k) (C := C)
    let e : k ≃ₗ[k] (End (𝟙_ C)) :=
      LinearEquiv.ofBijective (Algebra.linearMap k (End (𝟙_ C))) hb
    exact (e.finrank_eq).symm.trans (Module.finrank_self k)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  refine ⟨fun h => ?_, fun h => ⟨CondensableSanity.isCondensable_unit h1, ?_⟩⟩
  · rw [← h.2, FrobeniusPerron.FPdim_unit k, one_pow]
  · rw [FrobeniusPerron.FPdim_unit k, one_pow, h]

end General

section LocalModules

variable {k : Type v} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsFusion k C]

/-- Property. A connected étale algebra of a non-degenerate braided fusion category is Lagrangian
exactly when its local modules are the finite-dimensional vector spaces. -/
theorem isLagrangianAlgebra_iff_localMod [BraidedCategory C] {A : C} [MonObj A] [IsCommMonObj A]
    [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] (hC : HasTrivialMugerCenter C)
    (hA : IsCondensable k A) :
    IsLagrangianAlgebra k A ↔ IsBraidedEquivalent k (LocalMod A) (FGModuleCat.{v} k) :=
  Checks.isLagrangianAlgebra_iff_isBraidedEquivalent k hC hA

/-- Example. The Drinfeld centre of a fusion category has a Lagrangian algebra. -/
theorem exists_isLagrangianAlgebra_drinfeldCenter :
    haveI : IsFusion k (DrinfeldCenter C) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
    ∃ (A : DrinfeldCenter C) (_ : MonObj A), IsLagrangianAlgebra k A :=
  have : IsFusion k (DrinfeldCenter C) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  exists_condensable_FPdim_sq_eq_of_center k (IsBraidedEquivalent.refl k (DrinfeldCenter C))

end LocalModules

section Examples

variable {k : Type u} [Field k] [IsAlgClosed k]

attribute [local instance] fgModuleCat_isFusion

/-- Example. In finite-dimensional vector spaces the unit object is a Lagrangian algebra. -/
theorem isLagrangianAlgebra_unit_fgModuleCat :
    IsLagrangianAlgebra k (𝟙_ (FGModuleCat.{u} k)) :=
  isLagrangianAlgebra_unit_iff.2 (FrobeniusPerron.FPdimCat_fgModuleCat k)

end Examples

section Fermion

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [BraidedCategory C]
  [MonoidalPreadditive C] {z : C} (hβ : (β_ z z).hom = -𝟙 (z ⊗ z))

include hβ in
/-- A morphism from the square of a fermion to the unit object may be moved past the fermion. -/
theorem fermion_central (φ : tensorPow z 2 ⟶ 𝟙_ C) :
    φ ▷ z ≫ (λ_ z).hom = (tensorPowShift z 2).hom ≫ z ◁ φ ≫ (ρ_ z).hom := by
  have hL {X Y : C} (f : X ⟶ Y) : z ◁ (-f) = -(z ◁ f) := (tensorLeft z).map_neg
  have h (Y : C) : (β_ (z ⊗ Y) z).hom = -((α_ z Y z).hom ≫ z ◁ (β_ Y z).hom) := by
    have hR : (-𝟙 (z ⊗ z)) ▷ Y = -(𝟙 (z ⊗ z) ▷ Y) := (tensorRight Y).map_neg
    rw [BraidedCategory.braiding_tensor_left_hom, hβ, hR]
    simp
  have h₂ : (β_ (tensorPow z 2) z).hom = (tensorPowShift z 2).hom := by
    change (β_ (z ⊗ z ⊗ 𝟙_ C) z).hom = (α_ z (z ⊗ 𝟙_ C) z).hom ≫
      z ◁ ((α_ z (𝟙_ C) z).hom ≫ z ◁ ((λ_ z).hom ≫ (ρ_ z).inv))
    rw [h, h, braiding_tensorUnit_left, hL, Preadditive.comp_neg, neg_neg]
  rw [← h₂, ← BraidedCategory.braiding_naturality_left_assoc, braiding_tensorUnit_left]
  simp

include hβ in
/-- The algebra `𝟙 ⊕ f` on a fermion `f` with `f ⊗ f ≅ 𝟙` is not commutative. -/
theorem not_isCommMonObj_of_fermion [HasFiniteBiproducts C] (φ : tensorPow z 2 ≅ 𝟙_ C)
    (h2 : ∀ f : tensorPow z 2 ⟶ CyclicAlgebra.obj z 1, f = -f → f = 0) (h1 : 𝟙 (𝟙_ C) ≠ 0) :
    letI := CyclicAlgebra.monObj z 1 φ.hom (fermion_central hβ φ.hom)
    ¬ IsCommMonObj (CyclicAlgebra.obj z 1) := by
  intro h
  have hc : (β_ _ _).hom ≫ CyclicAlgebra.mul z 1 φ.hom = CyclicAlgebra.mul z 1 φ.hom := h.mul_comm
  have hφ := fermion_central hβ φ.hom
  let x := CyclicAlgebra.gen z 1 φ.hom
  have hx : z ◁ (ρ_ z).hom ≫ (x ⊗ₘ x) ≫ CyclicAlgebra.mul z 1 φ.hom =
      φ.hom ≫ CyclicAlgebra.unit z 1 := by
    rw [← CyclicAlgebra.pow_last, MonoidalCategory.tensorHom_def', Category.assoc,
      CyclicAlgebra.gen_whiskerRight_mul z 1 φ.hom hφ, ← MonoidalCategory.whiskerLeft_comp_assoc,
      CyclicAlgebra.rightUnitor_hom_gen]
    rfl
  have hn : (x ⊗ₘ x) ≫ CyclicAlgebra.mul z 1 φ.hom =
      -((x ⊗ₘ x) ≫ CyclicAlgebra.mul z 1 φ.hom) := by
    conv_lhs => rw [← hc, BraidedCategory.braiding_naturality_assoc, hβ]
    simp
  have h0 : φ.hom ≫ CyclicAlgebra.unit z 1 = 0 := h2 _ (by
    rw [← hx]
    exact (congrArg (z ◁ (ρ_ z).hom ≫ ·) hn).trans (Preadditive.comp_neg _ _))
  refine h1 ?_
  let p : CyclicAlgebra.obj z 1 ⟶ 𝟙_ C := CyclicAlgebra.proj z 1 0
  have h3 : CyclicAlgebra.unit z 1 ≫ p = 𝟙 (𝟙_ C) := CyclicAlgebra.incl_proj_self z 1 0
  rw [← φ.inv_hom_id, ← Category.comp_id φ.hom, ← h3, reassoc_of% h0, zero_comp, comp_zero]

end Fermion
section Toric

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]

local instance toric_isFusion :
    IsFusion k (VecG k (mulAbelianCocycles₃.toCocycle (toricCocycle k))) :=
  VecG.isFusion

/-- Value. The toric code is non-degenerate of dimension `4`. -/
theorem toric_values :
    HasTrivialMugerCenter (VecG k (mulAbelianCocycles₃.toCocycle (toricCocycle k))) ∧
      FPdimCat k (VecG k (mulAbelianCocycles₃.toCocycle (toricCocycle k))) = 4 := by
  refine ⟨VecG.hasTrivialMugerCenter (toricCocycle_nondegenerate two_ne_zero), ?_⟩
  rw [VecG.FPdimCat_eq, Nat.card_eq_fintype_card]
  norm_num [Fintype.card_multiplicative, ZMod.card]

/-- Example. In the toric code a connected étale algebra `𝟙 ⊕ e` on the boson `e` is a
Lagrangian algebra: its dimension is `2`, and `2² = 4`. -/
theorem exists_isLagrangianAlgebra_toric :
    ∃ (A : VecG k (mulAbelianCocycles₃.toCocycle (toricCocycle k))) (_ : MonObj A),
      IsLagrangianAlgebra k A ∧ FPdim A = 2 := by
  let ω := mulAbelianCocycles₃.toCocycle (toricCocycle k)
  let g : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd (1, 0)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := VecG k ω)
  have := IsMultitensor.monoidalLinear (k := k) (C := VecG k ω)
  have := IsLocallyFinite.hasFiniteBiproducts k (VecG k ω)
  obtain ⟨e⟩ := nonempty_single_tensor_single_iso (k := k) (ω := ω) g g
  have hg : g * g = 1 := by decide
  rw [hg] at e
  have hβ : (β_ (single k ω g) (single k ω g)).hom = 𝟙 _ := by
    rw [braiding_hom_single_self, toricCocycle_braid_self, if_neg (by decide), Units.val_one,
      one_smul]
  have hU : ∀ f : 𝟙_ (VecG k ω) ⟶ 𝟙_ (VecG k ω), ∃ c : k, f = c • 𝟙 (𝟙_ (VecG k ω)) := fun f => by
    obtain ⟨c, hc⟩ := (VecG.unit_end (k := k) (ω := ω)).2 f
    exact ⟨c, hc.symm.trans (Algebra.algebraMap_eq_smul_one c)⟩
  have hne : 𝟙 (𝟙_ (VecG k ω)) ≠ 0 := fun h0 => by
    have h1 := (VecG.unit_end (k := k) (ω := ω)).1
      (a₁ := (1 : k)) (a₂ := 0)
      (by rw [map_one, map_zero]; exact h0)
    exact one_ne_zero h1
  have hX : ∀ f : 𝟙_ (VecG k ω) ⟶ single k ω g, f = 0 := fun f =>
    single_hom_eq_zero (g := 1) (h := g) (by decide) f
  obtain ⟨A, _, _, hA, b, i, hb, -⟩ :=
    exists_isCondensable_of_boson k two_ne_zero (single k ω g) e hβ hU hne hX
  obtain ⟨hb⟩ := hb
  have h2 : FPdim A = 2 := by
    rw [FrobeniusPerron.FPdim_eq_of_iso i, QuantumSl2.FPdim_pt_of_isBilimit k b hb,
      FrobeniusPerron.FPdim_unit k, VecG.FPdim_single]
    norm_num
  refine ⟨A, _, ⟨hA, ?_⟩, h2⟩
  rw [h2, toric_values.2]
  norm_num

/-- Non-example. In the toric code the unit object, a connected étale algebra, is not
Lagrangian. -/
theorem not_isLagrangianAlgebra_unit_toric :
    ¬ IsLagrangianAlgebra k (𝟙_ (VecG k (mulAbelianCocycles₃.toCocycle (toricCocycle k)))) := by
  rw [isLagrangianAlgebra_unit_iff, toric_values.2]
  norm_num

/-- Non-example. An algebra of the toric code that is a direct sum of two copies of the unit
object has dimension `2`, the square root of `4`, and is not Lagrangian: it is not connected. -/
theorem not_isLagrangianAlgebra_of_bicone_unit_unit
    (A : VecG k (mulAbelianCocycles₃.toCocycle (toricCocycle k))) [MonObj A]
    (b : BinaryBicone (𝟙_ (VecG k (mulAbelianCocycles₃.toCocycle (toricCocycle k))))
      (𝟙_ (VecG k (mulAbelianCocycles₃.toCocycle (toricCocycle k))))) (hb : b.IsBilimit)
    (i : A ≅ b.pt) : FPdim A ^ 2 = 4 ∧ ¬ IsLagrangianAlgebra k A := by
  refine ⟨?_, fun h => ?_⟩
  · rw [FrobeniusPerron.FPdim_eq_of_iso i, QuantumSl2.FPdim_pt_of_isBilimit k b hb,
      FrobeniusPerron.FPdim_unit k]
    norm_num
  · have hne : (b.inl ≫ i.inv) ≠ 0 := fun h0 => by
      have h1 : 𝟙 (𝟙_ (VecG k (mulAbelianCocycles₃.toCocycle (toricCocycle k)))) = 0 := by
        rw [← b.inl_fst, ← Category.comp_id b.inl, ← i.inv_hom_id]
        simp only [← Category.assoc, h0, zero_comp]
      have h2 := (VecG.unit_end (k := k)
        (ω := mulAbelianCocycles₃.toCocycle (toricCocycle k))).1 (a₁ := (1 : k)) (a₂ := 0)
        (by rw [map_one, map_zero]; exact h1)
      exact one_ne_zero h2
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (b.inl ≫ i.inv) hne).1 h.1.2.2
      (b.inr ≫ i.inv)
    have h3 : c • (b.inl : _ ⟶ b.pt) = b.inr := by
      rw [← cancel_mono i.inv, Linear.smul_comp, hc]
    have h4 : 𝟙 (𝟙_ (VecG k (mulAbelianCocycles₃.toCocycle (toricCocycle k)))) = 0 := by
      rw [← b.inr_snd, ← h3, Linear.smul_comp, b.inl_snd, smul_zero]
    have h5 := (VecG.unit_end (k := k)
      (ω := mulAbelianCocycles₃.toCocycle (toricCocycle k))).1 (a₁ := (1 : k)) (a₂ := 0)
      (by rw [map_one, map_zero]; exact h4)
    exact one_ne_zero h5

/-- Non-example. The toric code has a commutative separable algebra `𝟙 ⊕ 𝟙`, the group algebra
of two elements, of dimension `2`; it is not Lagrangian. -/
theorem exists_not_isLagrangianAlgebra_disconnected :
    ∃ (A : VecG k (mulAbelianCocycles₃.toCocycle (toricCocycle k))) (_ : MonObj A),
      IsCommMonObj A ∧ IsSeparableAlgebra A ∧ FPdim A ^ 2 = 4 ∧ ¬ IsLagrangianAlgebra k A := by
  let ω := mulAbelianCocycles₃.toCocycle (toricCocycle k)
  let T := VecG k ω
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := T)
  have := IsMultitensor.monoidalLinear (k := k) (C := T)
  have := IsLocallyFinite.hasFiniteBiproducts k T
  let φ : BraidRep.tensorPow (𝟙_ T) 2 ≅ 𝟙_ T :=
    whiskerLeftIso (𝟙_ T) (ρ_ (𝟙_ T)) ≪≫ λ_ (𝟙_ T)
  have hβ : (β_ (𝟙_ T) (𝟙_ T)).hom = 𝟙 (𝟙_ T ⊗ 𝟙_ T) := by
    rw [braiding_tensorUnit_right, ← unitors_equal, Iso.hom_inv_id]
  have hφ := BraidRep.whiskerRight_comp_leftUnitor_hom_of_braiding_eq_id (𝟙_ T) hβ 2 φ.hom
  let _ : MonObj (CyclicAlgebra.obj (𝟙_ T) 1) := CyclicAlgebra.monObj (𝟙_ T) 1 φ.hom hφ
  have h2 : ((1 + 1 : ℕ) : k) ≠ 0 := by norm_num
  let i₁ : 𝟙_ T ⊗ 𝟙_ T ⟶ CyclicAlgebra.obj (𝟙_ T) 1 := CyclicAlgebra.incl (𝟙_ T) 1 1
  let p₁ : CyclicAlgebra.obj (𝟙_ T) 1 ⟶ 𝟙_ T ⊗ 𝟙_ T := CyclicAlgebra.proj (𝟙_ T) 1 1
  let i₀ : 𝟙_ T ⟶ CyclicAlgebra.obj (𝟙_ T) 1 := CyclicAlgebra.incl (𝟙_ T) 1 0
  let p₀ : CyclicAlgebra.obj (𝟙_ T) 1 ⟶ 𝟙_ T := CyclicAlgebra.proj (𝟙_ T) 1 0
  have h11 : i₁ ≫ p₁ = 𝟙 _ := CyclicAlgebra.incl_proj_self (𝟙_ T) 1 1
  have h01 : i₀ ≫ p₁ = 0 := CyclicAlgebra.incl_proj_ne (𝟙_ T) 1 (by decide)
  have h10 : i₁ ≫ p₀ = 0 := CyclicAlgebra.incl_proj_ne (𝟙_ T) 1 (by decide)
  let b : BinaryBicone (𝟙_ T) (𝟙_ T) :=
    { pt := CyclicAlgebra.obj (𝟙_ T) 1
      fst := p₀
      snd := p₁ ≫ (ρ_ (𝟙_ T)).hom
      inl := i₀
      inr := (ρ_ (𝟙_ T)).inv ≫ i₁
      inl_fst := CyclicAlgebra.incl_proj_self (𝟙_ T) 1 0
      inl_snd := by rw [← Category.assoc, h01, zero_comp]
      inr_fst := by rw [Category.assoc, h10, comp_zero]
      inr_snd := by
        rw [Category.assoc, ← Category.assoc i₁, h11, Category.id_comp, Iso.inv_hom_id] }
  have hb : b.IsBilimit := isBinaryBilimitOfTotal b (by
    change p₀ ≫ i₀ + (p₁ ≫ (ρ_ (𝟙_ T)).hom) ≫ (ρ_ (𝟙_ T)).inv ≫ i₁ = 𝟙 _
    rw [Category.assoc, Iso.hom_inv_id_assoc]
    exact (Fin.sum_univ_two fun i =>
      CyclicAlgebra.proj (𝟙_ T) 1 i ≫ CyclicAlgebra.incl (𝟙_ T) 1 i).symm.trans
      (CyclicAlgebra.sum_proj_incl (𝟙_ T) 1))
  obtain ⟨h4, hn⟩ := not_isLagrangianAlgebra_of_bicone_unit_unit (CyclicAlgebra.obj (𝟙_ T) 1) b hb
    (Iso.refl _)
  exact ⟨_, _, CyclicAlgebra.isCommMonObj (𝟙_ T) 1 φ.hom hβ hφ,
    CyclicAlgebra.isSeparableAlgebra (𝟙_ T) 1 φ.hom k hφ h2, h4, hn⟩

/-- Non-example. The square-zero extension `𝟙 ⊕ e` of the toric code by the boson `e` is
commutative and connected of dimension `2`, and it is not Lagrangian: it is not separable. -/
theorem exists_not_isLagrangianAlgebra_not_separable :
    ∃ (A : VecG k (mulAbelianCocycles₃.toCocycle (toricCocycle k))) (_ : MonObj A),
      IsCommMonObj A ∧
        Module.finrank k (𝟙_ (VecG k (mulAbelianCocycles₃.toCocycle (toricCocycle k))) ⟶ A) = 1 ∧
        FPdim A ^ 2 = 4 ∧ ¬ IsLagrangianAlgebra k A := by
  let ω := mulAbelianCocycles₃.toCocycle (toricCocycle k)
  let g : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd (1, 0)
  let z : VecG k ω := single k ω g
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := VecG k ω)
  have := IsMultitensor.monoidalLinear (k := k) (C := VecG k ω)
  have := IsLocallyFinite.hasFiniteBiproducts k (VecG k ω)
  have hβ : (β_ z z).hom = 𝟙 (z ⊗ z) := by
    rw [braiding_hom_single_self, toricCocycle_braid_self, if_neg (by decide), Units.val_one,
      one_smul]
  have hU : ∀ f : 𝟙_ (VecG k ω) ⟶ 𝟙_ (VecG k ω), ∃ c : k, f = c • 𝟙 (𝟙_ (VecG k ω)) := fun f => by
    obtain ⟨c, hc⟩ := (VecG.unit_end (k := k) (ω := ω)).2 f
    exact ⟨c, hc.symm.trans (Algebra.algebraMap_eq_smul_one c)⟩
  have hne : 𝟙 (𝟙_ (VecG k ω)) ≠ 0 := fun h0 => by
    have h1 := (VecG.unit_end (k := k) (ω := ω)).1
      (a₁ := (1 : k)) (a₂ := 0)
      (by rw [map_one, map_zero]; exact h0)
    exact one_ne_zero h1
  have hX : ∀ f : 𝟙_ (VecG k ω) ⟶ z, f = 0 := fun f =>
    single_hom_eq_zero (g := 1) (h := g) (by decide) f
  have hφ := CyclicAlgebra.zero_central (C := VecG k ω) z
  let _ : MonObj (CyclicAlgebra.obj z 1) := CyclicAlgebra.monObj z 1 0 hφ
  have hz : 𝟙 z ≠ 0 := fun h0 => by
    obtain ⟨e⟩ := nonempty_single_tensor_single_iso (k := k) (ω := ω) g g
    have hg : g * g = 1 := by decide
    rw [hg] at e
    apply hne
    have h1 : 𝟙 (z ⊗ z) = 0 := by
      rw [← id_whiskerRight, h0, MonoidalPreadditive.zero_whiskerRight]
    change 𝟙 (single k ω 1) = 0
    rw [← e.inv_hom_id, ← Category.comp_id e.inv]
    change (e.inv ≫ 𝟙 (z ⊗ z)) ≫ e.hom = 0
    rw [h1, comp_zero, zero_comp]
  let b : BinaryBicone (𝟙_ (VecG k ω)) (z ⊗ 𝟙_ (VecG k ω)) :=
    { pt := CyclicAlgebra.obj z 1
      fst := CyclicAlgebra.proj z 1 0
      snd := CyclicAlgebra.proj z 1 1
      inl := CyclicAlgebra.incl z 1 0
      inr := CyclicAlgebra.incl z 1 1
      inl_fst := CyclicAlgebra.incl_proj_self z 1 0
      inl_snd := CyclicAlgebra.incl_proj_ne z 1 (by decide)
      inr_fst := CyclicAlgebra.incl_proj_ne z 1 (by decide)
      inr_snd := CyclicAlgebra.incl_proj_self z 1 1 }
  have hb : b.IsBilimit := isBinaryBilimitOfTotal b
    ((Fin.sum_univ_two fun i => CyclicAlgebra.proj z 1 i ≫ CyclicAlgebra.incl z 1 i).symm.trans
      (CyclicAlgebra.sum_proj_incl z 1))
  have h2 : FPdim (CyclicAlgebra.obj z 1) = 2 := by
    rw [show CyclicAlgebra.obj z 1 = b.pt from rfl, QuantumSl2.FPdim_pt_of_isBilimit k b hb,
      FrobeniusPerron.FPdim_eq_of_iso (ρ_ z), FrobeniusPerron.FPdim_unit k, VecG.FPdim_single]
    norm_num
  exact ⟨_, _, CyclicAlgebra.isCommMonObj z 1 0 hβ hφ,
    CyclicAlgebra.finrank_hom_unit_obj_one z k hU hne hX, by rw [h2]; norm_num,
    fun h => CyclicAlgebra.not_isSeparableAlgebra_zero z hz h.1.2.1⟩

/-- Non-example. In the toric code the twisted group algebra `𝟙 ⊕ f` on the fermion `f` is
separable and connected of dimension `2`, and it is not Lagrangian: it is not commutative. -/
theorem exists_not_isLagrangianAlgebra_not_commutative :
    ∃ (A : VecG k (mulAbelianCocycles₃.toCocycle (toricCocycle k))) (_ : MonObj A),
      IsSeparableAlgebra A ∧
        Module.finrank k (𝟙_ (VecG k (mulAbelianCocycles₃.toCocycle (toricCocycle k))) ⟶ A) = 1 ∧
        FPdim A ^ 2 = 4 ∧ ¬ IsLagrangianAlgebra k A := by
  let ω := mulAbelianCocycles₃.toCocycle (toricCocycle k)
  let g : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd (1, 1)
  let z : VecG k ω := single k ω g
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := VecG k ω)
  have := IsMultitensor.monoidalLinear (k := k) (C := VecG k ω)
  have := IsLocallyFinite.hasFiniteBiproducts k (VecG k ω)
  have hβ : (β_ z z).hom = -𝟙 (z ⊗ z) := by
    rw [braiding_hom_single_self, toricCocycle_braid_self, if_pos (by decide), Units.val_neg,
      Units.val_one, neg_smul, one_smul]
  have hU : ∀ f : 𝟙_ (VecG k ω) ⟶ 𝟙_ (VecG k ω), ∃ c : k, f = c • 𝟙 (𝟙_ (VecG k ω)) := fun f => by
    obtain ⟨c, hc⟩ := (VecG.unit_end (k := k) (ω := ω)).2 f
    exact ⟨c, hc.symm.trans (Algebra.algebraMap_eq_smul_one c)⟩
  have hne : 𝟙 (𝟙_ (VecG k ω)) ≠ 0 := fun h0 => by
    have h1 := (VecG.unit_end (k := k) (ω := ω)).1
      (a₁ := (1 : k)) (a₂ := 0)
      (by rw [map_one, map_zero]; exact h0)
    exact one_ne_zero h1
  have hX : ∀ f : 𝟙_ (VecG k ω) ⟶ z, f = 0 := fun f =>
    single_hom_eq_zero (g := 1) (h := g) (by decide) f
  obtain ⟨e⟩ := nonempty_single_tensor_single_iso (k := k) (ω := ω) g g
  have hg : g * g = 1 := by decide
  rw [hg] at e
  let φ : BraidRep.tensorPow z 2 ≅ 𝟙_ (VecG k ω) := whiskerLeftIso z (ρ_ z) ≪≫ e
  have hφ := fermion_central hβ φ.hom
  let _ : MonObj (CyclicAlgebra.obj z 1) := CyclicAlgebra.monObj z 1 φ.hom hφ
  let b : BinaryBicone (𝟙_ (VecG k ω)) (z ⊗ 𝟙_ (VecG k ω)) :=
    { pt := CyclicAlgebra.obj z 1
      fst := CyclicAlgebra.proj z 1 0
      snd := CyclicAlgebra.proj z 1 1
      inl := CyclicAlgebra.incl z 1 0
      inr := CyclicAlgebra.incl z 1 1
      inl_fst := CyclicAlgebra.incl_proj_self z 1 0
      inl_snd := CyclicAlgebra.incl_proj_ne z 1 (by decide)
      inr_fst := CyclicAlgebra.incl_proj_ne z 1 (by decide)
      inr_snd := CyclicAlgebra.incl_proj_self z 1 1 }
  have hb : b.IsBilimit := isBinaryBilimitOfTotal b
    ((Fin.sum_univ_two fun i => CyclicAlgebra.proj z 1 i ≫ CyclicAlgebra.incl z 1 i).symm.trans
      (CyclicAlgebra.sum_proj_incl z 1))
  have h2 : FPdim (CyclicAlgebra.obj z 1) = 2 := by
    rw [show CyclicAlgebra.obj z 1 = b.pt from rfl, QuantumSl2.FPdim_pt_of_isBilimit k b hb,
      FrobeniusPerron.FPdim_eq_of_iso (ρ_ z), FrobeniusPerron.FPdim_unit k, VecG.FPdim_single]
    norm_num
  have htf := IsAddTorsionFree.of_isTorsionFree k
    (BraidRep.tensorPow z 2 ⟶ CyclicAlgebra.obj z 1)
  exact ⟨CyclicAlgebra.obj z 1, _, CyclicAlgebra.isSeparableAlgebra z 1 φ.hom k hφ (by norm_num),
    CyclicAlgebra.finrank_hom_unit_obj_one z k hU hne hX, by rw [h2]; norm_num,
    fun h => not_isCommMonObj_of_fermion hβ φ (fun f hf => self_eq_neg.1 hf) hne h.1.1⟩

end Toric

end LagrangianAlgebraSanity

end TensorCat
