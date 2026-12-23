import Canon.RepresentationTheory.Homological.GroupCohomology.SurfaceGroup
import Canon.AlgebraicTopology.CharacteristicClass.ChernWeil.Universal
import Mathlib.RepresentationTheory.Homological.GroupHomology.LowDegree
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.GroupTheory.FreeGroup.Basic

universe u v

open MonoidAlgebra
open scoped Manifold ContDiff

noncomputable section

namespace groupHomology

section BarPair

variable {k : Type u} {G : Type v} [CommRing k] [Group G]
def barPair (a b : MonoidAlgebra k G) : MonoidAlgebra k (G × G) :=
  mapDomainRingHom k (MonoidHom.inl G G) a * mapDomainRingHom k (MonoidHom.inr G G) b

end BarPair

variable {k G : Type u} [CommRing k] [Group G]
def barBoundary₂ : MonoidAlgebra k (G × G) →ₗ[k] MonoidAlgebra k G :=
  (coeffLinearEquiv (S := k) (M := G) k).symm.toLinearMap ∘ₗ (d₂₁ (Rep.trivial k G k)).hom ∘ₗ
    (coeffLinearEquiv (S := k) (M := G × G) k).toLinearMap

end groupHomology

namespace FreeGroup









































variable {k : Type u} {ι : Type v} [CommRing k] [DecidableEq ι]










def wordMap {ι' G : Type*} [Group G] (w : FreeGroup ι') (g : ι' → G) : G :=
  FreeGroup.lift g w

end FreeGroup

namespace groupCohomology

variable {k G : Type u} [CommRing k] [Group G]
def capPairing {A₁ A₂ : Rep k G} {C : Type*} [AddCommGroup C] [Module k C]
    (B : A₁ →ₗ[k] A₂ →ₗ[k] C) (n : ℕ) :
    ((Fin n → G) → A₂) →ₗ[k] ((Fin n → G) →₀ A₁) →ₗ[k] C :=
  (Finsupp.lsum k).toLinearMap ∘ₗ LinearMap.compLeft B.flip (Fin n → G)

section CapDescent

open CategoryTheory

variable {A₁ A₂ : Rep k G} {C : Type u} [AddCommGroup C] [Module k C]
  (B : A₁ →ₗ[k] A₂ →ₗ[k] C) (hB : ∀ g a m, B (A₁.ρ g a) (A₂.ρ g m) = B a m)
include hB

def capPairingH (n : ℕ) : groupCohomology A₂ n →ₗ[k] groupHomology A₁ n →ₗ[k] C :=
  have hd (i j : ℕ) (f : (Fin i → G) → A₂) (c : (Fin j → G) →₀ A₁) :
      capPairing B j ((inhomogeneousCochains A₂).d i j f) c =
        capPairing B i f ((groupHomology.inhomogeneousChains A₁).d j i c) := by
    have hs {m : ℕ} (f : (Fin m → G) → A₂) (x : Fin m → G) (a : A₁) :
        capPairing B m f (Finsupp.single x a) = B a (f x) := by
      simp only [capPairing, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        LinearMap.compLeft_apply, Finsupp.lsum_single, LinearMap.flip_apply]
    by_cases h : i + 1 = j
    · subst h
      rw [inhomogeneousCochains.d_def, groupHomology.inhomogeneousChains.d_def]
      induction c using Finsupp.induction_linear with
      | zero => simp only [map_zero]
      | add x y hx hy => simp only [map_add, hx, hy]
      | single g a =>
        rw [groupHomology.inhomogeneousChains.d_single]
        simp only [hs, inhomogeneousCochains.d_hom_apply, map_add, map_sum, map_smul,
          Finsupp.smul_single, LinearMap.smul_apply, add_left_inj]
        rw [← hB (g 0)⁻¹ a, Representation.inv_self_apply]
    · rw [HomologicalComplex.shape _ i j h, HomologicalComplex.shape _ j i h]
      simp only [ModuleCat.hom_zero, LinearMap.zero_apply, map_zero]
  have hcyc (j : ℕ) (f : cocycles A₂ n) (x : (groupHomology.inhomogeneousChains A₁).X j) :
      capPairing B n (iCocycles A₂ n f) ((groupHomology.inhomogeneousChains A₁).d j n x) = 0 := by
    rw [← hd, ← ModuleCat.comp_apply, HomologicalComplex.iCycles_d]
    simp only [ModuleCat.hom_zero, LinearMap.zero_apply, map_zero]
  have hcocyc (j : ℕ) (f : (inhomogeneousCochains A₂).X j) (c : groupHomology.cycles A₁ n) :
      capPairing B n ((inhomogeneousCochains A₂).d j n f) (groupHomology.iCycles A₁ n c) = 0 := by
    rw [hd, ← ModuleCat.comp_apply, HomologicalComplex.iCycles_d]
    simp only [ModuleCat.hom_zero, LinearMap.zero_apply, map_zero]
  (((inhomogeneousCochains A₂).sc n).descHomology
    (A := ModuleCat.of k (groupHomology A₁ n →ₗ[k] C))
    (ModuleCat.ofHom
      { toFun := fun (f : cocycles A₂ n) =>
          (((groupHomology.inhomogeneousChains A₁).sc n).descHomology (ModuleCat.ofHom
            (capPairing B n (iCocycles A₂ n f) ∘ₗ (groupHomology.iCycles A₁ n).hom)) (by
            ext x
            change capPairing B n (iCocycles A₂ n f)
              (((groupHomology.inhomogeneousChains A₁).sc n).iCycles
                (((groupHomology.inhomogeneousChains A₁).sc n).toCycles x)) = 0
            rw [← ModuleCat.comp_apply, ShortComplex.toCycles_i]
            exact hcyc _ f x)).hom
        map_add' := fun (f₁ f₂ : cocycles A₂ n) => by
          refine LinearMap.ext fun h => ?_
          obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective
            ((groupHomology.inhomogeneousChains A₁).sc n).homologyπ).1 inferInstance h
          have key := fun φ hφ => congrArg (fun ψ => ModuleCat.Hom.hom ψ x)
            (((groupHomology.inhomogeneousChains A₁).sc n).π_descHomology
              (A := ModuleCat.of k C) φ hφ)
          simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at key
          erw [LinearMap.add_apply, key, key, key]
          erw [map_add (iCocycles A₂ n).hom, map_add]
          rfl
        map_smul' := fun c (f : cocycles A₂ n) => by
          refine LinearMap.ext fun h => ?_
          obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective
            ((groupHomology.inhomogeneousChains A₁).sc n).homologyπ).1 inferInstance h
          have key := fun φ hφ => congrArg (fun ψ => ModuleCat.Hom.hom ψ x)
            (((groupHomology.inhomogeneousChains A₁).sc n).π_descHomology
              (A := ModuleCat.of k C) φ hφ)
          simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at key
          erw [LinearMap.smul_apply, key, key]
          erw [map_smul (iCocycles A₂ n).hom, map_smul]
          rfl }) (by
      ext y : 2
      refine LinearMap.ext fun h => ?_
      obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective
        ((groupHomology.inhomogeneousChains A₁).sc n).homologyπ).1 inferInstance h
      change ((groupHomology.inhomogeneousChains A₁).sc n).descHomology _ _ _ = 0
      erw [← ModuleCat.comp_apply, ShortComplex.π_descHomology]
      change capPairing B n (((inhomogeneousCochains A₂).sc n).iCycles
        (((inhomogeneousCochains A₂).sc n).toCycles y)) (groupHomology.iCycles A₁ n x) = 0
      rw [← ModuleCat.comp_apply, ShortComplex.toCycles_i]
      exact hcocyc _ y x)).hom

end CapDescent

section CapComplex

open CategoryTheory

variable {A₁ A₂ : Rep k G} {C : Type u} [AddCommGroup C] [Module k C]
  (B : A₁ →ₗ[k] A₂ →ₗ[k] C) (hB : ∀ g a m, B (A₁.ρ g a) (A₂.ρ g m) = B a m)
include hB

def capPairingCx (P : ChainComplex (Rep k G) ℕ) (n : ℕ) :
    (P.linearYonedaObj k A₂).X n →ₗ[k] (P.coinvariantsTensorObj A₁).X n →ₗ[k] C where
  toFun := fun (f : P.X n ⟶ A₂) =>
    Representation.Coinvariants.lift _ (TensorProduct.lift (B.compl₂ f.hom.toLinearMap))
      (fun g => by
      refine TensorProduct.ext' fun a x => ?_
      change B (A₁.ρ g a) (f.hom ((P.X n).ρ g x)) = B a (f.hom x)
      rw [Rep.hom_comm_apply, hB])
  map_add' _ _ := Representation.Coinvariants.hom_ext (TensorProduct.ext' fun a _ =>
    (B a).map_add _ _)
  map_smul' _ _ := Representation.Coinvariants.hom_ext (TensorProduct.ext' fun a _ =>
    (B a).map_smul _ _)

theorem capPairingCx_d (P : ChainComplex (Rep k G) ℕ) (i j : ℕ)
    (f : (P.linearYonedaObj k A₂).X i) (c : (P.coinvariantsTensorObj A₁).X j) :
    capPairingCx B hB P j ((P.linearYonedaObj k A₂).d i j f) c =
      capPairingCx B hB P i f ((P.coinvariantsTensorObj A₁).d j i c) :=
  LinearMap.congr_fun (show capPairingCx B hB P j ((P.linearYonedaObj k A₂).d i j f) =
      capPairingCx B hB P i f ∘ₗ ((P.coinvariantsTensorObj A₁).d j i).hom from
    Representation.Coinvariants.hom_ext (TensorProduct.ext' fun _ _ => rfl)) c

end CapComplex

section PairingDesc


open CategoryTheory

variable {C : Type u} [AddCommGroup C] [Module k C]

omit [Group G] in
def pairingDesc {K : CochainComplex (ModuleCat.{u} k) ℕ} {L : ChainComplex (ModuleCat.{u} k) ℕ}
    (φ : ∀ n, K.X n →ₗ[k] L.X n →ₗ[k] C)
    (hd : ∀ i j (f : K.X i) (c : L.X j), φ j (K.d i j f) c = φ i f (L.d j i c)) (n : ℕ) :
    K.homology n →ₗ[k] L.homology n →ₗ[k] C :=
  have hcyc (j : ℕ) (f : K.cycles n) (x : L.X j) : φ n (K.iCycles n f) (L.d j n x) = 0 := by
    rw [← hd, ← ModuleCat.comp_apply, HomologicalComplex.iCycles_d]
    simp only [ModuleCat.hom_zero, LinearMap.zero_apply, map_zero]
  have hcocyc (j : ℕ) (f : K.X j) (c : L.cycles n) : φ n (K.d j n f) (L.iCycles n c) = 0 := by
    rw [hd, ← ModuleCat.comp_apply, HomologicalComplex.iCycles_d]
    simp only [ModuleCat.hom_zero, LinearMap.zero_apply, map_zero]
  ((K.sc n).descHomology (A := ModuleCat.of k (L.homology n →ₗ[k] C))
    (ModuleCat.ofHom
      { toFun := fun (f : K.cycles n) =>
          ((L.sc n).descHomology (ModuleCat.ofHom
            (φ n (K.iCycles n f) ∘ₗ (L.iCycles n).hom)) (by
            ext x
            change φ n (K.iCycles n f) ((L.sc n).iCycles ((L.sc n).toCycles x)) = 0
            rw [← ModuleCat.comp_apply, ShortComplex.toCycles_i]
            exact hcyc _ f x)).hom
        map_add' := fun (f₁ f₂ : K.cycles n) => by
          refine LinearMap.ext fun h => ?_
          obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective (L.sc n).homologyπ).1 inferInstance h
          have key := fun ψ hψ => congrArg (fun χ => ModuleCat.Hom.hom χ x)
            ((L.sc n).π_descHomology (A := ModuleCat.of k C) ψ hψ)
          simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at key
          erw [LinearMap.add_apply, key, key, key]
          erw [map_add (K.iCycles n).hom, map_add]
          rfl
        map_smul' := fun c (f : K.cycles n) => by
          refine LinearMap.ext fun h => ?_
          obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective (L.sc n).homologyπ).1 inferInstance h
          have key := fun ψ hψ => congrArg (fun χ => ModuleCat.Hom.hom χ x)
            ((L.sc n).π_descHomology (A := ModuleCat.of k C) ψ hψ)
          simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at key
          erw [LinearMap.smul_apply, key, key]
          erw [map_smul (K.iCycles n).hom, map_smul]
          rfl }) (by
      ext y : 2
      refine LinearMap.ext fun h => ?_
      obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective (L.sc n).homologyπ).1 inferInstance h
      change (L.sc n).descHomology _ _ _ = 0
      erw [← ModuleCat.comp_apply, ShortComplex.π_descHomology]
      change φ n ((K.sc n).iCycles ((K.sc n).toCycles y)) (L.iCycles n x) = 0
      rw [← ModuleCat.comp_apply, ShortComplex.toCycles_i]
      exact hcocyc _ y x)).hom

end PairingDesc

section CapComplexH

open CategoryTheory

variable {A₁ A₂ : Rep k G} {C : Type u} [AddCommGroup C] [Module k C]
  (B : A₁ →ₗ[k] A₂ →ₗ[k] C) (hB : ∀ g a m, B (A₁.ρ g a) (A₂.ρ g m) = B a m)
include hB

def capPairingCxH (P : ChainComplex (Rep k G) ℕ) (n : ℕ) :
    (P.linearYonedaObj k A₂).homology n →ₗ[k] (P.coinvariantsTensorObj A₁).homology n →ₗ[k] C :=
  pairingDesc (capPairingCx B hB P) (capPairingCx_d B hB P) n

end CapComplexH

variable {Γ : Type*} [Group Γ] {A : Type*} [Group A] [MulDistribMulAction Γ A]

def IsNonAbelianCocycle₁ (f : Γ → A) : Prop := ∀ g h : Γ, f (g * h) = f g * g • f h

variable (Γ A) in
def NonAbelianCocycles₁ : Type _ := {f : Γ → A // IsNonAbelianCocycle₁ f}
variable (Γ A)
instance : One (NonAbelianCocycles₁ Γ A) :=
  ⟨⟨fun _ => 1, fun g h => by simp only [smul_one, mul_one]⟩⟩

def nonAbelianCohomologous : Setoid (NonAbelianCocycles₁ Γ A) where
  r f f' := ∃ a : A, ∀ g, f'.1 g = a * f.1 g * (g • a)⁻¹
  iseqv := by
    refine ⟨fun f => ⟨1, fun g => by simp only [one_mul, smul_one, inv_one, mul_one]⟩,
      fun {f f'} ⟨a, h⟩ => ⟨a⁻¹, fun g => ?_⟩,
      fun {f f' f''} ⟨a, h⟩ ⟨b, h'⟩ => ⟨b * a, fun g => ?_⟩⟩
    · rw [h g, smul_inv']; group
    · rw [h' g, h g, smul_mul']; group

def NonAbelianH1 : Type _ := Quotient (nonAbelianCohomologous Γ A)

instance : One (NonAbelianH1 Γ A) := ⟨Quotient.mk _ 1⟩

end groupCohomology

namespace LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]

def rightTrivialization (g : G) : TangentSpace I g →L[ℝ] GroupLieAlgebra I G :=
  mfderiv I I (fun h : G => h * g⁻¹) g

def wordMapDifferential {ι : Type*} [Fintype ι] [DecidableEq ι] (w : FreeGroup ι) (g : ι → G) :
    (ι → GroupLieAlgebra I G) →L[ℝ] GroupLieAlgebra I G :=
  ∑ i, (rightTrivialization I G (FreeGroup.wordMap w g)).comp
    ((mfderiv I I (fun h : G => FreeGroup.wordMap w (Function.update g i h)) (g i)).comp
      ((mfderiv I I (fun h : G => h * g i) 1).comp (ContinuousLinearMap.proj i)))

end LieGroup
