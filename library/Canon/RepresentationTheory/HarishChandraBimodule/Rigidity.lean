import Canon.RepresentationTheory.GeometricLanglands.CriticalLevel.TwistedHarishChandra
import Canon.RepresentationTheory.Lie.HarishChandraModule.Basic
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Localization.Construction
import Mathlib.CategoryTheory.Monad.Adjunction
import Mathlib.CategoryTheory.Monoidal.Action.End
import Mathlib.RingTheory.Finiteness.Bilinear
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Topology.Sets.Opens

universe u v w w' w'' u₁ v₁ u₂ v₂ u₃ v₃

open CategoryTheory TensorProduct Opposite

attribute [local instance 100] LieRing.ofAssociativeRing

namespace UniversalEnvelopingAlgebra

variable (K : Type u) [Field K] (L : Type v) [LieRing L] [LieAlgebra K L]

set_option hygiene false in local notation "𝔘" => UniversalEnvelopingAlgebra K L

/-- The *weak dual* `M^∨ = ⊕_V (M_V)^*` of a `𝔘(𝔤)`-bimodule `M` (the weak rigidity structure on
Harish-Chandra bimodules on objects): the functionals `φ ∈ M^*` lying in a finite-dimensional
subspace stable under `ψ ↦ ψ ∘ ad x`, `ad x = x · (-) - (-) · x`, for every `x ∈ 𝔤`.
See more: Bezrukavnikov, Finkelberg, Ostrik, Character D-modules via Drinfeld center of
Harish-Chandra bimodules, §5.2, unnumbered (proof of Lemma 5.2) (p. 20).
Catalogue: rt-con-weak-rigidity-structure-category-harish-chandra-bimodules. -/
def adFiniteDual (M : Type w) [AddCommGroup M] [Module K M] [Module 𝔘 M] [Module 𝔘ᵐᵒᵖ M]
    [IsScalarTower K 𝔘 M] [IsScalarTower K 𝔘ᵐᵒᵖ M] : Submodule K (Module.Dual K M) where
  carrier := {φ | ∃ V : Submodule K (Module.Dual K M), φ ∈ V ∧ FiniteDimensional K V ∧
    ∀ x : L, ∀ ψ ∈ V, ψ ∘ₗ (DistribSMul.toLinearMap K M (ι K x) -
      DistribSMul.toLinearMap K M (MulOpposite.op (ι K x))) ∈ V}
  zero_mem' := ⟨⊥, Submodule.zero_mem _, inferInstance, fun _ ψ hψ => by
    rw [(Submodule.mem_bot K).1 hψ, LinearMap.zero_comp]
    exact Submodule.zero_mem _⟩
  add_mem' := by
    rintro φ₁ φ₂ ⟨V₁, h₁, f₁, s₁⟩ ⟨V₂, h₂, f₂, s₂⟩
    refine ⟨V₁ ⊔ V₂, Submodule.add_mem_sup h₁ h₂, inferInstance, fun x ψ hψ => ?_⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hψ
    rw [LinearMap.add_comp]
    exact Submodule.add_mem_sup (s₁ x a ha) (s₂ x b hb)
  smul_mem' c φ := by
    rintro ⟨V, h, f, s⟩
    exact ⟨V, V.smul_mem c h, f, s⟩

section Dual

variable {K L} (M : Type w) [AddCommGroup M] [Module K M] [Module 𝔘 M] [Module 𝔘ᵐᵒᵖ M]
  [IsScalarTower K 𝔘 M] [IsScalarTower K 𝔘ᵐᵒᵖ M]

/-- The `K`-linear operator `φ ↦ φ ∘ T u` on the weak dual `M^∨`, for finite-dimensional `𝔤` and a
`K`-linear family `T : 𝔘(𝔤) → End_K M` with `T w ∘ ad x = ad x ∘ T w - T [x, w]` (as the left and
right multiplications of `M` are): the common core of the two module structures on `M^∨`. That it
preserves `M^∨` uses the local finiteness of the adjoint action on `𝔘(𝔤)`, proved inline.
See more: Bezrukavnikov, Finkelberg, Ostrik, Character D-modules via Drinfeld center of
Harish-Chandra bimodules, §5.2, unnumbered (proof of Lemma 5.2) (p. 20).
Catalogue: rt-con-weak-rigidity-structure-category-harish-chandra-bimodules. -/
def adFiniteDual.precomp [FiniteDimensional K L] (T : 𝔘 →ₗ[K] Module.End K M)
    (hT : ∀ (x : L) (w : 𝔘), T w ∘ₗ (DistribSMul.toLinearMap K M (ι K x) -
      DistribSMul.toLinearMap K M (MulOpposite.op (ι K x))) =
        (DistribSMul.toLinearMap K M (ι K x) -
          DistribSMul.toLinearMap K M (MulOpposite.op (ι K x))) ∘ₗ T w -
            T (ι K x * w - w * ι K x))
    (u : 𝔘) : adFiniteDual K L M →ₗ[K] adFiniteDual K L M where
  toFun φ := ⟨(φ : Module.Dual K M) ∘ₗ T u, by
    have hfin : ∀ v : 𝔘, ∃ W : Submodule K 𝔘, v ∈ W ∧ FiniteDimensional K W ∧
        ∀ x : L, ∀ w ∈ W, ι K x * w - w * ι K x ∈ W := by
      let P : 𝔘 → Prop := fun v => ∃ W : Submodule K 𝔘, v ∈ W ∧ FiniteDimensional K W ∧
        ∀ x : L, ∀ w ∈ W, ι K x * w - w * ι K x ∈ W
      have hadd : ∀ a b, P a → P b → P (a + b) := by
        rintro a b ⟨V₁, h₁, f₁, s₁⟩ ⟨V₂, h₂, f₂, s₂⟩
        refine ⟨V₁ ⊔ V₂, Submodule.add_mem_sup h₁ h₂, inferInstance, fun x w hw => ?_⟩
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hw
        rw [show ι K x * (a + b) - (a + b) * ι K x =
          (ι K x * a - a * ι K x) + (ι K x * b - b * ι K x) by noncomm_ring]
        exact Submodule.add_mem_sup (s₁ x a ha) (s₂ x b hb)
      have hmul : ∀ a b, P a → P b → P (a * b) := by
        rintro a b ⟨V₁, h₁, f₁, s₁⟩ ⟨V₂, h₂, f₂, s₂⟩
        refine ⟨V₁ * V₂, Submodule.mul_mem_mul h₁ h₂, ?_, fun x w hw => ?_⟩
        · exact (Submodule.fg_iff_finiteDimensional _).1
            (((Submodule.fg_iff_finiteDimensional _).2 f₁).mul
              ((Submodule.fg_iff_finiteDimensional _).2 f₂))
        · induction hw using Submodule.mul_induction_on' with
          | mem_mul_mem a ha b hb =>
            rw [show ι K x * (a * b) - a * b * ι K x =
              (ι K x * a - a * ι K x) * b + a * (ι K x * b - b * ι K x) by noncomm_ring]
            exact add_mem (Submodule.mul_mem_mul (s₁ x a ha) hb)
              (Submodule.mul_mem_mul ha (s₂ x b hb))
          | add a _ b _ ha hb =>
            rw [show ι K x * (a + b) - (a + b) * ι K x =
              (ι K x * a - a * ι K x) + (ι K x * b - b * ι K x) by noncomm_ring]
            exact add_mem ha hb
      have halg : ∀ c : K, P (algebraMap K 𝔘 c) := fun c => by
        refine ⟨K ∙ (1 : 𝔘), ?_, inferInstance, fun x w hw => ?_⟩
        · rw [Algebra.algebraMap_eq_smul_one]
          exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)
        · obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.1 hw
          rw [← Algebra.algebraMap_eq_smul_one, Algebra.commutes, sub_self]
          exact Submodule.zero_mem _
      have hι : ∀ y : L, P (ι K y) := fun y => by
        refine ⟨LinearMap.range (ι K : L →ₗ⁅K⁆ 𝔘).toLinearMap, ⟨y, rfl⟩, inferInstance,
          fun x w hw => ?_⟩
        obtain ⟨z, rfl⟩ := hw
        refine ⟨⁅x, z⁆, ?_⟩
        change ι K ⁅x, z⁆ = _
        rw [LieHom.map_lie, LieRing.of_associative_ring_bracket]
        rfl
      intro v
      obtain ⟨t, rfl⟩ := (RingCon.mkₐ_surjective (α := K) (ringCon K L) :
        Function.Surjective (mkAlgHom K L)) v
      induction t using TensorAlgebra.induction with
      | algebraMap c => rw [AlgHom.commutes]; exact halg c
      | ι y => exact hι y
      | mul a b ha hb => rw [map_mul]; exact hmul _ _ ha hb
      | add a b ha hb => rw [map_add]; exact hadd _ _ ha hb
    obtain ⟨V, hφV, fV, sV⟩ := (show ∃ V : Submodule K (Module.Dual K M), _ from φ.2)
    obtain ⟨W, huW, fW, sW⟩ := hfin u
    let B : Module.Dual K M →ₗ[K] 𝔘 →ₗ[K] Module.Dual K M :=
      (LinearMap.llcomp K M M K).compl₂ T
    refine ⟨Submodule.map₂ B V W, Submodule.apply_mem_map₂ B hφV huW,
      (Submodule.fg_iff_finiteDimensional _).1 (Submodule.FG.map₂ B
        ((Submodule.fg_iff_finiteDimensional _).2 fV)
        ((Submodule.fg_iff_finiteDimensional _).2 fW)), fun x => ?_⟩
    let adx : Module.Dual K M →ₗ[K] Module.Dual K M :=
      (LinearMap.llcomp K M M K).flip (DistribSMul.toLinearMap K M (ι K x) -
        DistribSMul.toLinearMap K M (MulOpposite.op (ι K x)))
    have key : Submodule.map₂ B V W ≤ (Submodule.map₂ B V W).comap adx := by
      refine Submodule.map₂_le.2 fun ψ hψ w hw => ?_
      change (ψ ∘ₗ T w) ∘ₗ _ ∈ Submodule.map₂ B V W
      rw [LinearMap.comp_assoc, hT, LinearMap.comp_sub, ← LinearMap.comp_assoc]
      exact sub_mem (Submodule.apply_mem_map₂ B (sV x ψ hψ) hw)
        (Submodule.apply_mem_map₂ B hψ (sW x w hw))
    exact fun ψ hψ => key hψ⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The left `𝔘(𝔤)`-module structure of the weak dual `M^∨` of a `𝔘(𝔤)`-bimodule, swapped from
the right action of `M`: `(u·φ)(m) = φ(m·u)`.
See more: Bezrukavnikov, Finkelberg, Ostrik, Character D-modules via Drinfeld center of
Harish-Chandra bimodules, §5.2, unnumbered (proof of Lemma 5.2) (p. 20).
Catalogue: rt-con-weak-rigidity-structure-category-harish-chandra-bimodules. -/
instance adFiniteDual.instModule [FiniteDimensional K L] [SMulCommClass 𝔘 𝔘ᵐᵒᵖ M] :
    Module 𝔘 (adFiniteDual K L M) where
  smul u φ := adFiniteDual.precomp M
      { toFun := fun w => DistribSMul.toLinearMap K M (MulOpposite.op w)
        map_add' := fun a b => LinearMap.ext fun m => by
          simp only [MulOpposite.op_add, DistribSMul.toLinearMap_apply, add_smul,
            LinearMap.add_apply]
        map_smul' := fun c a => LinearMap.ext fun m => by
          simp only [MulOpposite.op_smul, DistribSMul.toLinearMap_apply, smul_assoc,
            RingHom.id_apply, LinearMap.smul_apply] }
      (fun x w => LinearMap.ext fun m => by
        simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.coe_mk, AddHom.coe_mk,
          DistribSMul.toLinearMap_apply, smul_sub, MulOpposite.op_sub, MulOpposite.op_mul,
          sub_smul, mul_smul]
        rw [← smul_comm (ι K x) (MulOpposite.op w) m]
        abel) u φ
  one_smul φ := Subtype.ext <| LinearMap.ext fun m => by
    change (φ : Module.Dual K M) (MulOpposite.op (1 : 𝔘) • m) = _
    rw [MulOpposite.op_one, one_smul]
  mul_smul a b φ := Subtype.ext <| LinearMap.ext fun m => by
    change (φ : Module.Dual K M) (MulOpposite.op (a * b) • m) =
      (φ : Module.Dual K M) (MulOpposite.op b • MulOpposite.op a • m)
    rw [MulOpposite.op_mul, mul_smul]
  smul_zero a := rfl
  smul_add a φ ψ := rfl
  add_smul a b φ := Subtype.ext <| LinearMap.ext fun m => by
    change (φ : Module.Dual K M) (MulOpposite.op (a + b) • m) =
      (φ : Module.Dual K M) (MulOpposite.op a • m) + (φ : Module.Dual K M) (MulOpposite.op b • m)
    rw [MulOpposite.op_add, add_smul, map_add]
  zero_smul φ := Subtype.ext <| LinearMap.ext fun m => by
    change (φ : Module.Dual K M) (MulOpposite.op (0 : 𝔘) • m) = 0
    rw [MulOpposite.op_zero, zero_smul, map_zero]

/-- The right `𝔘(𝔤)`-module structure of the weak dual `M^∨` of a `𝔘(𝔤)`-bimodule, swapped from
the left action of `M`: `(φ·u)(m) = φ(u·m)`.
See more: Bezrukavnikov, Finkelberg, Ostrik, Character D-modules via Drinfeld center of
Harish-Chandra bimodules, §5.2, unnumbered (proof of Lemma 5.2) (p. 20).
Catalogue: rt-con-weak-rigidity-structure-category-harish-chandra-bimodules. -/
instance adFiniteDual.instModuleMulOpposite [FiniteDimensional K L] [SMulCommClass 𝔘 𝔘ᵐᵒᵖ M] :
    Module 𝔘ᵐᵒᵖ (adFiniteDual K L M) where
  smul u φ := adFiniteDual.precomp M
      { toFun := fun w => DistribSMul.toLinearMap K M w
        map_add' := fun a b => LinearMap.ext fun m => by
          simp only [DistribSMul.toLinearMap_apply, add_smul, LinearMap.add_apply]
        map_smul' := fun c a => LinearMap.ext fun m => by
          simp only [DistribSMul.toLinearMap_apply, smul_assoc, RingHom.id_apply,
            LinearMap.smul_apply] }
      (fun x w => LinearMap.ext fun m => by
        simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.coe_mk, AddHom.coe_mk,
          DistribSMul.toLinearMap_apply, smul_sub, sub_smul, mul_smul]
        rw [smul_comm w (MulOpposite.op (ι K x)) m]
        abel) u.unop φ
  one_smul φ := Subtype.ext <| LinearMap.ext fun m => by
    change (φ : Module.Dual K M) ((1 : 𝔘ᵐᵒᵖ).unop • m) = _
    rw [MulOpposite.unop_one, one_smul]
  mul_smul a b φ := Subtype.ext <| LinearMap.ext fun m => by
    change (φ : Module.Dual K M) ((a * b).unop • m) =
      (φ : Module.Dual K M) (b.unop • a.unop • m)
    rw [MulOpposite.unop_mul, mul_smul]
  smul_zero a := rfl
  smul_add a φ ψ := rfl
  add_smul a b φ := Subtype.ext <| LinearMap.ext fun m => by
    change (φ : Module.Dual K M) ((a + b).unop • m) =
      (φ : Module.Dual K M) (a.unop • m) + (φ : Module.Dual K M) (b.unop • m)
    rw [MulOpposite.unop_add, add_smul, map_add]
  zero_smul φ := Subtype.ext <| LinearMap.ext fun m => by
    change (φ : Module.Dual K M) ((0 : 𝔘ᵐᵒᵖ).unop • m) = 0
    rw [MulOpposite.unop_zero, zero_smul, map_zero]

/-- The swapped left `𝔘(𝔤)`-action on the weak dual `M^∨` is `K`-linear: `(c • u)·φ = c • (u·φ)`,
so `M^∨` is again an admissible input of `adFiniteDual`.
See more: Bezrukavnikov, Finkelberg, Ostrik, Character D-modules via Drinfeld center of
Harish-Chandra bimodules, §5.2, unnumbered (proof of Lemma 5.2) (p. 20).
Catalogue: rt-con-weak-rigidity-structure-category-harish-chandra-bimodules. -/
instance adFiniteDual.isScalarTower [FiniteDimensional K L] [SMulCommClass 𝔘 𝔘ᵐᵒᵖ M] :
    IsScalarTower K 𝔘 (adFiniteDual K L M) :=
  ⟨fun c u φ => Subtype.ext <| LinearMap.ext fun m => by
    change (φ : Module.Dual K M) (MulOpposite.op (c • u) • m) =
      c • (φ : Module.Dual K M) (MulOpposite.op u • m)
    rw [MulOpposite.op_smul, smul_assoc, map_smul]⟩

/-- The swapped right `𝔘(𝔤)`-action on the weak dual `M^∨` is `K`-linear: `φ·(c • u) = c • (φ·u)`,
so `M^∨` is again an admissible input of `adFiniteDual`.
See more: Bezrukavnikov, Finkelberg, Ostrik, Character D-modules via Drinfeld center of
Harish-Chandra bimodules, §5.2, unnumbered (proof of Lemma 5.2) (p. 20).
Catalogue: rt-con-weak-rigidity-structure-category-harish-chandra-bimodules. -/
instance adFiniteDual.isScalarTower_mulOpposite [FiniteDimensional K L]
    [SMulCommClass 𝔘 𝔘ᵐᵒᵖ M] : IsScalarTower K 𝔘ᵐᵒᵖ (adFiniteDual K L M) :=
  ⟨fun c u φ => Subtype.ext <| LinearMap.ext fun m => by
    change (φ : Module.Dual K M) ((c • u).unop • m) = c • (φ : Module.Dual K M) (u.unop • m)
    rw [MulOpposite.unop_smul, smul_assoc, map_smul]⟩

/-- The two swapped actions on the weak dual `M^∨` commute, `u·(φ·v) = (u·φ)·v`: `M^∨` is a
`𝔘(𝔤)`-bimodule.
See more: Bezrukavnikov, Finkelberg, Ostrik, Character D-modules via Drinfeld center of
Harish-Chandra bimodules, §5.2, unnumbered (proof of Lemma 5.2) (p. 20).
Catalogue: rt-con-weak-rigidity-structure-category-harish-chandra-bimodules. -/
instance adFiniteDual.smulCommClass [FiniteDimensional K L] [SMulCommClass 𝔘 𝔘ᵐᵒᵖ M] :
    SMulCommClass 𝔘 𝔘ᵐᵒᵖ (adFiniteDual K L M) :=
  ⟨fun u v φ => Subtype.ext <| LinearMap.ext fun m => by
    change (φ : Module.Dual K M) (v.unop • MulOpposite.op u • m) =
      (φ : Module.Dual K M) (MulOpposite.op u • v.unop • m)
    rw [smul_comm v.unop (MulOpposite.op u) m]⟩

variable {M} in
/-- The transpose `N^∨ → M^∨`, `φ ↦ φ ∘ f`, of a bimodule map `f : M → N` (the weak dual on
morphisms, contravariant).
See more: Bezrukavnikov, Finkelberg, Ostrik, Character D-modules via Drinfeld center of
Harish-Chandra bimodules, §5.2, unnumbered (proof of Lemma 5.2) (p. 20).
Catalogue: rt-con-weak-rigidity-structure-category-harish-chandra-bimodules. -/
def adFiniteDual.transpose {N : Type w'} [AddCommGroup N] [Module K N] [Module 𝔘 N]
    [Module 𝔘ᵐᵒᵖ N] [IsScalarTower K 𝔘 N] [IsScalarTower K 𝔘ᵐᵒᵖ N] (f : M →ₗ[K] N)
    (hl : ∀ (u : 𝔘) (m : M), f (u • m) = u • f m)
    (hr : ∀ (u : 𝔘ᵐᵒᵖ) (m : M), f (u • m) = u • f m) :
    adFiniteDual K L N →ₗ[K] adFiniteDual K L M where
  toFun φ := ⟨(φ : Module.Dual K N) ∘ₗ f, by
    obtain ⟨V, hφV, fV, sV⟩ :=
      (show ∃ V : Submodule K (Module.Dual K N), _ from φ.2)
    let pre : Module.Dual K N →ₗ[K] Module.Dual K M := (LinearMap.llcomp K M N K).flip f
    refine ⟨V.map pre, Submodule.mem_map_of_mem hφV, inferInstance, fun x => ?_⟩
    rintro _ ⟨ψ, hψ, rfl⟩
    refine ⟨_, sV x ψ hψ, LinearMap.ext fun m => ?_⟩
    simp only [ι_apply, LinearMap.flip_apply, LinearMap.llcomp_apply, LinearMap.coe_comp,
      Function.comp_apply, LinearMap.sub_apply, DistribSMul.toLinearMap_apply, map_sub, hl, hr,
      pre]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Dual

variable {K L} {G : Type w} {Ad : G → L →ₗ⁅K⁆ L} {A : Type w'} [CommRing A] [Algebra K A]

/-- `M^e_HC,A`: the `U(𝔤)`-modules with compatible `A`-action (`A ⊗ U(𝔤)`-modules) on which the
two actions of `Z = U(𝔤)^{Ad G}`, via `e : Z → A` and intrinsically, coincide.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.9.8, unnumbered (p. 285).
Catalogue: rt-def-categories-m-e-hc-c-e-hc-matched-z-actions. -/
def matchedCenterActions (e : adInvariants K L Ad →ₐ[K] A) :
    ObjectProperty (ModuleCat.{w''} (A ⊗[K] 𝔘)) :=
  fun M => ∀ (z : adInvariants K L Ad) (m : M),
    (e z ⊗ₜ[K] (1 : 𝔘)) • m = ((1 : A) ⊗ₜ[K] (z : 𝔘)) • m

/-- `C^e_HC,A`: the complexes of `U(𝔤)`-modules with compatible `A`-action on each of whose terms
the two actions of `Z = U(𝔤)^{Ad G}` coincide.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.9.8, unnumbered (p. 285).
Catalogue: rt-def-categories-m-e-hc-c-e-hc-matched-z-actions. -/
def matchedCenterActionsComplex (e : adInvariants K L Ad →ₐ[K] A) :
    ObjectProperty (CochainComplex (ModuleCat.{w''} (A ⊗[K] 𝔘)) ℤ) :=
  fun C => ∀ n : ℤ, matchedCenterActions e (C.X n)

/-- `D^e_HC,A`: the derived category of `C^e_HC,A`. For an ambient category `C` (the source's
`C_HC,A` of Harish-Chandra complexes with compatible `A`-action) with its functor `F` to complexes
of `U(𝔤)`-modules with compatible `A`-action, `C^e` is the full subcategory of `C` of the objects
`X` with `F X` in `matchedCenterActionsComplex e`, and `D^e` is its localisation at the morphisms
that `F` sends to quasi-isomorphisms.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.9.8, unnumbered (p. 285).
Catalogue: rt-def-categories-m-e-hc-c-e-hc-matched-z-actions. -/
abbrev MatchedCenterDerived (e : adInvariants K L Ad →ₐ[K] A) {C : Type u₁} [Category.{v₁} C]
    (F : C ⥤ CochainComplex (ModuleCat.{w''} (A ⊗[K] 𝔘)) ℤ) :=
  (((HomologicalComplex.quasiIso (ModuleCat.{w''} (A ⊗[K] 𝔘)) (ComplexShape.up ℤ)).inverseImage
    F).inverseImage ((matchedCenterActionsComplex e).inverseImage F).ι).Localization

end UniversalEnvelopingAlgebra

namespace TopologicalSpace.Opens

/-- `IndCoh(W)_Δ ⊆ IndCoh(W)` (`W = LocSys_P̌ ×_{LocSys_Ǧ} LocSys_P̌`, `Δ` the diagonal), for a
presheaf `R` of categories on the opens of `|W|` (`R(⊤) = IndCoh(W)`): the objects supported
set-theoretically on the image of `Δ`, i.e. whose restriction to every nonempty open `U` missing
the image is a zero object.
See more: Gaitsgory, Outline of the proof of the geometric Langlands conjecture for GL(2),
§6.5.2, equation (6.6) (p. 59).
Catalogue: rt-def-diagonal-supported-subcategory-indcoh. -/
def supportedOnRange {Y : Type u₁} {W : Type u₂} [TopologicalSpace W] (Δ : Y → W)
    (R : (Opens W)ᵒᵖ ⥤ Cat.{v₃, u₃}) : ObjectProperty (R.obj (op ⊤)) :=
  fun F => ∀ U : Opens W, (U : Set W).Nonempty → Disjoint (U : Set W) (Set.range Δ) →
    Limits.IsZero ((R.map (homOfLE le_top : U ⟶ ⊤).op).toFunctor.obj F)

end TopologicalSpace.Opens

namespace CategoryTheory.Monad

variable {C₁ : Type u₁} [Category.{v₁} C₁] {C₂ : Type u₂} [Category.{v₂} C₂]

/-- `Ψ_U` intertwines the monads `T₁ = Av^{IndCoh,U/Y}` on `C₁ = IndCoh(U)` and `T₂ = Av^{U/Y}` on
`C₂ = QCoh(U)` (each `Adjunction.toMonad` of `f_* ⊣ f^?`): an invertible `T₂ Ψ ⟶ Ψ T₁` compatible
with units and multiplications.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §8.6.3, unnumbered
(p. 50).
Catalogue: rt-con-indcoh-averaging-monad-av-indcoh-u-y-comparison-av-u-y. -/
structure Intertwining (T₁ : Monad C₁) (T₂ : Monad C₂) (Ψ : C₁ ⥤ C₂) where
  /-- The comparison `T₂(Ψ X) → Ψ(T₁ X)`. -/
  hom : Ψ ⋙ (T₂ : C₂ ⥤ C₂) ⟶ (T₁ : C₁ ⥤ C₁) ⋙ Ψ
  isIso_hom : IsIso hom
  unit (X : C₁) : T₂.η.app (Ψ.obj X) ≫ hom.app X = Ψ.map (T₁.η.app X)
  mul (X : C₁) : T₂.μ.app (Ψ.obj X) ≫ hom.app X =
    (T₂ : C₂ ⥤ C₂).map (hom.app X) ≫ hom.app ((T₁ : C₁ ⥤ C₁).obj X) ≫ Ψ.map (T₁.μ.app X)

variable {T₁ : Monad C₁} {T₂ : Monad C₂} {Ψ : C₁ ⥤ C₂}

/-- The functor `Av^{IndCoh,U/Y}-mod(IndCoh(U)) → Av^{U/Y}-mod(QCoh(U))` induced by `Ψ_U`:
`(X, a) ↦ (Ψ X, T₂ Ψ X → Ψ T₁ X → Ψ X)`, commuting with the forgetful functors.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §8.6.3, unnumbered
(p. 50).
Catalogue: rt-con-indcoh-averaging-monad-av-indcoh-u-y-comparison-av-u-y. -/
@[simps]
def Intertwining.liftAlgebra (I : Intertwining T₁ T₂ Ψ) : T₁.Algebra ⥤ T₂.Algebra where
  obj X :=
    { A := Ψ.obj X.A
      a := I.hom.app X.A ≫ Ψ.map X.a
      unit := by rw [reassoc_of% I.unit, ← Ψ.map_comp, X.unit, Ψ.map_id]
      assoc := by
        have h := I.hom.naturality X.a
        have hX : Ψ.map (T₁.μ.app X.A) ≫ Ψ.map X.a = Ψ.map (T₁.map X.a) ≫ Ψ.map X.a := by
          rw [← Ψ.map_comp, X.assoc, Ψ.map_comp]
        simp only [Functor.comp_map] at h
        simp only [Functor.map_comp, Category.assoc, reassoc_of% I.mul, reassoc_of% h, hX] }
  map {X Y} f :=
    { f := Ψ.map f.f
      h := by
        have h := I.hom.naturality f.f
        have hf : Ψ.map (T₁.map f.f) ≫ Ψ.map Y.a = Ψ.map X.a ≫ Ψ.map f.f := by
          rw [← Ψ.map_comp, f.h, Ψ.map_comp]
        simp only [Functor.comp_map] at h
        simp only [Category.assoc, reassoc_of% h, hf] }
  map_id X := Algebra.Hom.ext (Ψ.map_id X.A)
  map_comp f g := Algebra.Hom.ext (Ψ.map_comp f.f g.f)

end CategoryTheory.Monad
