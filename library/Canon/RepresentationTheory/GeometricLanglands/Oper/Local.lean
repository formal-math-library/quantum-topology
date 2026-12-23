import Mathlib.LinearAlgebra.Contraction
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.PicardGroup
import Mathlib.Tactic.NoncommRing
import Mathlib.Topology.Algebra.LinearTopology

noncomputable section

open scoped TensorProduct

section TopModule

variable (A V : Type*) [CommRing A] [TopologicalSpace A] [AddCommGroup V] [Module A V]
  [TopologicalSpace V]

/-- `V` is a topological module over the commutative topological algebra `A`: a topological
group whose topology is given by open `A`-submodules, on which `A ⊗^! V → V` is continuous (each
open `U` contains `I • V` for an open ideal `I`), separated and complete in that topology.
See more: frenkel-gaitsgory-local-geometric-langlands, §19.1, prose.
Catalogue: rt-def-topological-module-commutative-topological-algebra-pullback-. -/
structure IsCompleteTopModule : Prop where
  isTopologicalAddGroup : IsTopologicalAddGroup V
  isLinearTopology : IsLinearTopology A V
  exists_ideal_smul_le (U : Submodule A V) :
    IsOpen (U : Set V) → ∃ I : Ideal A, IsOpen (I : Set A) ∧ I • (⊤ : Submodule A V) ≤ U
  separated (v : V) : (∀ U : Submodule A V, IsOpen (U : Set V) → v ∈ U) → v = 0
  complete (x : ∀ U : {U : Submodule A V // IsOpen (U : Set V)}, V ⧸ U.1) :
    (∀ U U' : {U : Submodule A V // IsOpen (U : Set V)}, ∀ h : U.1 ≤ U'.1,
      U.1.mapQ U'.1 LinearMap.id h (x U) = x U') →
    ∃ v : V, ∀ U, Submodule.Quotient.mk v = x U

variable (B : Type*) [CommRing B] [Algebra A B] [TopologicalSpace B]

set_option quotPrecheck false in
/-- The index pairs `(U, J)`, `U` an open submodule of `V`, `J` an open ideal of `B`. -/
local notation "𝓘" =>
  {U : Submodule A V // IsOpen (U : Set V)} × {J : Ideal B // IsOpen (J : Set B)}

/-- The pullback `f*(V) = lim_{U,J} (B ⧸ J) ⊗_A V/U` along `f : A → B`, FG's limit of the
discrete modules `(B ⧸ J) ⊗_A V/U`: the compatible families `(x_{U,J})` over the pairs of an open
submodule `U` of `V` and an open ideal `J` of `B`, the transition maps being
`(B ⧸ J → B ⧸ J') ⊗ (V/U → V/U')`. It is the completion of `lim_U (B ⊗_A V/U)`.
See more: frenkel-gaitsgory-local-geometric-langlands, §19.1, prose.
Catalogue: rt-def-topological-module-commutative-topological-algebra-pullback-. -/
def Module.completedBaseChange :
    Submodule B (∀ i : 𝓘, (B ⧸ i.2.1) ⊗[A] (V ⧸ i.1.1)) where
  carrier := {x : ∀ i : 𝓘, (B ⧸ i.2.1) ⊗[A] (V ⧸ i.1.1) | ∀ i i' : 𝓘,
    ∀ (hU : i.1.1 ≤ i'.1.1) (hJ : i.2.1 ≤ i'.2.1),
    TensorProduct.AlgebraTensorModule.map (R := A) (A := B)
      (Ideal.Quotient.factorₐ B hJ).toLinearMap (i.1.1.mapQ i'.1.1 LinearMap.id hU) (x i) = x i'}
  add_mem' hx hy i i' hU hJ := by
    simp only [Pi.add_apply, map_add, hx i i' hU hJ, hy i i' hU hJ]
  zero_mem' i i' hU hJ := map_zero _
  smul_mem' c x hx i i' hU hJ := by simp only [Pi.smul_apply, map_smul, hx i i' hU hJ]

/-- The pullback functor on morphisms: for a continuous `φ : V → W`, `f*(φ) : f*(V) → f*(W)`
sends `(x_{U,J})` to the family whose component at `(U', J)` is the base change to `B ⧸ J` of
`V ⧸ φ⁻¹(U') → W ⧸ U'` applied to `x_{φ⁻¹(U'), J}`.
See more: frenkel-gaitsgory-local-geometric-langlands, §19.1, prose.
Catalogue: rt-def-topological-module-commutative-topological-algebra-pullback-. -/
def Module.completedBaseChange.map {A : Type*} [CommRing A] [Algebra A B] {V W : Type*}
    [AddCommGroup V] [Module A V] [TopologicalSpace V] [AddCommGroup W] [Module A W]
    [TopologicalSpace W] (φ : V →ₗ[A] W) (hφ : Continuous φ) :
    Module.completedBaseChange A V B →ₗ[B] Module.completedBaseChange A W B where
  toFun x := ⟨fun i' => TensorProduct.AlgebraTensorModule.map (R := A) (A := B) LinearMap.id
      ((i'.1.1.comap φ).mapQ i'.1.1 φ le_rfl) (x.1 (⟨i'.1.1.comap φ, i'.1.2.preimage hφ⟩, i'.2)),
    fun i' i'' hU hJ => by
      beta_reduce
      rw [← x.2 (⟨i'.1.1.comap φ, i'.1.2.preimage hφ⟩, i'.2)
        (⟨i''.1.1.comap φ, i''.1.2.preimage hφ⟩, i''.2) (Submodule.comap_mono hU) hJ,
        ← LinearMap.comp_apply, ← LinearMap.comp_apply,
        ← TensorProduct.AlgebraTensorModule.map_comp,
        ← TensorProduct.AlgebraTensorModule.map_comp]
      congr 2
      exact Submodule.linearMap_qext _ rfl⟩
  map_add' x y := Subtype.ext <| funext fun _ => map_add _ _ _
  map_smul' c x := Subtype.ext <| funext fun _ => LinearMap.map_smul _ c _

/-- The inverse-limit topology on `f*(V) = lim_{U,J} (B ⧸ J) ⊗_A V/U`: induced from the product,
over pairs `(U, J)` of an open submodule `U` of `V` and an open ideal `J` of `B`, of the discrete
modules `(B ⧸ J) ⊗_A V/U`; the kernels of `f*(V) → (B ⧸ J) ⊗_A V/U` are a basis of open
submodules at `0`.
See more: frenkel-gaitsgory-local-geometric-langlands, §19.1, prose.
Catalogue: rt-def-topological-module-commutative-topological-algebra-pullback-. -/
instance Module.completedBaseChange.instTopologicalSpace :
    TopologicalSpace (Module.completedBaseChange A V B) :=
  TopologicalSpace.induced Subtype.val (@Pi.topologicalSpace _ _ fun _ => ⊥)

end TopModule

section Disc

variable (k O : Type*) [CommRing k] [CommRing O] [Algebra k O] [IsLocalRing O]

/-- `Ω = Ω̂_{O/k}`, the topological module of differentials on the disc `D = Spec O`: the
`𝔪`-adic completion of the Kähler differentials (for `O = k⟦t⟧`, `Ω = k⟦t⟧ dt`).
See more: frenkel-langlands-loop-groups, §8.2.6, p. 242, prose.
Catalogue: rt-def-topological-module-differentials-disc. -/
abbrev CompletedKaehlerDifferential : Type _ :=
  AdicCompletion (IsLocalRing.maximalIdeal O) Ω[O⁄k]

/-- The differential `d : O → Ω`, `f ↦ df`.
See more: frenkel-langlands-loop-groups, §8.2.6, p. 242, prose.
Catalogue: rt-def-topological-module-differentials-disc. -/
def CompletedKaehlerDifferential.d (f : O) : CompletedKaehlerDifferential k O :=
  AdicCompletion.of _ _ (KaehlerDifferential.D k O f)

end Disc

namespace Algebra

variable {R A Λ : Type*} [CommRing R] [CommRing A] [Algebra R A] [Ring Λ] [Algebra R Λ]
  {ι : A →ₐ[R] Λ} {Λ₁ : Submodule R Λ}
  (hc : ∀ v ∈ Λ₁, ∀ a : A, ι a * v - v * ι a ∈ LinearMap.range ι.toLinearMap)

local notation "ῑ" => Ideal.kerLiftAlg ι

/-- For `v ∈ Λ_1`, the derivation `a ↦ [v, a] = v a − a v` of `O_{X_0} = A ⧸ ker ι` over `R`.
See more: simpson-moduli-i, p. 32-33, prose.
Catalogue: rt-def-symbol-map-2. -/
def commutatorDerivation : Λ₁ →ₗ[R] Derivation R (A ⧸ RingHom.ker ι) (A ⧸ RingHom.ker ι) :=
  have inj : Function.Injective ῑ := Ideal.kerLiftAlg_injective ι
  have hD (v : Λ₁) (x : A ⧸ RingHom.ker ι) :
      ῑ (Function.invFun ῑ (v * ῑ x - ῑ x * v)) = v * ῑ x - ῑ x * v := by
    refine Function.invFun_eq ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, hb⟩ := hc v v.2 a
    refine ⟨Ideal.Quotient.mk _ (-b), ?_⟩
    rw [AlgHom.toLinearMap_apply] at hb
    rw [Ideal.kerLiftAlg_mk, Ideal.kerLiftAlg_mk, map_neg, hb, neg_sub]
  { toFun := fun v => Derivation.mk' ⟨⟨fun x => Function.invFun ῑ (v * ῑ x - ῑ x * v),
        fun x y => inj (by rw [hD, map_add, map_add, hD, hD]; noncomm_ring)⟩,
        fun r x => inj (by rw [RingHom.id_apply, hD, map_smul, map_smul, hD, mul_smul_comm,
          smul_mul_assoc, smul_sub])⟩
      fun x y => inj (by
        have hxy : ῑ y * ῑ (Function.invFun ῑ (v * ῑ x - ῑ x * v)) =
            ῑ (Function.invFun ῑ (v * ῑ x - ῑ x * v)) * ῑ y := by
          rw [← map_mul, ← map_mul, mul_comm]
        rw [hD] at hxy
        simp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [hD, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_mul, hD, hD, hxy]
        noncomm_ring)
    map_add' := fun v w => Derivation.ext fun x => inj (by
      simp only [Derivation.add_apply, Derivation.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
      rw [map_add, hD, hD, hD, Submodule.coe_add]; noncomm_ring)
    map_smul' := fun r v => Derivation.ext fun x => inj (by
      simp only [Derivation.smul_apply, Derivation.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        RingHom.id_apply]
      rw [map_smul, hD, hD, Submodule.coe_smul, smul_mul_assoc, mul_smul_comm, smul_sub]) }

/-- The symbol `σ : Gr_1(Λ) = Λ_1 / Λ_0 → Hom(Ω^1_{X_0/S}, O_{X_0})`, `σ(v)(da) = [v, a]`,
for `Λ_0 = ι(A)` and `O_{X_0} = A ⧸ ker ι`.
See more: simpson-moduli-i, p. 32-33, prose.
Catalogue: rt-def-symbol-map-2. -/
def firstOrderSymbol :
    Λ₁ ⧸ (LinearMap.range ι.toLinearMap).comap Λ₁.subtype →ₗ[R]
      (Ω[A ⧸ RingHom.ker ι⁄R] →ₗ[A ⧸ RingHom.ker ι] A ⧸ RingHom.ker ι) :=
  ((KaehlerDifferential.linearMapEquivDerivation R (A ⧸ RingHom.ker ι)).symm.restrictScalars
    R).toLinearMap ∘ₗ Submodule.liftQ _ (commutatorDerivation hc) (fun v hv => by
      obtain ⟨a, ha⟩ := hv
      refine LinearMap.mem_ker.2 (Derivation.ext fun x => Ideal.kerLiftAlg_injective ι ?_)
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hv : (v : Λ) = ῑ (Ideal.Quotient.mk _ a) := by
        rw [Ideal.kerLiftAlg_mk, ← AlgHom.toLinearMap_apply, ha]; rfl
      show ῑ (Function.invFun ῑ ((v : Λ) * ῑ (Ideal.Quotient.mk _ b) -
        ῑ (Ideal.Quotient.mk _ b) * v)) = ῑ 0
      rw [hv, ← map_mul ῑ, ← map_mul ῑ, mul_comm (Ideal.Quotient.mk _ a), sub_self,
        map_zero]
      exact Function.invFun_eq ⟨0, map_zero _⟩)

end Algebra

namespace LinearMap

variable {k R M N : Type*} [CommRing k] [CommRing R] [Algebra k R] [AddCommMonoid M]
  [Module k M] [Module R M] [IsScalarTower k R M] [AddCommMonoid N] [Module k N] [Module R N]
  [IsScalarTower k R N]

/-- Grothendieck's commutator `[P, r] = P ∘ r − r ∘ P = P ∘ r + (−r) ∘ P` of a `k`-linear map
with `r ∈ R`.
See more: beilinson-drinfeld-hitchin, Example 3.1.6.
Catalogue: rt-def-sturm-liouville-operator. -/
def smulCommutator (r : R) (P : M →ₗ[k] N) : M →ₗ[k] N :=
  P ∘ₗ (LinearMap.lsmul R M r).restrictScalars k +
    (LinearMap.lsmul R N (-r)).restrictScalars k ∘ₗ P

end LinearMap

namespace AlgebraicGeometry

variable (k R A : Type*) [CommRing k] [CommRing R] [Algebra k R] [AddCommGroup A] [Module k A]
  [Module R A] [IsScalarTower k R A]

/-- A Sturm–Liouville operator on the chart `Spec R` of a curve: on the invertible sheaf `A`, a
differential operator `∂ : A → ω ⊗ A^{-1}` of order `≤ 2`, self-adjoint
(`⟨∂a, b⟩ − ⟨∂b, a⟩ = d B(a, b)`, `B` of order `≤ 1` in each variable), whose symbol has no
zeros (its values `[[∂, r], s] a` generate `ω ⊗ A^{-1}`).
See more: beilinson-drinfeld-hitchin, Example 3.1.6.
Catalogue: rt-def-sturm-liouville-operator. -/
structure SturmLiouvilleOperator [Module.Invertible R A] where
  /-- The operator `∂ : A → A^{-1} ⊗ ω`. -/
  toLinearMap : A →ₗ[k] Module.Dual R A ⊗[R] Ω[R⁄k]
  order_le_two (r s t : R) :
    ((toLinearMap.smulCommutator r).smulCommutator s).smulCommutator t = 0
  isSelfAdjoint : ∃ B : A →ₗ[k] A →ₗ[k] R,
    (∀ (b : A) (r s : R), ((B.flip b : A →ₗ[k] R).smulCommutator r).smulCommutator s = 0) ∧
    (∀ (a : A) (r s : R), ((B a : A →ₗ[k] R).smulCommutator r).smulCommutator s = 0) ∧
    ∀ a b, dualTensorHom R A Ω[R⁄k] (toLinearMap a) b -
      dualTensorHom R A Ω[R⁄k] (toLinearMap b) a = KaehlerDifferential.D k R (B a b)
  symbol_span : Submodule.span R
    {n | ∃ (r s : R) (a : A), (toLinearMap.smulCommutator r).smulCommutator s a = n} = ⊤

end AlgebraicGeometry
