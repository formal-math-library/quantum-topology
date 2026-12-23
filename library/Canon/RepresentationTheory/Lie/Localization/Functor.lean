import Canon.AlgebraicGeometry.DModule.TwistedFlag
import Canon.RepresentationTheory.Lie.Localization
import Canon.RepresentationTheory.Lie.HarishChandraIsomorphism

universe u

open CategoryTheory
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.IsKilling

open LieModule UniversalEnvelopingAlgebra

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  (b : (rootSystem H).Base)

/-- Frenkel's Harish-Chandra homomorphism `Z(𝔤) → Fun 𝔥* = U(𝔥)`, `z ↦ φ(γ(z))`: the projection
`γ` of `z` along `𝔫U(𝔤)` followed by the ρ-shift, so its value at `μ` is `γ(z)(μ + ρ) = χ_μ(z)`
and its image is `(Fun 𝔥*)^W` (for `𝔰𝔩₂` and the Casimir, `μ ↦ (μ(h)² - 1)/2`).
See more: Frenkel, Langlands correspondence for loop groups, §5.1, unnumbered, p. 127.
See more: Miličić, *Localization and representation theory of reductive Lie groups*, §1, p. 19,
unnumbered (citing Bourbaki, Ch. VII, §6, no. 4).
Catalogue: rt-con-harish-chandra-homomorphism. -/
noncomputable def harishChandraHomShifted
    (z : Subalgebra.center K (UniversalEnvelopingAlgebra K L)) : UniversalEnvelopingAlgebra K H :=
  rhoShift H b (harishChandraHom H b z)

end LieAlgebra.IsKilling

namespace LieSubalgebra

open UniversalEnvelopingAlgebra

variable {K L : Type u} [CommRing K] [LieRing L] [LieAlgebra K L] (B : LieSubalgebra K L)

/-- The ring morphism `U(𝔟) → U(𝔤)` induced by the inclusion `𝔟 ⊆ 𝔤`.
See more: Frenkel, Langlands correspondence for loop groups, §5.6, formulas (5.6-7)-(5.6-8).
Catalogue: rt-con-projection-p-m-g-c-map-complexes-h-c-c. -/
noncomputable def envelopingIncl :
    UniversalEnvelopingAlgebra K B →+* UniversalEnvelopingAlgebra K L :=
  (lift K ((ι K).comp B.incl)).toRingHom

/-- The trivial `U(𝔟)`-module `K` (`U(𝔟)` acting through the counit, the lift of the zero
character).
See more: Frenkel, Langlands correspondence for loop groups, §5.6, formulas (5.6-7)-(5.6-8).
Catalogue: rt-con-projection-p-m-g-c-map-complexes-h-c-c. -/
noncomputable def trivialModule : ModuleCat.{u} (UniversalEnvelopingAlgebra K B) :=
  @ModuleCat.of _ _ K _ (Module.compHom K (lift K (0 : B →ₗ⁅K⁆ K)).toRingHom)

/-- The coinduced module `Coind^𝔤_𝔟 K = Hom_{U(𝔟)}(U(𝔤), K)` (trivial `𝔟`-module `K`), Mathlib's
coextension of scalars along `U(𝔟) → U(𝔤)`; `U(𝔤)` acts by `(sf)(u) = f(us)`.
See more: Frenkel, Langlands correspondence for loop groups, §5.6, formulas (5.6-7)-(5.6-8).
Catalogue: rt-con-projection-p-m-g-c-map-complexes-h-c-c. -/
noncomputable def coinduced : ModuleCat.{u} (UniversalEnvelopingAlgebra K L) :=
  (ModuleCat.coextendScalars B.envelopingIncl).obj B.trivialModule

/-- An element of `Coind^𝔤_𝔟 K` is a (`U(𝔟)`-linear) function `U(𝔤) → K`.
See more: Frenkel, Langlands correspondence for loop groups, §5.6, formulas (5.6-7)-(5.6-8).
Catalogue: rt-con-projection-p-m-g-c-map-complexes-h-c-c. -/
noncomputable instance coinduced.instFunLike :
    FunLike B.coinduced (UniversalEnvelopingAlgebra K L) K where
  coe f := ModuleCat.CoextendScalars.equiv B.envelopingIncl B.trivialModule f
  coe_injective _ _ h :=
    (ModuleCat.CoextendScalars.equiv B.envelopingIncl B.trivialModule).injective
      (LinearMap.coe_injective h)

/-- `Coind^𝔤_𝔟 K` is a `K`-module through `K → U(𝔤)`: `(tf)(u) = f(ut)`.
See more: Frenkel, Langlands correspondence for loop groups, §5.6, formulas (5.6-7)-(5.6-8).
Catalogue: rt-con-projection-p-m-g-c-map-complexes-h-c-c. -/
noncomputable instance coinduced.instModule : Module K B.coinduced :=
  Module.compHom _ (algebraMap K (UniversalEnvelopingAlgebra K L))

/-- The `K`- and `U(𝔤)`-actions on `Coind^𝔤_𝔟 K` are compatible.
See more: Frenkel, Langlands correspondence for loop groups, §5.6, formulas (5.6-7)-(5.6-8).
Catalogue: rt-con-projection-p-m-g-c-map-complexes-h-c-c. -/
instance coinduced.instIsScalarTower :
    IsScalarTower K (UniversalEnvelopingAlgebra K L) B.coinduced :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

/-- The action of `𝔤` on `Coind^𝔤_𝔟 K` by right translation, `⁅ξ, f⁆ = ι(ξ) • f`, i.e.
`(ξf)(u) = f(uξ)`.
See more: Frenkel, Langlands correspondence for loop groups, §5.6, formulas (5.6-7)-(5.6-8).
Catalogue: rt-con-projection-p-m-g-c-map-complexes-h-c-c. -/
noncomputable instance coinduced.instLieRingModule : LieRingModule L B.coinduced where
  bracket x m := ι K x • m
  add_lie x y m := by simp only [map_add, add_smul]
  lie_add x m n := by simp only [smul_add]
  leibniz_lie x y m := by
    simp only [LieHom.map_lie, LieRing.of_associative_ring_bracket, sub_smul, mul_smul]
    abel

/-- `Coind^𝔤_𝔟 K` is a Lie module over `𝔤`.
See more: Frenkel, Langlands correspondence for loop groups, §5.6, formulas (5.6-7)-(5.6-8).
Catalogue: rt-con-projection-p-m-g-c-map-complexes-h-c-c. -/
noncomputable instance coinduced.instLieModule : LieModule K L B.coinduced where
  smul_lie t x m := by
    change ι K (t • x) • m = t • ι K x • m
    rw [map_smul, ← smul_assoc]
  lie_smul t x m := by
    change ι K x • t • m = t • ι K x • m
    rw [smul_comm]

/-- The projection `p : Coind^𝔤_𝔟 K → K`, `f ↦ f(1)`.
See more: Frenkel, Langlands correspondence for loop groups, §5.6, formulas (5.6-7)-(5.6-8).
Catalogue: rt-con-projection-p-m-g-c-map-complexes-h-c-c. -/
noncomputable def coinducedEval : B.coinduced →ₗ[K] K where
  toFun f := f 1
  map_add' _ _ := rfl
  map_smul' t f := by
    have h := (ModuleCat.CoextendScalars.equiv B.envelopingIncl B.trivialModule f).map_smul
      (algebraMap K (UniversalEnvelopingAlgebra K B) t) (1 : UniversalEnvelopingAlgebra K L)
    have h1 : B.envelopingIncl (algebraMap K _ t) =
        algebraMap K (UniversalEnvelopingAlgebra K L) t :=
      (lift K ((ι K).comp B.incl)).commutes t
    have h2 : lift K (0 : B →ₗ⁅K⁆ K) (algebraMap K _ t) = t := (lift K _).commutes t
    change f (1 * algebraMap K _ t) = t * f 1
    change f (B.envelopingIncl (algebraMap K _ t) * 1) =
      lift K (0 : B →ₗ⁅K⁆ K) (algebraMap K _ t) * f 1 at h
    rwa [h1, h2, mul_one, ← one_mul (algebraMap K _ t)] at h

/-- `Φ_𝔥 : C^i(𝔤, Coind^𝔤_𝔟 K) → C^i(𝔥, K)`: an `i`-cochain (an alternating map `𝔤^i → M`) is
restricted to `𝔥` and composed with `p`.
See more: Frenkel, Langlands correspondence for loop groups, §5.6, formulas (5.6-7)-(5.6-8).
Catalogue: rt-con-projection-p-m-g-c-map-complexes-h-c-c. -/
noncomputable def cochainRestrictEval (H : LieSubalgebra K L) (i : ℕ) :
    (L [⋀^Fin i]→ₗ[K] B.coinduced) →ₗ[K] (H [⋀^Fin i]→ₗ[K] K) where
  toFun τ := B.coinducedEval.compAlternatingMap (τ.compLinearMap (H.incl : H →ₗ[K] L))
  map_add' τ σ := by
    ext v
    simp only [LinearMap.compAlternatingMap_apply, AlternatingMap.compLinearMap_apply,
      AlternatingMap.add_apply, map_add]
  map_smul' t τ := by
    ext v
    simp only [LinearMap.compAlternatingMap_apply, AlternatingMap.compLinearMap_apply,
      AlternatingMap.smul_apply, map_smul, RingHom.id_apply]

end LieSubalgebra

/-- Extension of scalars `D ⊗_U M = (D ⊗_ℤ M) ⧸ ⟨φ(u) ⊗ m - 1 ⊗ um⟩` along a ring morphism
`φ : U → D` of possibly non-commutative rings (Mathlib's `extendScalars` is for commutative ones).
See more: GLC II (Kac–Moody localization and the FLE), Remark 10.4.6.
Catalogue: rt-con-localization-functor-lie-algebra-action. -/
noncomputable def ModuleCat.tensorInduction {U D : Type u} [Ring U] [Ring D] (φ : U →+* D) :
    ModuleCat.{u} U ⥤ ModuleCat.{u} D where
  obj M := ModuleCat.of D (D ⊗[ℤ] M ⧸ Submodule.span D
    (Set.range fun p : U × M ↦ φ p.1 ⊗ₜ[ℤ] p.2 - (1 : D) ⊗ₜ[ℤ] (p.1 • p.2)))
  map {M N} f := ModuleCat.ofHom (Submodule.mapQ _ _
    (TensorProduct.AlgebraTensorModule.lTensor D D f.hom.toAddMonoidHom.toIntLinearMap)
    (Submodule.span_le.2 (by
      rintro _ ⟨⟨u, m⟩, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap]
      exact Submodule.subset_span ⟨(u, f.hom m), by simp⟩)))
  map_id _ := ModuleCat.hom_ext
    (Submodule.linearMap_qext _ (TensorProduct.AlgebraTensorModule.ext fun _ _ ↦ rfl))
  map_comp _ _ := ModuleCat.hom_ext
    (Submodule.linearMap_qext _ (TensorProduct.AlgebraTensorModule.ext fun _ _ ↦ rfl))

namespace Algebra

/-- Étale coordinates on `Y = Spec A`: functions `x₁, …, xₙ` whose Kähler differentials `dxᵢ` form
a basis of `Ω[A⁄k]` (for smooth `A`, `x : Y → 𝔸ⁿ` is étale). They trivialise `K_Y` by the volume
form `ω = dx₁ ∧ … ∧ dxₙ`.
See more: GLC II (Kac–Moody localization and the FLE), Remark 10.5.5.
Catalogue: rt-con-canonical-bundle-twisted-localization-functor-loc-h-y-k-y. -/
structure EtaleCoordinates (k A : Type u) [CommRing k] [CommRing A] [Algebra k A] (n : ℕ) where
  /-- The coordinate functions `xᵢ`. -/
  coord : Fin n → A
  /-- A basis of the Kähler differentials `Ω[A⁄k]`. -/
  basis : Module.Basis (Fin n) A Ω[A⁄k]
  /-- The basis is `(dxᵢ)ᵢ`. -/
  basis_eq (i : Fin n) : basis i = KaehlerDifferential.D k A (coord i)

namespace EtaleCoordinates

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A] {n : ℕ}
  (e : EtaleCoordinates k A n)

/-- The coordinate vector field `∂ᵢ = ∂/∂xᵢ`, dual to the basis `(dxⱼ)` of `Ω[A⁄k]`.
See more: GLC II (Kac–Moody localization and the FLE), Remark 10.5.5.
Catalogue: rt-con-canonical-bundle-twisted-localization-functor-loc-h-y-k-y. -/
noncomputable def partialDeriv (i : Fin n) : Derivation k A A :=
  (e.basis.coord i).compDer (KaehlerDifferential.D k A)

/-- The divergence with respect to `ω = dx₁ ∧ … ∧ dxₙ`, `div(D) = Σᵢ ∂ᵢ(D xᵢ)`, so that
`Lie_D ω = div(D) ω`.
See more: GLC II (Kac–Moody localization and the FLE), Remark 10.5.5.
Catalogue: rt-con-canonical-bundle-twisted-localization-functor-loc-h-y-k-y. -/
noncomputable def divergence : Derivation k A A →ₗ[k] A where
  toFun D := ∑ i, e.partialDeriv i (D (e.coord i))
  map_add' D E := by
    simp only [Derivation.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' t D := by
    simp only [Derivation.smul_apply, Derivation.map_smul, Finset.smul_sum, RingHom.id_apply]

end EtaleCoordinates

end Algebra

namespace LieAlgebra

variable {k A L : Type u} [CommRing k] [CommRing A] [Algebra k A] [LieRing L] [LieAlgebra k L]
  (α : L →ₗ⁅k⁆ Derivation k A A)

/-- The action `α` of `𝔥` by vector fields, as a Lie morphism `𝔥 → Γ(Y, D_Y)` (a vector field is
a differential operator of order `≤ 1`).
See more: GLC II (Kac–Moody localization and the FLE), Remark 10.4.6.
Catalogue: rt-con-localization-functor-lie-algebra-action. -/
def vectorFieldDiffOp : L →ₗ⁅k⁆ Algebra.diffOp k A where
  toFun x := ⟨(α x : A →ₗ[k] A), Submodule.mem_iSup_of_mem 2 <|
    (Algebra.mem_diffOpOrderLT_succ _ 1 _).2 fun b => (Algebra.mem_diffOpOrderLT_succ _ 0 _).2
      fun c => by
        rw [Algebra.diffOpOrderLT_zero, Submodule.mem_bot]
        refine LinearMap.ext fun y => ?_
        simp only [Algebra.diffOpCommutator, AlgHom.coe_id, id_eq, LinearMap.sub_apply,
          LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply, Derivation.coeFn_coe,
          Derivation.leibniz, smul_eq_mul, add_sub_cancel_left, LinearMap.zero_apply]
        ring⟩
  map_add' x y := Subtype.ext (LinearMap.ext fun a => by
    simp only [map_add, Derivation.coe_add_linearMap, LinearMap.add_apply, Derivation.coeFn_coe,
      AddMemClass.coe_add])
  map_smul' t x := Subtype.ext (LinearMap.ext fun a => by
    simp only [map_smul, Derivation.coe_smul_linearMap, LinearMap.smul_apply,
      Derivation.coeFn_coe, RingHom.id_apply, SetLike.val_smul])
  map_lie' {x y} := Subtype.ext <| LinearMap.ext fun a => by
    change α ⁅x, y⁆ a = α x (α y a) - α y (α x a)
    rw [LieHom.map_lie, Derivation.commutator_apply]

/-- The localization functor `Loc_{𝔥,Y}(M) = D_Y ⊗_{U(𝔥)} M : 𝔥-mod → D-mod(Y)`, `U(𝔥)` acting
on `D_Y` through the vector fields `α`.
See more: GLC II (Kac–Moody localization and the FLE), Remark 10.4.6.
Catalogue: rt-con-localization-functor-lie-algebra-action. -/
noncomputable def localizationFunctor :
    ModuleCat.{u} (UniversalEnvelopingAlgebra k L) ⥤ ModuleCat.{u} (Algebra.diffOp k A) :=
  ModuleCat.tensorInduction (UniversalEnvelopingAlgebra.lift k (vectorFieldDiffOp α)).toRingHom

variable {n : ℕ}

/-- `ξ ↦ α(ξ) + div(α ξ)`, the action of `𝔥` on `K_Y ⊗ N ≅ N` (via `ω ⊗ n ↦ n`, `ω` the volume
form of the étale coordinates `e`, `Lie_{α ξ} ω = div(α ξ) ω`), in `Γ(Y, D_Y)`.
See more: GLC II (Kac–Moody localization and the FLE), Remark 10.5.5.
Catalogue: rt-con-canonical-bundle-twisted-localization-functor-loc-h-y-k-y. -/
noncomputable def twistedVectorFieldDiffOp (e : Algebra.EtaleCoordinates k A n) :
    L →ₗ⁅k⁆ Algebra.diffOp k A where
  toFun x := vectorFieldDiffOp α x + Algebra.diffOpOfFun k A (e.divergence (α x))
  map_add' x y := by simp only [map_add]; abel
  map_smul' t x := by simp only [map_smul, smul_add, RingHom.id_apply]
  map_lie' {x y} := by
    have hcoord (i j : Fin n) : e.partialDeriv i (e.coord j) = if j = i then 1 else 0 := by
      change e.basis.coord i (KaehlerDifferential.D k A (e.coord j)) = _
      rw [← e.basis_eq, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    have hext {D E : Derivation k A A} (h : ∀ i, D (e.coord i) = E (e.coord i)) : D = E := by
      have h' : D.liftKaehlerDifferential = E.liftKaehlerDifferential := e.basis.ext fun i => by
        rw [e.basis_eq, Derivation.liftKaehlerDifferential_comp_D,
          Derivation.liftKaehlerDifferential_comp_D, h]
      ext z
      rw [← Derivation.liftKaehlerDifferential_comp_D D z,
        ← Derivation.liftKaehlerDifferential_comp_D E z, h']
    have hsum (D : Derivation k A A) (z : A) :
        D z = ∑ j, D (e.coord j) * e.partialDeriv j z := by
      rw [← Derivation.liftKaehlerDifferential_comp_D D z,
        ← e.basis.sum_repr (KaehlerDifferential.D k A z)]
      simp only [map_sum, map_smul, e.basis_eq, Derivation.liftKaehlerDifferential_comp_D,
        smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hcomm (i j : Fin n) (z : A) :
        e.partialDeriv i (e.partialDeriv j z) = e.partialDeriv j (e.partialDeriv i z) := by
      have h : ⁅e.partialDeriv i, e.partialDeriv j⁆ = 0 := hext fun l => by
        rw [Derivation.commutator_apply, hcoord, hcoord]
        split_ifs <;>
          simp only [Derivation.map_one_eq_zero, map_zero, sub_zero, Derivation.zero_apply]
      have := congrArg (fun D : Derivation k A A => D z) h
      simpa only [Derivation.commutator_apply, Derivation.zero_apply, sub_eq_zero] using this
    have hdiv (D E : Derivation k A A) :
        e.divergence ⁅D, E⁆ = D (e.divergence E) - E (e.divergence D) := by
      have hL : ∀ D E : Derivation k A A, ∑ i, e.partialDeriv i (D (E (e.coord i))) =
          ∑ i, ∑ j, (D (e.coord j) * e.partialDeriv i (e.partialDeriv j (E (e.coord i))) +
            e.partialDeriv j (E (e.coord i)) * e.partialDeriv i (D (e.coord j))) :=
        fun D E => Finset.sum_congr rfl fun i _ => by
          rw [hsum D (E (e.coord i)), map_sum]
          exact Finset.sum_congr rfl fun j _ => by
            rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      have hR : ∀ D E : Derivation k A A, D (∑ i, e.partialDeriv i (E (e.coord i))) =
          ∑ i, ∑ j, D (e.coord j) * e.partialDeriv i (e.partialDeriv j (E (e.coord i))) :=
        fun D E => by
          rw [hsum D, Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [hcomm]
      have hS : ∀ D E : Derivation k A A, ∑ i, ∑ j,
          e.partialDeriv j (E (e.coord i)) * e.partialDeriv i (D (e.coord j)) =
          ∑ i, ∑ j, e.partialDeriv j (D (e.coord i)) * e.partialDeriv i (E (e.coord j)) :=
        fun D E => by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
      change ∑ i, e.partialDeriv i (⁅D, E⁆ (e.coord i)) =
        D (∑ i, e.partialDeriv i (E (e.coord i))) - E (∑ i, e.partialDeriv i (D (e.coord i)))
      simp only [Derivation.commutator_apply, map_sub, Finset.sum_sub_distrib]
      rw [hL D E, hL E D, hR D E, hR E D]
      simp only [Finset.sum_add_distrib]
      rw [hS D E]
      abel
    exact Subtype.ext <| LinearMap.ext fun b => by
      change α ⁅x, y⁆ b + e.divergence (α ⁅x, y⁆) * b =
        (α x (α y b + e.divergence (α y) * b) +
            e.divergence (α x) * (α y b + e.divergence (α y) * b)) -
          (α y (α x b + e.divergence (α x) * b) +
            e.divergence (α y) * (α x b + e.divergence (α x) * b))
      rw [LieHom.map_lie, Derivation.commutator_apply, hdiv, map_add, map_add,
        Derivation.leibniz, Derivation.leibniz]
      simp only [smul_eq_mul]
      ring

/-- The canonical-bundle-twisted localization `Loc_{𝔥,Y,K_Y}`, left adjoint of
`Γ(Y, K_Y ⊗ oblv(-))`: `D_Y ⊗_{U(𝔥)} M`, `U(𝔥)` acting on `D_Y` through `ξ ↦ α(ξ) + div(α ξ)`,
the divergence taken with respect to the volume form of the étale coordinates `e`.
See more: GLC II (Kac–Moody localization and the FLE), Remark 10.5.5.
Catalogue: rt-con-canonical-bundle-twisted-localization-functor-loc-h-y-k-y. -/
noncomputable def twistedLocalizationFunctor (e : Algebra.EtaleCoordinates k A n) :
    ModuleCat.{u} (UniversalEnvelopingAlgebra k L) ⥤ ModuleCat.{u} (Algebra.diffOp k A) :=
  ModuleCat.tensorInduction
    (UniversalEnvelopingAlgebra.lift k (twistedVectorFieldDiffOp α e)).toRingHom

end LieAlgebra
