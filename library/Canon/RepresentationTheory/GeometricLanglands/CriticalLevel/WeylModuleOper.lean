import Canon.RepresentationTheory.GeometricLanglands.CriticalLevel.VacuumCenter
import Canon.RepresentationTheory.GeometricLanglands.Oper.Coordinate
import Canon.RepresentationTheory.GeometricLanglands.Oper.RegularSingularity
import Canon.RepresentationTheory.GeometricLanglands.CriticalLevel.CentralCharacter
import Canon.RepresentationTheory.GeometricLanglands.CriticalLevel.Character

universe u v w u₁

open CategoryTheory
open scoped TensorProduct

noncomputable section

namespace ModuleCat

variable (A : Type*) [Ring A] (M : Type u₁) [AddCommGroup M] [Module A M] (Z : Type w) [CommRing Z]
  [Module Z M] [SMulCommClass Z A M]

/-- `F ↦ M ⊗_Z F` for an `A`-module `M` on which `Z` acts by `A`-endomorphisms, a functor
`Z-mod → A-mod` (`A` acting on `M`).
See more: glc-ii-kac-moody-fle, §16.1.3.
See more: glc-ii-kac-moody-fle, §5.2.3, equation (5.3).
Catalogue: rt-con-vacuum-factorization-functor-vac-crit.
Catalogue: rt-con-factorization-functor-z-g-modules-kazhdan-lusztig-category-v. -/
def bimoduleTensorLeft : ModuleCat.{w} Z ⥤ ModuleCat.{max u₁ w} A where
  obj F := ModuleCat.of _ (M ⊗[Z] F)
  map {F F'} f := ModuleCat.ofHom
    { toFun := f.hom.lTensor _
      map_add' := fun x y ↦ map_add _ x y
      map_smul' := fun a x ↦ by
        induction x using TensorProduct.induction_on with
        | zero => rw [smul_zero, map_zero, smul_zero]
        | tmul v m => rfl
        | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add] }
  map_id F := ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
    change (LinearMap.id : F →ₗ[Z] F).lTensor _ x = x
    rw [LinearMap.lTensor_id, LinearMap.id_apply]
  map_comp {F F' F''} f f' := ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
    change (f'.hom ∘ₗ f.hom).lTensor _ x = f'.hom.lTensor _ (f.hom.lTensor _ x)
    rw [LinearMap.lTensor_comp, LinearMap.comp_apply]

end ModuleCat

namespace LieAlgebra

variable (k : Type u) [Field k] (g : Type v) [LieRing g] [LieAlgebra k g]

/-- The coefficient `φₙ ∈ 𝔤` of `tⁿ` in a loop `φ(t) = Σ φᵢ tⁱ ∈ 𝔤((t))`.
See more: frenkel-gaitsgory-local-geometric-langlands, §4.5, p. 43, unnumbered.
Catalogue: rt-def-conn-nilp-g-connections-nilpotent-residue. -/
def FormalLoopAlgebra.coeff (n : ℤ) : formalLoopAlgebra k g →ₗ[k] g :=
  TensorProduct.lid k g ∘ₗ (HahnSeries.coeff.linearMap n).rTensor g

/-- `Conn^nilp_G ⊂ Conn_G(D×)`: the connection forms `φ` of `∇ = ∂ₜ + φ(t)` with
`φ ∈ 𝔤[[t]] + 𝔫 ⊗ t⁻¹k[[t]]`, i.e. a pole of order `≤ 1` and residue `φ₋₁ ∈ 𝔫`.
See more: frenkel-gaitsgory-local-geometric-langlands, §4.5, p. 43, unnumbered.
Catalogue: rt-def-conn-nilp-g-connections-nilpotent-residue. -/
def FormalLoopAlgebra.nilpResidueConnections (n : Submodule k g) :
    Submodule k (formalLoopAlgebra k g) where
  carrier := {φ | (∀ i : ℤ, i < -1 → FormalLoopAlgebra.coeff k g i φ = 0) ∧
    FormalLoopAlgebra.coeff k g (-1) φ ∈ n}
  add_mem' {φ ψ} hφ hψ := ⟨fun i hi ↦ by rw [map_add, hφ.1 i hi, hψ.1 i hi, add_zero], by
    rw [map_add]; exact n.add_mem hφ.2 hψ.2⟩
  zero_mem' := ⟨fun i _ ↦ map_zero _, by rw [map_zero]; exact n.zero_mem⟩
  smul_mem' c φ hφ := ⟨fun i hi ↦ by rw [map_smul, hφ.1 i hi, smul_zero], by
    rw [map_smul]; exact n.smul_mem c hφ.2⟩

/-- Membership in `Conn^nilp_G`, by definition.
See more: frenkel-gaitsgory-local-geometric-langlands, §4.5, p. 43, unnumbered.
Catalogue: rt-def-conn-nilp-g-connections-nilpotent-residue. -/
@[simp] theorem FormalLoopAlgebra.mem_nilpResidueConnections {n : Submodule k g}
    {φ : formalLoopAlgebra k g} : φ ∈ FormalLoopAlgebra.nilpResidueConnections k g n ↔
      (∀ i : ℤ, i < -1 → FormalLoopAlgebra.coeff k g i φ = 0) ∧
        FormalLoopAlgebra.coeff k g (-1) φ ∈ n :=
  Iff.rfl

variable [CharZero k]

namespace FormalAffineKacMoody

variable (κ : LinearMap.BilinForm k g) (hκ : κ.lieInvariant g) (hκs : κ.IsSymm)

/-- `z(𝔤)_{λ̌,x} = End_{ĝ}(L_{λ̌,x})`: the endomorphisms of the Weyl module
`V_κ(V) = U_κ(ĝ) ⊗_{U(𝔤[[t]] ⊕ k1)} V` commuting with `ĝ_κ` (`z(𝔤)_x` for `V` trivial).
See more: frenkel-lectures-langlands-cft, §9.6, p. 115, prose.
Catalogue: rt-con-induced-x-module-l-x-algebra-z-x. -/
abbrev WeylEndAlgebra (V : Type w) [AddCommGroup V] [Module k V] [LieRingModule g V]
    [LieModule k g V] : Type (max u v w) :=
  Module.End (Enveloping k g κ hκ hκs) (WeylModule k g κ hκ hκs V)

variable (Z : Type w) [CommRing Z] [Module Z (VacuumModule k g κ hκ hκs)]
  [SMulCommClass Z (Enveloping k g κ hκ hκs) (VacuumModule k g κ hκ hκs)]

/-- The factorization functor `z-mod → KL(G)_κ`, `F ↦ F ⊗_z Vac(G)_κ`, for an action of a
commutative algebra `z` on `Vac(G)_κ = V_κ(𝔤)` by `ĝ_κ`-endomorphisms (at `κ = crit`, `z` the
centre and `z-mod ≃ QCoh(Op^reg_Ǧ)`).
See more: glc-ii-kac-moody-fle, §16.1.3.
See more: glc-ii-kac-moody-fle, §5.2.3, equation (5.3).
Catalogue: rt-con-vacuum-factorization-functor-vac-crit.
Catalogue: rt-con-factorization-functor-z-g-modules-kazhdan-lusztig-category-v. -/
abbrev vacuumTensorFunctor :
    ModuleCat.{w} Z ⥤ ModuleCat.{max u v w} (Enveloping k g κ hκ hκs) :=
  ModuleCat.bimoduleTensorLeft (Enveloping k g κ hκ hκs) (VacuumModule k g κ hκ hκs) Z

end FormalAffineKacMoody

variable [FiniteDimensional k g] {O : Type*} [CommRing O] [Algebra k O]

/-- `V_0(γ) = V_χ`: the critical vacuum module `V_{κc}(𝔤)` modulo `Ker(χ̃)·V_{κc}`, where
`χ̃ : End_ĝ V_{κc} ≅ Fun Op(D) → k` is evaluation at the oper `γ` (a `k`-point of `O = Fun Op(D)`)
through `FF`; `Ker(χ̃)·V` is the sum of the images `FF(f)(V)`, `f ∈ ker γ`.
See more: frenkel-langlands-loop-groups, §10.3.3, unnumbered, prose (p. 320).
See more: frenkel-lectures-langlands-cft, §9.1, eq. (9.2), p. 101-102.
Catalogue: rt-con-v-0-quotient-vacuum-module-central-character.
Catalogue: rt-def-module-v-attached-oper. -/
abbrev OperVacuumQuotient (FF : O ≃ₐ[k] FeiginFrenkelAlgebra k g) (γ : O →ₐ[k] k) :
    Type (max u v) :=
  CriticalVacuumModule k g ⧸ ⨆ f ∈ RingHom.ker γ, LinearMap.range (FF f)

/-- `V_{χ_x} = V_{-h∨}(𝔤)_x / Ker(χ̃_x)·V_{-h∨}(𝔤)_x`: `χ̃_x : z(𝔤)_x ≅ Fun Op(D_x) → k` is
evaluation at `γ` through the algebra iso `FF : O ≅ End_ĝ V` and `φ ↦ φ|0⟩ : End_ĝ V ≅ z(𝔤)_x`
(`FeiginFrenkelAlgebra.evalVacuum`), so `Ker(χ̃_x) = {FF(f)|0⟩ : f ∈ ker γ} ⊆ z(𝔤)_x ⊆ V`; it
generates the submodule (it does not contain `|0⟩ = FF(1)|0⟩`).
See more: frenkel-lectures-langlands-cft, §9.2, p. 105, prose.
Catalogue: rt-def-module-v-x-attached-oper-disc-x. -/
abbrev PointOperVacuumQuotient (FF : O ≃ₐ[k] FeiginFrenkelAlgebra k g) (γ : O →ₐ[k] k) :
    Type (max u v) :=
  CriticalVacuumModule k g ⧸ Submodule.span (FormalAffineKacMoody.Enveloping k g (kacMoodyForm k g)
    (fun x y z ↦ by simp only [kacMoodyForm, LinearMap.smul_apply, neg_smul, LinearMap.neg_apply,
      LieModule.traceForm_lieInvariant k g g x y z, smul_eq_mul, mul_neg, neg_neg])
    ⟨fun x y ↦ by simp only [kacMoodyForm, LinearMap.smul_apply, neg_smul, LinearMap.neg_apply,
      LieModule.traceForm_comm k g g x y, smul_eq_mul]⟩)
    ((fun f ↦ (FeiginFrenkelAlgebra.evalVacuum k g (FF f) : CriticalVacuumModule k g)) ''
      (RingHom.ker γ : Set O))

variable {Oreg : Type*} [CommRing Oreg] [Algebra k Oreg]

/-- The regular block `ĝc-mod_reg`: critical-level modules on which the centre
`Z(ĝ) ≅ Fun Op(D°)` (through `FF`) acts through the restriction `r : Fun Op(D°) → Fun Op(D)`,
i.e. `ĝc-mod_Y` for `Y = Op(D) = V(ker r)`.
See more: frenkel-langlands-loop-groups, §10.3.3, unnumbered, p. 321.
Catalogue: rt-def-regular-block-c-modreg-c-mod. -/
abbrev CriticalOperRegularBlock (FF : O ≃ₐ[k] CatCenter (CriticalSmoothModule k g))
    (r : O →ₐ[k] Oreg) : Type _ :=
  CriticalBaseChange FF (RingHom.ker r)

end LieAlgebra
