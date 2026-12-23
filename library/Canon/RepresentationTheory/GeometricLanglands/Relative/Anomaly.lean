import Canon.AlgebraicGeometry.Group.Reductive.SimplyConnectedCover
import Canon.RepresentationTheory.GeometricLanglands.Plancherel
import Canon.RepresentationTheory.GeometricLanglands.Relative
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.Coalgebra.Convolution
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

noncomputable section

universe u v w w₁ w₂ w₃

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TensorProduct WithConv

namespace HopfAlgebra

variable (k : Type u) [Field k] (H : Type v) [CommRing H] [HopfAlgebra k H]

/-- `Lie G` for `G = Spec H`: the `ε`-derivations `ξ : H → k`, `ξ(ab) = ε(a) ξ(b) + ε(b) ξ(a)`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §1, unnumbered (point (i)).
Catalogue: rt-def-hamiltonian-g-variety. -/
def tangentAtOne : Submodule k (H →ₗ[k] k) where
  carrier := {ξ | ∀ a b, ξ (a * b) = Coalgebra.counit a * ξ b + Coalgebra.counit b * ξ a}
  add_mem' {ξ η} hξ hη a b := by
    simp only [Set.mem_ofPred_eq, LinearMap.add_apply] at *
    rw [hξ, hη]; ring
  zero_mem' a b := by simp only [LinearMap.zero_apply, mul_zero, add_zero]
  smul_mem' c ξ hξ a b := by
    simp only [Set.mem_ofPred_eq, LinearMap.smul_apply, smul_eq_mul] at *
    rw [hξ]; ring

/-- The bracket of `Lie G`: `ξ * η - η * ξ`, `(ξ * η)(h) = (ξ ⊗ η)(Δ h)` (convolution).
See more: ben-zvi-sakellaridis-venkatesh-relative, §1, unnumbered (point (i)).
Catalogue: rt-def-hamiltonian-g-variety. -/
def convBracket (ξ η : H →ₗ[k] k) : H →ₗ[k] k :=
  ofConv (toConv ξ * toConv η - toConv η * toConv ξ)

/-- Membership in `Lie G` is the `ε`-derivation rule.
See more: ben-zvi-sakellaridis-venkatesh-relative, §1, unnumbered (point (i)).
Catalogue: rt-def-hamiltonian-g-variety. -/
@[simp]
theorem mem_tangentAtOne {ξ : H →ₗ[k] k} : ξ ∈ tangentAtOne k H ↔
    ∀ a b, ξ (a * b) = Coalgebra.counit a * ξ b + Coalgebra.counit b * ξ a := Iff.rfl

variable (A : Type w) [CommRing A] [Algebra k A]

/-- An affine `G`-variety `X = Spec A`: a coassociative counital coaction `ρ : A → H ⊗ A`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §1, unnumbered (point (i)).
Catalogue: rt-def-hamiltonian-g-variety. -/
structure ComoduleAlgebra where
  /-- The coaction, `ρ f (g, x) = f (g x)`. -/
  coaction : A →ₐ[k] H ⊗[k] A
  /-- Coassociativity, `(Δ ⊗ id) ∘ ρ = (id ⊗ ρ) ∘ ρ`: `(gh) x = g (h x)`. -/
  coassoc : (Coalgebra.comul (R := k) (A := H)).rTensor A ∘ₗ coaction.toLinearMap =
    (TensorProduct.assoc k H H A).symm.toLinearMap ∘ₗ coaction.toLinearMap.lTensor H ∘ₗ
      coaction.toLinearMap
  /-- Counitality, `(ε ⊗ id) ∘ ρ = id`: the identity of `G` acts trivially. -/
  counit : (TensorProduct.lid k A).toLinearMap ∘ₗ
    (Coalgebra.counit (R := k) (A := H)).rTensor A ∘ₗ coaction.toLinearMap = LinearMap.id

variable {k H A}

/-- Restriction along `d : G → G` (comorphism `d : H → H`): `ρ^d = (d ⊗ id) ∘ ρ`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §2.3.2, unnumbered.
Catalogue: rt-not-twisted-g-variety-x-d. -/
def ComoduleAlgebra.restrict (X : ComoduleAlgebra k H A) (d : H →ₐc[k] H) :
    ComoduleAlgebra k H A where
  coaction := (Algebra.TensorProduct.map d.toAlgHom (AlgHom.id k A)).comp X.coaction
  coassoc := by
    change Coalgebra.comul.rTensor A ∘ₗ ((d : H →ₗ[k] H).rTensor A ∘ₗ X.coaction.toLinearMap) =
      (TensorProduct.assoc k H H A).symm.toLinearMap ∘ₗ
        ((d : H →ₗ[k] H).rTensor A ∘ₗ X.coaction.toLinearMap).lTensor H ∘ₗ
          ((d : H →ₗ[k] H).rTensor A ∘ₗ X.coaction.toLinearMap)
    have key : (TensorProduct.map (d : H →ₗ[k] H) d).rTensor A ∘ₗ
        (TensorProduct.assoc k H H A).symm.toLinearMap =
        (TensorProduct.assoc k H H A).symm.toLinearMap ∘ₗ
          ((d : H →ₗ[k] H).rTensor A).lTensor H ∘ₗ (d : H →ₗ[k] H).rTensor (H ⊗[k] A) := by
      ext h h' a
      simp only [AlgebraTensorModule.curry_apply, LinearMap.restrictScalars_self, curry_apply,
        LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, assoc_symm_tmul,
        LinearMap.rTensor_tmul, map_tmul, LinearMap.coe_coe, LinearMap.lTensor_comp_rTensor]
    rw [← LinearMap.comp_assoc, ← LinearMap.rTensor_comp, ← CoalgHomClass.map_comp_comul d,
      LinearMap.rTensor_comp, LinearMap.comp_assoc, X.coassoc, ← LinearMap.comp_assoc, key,
      LinearMap.lTensor_comp, LinearMap.comp_assoc, LinearMap.comp_assoc, LinearMap.comp_assoc,
      ← LinearMap.comp_assoc _ ((d : H →ₗ[k] H).rTensor A) (X.coaction.toLinearMap.lTensor H),
      LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_assoc]
  counit := by
    refine LinearMap.ext fun f => (congrArg (TensorProduct.lid k A) ?_).trans
      (LinearMap.congr_fun X.counit f)
    change Coalgebra.counit.rTensor A ((d : H →ₗ[k] H).rTensor A (X.coaction f)) = _
    rw [← LinearMap.rTensor_comp_apply, CoalgHomClass.counit_comp]; rfl

/-- The twisted `G`-variety `X^d`: the variety `X`, with `g` acting as `d(g)` acts on `X`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §2.3.2, unnumbered.
Catalogue: rt-not-twisted-g-variety-x-d. -/
abbrev ComoduleAlgebra.twist (X : ComoduleAlgebra k H A) (d : H →ₐc[k] H) : ComoduleAlgebra k H A :=
  X.restrict d

variable (k H A)

/-- The linear form `h ↦ ∑ ξᵢ(h) rᵢ` on `H`, with values in `R`, of `t = ∑ rᵢ ⊗ ξᵢ ∈ R ⊗ Lie G`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §1, unnumbered (point (i)).
Catalogue: rt-def-hamiltonian-g-variety. -/
def tangentAtOneForm (R : Type*) [CommRing R] [Algebra k R] :
    R ⊗[k] tangentAtOne k H →ₗ[k] H →ₗ[k] R :=
  dualTensorHom k H R ∘ₗ (TensorProduct.comm k R (Module.Dual k H)).toLinearMap ∘ₗ
    (tangentAtOne k H).subtype.lTensor R

/-- A Hamiltonian `G`-space `M = Spec A`: a `G`-variety with a nondegenerate Poisson bracket that
`G` preserves, and a `G`-equivariant moment map `μ : M → 𝔤*`, given by its comoment map
`μ* : Lie G → A`, `{μ* ξ, -} = -(ξ ⊗ id) ∘ ρ`, `{μ* ξ, μ* η} = μ* [ξ, η]`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §1, unnumbered (point (i)).
Catalogue: rt-def-hamiltonian-g-variety. -/
structure HamiltonianSpace extends ComoduleAlgebra k H A where
  /-- The Poisson bracket of the symplectic form. -/
  poisson : PoissonAlgebra k A
  /-- Nondegeneracy of the bracket, `Ω_A → Der(A)`, `df ↦ {f, -}` bijective; it stands in for the
  symplectic form (no smoothness of `M` is imposed). -/
  nondegenerate : poisson.Nondegenerate
  /-- `G` acts by symplectomorphisms, `ρ {a, b} = {ρ a, ρ b}`, with the bracket of `A` extended
  `H`-linearly to `H ⊗ A`. -/
  symplectic (a b : A) : coaction (poisson.bracket a b) =
    LinearMap.BilinMap.baseChange H poisson.bracket (coaction a) (coaction b)
  /-- The comoment map `μ*`, dual to the moment map `μ : M → 𝔤*`. -/
  comoment : tangentAtOne k H →ₗ[k] A
  /-- The moment condition: the Hamiltonian vector field `{μ* ξ, -}` of `μ* ξ` is the
  infinitesimal action `-(ξ ⊗ id) ∘ ρ` of `ξ`. -/
  isMoment (ξ : tangentAtOne k H) (f : A) :
    poisson.bracket (comoment ξ) f = -TensorProduct.lid k A ((ξ : H →ₗ[k] k).rTensor A (coaction f))
  /-- Infinitesimal equivariance of `μ`: `μ*` is a Lie algebra map, `{μ* ξ, μ* η} = μ* [ξ, η]`. -/
  equivariant (ξ η ζ : tangentAtOne k H) : (ζ : H →ₗ[k] k) = convBracket k H ξ η →
    poisson.bracket (comoment ξ) (comoment η) = comoment ζ
  /-- Equivariance of `μ` under `G`, `⟨μ(g x), ξ⟩ = ⟨μ(x), Ad(g⁻¹) ξ⟩`, for a point `g` of `G` with
  values in a commutative algebra `R`. Here `t ∈ R ⊗ Lie G` is `Ad(g⁻¹) ξ`, that is `ξ g = g t` for
  the convolution product of linear forms. -/
  equivariant_point (R : Type v) [CommRing R] [Algebra k R] (g : H →ₐ[k] R)
    (ξ : tangentAtOne k H) (t : R ⊗[k] tangentAtOne k H) :
    toConv (Algebra.linearMap k R ∘ₗ (ξ : H →ₗ[k] k)) * toConv g.toLinearMap =
        toConv g.toLinearMap * toConv (tangentAtOneForm k H R t) →
      g.toLinearMap.rTensor A (coaction (comoment ξ)) = comoment.lTensor R t

variable {k H A}

/-- The differential `Lie G → Lie G`, `ξ ↦ ξ ∘ d`, of `d : G → G`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §3.9.7, unnumbered, prose (preceding Lemma 3.9.10).
Catalogue: rt-not-m-d-m-duality-involution-twist-negation-hamiltonian-space. -/
def tangentMap (d : H →ₐc[k] H) : tangentAtOne k H →ₗ[k] tangentAtOne k H where
  toFun ξ := ⟨ξ.1 ∘ₗ (d : H →ₗ[k] H), (mem_tangentAtOne k H).2 fun a b => by
    change ξ.1 (d (a * b)) = _ * ξ.1 (d b) + _ * ξ.1 (d a)
    rw [map_mul, (mem_tangentAtOne k H).1 ξ.2, CoalgHomClass.counit_comp_apply,
      CoalgHomClass.counit_comp_apply]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `M^d`: the action and moment map twisted by `d`, `μ*^d ξ = μ* (ξ ∘ d)`; same form.
See more: ben-zvi-sakellaridis-venkatesh-relative, §3.9.7, unnumbered, prose (preceding Lemma 3.9.10).
Catalogue: rt-not-m-d-m-duality-involution-twist-negation-hamiltonian-space. -/
def HamiltonianSpace.twist (M : HamiltonianSpace k H A) (d : H →ₐc[k] H) :
    HamiltonianSpace k H A where
  toComoduleAlgebra := M.toComoduleAlgebra.restrict d
  poisson := M.poisson
  nondegenerate := M.nondegenerate
  symplectic a b := by
    have key (u v : H ⊗[k] A) : Algebra.TensorProduct.map d.toAlgHom (AlgHom.id k A)
        (LinearMap.BilinMap.baseChange H M.poisson.bracket u v) =
        LinearMap.BilinMap.baseChange H M.poisson.bracket
          (Algebra.TensorProduct.map d.toAlgHom (AlgHom.id k A) u)
          (Algebra.TensorProduct.map d.toAlgHom (AlgHom.id k A) v) := by
      induction u using TensorProduct.induction_on with
      | zero => simp only [map_zero, LinearMap.zero_apply]
      | add u w hu hw => simp only [map_add, LinearMap.add_apply, hu, hw]
      | tmul g a =>
        induction v using TensorProduct.induction_on with
        | zero => simp only [map_zero]
        | add v w hv hw => simp only [map_add, hv, hw]
        | tmul h b => simp only [LinearMap.BilinMap.baseChange_tmul,
          Algebra.TensorProduct.map_tmul, map_mul, AlgHom.id_apply]
    exact (congrArg _ (M.symplectic a b)).trans (key _ _)
  comoment := M.comoment ∘ₗ tangentMap d
  isMoment ξ f := by
    have e : (tangentMap d ξ : H →ₗ[k] k).rTensor A (M.coaction f) =
        (ξ : H →ₗ[k] k).rTensor A ((M.toComoduleAlgebra.restrict d).coaction f) :=
      LinearMap.rTensor_comp_apply _ _ _ _
    rw [LinearMap.comp_apply, M.isMoment, e]
  equivariant ξ η ζ h := by
    refine M.equivariant _ _ _ ?_
    change ζ.1 ∘ₗ d.toCoalgHom.toLinearMap = _
    rw [h, convBracket, ofConv_sub, LinearMap.sub_comp, LinearMap.convMul_comp_coalgHom_distrib,
      LinearMap.convMul_comp_coalgHom_distrib]; rfl
  equivariant_point R _ _ g ξ t h := by
    have ht (t : R ⊗[k] tangentAtOne k H) : tangentAtOneForm k H R ((tangentMap d).lTensor R t) =
        tangentAtOneForm k H R t ∘ₗ d.toCoalgHom.toLinearMap := by
      induction t using TensorProduct.induction_on with
      | zero => simp only [map_zero, LinearMap.zero_comp]
      | add t u ht hu => simp only [map_add, ht, hu, LinearMap.add_comp]
      | tmul r η => rfl
    have h' := congrArg (fun φ => toConv (φ.ofConv ∘ₗ d.toCoalgHom.toLinearMap)) h
    simp only [LinearMap.convMul_comp_coalgHom_distrib] at h'
    have key := M.equivariant_point R (g.comp d.toAlgHom) (tangentMap d ξ)
      ((tangentMap d).lTensor R t) (by rw [ht]; exact h')
    rw [← LinearMap.lTensor_comp_apply] at key
    exact (LinearMap.rTensor_comp_apply _ _ _ _).symm.trans key

/-- `M̄`: the symplectic form (bracket) and the moment map negated, the action unchanged.
See more: ben-zvi-sakellaridis-venkatesh-relative, §3.9.7, unnumbered, prose (preceding Lemma 3.9.10).
Catalogue: rt-not-m-d-m-duality-involution-twist-negation-hamiltonian-space. -/
def HamiltonianSpace.neg (M : HamiltonianSpace k H A) : HamiltonianSpace k H A where
  toComoduleAlgebra := M.toComoduleAlgebra
  poisson :=
    { bracket := -M.poisson.bracket
      bracket_self a := by simp only [LinearMap.neg_apply, M.poisson.bracket_self, neg_zero]
      jacobi a b c := by
        simp only [LinearMap.neg_apply, map_neg, neg_neg]; exact M.poisson.jacobi a b c
      leibniz a b c := by simp only [LinearMap.neg_apply, M.poisson.leibniz]; ring }
  nondegenerate := by
    have key : ∀ L : Ω[A⁄k] →ₗ[A] Derivation k A A,
        L = -M.poisson.hamiltonianDerivation.liftKaehlerDifferential → Function.Bijective L := by
      rintro _ rfl; exact neg_involutive.bijective.comp M.nondegenerate
    refine key _ (Derivation.liftKaehlerDifferential_unique _ _ ?_)
    ext x a
    change (Derivation.liftKaehlerDifferential (_ : Derivation k A (Derivation k A A))
      (KaehlerDifferential.D k A x) : Derivation k A A) a =
      (-Derivation.liftKaehlerDifferential M.poisson.hamiltonianDerivation
        (KaehlerDifferential.D k A x)) a
    rw [Derivation.liftKaehlerDifferential_comp_D, Derivation.liftKaehlerDifferential_comp_D]; rfl
  symplectic a b := by
    have key : LinearMap.BilinMap.baseChange H (-M.poisson.bracket) =
        -LinearMap.BilinMap.baseChange H M.poisson.bracket := by
      ext; simp [TensorProduct.tmul_neg]
    rw [key]
    simp only [LinearMap.neg_apply, map_neg, M.symplectic]
  comoment := -M.comoment
  isMoment ξ f := by simp only [LinearMap.neg_apply, map_neg, neg_neg]; exact M.isMoment ξ f
  equivariant ξ η ζ h := by
    simp only [LinearMap.neg_apply, map_neg, neg_neg, M.equivariant ξ η ζ h]
  equivariant_point R _ _ g ξ t h := by
    rw [LinearMap.lTensor_neg, LinearMap.neg_apply, LinearMap.neg_apply, map_neg, map_neg,
      M.equivariant_point R g ξ t h]

end HopfAlgebra

namespace AlgebraicTorus.SplitTorusRep

variable {k X V : Type*} [Field k] [AddCommGroup X] [AddCommGroup V] [Module k V]

/-- The weights of `V`, each `χ ∈ X^*(T)` repeated `dim V_χ` times, in `Sym(X^*(T))`. `V` is
finite-dimensional and `X` a lattice (free of finite rank), the character group of a split torus.
See more: ben-zvi-sakellaridis-venkatesh-relative, Definition 5.1.12.
Catalogue: rt-def-anomaly-vanishing-condition-bdf-22. -/
def weightMultiset [Module.Free ℤ X] [Module.Finite ℤ X] [FiniteDimensional k V]
    (ρ : SplitTorusRep k X V) : Multiset (SymmetricAlgebra ℤ X) :=
  ∑ᶠ χ : X, Module.finrank k (ρ.weightSpace χ) • {SymmetricAlgebra.ι ℤ X χ}

/-- The second Chern class `c₂(V) = e₂(weights) ∈ Sym²(X^*(T)) = H^4(BT, ℤ)`.
See more: ben-zvi-sakellaridis-venkatesh-relative, Definition 5.1.12.
Catalogue: rt-def-anomaly-vanishing-condition-bdf-22. -/
def secondChernClass [Module.Free ℤ X] [Module.Finite ℤ X] [FiniteDimensional k V]
    (ρ : SplitTorusRep k X V) : SymmetricAlgebra ℤ X :=
  ρ.weightMultiset.esymm 2

/-- The anomaly-vanishing condition of [BDF+22], `ρ = V|_{T_sc}` for a split maximal torus
`T_sc ⊆ H_sc`: `c₂(V) ≡ 0 mod 2`, i.e. `c₂(V) ∈ 2 Sym²(X^*(T_sc))`. `V` is finite-dimensional
(an infinite-dimensional `V` would have the junk weight multiset `0`), and `X = X^*(T_sc)` is a
lattice, so `Sym²(X)` is free and `Sym²(X) ⊗ 𝔽₂ = H^4(BT_sc; 𝔽₂)`.
See more: ben-zvi-sakellaridis-venkatesh-relative, Definition 5.1.12.
Catalogue: rt-def-anomaly-vanishing-condition-bdf-22. -/
def IsAnomalyFree [Module.Free ℤ X] [Module.Finite ℤ X] [FiniteDimensional k V]
    (ρ : SplitTorusRep k X V) : Prop :=
  ∃ c, ρ.secondChernClass = 2 * c

end AlgebraicTorus.SplitTorusRep

namespace CategoryTheory.ShriekSheafFormalism

variable {C : Type w₁} [Category.{w₂} C] [CartesianMonoidalCategory C]
  (F : ShriekSheafFormalism.{w₃} C) {Ga : C} [AddMonObj Ga]

/-- The Whittaker period sheaf `P_{UzG,Ψ} = π_!(ev^* L_ψ) ∈ D(Bun_G × Bun_H)`, for
`π : Bun_{HU} → Bun_G × Bun_H` and `ev : Bun_{HU} → G_a`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §10.8, unnumbered.
Catalogue: rt-con-whittaker-period-sheaf-p-uzg. -/
def whittakerPeriodSheaf {BunHU BunG BunH : C} (π : BunHU ⟶ BunG ⊗ BunH) (ev : BunHU ⟶ Ga)
    (L : F.NontrivialCharacterSheaf Ga) : F.D (BunG ⊗ BunH) :=
  (F.pushShriek π).obj ((F.pull ev).obj L.obj)

end CategoryTheory.ShriekSheafFormalism

namespace CategoryTheory

variable {C : Type w₁} [Category.{w₂} C]

/-- A twisted polarization datum over `Bun_G`: a space `Bun_G^X`, the polarization
`π : Bun_G^X → Bun_G` and the twisting `ev : Bun_G^X → G_a`. Its period sheaf is
`TwistedPolarization.periodSheaf`. This is the part of the source's automorphic quantization
`M ↦ P_M` (for `M = T*_Ψ X` polarized) that the library can carry: no Hamiltonian space enters,
since there is no functor `X ↦ Bun_G^X` from `G`-varieties to `C` and no twisted cotangent bundle
`T*_Ψ X` among Hamiltonian spaces.
See more: ben-zvi-sakellaridis-venkatesh-relative, §1.1.4, unnumbered, p. 10.
Catalogue: rt-def-automorphic-quantization. -/
structure TwistedPolarization (BunG Ga : C) where
  /-- The space `Bun_G^X` of the polarization. -/
  BunGX : C
  /-- The polarization `π : Bun_G^X → Bun_G`. -/
  proj : BunGX ⟶ BunG
  /-- The twisting `ev : Bun_G^X → G_a`, along which the character sheaf `L_ψ` is pulled back. -/
  ev : BunGX ⟶ Ga

variable [CartesianMonoidalCategory C] (F : ShriekSheafFormalism.{w₃} C) {Ga : C} [AddMonObj Ga]

/-- The period sheaf `P = π_!(ev^* L_ψ) ∈ D(Bun_G)` of a twisted polarization datum
(unnormalised). It is a function of the datum, not a chosen representative.
See more: ben-zvi-sakellaridis-venkatesh-relative, §1.1.4, unnumbered, p. 10.
Catalogue: rt-def-automorphic-quantization. -/
def TwistedPolarization.periodSheaf {BunG : C} (P : TwistedPolarization BunG Ga)
    (L : F.NontrivialCharacterSheaf Ga) : F.D BunG :=
  (F.pushShriek P.proj).obj ((F.pull P.ev).obj L.obj)

end CategoryTheory
