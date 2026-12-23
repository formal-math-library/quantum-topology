import Canon.PrTensor.RelativeProduct
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Whiskering
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.Bialgebra.TensorProduct
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

universe u

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction

namespace CategoryTheory

variable (k : Type u) [Field k] (𝒱 : Type (u + 1)) [Category.{u} 𝒱] [MonoidalCategory 𝒱]
  (M : Type (u + 1)) [Category.{u} M] [Preadditive M] [Linear k M] [MonoidalRightAction 𝒱 M]
  (N : Type (u + 1)) [Category.{u} N] [Preadditive N] [Linear k N] [MonoidalLeftAction 𝒱 N]

/-- The relative tensor product `M ⊗_𝒱 N` of a right and a left module category: a locally
presentable `k`-linear category with a `𝒱`-balanced functor `(m, n) ↦ m ⊠ n`, universal among the
balanced functors that preserve colimits and are `k`-linear in each variable. So sums and quotients
of objects `m ⊠ n` are objects of `M ⊗_𝒱 N` too. This is the relative Deligne–Kelly tensor product.
The categories are ordinary linear categories; the differential graded categories of the source are
left out.
See more: Ben-Zvi–Sakellaridis–Venkatesh, *Relative Langlands duality*, §17.5, unnumbered.
Catalogue: rt-con-quantized-symplectic-induction. -/
abbrev RelativeTensorProduct : Type (u + 2) := PrTensor.RelativeDeligneKellyProduct k 𝒱 M N

end CategoryTheory

namespace GeometricLanglands

open TensorCat.BimoduleCategory

variable (k : Type u) [Field k] (𝒱 𝒲 : Type (u + 1)) [Category.{u} 𝒱] [MonoidalCategory 𝒱]
  [Category.{u} 𝒲] [MonoidalCategory 𝒲] (B : Type (u + 1)) [Category.{u} B] [Preadditive B]
  [Linear k B] [MonoidalRightAction 𝒱 B] [MonoidalLeftAction 𝒲 B]
  [TensorCat.BimoduleCategory 𝒲 𝒱 B]
  (S : Type (u + 1)) [Category.{u} S] [Preadditive S] [Linear k S] [MonoidalLeftAction 𝒱 S]

/-- Quantized symplectic induction `ind^Ǧ_Ȟ S := H_{Ǧ←Ȟ} ⊗_{H_Ȟ} S` of a module category `S` over
`𝒱 = H_Ȟ` along the `H_Ǧ`–`H_Ȟ` bimodule category `B = H_{Ǧ←Ȟ}`: the relative tensor product `R`
with the left action of `𝒲 = H_Ǧ` that it inherits from `B`. The isomorphisms
`w ⊙ (b ⊠ s) ≅ (w ⊙ b) ⊠ s` are natural in `(w, b, s)` and compatible with the associator and unitor
of `𝒲` and, through the middle associator of `B`, with the balancing. The factorization structures
of the source are left out.
See more: Ben-Zvi–Sakellaridis–Venkatesh, *Relative Langlands duality*, §17.5, unnumbered.
Catalogue: rt-con-quantized-symplectic-induction. -/
structure QuantizedSymplecticInduction (R : RelativeTensorProduct k 𝒱 B S) where
  /-- The residual action of `H_Ǧ` on `H_{Ǧ←Ȟ} ⊗_{H_Ȟ} S`. -/
  [action : MonoidalLeftAction 𝒲 R.carrier]
  /-- Every object of `H_Ǧ` acts by a `k`-linear functor that preserves colimits. -/
  isCocontinuousLinear (w : 𝒲) : PrTensor.IsCocontinuousLinear k (actionLeft R.carrier w)
  /-- `⊠` is `H_Ǧ`-linear in the bimodule variable. -/
  actionIso (w : 𝒲) (b : B) (s : S) :
    w ⊙ₗ (R.functor.functor.obj b).obj s ≅ (R.functor.functor.obj (w ⊙ₗ b)).obj s
  /-- `actionIso` is natural in `w`, `b` and `s`. -/
  actionIso_naturality {w w' : 𝒲} {b b' : B} {s s' : S} (f : w ⟶ w') (g : b ⟶ b')
    (h : s ⟶ s') :
    (f ⊙ₗₘ ((R.functor.functor.map g).app s ≫ (R.functor.functor.obj b').map h)) ≫
        (actionIso w' b' s').hom =
      (actionIso w b s).hom ≫ (R.functor.functor.map (f ⊙ₗₘ g)).app s ≫
        (R.functor.functor.obj (w' ⊙ₗ b')).map h
  /-- `actionIso` is compatible with the associativity constraints of the `𝒲`-actions. -/
  actionIso_assoc (w w' : 𝒲) (b : B) (s : S) :
    (αₗ w w' ((R.functor.functor.obj b).obj s)).hom ≫ w ⊴ₗ (actionIso w' b s).hom ≫
        (actionIso w (w' ⊙ₗ b) s).hom =
      (actionIso (w ⊗ w') b s).hom ≫ (R.functor.functor.map (αₗ w w' b).hom).app s
  /-- `actionIso` is compatible with the unit constraints of the `𝒲`-actions. -/
  actionIso_unit (b : B) (s : S) :
    (actionIso (𝟙_ 𝒲) b s).hom ≫ (R.functor.functor.map (λₗ b).hom).app s =
      (λₗ ((R.functor.functor.obj b).obj s)).hom
  /-- `actionIso` is compatible with the balancing `(b ⊙ v) ⊠ s ≅ b ⊠ (v ⊙ s)`. -/
  actionIso_balance (w : 𝒲) (b : B) (v : 𝒱) (s : S) :
    w ⊴ₗ (R.functor.balancing b v s).hom ≫ (actionIso w b (v ⊙ₗ s)).hom =
      (actionIso w (b ⊙ᵣ v) s).hom ≫ (R.functor.functor.map (middleAssocIso w b v).inv).app s ≫
        (R.functor.balancing (w ⊙ₗ b) v s).hom

/-- A homomorphism `Ȟ × SL₂ → Ǧ` with even `SL₂`: `-1 ∈ SL₂` acts trivially on `𝔤̌` through
`Ad`, i.e. `SL₂` acts on `𝔤̌` with even weights. The groups are abstract (`k`-points) and `Ad`
stands for the adjoint representation; the weight criterion needs algebraic representations.
See more: Ben-Zvi–Sakellaridis–Venkatesh, *Relative Langlands duality*, Definition 17.5.2.
Catalogue: rt-def-functor-arthur-induction. -/
structure EvenArthurSL2 (H : Type*) {k G 𝔤 : Type*} [CommRing k] [Group H] [Group G]
    [AddCommGroup 𝔤] [Module k 𝔤] (Ad : Representation k G 𝔤) where
  /-- The homomorphism `Ȟ × SL₂ → Ǧ`. -/
  toMonoidHom : H × Matrix.SpecialLinearGroup (Fin 2) k →* G
  /-- `-1 ∈ SL₂` acts trivially on `𝔤̌`. -/
  even : Ad (toMonoidHom (1, -1)) = 1

/-- `q-Hitch_{λ^I} : QCoh(Op^glob) → D-mod(Bun_G)`: a functor with
`(u_{λ^I})^* ⋙ q-Hitch ≅ L^{Op,λ^I}_G ⋙ Loc_{G,X^I}`.
See more: Gaitsgory, *Outline of the proof of GLC for GL(2)*, Theorem 10.3.4(a)-(b), footnote 20.
Catalogue: rt-con-quantized-hitchin-map-functor-q-hitch-i. -/
structure QuantizedHitchinMap {OpLoc OpGlob KL DBun : Type*} [Category OpLoc] [Category OpGlob]
    [Category KL] [Category DBun] (uStar : OpLoc ⥤ OpGlob) (L : OpLoc ⥤ KL) (Loc : KL ⥤ DBun) where
  /-- The functor `q-Hitch_{λ^I}`. -/
  toFunctor : OpGlob ⥤ DBun
  /-- `q-Hitch ∘ u^* ≅ Loc ∘ L^{Op}`. -/
  factorization : uStar ⋙ toFunctor ≅ L ⋙ Loc

/-- The convolution `IC_{µ₁} ⋆ ⋯ ⋆ IC_{µₙ}` of IC sheaves (the unit for `n = 0`).
See more: Zhu, *An introduction to affine Grassmannians and geometric Satake*, p. 59, prose.
Catalogue: rt-not-multiplicity-spaces-v. -/
def convolutionProduct {Λ P : Type*} [Category P] [MonoidalCategory P] (IC : Λ → P)
    (μs : List Λ) : P := (μs.map IC).foldr (· ⊗ ·) (𝟙_ P)

/-- The multiplicity space `V_{µ•}^λ := Hom(IC_λ, IC_{µ₁} ⋆ ⋯ ⋆ IC_{µₙ})`; `|µ•|` is `µ•.sum`.
See more: Zhu, *An introduction to affine Grassmannians and geometric Satake*, p. 59, prose.
Catalogue: rt-not-multiplicity-spaces-v. -/
def multiplicitySpace {Λ P : Type*} [Category P] [MonoidalCategory P] (IC : Λ → P)
    (μs : List Λ) (ν : Λ) : Type _ := IC ν ⟶ convolutionProduct IC μs

end GeometricLanglands

/-- The projection `c : Conn(F_G) → (𝔤/𝔟)_F ⊗ ω_X`, `c(∇) = ∇ - ∇₀ mod 𝔟_F ⊗ ω_X` for any
`∇₀ ∈ Conn(F_B)`: for the affine subspace `Q = Conn(F_B)` of the affine space `P = Conn(F_G)`
over `V = Γ(𝔤_F ⊗ ω_X)`, with `Q.direction = Γ(𝔟_F ⊗ ω_X)`.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke
eigensheaves*, §3.1.2, unnumbered.
Catalogue: rt-con-projection-c-conn-f-x. -/
noncomputable def AffineSubspace.quotientProj {k V P : Type*} [Ring k] [AddCommGroup V] [Module k V]
    [AddTorsor V P] (Q : AffineSubspace k P) [Nonempty Q] (p : P) : V ⧸ Q.direction :=
  Submodule.Quotient.mk (p -ᵥ ((Classical.arbitrary Q : Q) : P))

namespace HopfAlgebra
open scoped TensorProduct

variable {R O₁ O₂ : Type u} [CommRing R] [CommRing O₁] [CommRing O₂] [HopfAlgebra R O₁]
  [HopfAlgebra R O₂]

variable (O₁ O₂) in
/-- The `A`-points of the Hom-scheme: homomorphisms `θ : G₁,A → G₂,A` of `Gᵢ = Spec Oᵢ` (Hopf maps
`A ⊗ O₂ → A ⊗ O₁`) with `θ^*(W₂,A) ⊆ W₁,A`, `Wᵢ,A` the `A`-span of the lattice `Wᵢ ⊆ Oᵢ`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, *Relative Langlands duality*, §E.4, Prop. E.4.1, p. 452.
Catalogue: rt-con-scheme-representing-homomorphisms-group-schemes-compatible-f. -/
def compatibleHoms (W₁ : Submodule R O₁) (W₂ : Submodule R O₂) (A : Type u) [CommRing A]
    [Algebra R A] : Set ((A ⊗[R] O₂) →ₐc[A] (A ⊗[R] O₁)) :=
  {θ | ∀ w ∈ W₂, θ (1 ⊗ₜ w) ∈ Submodule.span A ((fun x : O₁ => (1 : A) ⊗ₜ[R] x) '' W₁)}

open AlgebraicGeometry in
/-- The `R`-scheme `Y` representing `A ↦ compatibleHoms W₁ W₂ A`: bijections `Y(A) ≃` compatible
homomorphisms, natural in `A` (base change along `f : A → B`, tested on `1 ⊗ O₂`).
See more: Ben-Zvi–Sakellaridis–Venkatesh, *Relative Langlands duality*, §E.4, Prop. E.4.1, p. 452.
Catalogue: rt-con-scheme-representing-homomorphisms-group-schemes-compatible-f. -/
structure CompatibleHomScheme (W₁ : Submodule R O₁) (W₂ : Submodule R O₂) where
  /-- The `R`-scheme `Y`. -/
  scheme : Over (Spec (.of R))
  /-- `Y(A) ≃ {θ : G₁,A → G₂,A | θ^*(W₂,A) ⊆ W₁,A}`. -/
  equiv (A : Type u) [CommRing A] [Algebra R A] : (Over.mk (Spec.map (CommRingCat.ofHom
    (algebraMap R A))) ⟶ scheme) ≃ compatibleHoms O₁ O₂ W₁ W₂ A
  /-- Naturality of `equiv`: `y' = y ∘ Spec f` has the base-changed homomorphism. -/
  natural {A B : Type u} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] (f : A →ₐ[R] B)
    (y : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶ scheme)
    (y' : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R B))) ⟶ scheme)
    (h : y'.left = Spec.map (CommRingCat.ofHom f.toRingHom) ≫ y.left) (w : O₂) :
    (equiv B y').1 (1 ⊗ₜ w) = Algebra.TensorProduct.map f (AlgHom.id R O₁) ((equiv A y).1 (1 ⊗ₜ w))

end HopfAlgebra

namespace BialgHom

variable {k O₁ O₂ : Type*} [Field k] [CommRing O₁] [CommRing O₂] [HopfAlgebra k O₁]
  [HopfAlgebra k O₂]

/-- The coordinate ring `O₁ ⊗_{O₂} k` of the kernel of `φ : G₁ → G₂` (comorphism `φ`).
See more: Gaitsgory et al., *Proof of the geometric Langlands conjecture V*, §2.4.1.
Catalogue: rt-def-type-type-b-homomorphisms. -/
abbrev KernelRing (φ : O₂ →ₐc[k] O₁) : Type _ :=
  O₁ ⧸ Ideal.map φ (RingHom.ker (Bialgebra.counitAlgHom k O₂))

/-- `φ : G₁ → G₂` is of type A: injective (a closed embedding; the comorphism is surjective).
See more: Gaitsgory et al., *Proof of the geometric Langlands conjecture V*, §2.4.1.
Catalogue: rt-def-type-type-b-homomorphisms. -/
def IsTypeA (φ : O₂ →ₐc[k] O₁) : Prop := Function.Surjective φ

/-- `φ : G₁ → G₂` is of type B: surjective (comorphism injective) with connected kernel (the
kernel's coordinate ring has no idempotents but `0` and `1`).
See more: Gaitsgory et al., *Proof of the geometric Langlands conjecture V*, §2.4.1.
Catalogue: rt-def-type-type-b-homomorphisms. -/
def IsTypeB (φ : O₂ →ₐc[k] O₁) : Prop :=
  Function.Injective φ ∧ ∀ e : KernelRing φ, IsIdempotentElem e → e = 0 ∨ e = 1

end BialgHom
