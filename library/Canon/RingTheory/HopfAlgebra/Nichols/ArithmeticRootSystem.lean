import Canon.LinearAlgebra.RootSystem.GeneralizedCartan
import Mathlib.CategoryTheory.Groupoid.Subgroupoid
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Set.Card
import Mathlib.RingTheory.HopfAlgebra.Basic

open CategoryTheory TensorProduct

namespace HopfAlgebra

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

/-- The product of the braided dual of `(H, R)`: on `a, b ∈ H^*` it is
`h ↦ ∑ a(S(R¹₍₁₎) h₍₁₎ R¹₍₂₎) b(S(R²) h₍₂₎)`, computed as `(a ⊗ b)(∑ (S R¹₍₁₎ ⊗ S R²) Δ(h)
(R¹₍₂₎ ⊗ 1))` in the algebra `H ⊗ H`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Exercise 8.25.7(ii).
Catalogue: qt-def-braided-dual. -/
noncomputable def braidedDualMul (R : H ⊗[k] H) :
    Module.Dual k H →ₗ[k] Module.Dual k H →ₗ[k] Module.Dual k H :=
  let S : H →ₗ[k] H := antipode k
  let U : H ⊗[k] H →ₗ[k] (H ⊗[k] H) ⊗[k] (H ⊗[k] H) :=
    TensorProduct.map (TensorProduct.map S S) LinearMap.id ∘ₗ
      (TensorProduct.tensorTensorTensorComm k H H H H).toLinearMap ∘ₗ
      TensorProduct.map Coalgebra.comul ((TensorProduct.mk k H H).flip 1)
  let B : H ⊗[k] H →ₗ[k] H ⊗[k] H →ₗ[k] Module.End k (H ⊗[k] H) :=
    ((LinearMap.llcomp k (H ⊗[k] H) (H ⊗[k] H) (H ⊗[k] H)).compl₁₂
      (LinearMap.mul k (H ⊗[k] H)).flip (LinearMap.mul k (H ⊗[k] H))).flip
  let Ψ : H →ₗ[k] H ⊗[k] H := TensorProduct.lift B (U R) ∘ₗ Coalgebra.comul
  (TensorProduct.mapBilinear (σ₁₂ := RingHom.id k) (M := H) (N := H) (M₂ := k) (N₂ := k)).compr₂
    (LinearMap.lcomp k k Ψ ∘ₗ LinearMap.llcomp k (H ⊗[k] H) (k ⊗[k] k) k (TensorProduct.lid k k))

end HopfAlgebra

/-- A Cartan scheme: a non-empty set `A` of objects, maps `rᵢ : A → A` for `i ∈ I`, and
generalized Cartan matrices `Cᵃ` (`Matrix.IsGeneralizedCartan`: `cᵃᵢᵢ = 2`, `cᵃᵢⱼ ≤ 0` for `i ≠ j`,
`cᵃᵢⱼ = 0 ↔ cᵃⱼᵢ = 0`) with `rᵢ² = id` and `c^{rᵢ(a)}ᵢⱼ = cᵃᵢⱼ` (Cuntz–Heckenberger).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §8.25.2, p. 260.
Catalogue: qt-def-weyl-groupoid. -/
structure CartanScheme (I A : Type*) where
  /-- The maps `rᵢ : A → A`. -/
  r : I → A → A
  /-- The generalized Cartan matrix `Cᵃ` of the object `a`. -/
  cartan : A → Matrix I I ℤ
  /-- The set of objects is non-empty. -/
  nonempty : Nonempty A
  /-- `rᵢ² = id`. -/
  r_involutive : ∀ i, Function.Involutive (r i)
  /-- Each `Cᵃ` is a generalized Cartan matrix. -/
  cartan_isGeneralizedCartan : ∀ a, (cartan a).IsGeneralizedCartan
  /-- `c^{rᵢ(a)}ᵢⱼ = cᵃᵢⱼ`: row `i` of the Cartan matrix is the same at `a` and `rᵢ(a)`. -/
  cartan_r : ∀ a i j, cartan (r i a) i j = cartan a i j

namespace CartanScheme

variable {I A : Type*} [Fintype I] [DecidableEq I] (C : CartanScheme I A)

/-- The reflection `σᵢᵃ` of `ℤ^I`, `σᵢᵃ(αⱼ) = αⱼ - cᵃᵢⱼ αᵢ`, i.e. `v ↦ v - (∑ₗ cᵃᵢₗ vₗ) αᵢ`; it is
an involution since `cᵃᵢᵢ = 2`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §8.25.2, p. 260.
Catalogue: qt-def-weyl-groupoid. -/
def reflection (i : I) (a : A) : (I → ℤ) ≃ₗ[ℤ] (I → ℤ) :=
  LinearEquiv.ofInvolutive
    (LinearMap.id - (∑ l, C.cartan a i l • LinearMap.proj l).smulRight (Pi.single i 1))
    (fun v => by
      have he : (∑ l, C.cartan a i l • LinearMap.proj l : (I → ℤ) →ₗ[ℤ] ℤ) (Pi.single i 1) = 2 := by
        simp only [LinearMap.coe_sum, LinearMap.coe_smul, LinearMap.coe_proj, zsmul_eq_mul,
          Finset.sum_apply, Pi.mul_apply, Pi.intCast_apply, Int.cast_eq, Function.eval,
          Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte, (C.cartan_isGeneralizedCartan a).diag]
      ext j
      simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply, map_sub,
        map_smul, he, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring)

/-- `σᵢᵃ` applied to `v` is `v - (∑ₗ cᵃᵢₗ vₗ) αᵢ`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §8.25.2, p. 260.
Catalogue: qt-def-weyl-groupoid. -/
@[simp]
theorem reflection_apply (i : I) (a : A) (v : I → ℤ) :
    C.reflection i a v =
      (LinearMap.id - (∑ l, C.cartan a i l • LinearMap.proj l).smulRight (Pi.single i 1) :
        (I → ℤ) →ₗ[ℤ] (I → ℤ)) v :=
  rfl

/-- The groupoid with objects `A` and, between any two objects, all `ℤ`-linear automorphisms of
`ℤ^I` as arrows; the Weyl groupoid is a subgroupoid of it.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §8.25.2, p. 260.
Catalogue: qt-def-weyl-groupoid. -/
def AutGroupoid (I A : Type*) : Type _ := A

/-- Arrows of `AutGroupoid I A` compose as automorphisms of `ℤ^I`, first the left factor.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §8.25.2, p. 260.
Catalogue: qt-def-weyl-groupoid. -/
instance instGroupoid (I A : Type*) : Groupoid (AutGroupoid I A) where
  Hom _ _ := (I → ℤ) ≃ₗ[ℤ] (I → ℤ)
  id _ := LinearEquiv.refl ℤ (I → ℤ)
  comp f g := f.trans g
  inv f := f.symm
  id_comp f := LinearEquiv.refl_trans f
  comp_id f := LinearEquiv.trans_refl f
  assoc _ _ _ := rfl
  inv_comp f := LinearEquiv.symm_trans_self f
  comp_inv f := LinearEquiv.self_trans_symm f

/-- The Weyl groupoid of a Cartan scheme: the subgroupoid of `AutGroupoid I A` generated by the
reflections `σᵢᵃ : a → rᵢ(a)` and the identities of all objects. For non-empty `I` the identities
are already generated (`σᵢ^{rᵢ(a)} σᵢᵃ = id`); adding them makes every object of `A` an object of
the groupoid in rank zero too, where it is discrete.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §8.25.2, p. 260.
Catalogue: qt-def-weyl-groupoid. -/
def weylGroupoid : Subgroupoid (AutGroupoid I A) :=
  Subgroupoid.generated (fun (a b : A) => {f | ∃ i, C.r i a = b ∧ f = C.reflection i a}) ⊔
    Subgroupoid.discrete

end CartanScheme

namespace Matrix

variable {I k : Type*} [Fintype I] [Field k]

/-- The bicharacter of `ℤ^I` with `χ(αⱼ, αₗ) = qⱼₗ`: `χ(v, w) = ∏ⱼ ∏ₗ qⱼₗ ^ (vⱼ wₗ)`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §8.25.2, p. 260.
Catalogue: qt-def-arithmetic-root-system. -/
def bicharacter (q : Matrix I I kˣ) (v w : I → ℤ) : kˣ :=
  ∏ j, ∏ l, q j l ^ (v j * w l)

/-- Heckenberger's condition `(m + 1)_{qᵢᵢ} (qᵢᵢ^m qᵢⱼ qⱼᵢ - 1) = 0`; the Cartan entry `cᵢⱼ` of `q`
is `-m` for the least such `m`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §8.25.2, p. 260.
Catalogue: qt-def-arithmetic-root-system. -/
def IsCartanRoot (q : Matrix I I kˣ) (i j : I) (m : ℕ) : Prop :=
  (∑ l ∈ Finset.range (m + 1), (q i i : k) ^ l) * (((q i i ^ m * q i j * q j i : kˣ) : k) - 1) = 0

end Matrix

/-- An arithmetic root system: a Cartan scheme whose objects `a` carry diagonal braiding matrices
`χᵃ` and finite root sets `Rᵃ ⊆ ℤ^I \ {0}` with `Rᵃ = R₊ᵃ ∪ -R₊ᵃ`, `Rᵃ ∩ ℤαᵢ = {±αᵢ}`,
`σᵢᵃ(Rᵃ) = R^{rᵢ(a)}`, `(rᵢrⱼ)^{mᵃᵢⱼ}(a) = a` for `mᵃᵢⱼ = |Rᵃ ∩ (ℕαᵢ + ℕαⱼ)|`,
`cᵃᵢⱼ = -min {m | (m + 1)_{qᵢᵢ}(qᵢᵢ^m qᵢⱼ qⱼᵢ - 1) = 0}` and
`χ^{rᵢ(a)}(αⱼ, αₗ) = χᵃ(σᵢᵃ αⱼ, σᵢᵃ αₗ)`. Affine root systems, which are infinite, are not of this
kind.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §8.25.2, p. 260.
Catalogue: qt-def-arithmetic-root-system. -/
structure ArithmeticRootSystem (k : Type*) [Field k] (I A : Type*) [Fintype I] [DecidableEq I]
    extends CartanScheme I A where
  /-- The braiding matrix `χᵃ` of the object `a`. -/
  bichar : A → Matrix I I kˣ
  /-- The root set `Rᵃ`. -/
  roots : A → Set (I → ℤ)
  /-- There are finitely many roots. -/
  finite_roots : ∀ a, (roots a).Finite
  /-- `0 ∉ Rᵃ`: roots are nonzero. -/
  zero_notMem : ∀ a, (0 : I → ℤ) ∉ roots a
  /-- R1, first half: every root is positive or negative, `Rᵃ ⊆ R₊ᵃ ∪ -R₊ᵃ`. -/
  nonneg_or_nonpos : ∀ a, ∀ α ∈ roots a, 0 ≤ α ∨ α ≤ 0
  /-- R1, second half: `Rᵃ = -Rᵃ`. -/
  neg_mem : ∀ a, ∀ α ∈ roots a, -α ∈ roots a
  /-- R2: `Rᵃ ∩ ℤαᵢ = {αᵢ, -αᵢ}`. -/
  smul_single_mem_iff : ∀ a i (n : ℤ), n • Pi.single i 1 ∈ roots a ↔ n = 1 ∨ n = -1
  /-- R3: `σᵢᵃ(Rᵃ) = R^{rᵢ(a)}`. -/
  image_reflection : ∀ a i, toCartanScheme.reflection i a '' roots a = roots (r i a)
  /-- R4: `(rᵢrⱼ)^{mᵃᵢⱼ}(a) = a` for `i ≠ j`, `mᵃᵢⱼ = |Rᵃ ∩ (ℕαᵢ + ℕαⱼ)|`. -/
  iterate_r_r : ∀ a i j, i ≠ j → (r i ∘ r j)^[(roots a ∩
    {α | ∃ m n : ℕ, α = (m : ℤ) • Pi.single i 1 + (n : ℤ) • Pi.single j 1}).ncard] a = a
  /-- Heckenberger's Cartan entry, existence: `m = -cᵃᵢⱼ` satisfies his condition for `χᵃ`. -/
  cartan_isCartanRoot : ∀ a i j, i ≠ j → (bichar a).IsCartanRoot i j (cartan a i j).natAbs
  /-- Heckenberger's Cartan entry, minimality: no `m < -cᵃᵢⱼ` satisfies his condition for `χᵃ`. -/
  cartan_minimal : ∀ a i j, i ≠ j → ∀ m < (cartan a i j).natAbs,
    ¬ (bichar a).IsCartanRoot i j m
  /-- Heckenberger's reflection of braidings: `χ^{rᵢ(a)}(αⱼ, αₗ) = χᵃ(σᵢᵃ αⱼ, σᵢᵃ αₗ)`. -/
  bichar_r : ∀ a i j l, bichar (r i a) j l = (bichar a).bicharacter
    (toCartanScheme.reflection i a (Pi.single j 1)) (toCartanScheme.reflection i a (Pi.single l 1))
