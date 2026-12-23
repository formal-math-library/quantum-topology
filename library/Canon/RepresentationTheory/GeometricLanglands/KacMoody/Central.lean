import Canon.Algebra.Lie.Loop.Basic
import Mathlib.Algebra.Lie.BaseChange
import Mathlib.Algebra.Lie.Extension
import Mathlib.Algebra.Lie.TraceForm
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.Algebra.RingQuot
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.LaurentSeries

universe u v w

open scoped TensorProduct

namespace LaurentSeries

variable (k : Type u) [Field k]

/-- The Euler operator `E = t d/dt` on `k((t))`, `E(Σ aₙ tⁿ) = Σ n aₙ tⁿ`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
2.5.1, unnumbered.
See more: Raskin, W-algebras and Whittaker categories, §1.29, unnumbered.
Catalogue: rt-con-kac-moody-extension. -/
noncomputable def eulerOperator : LaurentSeries k →ₗ[k] LaurentSeries k where
  toFun f := ⟨fun n ↦ (n : k) * f.coeff n, f.isPWO_support.mono
    (Function.support_mul_subset_right _ _)⟩
  map_add' f h := by ext n; simp only [HahnSeries.coeff_add', Pi.add_apply, mul_add]
  map_smul' r f := by
    ext n; simp only [HahnSeries.coeff_smul, smul_eq_mul, mul_left_comm, RingHom.id_apply]

/-- The Euler derivation `E = t d/dt` of `k((t))`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
2.5.1, unnumbered.
See more: Raskin, W-algebras and Whittaker categories, §1.29, unnumbered.
Catalogue: rt-con-kac-moody-extension. -/
noncomputable def eulerDerivation : Derivation k (LaurentSeries k) (LaurentSeries k) :=
  Derivation.mk' (eulerOperator k) fun a b ↦ by
    have hs (f : LaurentSeries k) : (eulerOperator k f).support ⊆ f.support :=
      Function.support_mul_subset_right _ _
    ext n
    change _ = (a * eulerOperator k b + b * eulerOperator k a).coeff n
    rw [HahnSeries.coeff_add,
      HahnSeries.coeff_mul_right' b.isPWO_support (hs b), mul_comm b,
      HahnSeries.coeff_mul_left' a.isPWO_support (hs a)]
    change (n : k) * (a * b).coeff n = _
    rw [HahnSeries.coeff_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    rw [← (Finset.mem_antidiagonal.mp hij).2.2]
    change _ = a.coeff ij.1 * ((ij.2 : k) * b.coeff ij.2) + (ij.1 : k) * a.coeff ij.1 * b.coeff ij.2
    push_cast
    ring

/-- The pairing `(f, h) ↦ Res(f h dt/t) = coeff₀(f h)` on `k((t))`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
2.5.1, unnumbered.
See more: Raskin, W-algebras and Whittaker categories, §1.29, unnumbered.
Catalogue: rt-con-kac-moody-extension. -/
noncomputable def constantPairing : LinearMap.BilinForm k (LaurentSeries k) :=
  (LinearMap.mul k (LaurentSeries k)).compr₂ (HahnSeries.coeff.linearMap 0)

/-- The residue pairing `(f, h) ↦ Res(h df) = coeff₀(E f · h)` on `k((t))`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
2.5.1, unnumbered.
See more: Raskin, W-algebras and Whittaker categories, §1.29, unnumbered.
Catalogue: rt-con-kac-moody-extension. -/
noncomputable def residuePairing : LinearMap.BilinForm k (LaurentSeries k) :=
  constantPairing k ∘ₗ (eulerDerivation k).toLinearMap

end LaurentSeries

namespace LieAlgebra

open LieModule.Cohomology LaurentSeries

variable (k : Type u) [Field k] (g : Type v) [LieRing g] [LieAlgebra k g]

section Cocycle

variable [CharZero k]

/-- The 2-cocycle `(u, v) ↦ Res Φ(du, v)` on `𝔤((t)) = k((t)) ⊗ 𝔤`, `Φ` symmetric and invariant:
`(f ⊗ x, h ⊗ y) ↦ Res(h df) Φ(x, y)`, with trivial coefficients `k`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
2.5.1, unnumbered.
See more: Raskin, W-algebras and Whittaker categories, §1.29, unnumbered.
Catalogue: rt-con-kac-moody-extension. -/
noncomputable def kacMoodyCocycle (Φ : LinearMap.BilinForm k g) (hΦ : Φ.lieInvariant g)
    (hΦs : Φ.IsSymm) :
    twoCocycle k (formalLoopAlgebra k g) (TrivialLieModule k (formalLoopAlgebra k g) k) where
  val := ⟨((residuePairing k).tmul Φ).compr₂
    (TrivialLieModule.equiv k (LaurentSeries k ⊗[k] g) k).symm.toLinearMap, by
    have hE (f : LaurentSeries k) : (eulerDerivation k f).coeff 0 = 0 := by
      change ((0 : ℤ) : k) * _ = 0; simp only [Int.cast_zero, zero_mul]
    have hB : (residuePairing k).tmul Φ = -((residuePairing k).tmul Φ).flip :=
      TensorProduct.ext' fun f x ↦ TensorProduct.ext' fun h y ↦ by
        have hr : residuePairing k f h = -residuePairing k h f := by
          rw [eq_neg_iff_add_eq_zero, ← hE (f * h), Derivation.leibniz]
          simp only [residuePairing, constantPairing, LinearMap.coe_comp, Derivation.coeFn_coe,
            Function.comp_apply, LinearMap.compr₂_apply, LinearMap.mul_apply_apply, mul_comm,
            HahnSeries.coeff.linearMap_apply, ZeroHom.toFun_eq_coe, AddMonoidHom.toZeroHom_coe,
            HahnSeries.coeff.addMonoidHom_apply, add_comm, smul_eq_mul, HahnSeries.coeff_add]
        simp only [LinearMap.BilinForm.tensorDistrib_tmul, hr, smul_eq_mul, mul_neg,
          LinearMap.neg_apply, LinearMap.flip_apply, ← hΦs.eq x y]
    refine LieModule.Cohomology.mem_twoCochain_iff.mpr fun u ↦ ?_
    have h2 := congr($hB u u)
    simp only [LinearMap.neg_apply, LinearMap.flip_apply] at h2
    have h3 : (2 : k) * (residuePairing k).tmul Φ u u = 0 := by linear_combination h2
    simp only [LinearMap.compr₂_apply, (mul_eq_zero.mp h3).resolve_left two_ne_zero, map_zero]⟩
  property := by
    refine (mem_twoCocycle_iff_of_trivial k _ _ _).mpr fun x y z ↦ ?_
    let e := (TrivialLieModule.equiv k (LaurentSeries k ⊗[k] g) k).symm
    let B := (residuePairing k).tmul Φ
    show e (B x ⁅y, z⁆) = e (B ⁅x, y⁆ z) + e (B y ⁅x, z⁆)
    rw [← map_add]
    congr 1
    induction x using TensorProduct.induction_on with
    | zero =>
      rw [show ⁅(0 : LaurentSeries k ⊗[k] g), y⁆ = 0 from zero_lie y,
        show ⁅(0 : LaurentSeries k ⊗[k] g), z⁆ = 0 from zero_lie z]
      simp only [map_zero, LinearMap.zero_apply, add_zero]
    | add x x' hx hx' =>
      rw [show ⁅x + x', y⁆ = ⁅x, y⁆ + ⁅x', y⁆ from add_lie x x' y,
        show ⁅x + x', z⁆ = ⁅x, z⁆ + ⁅x', z⁆ from add_lie x x' z]
      simp only [map_add, LinearMap.add_apply, hx, hx']; abel
    | tmul f a =>
      induction y using TensorProduct.induction_on with
      | zero =>
        rw [show ⁅(0 : LaurentSeries k ⊗[k] g), z⁆ = 0 from zero_lie z,
          lie_zero (f ⊗ₜ[k] a : LaurentSeries k ⊗[k] g)]
        simp only [map_zero, LinearMap.zero_apply, add_zero]
      | add y y' hy hy' =>
        rw [show ⁅y + y', z⁆ = ⁅y, z⁆ + ⁅y', z⁆ from add_lie y y' z,
          lie_add (f ⊗ₜ[k] a : LaurentSeries k ⊗[k] g) y y']
        simp only [map_add, LinearMap.add_apply, hy, hy']; abel
      | tmul g' b =>
        induction z using TensorProduct.induction_on with
        | zero =>
          rw [lie_zero (g' ⊗ₜ[k] b : LaurentSeries k ⊗[k] g),
            lie_zero (f ⊗ₜ[k] a : LaurentSeries k ⊗[k] g)]
          simp only [map_zero, ExtendScalars.bracket_tmul, add_zero]
        | add z z' hz hz' =>
          rw [lie_add (g' ⊗ₜ[k] b : LaurentSeries k ⊗[k] g) z z',
            lie_add (f ⊗ₜ[k] a : LaurentSeries k ⊗[k] g) z z']
          simp only [map_add, hz, hz']; abel
        | tmul h c =>
          have key : eulerDerivation k f * (g' * h) =
              eulerDerivation k (f * g') * h - eulerDerivation k g' * (f * h) := by
            rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
          have h₁ : Φ a ⁅b, c⁆ = Φ ⁅a, b⁆ c := by
            rw [← lie_skew a b, map_neg, LinearMap.neg_apply, hΦ, neg_neg]
          simp only [B, ExtendScalars.bracket_tmul, LinearMap.BilinForm.tensorDistrib_tmul,
            residuePairing, constantPairing, LinearMap.comp_apply, LinearMap.compr₂_apply,
            LinearMap.mul_apply', HahnSeries.coeff.linearMap_apply, Derivation.coeFn_coe,
            key, h₁, hΦ a b c, smul_eq_mul]
          change -Φ b ⁅a, c⁆ *
              (eulerDerivation k (f * g') * h - eulerDerivation k g' * (f * h)).coeff 0 =
            -Φ b ⁅a, c⁆ * (eulerDerivation k (f * g') * h).coeff 0 +
              Φ b ⁅a, c⁆ * (eulerDerivation k g' * (f * h)).coeff 0
          rw [HahnSeries.coeff_sub]
          ring

end Cocycle

/-- The form `c(x, y) = -½ Tr(ad x ad y)` on a finite-dimensional Lie algebra (minus half the
Killing form), over a field of characteristic zero. It is meant as the critical form of
`rt-def-critical-level`; no other declaration of that form exists in this library, so no
agreement is proved.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
2.5.1, unnumbered.
See more: Raskin, W-algebras and Whittaker categories, §1.29, unnumbered.
Catalogue: rt-con-kac-moody-extension. -/
noncomputable def kacMoodyForm [CharZero k] [FiniteDimensional k g] : LinearMap.BilinForm k g :=
  -(2 : k)⁻¹ • killingForm k g

variable [CharZero k]

/-- The Kac–Moody central extension `𝔤̂ ⊗ K_x = (𝔤 ⊗ K_x) ⊕ k·1` of `𝔤((t))` by `k`, with bracket
`[u + λ, v + μ] = [u, v] + Res c(du, v)·1`, `c = -½ Tr(ad · ad)`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
2.5.1, unnumbered.
See more: Raskin, W-algebras and Whittaker categories, §1.29, unnumbered.
Catalogue: rt-con-kac-moody-extension. -/
abbrev KacMoodyExtension [FiniteDimensional k g] : Type (max u v) :=
  ofTwoCocycle (kacMoodyCocycle k g (kacMoodyForm k g)
    (fun x y z ↦ by
      simp only [kacMoodyForm, LinearMap.smul_apply, neg_smul, LinearMap.neg_apply,
        LieModule.traceForm_lieInvariant k g g x y z, smul_eq_mul, mul_neg, neg_neg])
    ⟨fun x y ↦ by
      simp only [kacMoodyForm, LinearMap.smul_apply, neg_smul, LinearMap.neg_apply,
        LieModule.traceForm_comm k g g x y, smul_eq_mul]⟩)

/-- The central element `1 = (0, 1)` of the Kac–Moody extension.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
2.5.1, unnumbered.
See more: Raskin, W-algebras and Whittaker categories, §1.29, unnumbered.
Catalogue: rt-con-kac-moody-extension. -/
noncomputable def KacMoodyExtension.one [FiniteDimensional k g] :
    center k (KacMoodyExtension k g) :=
  ⟨ofProd _ (0, (TrivialLieModule.equiv k _ k).symm 1), (LieModule.mem_maxTrivSubmodule ..).mpr
    fun x ↦ by
      simp only [bracket_ofTwoCocycle, Equiv.symm_apply_apply, lie_zero, twoCochain_val_apply,
        map_zero, trivial_lie_zero, add_zero, sub_self]; rfl⟩

/-- An interface standing where the source has the one group `G(K_x)`: a group `Γ` acting
`k((t))`-linearly on `𝔤((t))` by Lie automorphisms `Ad γ` preserving the Killing form, with a map
`θ = mc` into `𝔤((t))` subject to `θ(γδ) = Ad δ⁻¹ θ(γ) + θ(δ)` and
`E(Ad γ u) = Ad γ (Eu + [θ(γ), u])`.

Where this differs from the source. Beilinson–Drinfeld 2.5.1 (pp. 23–24) have no such structure.
In formula (19) they describe how `G(K_x)` acts on the Kac–Moody extension `𝔤̂ ⊗ K_x`. That is
ONE action of ONE group, given by conjugation and by `g⁻¹dg` (the source works over `ℂ`; here
`k` is any field of characteristic zero). This library cannot yet name that action: it has no
adjoint action of a group scheme on its Lie algebra, so `G(K_x)` acting on `𝔤 ⊗ K_x` is not a
declaration, and this structure is an input standing for it. It is WIDER than the source: `Γ` is
any group and nothing ties it to a group over `k((t))`; the fields do NOT ask that `Ad γ` be the
conjugation `u ↦ γuγ⁻¹`, nor that `θ(γ)` be `γ⁻¹ E γ` (`γ⁻¹dγ = θ(γ) dt/t`): those two formulas
describe the intended term only, which the user of the structure supplies. In particular every
group `Γ` has the trivial term `Ad ≡ id`, `θ ≡ 0` (the four laws then read `u = u`,
`B(u, v) = B(u, v)`, `0 = 0 + 0`, `Eu = Eu + [0, u]`). So a statement about a term of this
structure is a statement about every such pair `(Ad, θ)`, not about the source's action of
`G(K_x)`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
2.5.1, unnumbered.
Catalogue: rt-con-kac-moody-extension. -/
structure LoopGroupAction (Γ : Type w) [Group Γ] where
  /-- The action standing for the adjoint action `u ↦ γ u γ⁻¹` (that it is a conjugation is not
  asked). -/
  Ad : Γ →* formalLoopAlgebra k g ≃ₗ[LaurentSeries k] formalLoopAlgebra k g
  /-- `Ad γ` is a Lie algebra automorphism. -/
  map_lie (γ : Γ) (u v : formalLoopAlgebra k g) : Ad γ ⁅u, v⁆ = ⁅Ad γ u, Ad γ v⁆
  /-- `Ad γ` preserves the `k((t))`-bilinear Killing form. -/
  killingForm_Ad (γ : Γ) (u v : formalLoopAlgebra k g) :
    (killingForm k g).baseChange (LaurentSeries k) (Ad γ u) (Ad γ v) =
      (killingForm k g).baseChange (LaurentSeries k) u v
  /-- The map standing for the Maurer–Cartan form `γ ↦ γ⁻¹ t∂ₜγ` (the formula is not asked; only
  the two laws below are). -/
  mc : Γ → formalLoopAlgebra k g
  /-- The Maurer–Cartan cocycle rule `θ(γδ) = Ad δ⁻¹ θ(γ) + θ(δ)`. -/
  mc_mul (γ δ : Γ) : mc (γ * δ) = Ad δ⁻¹ (mc γ) + mc δ
  /-- `E(Ad γ u) = Ad γ (E u + [θ(γ), u])`; for the intended term this is
  `d(γuγ⁻¹) = γ(du + [γ⁻¹dγ, u])γ⁻¹`. -/
  euler_Ad (γ : Γ) (u : formalLoopAlgebra k g) :
    (eulerDerivation k).toLinearMap.rTensor g (Ad γ u) =
      Ad γ ((eulerDerivation k).toLinearMap.rTensor g u + ⁅mc γ, u⁆)

/-- The adjoint action of `γ ∈ G(K_x)` on `𝔤̂ ⊗ K_x`: `1 ↦ 1`, `u ↦ γuγ⁻¹ + Res c(u, γ⁻¹dγ)·1`,
read through a term `A` of the interface `LoopGroupAction`: `γ` is an element of `Γ`, `A.Ad γ u`
stands for `γuγ⁻¹`, and the central component added is the constant term of `c(u, A.mc γ)`, which
stands for `Res c(u, γ⁻¹dγ)` under the convention `γ⁻¹dγ = θ(γ) dt/t`. It is formula (19) of the
source only when `A` is the intended term; for the trivial term it is the identity. A `k`-linear
map only: that it is a Lie algebra automorphism, and that `γ ↦ kacMoodyAd A γ` is an action, are
not shown in this module.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
2.5.1, unnumbered.
Catalogue: rt-con-kac-moody-extension. -/
noncomputable def LoopGroupAction.kacMoodyAd [FiniteDimensional k g] {Γ : Type w} [Group Γ]
    (A : LoopGroupAction k g Γ) (γ : Γ) : KacMoodyExtension k g →ₗ[k] KacMoodyExtension k g where
  toFun x := ofProd _ (A.Ad γ ((ofProd _).symm x).1, ((ofProd _).symm x).2 +
    (TrivialLieModule.equiv k _ k).symm
      ((constantPairing k).tmul (kacMoodyForm k g) ((ofProd _).symm x).1 (A.mc γ)))
  map_add' x y := by
    rw [← of_add]; congr 1
    simp only [of_symm_add, Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply,
      Prod.mk_add_mk, Prod.mk.injEq, true_and]
    abel
  map_smul' r x := by
    rw [← of_smul]; congr 1
    simp only [of_symm_smul, Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply,
      Prod.smul_mk, smul_add, RingHom.id_apply]
    rw [LinearMapClass.map_smul_of_tower]

end LieAlgebra

variable (k : Type u) [Field k] {L : Type v} [LieRing L] [LieAlgebra k L]

/-- The normalized enveloping algebra `U⁰𝔤 = U(𝔤̃)/(1 - 1)` of a central extension `𝔤̃` of `𝔤` by
`k`: the universal enveloping algebra of `𝔤̃` with the central element `1 ∈ k ⊂ 𝔤̃` set equal to
the unit.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
1.2.5, unnumbered.
Catalogue: rt-def-normalized-enveloping-algebra-u-0-g-central-extension. -/
abbrev NormalizedEnvelopingAlgebra (one : LieAlgebra.center k L) : Type _ :=
  RingQuot fun a b : UniversalEnvelopingAlgebra k L ↦
    a = UniversalEnvelopingAlgebra.ι k (one : L) ∧ b = 1

/-- The quotient map `U(𝔤̃) → U⁰𝔤`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
1.2.5, unnumbered.
Catalogue: rt-def-normalized-enveloping-algebra-u-0-g-central-extension. -/
noncomputable def NormalizedEnvelopingAlgebra.mk (one : LieAlgebra.center k L) :
    UniversalEnvelopingAlgebra k L →ₐ[k] NormalizedEnvelopingAlgebra k one :=
  RingQuot.mkAlgHom k _
