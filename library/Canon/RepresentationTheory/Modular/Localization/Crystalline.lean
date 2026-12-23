import Canon.RepresentationTheory.Modular.Alcove
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.Algebra.LieRinehartAlgebra.Defs
import Mathlib.Algebra.RingQuot
import Mathlib.LinearAlgebra.RootSystem.Base
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.TensorProduct.Basic

noncomputable section

open TensorProduct TensorAlgebra

namespace LieRinehartAlgebra

variable (k A L : Type*) [CommRing k] [CommRing A] [Algebra k A] [LieRing L] [LieAlgebra k L]
  [Module A L] [LieRingModule L A]

/-- The relations of `U_A(L)` on `T(A × L)`: `1_A = 1`, `f·g = fg`, `f·x = fx`, `x·f = f·x + x(f)`,
`x·y = y·x + [x, y]`.
See more: Bezrukavnikov–Mirković–Rumynin, Localization of modules for a semisimple Lie algebra in
prime characteristic, §1.2, prose.
Catalogue: rt-def-crystalline-differential-operators. -/
inductive EnvelopingRel : TensorAlgebra k (A × L) → TensorAlgebra k (A × L) → Prop
  /-- The unit of `A` is the unit. -/
  | one : EnvelopingRel (ι k ((1 : A), (0 : L))) 1
  /-- Multiplication of functions. -/
  | mul (a b : A) : EnvelopingRel (ι k (a, 0) * ι k (b, 0))
      (ι k (a * b, 0))
  /-- The `A`-module structure of `L`. -/
  | smul (a : A) (x : L) : EnvelopingRel (ι k (a, 0) * ι k (0, x))
      (ι k (0, a • x))
  /-- The anchor: `x f − f x = x(f)`. -/
  | anchor (x : L) (a : A) : EnvelopingRel (ι k (0, x) * ι k (a, 0))
      (ι k (a, 0) * ι k (0, x) + ι k (⁅x, a⁆, 0))
  /-- The bracket: `x y − y x = [x, y]`. -/
  | lie (x y : L) : EnvelopingRel (ι k (0, x) * ι k (0, y))
      (ι k (0, y) * ι k (0, x) + ι k (0, ⁅x, y⁆))

/-- The enveloping algebra `U_A(L)` of a Lie–Rinehart algebra (Lie algebroid) `L` over `A`.
See more: Bezrukavnikov–Mirković–Rumynin, Localization of modules for a semisimple Lie algebra in
prime characteristic, §1.2, prose.
Catalogue: rt-def-crystalline-differential-operators. -/
abbrev Enveloping : Type _ := RingQuot (EnvelopingRel k A L)

/-- The functions `A → U_A(L)`, a map of `k`-algebras.
See more: Bezrukavnikov–Mirković–Rumynin, Localization of modules for a semisimple Lie algebra in
prime characteristic, §1.2, prose.
Catalogue: rt-def-crystalline-differential-operators. -/
def Enveloping.ofFun : A →ₐ[k] Enveloping k A L :=
  AlgHom.ofLinearMap ((RingQuot.mkAlgHom k (EnvelopingRel k A L)).toLinearMap ∘ₗ
      ι k ∘ₗ LinearMap.inl k A L)
    ((RingQuot.mkAlgHom_rel k EnvelopingRel.one).trans (map_one _))
    fun a b => by
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.inl_apply,
        AlgHom.toLinearMap_apply, ← map_mul]
      exact (RingQuot.mkAlgHom_rel k (EnvelopingRel.mul a b)).symm

/-- The vector fields `L → U_A(L)`, a `k`-linear map.
See more: Bezrukavnikov–Mirković–Rumynin, Localization of modules for a semisimple Lie algebra in
prime characteristic, §1.2, prose.
Catalogue: rt-def-crystalline-differential-operators. -/
def Enveloping.ofLie : L →ₗ[k] Enveloping k A L :=
  (RingQuot.mkAlgHom k (EnvelopingRel k A L)).toLinearMap ∘ₗ ι k ∘ₗ
    LinearMap.inr k A L

variable {k L} {H : Type*} [AddCommGroup H] [Module k H]

/-- The relation `c(h) = λ(h)` on `U_A(L)`, `c : 𝔥 → L` the vertical vector fields.
See more: Bezrukavnikov–Mirković, Representations of semisimple Lie algebras in prime
characteristic and noncommutative Springer resolution, §4.1, unnumbered.
Catalogue: rt-not-twisted-sheaf-crystalline-differential-operators-d-p-partial. -/
def TwistedRel (c : H →ₗ[k] L) (χ : Module.Dual k H) :
    Enveloping k A L → Enveloping k A L → Prop :=
  fun u v => ∃ h, u = Enveloping.ofLie k A L (c h) ∧ v = algebraMap k _ (χ h)

/-- `D^λ = U_A(L) ⊗_{U(𝔥)} k_λ`: `U_A(L)` with the vertical fields `c(h)` acting by `λ(h)`.
See more: Bezrukavnikov–Mirković, Representations of semisimple Lie algebras in prime
characteristic and noncommutative Springer resolution, §4.1, unnumbered.
Catalogue: rt-not-twisted-sheaf-crystalline-differential-operators-d-p-partial. -/
abbrev TwistedEnveloping (c : H →ₗ[k] L) (χ : Module.Dual k H) : Type _ :=
  RingQuot (TwistedRel A c χ)

end LieRinehartAlgebra

namespace Derivation

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- `∂^{[p]}`: the `p`-fold composite `∂^p`, again a vector field when `p = 0` in `A` (Leibniz:
`[∂^p, f] = (ad ∂)^p f = ∂^p(f)`).
See more: Bezrukavnikov–Mirković–Rumynin, Localization of modules for a semisimple Lie algebra in
prime characteristic, §1.3, prose.
Catalogue: rt-not-p-power-operation-vector-fields. -/
def pthPower (p : ℕ) [Fact p.Prime] (hp : (p : A) = 0) (D : Derivation k A A) :
    Derivation k A A :=
  .mk' (((D : A →ₗ[k] A) : Module.End k A) ^ p) fun a b => by
    set E : Module.End k A := (D : A →ₗ[k] A)
    set l : Module.End k (Module.End k A) := LinearMap.mulLeft k E
    set r : Module.End k (Module.End k A) := LinearMap.mulRight k E
    have had (n : ℕ) (c : A) :
        ((l - r) ^ n) (LinearMap.mulLeft k c) = LinearMap.mulLeft k ((E ^ n) c) := by
      induction n generalizing c with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', Module.End.mul_apply, ih, pow_succ', Module.End.mul_apply]
        ext x
        simp only [LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
          Module.End.mul_apply, Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul,
          add_sub_cancel_left, l, E, r]
        ring
    have hc : Commute (l - r) r := by
      ext T x
      simp only [Module.End.mul_apply, LinearMap.mulRight_apply, LinearMap.sub_apply,
        LinearMap.mulLeft_apply, l, r]
    have e : l - r + r = l := by
      ext T x
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply, sub_add_cancel, Module.End.mul_apply, l, r]
    obtain ⟨s, hs⟩ := hc.exists_add_pow_prime_eq (Fact.out : p.Prime)
    rw [e] at hs
    have h := congrArg (fun T => T (LinearMap.mulLeft k a) b) hs
    simp only [l, r, LinearMap.pow_mulLeft, LinearMap.pow_mulRight, mul_assoc,
      LinearMap.add_apply, Module.End.mul_apply, Module.End.natCast_apply, had,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply, nsmul_eq_mul,
      hp, zero_mul, add_zero] at h
    rw [smul_eq_mul, smul_eq_mul]
    linear_combination h

end Derivation

namespace Algebra

variable (k A : Type*) [CommRing k] [CommRing A] [Algebra k A]

/-- The crystalline differential operators `D_X = U_{O_X}(T_X)` of `X = Spec A`: generated by `A`
and `Der_k A` with `f·∂ = f∂`, `∂f − f∂ = ∂(f)`, `∂∂' − ∂'∂ = [∂, ∂']` (no divided powers).
See more: Bezrukavnikov–Mirković–Rumynin, Localization of modules for a semisimple Lie algebra in
prime characteristic, §1.2, prose.
Catalogue: rt-def-crystalline-differential-operators. -/
abbrev CrystallineDiffOp : Type _ := LieRinehartAlgebra.Enveloping k A (Derivation k A A)

variable {k A}

/-- `ι(∂) = ∂^p − ∂^{[p]} ∈ D_X`, the `p`-th power in `D_X` minus the `p`-th power vector field.
See more: Bezrukavnikov–Mirković–Rumynin, Localization of modules for a semisimple Lie algebra in
prime characteristic, §1.3, prose.
Catalogue: rt-def-map-difference-p-th-power-maps-vector-fields. -/
def CrystallineDiffOp.pthPowerSub (p : ℕ) [Fact p.Prime] (hp : (p : A) = 0)
    (D : Derivation k A A) : CrystallineDiffOp k A :=
  LieRinehartAlgebra.Enveloping.ofLie k A _ D ^ p -
    LieRinehartAlgebra.Enveloping.ofLie k A _ (D.pthPower p hp)

/-- `I_e`: the simple modules over `B = A_e ⊗_R C`, `A_e = A ⊗_{O(g)} O_e`, up to isomorphism;
each is `B/I` for a maximal left ideal `I`, and `[B/I] = [B/J]` iff `B/I ≅ B/J`.
See more: Bezrukavnikov–Mirković, Representations of semisimple Lie algebras in prime
characteristic and noncommutative Springer resolution, §5.1.7, unnumbered.
Catalogue: rt-def-index-set-i-e-irreducible-modules-central-character-e. -/
def FiberSimpleClasses (R Og A Oe C : Type*) [CommRing R] [CommRing Og] [Ring A] [CommRing Oe]
    [CommRing C] [Algebra R Og] [Algebra Og A] [Algebra R A] [IsScalarTower R Og A]
    [Algebra Og Oe] [Algebra R C] : Type _ :=
  Quotient (⟨fun I J : {I : Ideal ((A ⊗[Og] Oe) ⊗[R] C) // I.IsMaximal} =>
      Nonempty ((_ ⧸ I.1) ≃ₗ[(A ⊗[Og] Oe) ⊗[R] C] (_ ⧸ J.1)),
    ⟨fun _ => ⟨.refl _ _⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩⟩ : Setoid _)

end Algebra

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- `Z_HC = U(𝔤)^G`: the elements of `U(𝔤)` fixed by `U(Ad g)` for every `g ∈ G`.
See more: Bezrukavnikov–Mirković–Rumynin, Localization of modules for a semisimple Lie algebra in
prime characteristic, §0, prose.
Catalogue: rt-def-harish-chandra-part-center-u. -/
def UniversalEnvelopingAlgebra.harishChandraPart {k L G : Type*} [CommRing k] [LieRing L]
    [LieAlgebra k L] (Ad : G → L →ₗ⁅k⁆ L) : Subalgebra k (UniversalEnvelopingAlgebra k L) :=
  ⨅ g, AlgHom.equalizer (UniversalEnvelopingAlgebra.lift k
    ((UniversalEnvelopingAlgebra.ι k).comp (Ad g))) (AlgHom.id k _)

/-- `h*_unr`: the unramified weights `χ ∈ h* = Hom(Y, k)`, i.e. for every coroot
`⟨α^∨, χ + ρ⟩ = 0` or `⟨α^∨, χ⟩ ∉ 𝔽_p` (`RootPairing.Base.IsUnramified`).
See more: Bezrukavnikov–Mirković–Rumynin, Localization of modules for a semisimple Lie algebra in
prime characteristic, §5.2.
Catalogue: rt-def-unramified-harish-chandra-characters-algebra-z-unr. -/
def RootPairing.Base.unramifiedWeights {I M N : Type*} [Fintype I] [AddCommGroup M]
    [AddCommGroup N] {P : RootPairing I ℤ M N} (b : P.Base) (k : Type*) [Field k] :
    Set (N →+ k) :=
  {χ | b.IsUnramified χ}
