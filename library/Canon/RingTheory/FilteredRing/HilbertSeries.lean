import Canon.RingTheory.FilteredRing.AssociatedGraded
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.DirectSum.Ring
import Mathlib.Algebra.Module.GradedModule
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Nullstellensatz

noncomputable section

open Polynomial

universe u v

namespace Ideal

variable {A : Type u} [CommRing A] (I : Ideal A) (M : Type v) [AddCommGroup M] [Module A M]

/-- The graded piece `Grᵖ M = I^p M / I^{p+1} M` of the `I`-adic filtration `(I^p M; p ∈ ℤ_+)`
(Mathlib's `I.stableFiltration ⊤`); `Grᵖ A = I^p / I^{p+1}` is the case `M = A`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, p. 6, prose, unnumbered.
Catalogue: rt-con-associated-graded-module. -/
abbrev gradedPiece (p : ℕ) : Type v :=
  ↥(I ^ p • (⊤ : Submodule A M)) ⧸
    (I ^ (p + 1) • (⊤ : Submodule A M)).comap (I ^ p • (⊤ : Submodule A M)).subtype

/-- The associated graded module `Gr M = ⊕_{p ≥ 0} I^p M / I^{p+1} M`, graded by `p`; a graded
`Gr A`-module through `Ideal.gradedSMul`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, p. 6, prose, unnumbered.
Catalogue: rt-con-associated-graded-module. -/
abbrev AssociatedGradedModule := DirectSum ℕ fun p => gradedPiece I M p

/-- The `Gr A`-module structure of `Gr M`: `(a + I^{p+1}) · (m + I^{q+1} M) = a m + I^{p+q+1} M` for
`a ∈ I^p`, `m ∈ I^q M`, as an `A`-bilinear map `Grᵖ A × Gr^q M → Gr^{p+q} M`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, p. 6, prose, unnumbered.
Catalogue: rt-con-associated-graded-module. -/
def gradedSMul (p q : ℕ) :
    gradedPiece I A p →ₗ[A] gradedPiece I M q →ₗ[A] gradedPiece I M (p + q) :=
  have key : ∀ {r s : ℕ} {a : A} {m : M}, a ∈ I ^ r • (⊤ : Submodule A A) →
      m ∈ I ^ s • (⊤ : Submodule A M) → a • m ∈ I ^ (r + s) • (⊤ : Submodule A M) :=
    fun {r s a m} ha hm => by
      rw [Ideal.smul_eq_mul, Ideal.mul_top] at ha
      rw [pow_add, Submodule.mul_smul]; exact Submodule.smul_mem_smul ha hm
  have mono : ∀ {r s : ℕ} {m : M}, s ≤ r → m ∈ I ^ r • (⊤ : Submodule A M) →
      m ∈ I ^ s • (⊤ : Submodule A M) :=
    fun h hm => Submodule.smul_mono_left (Ideal.pow_le_pow_right h) hm
  let φ : ↥(I ^ p • (⊤ : Submodule A A)) →ₗ[A] ↥(I ^ q • (⊤ : Submodule A M)) →ₗ[A]
      ↥(I ^ (p + q) • (⊤ : Submodule A M)) :=
    LinearMap.mk₂ A (fun a m => ⟨(a : A) • (m : M), key a.2 m.2⟩)
      (fun a₁ a₂ m => Subtype.ext (add_smul (a₁ : A) a₂ (m : M)))
      (fun c a m => Subtype.ext (smul_assoc c (a : A) (m : M)))
      (fun a m₁ m₂ => Subtype.ext (smul_add (a : A) (m₁ : M) m₂))
      (fun c a m => Subtype.ext (smul_comm (a : A) c (m : M)))
  Submodule.liftQ _ (Submodule.mapQLinear _ _ ∘ₗ LinearMap.codRestrict _ φ fun a m hm =>
      Submodule.mem_comap.2 (Submodule.mem_comap.2
        (mono (by omega) (key a.2 (Submodule.mem_comap.1 hm)))))
    fun a ha => LinearMap.mem_ker.2 <| Submodule.linearMap_qext _ <| LinearMap.ext fun m =>
      (Submodule.Quotient.mk_eq_zero _).2 <| Submodule.mem_comap.2 <|
        mono (by omega) (key (Submodule.mem_comap.1 ha) m.2)

/-- `Gr A = ⊕ₚ Iᵖ / Iᵖ⁺¹` is a graded commutative ring: the unit is the class of `1` in
`Gr⁰ A = A / I` and the product `Grᵖ A × Gr^q A → Gr^{p+q} A` is `Ideal.gradedSMul I A`; hence
`Ideal.AssociatedGradedModule I A` is a commutative ring (`DirectSum.commRing`).
See more: Miličić, *Lectures on algebraic theory of D-modules*, p. 6, prose, unnumbered.
Catalogue: rt-con-associated-graded-module. -/
instance gCommRingGradedPiece : DirectSum.GCommRing (gradedPiece I A ·) :=
  have one_mem : (1 : A) ∈ I ^ 0 • (⊤ : Submodule A A) := by
    rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]; exact Submodule.mem_top
  have mk_eq : ∀ {p q : ℕ} {a b : A} (ha : a ∈ I ^ p • (⊤ : Submodule A A))
      (hb : b ∈ I ^ q • (⊤ : Submodule A A)), p = q → a = b →
      GradedMonoid.mk (A := (gradedPiece I A ·)) p (Submodule.Quotient.mk ⟨a, ha⟩) =
        GradedMonoid.mk q (Submodule.Quotient.mk ⟨b, hb⟩) := by
    rintro p q a b ha hb rfl rfl; rfl
  letI : GradedMonoid.GOne (gradedPiece I A ·) := ⟨Submodule.Quotient.mk ⟨1, one_mem⟩⟩
  letI : GradedMonoid.GMul (gradedPiece I A ·) := ⟨fun {p q} a b => gradedSMul I A p q a b⟩
  { one := GradedMonoid.GOne.one
    mul := GradedMonoid.GMul.mul
    one_mul := by
      rintro ⟨p, x⟩
      obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      exact mk_eq _ _ (zero_add p) (one_smul A a)
    mul_one := by
      rintro ⟨p, x⟩
      obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      exact mk_eq _ _ (add_zero p) (by rw [smul_eq_mul, mul_one])
    mul_assoc := by
      rintro ⟨p, x⟩ ⟨q, y⟩ ⟨r, z⟩
      obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨⟨b, hb⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      exact mk_eq (a := a * b * c) (b := a * (b * c)) _ _ (add_assoc p q r) (mul_assoc a b c)
    mul_comm := by
      rintro ⟨p, x⟩ ⟨q, y⟩
      obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨⟨b, hb⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      exact mk_eq (a := a * b) (b := b * a) _ _ (add_comm p q) (mul_comm a b)
    mul_zero := fun {p q} a => map_zero (gradedSMul I A p q a)
    zero_mul := fun {p q} b => by
      show gradedSMul I A p q 0 b = 0; rw [map_zero, LinearMap.zero_apply]
    mul_add := fun {p q} a b c => map_add (gradedSMul I A p q a) b c
    add_mul := fun {p q} a b c => by
      show gradedSMul I A p q (a + b) c = _; rw [map_add, LinearMap.add_apply]; rfl
    natCast := fun n => n • Submodule.Quotient.mk ⟨1, one_mem⟩
    natCast_zero := zero_nsmul _
    natCast_succ := fun n => succ_nsmul _ n
    intCast := fun n => n • Submodule.Quotient.mk ⟨1, one_mem⟩
    intCast_ofNat := fun n => natCast_zsmul _ n
    intCast_negSucc_ofNat := fun n => negSucc_zsmul _ n }

/-- `Gr M` is a graded `Gr A`-module through `Ideal.gradedSMul I M`; hence
`Ideal.AssociatedGradedModule I M` is a module over the ring `Ideal.AssociatedGradedModule I A`
(`DirectSum.Gmodule.module`).
See more: Miličić, *Lectures on algebraic theory of D-modules*, p. 6, prose, unnumbered.
Catalogue: rt-con-associated-graded-module. -/
instance gmoduleGradedPiece : DirectSum.Gmodule (gradedPiece I A ·) (gradedPiece I M ·) :=
  have mk_eq : ∀ {p q : ℕ} {m m' : M} (hm : m ∈ I ^ p • (⊤ : Submodule A M))
      (hm' : m' ∈ I ^ q • (⊤ : Submodule A M)), p = q → m = m' →
      GradedMonoid.mk (A := (gradedPiece I M ·)) p (Submodule.Quotient.mk ⟨m, hm⟩) =
        GradedMonoid.mk q (Submodule.Quotient.mk ⟨m', hm'⟩) := by
    rintro p q m m' hm hm' rfl rfl; rfl
  { smul := fun {p q} a m => gradedSMul I M p q a m
    one_smul := by
      rintro ⟨q, y⟩
      obtain ⟨⟨m, hm⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      exact mk_eq _ _ (zero_add q) (one_smul A m)
    mul_smul := by
      rintro ⟨p, x⟩ ⟨q, y⟩ ⟨r, z⟩
      obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨⟨b, hb⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      obtain ⟨⟨m, hm⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      exact mk_eq (m := (a * b) • m) (m' := a • b • m) _ _ (add_assoc p q r) (mul_smul a b m)
    smul_add := fun {p q} a m m' => map_add (gradedSMul I M p q a) m m'
    smul_zero := fun {p q} a => map_zero (gradedSMul I M p q a)
    add_smul := fun {p q} a a' m => by
      show gradedSMul I M p q (a + a') m = _; rw [map_add, LinearMap.add_apply]
    zero_smul := fun {p q} m => by
      show gradedSMul I M p q 0 m = 0; rw [map_zero, LinearMap.zero_apply] }

end Ideal

namespace MvPolynomial

variable {σ : Type u} {k : Type v} [Field k]

/-- The maximal ideal `m_x = {f | f(x) = 0}` of the point `x ∈ k^σ` in `A = k[X_i : i ∈ σ]`:
Mathlib's `MvPolynomial.vanishingIdeal k {x}`, which is maximal by Mathlib's instance.
See more: Miličić, *Lectures on algebraic theory of D-modules*, p. 9, prose, unnumbered.
Catalogue: rt-con-localization-ring-prime-ideal. -/
abbrev pointIdeal (x : σ → k) : Ideal (MvPolynomial σ k) := vanishingIdeal k ({x} : Set (σ → k))

/-- The local ring `A_x = A_{m_x}` of `k[X_i : i ∈ σ]` at the point `x`: rational functions regular
at `x`; its maximal ideal `n_x = (m_x)_x` is `IsLocalRing.maximalIdeal`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, p. 9, prose, unnumbered.
Catalogue: rt-con-localization-ring-prime-ideal. -/
abbrev LocalizationAtPoint (x : σ → k) := Localization.AtPrime (pointIdeal x)

end MvPolynomial

namespace SymmetricAlgebra

variable (k : Type u) [Field k] (V : Type v) [AddCommGroup V] [Module k V]

/-- The augmentation ideal `ker(S(V) → k)` of `S(V)`, generated by `V`, is maximal.
See more: Andersen–Jantzen–Soergel, *Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p*, Introduction, unnumbered, p. 7.
Catalogue: rt-def-local-ring-augmentation-ideal-s. -/
instance isMaximal_ker_algebraMapInv :
    (RingHom.ker (algebraMapInv : SymmetricAlgebra k V →ₐ[k] k)).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (algebraMap_leftInverse V).surjective

/-- The local ring `A = S(V)_{(V)}` of `S(V)` at its augmentation ideal; for `V = t_k` with basis
the `H_α`, `α` simple, this is the local ring of `S(t_k)` at `(H_α)`.
See more: Andersen–Jantzen–Soergel, *Representations of quantum groups at a p-th root of unity and
of semisimple groups in characteristic p*, Introduction, unnumbered, p. 7.
Catalogue: rt-def-local-ring-augmentation-ideal-s. -/
abbrev LocalizationAtAugmentation :=
  Localization.AtPrime (RingHom.ker (algebraMapInv : SymmetricAlgebra k V →ₐ[k] k))

end SymmetricAlgebra

/-- The order of the pole at `t = 1` of a rational `P ∈ ℤ((t))`: the least `d` such that
`g (1 - t)^d P` is a Laurent polynomial for some `g ∈ ℤ[t]` with `g(1) ≠ 0` (`0` if `P` is not
rational, or has no pole at `1`).
See more: Miličić, *Lectures on algebraic theory of D-modules*, p. 3, prose, unnumbered.
Catalogue: rt-def-order-pole-poincar-series-1. -/
def LaurentSeries.poleOrderAtOne (P : LaurentSeries ℤ) : ℕ :=
  sInf {d : ℕ | ∃ g : ℤ[X], g.eval 1 ≠ 0 ∧
    (HahnSeries.ofPowerSeries ℤ ℤ ((g : PowerSeries ℤ) * (1 - PowerSeries.X) ^ d) *
      P).support.Finite}

/-- An additive function `λ` with values in `ℤ` on finitely generated `R₀`-modules (`R₀ = A⁰`):
`λ(N₂) = λ(N₁) + λ(N₃)` for `0 → N₁ → N₂ → N₃ → 0` exact, `N₂` finitely generated (other values
unconstrained). The `ℕ`-valued `Module.AdditiveFunction` (length, `dim_k`) coerces to it.
See more: Miličić, *Lectures on algebraic theory of D-modules*, p. 1, prose, unnumbered.
Catalogue: rt-def-additive-function-finitely-generated-a0-modules. -/
structure Module.IntAdditiveFunction (R₀ : Type u) [Ring R₀] : Type (max u (v + 1)) where
  /-- The value `λ(N) ∈ ℤ`. -/
  toFun : ∀ (N : Type v) [AddCommGroup N] [Module R₀ N], ℤ
  /-- Additivity on short exact sequences with finitely generated middle term. -/
  map_exact : ∀ {N₁ N₂ N₃ : Type v} [AddCommGroup N₁] [Module R₀ N₁] [AddCommGroup N₂]
    [Module R₀ N₂] [AddCommGroup N₃] [Module R₀ N₃] [Module.Finite R₀ N₂] (f : N₁ →ₗ[R₀] N₂)
    (g : N₂ →ₗ[R₀] N₃), Function.Injective f → Function.Surjective g → Function.Exact f g →
      toFun N₂ = toFun N₁ + toFun N₃

/-- A nonnegative additive function (length, `dim_k`) as a `ℤ`-valued one: `λ(N)` cast to `ℤ`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, p. 1, prose, unnumbered.
Catalogue: rt-def-additive-function-finitely-generated-a0-modules. -/
def Module.AdditiveFunction.toIntAdditiveFunction {R₀ : Type u} [Ring R₀]
    (ℓ : Module.AdditiveFunction.{u, v} R₀) : Module.IntAdditiveFunction.{u, v} R₀ where
  toFun N _ _ := ℓ.toFun N
  map_exact f g hf hg hfg := by rw [ℓ.map_exact f g hf hg hfg, Nat.cast_add]

/-- The coercion `Module.AdditiveFunction R₀ → Module.IntAdditiveFunction R₀`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, p. 1, prose, unnumbered.
Catalogue: rt-def-additive-function-finitely-generated-a0-modules. -/
instance Module.AdditiveFunction.instCoeIntAdditiveFunction {R₀ : Type u} [Ring R₀] :
    Coe (Module.AdditiveFunction.{u, v} R₀) (Module.IntAdditiveFunction.{u, v} R₀) :=
  ⟨Module.AdditiveFunction.toIntAdditiveFunction⟩

namespace GradedModule

variable {R₀ : Type u} [Ring R₀] {M : Type v} [AddCommGroup M] [Module R₀ M]
  (ℓ : Module.IntAdditiveFunction.{u, v} R₀) (𝓜 : ℤ → Submodule R₀ M)

/-- The Poincaré series `P(M, t) = ∑_{n ∈ ℤ} λ(Mⁿ) tⁿ ∈ ℤ((t))` of a graded module with graded
pieces `Mⁿ = 𝓜 n` (`R₀ = A⁰`-modules, `Mⁿ = 0` for `n ≪ 0`) with respect to the `ℤ`-valued
additive `λ` (a nonnegative one such as length or `dim_k` enters through the coercion).
No `Module.Finite R₀ (𝓜 n)` hypothesis is carried: `λ(Mⁿ)` is the intended value when
every piece is finitely generated; otherwise `λ` is tied to `Mⁿ` only through exact
sequences whose middle term is finitely generated, so the coefficient may be junk.
Only the pieces enter: no independence, no sum to `M` and no acting ring `A` are assumed.
See more: Miličić, *Lectures on algebraic theory of D-modules*, p. 2, prose, unnumbered.
Catalogue: rt-def-poincar-series. -/
def poincareSeries (h𝓜 : ∃ n₀ : ℤ, ∀ n < n₀, 𝓜 n = ⊥) : LaurentSeries ℤ :=
  HahnSeries.ofSuppBddBelow (fun n => ℓ.toFun (𝓜 n)) <| by
    obtain ⟨n₀, hn₀⟩ := h𝓜
    refine ⟨n₀, fun n hn => not_lt.1 fun hlt => hn ?_⟩
    have h := ℓ.map_exact (LinearMap.id : (⊥ : Submodule R₀ M) →ₗ[R₀] _)
      (0 : (⊥ : Submodule R₀ M) →ₗ[R₀] (⊥ : Submodule R₀ M)) Function.injective_id
      (fun _ => ⟨0, Subsingleton.elim _ _⟩) (fun y => ⟨fun _ => ⟨y, rfl⟩, fun _ => rfl⟩)
    show ℓ.toFun (𝓜 n) = 0
    rw [hn₀ n hlt]
    omega

/-- `d_λ(M)`: the order of the pole at `t = 1` of the Poincaré series `P(M, t)`.
As for `poincareSeries`, no finiteness hypothesis on the pieces `𝓜 n` is carried, so the
value is the intended one only when every piece is finitely generated.
See more: Miličić, *Lectures on algebraic theory of D-modules*, p. 3, prose, unnumbered.
Catalogue: rt-def-order-pole-poincar-series-1. -/
def poincarePoleOrder (h𝓜 : ∃ n₀ : ℤ, ∀ n < n₀, 𝓜 n = ⊥) : ℕ :=
  (poincareSeries ℓ 𝓜 h𝓜).poleOrderAtOne

/-- The Hilbert polynomial of a graded module with respect to the `ℤ`-valued `λ`: the `P ∈ ℚ[X]`
with `λ(Mⁿ) = P(n)` for `n ≫ 0` (`0` if `n ↦ λ(Mⁿ)` is not eventually polynomial).
No finiteness hypothesis on the pieces `𝓜 n` is carried, so `λ(Mⁿ)`, and hence the
polynomial, is the intended one only when every piece is finitely generated.
See more: Miličić, *Lectures on algebraic theory of D-modules*, p. 4, prose, unnumbered.
See more: Simpson, *Moduli of representations of the fundamental group of a smooth projective
variety I*, §1, unnumbered, p. 54.
Catalogue: rt-def-hilbert-polynomial. -/
def hilbertPolynomial : ℚ[X] := by
  classical exact if h : ∃ P : ℚ[X], ∀ᶠ n in Filter.atTop, (ℓ.toFun (𝓜 n) : ℚ) = P.eval (n : ℚ)
    then h.choose else 0

end GradedModule

end
