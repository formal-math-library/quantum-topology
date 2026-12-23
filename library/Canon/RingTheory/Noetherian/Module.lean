import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Algebra.Module.Torsion.PrimaryComponent
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.BigOperators.Finprod

universe u

namespace PadicInt

/-- A compatible system of finite `ℤ/ℓⁿℤ`-modules: modules `Mₙ` (`n ∈ ℕ`) with maps
`fₙ₊₁ : Mₙ₊₁ → Mₙ` such that (a) each `Mₙ` is a finite `ℤ/ℓⁿℤ`-module and (b) each `fₙ₊₁` induces
an isomorphism `Mₙ₊₁/ℓⁿMₙ₊₁ ≅ Mₙ`, i.e. `fₙ₊₁` is surjective with kernel `ℓⁿMₙ₊₁`. Giving a finitely
generated `ℤ_ℓ`-module is the same as giving such a system (`Mₙ = M/ℓⁿM`, see
`PadicInt.CompatibleSystem.ofModule`; conversely `M = lim Mₙ`, see
`PadicInt.CompatibleSystem.limit`). The maps are additive; additivity already gives
`ℤ/ℓⁿ⁺¹ℤ`-linearity. `ℓ` is any natural number; the source takes `ℓ` prime.

Original citation: Milne, Lectures on Étale Cohomology, §19.
See more: Stacks Project, Tag 03UQ and Tag 03UM.
Catalogue: nt-def-presentation-of-a-finitely-generated-module-as-a-compatible. -/
structure CompatibleSystem (ℓ : ℕ) where
  /-- The term `Mₙ`. -/
  obj : ℕ → Type u
  /-- The additive group structure of `Mₙ`. -/
  [instAddCommGroup : ∀ n, AddCommGroup (obj n)]
  /-- The `ℤ/ℓⁿℤ`-module structure of `Mₙ`. -/
  [instModule : ∀ n, Module (ZMod (ℓ ^ n)) (obj n)]
  /-- Condition (a): each `Mₙ` is finite. -/
  finite : ∀ n, Finite (obj n)
  /-- The transition map `fₙ₊₁ : Mₙ₊₁ → Mₙ`. -/
  map : ∀ n, obj (n + 1) →+ obj n
  /-- Condition (b), first half: `fₙ₊₁` is surjective. -/
  map_surjective : ∀ n, Function.Surjective (map n)
  /-- Condition (b), second half: the kernel of `fₙ₊₁` is `ℓⁿMₙ₊₁`. -/
  map_eq_zero_iff : ∀ n (x : obj (n + 1)), map n x = 0 ↔ ∃ y, x = ℓ ^ n • y

attribute [instance] CompatibleSystem.instAddCommGroup CompatibleSystem.instModule

namespace CompatibleSystem

/-- A morphism of compatible systems `(Mₙ, fₙ₊₁) → (Nₙ, gₙ₊₁)`: additive maps `φₙ : Mₙ → Nₙ`
commuting with the transition maps, `gₙ₊₁ ∘ φₙ₊₁ = φₙ ∘ fₙ₊₁`. These are the morphisms of the
category of systems that one identifies with finitely generated `ℤ_ℓ`-modules. Additive
maps suffice: they are automatically `ℤ/ℓⁿℤ`-linear.

Original citation: Milne, Lectures on Étale Cohomology, §19.
See more: Stacks Project, Tag 03UL.
Catalogue: nt-def-presentation-of-a-finitely-generated-module-as-a-compatible. -/
structure Hom {ℓ : ℕ} (S T : CompatibleSystem.{u} ℓ) where
  /-- The map `φₙ : Mₙ → Nₙ`. -/
  app : ∀ n, S.obj n →+ T.obj n
  /-- Compatibility with the transition maps: `gₙ₊₁ (φₙ₊₁ x) = φₙ (fₙ₊₁ x)`. -/
  comm : ∀ n (x : S.obj (n + 1)), T.map n (app (n + 1) x) = app n (S.map n x)

variable {p : ℕ} [Fact p.Prime] (S : CompatibleSystem.{u} p)

/-- `ℤ_ℓ` acts on the term `Mₙ` of a compatible system through the reduction `ℤ_ℓ → ℤ/ℓⁿℤ`.

Original citation: Milne, Lectures on Étale Cohomology, §19.
See more: Stacks Project, Tag 03UQ and Tag 03UM.
Catalogue: nt-def-presentation-of-a-finitely-generated-module-as-a-compatible. -/
noncomputable instance instModulePadicInt (n : ℕ) : Module ℤ_[p] (S.obj n) :=
  Module.compHom (S.obj n) (toZModPow n)

/-- The `ℤ_ℓ`-module `lim Mₙ` presented by a compatible system: the sequences `(xₙ) ∈ ∏ₙ Mₙ` with
`fₙ₊₁(xₙ₊₁) = xₙ` for every `n`, with `ℤ_ℓ` acting termwise through `ℤ_ℓ → ℤ/ℓⁿℤ`.

Original citation: Milne, Lectures on Étale Cohomology, §19.
See more: Stacks Project, Tag 03UQ and Tag 03UM.
Catalogue: nt-def-presentation-of-a-finitely-generated-module-as-a-compatible. -/
noncomputable def limit : Submodule ℤ_[p] (∀ n, S.obj n) where
  carrier := {x | ∀ n, S.map n (x (n + 1)) = x n}
  add_mem' {x y} hx hy := by
    intro n
    have hx' : S.map n (x (n + 1)) = x n := hx n
    have hy' : S.map n (y (n + 1)) = y n := hy n
    simp only [Pi.add_apply, map_add, hx', hy']
  zero_mem' := by
    intro n
    simp
  smul_mem' a {x} hx := by
    intro n
    have hx' : S.map n (x (n + 1)) = x n := hx n
    have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    have key : ∀ (m : ℕ) (c : ZMod (p ^ m)) (y : S.obj m), c • y = c.val • y := fun m c y => by
      rw [← Nat.cast_smul_eq_nsmul (ZMod (p ^ m)), ZMod.natCast_zmod_val]
    show S.map n (toZModPow (n + 1) a • x (n + 1)) = toZModPow n a • x n
    rw [key (n + 1) (toZModPow (n + 1) a) (x (n + 1)), map_nsmul, hx',
      ← Nat.cast_smul_eq_nsmul (ZMod (p ^ n)), ← ZMod.cast_eq_val,
      cast_toZModPow n (n + 1) n.le_succ]

variable (p) in
/-- The compatible system `(M/ℓⁿM, fₙ₊₁)` of a finitely generated `ℤ_ℓ`-module `M`: `fₙ₊₁` is the
quotient map `M/ℓⁿ⁺¹M → M/ℓⁿM`. Each `M/ℓⁿM` is killed by `ℓⁿ`, hence a `ℤ/ℓⁿℤ`-module, and is
finite, being a finitely generated module over the finite ring `ℤ_ℓ/ℓⁿ ≅ ℤ/ℓⁿℤ`.

Original citation: Milne, Lectures on Étale Cohomology, §19.
See more: Stacks Project, Tag 03UQ and Tag 03UM.
Catalogue: nt-def-presentation-of-a-finitely-generated-module-as-a-compatible. -/
noncomputable def ofModule (M : Type u) [AddCommGroup M] [Module ℤ_[p] M]
    [Module.Finite ℤ_[p] M] : CompatibleSystem.{u} p where
  obj n := M ⧸ (Ideal.span {(p : ℤ_[p]) ^ n}) • (⊤ : Submodule ℤ_[p] M)
  instAddCommGroup _ := inferInstance
  instModule n := AddCommGroup.zmodModule fun x => by
    induction x using Submodule.Quotient.induction_on with | _ m => ?_
    rw [← Nat.cast_smul_eq_nsmul ℤ_[p], Nat.cast_pow, ← Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top
  finite n := by
    have : Finite (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ n}) := by
      rw [← ker_toZModPow]
      have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
      exact Finite.of_equiv _
        (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective (toZModPow n))).toEquiv.symm
    exact Module.finite_of_finite (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ n})
  map n := (Submodule.factor (Submodule.smul_mono_left
    (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ n.le_succ)))).toAddMonoidHom
  map_surjective n := Submodule.factor_surjective (Submodule.smul_mono_left
    (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ n.le_succ)))
  map_eq_zero_iff n x := by
    induction x using Submodule.Quotient.induction_on with | _ m => ?_
    simp only [LinearMap.toAddMonoidHom_coe]
    constructor
    · intro h
      change (Submodule.Quotient.mk m :
        M ⧸ (Ideal.span {(p : ℤ_[p]) ^ n}) • (⊤ : Submodule ℤ_[p] M)) = 0 at h
      rw [Submodule.Quotient.mk_eq_zero, Submodule.ideal_span_singleton_smul,
        Submodule.mem_smul_pointwise_iff_exists] at h
      obtain ⟨b, -, rfl⟩ := h
      refine ⟨Submodule.Quotient.mk b, ?_⟩
      rw [Submodule.Quotient.mk_smul, ← Nat.cast_smul_eq_nsmul ℤ_[p], Nat.cast_pow]
    · rintro ⟨y, hy⟩
      rw [hy, map_nsmul]
      induction y using Submodule.Quotient.induction_on with | _ b => ?_
      change p ^ n • (Submodule.Quotient.mk b :
        M ⧸ (Ideal.span {(p : ℤ_[p]) ^ n}) • (⊤ : Submodule ℤ_[p] M)) = 0
      rw [← Nat.cast_smul_eq_nsmul ℤ_[p], Nat.cast_pow, ← Submodule.Quotient.mk_smul,
        Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top

end CompatibleSystem

end PadicInt

open IsDedekindDomain in
open Classical in
/-- The order ideal `|M|_R` of a finitely generated torsion module `M` over a Dedekind
domain `R`: writing `M ≅ ⊕ᵢ R/𝔭ᵢ^{rᵢ}`, `|M|_R = ∏ᵢ 𝔭ᵢ^{rᵢ}`. Defined without choosing a
decomposition: the exponent of a nonzero prime `𝔭` is the length of the `𝔭`-primary component
`M(𝔭) = ⋃ₖ M[𝔭ᵏ]` (which is `⊕_{𝔭ᵢ = 𝔭} R/𝔭^{rᵢ}`, of length `Σ_{𝔭ᵢ = 𝔭} rᵢ`). For `R = ℤ` and
`M` finite, `|M|_ℤ = (#M)`. Off the source's domain (`M` not finitely generated, or not torsion)
the value is `⊥`, the convention of the Fitting ideal; the zero module has `|0|_R = R`.

See more: Milne, Introduction to Shimura Varieties, p. 104, prose.
See more: Clay Math. Proc. 4 (Harmonic Analysis, the Trace Formula, and Shimura Varieties), p. 339,
unnumbered (before Proposition 10.12).
See more: Clay Math. Proc. 4 (Harmonic Analysis, the Trace Formula, and Shimura Varieties), p. 339,
prose (before Proposition 10.12).
Catalogue: nt-not-order-ideal-m-r-of-a-finitely-generated-torsion-module-over. -/
noncomputable def Module.orderIdeal (R M : Type*) [CommRing R] [IsDedekindDomain R]
    [AddCommGroup M] [Module R M] : Ideal R :=
  if Module.Finite R M ∧ Module.IsTorsion R M then
    ∏ᶠ v : HeightOneSpectrum R,
      v.asIdeal ^ (Module.length R (v.asIdeal.primaryComponent M)).toNat
  else ⊥

/-- A domain `A` with fraction field `K` is maximal (in the terminology of the source below) if
there is no ring strictly between `A` and `K`: every `A`-subalgebra of `K` is `A` itself (`⊥`) or
`K` (`⊤`). A field is maximal (vacuously); `ℤ_p` is maximal, `ℤ` is not (`ℤ ⊊ ℤ_(2) ⊊ ℚ`).

See more: Sutherland, 18.785 Number Theory I, §1.5, unnumbered (p. 5).
Catalogue: nt-def-maximal-ring-no-intermediate-subrings-to-the-fraction-field. -/
def IsFractionRing.IsMaximalRing (A K : Type*) [CommRing A] [Field K] [Algebra A K]
    [IsFractionRing A K] : Prop :=
  ∀ B : Subalgebra A K, B = ⊥ ∨ B = ⊤
