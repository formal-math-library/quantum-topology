import Canon.RepresentationTheory.GeometricLanglands.Oper.Module
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.Regular.RegularSequence

universe u₁ u₂ u₃

open CategoryTheory

namespace Module

variable (A : Type u₁) [Ring A] (M : Type u₂) [AddCommGroup M] [Module A M]

/-- An `A`-module `M` is *Mittag-Leffler* if every `f : F → M` with `F` finitely presented
factors as `F →u G →u'' M` with `G` finitely presented, such that for every other factorization
`F →v G'' →v'' M` through a finitely presented `G''` there is `φ : G'' → G` with `u = φ ∘ v`.

See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke
eigensheaves*, §7.12.1.
Catalogue: rt-def-mittag-leffler-module. -/
def IsMittagLeffler : Prop :=
  ∀ (F : Type (max u₁ u₂)) [AddCommGroup F] [Module A F] [FinitePresentation A F]
    (f : F →ₗ[A] M),
    ∃ (G : ModuleCat.{max u₁ u₂} A) (_ : FinitePresentation A G) (u : F →ₗ[A] G)
      (u'' : G →ₗ[A] M), u''.comp u = f ∧
      ∀ (G'' : Type (max u₁ u₂)) [AddCommGroup G''] [Module A G''] [FinitePresentation A G'']
        (v : F →ₗ[A] G'') (v'' : G'' →ₗ[A] M), v''.comp v = f → ∃ φ : G'' →ₗ[A] G, u = φ.comp v

/-- An `A`-module `M` is *strictly Mittag-Leffler* if for every `f : F → M` with `F` finitely
presented there are a finitely presented `G` and `u : F → G` such that `f = g ∘ u` for some
`g : G → M` and `u = h ∘ f` for some `h : M → G`.

See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke
eigensheaves*, p. 324, Proposition 7.12.16 (definition quoted from Raynaud–Gruson, p. 74).
Catalogue: rt-def-strictly-mittag-leffler-module. -/
def IsStrictlyMittagLeffler : Prop :=
  ∀ (F : Type (max u₁ u₂)) [AddCommGroup F] [Module A F] [FinitePresentation A F]
    (f : F →ₗ[A] M),
    ∃ (G : ModuleCat.{max u₁ u₂} A) (_ : FinitePresentation A G) (u : F →ₗ[A] G)
      (g : G →ₗ[A] M) (h : M →ₗ[A] G), g.comp u = f ∧ u = h.comp f

end Module

namespace Algebra

variable (k : Type u₁) (R : Type u₂) [Field k] [CommRing R] [Algebra k R]

/-- `Hom_k(R, k)`, to be made an `R`-module by `(r • φ)(s) = φ (r * s)`.

See more: Ben-Zvi–Sakellaridis–Venkatesh, *Relative Langlands duality*, §12.4, p. 271, unnumbered.
Catalogue: rt-con-injective-hull-residue-field. -/
def DualModule : Type (max u₁ u₂) := Module.Dual k R

/-- The additive group of `Hom_k(R, k)`.

See more: Ben-Zvi–Sakellaridis–Venkatesh, *Relative Langlands duality*, §12.4, p. 271, unnumbered.
Catalogue: rt-con-injective-hull-residue-field. -/
instance : AddCommGroup (DualModule k R) := inferInstanceAs (AddCommGroup (Module.Dual k R))

/-- `r ↦ (φ ↦ φ ∘ (r * -))`, a ring map since `R` is commutative.

See more: Ben-Zvi–Sakellaridis–Venkatesh, *Relative Langlands duality*, §12.4, p. 271, unnumbered.
Catalogue: rt-con-injective-hull-residue-field. -/
def DualModule.action : R →+* Module.End k (Module.Dual k R) where
  toFun r := (LinearMap.mulLeft k r).dualMap
  map_one' := by
    ext φ s
    simp only [LinearMap.mulLeft_one, LinearMap.dualMap_id, LinearMap.id_coe, id_eq,
      Module.End.one_apply]
  map_mul' r r' := by
    ext φ s
    simp only [LinearMap.dualMap_apply, LinearMap.mulLeft_apply, Module.End.mul_apply]
    congr 1; ring
  map_zero' := by
    ext φ s
    simp only [LinearMap.mulLeft_zero_eq_zero, LinearMap.dualMap_apply, LinearMap.zero_apply,
      map_zero]
  map_add' r r' := by
    ext φ s
    simp only [LinearMap.dualMap_apply, LinearMap.mulLeft_apply, add_mul, map_add,
      LinearMap.add_apply]

/-- `Hom_k(R, k)` as an `R`-module: `(r • φ)(s) = φ (r * s)`, written through `algebraMap R R`
so that at `R = k` it is the same term as the field action `DualModule.moduleField`.

See more: Ben-Zvi–Sakellaridis–Venkatesh, *Relative Langlands duality*, §12.4, p. 271, unnumbered.
Catalogue: rt-con-injective-hull-residue-field. -/
instance DualModule.module : Module R (DualModule k R) :=
  Module.compHom (Module.Dual k R) ((DualModule.action k R).comp (algebraMap R R))

/-- `Hom_k(R, k)` as an `S`-module for every field `S` acting on `R` through `algebraMap S R`:
`(c • φ)(s) = φ (c s)`; at `S = k` this is the pointwise scaling of functionals. Only fields
are allowed, so that the instance never fires at `ℕ` or `ℤ` (where it would differ from
`nsmul`/`zsmul` up to definitional equality); at `R = k` it is `DualModule.module`.

See more: Ben-Zvi–Sakellaridis–Venkatesh, *Relative Langlands duality*, §12.4, p. 271, unnumbered.
Catalogue: rt-con-injective-hull-residue-field. -/
instance DualModule.moduleField {S : Type u₃} [Field S] [Algebra S R] :
    Module S (DualModule k R) :=
  Module.compHom (Module.Dual k R) ((DualModule.action k R).comp (algebraMap S R))

/-- For every field `S` acting on `R`, the `S`- and `R`-actions on `Hom_k(R, k)` form a scalar
tower; at `S = k` every `R`-submodule, in particular `E`, is a `k`-vector space.

See more: Ben-Zvi–Sakellaridis–Venkatesh, *Relative Langlands duality*, §12.4, p. 271, unnumbered.
Catalogue: rt-con-injective-hull-residue-field. -/
instance DualModule.isScalarTower {S : Type u₃} [Field S] [Algebra S R] :
    IsScalarTower S R (DualModule k R) :=
  ⟨fun c r φ => by
    show (DualModule.action k R) (algebraMap R R (c • r)) φ =
      (DualModule.action k R) (algebraMap S R c) ((DualModule.action k R) (algebraMap R R r) φ)
    rw [Algebra.algebraMap_self, RingHom.id_apply, RingHom.id_apply, Algebra.smul_def, map_mul]
    rfl⟩

variable {R} in
/-- `Γ_I Hom_k(R, k)`: the functionals killed by some power of `I`, i.e. those vanishing on `Iⁿ`.

See more: Ben-Zvi–Sakellaridis–Venkatesh, *Relative Langlands duality*, §12.4, p. 271, unnumbered.
Catalogue: rt-con-injective-hull-residue-field. -/
def DualModule.adicTorsion (I : Ideal R) : Submodule R (DualModule k R) :=
  ⨆ n : ℕ, Submodule.torsionBySet R (DualModule k R) ↑(I ^ n)

end Algebra

/-- `E = Γ_m Hom_k(k⟦x_σ⟧, k)` for finitely many variables `σ` (for `R_ρ`, `σ = Fin (2g)`): the
source's `k`-vector space `k[x_i⁻¹]`, the injective hull of the residue field of `k⟦x_σ⟧` and its
top local cohomology. (For infinite `σ` the same formula is strictly larger and not the hull.)

See more: Ben-Zvi–Sakellaridis–Venkatesh, *Relative Langlands duality*, §12.4, p. 271, unnumbered.
Catalogue: rt-con-injective-hull-residue-field. -/
abbrev MvPowerSeries.InjectiveHullResidueField (σ : Type u₂) (k : Type u₁) [Field k]
    [Finite σ] :=
  ↥(Algebra.DualModule.adicTorsion k
    (RingHom.ker (MvPowerSeries.constantCoeff : MvPowerSeries σ k →+* k)))

namespace AlgebraicGeometry

/-- An `𝒪_X`-module is *Mittag-Leffler* if its sections over every affine open `U` form a
Mittag-Leffler `Γ(X, U)`-module.

See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke
eigensheaves*, p. 322, prose following Proposition 7.12.9.
Catalogue: rt-def-mittag-leffler-o-module-scheme-mittag-leffler-o-p-module-ind. -/
def Scheme.Modules.IsMittagLeffler {X : Scheme.{u₁}} (M : X.Modules) : Prop :=
  ∀ U : X.affineOpens, Module.IsMittagLeffler Γ(X, U.1) Γ(M, U.1)

/-- An `𝒪^p`-module `P` on a space `X` (`AlgebraicGeometry.OpModule X`, BD 7.11.3) is
*Mittag-Leffler* if every value `P(R, x)`, at every test scheme `Spec R → X`, is a Mittag-Leffler
`R`-module.

See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke
eigensheaves*, p. 322, prose following Proposition 7.12.9.
Catalogue: rt-def-mittag-leffler-o-module-scheme-mittag-leffler-o-p-module-ind. -/
def OpModule.IsMittagLeffler {X : CommRingCat.{u₁} ⥤ Type u₁} (P : OpModule X) : Prop :=
  ∀ a, Module.IsMittagLeffler ((testRing X ⋙ forget₂ _ RingCat).obj a) (P.obj.obj a)

end AlgebraicGeometry

/-- `m(I)`: the length of a regular sequence cutting out `I` (the least one; `⊤` if `I` is
generated by no regular sequence). When the ideal of `Sₙ ↪ Spec A` is generated by a regular
sequence this is `mₙ`; for an ideal that is only locally generated by one (a regular closed
embedding that is not globally a complete intersection) it is `⊤`.

See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, *The stack of local systems with
restricted variation and geometric Langlands theory with nilpotent singular support*, Sect. 17.3.4,
unnumbered.
Catalogue: rt-not-mn-length-regular-sequence-cutting-out-zn. -/
noncomputable def Ideal.regularSequenceLength {A : Type u₁} [CommRing A] (I : Ideal A) : ℕ∞ :=
  ⨅ (rs : List A) (_ : RingTheory.Sequence.IsRegular A rs) (_ : Ideal.ofList rs = I),
    (rs.length : ℕ∞)
