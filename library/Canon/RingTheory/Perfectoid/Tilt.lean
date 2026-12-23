import Canon.AlgebraicGeometry.Adic.Spectrum
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.CategoryTheory.Localization.Construction
import Mathlib.RingTheory.Perfection
import Mathlib.RingTheory.WittVector.Teichmuller

universe u v w

open CategoryTheory Filter Topology

/-- The tilt `R♭ = lim_{x ↦ xᵖ} R` of a ring `R`: sequences `(x⁽⁰⁾, x⁽¹⁾, …)` with
`(x⁽ⁿ⁺¹⁾)ᵖ = x⁽ⁿ⁾`, Mathlib's `Perfection R p`. The source takes `R` perfectoid Tate.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, Definition 6.2.1.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, pp. 13–14, prose.
Catalogue: nt-def-tilt. -/
def PerfectoidTilt (R : Type u) [CommRing R] (p : ℕ) : Type u :=
  Perfection R p

namespace PerfectoidTilt

variable {R : Type u} [CommRing R] {p : ℕ}

/-- The tilt is a multiplicative monoid under coordinatewise multiplication.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, Definition 6.2.1.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, pp. 13–14, prose.
Catalogue: nt-def-tilt. -/
instance : CommMonoid (PerfectoidTilt R p) :=
  inferInstanceAs (CommMonoid (Perfection R p))

/-- The inverse limit topology on the tilt (the subspace topology from `ℕ → R`).
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, Definition 6.2.1.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, pp. 13–14, prose.
Catalogue: nt-def-tilt. -/
instance [TopologicalSpace R] : TopologicalSpace (PerfectoidTilt R p) :=
  inferInstanceAs (TopologicalSpace {f : ℕ → R // ∀ n, f (n + 1) ^ p = f n})

/-- The `n`-th coordinate `x ↦ x⁽ⁿ⁾` of the tilt, a multiplicative map to `R`.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, Definition 6.2.1.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, pp. 13–14, prose.
Catalogue: nt-def-tilt. -/
def coeff (n : ℕ) : PerfectoidTilt R p →* R :=
  Perfection.coeffMonoidHom R p n

/-- The zero of the tilt, the constant sequence `0` (`p` prime).
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, Definition 6.2.1.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, pp. 13–14, prose.
Catalogue: nt-def-tilt. -/
instance [Fact p.Prime] : Zero (PerfectoidTilt R p) :=
  ⟨(⟨fun _ => 0, fun _ => zero_pow (Fact.out : p.Prime).ne_zero⟩ : Perfection R p)⟩

/-- The coordinates of the sum in the tilt: `z⁽ⁱ⁾ = lim_{n → ∞} (x⁽ⁱ⁺ⁿ⁾ + y⁽ⁱ⁺ⁿ⁾)^{pⁿ}`, a limit in
`R` (an arbitrary value where the limit does not exist).
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, Definition 6.2.1.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, pp. 13–14, prose.
Catalogue: nt-def-tilt. -/
noncomputable def addSeq [TopologicalSpace R] (x y : PerfectoidTilt R p) (i : ℕ) : R :=
  limUnder atTop fun n => (coeff (i + n) x + coeff (i + n) y) ^ p ^ n

open scoped Classical in
/-- The sum in the tilt: the sequence `addSeq x y` when it is `p`-power compatible (for `R`
perfectoid the limits exist and it is), and `0` otherwise.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, Definition 6.2.1.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, pp. 13–14, prose.
Catalogue: nt-def-tilt. -/
noncomputable def add [TopologicalSpace R] [Fact p.Prime] (x y : PerfectoidTilt R p) :
    PerfectoidTilt R p :=
  if h : ∀ i, addSeq x y (i + 1) ^ p = addSeq x y i then (⟨addSeq x y, h⟩ : Perfection R p)
  else 0

/-- The addition of the tilt, `PerfectoidTilt.add`.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, Definition 6.2.1.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, pp. 13–14, prose.
Catalogue: nt-def-tilt. -/
noncomputable instance [TopologicalSpace R] [Fact p.Prime] : Add (PerfectoidTilt R p) :=
  ⟨add⟩

/-- The sharp map `f ↦ f♯ : R♭ → R`, projection to the zeroth coordinate; multiplicative, not
additive.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, p. 55 (printed p. 45), prose
between Example 6.2.4 and Lemma 6.2.5.
Catalogue: nt-con-sharp-map-from-the-tilt. -/
def sharp : PerfectoidTilt R p →* R :=
  coeff 0

end PerfectoidTilt

variable {R : Type u} [CommRing R] [TopologicalSpace R]

/-- An ideal `I ⊆ W(A)` (`A = R⁺`) is primitive of degree 1 if `I = (ξ)` with `ξ = p + [ϖ]α`,
where `ϖ ∈ A` is a pseudo-uniformizer of `R`, `[ϖ]` its Teichmüller lift and `α ∈ W(A)`.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, Definition 6.2.9.
Catalogue: nt-def-primitive-ideal-of-degree-1. -/
def Ideal.IsPrimitiveOfDegreeOne {p : ℕ} [Fact p.Prime] (A : Subring R)
    (I : Ideal (WittVector p A)) : Prop :=
  ∃ ϖ : A, IsPseudoUniformizer (ϖ : R) ∧ ∃ α : WittVector p A,
    I = Ideal.span {(p : WittVector p A) + WittVector.teichmuller p ϖ * α}

/-- An `A`-module `M` (`A = R°` or `R⁺`) is almost zero if `ϖ M = 0` for every
pseudo-uniformizer `ϖ` of `R` lying in `A`.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, Definition 7.4.1.
Catalogue: nt-def-almost-zero-module-2. -/
def Module.IsAlmostZero (A : Subring R) (M : Type v) [AddCommGroup M] [Module A M] : Prop :=
  ∀ ϖ : A, IsPseudoUniformizer (ϖ : R) → ∀ m : M, ϖ • m = 0

/-- The almost isomorphisms of `A`-modules: maps whose kernel and cokernel are almost zero.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, Definition 7.4.3.
Catalogue: nt-def-category-of-almost-modules. -/
def ModuleCat.almostIsomorphisms (A : Subring R) : MorphismProperty (ModuleCat.{v} A) :=
  fun _ N f => Module.IsAlmostZero A (LinearMap.ker f.hom) ∧
    Module.IsAlmostZero A (N ⧸ LinearMap.range f.hom)

/-- The category `Aᵃ-mod` of almost `A`-modules: the localization of `A`-modules at the maps with
almost zero kernel and cokernel; the Serre quotient by the almost zero modules when almost zero
`A`-modules form a Serre class (the source's perfectoid setting, `R` perfectoid Tate, `A = R°`).
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, Definition 7.4.3.
Catalogue: nt-def-category-of-almost-modules. -/
abbrev AlmostModuleCat (A : Subring R) : Type _ :=
  (ModuleCat.almostIsomorphisms A : MorphismProperty (ModuleCat.{v} A)).Localization

/-- The almostification functor `M ↦ Mᵃ` from `A`-modules to almost `A`-modules.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, Definition 7.4.3.
Catalogue: nt-def-category-of-almost-modules. -/
def AlmostModuleCat.almostification (A : Subring R) :
    ModuleCat.{v} A ⥤ AlmostModuleCat.{u, v} A :=
  (ModuleCat.almostIsomorphisms A).Q

/-- A `B`-module `M` (`B = A/ϖ`, `A = R⁺`) is almost finitely generated if for every
pseudo-uniformizer `ε ∈ A` there are a finitely generated `B`-module `N` and maps `M → N → M`
whose two composites are multiplication by `ε`.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, Proposition 10.5.2, remark after.
Catalogue: nt-def-almost-finitely-generated-module-2. -/
def Module.AlmostFinite (A : Subring R) (B : Type w) [CommRing B] [Algebra A B] (M : Type v)
    [AddCommGroup M] [Module B M] : Prop :=
  ∀ ε : A, IsPseudoUniformizer (ε : R) → ∃ N : ModuleCat.{v} B, Module.Finite B N ∧
    ∃ (f : M →ₗ[B] N) (g : N →ₗ[B] M), g ∘ₗ f = algebraMap A B ε • LinearMap.id ∧
      f ∘ₗ g = algebraMap A B ε • LinearMap.id

/-- A `B`-module `M` is almost finitely presented: as `Module.AlmostFinite`, with `N` finitely
presented.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, Proposition 10.5.2, remark after.
Catalogue: nt-def-almost-finitely-generated-module-2. -/
def Module.AlmostFinitePresentation (A : Subring R) (B : Type w) [CommRing B] [Algebra A B]
    (M : Type v) [AddCommGroup M] [Module B M] : Prop :=
  ∀ ε : A, IsPseudoUniformizer (ε : R) → ∃ N : ModuleCat.{v} B, Module.FinitePresentation B N ∧
    ∃ (f : M →ₗ[B] N) (g : N →ₗ[B] M), g ∘ₗ f = algebraMap A B ε • LinearMap.id ∧
      f ∘ₗ g = algebraMap A B ε • LinearMap.id

variable (R) in
/-- A splitting witnessing that `R` is sousperfectoid: a perfectoid Tate ring `R̃` (separated and
complete, uniform, with a pseudo-uniformizer `ϖ`, `ϖᵖ ∣ p` in `R̃°` and `Φ : R̃°/ϖ → R̃°/ϖᵖ`
bijective), a continuous ring map `ι : R → R̃` and a continuous `R`-linear retraction `R̃ → R`
of `ι`.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, Definition 6.3.1.
Catalogue: nt-def-sousperfectoid-ring. -/
structure SousperfectoidSplitting (p : ℕ) where
  /-- The perfectoid Tate ring `R̃`. -/ carrier : Type u
  [commRing : CommRing carrier]
  [uniformSpace : UniformSpace carrier]
  [isUniformAddGroup : IsUniformAddGroup carrier]
  [completeSpace : CompleteSpace carrier]
  [t2Space : T2Space carrier]
  [isTateRing : IsTateRing carrier]
  [isUniformHuberRing : IsUniformHuberRing carrier]
  /-- `R̃` is perfectoid (Definition 6.1.1). -/
  exists_pseudoUniformizer : ∃ ϖ : carrier, IsPseudoUniformizer ϖ ∧
    (∃ c ∈ powerBounded carrier, (p : carrier) = ϖ ^ p * c) ∧
    (∀ x ∈ powerBounded carrier, ∃ y ∈ powerBounded carrier, ∃ c ∈ powerBounded carrier,
      x = y ^ p + ϖ ^ p * c) ∧
    (∀ y ∈ powerBounded carrier, (∃ c ∈ powerBounded carrier, y ^ p = ϖ ^ p * c) →
      ∃ d ∈ powerBounded carrier, y = ϖ * d)
  /-- The injection `ι : R → R̃`. -/ ι : R →+* carrier
  continuous_ι : Continuous ι
  /-- The splitting `R̃ → R`. -/ retraction : carrier →+ R
  retraction_mul : ∀ (r : R) (x : carrier), retraction (ι r * x) = r * retraction x
  continuous_retraction : Continuous retraction
  retraction_ι : ∀ r : R, retraction (ι r) = r

attribute [instance] SousperfectoidSplitting.commRing SousperfectoidSplitting.uniformSpace
  SousperfectoidSplitting.isUniformAddGroup SousperfectoidSplitting.completeSpace
  SousperfectoidSplitting.t2Space SousperfectoidSplitting.isTateRing
  SousperfectoidSplitting.isUniformHuberRing

variable (R) in
/-- A (complete Tate `ℤ_p`-algebra) `R` is sousperfectoid if it embeds in a perfectoid Tate ring
`R̃` by a map splitting as topological `R`-modules.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, Definition 6.3.1.
Catalogue: nt-def-sousperfectoid-ring. -/
def IsSousperfectoid (p : ℕ) : Prop :=
  Nonempty (SousperfectoidSplitting R p)
