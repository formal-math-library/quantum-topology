import Canon.Lemmas.ComplementaryLemmas.HarishChandra.Homomorphism
import Canon.RepresentationTheory.Categorification.CategoryO.Tangle
import Mathlib.Algebra.Algebra.Operations
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Shift.Basic
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic

universe u v w

open CategoryTheory LieAlgebra Module

namespace UniversalEnvelopingAlgebra

variable {K : Type u} [Field K] {L : Type v} [LieRing L] [LieAlgebra K L]
  (𝔥 𝔟 : LieSubalgebra K L) (χ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K)

/-- The modules of category `O` (for `𝔥 ⊆ 𝔟`) with central character `χ : Z(𝔤) → K`: every
`z ∈ Z(𝔤)` acts by the scalar `χ(z)`. They lie in the block `categoryOBlockOfCentralChar 𝔥 𝔟 χ`,
which is larger in general.
See more: frenkel-langlands-loop-groups, §9.4.3, unnumbered, prose.
Catalogue: rt-def-block-category-o. -/
def categoryOOfCentralChar : ObjectProperty (ModuleCat.{w} (UniversalEnvelopingAlgebra K L)) :=
  fun M => categoryO 𝔥 𝔟 M ∧
    ∀ (z : Subalgebra.center K (UniversalEnvelopingAlgebra K L)) (m : M),
      (z : UniversalEnvelopingAlgebra K L) • m =
        algebraMap K (UniversalEnvelopingAlgebra K L) (χ z) • m

/-- The *block* `O_χ` of category `O` (for `𝔥 ⊆ 𝔟`) at a central character `χ : Z(𝔤) → K`: the
modules of `O` with the generalised central character `χ`, in which every vector is killed by a
power of the kernel of `χ`.

The source describes the objects of the block as the modules on which `Z(𝔤)` acts through `χ`. Taken
to the letter, this gives the smaller category `categoryOOfCentralChar 𝔥 𝔟 χ`, which lacks the
projective covers: `O` is not the sum of these smaller categories.
See more: frenkel-langlands-loop-groups, §9.4.3, unnumbered, prose.
Catalogue: rt-def-block-category-o. -/
def categoryOBlockOfCentralChar :
    ObjectProperty (ModuleCat.{w} (UniversalEnvelopingAlgebra K L)) :=
  categoryOBlock 𝔥 𝔟 (RingHom.ker χ)

/-- The block `O_χ`, the full subcategory of `ModuleCat U(𝔤)` on
`categoryOBlockOfCentralChar 𝔥 𝔟 χ`.
See more: frenkel-langlands-loop-groups, §9.4.3, unnumbered, prose.
Catalogue: rt-def-block-category-o. -/
abbrev CategoryOBlock :=
  (categoryOBlockOfCentralChar 𝔥 𝔟 χ :
    ObjectProperty (ModuleCat.{w} (UniversalEnvelopingAlgebra K L))).FullSubcategory

end UniversalEnvelopingAlgebra

namespace RootPairing.Base

variable {ι K M N : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M] [AddCommGroup N]
  [Module K N] [Fintype ι] {P : RootPairing ι K M N}

/-- The highest weight `w(-ρ) - ρ` of Bernstein's `M_w = M_{w(-ρ)}` (his `M_μ` has highest weight
`μ - ρ`): the principal block is indexed by the `W`-orbit of `-ρ`.
See more: bernstein-algebraic-d-modules, Lecture 6, Stop 1, unnumbered.
Catalogue: rt-not-verma-simple-modules-indexed-weyl-group-principal-block. -/
noncomputable def principalBlockWeight (b : P.Base) (w : P.weylGroup) : M :=
  (w : P.Aut) • (-b.rho) - b.rho

end RootPairing.Base

namespace LieAlgebra.IsKilling

open LieModule

variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  (b : (rootSystem H).Base)

/-- The infinitesimal character `χ_λ` of `λ ∈ 𝔥*` as a homomorphism of algebras `Z(𝔤) → K`.
See more: Miličić, *Localization and representation theory of reductive Lie groups*, Chapter 2, §1,
p. 20. -/
noncomputable def infinitesimalCharacterHom (l : Dual K H) :
    Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K where
  toFun := infinitesimalCharacter H b l
  map_one' := by
    obtain ⟨χ, hχ⟩ := ComplementaryLemmas.HarishChandra.exists_algHom_infinitesimalCharacter b l
    rw [← hχ, map_one]
  map_mul' z w := by
    obtain ⟨χ, hχ⟩ := ComplementaryLemmas.HarishChandra.exists_algHom_infinitesimalCharacter b l
    simp only [← hχ, map_mul]
  map_zero' := by
    obtain ⟨χ, hχ⟩ := ComplementaryLemmas.HarishChandra.exists_algHom_infinitesimalCharacter b l
    rw [← hχ, map_zero]
  map_add' z w := by
    obtain ⟨χ, hχ⟩ := ComplementaryLemmas.HarishChandra.exists_algHom_infinitesimalCharacter b l
    simp only [← hχ, map_add]
  commutes' r := by
    obtain ⟨χ, hχ⟩ := ComplementaryLemmas.HarishChandra.exists_algHom_infinitesimalCharacter b l
    rw [← hχ, AlgHom.commutes]

/-- The block `O_{ϖ(λ)}` of category `O` for the Borel `𝔟 = 𝔥 ⊕ 𝔫⁺` of the base `b`: `ϖ(λ)` is the
central character of the Verma module of highest weight `λ - ρ`, Miličić's infinitesimal character
`χ_λ`; so the Verma module of highest weight `μ` lies in `O_{ϖ(μ+ρ)}`.
See more: frenkel-langlands-loop-groups, §9.4.2 and §9.4.3, pp. 278-279.
Catalogue: rt-def-block-category-o. -/
noncomputable def categoryOBlockOfWeight (l : Dual K H) :
    ObjectProperty (ModuleCat.{w} (UniversalEnvelopingAlgebra K L)) :=
  UniversalEnvelopingAlgebra.categoryOBlockOfCentralChar H (standardParabolic H b ∅)
    (infinitesimalCharacterHom H b l)

/-- `M_w = M_{w(-ρ)}` (Bernstein), the Verma module of highest weight `w(-ρ) - ρ`.
See more: bernstein-algebraic-d-modules, Lecture 6, Stop 1, unnumbered.
Catalogue: rt-not-verma-simple-modules-indexed-weyl-group-principal-block. -/
abbrev principalVerma (w : (rootSystem H).weylGroup) : Type u :=
  verma H b (b.principalBlockWeight w)

/-- `L_w = L_{w(-ρ)}` (Bernstein), the simple quotient of `M_w`.
See more: bernstein-algebraic-d-modules, Lecture 6, Stop 1, unnumbered.
Catalogue: rt-not-verma-simple-modules-indexed-weyl-group-principal-block. -/
abbrev principalSimple (w : (rootSystem H).weylGroup) : Type u :=
  simpleQuotientVerma H b (b.principalBlockWeight w)

end LieAlgebra.IsKilling

namespace RootPairing

variable {ι K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  (P : RootPairing ι K M N)

/-- The algebra automorphism of `Sym(M)` induced by `w ∈ W` acting linearly on `M = 𝔥^∨`.
See more: ben-zvi-nadler-betti, p. 11, prose.
Catalogue: rt-con-algebra-sym-g-acting-endomorphisms-identity-functor-qc. -/
noncomputable def weylSymmetricAlgebraHom (w : P.weylGroup) :
    SymmetricAlgebra K M →ₐ[K] SymmetricAlgebra K M :=
  SymmetricAlgebra.lift
    (SymmetricAlgebra.ι K M ∘ₗ (RootPairing.Equiv.weightHom P (w : P.Aut)).toLinearMap)

/-- The algebra `A = Sym(𝔥^∨)^W` of `W`-invariant elements of the symmetric algebra of `M = 𝔥^∨`.
See more: ben-zvi-nadler-betti, p. 11, prose.
Catalogue: rt-con-algebra-sym-g-acting-endomorphisms-identity-functor-qc. -/
noncomputable def weylInvariants : Subalgebra K (SymmetricAlgebra K M) :=
  ⨅ w : P.weylGroup, AlgHom.equalizer (P.weylSymmetricAlgebraHom w) (AlgHom.id K _)

/-- The cohomological degree `i` part of `A = Sym(𝔥^∨[-2])^W`: the invariants in `Sym^n(𝔥^∨)` when
`i = 2n`, and `0` in odd degree (the generators `𝔥^∨[-2]` sit in degree `2`).
See more: ben-zvi-nadler-betti, p. 11, prose.
Catalogue: rt-con-algebra-sym-g-acting-endomorphisms-identity-functor-qc. -/
noncomputable def weylInvariantsDegree (i : ℤ) : Submodule K (SymmetricAlgebra K M) :=
  ⨆ (n : ℕ) (_ : 2 * (n : ℤ) = i),
    LinearMap.range (SymmetricAlgebra.ι K M) ^ n ⊓ Subalgebra.toSubmodule P.weylInvariants

/-- A graded action of the graded algebra `A` (in degrees `A^{2n}`, `P.weylInvariantsDegree`) on a
`K`-linear category `C` with a `ℤ`-shift by additive `K`-linear functors (for Ben-Zvi–Nadler
`C = QC^!(Loc_{G^∨}(S))`, the action built by Arinkin–Gaitsgory): `a ∈ A^{2n}` acts by a natural
transformation `act n a : 𝟭_C ⟶ [2n]`, `K`-linear in `a`; `1 ∈ A^0` acts by `𝟭_C ≅ [0]`, and for
`a ∈ A^{2m}`, `c ∈ A^{2n}` the product `ac` acts by `X → X[2n] → X[2n][2m] ≅ X[2(m + n)]`. The
action lands in the graded centre: `act n a` commutes with every shift `[i]`,
`(act n a)_{X[i]} = (act n a)_X[i]` through `X[2n][i] ≅ X[i][2n]` (no sign, `2n` is even), so
`End^•(X) = ⊕_i Hom(X, X[i])` is an `A`-algebra.
See more: ben-zvi-nadler-betti, p. 11, prose.
Catalogue: rt-con-algebra-sym-g-acting-endomorphisms-identity-functor-qc. -/
structure WeylInvariantsAction (C : Type*) [Category C] [Preadditive C] [Linear K C]
    [HasShift C ℤ] [∀ i : ℤ, (shiftFunctor C i).Additive] [∀ i : ℤ, (shiftFunctor C i).Linear K]
    where
  /-- `a ∈ A^{2n}` acts by `act n a : 𝟭_C ⟶ [2n]`. -/
  act (n : ℕ) : P.weylInvariantsDegree (2 * n) →ₗ[K] (𝟭 C ⟶ shiftFunctor C (2 * n : ℤ))
  /-- The unit `1 ∈ A^0` acts by the identity `𝟭_C ≅ [0]`. -/
  act_one (e : P.weylInvariantsDegree (2 * (0 : ℕ))) (he : (e : SymmetricAlgebra K M) = 1) :
    act 0 e = (shiftFunctorZero' C (2 * (0 : ℕ) : ℤ) (by omega)).inv
  /-- `ac` acts by `c` followed by `a` on the shift: `X → X[2n] → X[2n][2m] ≅ X[2(m + n)]`. -/
  act_mul (m n : ℕ) (a : P.weylInvariantsDegree (2 * m)) (c : P.weylInvariantsDegree (2 * n))
    (ac : P.weylInvariantsDegree (2 * (m + n : ℕ)))
    (hac : (ac : SymmetricAlgebra K M) = a * c) :
    act (m + n) ac = act n c ≫ Functor.whiskerLeft (shiftFunctor C (2 * n : ℤ)) (act m a) ≫
      (shiftFunctorAdd' C (2 * n : ℤ) (2 * m) (2 * (m + n : ℕ)) (by omega)).inv
  /-- `act n a` commutes with every shift `[i]`: `X[2n][i] ≅ X[i][2n]` carries `(act n a)_X[i]` to
  `(act n a)_{X[i]}` (graded centre; no sign, `2n` is even). -/
  act_shift_comm (n : ℕ) (a : P.weylInvariantsDegree (2 * n)) (i : ℤ) (X : C) :
    ((act n a).app X)⟦i⟧' ≫ (shiftFunctorComm C (2 * n : ℤ) i).hom.app X = (act n a).app (X⟦i⟧)

end RootPairing
