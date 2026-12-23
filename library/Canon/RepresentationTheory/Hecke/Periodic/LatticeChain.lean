import Canon.RepresentationTheory.Hecke.Cells.Twisted
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.RingTheory.Length

noncomputable section

open CategoryTheory MonoidalCategory

universe v u

namespace Equiv.Perm

/-- Lusztig's `W̃`: the permutations `σ` of `ℤ` with `σ ρ_n = ρ_n σ`, `ρ_n(z) = z + n`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §1.12.
Catalogue: rt-con-extended-affine-symmetric-group. -/
def extendedAffineSymmetricGroup (n : ℕ) : Subgroup (Perm ℤ) :=
  Subgroup.centralizer {Equiv.addRight (n : ℤ)}

/-- Lusztig's `χ : W̃ → ℤ`, `χ(σ) = Σ_{k ∈ X} (σ(k) - k)` for the representatives `X = [0, n)`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §1.12.
Catalogue: rt-con-extended-affine-symmetric-group. -/
def displacementSum (n : ℕ) (σ : extendedAffineSymmetricGroup n) : ℤ :=
  ∑ k ∈ Finset.Ico (0 : ℤ) n, ((σ : Perm ℤ) k - k)

end Equiv.Perm

namespace Submodule

variable {O V : Type*} [CommRing O] [AddCommGroup V] [Module O V]

/-- `d_{ij} = dim(L'_i ∩ L_j / L'_i ∩ L_{j-1})` for chains `L_*, L'_*` of lattices, as the length
of the `O`-module `L'_i ∩ L_j / L'_i ∩ L_{j-1}`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §0.7, unnumbered, p. 8.
Catalogue: rt-con-periodic-permutation-attached-pair-lattice-chains. -/
def latticeChainIncidence (L L' : ℤ → Submodule O V) (i j : ℤ) : ℕ∞ :=
  Module.length O (↥(L' i ⊓ L j) ⧸ (L' i ⊓ L (j - 1)).comap (L' i ⊓ L j).subtype)

open Classical in
/-- The relative position `i ↦ a_i` of `(L_*, L'_*)`: `a_i` is the element of
`X_i ∖ X_{i-1}`, `X_i = {j | d_{ij} = 1}` (`a_i = i` if there is none).
See more: Lusztig, *Hecke algebras with unequal parameters*, §0.7, unnumbered, p. 8.
Catalogue: rt-con-periodic-permutation-attached-pair-lattice-chains. -/
def latticeChainRelPos (L L' : ℤ → Submodule O V) (i : ℤ) : ℤ :=
  if h : ∃ j, latticeChainIncidence L L' i j = 1 ∧ latticeChainIncidence L L' (i - 1) j ≠ 1 then
    h.choose
  else i

end Submodule

namespace UniversalEnvelopingAlgebra

variable {k h : Type*} [CommRing k] [LieRing h] [LieAlgebra k h] [IsLieAbelian h]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Evaluation `ϕ_μ : U(𝔥) → k` at `μ ∈ 𝔥*` (`𝔥` abelian, so `μ` is a Lie algebra map to `k`):
`U(𝔥)` read as polynomial functions on `𝔥*`.
See more: milicic-localization-book, §1, unnumbered (p. 20, prose).
Catalogue: rt-def-ideal-i-u-determined. -/
def evalAt (μ : Module.Dual k h) : UniversalEnvelopingAlgebra k h →ₐ[k] k :=
  lift k
    { (μ : h →ₗ[k] k) with
      map_lie' := fun {x y} ↦ by
        rw [LinearMap.toFun_eq_coe, trivial_lie_zero, map_zero, Ring.lie_def, mul_comm,
          sub_self] }

/-- `I_λ ⊂ U(𝔥)`, the kernel of evaluation at `λ + ρ`.
See more: milicic-localization-book, §1, unnumbered (p. 20, prose).
Catalogue: rt-def-ideal-i-u-determined. -/
def cartanIdeal (ρ l : Module.Dual k h) : Ideal (UniversalEnvelopingAlgebra k h) :=
  RingHom.ker (evalAt (l + ρ))

end UniversalEnvelopingAlgebra

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The product `(A ⊗ A', φ ⊗ φ')` of algebras `φ : A^♯ → A` of an oplax monoidal endofunctor `♯`,
`φ ⊗ φ'` read through `δ : (A ⊗ A')^♯ → A^♯ ⊗ A'^♯` (Lusztig's `(MM', φ ⊗ φ')`).
See more: Lusztig, *Hecke algebras with unequal parameters*, §16.7, unnumbered, p. 70.
Catalogue: rt-con-associative-o-algebra-structure-k. -/
def Endofunctor.Algebra.tensor {F : C ⥤ C} [F.OplaxMonoidal] (X Y : Endofunctor.Algebra F) :
    Endofunctor.Algebra F :=
  ⟨X.a ⊗ Y.a, Functor.OplaxMonoidal.δ F X.a Y.a ≫ (X.str ⊗ₘ Y.str)⟩

namespace PeriodicFunctor

variable {n : ℕ} (P : PeriodicFunctor C n) [P.functor.OplaxMonoidal] (k : Type*) [CommRing k]

/-- The `O`-bilinear product `[M, φ][M', φ'] = [MM', φ ⊗ φ']` on the free `O`-module on `C^♯`
(`O = ℤ[μ_n]`), for `♯` whose product preserves `C^♯` (`hP`); `K^♯(C)` is its quotient.
See more: Lusztig, *Hecke algebras with unequal parameters*, §16.7, unnumbered, p. 70.
Catalogue: rt-con-associative-o-algebra-structure-k. -/
def twistedMul (hP : ∀ X Y : P.Twisted, P.IsTwisted (X.obj.tensor Y.obj)) :
    (P.Twisted →₀ rootsOfUnitySubring k n) →ₗ[rootsOfUnitySubring k n]
      (P.Twisted →₀ rootsOfUnitySubring k n) →ₗ[rootsOfUnitySubring k n]
        (P.Twisted →₀ rootsOfUnitySubring k n) :=
  Finsupp.linearCombination _ fun X ↦ Finsupp.linearCombination _ fun Y ↦
    Finsupp.single (⟨X.obj.tensor Y.obj, hP X Y⟩ : P.Twisted) 1

end PeriodicFunctor

end CategoryTheory
