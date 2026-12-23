/-
The classical shadow theorems of Bonahon and Wong for representations of the Kauffman bracket
skein algebra.
-/
import Canon.AlgebraicTopology.EulerCharacteristic
import Canon.Skein.ClassicalShadow
import Canon.Surface.Basic
import Canon.Surface.Punctured
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Classical shadows and puncture invariants: the theorems of Bonahon and Wong

Statements about finite-dimensional irreducible representations of the Kauffman bracket skein
algebra of an oriented surface of finite type at a root of unity `A` with `A ^ N = -1`, `N` odd:
each has exactly one classical shadow, a character of the fundamental group in `SL₂(ℂ)`; small
loops around the punctures act by scalars, tied to the shadow by the Chebyshev polynomial `T_N`;
and every character with compatible numbers at the punctures arises in this way.

A surface of finite type is a space of type `(g, 0, p)` in the sense of `Surface.IsOfType`, with a
smooth structure and an orientation.  When the punctures are named, `S` is a punctured surface in
the sense of `Surface.IsPuncturedSurface`: it is given inside a closed surface `Sbar` by a map `ι`,
and the punctures are the points of `Sbar` outside the image of `ι`.
-/

open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- The classical shadow theorem of Bonahon and Wong, case `A ^ N = -1`.  Let `S` be an oriented
surface of finite type, `N` an odd number, and `A` a nonzero complex number such that `A ^ 2` is a
primitive `N`-th root of unity and `A ^ N = -1`.  Every irreducible representation of the
Kauffman bracket skein algebra of `S` on a finite-dimensional complex vector space has exactly
one classical shadow among the `SL₂(ℂ)`-characters of the fundamental group of `S`.

Catalogue: qt-thm-classical-shadow-of-an-irreducible-skein-algebra-representat
First proved or stated (we believe): Bonahon, Wong (2016), Representations of the Kauffman bracket skein algebra I: Invariants and miraculous cancellations. -/
theorem existsUnique_isClassicalShadow [T2Space S] (o : Manifold.Orientation I S) {g p : ℕ}
    (hS : Surface.IsOfType S g 0 p) (x₀ : S) (A : ℂˣ) {N : ℕ} (hN : Odd N)
    (hA : IsPrimitiveRoot ((A : ℂ) ^ 2) N) (hAN : (A : ℂ) ^ N = -1)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : SkeinModule (Skein.thickenedOrientation o) ℂ A →ₐ[ℂ] Module.End ℂ V)
    (hρ : Representation.IsIrreducible
      (ρ : SkeinModule (Skein.thickenedOrientation o) ℂ A →* Module.End ℂ V)) :
    ∃! r : CharacterVariety.characterSet (FundamentalGroup S x₀), IsClassicalShadow o A ρ r :=
  sorry

/-- The classical shadow theorem with puncture invariants.  Let `S` be an oriented surface of
finite type, the complement of finitely many points, its punctures, in a closed surface; let `N`
be odd and `A` a complex number with `A ^ N = -1` and `A ^ n ≠ -1` for `0 < n < N`.  For every
irreducible representation `ρ` of the Kauffman bracket skein algebra of `S` on a
finite-dimensional complex vector space: (1) `ρ` has exactly one classical shadow `r`; (2) at
each puncture `v` the small loops around `v` act by one scalar `q`, the puncture invariant; and
(3) `T_N (q)` is minus the trace of `r` on such a loop.

Catalogue: qt-thm-classical-shadow-and-puncture-invariants-of-an-irreducible-s
First proved or stated (we believe): Bonahon, Wong (2016), Representations of the Kauffman bracket skein algebra I: Invariants and miraculous cancellations. -/
theorem existsUnique_isClassicalShadow_and_isPunctureInvariant [T2Space S]
    (o : Manifold.Orientation I S)
    {Sbar : Type*} [TopologicalSpace Sbar] {g s : ℕ} (ι : S → Sbar)
    (hS : Surface.IsPuncturedSurface ι g s)
    (x₀ : S) (A : ℂˣ) {N : ℕ} (hN : Odd N) (hAN : (A : ℂ) ^ N = -1)
    (hmin : ∀ n : ℕ, 0 < n → n < N → (A : ℂ) ^ n ≠ -1)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : SkeinModule (Skein.thickenedOrientation o) ℂ A →ₐ[ℂ] Module.End ℂ V)
    (hρ : Representation.IsIrreducible
      (ρ : SkeinModule (Skein.thickenedOrientation o) ℂ A →* Module.End ℂ V)) :
    (∃! r : CharacterVariety.characterSet (FundamentalGroup S x₀), IsClassicalShadow o A ρ r) ∧
      ∀ v ∈ (Set.range ι)ᶜ, ∃ q : ℂ, IsPunctureInvariant o A ρ ι v q ∧
        ∀ r : CharacterVariety.characterSet (FundamentalGroup S x₀), IsClassicalShadow o A ρ r →
          ∀ γ : C(Circle, S), Function.Injective γ →
            Surface.IsPeripheralLoopAround (Set.range ι)ᶜ v (ι '' Set.range γ) →
            ∀ h : FundamentalGroup S x₀, FundamentalGroup.RepresentsLoop h γ →
              (Polynomial.Chebyshev.C ℂ N).eval q = -(r.1 h) :=
  sorry

/-- Realisation of classical shadows and puncture invariants.  Let `S` be an oriented surface of
finite type, the complement of finitely many punctures in a closed surface of genus `g`, of
negative Euler characteristic if there is a puncture; let `N` be odd and `A` a complex number
with `A ^ N = -1` and `A ^ n ≠ -1` for `0 < n < N`.  For every `SL₂(ℂ)`-character `r` of the
fundamental group of `S` and all complex numbers `p k`, one for each puncture `k`, such that
`T_N (p k)` is minus the trace of `r` on a small loop around `k`, there is an irreducible
representation of the Kauffman bracket skein algebra of `S` on a finite-dimensional complex
vector space whose classical shadow is `r` and whose puncture invariant at each `k` is `p k`.

Catalogue: qt-prop-realization-of-classical-shadow-and-puncture-invariants-bona
First proved or stated (we believe): Bonahon, Wong (2017), Representations of the Kauffman bracket skein algebra II: Punctured surfaces; Bonahon, Wong (2019), Representations of the Kauffman bracket skein algebra III: Closed surfaces and naturality; Frohman, Kania-Bartoszynska, Lê (2019), Unicity for representations of the Kauffman bracket skein algebra. -/
theorem exists_irreducible_isClassicalShadow_and_isPunctureInvariant [T2Space S]
    (o : Manifold.Orientation I S) {Sbar : Type*} [TopologicalSpace Sbar] {g s : ℕ}
    (ι : S → Sbar) (hS : Surface.IsPuncturedSurface ι g s)
    (hχ : (Set.range ι)ᶜ.Nonempty → AlgebraicTopology.eulerCharacteristic S < 0)
    (x₀ : S) (A : ℂˣ) {N : ℕ} (hN : Odd N) (hAN : (A : ℂ) ^ N = -1)
    (hmin : ∀ n : ℕ, 0 < n → n < N → (A : ℂ) ^ n ≠ -1)
    (r : CharacterVariety.characterSet (FundamentalGroup S x₀))
    (p : ↥(Set.range ι)ᶜ → ℂ)
    (hp : ∀ k : ↥(Set.range ι)ᶜ, ∃ γ : C(Circle, S), Function.Injective γ ∧
      Surface.IsPeripheralLoopAround (Set.range ι)ᶜ (k : Sbar) (ι '' Set.range γ) ∧
      ∃ h : FundamentalGroup S x₀, FundamentalGroup.RepresentsLoop h γ ∧
        (Polynomial.Chebyshev.C ℂ N).eval (p k) = -(r.1 h)) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
      (ρ : SkeinModule (Skein.thickenedOrientation o) ℂ A →ₐ[ℂ] Module.End ℂ V),
      Representation.IsIrreducible
          (ρ : SkeinModule (Skein.thickenedOrientation o) ℂ A →* Module.End ℂ V) ∧
        IsClassicalShadow o A ρ r ∧
        ∀ k : ↥(Set.range ι)ᶜ, IsPunctureInvariant o A ρ ι (k : Sbar) (p k) :=
  sorry

end Skein
