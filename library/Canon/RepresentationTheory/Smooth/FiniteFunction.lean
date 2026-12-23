import Canon.RepresentationTheory.Smooth.ParabolicInduction
import Canon.NumberTheory.Automorphic.FiniteFunction

noncomputable section

namespace MulAction

section Finite

variable (H X : Type*) [Group H] [MulAction H X]

/-- The representation of a group `H` on the complex-valued functions on an `H`-set `X` by
translation: `h ∈ H` sends `F` to its translate `x ↦ F(h⁻¹ • x)`.
See more: Casselman, *Introduction to the theory of admissible representations of p-adic reductive
groups*, §4.4, unnumbered (paragraph preceding Lemma 4.4.1).
Catalogue: nt-def-h-finite-function. -/
def translateRep : Representation ℂ H (X → ℂ) where
  toFun h := LinearMap.funLeft ℂ ℂ fun x : X => h⁻¹ • x
  map_one' := LinearMap.ext fun F => funext fun x => by
    simp [LinearMap.funLeft_apply]
  map_mul' g h := LinearMap.ext fun F => funext fun x => by
    simp [LinearMap.funLeft_apply, mul_smul]

/-- The `H`-finite functions on an `H`-set `X`: the `F : X → ℂ` whose translates
`x ↦ F(h⁻¹ • x)`, `h ∈ H`, span a finite-dimensional space of functions `X → ℂ`. `F` is
`H`-finite iff `F ∈ finiteFunctions H X`. Every function on a finite `X` (a finite orbit, say)
is `H`-finite.
See more: Casselman, *Introduction to the theory of admissible representations of p-adic reductive
groups*, §4.4, unnumbered (paragraph preceding Lemma 4.4.1).
Catalogue: nt-def-h-finite-function. -/
def finiteFunctions : Submodule ℂ (X → ℂ) :=
  Function.translationFinite (Set.range fun (h : H) (x : X) => h⁻¹ • x)

end Finite

section Eigencharacters

variable {H X : Type*} [CommGroup H] [MulAction H X]

/-- The characters associated to an `H`-finite function `F` on an `H`-set `X`, `H` commutative:
the characters `χ : H → ℂˣ` occurring as generalized eigencharacters of the action of `H` on the
finite-dimensional span `W` of the translates of `F`, i.e. those for which some nonzero `w ∈ W`
satisfies, for every `h ∈ H`, `(h - χ(h))^k w = 0` for some `k`. A nonzero eigenfunction,
`F(h⁻¹ • x) = χ(h) F(x)` for all `h`, `x`, has the single character `χ`; `F = 0` has none.
See more: Casselman, *Introduction to the theory of admissible representations of p-adic reductive
groups*, §4.4, unnumbered (paragraph preceding Lemma 4.4.1).
Catalogue: nt-def-generalized-eigencharacters-of-an-h-finite-function. -/
def genEigencharacters (F : finiteFunctions H X) : Set (H →* ℂˣ) :=
  {χ | Submodule.span ℂ (Set.range fun h => translateRep H X h F) ⊓
      ⨅ h, Module.End.maxGenEigenspace (translateRep H X h) (χ h : ℂ) ≠ ⊥}

end Eigencharacters

end MulAction
