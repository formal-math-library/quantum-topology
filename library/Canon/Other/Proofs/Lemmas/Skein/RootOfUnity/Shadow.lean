import Canon.Other.Proofs.CharacterVariety.Basic
import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.CentralCurve
import Canon.Other.Proofs.Skein.LoopClass
import Canon.Other.Proofs.Skein.SkeinModule.Map
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Functionals on a skein module with a given classical shadow

At a primitive root of unity of order `2 N`, `N` odd, the knots threaded with `T_N` act on the
skein module of a three-manifold through the functions on its characters. A linear functional has
the shadow `χ` when beside every link a knot so threaded multiplies it by minus the value of `χ`
at the knot. The existence of non-zero ones at all characters bounds the dimension of the skein
module from below by the number of characters.
-/

noncomputable section

open Polynomial
open scoped Manifold ContDiff

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {A : ℂˣ} {x₀ : M}

/-- The linear functional `φ` has the shadow `χ` along the map `f` to a space with base point: a
knot threaded with `T_N` beside any link multiplies its value by minus the value of `χ` at a class
of the image of the knot. With an inclusion for `f` this needs no base point or connectedness in
the source. -/
def HasShadowAlong {X : Type*} [TopologicalSpace X] {y₀ : X} (f : M → X) (N : ℕ)
    (χ : FundamentalGroup X y₀ → ℂ) (φ : SkeinModule o ℂ A →ₗ[ℂ] ℂ) : Prop :=
  ∀ (L K : FramedLink I M) (hd : Disjoint L.image K.image) (hK : K.numComponents = 1)
    (g : FundamentalGroup X y₀), LoopRepresents (f ∘ K.curve ⟨0, by omega⟩) g →
    φ (SkeinModule.threadBeside o A (Chebyshev.C ℂ (N : ℤ)) L K hd) =
      -χ g * φ (SkeinModule.mk o ℂ A L)

/-- The linear functional `φ` has the shadow `χ`: a knot threaded with `T_N` beside any link
multiplies its value by minus the value of `χ` at a class of the knot. -/
def HasShadow (N : ℕ) (χ : FundamentalGroup M x₀ → ℂ) (φ : SkeinModule o ℂ A →ₗ[ℂ] ℂ) : Prop :=
  HasShadowAlong id N χ φ

variable (o A x₀)

/-- The characters that are shadows of non-zero functionals. -/
def shadowSupport (N : ℕ) : Set (FundamentalGroup M x₀ → ℂ) :=
  {χ | χ ∈ CharacterVariety.characterVariety (FundamentalGroup M x₀) ∧
    ∃ φ : SkeinModule o ℂ A →ₗ[ℂ] ℂ, φ ≠ 0 ∧ HasShadow N χ φ}

end Canon.Skein
