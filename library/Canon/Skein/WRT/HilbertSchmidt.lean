import Canon.Skein.CharacterVariety.Universal
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.CategoryTheory.SingleObj
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup

noncomputable section

open CategoryTheory Module

namespace LinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- The normalised Hilbert–Schmidt norm `‖T‖_HS = ((dim E)⁻¹ tr(T T*))^{1/2}` of an operator on a
finite-dimensional complex Hermitian space (`0` on the zero space). The source displays the square
without the root; the root is what its estimate `‖Op_k(f)‖²_HS = …` uses (module docstring).
See more: charles-marche-multicurves, §1.4, unnumbered, prose.
Catalogue: qt-def-normalized-hilbert-schmidt-norm. -/
def normalizedHSNorm (T : E →ₗ[ℂ] E) : ℝ :=
  Real.sqrt ((finrank ℂ E : ℝ)⁻¹ * (trace ℂ E (T ∘ₗ adjoint T)).re)

/-- The filtration `O(ℓ)` of sequences `(T_k) ∈ ∏_k End(V_k)`: `‖T_k‖_HS ≤ C k^{-ℓ}` for some `C`
and every `k ≥ 2` (the source's index range; `T_0`, `T_1` are unconstrained). `O(0)` is the space
of sequences of bounded Hilbert–Schmidt norm. The source's `V_k` is `V_k(Σ)`.
See more: charles-marche-multicurves, §1.4, unnumbered, prose.
Catalogue: qt-def-filtration-o-on-bounded-sequences-of-operators. -/
def hsFiltration (V : ℕ → Type*) [∀ k, NormedAddCommGroup (V k)] [∀ k, InnerProductSpace ℂ (V k)]
    [∀ k, FiniteDimensional ℂ (V k)] (ℓ : ℕ) : Set ((k : ℕ) → V k →ₗ[ℂ] V k) :=
  {T | ∃ C : ℝ, ∀ k, 2 ≤ k → normalizedHSNorm (T k) ≤ C * ((k : ℝ) ^ ℓ)⁻¹}

end LinearMap

namespace Skein

/-- A flat Hermitian rank-2 bundle `E` over `X` with a flat unitary section `θ` of `∧²E`, as its
parallel transport in unitary frames `(e₁, e₂)` of the fibres with `e₁ ∧ e₂ = θ`: a functor from
the fundamental groupoid of `X` to `SU(2)` viewed as a one-object groupoid (`p ↦ g_p`, transport
along `p`). Its morphisms (natural transformations) are families of elements of `SU(2)`, one at
each point, compatible with the transport along every path.
See more: charles-marche-multicurves, §3, unnumbered, prose.
Catalogue: qt-def-moduli-space-m-of-flat-hermitian-bundles-with-a-volume-secti. -/
abbrev FlatSU2Bundle (X : Type*) [TopologicalSpace X] : Type _ :=
  FundamentalGroupoid X ⥤ SingleObj (Matrix.specialUnitaryGroup (Fin 2) ℂ)

/-- The moduli space `M(Σ)`: isomorphism classes of pairs `(E, θ)` of a flat Hermitian rank-2
bundle and a flat unitary volume section, an isomorphism being an isomorphism of the
corresponding transport functors in `FlatSU2Bundle X`. Wider than the source: any space `X`, not
only an oriented compact surface.
See more: charles-marche-multicurves, §3, unnumbered, prose.
Catalogue: qt-def-moduli-space-m-of-flat-hermitian-bundles-with-a-volume-secti. -/
abbrev FlatSU2Moduli (X : Type*) [TopologicalSpace X] : Type _ :=
  Quotient (isIsomorphicSetoid (FlatSU2Bundle X))

/-- The holonomy `g_p` of `(E, θ)` along a path `p` from `x` to `y`: the transport `E_x → E_y` in
the chosen unitary volume frames, as a `2 × 2` matrix (for a loop, a unitary automorphism of `E_x`
preserving `θ_x`).
See more: charles-marche-multicurves, §3, unnumbered, prose.
Catalogue: qt-def-trace-angle-coordinate-associated-to-a-simple-closed-curve-a. -/
def FlatSU2Bundle.holonomy {X : Type*} [TopologicalSpace X] (E : FlatSU2Bundle X) {x y : X}
    (p : Path x y) : Matrix (Fin 2) (Fin 2) ℂ :=
  Subtype.val (E.map (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p)))

/-- The angle function `a_C(E, θ) = arccos(½ tr g_x) ∈ [0, π]` of an oriented closed curve
`C : S¹ → X` with basepoint `x = C(1)`, `g_x` the holonomy of `E` around `C`; it is well defined on
isomorphism classes (conjugate holonomies have equal traces). Wider than the source: `C` need not
be simple and `X` need not be a surface.
See more: charles-marche-multicurves, §3, unnumbered, prose.
Catalogue: qt-def-trace-angle-coordinate-associated-to-a-simple-closed-curve-a. -/
def traceAngle {X : Type} [TopologicalSpace X] (C : C(Circle, X)) : FlatSU2Moduli X → ℝ :=
  Quotient.lift (fun E : FlatSU2Bundle X =>
      Real.arccos ((E.holonomy (Canon.Skein.loopPath C)).trace.re / 2)) <| by
    rintro E F ⟨η⟩
    have h := NatIso.naturality_2 η
      (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (Canon.Skein.loopPath C)))
    have h₃ := η.inv_hom_id_app (FundamentalGroupoid.mk (C 1))
    simp only [SingleObj.comp_as_mul, SingleObj.id_as_one] at h h₃
    simp only [FlatSU2Bundle.holonomy]
    rw [← h, Submonoid.coe_mul, Submonoid.coe_mul, Matrix.trace_mul_cycle, ← Submonoid.coe_mul, h₃,
      Submonoid.coe_one, Matrix.one_mul]

end Skein
