/-
The Yang-Lee category and the Yang-Lee string-net model: statements.
-/
import Canon.FusionRules.SmallRank
import Canon.TensorCat.ModularTensorCategory
import Canon.TensorCat.RibbonEquivalence
import Canon.TensorCat.UnitaryRibbon
import Canon.YangLee.Category
import Canon.YangLee.StringNet
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Galois conjugates of Fibonacci anyons: statements
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorCat

universe v u

namespace YangLee

/-- The Yang-Lee category is a modular category that is not unitary.  Let `σ` be a field
endomorphism of `ℂ` with `σ √5 = -√5`.  The Fibonacci category and its conjugate by `σ` have
duals, and for every choice of these: both are modular tensor categories with the fusion rules
`τ ⊗ τ = 1 ⊕ τ`; Fibonacci has `d_τ = φ` and `θ_τ = e^{4πi/5}`; the unnormalised S-matrix and the
twists of the conjugate are the images under `σ` of those of Fibonacci, so that `d_τ = (1 - √5)/2`
and `θ_τ = σ (e^{4πi/5})` is one of `e^{±2πi/5}`; for square roots `D`, `D'` of the two global
dimensions the normalised S-matrices differ, apart from `σ`, by the sign `ε` with `σ D = ε D'`;
and the conjugate is not ribbon equivalent to any unitary modular tensor category.

Catalogue: qt-thm-w-the-yanglee-category-is-a-non-unitary-modular-ca
Convention: the presentation of Fibonacci is the one of `YangLee.FibonacciConjugate` at the identity; `σ` need not be surjective, a field automorphism being a case.
First proved or stated (we believe): Standard. -/
theorem yangLee_category_nonunitary_modular (σ : ℂ →+* ℂ)
    (hσ : σ ((√5 : ℝ) : ℂ) = -((√5 : ℝ) : ℂ)) :
    Nonempty (RightRigidCategory (FibonacciConjugate (RingHom.id ℂ)).Obj) ∧
    Nonempty (RightRigidCategory (FibonacciConjugate σ).Obj) ∧
    ∀ (_ : RightRigidCategory (FibonacciConjugate (RingHom.id ℂ)).Obj)
      (_ : RightRigidCategory (FibonacciConjugate σ).Obj),
      (IsModularTensorCategory ℂ (FibonacciConjugate.twist (RingHom.id ℂ)) ∧
        HasFusionRules ℂ FusionRules.fibonacci (FibonacciConjugate.label (RingHom.id ℂ))) ∧
      (IsModularTensorCategory ℂ (FibonacciConjugate.twist σ) ∧
        HasFusionRules ℂ FusionRules.fibonacci (FibonacciConjugate.label σ)) ∧
      (ribbonScalarDim ℂ (FibonacciConjugate.twist (RingHom.id ℂ))
          (FibonacciConjugate.label (RingHom.id ℂ) 1) = (Real.goldenRatio : ℂ) ∧
        twistScalar ℂ (FibonacciConjugate.twist (RingHom.id ℂ))
          (FibonacciConjugate.label (RingHom.id ℂ) 1) =
            Complex.exp (4 * Real.pi * Complex.I / 5)) ∧
      (∀ i j : Fin 2,
        sMatrix ℂ (FibonacciConjugate.twist σ) (SimpleClass.mk (FibonacciConjugate.label σ i))
            (SimpleClass.mk (FibonacciConjugate.label σ j)) =
          σ (sMatrix ℂ (FibonacciConjugate.twist (RingHom.id ℂ))
            (SimpleClass.mk (FibonacciConjugate.label (RingHom.id ℂ) i))
            (SimpleClass.mk (FibonacciConjugate.label (RingHom.id ℂ) j)))) ∧
      (∀ i : Fin 2,
        twistScalar ℂ (FibonacciConjugate.twist σ) (FibonacciConjugate.label σ i) =
          σ (twistScalar ℂ (FibonacciConjugate.twist (RingHom.id ℂ))
            (FibonacciConjugate.label (RingHom.id ℂ) i))) ∧
      (twistScalar ℂ (FibonacciConjugate.twist σ) (FibonacciConjugate.label σ 0) = 1 ∧
        ribbonScalarDim ℂ (FibonacciConjugate.twist σ) (FibonacciConjugate.label σ 1) =
          (((1 - √5) / 2 : ℝ) : ℂ) ∧
        twistScalar ℂ (FibonacciConjugate.twist σ) (FibonacciConjugate.label σ 1) =
          σ (Complex.exp (4 * Real.pi * Complex.I / 5)) ∧
        (σ (Complex.exp (4 * Real.pi * Complex.I / 5)) =
            Complex.exp (2 * Real.pi * Complex.I / 5) ∨
          σ (Complex.exp (4 * Real.pi * Complex.I / 5)) =
            Complex.exp (-(2 * Real.pi * Complex.I / 5)))) ∧
      (∀ D D' : ℂ, D ^ 2 = premodularDim ℂ (FibonacciConjugate.twist (RingHom.id ℂ)) →
        D' ^ 2 = premodularDim ℂ (FibonacciConjugate.twist σ) →
        ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ σ D = ε * D' ∧ ∀ i j : Fin 2,
          sMatrix ℂ (FibonacciConjugate.twist σ) (SimpleClass.mk (FibonacciConjugate.label σ i))
              (SimpleClass.mk (FibonacciConjugate.label σ j)) / D' =
            ε * σ (sMatrix ℂ (FibonacciConjugate.twist (RingHom.id ℂ))
              (SimpleClass.mk (FibonacciConjugate.label (RingHom.id ℂ) i))
              (SimpleClass.mk (FibonacciConjugate.label (RingHom.id ℂ) j)) / D)) ∧
      ∀ (E : Type u) [Category.{v} E] [Preadditive E] [Linear ℂ E] [MonoidalCategory E]
        [BraidedCategory E] [RightRigidCategory E] [DaggerCategory E] (θ : 𝟭 E ≅ 𝟭 E),
        IsUnitaryRibbon θ → IsModularTensorCategory ℂ θ →
          ¬ IsRibbonEquivalent ℂ (FibonacciConjugate.twist σ) θ :=
  sorry

open StringNet in
/-- The Yang-Lee string-net Hamiltonian is gapped and not Hermitian.  On the honeycomb torus of
`L × L` plaquettes, `L ≥ 3`, take `s = i φ^{-1/2}`, so `d = s² = -1/φ`.  The operators `B_p` are
pairwise commuting idempotents, `H = -∑_p B_p`, the Hamiltonian of unit coupling lowered by `L²`, is
diagonalisable with eigenvalues among
`-L², …, -1, 0`, and `-L²` is an eigenvalue whose eigenspace has dimension `4`, the dimension of
the ground space of the Fibonacci model, `s = √φ`; every other eigenvalue lies at least `1` above
it; and neither a `B_p` nor `H` is Hermitian.

Catalogue: qt-thm-w-yanglee-string-net-hamiltonian-is-gapped-but-not
Convention: the energy is the source's minus the number of plaquettes; the ground space of the Fibonacci Hamiltonian is its eigenspace for `-L²`, the least value that its eigenvalues can take, which is stated too.
First proved or stated (we believe): Freedman, Gukelberger, Hastings, Trebst, Troyer, Wang (2011), Galois Conjugates of Topological Phases. -/
theorem yangLee_stringNet_gapped_not_hermitian (L : ℕ) [NeZero L] (hL : 3 ≤ L) (s : ℂ)
    (hs : s = Complex.I * (((√Real.goldenRatio)⁻¹ : ℝ) : ℂ)) :
    let H : ℂ → Module.End ℂ (EuclideanSpace ℂ (Labelling L)) :=
      fun t => hamiltonian 1 t - ((L : ℂ) ^ 2) • 1
    ((∀ p : ZMod L × ZMod L, IsIdempotentElem (plaquetteOperator s p)) ∧
      (∀ p q : ZMod L × ZMod L, Commute (plaquetteOperator s p) (plaquetteOperator s q)) ∧
      (⨆ μ : ℂ, Module.End.eigenspace (H s) μ) = ⊤ ∧
      (∀ μ : ℂ, Module.End.HasEigenvalue (H s) μ →
        ∃ k : ℕ, k ≤ L ^ 2 ∧ μ = -(k : ℂ)) ∧
      Module.End.HasEigenvalue (H s) (-(L : ℂ) ^ 2) ∧
      Module.finrank ℂ (Module.End.eigenspace (H s) (-(L : ℂ) ^ 2)) = 4 ∧
      (Module.finrank ℂ (Module.End.eigenspace
          (H ((√Real.goldenRatio : ℝ) : ℂ)) (-(L : ℂ) ^ 2)) = 4 ∧
        ∀ μ : ℂ, Module.End.HasEigenvalue (H ((√Real.goldenRatio : ℝ) : ℂ)) μ →
          -(L : ℝ) ^ 2 ≤ μ.re) ∧
      ∀ μ : ℂ, Module.End.HasEigenvalue (H s) μ → μ ≠ -(L : ℂ) ^ 2 →
        1 ≤ μ.re + (L : ℝ) ^ 2) ∧
    (∀ p : ZMod L × ZMod L, ¬ (plaquetteOperator s p).IsSymmetric) ∧
      ¬ (H s).IsSymmetric :=
  sorry

end YangLee

end
