/-
The torsion of a fundamental family of cells.
-/
import Canon.EulerStructure.Torsion

/-!
# The torsion of a fundamental family of cells

A fundamental family of cells in the maximal abelian covering of a finite CW complex consists of one
lift of every cell.  With a homology orientation it determines Turaev's torsion: a basis of the
twisted chain complex, and a sign that makes the torsion of this basis independent of the order and
of the orientations of the cells.  The torsion of an Euler structure is that of the families which
represent it.

## Main definitions

* `Published2.EulerStructure.IsFamilyTorsion hp φ f ω t`: the element `t` is the torsion of the
  fundamental family `f` with the homology orientation `ω`.
-/

universe u v

open AlgebraicTopology Topology Topology.CWComplex

namespace Published2.EulerStructure

variable {X E : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
  [Topology.CWComplex.Finite (Set.univ : Set X)] [TopologicalSpace E]
  [AddAction (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) E] {p : C(E, X)} {F : Type v} [Field F]

/-- The element `t` of the field `F` is the **torsion of the fundamental family** `f` of cells in
the maximal abelian covering `p : E → X` of a finite CW complex, for the ring homomorphism
`φ : ℤ[H₁(X)] → F` and the homology orientation `ω` of `X`.

Choose an order and orientations of the cells. The cells of `f` then form a basis of the complex
`F ⊗ C_*(E)`, a tensor product over `ℤ[H₁(X)]`. Let `t₀` be its torsion, or `0` if the complex is
not acyclic. The images of the cells form a basis `c` of the real chain complex `C_*(X; ℝ)`. Its
homology has a basis `h` that corresponds to a basis `h'` of `H_*(X; ℝ)` which determines `ω`. The
torsion is the product of `t₀` and the sign of the sign-refined torsion of `C_*(X; ℝ)` with the
bases `c` and `h`.

See more: turaev-surgery-formula-torsions-sw p.15
Convention: the source supposes that the Euler characteristic of `X` is zero; this is not assumed. -/
def IsFamilyTorsion (hp : IsMaximalAbelianCovering p)
    (φ : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) →+* F)
    (f : FundamentalFamily p) (ω : HomologyOrientation X) (t : F) : Prop :=
  ∃ (N : ℕ → ℕ) (ord : ∀ n, Fin (N n) ≃ cell (Set.univ : Set X) n)
    (ε : ∀ n, cell (Set.univ : Set X) n → ℤˣ) (t₀ : F)
    (c : ∀ n, Module.Basis (Fin (N n)) ℝ
      ((RelCWComplex.cellularChainComplexB ℝ (id : X → X) Set.univ).X n))
    (k : ℕ → ℕ)
    (h : ∀ n, Module.Basis (Fin (k n)) ℝ
      ((RelCWComplex.cellularChainComplexB ℝ (id : X → X) Set.univ).homology n))
    (h' : ∀ n, Module.Basis (Fin (k n)) ℝ (((singularHomologyFunctor (ModuleCat.{u} ℝ) n).obj
      (ModuleCat.of ℝ (ULift.{u} ℝ))).obj (TopCat.of X)))
    (d : ℕ),
    f.IsTorsion hp.1.toMultiplicative φ ε ord t₀ ∧
    (∀ n j, c n j = ((ε n (ord n j) : ℤ) : ℝ) •
      RelCWComplex.cellClass ℝ (id : X → X) Set.univ n (p.comp (f.lift n (ord n j)))) ∧
    (∀ n j, RelCWComplex.IsCellularRepresentative ℝ (id : X → X) n (h n j) (h' n j)) ∧
    ω.IsPositive h' ∧
    (∀ n, d < n → IsEmpty (cell (Set.univ : Set X) n)) ∧
    t = SignType.sign (Torsion.signRefinedTorsion d _ c h) * t₀

end Published2.EulerStructure
