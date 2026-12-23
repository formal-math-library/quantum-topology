import Canon.Topology.Knot.Kontsevich.Morse
import Canon.Topology.Knot.Kontsevich.QTangle
import Canon.Topology.Knot.FiniteType.ChordDiagram.Bialgebra
import Canon.Topology.Knot.Kontsevich.FramedTangle
import Canon.Topology.Knot.Tangle.MorseBead
import Canon.Topology.Knot.FiniteType.JacobiDiagram.Pairing
import Mathlib.Algebra.MvPolynomial.Derivation

noncomputable section
open JacobiDiagram (HalfEdge)
open scoped TensorProduct

/-- The isolated-chord relations of `C(X)`: the classes of the diagrams with an isolated chord.
See more: bar-natan-vassiliev-invariants, §4.3.2, unnumbered.
Catalogue: qt-def-a-c-k-a-b-diagrams-on-a-slice-of-k. -/
def TangleJacobiSpace.isolatedChordSpan (R : Type*) [CommRing R] (X : TangleSkeleton) :
    Submodule R (TangleJacobiSpace R X) :=
  Submodule.span R ((fun D => Submodule.Quotient.mk (Finsupp.single D 1)) ''
    {D : TangleJacobiDiagram X | D.1.HasIsolatedChord})

/-- `A_C^{K,[a,b]}` for `X` the skeleton of the slice `K ∩ (ℂ × [a, b])`
(`KontsevichCarriers.SliceTangle.IsSliceOf`): the diagrams on `X`, every component meeting `X`,
modulo STU and the isolated chords.
See more: bar-natan-vassiliev-invariants, §4.3.2, unnumbered.
Catalogue: qt-def-a-c-k-a-b-diagrams-on-a-slice-of-k. -/
abbrev SliceJacobiSpace (R : Type*) [CommRing R] (X : TangleSkeleton) : Type _ :=
  TangleJacobiSpace R X ⧸ TangleJacobiSpace.isolatedChordSpan R X

/-- A chord diagram of degree `n` read as a Jacobi diagram: `A_n(X) → A(X)` on generators.
See more: bar-natan-le-thurston-wheels, §3.1, unnumbered.
See more: cdm-vassiliev-book, §9.1.3, p. 263, prose.
Catalogue: qt-con-framed-kontsevich-integral. -/
def JacobiSpace.ofChords (R : Type*) [CommRing R] (X : TangleSkeleton) (n : ℕ) :
    (X.ChordGenerator n →₀ R) →ₗ[R] JacobiSpace R X Empty :=
  Submodule.mkQ _ ∘ₗ Finsupp.lmapDomain R R Subtype.val

/-- `A_n(X) → Aₙ(X)`, chords modulo 4T to Jacobi diagrams modulo STU: a 4T relator
`D₁ - D₂ - D₃ + D₄` is the difference of the STU relators of `S ≅ S'`.
See more: bar-natan-le-thurston-wheels, §3.1, unnumbered.
See more: cdm-vassiliev-book, §9.1.3, p. 263, prose.
Catalogue: qt-con-framed-kontsevich-integral. -/
def JacobiSpace.ofChordModule (R : Type*) [CommRing R] (X : TangleSkeleton) (n : ℕ) :
    X.ChordModule R n →ₗ[R] JacobiSpace.gradedPart R X Empty n :=
  Submodule.liftQ _ ((ofChords R X n).codRestrict _ fun x => by
    induction x using Finsupp.induction_linear with
    | zero => simp only [map_zero, zero_mem]
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | single D c =>
      rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single, map_smul]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨D.1, D.2.2, ?_⟩)
      simp only [ofChords, LinearMap.coe_comp, Function.comp_apply, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single, Submodule.mkQ_apply]) (by
    rw [LinearMap.ker_codRestrict]
    refine Submodule.span_le.2 ?_
    have key : ∀ r : JacobiDiagram X Empty →₀ R, JacobiDiagram.Relator R true r →
        r ∈ Submodule.span R {r | JacobiDiagram.Relator R true r} := fun r h =>
      Submodule.subset_span h
    rintro x (⟨D, D', hD, rfl⟩ | ⟨D, ⟨-, -, -, -, S, S', hS, h₁, h₂⟩, rfl⟩) <;>
      simp only [SetLike.mem_coe, LinearMap.mem_ker, ofChords, LinearMap.coe_comp,
        Function.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
        Finsupp.lmapDomain_apply, Finsupp.mapDomain_add, Finsupp.mapDomain_sub,
        Finsupp.mapDomain_single]
    · exact key _ (.iso hD)
    · rw [show Finsupp.single (D 0).1 (1 : R) - .single (D 1).1 1 - .single (D 2).1 1 +
          .single (D 3).1 1 = (.single S' 1 - .single (D 2).1 1 + .single (D 3).1 1) -
          (.single S 1 - .single (D 0).1 1 + .single (D 1).1 1) + (.single S 1 - .single S' 1)
          by abel]
      exact add_mem (sub_mem (key _ (.stu h₂)) (key _ (.stu h₁))) (key _ (.iso hS)))

open Classical in
/-- A diagram on the wire `z` with no leg left, its labels forgotten (`0` if it has legs).
See more: bar-natan-le-thurston-wheels, §4.2, unnumbered.
Catalogue: qt-con-the-map-b-a. -/
def JacobiDiagram.legFreePart : (JacobiDiagram (.twist 1) (Option Empty) →₀ ℂ) →ₗ[ℂ]
    (JacobiDiagram (.twist 1) Empty →₀ ℂ) :=
  Finsupp.linearCombination ℂ fun D => if D.legIndices none = ∅ then JacobiDiagram.transport ℂ
    (fun | .inner v k => .inner v k | .foot j t => .foot j t | .leg _ _ => .inner 0 0) D else 0

namespace LieAlgebra
variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [LieRing L] [LieAlgebra ℂ L]
  (b : Module.Basis ι ℂ L)

/-- The action of `x ∈ 𝔤` on `S(𝔤)`: the derivation extending `ad_x`.
See more: bar-natan-le-thurston-wheels, §4.6, p.22-23, prose (unnumbered).
Catalogue: qt-con-the-tensor-j-w-g-h-z-x. -/
def polynomialAdjoint (x : L) : Derivation ℂ (MvPolynomial ι ℂ) (MvPolynomial ι ℂ) :=
  MvPolynomial.mkDerivation ℂ fun i => ∑ j, b.repr ⁅x, b i⁆ j • MvPolynomial.X j

/-- The span of the `x · s`, `x ∈ 𝔤`, `s ∈ S(𝔤)`.
See more: bar-natan-le-thurston-wheels, §4.6, p.22-23, prose (unnumbered).
Catalogue: qt-con-the-tensor-j-w-g-h-z-x. -/
def polynomialCoinvariantRel : Submodule ℂ (MvPolynomial ι ℂ) :=
  Submodule.span ℂ (⋃ x : L, Set.range (polynomialAdjoint b x))

/-- The coinvariants `S(𝔤)_𝔤` of the adjoint action.
See more: bar-natan-le-thurston-wheels, §4.6, p.22-23, prose (unnumbered).
Catalogue: qt-con-the-tensor-j-w-g-h-z-x. -/
abbrev PolynomialCoinvariants : Type _ := MvPolynomial ι ℂ ⧸ polynomialCoinvariantRel b

/-- The invariants `S(𝔤)^𝔤`. Lie algebras over ℂ with a finite basis, S(𝔤) read as ℂ[Xᵢ]; the
super case is not rendered.
See more: bar-natan-le-thurston-wheels, §4.6, p.23, prose (unnumbered).
Catalogue: qt-con-the-map-w-j. -/
def polynomialInvariants : Submodule ℂ (MvPolynomial ι ℂ) :=
  ⨅ x : L, LinearMap.ker (polynomialAdjoint b x).toLinearMap

/-- `⟨·, s⟩` for a bilinear form `B`: `⟨p, s⟩ = ∑_α α! pα (s ∘ G)α`, `G_{ji} = B(b_j, b_i)`, so
that `⟨Xᵢ, Xⱼ⟩ = B(bⱼ, bᵢ)` and `⟨x₁⋯xₖ, y₁⋯yₖ⟩ = ∑_σ ∏ B(y_{σ l}, xₗ)` (`s` in the first slot of
`B`); the α! normalisation is not printed. Lie algebras over ℂ with a finite basis, S(𝔤) read as
ℂ[Xᵢ]; the super case is not rendered.
See more: bar-natan-le-thurston-wheels, §4.6, p.23, prose (unnumbered).
Catalogue: qt-con-the-map-w-j. -/
def symmetricPairing (B : LinearMap.BilinForm ℂ L) (s : MvPolynomial ι ℂ) :
    MvPolynomial ι ℂ →ₗ[ℂ] ℂ :=
  let r := MvPolynomial.aeval (fun j => ∑ i, B (b j) (b i) • MvPolynomial.X i) s
  ∑ α ∈ r.support, ((α.prod fun _ k => (k.factorial : ℂ)) * r.coeff α) • MvPolynomial.lcoeff ℂ α

end LieAlgebra
