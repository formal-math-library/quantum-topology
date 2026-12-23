/-
Asymptotic faithfulness of the quantum SU(2) representations of mapping class groups: statements.
-/
import Canon.QuantumRep.Basic
import Canon.Skein.Algebra
import Canon.Skein.FormalParameter
import Canon.Surface.ClosedOriented
import Canon.Surface.Hyperelliptic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Asymptotic faithfulness of the quantum SU(2) representations

Each quantum representation of the mapping class group of a closed surface has a large kernel,
since Dehn twists act with finite order.  Freedman, Walker and Wang proved that the quantum
SU(2) representations, taken together, nevertheless detect every mapping class outside the
centre.  Charles and Marché observed a local form: a diffeomorphism that moves a class of the
skein module of the thickened surface over formal power series is detected at all large levels.
This file states both results for closed surfaces.

The SU(2) theory at level `r` is the theory at a primitive `4r`-th root of unity `A`.  The
projective action of a mapping class `φ` is recorded by `QuantumRep.rep`, its conjugation
action on operators, which is the identity exactly when `φ` acts by a scalar.
-/

open scoped Manifold ContDiff

namespace QuantumRep

/-- **Theorem of Freedman, Walker and Wang.**  Let `S` be a closed connected oriented surface
of genus `g` and `Γ` its mapping class group.  For `r ≥ 3` and a primitive `4r`-th root of
unity `A`, a mapping class lies in the kernel of the quantum representation at `A` when it
acts by a scalar.

* Every central element of `Γ` lies in the kernel at every such `r` and `A`.
* For every `h` in `Γ` outside the centre there is `r₀` such that `h` is outside the kernel
  at every primitive `4r`-th root of unity with `r ≥ r₀`.
* Let `𝒜` be an infinite set of such roots of unity, for instance one primitive `4r`-th root
  for each `r ≥ 3`.  Then the mapping classes lying in the kernel at every `A` in `𝒜` are
  exactly the central ones: the representations at the roots in `𝒜` are asymptotically
  faithful modulo the centre.
* In genus `0` and in genus at least `3` the centre of `Γ` is trivial.  In genus `1` and `2`
  some mapping class is a hyperelliptic involution (in genus `1`, the elliptic involution), and
  every such class has order two and generates the centre.

Catalogue: qt-thm-freedman-walker-wang-asymptotic-faithfulness-theorem
First proved or stated (we believe): Freedman, Walker, Wang (2002), Quantum SU(2) faithfully detects mapping class groups modulo center.
See more: freedman-walker-wang p.3
Convention: `rep … φ` is the conjugation by `ρ_A(φ)` on `End V_A(Σ)`, which the curve operators `T_α` span and `QuantumRep.OperatorSpace` presents; so `ρ_A(φ)` is a scalar iff it is `1`. Kernels meet over any infinite set `𝒜` of such roots, e.g. one per level; the centre is given in every genus. -/
theorem asymptotic_faithfulness
    {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] [T2Space S] {g : ℕ} (Sg : Surface.ClosedOriented S g) :
    (∀ r : ℕ, 3 ≤ r → ∀ A : ℂˣ, IsPrimitiveRoot A (4 * r) →
      ∀ φ ∈ Subgroup.center (Surface.Mod Sg.orientation (∅ : Set S)),
        rep Sg.orientation ∅ A 0 0 φ = 1) ∧
    (∀ h : Surface.Mod Sg.orientation (∅ : Set S),
      h ∉ Subgroup.center (Surface.Mod Sg.orientation (∅ : Set S)) →
        ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ A : ℂˣ, IsPrimitiveRoot A (4 * r) →
          rep Sg.orientation ∅ A 0 0 h ≠ 1) ∧
    (∀ 𝒜 : Set ℂˣ, 𝒜.Infinite → (∀ A ∈ 𝒜, ∃ r : ℕ, 3 ≤ r ∧ IsPrimitiveRoot A (4 * r)) →
      ∀ φ : Surface.Mod Sg.orientation (∅ : Set S),
        (∀ A ∈ 𝒜, rep Sg.orientation ∅ A 0 0 φ = 1) ↔
          φ ∈ Subgroup.center (Surface.Mod Sg.orientation (∅ : Set S))) ∧
    (g = 0 ∨ 3 ≤ g → Subgroup.center (Surface.Mod Sg.orientation (∅ : Set S)) = ⊥) ∧
    (g = 1 ∨ g = 2 →
      (∃ ι : Surface.Mod Sg.orientation (∅ : Set S), Surface.IsHyperellipticInvolution Sg ι) ∧
      ∀ ι : Surface.Mod Sg.orientation (∅ : Set S), Surface.IsHyperellipticInvolution Sg ι →
        orderOf ι = 2 ∧
          Subgroup.center (Surface.Mod Sg.orientation (∅ : Set S)) = Subgroup.zpowers ι) :=
  sorry

/-- **Asymptotic faithfulness, local form** (Charles and Marché, after Marché and
Narimannejad).  Let `S` be a closed oriented surface: a compact surface without boundary, with an
orientation; it need not be connected.  Let `f` be an orientation-preserving diffeomorphism of
`S`.  Consider the Kauffman bracket skein module of the thickened surface `S × ℝ` over the ring
`ℂ[[ħ]]` of formal power series, at the parameter `-exp(iħ/4)`.  Suppose that `f` does not act on
it by the identity: some framed link `L` and its image `L'` under `f × id` have different
classes.  Then for every large enough `k` the quantum representation at the root of unity
`-exp(iπ/2k)` does not send the class of `f` to the identity of the operator space, so that `f`
does not act by a scalar.

Catalogue: qt-cor-asymptotic-faithfulness-of-tqft-representations-local-statem
First proved or stated (we believe): Freedman, Walker, Wang (2002), Quantum SU(2) faithfully detects mapping class groups modulo center [local form for a moved curve]; Marché, Narimannejad (2008), Some asymptotics of topological quantum field theory via skein theory [moved combination of multicurves]; Charles, Marché (2012), Multicurves and regular functions on the representation variety of a surface in SU(2) [wording by the Kauffman module].
See more: charles-marche-multicurves p.7
Convention: `φ` is a diffeomorphism: framed links are smooth, and only then is `(φ × id) L` one; `M` is `S × ℝ`; the action is not the identity iff some `L` and `(φ × id) L` differ in class; `V_k` is at `A = -exp(iπ/2k)`; `rep … ≠ 1`: conjugation by `Z_k(φ)` moves a curve operator, so `Z_k(φ)` is no scalar. -/
theorem eventually_rep_ne_one_of_formal_skein_moved
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
    [CompactSpace S] [T2Space S] [BoundarylessManifold I S] (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S) (f : Surface.diffeoGroup o (∅ : Set S))
    (hf : ∃ L L' : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ),
      (L' : Set (S × ℝ)) = Prod.map (f : S ≃ₜ S) id '' (L : Set (S × ℝ)) ∧
      Skein.SkeinModule.mk (Skein.thickenedOrientation o) (PowerSeries ℂ) Skein.formalParameter L'
        ≠ Skein.SkeinModule.mk (Skein.thickenedOrientation o) (PowerSeries ℂ)
          Skein.formalParameter L) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀,
      rep o ∅ (-(Circle.toUnits (Circle.exp (Real.pi / (2 * k))))) 0 0
        (QuotientGroup.mk f : Surface.Mod o (∅ : Set S)) ≠ 1 :=
  sorry

end QuantumRep
