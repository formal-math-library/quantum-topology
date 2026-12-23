import Canon.Skein.Stated.Basic
import Canon.Skein.Stated.Groupoid
import Canon.Skein.Stated.Groupoid.StatedArc
import Canon.Skein.Stated.Frobenius
import Canon.RingTheory.Azumaya.Basic

noncomputable section

open Set unitInterval
open scoped Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {𝓝' : ModelWithCorners ℝ E' H'} {F' : Type*} [TopologicalSpace F'] [ChartedSpace H' F']

namespace ArcMarkedSurface

variable {S : ArcMarkedSurface 𝓝 F} {S' : ArcMarkedSurface 𝓝' F'}

/-- `c = (α₁, …, α_n)` is a face cut of `α` along `π` from its end `v` (`e = true`: the end
`t = 1`): each `αᵢ` is one arc of `Σ`, `π × id` carries them onto `α`, `α₁` starts (`t = 0`) over
`v`, `αᵢ` ends where `αᵢ₊₁` starts (the point `vᵢ` of `α ∩ E(Δ)`) and `α_n` ends over the other end.
Different pieces meet at most over `E(Δ)`, so they go over `α` once.
See more: korinman-unicity-reduced-stated, Notations 5.4.
Catalogue: qt-not-the-critical-part-of-a-stated-arc-at-an-endpoint. -/
def Tangle.IsFaceCut (π : C(F, F')) (α : S'.Tangle) (e : Bool) {n : ℕ} (c : Fin n → S.Tangle) :
    Prop :=
  (∀ i, ∃ a b, (c i).IsArc a b) ∧ π.prodMap (.id _) '' (⋃ i, (c i).ribbon) = α.ribbon ∧
    (∀ i j, i ≠ j → ∀ x ∈ (c i).ribbon, ∀ y ∈ (c j).ribbon,
      π.prodMap (.id _) x = π.prodMap (.id _) y → ∃ a, x.1 ∈ range (S.edge a)) ∧
    ∀ k, (∀ (i : Fin n) k', (i : ℕ) = 0 →
      π.prodMap (.id _) ((c i).arc k' ((⟨1 / 2, by norm_num, by norm_num⟩ : I), 0,
          (⟨1 / 2, by norm_num, by norm_num⟩ : I))) = α.arc k ((⟨1 / 2, by norm_num, by norm_num⟩ : I), cond e 1 0, (⟨1 / 2, by norm_num, by norm_num⟩ : I))) ∧
    (∀ (i : Fin n) k', (i : ℕ) + 1 = n →
      π.prodMap (.id _) ((c i).arc k' ((⟨1 / 2, by norm_num, by norm_num⟩ : I), 1,
          (⟨1 / 2, by norm_num, by norm_num⟩ : I))) = α.arc k ((⟨1 / 2, by norm_num, by norm_num⟩ : I), cond e 0 1, (⟨1 / 2, by norm_num, by norm_num⟩ : I))) ∧
    ∀ (i j : Fin n) k₁ k₂, (j : ℕ) = i + 1 →
      π.prodMap (.id _) ((c i).arc k₁ ((⟨1 / 2, by norm_num, by norm_num⟩ : I), 1,
          (⟨1 / 2, by norm_num, by norm_num⟩ : I))) = π.prodMap (.id _) ((c j).arc k₂ ((⟨1 / 2, by norm_num, by norm_num⟩ : I), 0, (⟨1 / 2, by norm_num, by norm_num⟩ : I)))

/-- A minimal face cut: `α` is standard, `c` is a face cut of `α`, and no face cut of a tangle
isotopic to `α` has fewer pieces (`α` meets `E(Δ)` transversally in the fewest points).
See more: korinman-unicity-reduced-stated, Notations 5.4.
Catalogue: qt-not-the-critical-part-of-a-stated-arc-at-an-endpoint. -/
def Tangle.IsMinimalFaceCut (π : C(F, F')) (α : S'.Tangle) (e : Bool) {n : ℕ}
    (c : Fin n → S.Tangle) : Prop :=
  α.IsStandard ∧ α.IsFaceCut π e c ∧ ∀ (α' : S'.Tangle) (m : ℕ) (c' : Fin m → S.Tangle),
    α'.Isotopic α → α'.IsFaceCut π e c' → n ≤ m

open Classical in
/-- `n_v(α)` for the stated arc `α` and a face cut `c` from its end `v`: if `s(v) = -`, the largest
`m ≤ n` such that `(αᵢ)_{-+}` (`-` at `v_{i-1}`, `+` at `vᵢ`) is a bad arc of its face for every
`i ≤ m`, that is, the core of `αᵢ` read from `v_{i-1}` is a corner path (as in `IsBadArcFree`);
`0` if `s(v) = +` (a decision: the source defines `n_v` at a `-` end).
See more: korinman-unicity-reduced-stated, Notations 5.4.
Catalogue: qt-not-the-critical-part-of-a-stated-arc-at-an-endpoint. -/
def StatedTangle.criticalIndex [FiniteDimensional ℝ E] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F]
    [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)]
    (o : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1)) (α : S'.StatedTangle)
    (e : Bool) {n : ℕ} (c : Fin n → S.Tangle) : ℕ :=
  if ∃ k, α.state k e = -1 then
    Nat.findGreatest (fun m => ∀ i : Fin n, (i : ℕ) < m → ∃ (b a : S.Edge) (k : (c i).κ),
      IsCornerCurve o b a ⟨fun t => ((c i).arc k ((⟨1 / 2, by norm_num, by norm_num⟩ : I), t, (⟨1 / 2, by norm_num, by norm_num⟩ : I))).1, by fun_prop⟩) n
  else 0

/-- The critical part of `α` at `v`: the subarc `α₁ ∪ ⋯ ∪ α_{n_v(α)}` of the core of `α`, the image
under `π × id` of the cores of the first `n_v(α)` pieces, with `v`; it is `{v}` if `n_v(α) = 0`.
See more: korinman-unicity-reduced-stated, Notations 5.4.
Catalogue: qt-not-the-critical-part-of-a-stated-arc-at-an-endpoint. -/
def StatedTangle.criticalPart [FiniteDimensional ℝ E] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F]
    [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)]
    (o : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1)) (π : C(F, F'))
    (α : S'.StatedTangle) (e : Bool) {n : ℕ} (c : Fin n → S.Tangle) : Set (F' × Icc (-1 : ℝ) 1) :=
  {x | ∃ k, α.arc k ((⟨1 / 2, by norm_num, by norm_num⟩ : I), cond e 1 0,
      (⟨1 / 2, by norm_num, by norm_num⟩ : I)) = x} ∪ ⋃ (i : Fin n) (_ : (i : ℕ) < α.criticalIndex o e c),
    π.prodMap (.id _) '' {x | ∃ k t, (c i).arc k ((⟨1 / 2, by norm_num, by norm_num⟩ : I), t, (⟨1 / 2, by norm_num, by norm_num⟩ : I)) = x}

end ArcMarkedSurface

namespace Kauffman

open ArcMarkedSurface

variable (S : ArcMarkedSurface 𝓝 F) [FiniteDimensional ℝ E] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F]
  [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)]
  (o : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1)) (R : Type*)
  [CommRing R] (ω : Rˣ)

variable {S o} in
/-- `A_G = {β_{εε'} | β ∈ G, ε, ε' ∈ {±}}` for a generating set `G` of `Π₁(Σ, V)` with tangle
representatives `X`: the stated arcs of its generators, `β_{εε'}` stated `ε` at the source end `v₁`
and `ε'` at the target end `v₂` (states `ℤˣ = {±1}`).
See more: korinman-unicity-reduced-stated, Definition 3.2(2).
Catalogue: qt-not-stated-arcs-attached-to-a-generator-and-the-set-ag. -/
def generatorArcs {G : S.GroupoidGenerators} (X : G.ArcRepresentatives o) :
    Set (StatedSkeinAlgebra S o R ω) :=
  {x | ∃ i a b, x = statedArc R ω X i a b}

/-- The arc subalgebra `A(α) ⊂ S_A(Σ)`: the `R`-subalgebra generated by the four stated arcs
`α_{εε'}`, `ε, ε' ∈ {±}`; for `β_i ∈ G` with representatives `X`, `A(β_i)` is `A(X.lift i)`.
See more: korinman-unicity-reduced-stated, p. 13, prose.
Catalogue: qt-not-the-arc-subalgebra-a. -/
def arcSubalgebra (α : S.Tangle) : Subalgebra R (StatedSkeinAlgebra S o R ω) :=
  Algebra.adjoin R {x | ∃ a b, x = StatedSkeinAlgebra.arcClass S o R ω α a b}

/-- `Z_α ⊂ A(α)`: the `R`-subalgebra generated by the framed powers
`α_{εε'}^{(N)}`, `N = orderOf ω`: `N` parallel copies of the stated arc pushed along its framing,
all `s`-ends below all `t`-ends when both ends lie on one edge (`StatedTangle.IsFramedPower`).
They are central, and `Z_α` commutative, when `N > 1` is odd. `α_{εε'}^{(N)} = (α_{εε'})^N` only
for ends on distinct edges.
See more: korinman-unicity-reduced-stated, p. 13.
See more: korinman-unicity-reduced-stated, p. 4.
Catalogue: qt-not-the-central-subalgebra-z-of-an-arc-subalgebra. -/
def arcCentralSubalgebra (α : S.Tangle) : Subalgebra R (StatedSkeinAlgebra S o R ω) :=
  Algebra.adjoin R {x | ∃ (a b : ℤˣ) (L' : S.StatedTangle),
    (⟨α, fun _ e => cond e b a⟩ : S.StatedTangle).IsFramedPower (orderOf ω) L' ∧
      x = StatedSkeinAlgebra.of S o R ω L'}

end Kauffman
