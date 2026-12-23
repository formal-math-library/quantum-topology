import Canon.Skein.Bracelet.Basic
import Canon.Skein.Bracelet.Quantum
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.Polynomial.Chebyshev
import Canon.Skein.Diagram.Taut

open Set Topology

namespace CurveDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] {P : Finset S} (D : CurveDiagram I S P)

/-- The sub-diagram of `D` on the arcs `fA` and the loops `fL`.
See more: Thurston, Positive basis for surface skein algebras, Definition 4.11
(multi-bracelet; parallel bracelets).
Catalogue: qt-def-multi-bracelet-diagram-parallel-bracelets. -/
def restrict {m n : ℕ} (fA : Fin m ↪ Fin D.nA) (fL : Fin n ↪ Fin D.nL) :
    CurveDiagram I S P := by
  have hg : ∀ a b : (Fin m ⊕ Fin n) × ℝ, (Sum.map fA fL a.1, a.2) = (Sum.map fA fL b.1, b.2) →
      a = b := fun a b h ↦ Prod.ext (fA.injective.sumMap fL.injective (Prod.mk.inj h).1)
        (Prod.mk.inj h).2
  have hm : ∀ a : (Fin m ⊕ Fin n) × ℝ, a.2 ∈ openDom a.1 → a.2 ∈ openDom (Sum.map fA fL a.1) := by
    rintro ⟨i | i, s⟩ h <;> exact h
  exact
  { nA := m
    nL := n
    path := fun c ↦ D.path (Sum.map fA fL c)
    contMDiffOn := fun c ↦ by rcases c with i | j <;> exact D.contMDiffOn _
    mfderivWithin_ne_zero := fun c ↦ by
      rcases c with i | j
      exacts [D.mfderivWithin_ne_zero (.inl (fA i)), D.mfderivWithin_ne_zero (.inr (fL j))]
    periodic := fun j ↦ D.periodic (fL j)
    end_mem := fun i ↦ D.end_mem (fA i)
    notMem := fun c ↦ by
      rcases c with i | j
      exacts [D.notMem (.inl (fA i)), D.notMem (.inr (fL j))]
    simple := fun a b d ha hb hd hab had ↦ (D.simple (Sum.map fA fL a.1, a.2)
      (Sum.map fA fL b.1, b.2) (Sum.map fA fL d.1, d.2) (hm a ha) (hm b hb) (hm d hd) hab
        had).imp (hg a b) (Or.imp (hg a d) (hg b d))
    transverse := fun a b ha hb hne hab ↦ D.transverse (Sum.map fA fL a.1, a.2)
      (Sum.map fA fL b.1, b.2) (hm a ha) (hm b hb) (fun h ↦ hne (hg a b h)) hab
    doublePoints_finite := D.doublePoints_finite.subset fun x ⟨a, b, hne, ha, hb, hxa, hxb⟩ ↦
      ⟨(Sum.map fA fL a.1, a.2), (Sum.map fA fL b.1, b.2), fun h ↦ hne (hg a b h), hm a ha,
        hm b hb, hxa, hxb⟩ }

/-- The component `c` of `D` as a one-arc or one-loop diagram.
See more: Thurston, Positive basis for surface skein algebras, Definition 4.11
(multi-bracelet; parallel bracelets).
Catalogue: qt-def-multi-bracelet-diagram-parallel-bracelets. -/
def component : Fin D.nA ⊕ Fin D.nL → CurveDiagram I S P
  | .inl i => D.restrict (n := 0) ⟨fun _ : Fin 1 ↦ i, fun _ _ _ ↦ Subsingleton.elim _ _⟩
      ⟨Fin.elim0, fun a ↦ a.elim0⟩
  | .inr j => D.restrict (m := 0) ⟨Fin.elim0, fun a ↦ a.elim0⟩
      ⟨fun _ : Fin 1 ↦ j, fun _ _ _ ↦ Subsingleton.elim _ _⟩

/-- `γ : [0, 1] → S` is freely homotopic in `Σ = S \ P` (closed loops) to the loop `L` run `k`
times.
See more: Thurston, Positive basis for surface skein algebras, Definition 5.6 (bracelet chain).
Catalogue: qt-def-bracelet-chain. -/
def IsPowerPath (L : CurveDiagram I S P) (k : ℕ) (γ : unitInterval → S) : Prop :=
  L.IsLoop ∧ ∃ j, ∃ F : unitInterval × unitInterval → S, Continuous F ∧ (∀ s, F (0, s) = γ s) ∧
    (∀ s, F (1, s) = L.path (.inr j) (k * s)) ∧ (∀ t, F (t, 0) = F (t, 1)) ∧ ∀ p, F p ∉ P

variable {D}

/-- The loop component `j` of `L` once round, `τ ↦ φ_j(τ)`, as a loop in `Σ = S \ P`.
See more: Thurston, Positive basis for surface skein algebras, Definition 5.6
(bracelet; L(B), n(B), gamma(B), holonomy of B).
Catalogue: qt-def-bracelet-its-underlying-loop-winding-number-and-holonomy. -/
def loopPath (L : CurveDiagram I S P) (j : Fin L.nL) : Σ x : ((P : Set S)ᶜ : Set S), Path x x :=
  have hP : ∀ s, L.path (.inr j) s ∉ (P : Set S) := fun s h ↦ by
    have hf : L.path (.inr j) (Int.fract s) = L.path (.inr j) s := by
      rw [Int.fract, ← mul_one ((⌊s⌋ : ℤ) : ℝ)]
      exact (L.periodic j).sub_int_mul_eq _
    exact L.notMem (.inr j) (Int.fract s)
      (show Int.fract s ∈ Ico (0 : ℝ) 1 from ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩)
      (Or.inr (by rw [hf]; exact h))
  ⟨⟨_, hP 0⟩,
    { toFun := fun τ ↦ ⟨L.path (.inr j) τ, hP τ⟩
      continuous_toFun := ((continuousOn_univ.1 (L.contMDiffOn (.inr j)).continuousOn).comp
        continuous_subtype_val).subtype_mk _
      source' := Subtype.ext (by simp only [Icc.coe_zero])
      target' := Subtype.ext (by simpa only [Icc.coe_one, zero_add] using L.periodic j 0) }⟩

/-- `γ(L)`: the holonomy in `π₁(Σ, x)` of the loop component `j` of `L`, joined to `x` by `δ`.
See more: Thurston, Positive basis for surface skein algebras, Definition 5.6
(bracelet; L(B), n(B), gamma(B), holonomy of B).
Catalogue: qt-def-bracelet-its-underlying-loop-winding-number-and-holonomy. -/
noncomputable def loopHolonomy (L : CurveDiagram I S P) (j : Fin L.nL)
    {x : ((P : Set S)ᶜ : Set S)} (δ : Path x (L.loopPath j).1) :
    FundamentalGroup ((P : Set S)ᶜ : Set S) x :=
  FundamentalGroup.holonomy δ (L.loopPath j).2

variable (I P) in
/-- The loop `γ` is taut: it passes twice through finitely many points other than its basepoint,
and no loop diagram freely homotopic to it in `Σ` has fewer crossings than there are such points.
See more: Thurston, Positive basis for surface skein algebras, §5, unnumbered, prose after Lemma 5.8.
Catalogue: qt-def-taut-bracelet-chain-and-labeling-of-its-self-intersections. -/
def IsTautLoop {x : S} (γ : Path x x) : Prop :=
  let Y := {y | y ≠ x ∧ ∃ s t, s ≠ t ∧ γ s = y ∧ γ t = y}
  Y.Finite ∧ ∀ L : CurveDiagram I S P, L.IsPowerPath 1 γ → Y.ncard ≤ L.cross.ncard

end CurveDiagram
