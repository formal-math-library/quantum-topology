import Canon.Topology.Knot.Clasper.AFiltration
import Canon.Topology.Knot.Kontsevich.Wheeling.HopfLink
import Mathlib.Data.Int.ConditionallyCompleteOrder

noncomputable section

open JacobiDiagram (HalfEdge)
open scoped TensorProduct
open Nat QuantumGroup TuraevViro
local notation "𝕎" => TangleSkeleton.withCircles (TangleSkeleton.twist 0) 1

namespace JacobiDiagram
variable {X X' : TangleSkeleton} {Y Y' : Type*}

open Classical in
/-- `D` renamed along `f`, which `g` inverts on the half-edges of `D`; trivalent slots are kept.
See more: cdm-vassiliev-book, §10.4.2, unnumbered definition.
See more: cdm-vassiliev-book, §9.2.6, p. 268, prose.
Catalogue: qt-def-strand-deletion-operation-i-on-tangle-chord-diagrams. -/
def mapHalfEdge (D : JacobiDiagram X Y) (f : HalfEdge X Y → HalfEdge X' Y')
    (g : HalfEdge X' Y' → HalfEdge X Y) (hgf : ∀ e ∈ D.ends, g (f e) = e)
    (hf : ∀ v k, f (.inner v k) = .inner v k) (hg : ∀ v k, g (.inner v k) = .inner v k) :
    JacobiDiagram X' Y' where
  ends := D.ends.image f
  pair y := if g y ∈ D.ends ∧ f (g y) = y then f (D.pair (g y)) else y
  pair_pair y := by
    have hm : ∀ e ∈ D.ends, D.pair e ∈ D.ends := fun e he => by
      by_contra hn; exact (D.pair_eq_self e).1 (by rw [← (D.pair_eq_self _).2 hn, D.pair_pair]) he
    by_cases h : g y ∈ D.ends ∧ f (g y) = y
    · have h1 := hgf _ (hm _ h.1)
      rw [if_pos h, if_pos ⟨by rw [h1]; exact hm _ h.1, by rw [h1]⟩, h1, D.pair_pair, h.2]
    · rw [if_neg h, if_neg h]
  pair_eq_self y := by
    have hm : ∀ e ∈ D.ends, D.pair e ∈ D.ends := fun e he => by
      by_contra hn; exact (D.pair_eq_self e).1 (by rw [← (D.pair_eq_self _).2 hn, D.pair_pair]) he
    rw [Finset.mem_image]
    by_cases h : g y ∈ D.ends ∧ f (g y) = y
    · rw [if_pos h]
      refine iff_of_false (fun he => ?_) (fun hn => hn ⟨g y, h.1, h.2⟩)
      have := congrArg g (he.trans h.2.symm)
      rw [hgf _ (hm _ h.1), hgf _ h.1] at this
      exact (D.pair_eq_self _).1 this h.1
    · rw [if_neg h]
      refine iff_of_true rfl fun ⟨e, he, hfe⟩ => h ⟨?_, ?_⟩
      · rw [← hfe, hgf _ he]; exact he
      · rw [← hfe, hgf _ he]
  inner_mem v k k' h := by
    obtain ⟨e, he, hfe⟩ := Finset.mem_image.1 h
    have : e = .inner v k := by rw [← hgf e he, hfe, hg]
    exact Finset.mem_image.2 ⟨_, D.inner_mem v k k' (this ▸ he), hf v k'⟩

/-- `Δ : D → D ⊗ D` on closed diagrams (on `𝕎`, no legs): `Δ(D) = Σ L(D_s) ⊗ R(D_s)` over the
splittings, i.e. the unions `S` of components of the dashed graph, `L = D_S`, `R = D_{I \ S}`.
See more: bar-natan-vassiliev-invariants, Definition 3.7.
See more: cdm-vassiliev-book, Definition 5.4.4.
Catalogue: qt-def-coproduct-on-the-hopf-algebra-of-chord-jacobi-diagrams. -/
def closedCoproduct (R : Type*) [CommRing R] : (JacobiDiagram 𝕎 Empty →₀ R) →ₗ[R]
    (JacobiDiagram 𝕎 Empty →₀ R) ⊗[R] (JacobiDiagram 𝕎 Empty →₀ R) :=
  linearCoproduct R

open Classical in
/-- `ε_i : A(n + 1) → A(n)`: `D ↦ 0` if a foot of `D` is on strand `i`, else `D` with strand `i`
removed (strands after `i` move down one); on the free module on named diagrams.
See more: cdm-vassiliev-book, §10.4.2, unnumbered definition.
See more: le-murakami-universal-vk, §1, unnumbered.
Catalogue: qt-def-strand-deletion-operation-i-on-tangle-chord-diagrams. -/
def deleteStrand (R : Type*) [CommRing R] {n : ℕ} (i : Fin (n + 1)) :
    (JacobiDiagram (TangleSkeleton.strands (n + 1)) Y →₀ R) →ₗ[R]
      (JacobiDiagram (TangleSkeleton.strands n) Y →₀ R) :=
  Finsupp.linearCombination R fun D =>
    let f : HalfEdge (TangleSkeleton.strands (n + 1)) Y → HalfEdge (TangleSkeleton.strands n) Y
      | .inner v k => .inner v k
      | .leg y m => .leg y m
      | .foot (.inl c) _ => c.elim0
      | .foot (.inr a) t => if h : a = i then .inner 0 0 else
          .foot (.inr ⟨if a.1 < i.1 then a.1 else a.1 - 1, by
            have : a.1 < n + 1 := a.2; have := i.2; have : a.1 ≠ i.1 := fun e => h (Fin.ext e)
            show _ < n; split_ifs <;> omega⟩) t
    let g : HalfEdge (TangleSkeleton.strands n) Y → HalfEdge (TangleSkeleton.strands (n + 1)) Y
      | .inner v k => .inner v k
      | .leg y m => .leg y m
      | .foot (.inl c) _ => c.elim0
      | .foot (.inr b) t => .foot (.inr (i.succAbove b)) t
    if h : ∀ e ∈ D.ends, g (f e) = e then
      .single (D.mapHalfEdge f g h (fun _ _ => rfl) (fun _ _ => rfl)) 1 else 0

/-- `ψ^{2·1} : B(y) → B(y¹, y²)`, the twofold disconnected cabling regarded as a coproduct: a
diagram goes to the sum over all `2^{#legs}` ways of relabelling each leg `y¹` (`false`) or `y²`.
See more: cdm-vassiliev-book, §9.2.6, p. 268, prose.
Catalogue: qt-con-twofold-disconnected-cabling-as-a-coproduct-on-b. -/
def twofoldDisconnectedCabling (R : Type*) [CommRing R] :
    (JacobiDiagram (.twist 0) Unit →₀ R) →ₗ[R] (JacobiDiagram (.twist 0) Bool →₀ R) :=
  Finsupp.linearCombination R fun D => ∑ S ∈ D.legs.powerset,
    .single (D.mapHalfEdge
      (fun | .inner v k => .inner v k | .leg _ m => .leg (decide (.leg () m ∈ S)) m
           | .foot j t => .foot j t)
      (fun | .inner v k => .inner v k | .leg _ m => .leg () m | .foot j t => .foot j t)
      (fun e _ => by cases e <;> rfl) (fun _ _ => rfl) (fun _ _ => rfl)) 1
end JacobiDiagram

namespace Clasper
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold 𝓜 ((⊤ : ℕ∞) : WithTop ℕ∞) M] {P : LinkPattern 𝓜 M} {γ : P.Link} (G : Clasper γ)

/-- The S-degree of a connected graph clasper: `(A-deg K - l(K)) / 2`, `l(K)` its leaves (exact
on graph claspers, where `A-deg K - l(K)` is even; it may be negative).
See more: habiro-claspers, §8.3, unnumbered, prose.
Catalogue: qt-def-a-degree-and-s-degree-of-a-graph-clasper-and-of-a-graph-sche. -/
def Component.sDegree {G : Clasper γ} (K : G.Component) : ℤ :=
  ((K.aDegree : ℤ) - Nat.card {c // c ∈ K.constituents ∧ G.kind c = .leaf}) / 2

/-- The S-degree of a graph clasper: the minimum over its components (`⊤` if it is empty).
See more: habiro-claspers, §8.3, unnumbered, prose.
Catalogue: qt-def-a-degree-and-s-degree-of-a-graph-clasper-and-of-a-graph-sche. -/
def minSDegree : WithTop ℤ := ⨅ K : G.Component, (K.sDegree : WithTop ℤ)

end Clasper

namespace QuantumGroup
/-- The classical triangle coefficient `Δ(a, b, c)` of doubled spins `(i, j, k) = (2a, 2b, 2c)`:
`√((a+b-c)! (a-b+c)! (-a+b+c)! / (a+b+c+1)!)`.
See more: ohtsuki-problems-invariants, §9, prose, cites [332].
Catalogue: qt-con-ponzano-regge-model. -/
def classicalTriangleCoefficient (i j k : ℕ) : ℝ :=
  Real.sqrt ((((i + j - k) / 2)! * ((i + k - j) / 2)! * ((j + k - i) / 2)! : ℕ) /
    (((i + j + k) / 2 + 1)! : ℝ))

/-- The `SU(2)` (Wigner) `6j`-symbol of doubled spins, by Racah's formula: four triangle
coefficients of the faces `(i, j, k)`, `(i, m, n)`, `(j, l, n)`, `(k, l, m)` times the Racah sum.
See more: ohtsuki-problems-invariants, §9, prose, cites [332].
Catalogue: qt-con-ponzano-regge-model. -/
def classicalSixJSymbol (i j k l m n : ℕ) : ℂ :=
  ((classicalTriangleCoefficient i j k * classicalTriangleCoefficient i m n *
    classicalTriangleCoefficient j l n * classicalTriangleCoefficient k l m : ℝ) : ℂ) *
    racahSum (fun z => (z ! : ℂ)) i j k l m n
end QuantumGroup
