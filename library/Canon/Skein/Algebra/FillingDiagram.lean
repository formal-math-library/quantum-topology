import Canon.Skein.Algebra.Stacking
import Canon.Skein.Diagram.State
import Canon.Skein.Surface.SimpleDiagram
import Mathlib.Combinatorics.Graph.Basic

noncomputable section

open Set Function unitInterval Topology
open scoped Manifold ContDiff

local notation "𝕀" => Ioo (-1 : ℝ) 1
local notation "½" => (⟨1 / 2, by norm_num, by norm_num⟩ : I)

variable {F : Type*} [TopologicalSpace F]

def IsTopologicallyTransverse (X Z : Set F) : Prop :=
  ∀ x ∈ X ∩ Z, ∃ e : ℝ × ℝ → F, IsOpenEmbedding e ∧ e 0 = x ∧
    X ∩ range e = e '' range (fun t => (t, 0)) ∧ Z ∩ range e = e '' range (fun t => (0, t))

def IsTransverseRepresentative (X Z X' : Set F) : Prop :=
  (∃ H : I → F ≃ₜ F, Continuous (fun p : I × F => H p.1 p.2) ∧ H 0 = .refl F ∧
    (∃ K, IsCompact K ∧ ∀ t, ∀ y ∉ K, H t y = y) ∧ H 1 '' X = X') ∧ IsTopologicallyTransverse X' Z

namespace SurfaceFramedLink

def diagram (L : FramedLink (F × 𝕀)) : Set F := ⋃ k, range (core L k)

def crossings (S S' : FramedLink (F × 𝕀)) : Set F := diagram S ∩ diagram S'

def IsPrimitive (L : FramedLink (F × 𝕀)) : Prop :=
  IsSimpleDiagram L ∧ ∀ k l, k ≠ l → ¬∃ e : C(Circle × I, F), IsEmbedding e ∧
    range (fun θ => e (θ, 0)) = range (core L k) ∧ range (fun θ => e (θ, 1)) = range (core L l)

def dualGraph (L : FramedLink (F × 𝕀)) : Graph (Set F) L.ι where
  vertexSet := {W | ∃ x ∉ diagram L, W = connectedComponentIn (diagram L)ᶜ x}
  IsLink k W W' := {U | (∃ x ∉ diagram L, U = connectedComponentIn (diagram L)ᶜ x) ∧
    (closure U ∩ range (core L k)).Nonempty} = {W, W'}
  isLink_symm _ _ := ⟨fun a b h => h.trans (pair_comm a b)⟩
  eq_or_eq_of_isLink_of_isLink e x y v w h h' := by
    have hx : x ∈ ({x, y} : Set (Set F)) := mem_insert x _; rw [← h, h'] at hx; simpa using hx
  left_mem_of_isLink e x y h := by
    have hx : x ∈ ({x, y} : Set (Set F)) := mem_insert x _; rw [← h] at hx; exact hx.1

end SurfaceFramedLink

open SurfaceFramedLink

namespace FiniteTypeSurface

variable {g : ℕ} {V : Finset (ClosedSurface g)}

def Fills (L : FramedLink (FiniteTypeSurface g V × 𝕀)) : Prop :=
  IsPrimitive L ∧ ∀ x ∉ Subtype.val '' diagram L, ∀ W,
    W = connectedComponentIn (Subtype.val '' diagram L)ᶜ x →
    (Nonempty (W ≃ₜ Metric.ball (0 : ℂ) 1) ∧ (W ∩ ↑V).ncard = 1) ∨
      (Nonempty (W ≃ₜ ({0, 1}ᶜ : Set ℂ)) ∧ Disjoint W ↑V)

end FiniteTypeSurface

/-- A spanning tree of a graph, directed toward a root of valence one: a single edge of the graph,
not a loop, ends at the root.  Such trees are chosen in the dual graph of a filling diagram.  A graph
without a vertex of valence one, such as the triangle, has none, although it has spanning trees. -/
structure Graph.RootedSpanningTree {α β : Type*} (G : Graph α β) where
  root : α
  parent : α → α
  parentEdge : α → β
  root_valence : ∃ e, {e' | G.Inc e' root} = {e} ∧ ¬G.IsLoopAt e root
  isLink : ∀ v ∈ G.vertexSet, v ≠ root → G.IsLink (parentEdge v) v (parent v) ∧ parent v ≠ v
  reaches : ∀ v ∈ G.vertexSet, ∃ m, parent^[m] v = root

def Graph.RootedSpanningTree.leaves {α β : Type*} {G : Graph α β} (T : G.RootedSpanningTree) :
    Set α :=
  {v ∈ G.vertexSet | v ≠ T.root ∧ ∀ w ∈ G.vertexSet, w ≠ T.root → T.parent w ≠ v}

namespace Kauffman

def IsResolution {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {IF : ModelWithCorners ℝ E H} [ChartedSpace H F] [IsManifold IF ∞ F]
    [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)]
    (o : ManifoldOrientation (IF.prod 𝓘(ℝ, ℝ)) (F × 𝕀)) (S S' : FramedLink (F × 𝕀))
    (s : crossings S S' → Option Smoothing) (L : FramedLink (F × 𝕀)) : Prop :=
  ∃ β : crossings S S' → C(SkeinCube, F × 𝕀),
    Pairwise (Disjoint on fun x => Prod.fst '' range (β x)) ∧
    L.ribbon \ ⋃ x, range (β x) = (S.ribbon ∪ S'.ribbon) \ ⋃ x, range (β x) ∧
    ∀ x, (∃ β' ∈ SkeinCube.orientedCharts o, β x ∈ isotopicBalls (F × 𝕀) β') ∧
      crossings S S' ∩ Prod.fst '' range (β x) = {x.1} ∧
      β x ⁻¹' (S.ribbon ∪ S'.ribbon) = crossingRibbon ∧
      β x ⁻¹' L.ribbon = (s x).elim crossingRibbon Smoothing.ribbon ∧
      (s x ≠ none → InjOn (uncurry (core L)) (uncurry (core L) ⁻¹' (Prod.fst '' range (β x)))) ∧
      (∃ δ : ℝ × ℝ → F, IsEmbedding ((Icc (-1 : ℝ × ℝ) 1).domRestrict δ) ∧
        (∃ γ : C(SkeinCube, F × 𝕀),
          (∃ β' ∈ SkeinCube.orientedCharts o, γ ∈ isotopicBalls (F × 𝕀) β') ∧
          ∀ p q : SkeinCube, (γ p).1 = δ (p.1.1, p.1.2.1) ∧
          (p.1.1 = q.1.1 → p.1.2.1 = q.1.2.1 → p.1.2.2 < q.1.2.2 → (γ p).2 < (γ q).2)) ∧
        ∀ p : SkeinCube, (p.1.2.1 = p.1.1 / 2 ∧ p.1.2.2 = (1 - |p.1.1|) / 2 ∨
          p.1.2.1 = -(p.1.1 / 2) ∧ p.1.2.2 = -((1 - |p.1.1|) / 2) ∨
          p.1.2.2 = 0 ∧ (s x = some .zero ∧ (|p.1.1| = 1 / 2 ∧ |p.1.2.1| ≤ 1 / 2 ∨
            1 / 2 ≤ |p.1.1| ∧ |p.1.2.1| = 1 / 2) ∨ s x = some .infty ∧ |p.1.2.1| = 1 / 2)) →
          (β x p).1 = δ (p.1.1, p.1.2.1)) ∧
      ∀ p q : SkeinCube, p.1 = (0, 0, 1 / 2) → q.1 = (0, 0, -(1 / 2)) → (β x q).2 < (β x p).2

def resolventTree (n : ℕ) : Graph (List Smoothing) (List Smoothing) where
  vertexSet := {r | r.length ≤ n}
  IsLink e r r' := e ≠ [] ∧ e.length ≤ n ∧ s(r, r') = s(e, e.dropLast)
  isLink_symm _ _ := ⟨fun _ _ h => ⟨h.1, h.2.1, Sym2.eq_swap.trans h.2.2⟩⟩
  eq_or_eq_of_isLink_of_isLink e x y v w h h' := by
    have hx := Sym2.mem_mk_left x y; rw [h.2.2, ← h'.2.2] at hx; exact Sym2.mem_iff.1 hx
  left_mem_of_isLink e x y h := by
    obtain ⟨-, hn, he⟩ := h
    rcases Sym2.mem_iff.1 (he ▸ Sym2.mem_mk_left x y) with rfl | rfl
    · exact hn
    · show e.dropLast.length ≤ n; rw [List.length_dropLast]; omega

def IsResolvent {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {IF : ModelWithCorners ℝ E H} [ChartedSpace H F] [IsManifold IF ∞ F]
    [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)]
    (o : ManifoldOrientation (IF.prod 𝓘(ℝ, ℝ)) (F × 𝕀)) (S S' : FramedLink (F × 𝕀)) {n : ℕ}
    (c : Fin n ≃ crossings S S') (r : List Smoothing) (L : FramedLink (F × 𝕀)) : Prop :=
  IsResolution o S S' (fun x => r[(c.symm x : ℕ)]?) L

def IsDescendant {S S' : FramedLink (F × 𝕀)} {n : ℕ} (c : Fin n ≃ crossings S S')
    (s : crossings S S' → Smoothing) (r : List Smoothing) : Prop :=
  r <+: List.ofFn (s ∘ c)

def IsProductExpansion {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {IF : ModelWithCorners ℝ E H} [ChartedSpace H F]
    [IsManifold IF ∞ F] [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)]
    (o : ManifoldOrientation (IF.prod 𝓘(ℝ, ℝ)) (F × 𝕀)) (R : Type*) [CommRing R] (A : Rˣ)
    (S S' : FramedLink (F × 𝕀)) (x : FramedLinkClass (F × 𝕀) →₀ R) : Prop :=
  (∀ p ∈ S.ribbon, 0 < (p.2 : ℝ)) ∧ (∀ p ∈ S'.ribbon, (p.2 : ℝ) < 0) ∧ (crossings S S').Finite ∧
  ∃ L D : (crossings S S' → Smoothing) → FramedLink (F × 𝕀), (∀ s,
    IsResolution o S S' (some ∘ s) (L s) ∧ (D s).ribbon = {p | ∃ k θ u,
      ¬Surface.BoundsDisk (range (core (L s) k)) ∧ (L s).toFun k (θ, FramedLink.band u, ½) = p}) ∧
    x = ∑ᶠ s, ((↑(A ^ ((Nat.card {c // s c = .zero} : ℤ) - Nat.card {c // s c = .infty})) : R) *
      (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) ^ Nat.card {k // Surface.BoundsDisk (range (core (L s) k))}) •
      Finsupp.single (Quot.mk _ (D s)) 1

end Kauffman
