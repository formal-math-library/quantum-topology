import Canon.Skein.QuantumTorus.Based
import Canon.Skein.Surface.ArcCurve
import Canon.Skein.Surface.SimpleDiagram

noncomputable section

open Set unitInterval

section Graph

variable {X : Type*} [TopologicalSpace X] {E : Type*}

/-- `c` is an Eulerian cycle of the graph with edges `edge`: a nonempty cyclic word of oriented
edges (`(e, true)` is `e` run backwards), each ending where the next, cyclically, begins, and
visiting every edge at most once. A loop edge (`edge e 0 = edge e 1`) is a cycle on its own;
vertices may repeat.
See more: marche-santharoubane-asymptotics, Definition 1.9.
Catalogue: qt-def-eulerian-cycle-visiting-each-edge-at-most-once. -/
def IsEulerianCycle (edge : E → C(I, X)) (c : List (E × Bool)) : Prop :=
  c ≠ [] ∧ (c.map Prod.fst).Nodup ∧ (c ++ c.take 1).IsChain fun a b =>
    edge a.1 (bif a.2 then 0 else 1) = edge b.1 (bif b.2 then 1 else 0)

/-- The edges `edge` are embedded, our reading of the source's ⸢embedded in Σ⸣, which the page
does not spell out: each edge is injective
on `[0, 1)`, the open edges are pairwise disjoint, and no open edge meets an end of an edge.
Consumers take this as a hypothesis; the predicates of this file do not assume it. The wording
of these clauses is not printed in the source. -/
def IsEmbeddedEdgeFamily (edge : E → C(I, X)) : Prop :=
  (∀ e, InjOn (edge e) (Ico 0 1)) ∧
    (∀ e e', e ≠ e' → Disjoint (edge e '' Ioo 0 1) (edge e' '' Ioo 0 1)) ∧
    ∀ e e', Disjoint (edge e '' Ioo 0 1) (range fun b : Bool => edge e' (bif b then 1 else 0))

/-- The oriented edge `a` run as a path: `edge a.1` itself for `(e, false)`, and `edge e` run
backwards for `(e, true)`. -/
def IsEulerianCycle.orientedEdge (edge : E → C(I, X)) :
    (a : E × Bool) → Path (edge a.1 (bif a.2 then 1 else 0)) (edge a.1 (bif a.2 then 0 else 1))
  | (e, false) => ⟨edge e, rfl, rfl⟩
  | (e, true) => (⟨edge e, rfl, rfl⟩ : Path (edge e 0) (edge e 1)).symm

/-- The walk along a word `a :: l` of oriented edges, each ending where the next begins: the
oriented edges concatenated into one path, from the start of `a` to the end of the last one. -/
def IsEulerianCycle.walk (edge : E → C(I, X)) : (a : E × Bool) → (l : List (E × Bool)) →
    (a :: l).IsChain (fun a b =>
      edge a.1 (bif a.2 then 0 else 1) = edge b.1 (bif b.2 then 1 else 0)) →
    Path (edge a.1 (bif a.2 then 1 else 0))
      (edge ((a :: l).getLast (List.cons_ne_nil a l)).1
        (bif ((a :: l).getLast (List.cons_ne_nil a l)).2 then 0 else 1))
  | a, [], _ => orientedEdge edge a
  | a, b :: l, h => (orientedEdge edge a).trans
      ((walk edge b l (List.isChain_cons_cons.1 h).2).cast (List.isChain_cons_cons.1 h).1 rfl)

/-- The closed walk of an Eulerian cycle as a loop `S¹ → X`: the oriented edges of `c`
concatenated into a closed path `γ`, read as `e^{2πit} ↦ γ(t)` for `t ∈ [0, 1)`. -/
def IsEulerianCycle.toLoop {edge : E → C(I, X)} {c : List (E × Bool)}
    (h : IsEulerianCycle edge c) : C(Circle, X) :=
  match c, h with
  | [], h => absurd rfl h.1
  | a :: l, h =>
    have hc := List.isChain_append.1 h.2.2
    have hl : edge ((a :: l).getLast (List.cons_ne_nil a l)).1
        (bif ((a :: l).getLast (List.cons_ne_nil a l)).2 then 0 else 1) =
        edge a.1 (bif a.2 then 1 else 0) :=
      hc.2.2 _ (List.getLast?_eq_some_getLast (List.cons_ne_nil a l) ▸ rfl) a rfl
    let γ := (walk edge a l hc.1).cast rfl hl.symm
    ⟨AddCircle.liftIco 1 0 γ.extend ∘ (AddCircle.homeomorphCircle one_ne_zero).symm,
      (AddCircle.liftIco_continuous (by rw [zero_add, Path.extend_zero, Path.extend_one])
        γ.continuous_extend.continuousOn).comp (Homeomorph.continuous _)⟩

/-- The Eulerian cycle `c` bounds a disc: its closed walk, up to a homeomorphism `φ` of the
circle, is the boundary `e|∂D²` of a map `e` of the closed disc that is injective on the open disc
and sends the open disc off its boundary curve. The walk may pass a vertex twice, as in the
boundary of a face of the graph. The source says ⸢bounds a disc⸣ and does not print these clauses.
See more: marche-santharoubane-asymptotics, Definition 1.9. -/
def BoundsDisc (edge : E → C(I, X)) (c : List (E × Bool)) (h : IsEulerianCycle edge c) : Prop :=
  ∃ e : C(Metric.closedBall (0 : ℂ) 1, X), InjOn e {z | ‖(z : ℂ)‖ < 1} ∧
    Disjoint (e '' {z | ‖(z : ℂ)‖ < 1}) (e '' {z | ‖(z : ℂ)‖ = 1}) ∧
    ∃ φ : Circle ≃ₜ Circle, ∀ θ : Circle,
      e ⟨θ, mem_closedBall_zero_iff.2 (Circle.norm_coe θ).le⟩ = h.toLoop (φ θ)

/-- The graph with edges `edge` is Euler-incompressible: no Eulerian cycle bounds a disc
(`BoundsDisc`: the closed walk of the cycle is the boundary of a disc map injective on the open
disc). The walk may pass a vertex twice. The source asks only that the cycle bound a disc, so the
disc may meet other edges of the graph.
See more: marche-santharoubane-asymptotics, Definition 1.9.
Catalogue: qt-def-euler-incompressible-graph-embedded-in-a-surface. -/
def IsEulerIncompressible (edge : E → C(I, X)) : Prop :=
  ∀ c (h : IsEulerianCycle edge c), ¬BoundsDisc edge c h

end Graph

namespace CombinatorialTriangulation

variable (Δ : CombinatorialTriangulation) (R : Type*) [CommRing R] (ω : Rˣ)

/-- The minimal height `m_e(x) = min {k(e) : x_k ≠ 0}` of `x = Σ_k x_k Z^k` in `Z_ω(Σ, Δ)` at the
edge `e`, with `m_e(0) = ∞` (`⊤`): the least `k(e)` over the support of the coordinates of `x` in
the preferred base `QuantumTorus.basis`, so `m_e(x) = ⊤` exactly when `x = 0`. For `x` in the
reduced algebra `S̄_ω(Σ)` the source's `m_e(x)` is this at `T.toAlgHom x ∈ Z_{ω⁻¹}(Σ, Δ)`, `T` the
reduced quantum trace (`Kauffman.ReducedQuantumTrace`).
See more: korinman-unicity-reduced-stated, Definition 6.6(2).
Catalogue: qt-def-minimal-height-of-an-element-in-an-edge. -/
def minimalHeight (e : Δ.Edge) (x : Δ.BalancedChekhovFock R ω) : WithTop ℤ :=
  ((LinearMap.BilinForm.QuantumTorus.basis ω _).repr x).support.inf fun k =>
    ((k : Δ.Edge → ℤ) e : WithTop ℤ)

end CombinatorialTriangulation
