import Canon.Topology.Knot.FiniteType.Vassiliev
import Canon.Topology.Knot.Tangle.Basic

/-!
# Jacobi diagrams on a skeleton and their spaces

A Jacobi diagram on a skeleton `X` of oriented circles and arcs, with labels in a set `Y`, is
given by the half-edges of its dashed graph that are in use and by the pairing of the half-edges
into edges. The file defines these diagrams, their isomorphisms and the antisymmetry, IHX and
STU relations, the space of diagrams modulo these relations with its degree, its completion, its
coproduct, and the algebra of diagrams without skeleton,
whose product is the disjoint union.

## Main definitions

* `JacobiDiagram`: a Jacobi diagram on `X ∪ Y`.
* `JacobiDiagram.IsIso`, `JacobiDiagram.Relator`: isomorphism and the relators.
* `JacobiSpace`, `JacobiSpace.Completion`: the space of Jacobi diagrams and its completion.
* `JacobiAlgebra`, `JacobiAlgebra.Completion`: the algebra of diagrams without skeleton and its
  completion.
* `JacobiDiagram.vacuumUnion`: the disjoint union with a diagram without skeleton and labels.
-/

noncomputable section

open scoped TensorProduct

/-- The half-edges that a Jacobi diagram on the skeleton `X` with labels in `Y` may use: the three
half-edges `inner v 0`, `inner v 1`, `inner v 2` at the trivalent vertex `v`, the half-edge
`leg y n` at the `n`-th univalent vertex with label `y`, and the half-edge `foot j t` that ends
on the component `j` of the skeleton, at its attaching point number `t`.

See more: bar-natan-vassiliev-invariants p.6
See more: cdm-vassiliev-book p.127
See more: cdm-vassiliev-book p.128 -/
inductive JacobiDiagram.HalfEdge (X : TangleSkeleton) (Y : Type*)
  /-- The half-edge number `k` at the trivalent vertex `v`. -/
  | inner (v : ℕ) (k : Fin 3)
  /-- The `n`-th leg with the label `y`. -/
  | leg (y : Y) (n : ℕ)
  /-- The leg attached to the component `j` of the skeleton at its point number `t`. -/
  | foot (j : Fin X.circles ⊕ Fin X.arcs) (t : ℕ)
  deriving DecidableEq

/-- Whether a half-edge is at a trivalent vertex: `true` for the half-edges `inner v k`, and
`false` for the legs with a label and for the feet on the skeleton, which are the univalent
vertices.

See more: bar-natan-vassiliev-invariants p.6
See more: cdm-vassiliev-book p.127
See more: cdm-vassiliev-book p.128 -/
def JacobiDiagram.HalfEdge.isInner {X : TangleSkeleton} {Y : Type*} : HalfEdge X Y → Bool
  | .inner .. => true
  | _ => false

open JacobiDiagram (HalfEdge)

/-- A Jacobi diagram based on `X ∪ Y`: the skeleton `X` is a union of oriented circles and arcs,
and `Y` is a set of labels. The diagram is given by the half-edges of its dashed graph `Γ` that
are in use (`ends`) and by the involution `pair`, which exchanges the two halves of every edge
and fixes the half-edges that are not in use. A trivalent vertex is in use with all three of
its half-edges; a leg with the label `y` is a half-edge `leg y n`, and a leg without label is a
half-edge `foot j t`, attached to the component `j` of the skeleton. Loops and multiple edges
are allowed, a label may be used several times or not at all, and `Γ` may be empty.

See more: bar-natan-le-thurston-wheels p.7
See more: bar-natan-le-thurston-wheels p.7
Convention: the orientation at the trivalent vertex `v` is the cyclic order of its half-edges `inner v 0`, `inner v 1`, `inner v 2`; the feet `foot j t` of a component `j` follow its orientation as `t` grows; `Γ` may have components without legs: for `X = Y = ∅` they are the graphs of `A(∅)`. -/
@[ext]
structure JacobiDiagram (X : TangleSkeleton) (Y : Type*) where
  /-- The half-edges in use. -/
  ends : Finset (HalfEdge X Y)
  /-- The other half of the edge of a half-edge in use. -/
  pair (e : HalfEdge X Y) : HalfEdge X Y
  /-- The two halves of an edge are exchanged. -/
  pair_pair (e : HalfEdge X Y) : pair (pair e) = e
  /-- The half-edges not in use are fixed, and no half-edge in use is glued to itself. -/
  pair_eq_self (e : HalfEdge X Y) : pair e = e ↔ e ∉ ends
  /-- A trivalent vertex is in use with all three of its half-edges. -/
  inner_mem (v : ℕ) (k k' : Fin 3) : HalfEdge.inner v k ∈ ends → HalfEdge.inner v k' ∈ ends

namespace JacobiDiagram

variable {X : TangleSkeleton} {Y : Type*}

/-- The degree of a Jacobi diagram: half the number of vertices of its dashed graph, the
trivalent vertices (one for three half-edges in use) and the univalent ones, legs and feet. -/
def degree (D : JacobiDiagram X Y) : ℕ :=
  ((D.ends.filter (·.isInner)).card / 3 + (D.ends.filter (!·.isInner)).card) / 2

/-- Every component of the dashed graph has a univalent vertex: from each half-edge in use one
reaches a leg or a foot along edges and through trivalent vertices. -/
def IsBoundaryConnected (D : JacobiDiagram X Y) : Prop :=
  ∀ e ∈ D.ends, ∃ e' : HalfEdge X Y, e'.isInner = false ∧ Relation.ReflTransGen
    (fun a b => b = D.pair a ∨ ∃ v k k', a = .inner v k ∧ b = .inner v k') e e'

/-- No edge of the diagram joins two univalent vertices: the partner of a leg or of a foot is a
half-edge at a trivalent vertex. -/
def IsStrutless (D : JacobiDiagram X Y) : Prop :=
  ∀ e ∈ D.ends, e.isInner = false → (D.pair e).isInner = true

/-- The diagram `D'` is the diagram `D` with its half-edges renamed by the bijection `σ`: the
half-edge `σ e` plays in `D'` the part that `e` plays in `D`, so the edges of `D'` join `σ e` to
`σ e'` whenever an edge of `D` joins `e` to `e'`.

See more: bar-natan-le-thurston-wheels p.8 -/
def IsRelabel (σ : Equiv.Perm (HalfEdge X Y)) (D D' : JacobiDiagram X Y) : Prop :=
  ∀ e, D'.pair (σ e) = σ (D.pair e)

/-- Two Jacobi diagrams are isomorphic: a renaming of the half-edges carries `D` to `D'`,
sending the three half-edges of a trivalent vertex to those of a trivalent vertex in the same
cyclic order, each leg to a leg with the same label, and the feet on a component of the skeleton
to feet on the same component, in the same order along an arc and in the same cyclic order along
a circle.

See more: bar-natan-le-thurston-wheels p.8 -/
def IsIso (D D' : JacobiDiagram X Y) : Prop :=
  ∃ σ, IsRelabel σ D D' ∧ (∀ v, ∃ w r, ∀ k, σ (.inner v k) = .inner w (k + r)) ∧
    (∀ y n, ∃ m, σ (.leg y n) = .leg y m) ∧ ∃ φ : Fin X.circles ⊕ Fin X.arcs → ℕ → ℕ,
      (∀ j t, σ (.foot j t) = .foot j (φ j t)) ∧
      (∀ a s t, .foot (.inr a) s ∈ D.ends → .foot (.inr a) t ∈ D.ends → s < t →
        φ (.inr a) s < φ (.inr a) t) ∧
      ∀ j s t u, .foot j s ∈ D.ends → .foot j t ∈ D.ends → .foot j u ∈ D.ends → s < t →
        t < u → φ j s < φ j t ∧ φ j t < φ j u ∨ φ j t < φ j u ∧ φ j u < φ j s ∨
          φ j u < φ j s ∧ φ j s < φ j t

/-- Isomorphism of Jacobi diagrams is reflexive, symmetric and transitive. -/
theorem isIso_equivalence : Equivalence (IsIso (X := X) (Y := Y)) := by
  have hmem : ∀ {σ : Equiv.Perm (HalfEdge X Y)} {D D' : JacobiDiagram X Y},
      IsRelabel σ D D' → ∀ e, σ e ∈ D'.ends ↔ e ∈ D.ends := fun {σ D D'} h e => by
    rw [← not_iff_not, ← D'.pair_eq_self, ← D.pair_eq_self, h, σ.apply_eq_iff_eq]
  have cyc : ∀ {P : ℕ → Prop} {φ : ℕ → ℕ}, (∀ s t u, P s → P t → P u → s < t → t < u →
      φ s < φ t ∧ φ t < φ u ∨ φ t < φ u ∧ φ u < φ s ∨ φ u < φ s ∧ φ s < φ t) →
      ∀ {a b c : ℕ}, P a → P b → P c → (a < b ∧ b < c ∨ b < c ∧ c < a ∨ c < a ∧ a < b) →
      φ a < φ b ∧ φ b < φ c ∨ φ b < φ c ∧ φ c < φ a ∨ φ c < φ a ∧ φ a < φ b := by
    intro P φ h a b c ha hb hc habc
    rcases habc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h a b c ha hb hc h1 h2
    · have := h b c a hb hc ha h1 h2; omega
    · have := h c a b hc ha hb h1 h2; omega
  refine ⟨fun D => ?_, fun {D D'} h => ?_, fun {D D' D''} h h' => ?_⟩
  · exact ⟨1, fun _ => rfl, fun v => ⟨v, 0, fun k => by rw [add_zero]; rfl⟩,
      fun _ n => ⟨n, rfl⟩, fun _ t => t, fun _ _ => rfl, fun _ _ _ _ _ h => h,
      fun _ _ _ _ _ _ _ h1 h2 => Or.inl ⟨h1, h2⟩⟩
  · obtain ⟨σ, hσ, hv, hl, φ, hf, harc, hcyc⟩ := h
    have hσ' : IsRelabel σ⁻¹ D' D := fun e => by
      have := hσ (σ⁻¹ e)
      rw [show σ (σ⁻¹ e) = e from σ.apply_symm_apply e] at this
      rw [this]; exact (σ.symm_apply_apply _).symm
    have hfoot : ∀ j t, ∃ t', σ⁻¹ (.foot j t) = .foot j t' := by
      intro j t
      have he := (show σ (σ⁻¹ (.foot j t)) = .foot j t from σ.apply_symm_apply _)
      generalize σ⁻¹ (.foot j t) = e at he ⊢
      rcases e with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j', t'⟩
      · obtain ⟨w, r, hw⟩ := hv v; rw [hw] at he; cases he
      · obtain ⟨m, hm⟩ := hl y n; rw [hm] at he; cases he
      · rw [hf] at he; cases he; exact ⟨t', rfl⟩
    choose ψ hψ using hfoot
    have hφψ : ∀ j t, φ j (ψ j t) = t := fun j t => by
      have := (show σ (σ⁻¹ (.foot j t)) = .foot j t from σ.apply_symm_apply _)
      rw [hψ, hf] at this; exact (HalfEdge.foot.inj this).2
    have hm : ∀ j t, .foot j t ∈ D'.ends → .foot j (ψ j t) ∈ D.ends := fun j t h => by
      rw [← hmem hσ, hf, hφψ]; exact h
    refine ⟨σ⁻¹, hσ', fun w => ?_, fun y n => ?_, ψ, hψ, fun a s t hs ht hst => ?_,
      fun j s t u hs ht hu hst htu => ?_⟩
    · have he := (show σ (σ⁻¹ (.inner w 0)) = .inner w 0 from σ.apply_symm_apply _)
      generalize σ⁻¹ (.inner w 0) = e at he
      rcases e with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j', t'⟩
      · obtain ⟨w', r, hw⟩ := hv v
        rw [hw] at he; obtain ⟨rfl, -⟩ := HalfEdge.inner.inj he
        refine ⟨v, -r, fun k' => ?_⟩
        rw [Equiv.Perm.inv_eq_iff_eq, hw, neg_add_cancel_right]
      · obtain ⟨m, hm⟩ := hl y n; rw [hm] at he; cases he
      · rw [hf] at he; cases he
    · have he := (show σ (σ⁻¹ (.leg y n)) = .leg y n from σ.apply_symm_apply _)
      generalize σ⁻¹ (.leg y n) = e at he ⊢
      rcases e with ⟨v, k⟩ | ⟨y', m⟩ | ⟨j', t'⟩
      · obtain ⟨w, r, hw⟩ := hv v; rw [hw] at he; cases he
      · obtain ⟨m', hm⟩ := hl y' m; rw [hm] at he; cases he; exact ⟨m, rfl⟩
      · rw [hf] at he; cases he
    · have h1 := hm _ _ hs
      have h2 := hm _ _ ht
      rcases lt_trichotomy (ψ (.inr a) s) (ψ (.inr a) t) with h | h | h
      · exact h
      · have := congrArg (φ (.inr a)) h; rw [hφψ, hφψ] at this; omega
      · have := harc a _ _ h2 h1 h; rw [hφψ, hφψ] at this; omega
    · have h1 := hm _ _ hs
      have h2 := hm _ _ ht
      have h3 := hm _ _ hu
      have e1 := hφψ j s
      have e2 := hφψ j t
      have e3 := hφψ j u
      by_contra hn
      have hne : ψ j s ≠ ψ j t ∧ ψ j t ≠ ψ j u ∧ ψ j u ≠ ψ j s := by
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
          · have := congrArg (φ j) h; omega
      have := cyc (P := fun x => .foot j x ∈ D.ends) (hcyc j) h1 h3 h2 (by omega)
      omega
  · obtain ⟨σ, hσ, hv, hl, φ, hf, harc, hcyc⟩ := h
    obtain ⟨τ, hτ, hv', hl', φ', hf', harc', hcyc'⟩ := h'
    have hm : ∀ j t, .foot j t ∈ D.ends → .foot j (φ j t) ∈ D'.ends := fun j t h => by
      rw [← hf, hmem hσ]; exact h
    refine ⟨τ * σ, fun e => by rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hτ, hσ],
      fun v => ?_, fun y n => ?_, fun j t => φ' j (φ j t),
      fun j t => by rw [Equiv.Perm.mul_apply, hf, hf'], fun a s t hs ht hst =>
        harc' a _ _ (hm _ _ hs) (hm _ _ ht) (harc a s t hs ht hst),
      fun j s t u hs ht hu hst htu => ?_⟩
    · obtain ⟨w, r, hw⟩ := hv v
      obtain ⟨w', r', hw'⟩ := hv' w
      exact ⟨w', r + r', fun k => by rw [Equiv.Perm.mul_apply, hw, hw', add_assoc]⟩
    · obtain ⟨m, hm⟩ := hl y n
      obtain ⟨m', hm'⟩ := hl' y m
      exact ⟨m', by rw [Equiv.Perm.mul_apply, hm, hm']⟩
    · exact cyc (P := fun x => .foot j x ∈ D'.ends) (hcyc' j) (hm _ _ hs)
        (hm _ _ ht) (hm _ _ hu) (hcyc j s t u hs ht hu hst htu)

/-- Isomorphism of Jacobi diagrams, as an equivalence relation.

See more: bar-natan-le-thurston-wheels p.8 -/
def isoSetoid (X : TangleSkeleton) (Y : Type*) : Setoid (JacobiDiagram X Y) where
  r := IsIso
  iseqv := isIso_equivalence

open Classical in
/-- The diagram `D'` is the diagram `D` with the orientation of one trivalent vertex `v`
reversed: the half-edges `1` and `2` of `v` have exchanged their places.

See more: bar-natan-le-thurston-wheels p.8 -/
def IsAS (D D' : JacobiDiagram X Y) : Prop :=
  ∃ v, .inner v 0 ∈ D.ends ∧ IsRelabel (Equiv.swap (.inner v 1) (.inner v 2)) D D'

open Classical in
/-- The three diagrams of an IHX relation: `D₁` has an edge between the half-edges `0` of two
trivalent vertices `u` and `w`, and `D₂`, `D₃` arise from it by moving cyclically, once and
twice, three of the four other half-edges at `u` and `w`: `inner u 1`, `inner u 2` and
`inner w 1`. -/
def IsIHX (D₁ D₂ D₃ : JacobiDiagram X Y) : Prop :=
  ∃ u w, u ≠ w ∧ D₁.pair (.inner u 0) = .inner w 0 ∧
    IsRelabel (Equiv.swap (.inner u 1) (.inner u 2) * Equiv.swap (.inner u 2) (.inner w 1))
      D₁ D₂ ∧
    IsRelabel (Equiv.swap (.inner u 1) (.inner u 2) * Equiv.swap (.inner u 2) (.inner w 1))
      D₂ D₃

open Classical in
/-- The three diagrams of an STU relation: in `S` the half-edge `0` of a trivalent vertex `v`
ends at the point `t` of the component `j` of the skeleton, and no foot of `S` lies after `t`
up to the point `t'`; in `T` the vertex is gone and the two other edges at `v` end at `t` and
`t'`; `U` is `T` with these two feet exchanged. -/
def IsSTU (S T U : JacobiDiagram X Y) : Prop :=
  ∃ v j t t', t < t' ∧ S.pair (.inner v 0) = .foot j t ∧
    (∀ s, t < s → s ≤ t' → .foot j s ∉ S.ends) ∧
    IsRelabel (Equiv.swap (.foot j t) (.foot j t')) T U ∧
    ∀ e, T.pair e = if e = .foot j t then
        (if S.pair (.inner v 1) = .inner v 2 then .foot j t' else S.pair (.inner v 2))
      else if e = .foot j t' then
        (if S.pair (.inner v 1) = .inner v 2 then .foot j t else S.pair (.inner v 1))
      else if ∃ k, e = .inner v k then e else if e = S.pair (.inner v 1) then .foot j t' else
      if e = S.pair (.inner v 2) then .foot j t else S.pair e

/-- The relators of the space of Jacobi diagrams on `X ∪ Y`, as formal combinations of diagrams:
`D - D'` for two isomorphic diagrams, the antisymmetry relator `D + D'`, where `D'` is `D` with
the orientation of one trivalent vertex reversed, the IHX relator `D₁ + D₂ + D₃`, and the STU
relator `S - T + U`.

See more: bar-natan-le-thurston-wheels p.8
Convention: the relations of the source (isomorphic diagrams are equal, AS, IHX, STU) are the case `asihx = true`, the one that `JacobiSpace` uses. At `false` only isomorphism and STU remain: a second set of relations, used for connected diagrams on a circle or a line, not the source's. -/
inductive Relator (R : Type*) [CommRing R] (asihx : Bool) : (JacobiDiagram X Y →₀ R) → Prop
  | iso {D D'} : IsIso D D' → Relator R asihx (.single D 1 - .single D' 1)
  | as {D D'} : asihx → IsAS D D' → Relator R asihx (.single D 1 + .single D' 1)
  | ihx {D₁ D₂ D₃} : asihx → IsIHX D₁ D₂ D₃ →
      Relator R asihx (.single D₁ 1 + .single D₂ 1 + .single D₃ 1)
  | stu {S T U} : IsSTU S T U → Relator R asihx (.single S 1 - .single T 1 + .single U 1)

/-- The set `S` of half-edges in use is a union of components of the dashed graph: it is
closed under the pairing and holds all three half-edges of a vertex as soon as it holds one. -/
def IsUnionOfComponents (D : JacobiDiagram X Y) (S : Finset (HalfEdge X Y)) : Prop :=
  S ⊆ D.ends ∧ (∀ e ∈ S, D.pair e ∈ S) ∧ ∀ v k k', .inner v k ∈ S → .inner v k' ∈ S

open Classical in
/-- The pairing cut down to a union of components is an involution. -/
theorem restrict_pair_pair (D : JacobiDiagram X Y) (S : Finset (HalfEdge X Y))
    (h : D.IsUnionOfComponents S) (e : HalfEdge X Y) :
    (if (if e ∈ S then D.pair e else e) ∈ S then D.pair (if e ∈ S then D.pair e else e)
      else if e ∈ S then D.pair e else e) = e := by
  by_cases he : e ∈ S
  · simp only [he, h.2.1 e he, D.pair_pair, if_true]
  · simp only [he, if_false]

open Classical in
/-- The pairing cut down to a union of components fixes exactly the half-edges outside it. -/
theorem restrict_pair_eq_self (D : JacobiDiagram X Y) (S : Finset (HalfEdge X Y))
    (h : D.IsUnionOfComponents S) (e : HalfEdge X Y) :
    (if e ∈ S then D.pair e else e) = e ↔ e ∉ S := by
  by_cases he : e ∈ S
  · simp only [he, if_true, D.pair_eq_self, h.1 he, not_true_eq_false]
  · simp only [he, if_false, not_false_eq_true]

/-- A union of components holds all three half-edges of a vertex as soon as it holds one. -/
theorem restrict_inner_mem (D : JacobiDiagram X Y) (S : Finset (HalfEdge X Y))
    (h : D.IsUnionOfComponents S) (v : ℕ) (k k' : Fin 3) (hv : HalfEdge.inner v k ∈ S) :
    HalfEdge.inner v k' ∈ S :=
  h.2.2 v k k' hv

open Classical in
/-- The part of a diagram on a union of components of its dashed graph. -/
def restrict (D : JacobiDiagram X Y) (S : Finset (HalfEdge X Y))
    (h : D.IsUnionOfComponents S) : JacobiDiagram X Y where
  ends := S
  pair e := if e ∈ S then D.pair e else e
  pair_pair := restrict_pair_pair D S h
  pair_eq_self := restrict_pair_eq_self D S h
  inner_mem := restrict_inner_mem D S h

open Classical in
/-- The complement of a union of components is a union of components. -/
theorem IsUnionOfComponents.sdiff {D : JacobiDiagram X Y} {S : Finset (HalfEdge X Y)}
    (h : D.IsUnionOfComponents S) : D.IsUnionOfComponents (D.ends \ S) := by
  have hm : ∀ e ∈ D.ends, D.pair e ∈ D.ends := fun e he => by
    by_contra hn
    exact (D.pair_eq_self e).1
      (by rw [← (D.pair_eq_self _).2 hn, D.pair_pair]) he
  refine ⟨Finset.sdiff_subset, fun e he => ?_, fun v k k' hv => ?_⟩
  · simp only [Finset.mem_sdiff] at he ⊢
    exact ⟨hm e he.1, fun hp => he.2 (D.pair_pair e ▸ h.2.1 _ hp)⟩
  · simp only [Finset.mem_sdiff] at hv ⊢
    exact ⟨D.inner_mem v k k' hv.1, fun h' => hv.2 (h.2.2 v k' k h')⟩

open Classical in
/-- The coproduct of a diagram: the sum, over the unions `S` of components of its dashed
graph, of the part of the diagram on `S` tensor the part on the other components. -/
def coproduct (R : Type*) [CommRing R] (D : JacobiDiagram X Y) :
    (JacobiDiagram X Y →₀ R) ⊗[R] (JacobiDiagram X Y →₀ R) :=
  ∑ S ∈ D.ends.powerset, if h : D.IsUnionOfComponents S then .single (D.restrict S h) 1 ⊗ₜ
    .single (D.restrict (D.ends \ S) h.sdiff) 1 else 0

/-- The coproduct on formal combinations of Jacobi diagrams: a diagram `D` is sent to the sum,
over the unions `S` of components of its dashed graph, of the part of `D` on `S` tensor the part
of `D` on the other components.

See more: cdm-vassiliev-book p.145
Convention: this is the map on formal combinations of diagrams, before the relations; it respects them and induces `JacobiSpace.coproduct` on the space. It is given for every skeleton `X` and labels `Y`; the open diagrams of the source are the case of the empty skeleton. -/
def linearCoproduct (R : Type*) [CommRing R] :
    (JacobiDiagram X Y →₀ R) →ₗ[R] (JacobiDiagram X Y →₀ R) ⊗[R] (JacobiDiagram X Y →₀ R) :=
  Finsupp.linearCombination R (coproduct R)

/-- The diagram `F` is the disjoint union of the diagrams `D` and `E`, which use different
half-edges: its half-edges in use are those of `D` and those of `E`, paired as in `D` and as in
`E`.

See more: bar-natan-le-thurston-wheels p.8
See more: bar-natan-le-thurston-wheels p.7 -/
def IsDisjUnion (D E F : JacobiDiagram X Y) : Prop :=
  Disjoint D.ends E.ends ∧ (∀ e, e ∈ F.ends ↔ e ∈ D.ends ∨ e ∈ E.ends) ∧
    (∀ e ∈ D.ends, F.pair e = D.pair e) ∧ ∀ e ∈ E.ends, F.pair e = E.pair e

/-- The relations of the algebra of Jacobi diagrams without skeleton, with legs labelled by
`L`, on the free algebra on the diagrams: the product of two diagrams is their disjoint union,
the empty diagram is the unit, and the relators of the space of diagrams vanish. The quotient
is the graded algebra of open diagrams, in which components without legs are allowed.

See more: standard textbooks
Convention: the uncompleted algebra, spanned by finite combinations of diagrams with legs labelled by `L`; the degree completion of entries p.10782 is `JacobiAlgebra.completionSubalgebra`, built on it. -/
inductive AlgRel (R : Type*) [CommRing R] (L : Type*) :
    FreeAlgebra R (JacobiDiagram (.twist 0) L) → FreeAlgebra R (JacobiDiagram (.twist 0) L) →
      Prop
  | union {D E F} : IsDisjUnion D E F → AlgRel R L (.ι R D * .ι R E) (.ι R F)
  | empty {D : JacobiDiagram (.twist 0) L} : D.ends = ∅ → AlgRel R L (.ι R D) 1
  | relator {r} : Relator R true r →
      AlgRel R L (Finsupp.linearCombination R (FreeAlgebra.ι R) r) 0

end JacobiDiagram

/-- The Jacobi diagram of a chord diagram on a line, placed on the component `j` of the
skeleton: its half-edges are the feet `foot j t` at the end points `t` of the chords, paired as
the chords pair them; it has no trivalent vertex.

See more: bar-natan-vassiliev-invariants p.6
See more: cdm-vassiliev-book p.127
See more: cdm-vassiliev-book p.128
Convention: the part given is the diagrams without internal vertex, the chord diagrams: the chords of `C` are the dashed lines and their `2 * C.degree` end points the external vertices, at the places `0`, `1`, … of the component `j` in its orientation. The source's circle is a skeleton of one circle. -/
def LinearChordDiagram.toJacobiDiagram {X : TangleSkeleton} (C : LinearChordDiagram)
    (j : Fin X.circles ⊕ Fin X.arcs) : JacobiDiagram X Empty where
  ends := (Finset.range (2 * C.degree)).image (HalfEdge.foot j)
  pair
    | .foot j' t => if j' = j then .foot j (C.pair t) else .foot j' t
    | e => e
  pair_pair
    | .foot j' t => by
      by_cases h : j' = j
      · simp only [h, if_true, C.pair_pair]
      · simp only [h, if_false]
    | .inner .. | .leg .. => rfl
  pair_eq_self
    | .foot j' t => by
      by_cases h : j' = j
      · subst h
        simp only [if_true, HalfEdge.foot.injEq, true_and, C.pair_eq_self, Finset.mem_image,
          Finset.mem_range, not_exists, not_and]
        exact ⟨fun h' t' ht' he => by omega, fun h' => not_lt.1 fun ht => h' t ht rfl⟩
      · simp only [h, if_false, Finset.mem_image, HalfEdge.foot.injEq, Ne.symm h, false_and,
          and_false, exists_false, not_false_eq_true]
    | .inner .. | .leg .. => by
      simp only [Finset.mem_image, reduceCtorEq, and_false, exists_false, not_false_eq_true]
  inner_mem _ _ _ h := by
    simp only [Finset.mem_image, reduceCtorEq, and_false, exists_false] at h

/-- A Chinese character diagram with names for its half-edges: a Jacobi diagram on one oriented
circle, without labels, in which every component of the dashed graph reaches the circle, so that
the circle and the dashed lines form a connected graph. Two of them that differ by a renaming of
the half-edges stand for the same diagram, the class `ChineseCharacterDiagram.mk`.

See more: bar-natan-vassiliev-invariants p.6
See more: cdm-vassiliev-book p.127
See more: cdm-vassiliev-book p.128
Convention: the orientation at an internal vertex `v` is the cyclic order of its half-edges `inner v 0`, `inner v 1`, `inner v 2`; the points `foot j t` on the circle follow its orientation as `t` grows. The diagram has names for its half-edges and is taken up to renaming in `ChineseCharacterDiagram.mk`. -/
abbrev NamedChineseCharacterDiagram : Type :=
  {D : JacobiDiagram ((TangleSkeleton.twist 0).withCircles 1) Empty // D.IsBoundaryConnected}

/-- The Chinese character diagrams: the diagrams with named half-edges on one oriented circle,
up to isomorphism. -/
def ChineseCharacterDiagram : Type :=
  Quotient ((JacobiDiagram.isoSetoid _ _).comap
    (Subtype.val : NamedChineseCharacterDiagram → JacobiDiagram _ Empty))

/-- The Chinese character diagram of a diagram with named half-edges: its class under the
isomorphisms of Jacobi diagrams, the renamings of the half-edges that keep the cyclic order at
each internal vertex and the cyclic order of the points on the circle.

See more: bar-natan-vassiliev-invariants p.6
See more: cdm-vassiliev-book p.127
See more: cdm-vassiliev-book p.128
Convention: the set of the source is the type `ChineseCharacterDiagram` of these classes: two named diagrams are identified when a renaming of the half-edges carries one to the other, keeping the cyclic order `0`, `1`, `2` at each internal vertex and the cyclic order of the feet on the circle. -/
def ChineseCharacterDiagram.mk (D : NamedChineseCharacterDiagram) : ChineseCharacterDiagram :=
  Quotient.mk _ D

/-- Isomorphic Jacobi diagrams have the same degree. -/
theorem JacobiDiagram.degree_eq_of_isIso {X : TangleSkeleton} {Y : Type*}
    {D D' : JacobiDiagram X Y} (h : D.IsIso D') : D.degree = D'.degree := by
  obtain ⟨σ, hσ, hv, hl, φ, hf, -, -⟩ := h
  have hmem : ∀ x, σ x ∈ D'.ends ↔ x ∈ D.ends := fun x => by
    rw [← not_iff_not, ← D'.pair_eq_self, ← D.pair_eq_self, hσ, σ.apply_eq_iff_eq]
  have hends : D'.ends = D.ends.map σ.toEmbedding := Finset.ext fun e => by
    rw [Finset.mem_map_equiv, ← hmem, Equiv.apply_symm_apply]
  have hin : ∀ e, (σ e).isInner = e.isInner := by
    rintro (⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩)
    · obtain ⟨w, r, hw⟩ := hv v; rw [hw]; rfl
    · obtain ⟨m, hm⟩ := hl y n; rw [hm]; rfl
    · rw [hf]; rfl
  simp only [JacobiDiagram.degree, hends, Finset.filter_map, Finset.card_map,
    Function.comp_def, Equiv.coe_toEmbedding, hin]

/-- The degree of a Chinese character diagram: the degree of any diagram with named
half-edges in its class. -/
def ChineseCharacterDiagram.degree : ChineseCharacterDiagram → ℕ :=
  Quotient.lift (·.1.degree) fun _ _ h => JacobiDiagram.degree_eq_of_isIso h

/-- A Jacobi diagram on one oriented line with names for its half-edges: a diagram without
labels in which every component of the dashed graph reaches the line. -/
abbrev NamedLongJacobiDiagram : Type :=
  {D : JacobiDiagram (TangleSkeleton.twist 1) Empty // D.IsBoundaryConnected}

/-- The Jacobi diagrams on one oriented line: the diagrams with named half-edges up to
isomorphism. -/
def LongJacobiDiagram : Type :=
  Quotient ((JacobiDiagram.isoSetoid _ _).comap
    (Subtype.val : NamedLongJacobiDiagram → JacobiDiagram _ Empty))

/-- The Jacobi diagram on the line of a diagram with named half-edges: its class under
isomorphism.

See more: bar-natan-vassiliev-invariants p.16 -/
def LongJacobiDiagram.mk (D : NamedLongJacobiDiagram) : LongJacobiDiagram :=
  Quotient.mk _ D

/-- The space of Jacobi diagrams on one oriented line: the combinations of diagrams with named
half-edges modulo isomorphism and the STU relation. -/
abbrev LongJacobiSpace (R : Type*) [CommRing R] : Type _ :=
  (NamedLongJacobiDiagram →₀ R) ⧸
    Submodule.span R {r : NamedLongJacobiDiagram →₀ R |
      JacobiDiagram.Relator R false (r.mapDomain Subtype.val)}

/-- The space of Jacobi diagrams on `X ∪ Y` before completion: the formal combinations of
diagrams with coefficients in `R` modulo the antisymmetry, IHX and STU relations, isomorphic
diagrams being identified.

See more: bar-natan-le-thurston-wheels p.8 -/
abbrev JacobiSpace (R : Type*) [CommRing R] (X : TangleSkeleton) (Y : Type*) : Type _ :=
  (JacobiDiagram X Y →₀ R) ⧸ Submodule.span R {r | JacobiDiagram.Relator R true r}

namespace JacobiSpace

variable (R : Type*) [CommRing R] (X : TangleSkeleton) (Y : Type*)

/-- The part of degree `n` of the space of Jacobi diagrams: the span of the classes of the
diagrams of degree `n`.

See more: bar-natan-le-thurston-wheels p.8 -/
def gradedPart (n : ℕ) : Submodule R (JacobiSpace R X Y) :=
  Submodule.span R ((fun D => Submodule.Quotient.mk (.single D 1)) '' {D | D.degree = n})

/-- The completion of the space of Jacobi diagrams by the degree: the families with one
element of each degree.

See more: bar-natan-le-thurston-wheels p.8 -/
abbrev Completion : Type _ := ∀ n : ℕ, ↥(gradedPart R X Y n)

open Classical JacobiDiagram in
/-- Leaving out the diagrams with a component without univalent vertices keeps the span of the
relators: each relator has all or none of its diagrams of this kind. -/
theorem span_relator_le_comap_univalent :
    Submodule.span R {r : JacobiDiagram X Y →₀ R | Relator R true r} ≤
      (Submodule.span R {r : JacobiDiagram X Y →₀ R | Relator R true r}).comap
        (Finsupp.linearCombination R fun D =>
          if D.IsBoundaryConnected then Finsupp.single D 1 else 0) := by
  have hrel : ∀ {σ : Equiv.Perm (HalfEdge X Y)} {D D' : JacobiDiagram X Y},
      IsRelabel σ D D' → (∀ e, (σ e).isInner = e.isInner) →
      (∀ v k k', Relation.ReflTransGen (fun a b => b = D'.pair a ∨
        ∃ x l l', a = .inner x l ∧ b = .inner x l') (σ (.inner v k)) (σ (.inner v k'))) →
      D.IsBoundaryConnected → D'.IsBoundaryConnected := by
    intro σ D D' h hin hv hD e he
    have hm : σ.symm e ∈ D.ends := by
      by_contra hn
      refine (D'.pair_eq_self e).1 ?_ he
      have := h (σ.symm e)
      rwa [(D.pair_eq_self _).2 hn, Equiv.apply_symm_apply] at this
    obtain ⟨u, hu, hp⟩ := hD _ hm
    refine ⟨σ u, by rw [hin]; exact hu, ?_⟩
    rw [← Equiv.apply_symm_apply σ e]
    clear hu
    induction hp with
    | refl => exact .refl
    | tail _ hbc ih =>
      rcases hbc with rfl | ⟨v, k, k', rfl, rfl⟩
      · exact ih.tail (Or.inl (h _).symm)
      · exact ih.trans (hv v k k')
  have hiso : ∀ {D D' : JacobiDiagram X Y}, IsIso D D' → D.IsBoundaryConnected →
      D'.IsBoundaryConnected := by
    intro D D' h hD
    obtain ⟨σ, hσ, hv, hl, φ, hf, -, -⟩ := h
    refine hrel hσ ?_ (fun v k k' => ?_) hD
    · rintro (⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩)
      · obtain ⟨w, r, hw⟩ := hv v; rw [hw]; rfl
      · obtain ⟨m, hm⟩ := hl y n; rw [hm]; rfl
      · rw [hf]; rfl
    · obtain ⟨w, r, hw⟩ := hv v
      rw [hw, hw]
      exact .single (Or.inr ⟨w, _, _, rfl, rfl⟩)
  have mv_swap : ∀ {u w x x' : ℕ} (k k' : Fin 3), (x = u ∨ x = w) → (x' = u ∨ x' = w) →
      ∀ e, Equiv.swap (HalfEdge.inner (X := X) (Y := Y) x k) (.inner x' k') e = e ∨
        ∃ y l y' l', e = .inner y l ∧
          Equiv.swap (HalfEdge.inner (X := X) (Y := Y) x k) (.inner x' k') e =
            .inner y' l' ∧ (y = u ∨ y = w) ∧ (y' = u ∨ y' = w) := by
    intro u w x x' k k' hx hx' e
    rw [Equiv.swap_apply_def]
    split_ifs with h1 h2
    · exact Or.inr ⟨x, k, x', k', h1, rfl, hx, hx'⟩
    · exact Or.inr ⟨x', k', x, k, h2, rfl, hx', hx⟩
    · exact Or.inl rfl
  have mv_mul : ∀ {u w : ℕ} {σ τ : Equiv.Perm (HalfEdge X Y)},
      (∀ e, σ e = e ∨ ∃ y l y' l', e = .inner y l ∧ σ e = .inner y' l' ∧
        (y = u ∨ y = w) ∧ (y' = u ∨ y' = w)) →
      (∀ e, τ e = e ∨ ∃ y l y' l', e = .inner y l ∧ τ e = .inner y' l' ∧
        (y = u ∨ y = w) ∧ (y' = u ∨ y' = w)) →
      ∀ e, (σ * τ) e = e ∨ ∃ y l y' l', e = .inner y l ∧ (σ * τ) e = .inner y' l' ∧
        (y = u ∨ y = w) ∧ (y' = u ∨ y' = w) := by
    intro u w σ τ hσ hτ e
    rw [Equiv.Perm.mul_apply]
    rcases hτ e with h | ⟨x, k, x', k', rfl, h, hx, hx'⟩
    · rw [h]; exact hσ e
    · rw [h]
      rcases hσ (.inner x' k') with h' | ⟨y, l, y', l', he, h', -, hy'⟩
      · exact Or.inr ⟨x, k, x', k', rfl, h', hx, hx'⟩
      · exact Or.inr ⟨x, k, y', l', rfl, h', hx, hy'⟩
  have hmv : ∀ {σ : Equiv.Perm (HalfEdge X Y)} {D D' : JacobiDiagram X Y} {u w : ℕ},
      IsRelabel σ D D' → (∀ e, σ e = e ∨ ∃ y l y' l', e = .inner y l ∧
        σ e = .inner y' l' ∧ (y = u ∨ y = w) ∧ (y' = u ∨ y' = w)) →
      (u ≠ w → D'.pair (.inner u 0) = .inner w 0) → D.IsBoundaryConnected →
      D'.IsBoundaryConnected := by
    intro σ D D' u w h hσ huw hD
    have s1 : ∀ x k k', Relation.ReflTransGen (fun a b => b = D'.pair a ∨
        ∃ x l l', a = .inner x l ∧ b = .inner x l') (.inner x k) (.inner x k') :=
      fun x k k' => .single (Or.inr ⟨x, k, k', rfl, rfl⟩)
    have hc : ∀ x x' k k', (x = u ∨ x = w) → (x' = u ∨ x' = w) →
        Relation.ReflTransGen (fun a b => b = D'.pair a ∨
          ∃ x l l', a = .inner x l ∧ b = .inner x l') (.inner x k) (.inner x' k') := by
      intro x x' k k' hx hx'
      by_cases hxx : x = x'
      · subst hxx; exact s1 _ _ _
      have hne : u ≠ w := by rintro rfl; omega
      have e1 := huw hne
      have e2 : D'.pair (.inner w 0) = .inner u 0 := by rw [← e1, D'.pair_pair]
      rcases hx with rfl | rfl <;> rcases hx' with rfl | rfl
      · exact absurd rfl hxx
      · exact ((s1 _ k 0).tail (Or.inl e1.symm)).trans (s1 _ _ _)
      · exact ((s1 _ k 0).tail (Or.inl e2.symm)).trans (s1 _ _ _)
      · exact absurd rfl hxx
    refine hrel h (fun e => ?_) (fun v k k' => ?_) hD
    · rcases hσ e with he | ⟨x, k, x', k', rfl, he, -⟩
      · rw [he]
      · rw [he]; rfl
    · rcases hσ (.inner v k) with h1 | ⟨x, k1, x1, k1', he1, h1, hx, hx1⟩ <;>
        rcases hσ (.inner v k') with h2 | ⟨y, k2, x2, k2', he2, h2, hy, hx2⟩
      · rw [h1, h2]; exact s1 _ _ _
      · obtain ⟨rfl, -⟩ := HalfEdge.inner.inj he2; rw [h1, h2]; exact hc _ _ _ _ hy hx2
      · obtain ⟨rfl, -⟩ := HalfEdge.inner.inj he1; rw [h1, h2]; exact hc _ _ _ _ hx1 hx
      · rw [h1, h2]; exact hc _ _ _ _ hx1 hx2
  have hsymm : ∀ {σ : Equiv.Perm (HalfEdge X Y)} {D D' : JacobiDiagram X Y},
      IsRelabel σ D D' → IsRelabel σ⁻¹ D' D := fun {σ D D'} h e => by
    have := h (σ⁻¹ e)
    rw [show σ (σ⁻¹ e) = e from σ.apply_symm_apply e] at this
    rw [this]; exact (σ.symm_apply_apply _).symm
  have has : ∀ {D D' : JacobiDiagram X Y}, IsAS D D' →
      (D.IsBoundaryConnected ↔ D'.IsBoundaryConnected) := by
    intro D D' h
    obtain ⟨v, -, hσ⟩ := h
    have hm := mv_swap (u := v) (w := v) 1 2 (Or.inl rfl) (Or.inl rfl)
    have hσ' := hsymm hσ
    rw [Equiv.swap_inv] at hσ'
    exact ⟨hmv hσ hm (fun h => absurd rfl h), hmv hσ' hm (fun h => absurd rfl h)⟩
  have hihx : ∀ {D₁ D₂ D₃ : JacobiDiagram X Y}, IsIHX D₁ D₂ D₃ →
      (D₁.IsBoundaryConnected ↔ D₂.IsBoundaryConnected) ∧
        (D₂.IsBoundaryConnected ↔ D₃.IsBoundaryConnected) := by
    intro D₁ D₂ D₃ h
    obtain ⟨u, w, huw, hp, h12, h23⟩ := h
    have hm := mv_mul (mv_swap (u := u) (w := w) 1 2 (Or.inl rfl) (Or.inl rfl))
      (mv_swap 2 1 (Or.inl rfl) (Or.inr rfl))
    have hm' := mv_mul (mv_swap (u := u) (w := w) 2 1 (Or.inl rfl) (Or.inr rfl))
      (mv_swap 1 2 (Or.inl rfl) (Or.inl rfl))
    have hinv : (Equiv.swap (HalfEdge.inner (X := X) (Y := Y) u 1) (HalfEdge.inner u 2) *
        Equiv.swap (HalfEdge.inner u 2) (HalfEdge.inner w 1))⁻¹ =
        Equiv.swap (HalfEdge.inner u 2) (HalfEdge.inner w 1) *
          Equiv.swap (HalfEdge.inner u 1) (HalfEdge.inner u 2) := by
      rw [mul_inv_rev, Equiv.swap_inv, Equiv.swap_inv]
    have h21 := hsymm h12
    have h32 := hsymm h23
    rw [hinv] at h21 h32
    have hfix : ∀ x, x = u ∨ x = w →
        (Equiv.swap (HalfEdge.inner (X := X) (Y := Y) u 1) (HalfEdge.inner u 2) *
          Equiv.swap (HalfEdge.inner u 2) (HalfEdge.inner w 1) : Equiv.Perm (HalfEdge X Y))
            (HalfEdge.inner x 0) = HalfEdge.inner x 0 := by
      intro x _
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def, HalfEdge.inner.injEq,
        Fin.reduceEq, and_false, if_false]
    have hp2 : D₂.pair (.inner u 0) = .inner w 0 := by
      rw [← hfix u (Or.inl rfl), h12, hp, hfix w (Or.inr rfl)]
    have hp3 : D₃.pair (.inner u 0) = .inner w 0 := by
      rw [← hfix u (Or.inl rfl), h23, hp2, hfix w (Or.inr rfl)]
    exact ⟨⟨hmv h12 hm (fun _ => hp2), hmv h21 hm' (fun _ => hp)⟩,
      ⟨hmv h23 hm (fun _ => hp3), hmv h32 hm' (fun _ => hp2)⟩⟩
  have hstu : ∀ {S T U : JacobiDiagram X Y}, IsSTU S T U →
      (S.IsBoundaryConnected ↔ T.IsBoundaryConnected) ∧
        (T.IsBoundaryConnected ↔ U.IsBoundaryConnected) := by
    intro S T U h
    obtain ⟨v, j, t, t', htt, hS0, hgap, hTU, hT⟩ := h
    have hif : ∀ x k, HalfEdge.inner (X := X) (Y := Y) x k ≠ .foot j t ∧
        HalfEdge.inner (X := X) (Y := Y) x k ≠ .foot j t' := fun _ _ => ⟨nofun, nofun⟩
    have hin : ∀ e, (Equiv.swap (HalfEdge.foot (Y := Y) j t) (.foot j t') e).isInner =
        e.isInner := fun e => by
      rw [Equiv.swap_apply_def]
      split_ifs with h1 h2
      · rw [h1]; rfl
      · rw [h2]; rfl
      · rfl
    have hv : ∀ (E : JacobiDiagram X Y) x k k', Relation.ReflTransGen (fun a b =>
        b = E.pair a ∨ ∃ x l l', a = .inner x l ∧ b = .inner x l')
        (Equiv.swap (HalfEdge.foot (Y := Y) j t) (.foot j t') (.inner x k))
        (Equiv.swap (HalfEdge.foot (Y := Y) j t) (.foot j t') (.inner x k')) :=
      fun E x k k' => by
        rw [Equiv.swap_apply_of_ne_of_ne (hif x k).1 (hif x k).2,
          Equiv.swap_apply_of_ne_of_ne (hif x k').1 (hif x k').2]
        exact .single (Or.inr ⟨x, k, k', rfl, rfl⟩)
    have hUT := hsymm hTU
    rw [Equiv.swap_inv] at hUT
    refine ⟨?_, hrel hTU hin (hv U), hrel hUT hin (hv T)⟩
    have hSf : S.pair (.foot j t) = .inner v 0 := by rw [← hS0, S.pair_pair]
    have hpne : ∀ e ∈ S.ends, S.pair e ≠ e := fun e he h => (S.pair_eq_self e).1 h he
    have hpm : ∀ e ∈ S.ends, S.pair e ∈ S.ends := fun e he => by
      by_contra hn
      exact (S.pair_eq_self e).1 (by rw [← (S.pair_eq_self _).2 hn, S.pair_pair]) he
    have hmemk : ∀ k, HalfEdge.inner v k ∈ S.ends := fun k => S.inner_mem v 0 k (by
      by_contra hn
      have := (S.pair_eq_self _).2 hn
      rw [hS0] at this
      cases this)
    have hf'S : HalfEdge.foot j t' ∉ S.ends := hgap t' htt le_rfl
    have hvf : ∀ k, S.pair (.inner v k) = .foot j t → k = 0 := fun k hk => by
      have := congrArg S.pair hk
      rw [S.pair_pair, hSf] at this
      exact (HalfEdge.inner.inj this).2
    have hp1v : S.pair (.inner v 1) ≠ .inner v 2 → ∀ k, S.pair (.inner v 1) ≠ .inner v k := by
      intro h12 k hk
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hk
      · have := congrArg S.pair hk; rw [S.pair_pair, hS0] at this; cases this
      · exact hpne _ (hmemk 1) hk
      · exact h12 hk
    have hp2v : S.pair (.inner v 1) ≠ .inner v 2 → ∀ k, S.pair (.inner v 2) ≠ .inner v k := by
      intro h12 k hk
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hk
      · have := congrArg S.pair hk; rw [S.pair_pair, hS0] at this; cases this
      · exact h12 (by rw [← hk, S.pair_pair])
      · exact hpne _ (hmemk 2) hk
    have hp1f : S.pair (.inner v 1) ≠ .foot j t := fun h => absurd (hvf 1 h) (by decide)
    have hp2f : S.pair (.inner v 2) ≠ .foot j t := fun h => absurd (hvf 2 h) (by decide)
    have hp1f' : S.pair (.inner v 1) ≠ .foot j t' := fun h => hf'S (h ▸ hpm _ (hmemk 1))
    have hp2f' : S.pair (.inner v 2) ≠ .foot j t' := fun h => hf'S (h ▸ hpm _ (hmemk 2))
    have hp12 : S.pair (.inner v 1) ≠ S.pair (.inner v 2) := fun h => by
      have := congrArg S.pair h
      rw [S.pair_pair, S.pair_pair] at this
      exact absurd (HalfEdge.inner.inj this).2 (by decide)
    have hTp1 : S.pair (.inner v 1) ≠ .inner v 2 →
        T.pair (S.pair (.inner v 1)) = .foot j t' := fun h12 => by
      rw [hT, if_neg hp1f, if_neg hp1f', if_neg (fun ⟨k, hk⟩ => hp1v h12 k hk), if_pos rfl]
    have hTp2 : S.pair (.inner v 1) ≠ .inner v 2 →
        T.pair (S.pair (.inner v 2)) = .foot j t := fun h12 => by
      rw [hT, if_neg hp2f, if_neg hp2f', if_neg (fun ⟨k, hk⟩ => hp2v h12 k hk),
        if_neg hp12.symm, if_pos rfl]
    have hTv : ∀ k, T.pair (.inner v k) = .inner v k := fun k => by
      rw [hT, if_neg (hif v k).1, if_neg (hif v k).2, if_pos ⟨k, rfl⟩]
    have hTo : ∀ e, e ≠ .foot j t → e ≠ .foot j t' → e ≠ S.pair (.inner v 1) →
        e ≠ S.pair (.inner v 2) → (∀ k, e ≠ .inner v k) → T.pair e = S.pair e :=
      fun e h1 h2 h3 h4 h5 => by
        rw [hT, if_neg h1, if_neg h2, if_neg (fun ⟨k, hk⟩ => h5 k hk), if_neg h3, if_neg h4]
    have hSv : ∀ b, b ≠ .foot j t → b ≠ S.pair (.inner v 1) → b ≠ S.pair (.inner v 2) →
        ∀ k, S.pair b ≠ .inner v k := by
      intro b h1 h2 h3 k hk
      have hb := congrArg S.pair hk
      rw [S.pair_pair] at hb
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hb
      · exact h1 (hb.trans hS0)
      · exact h2 hb
      · exact h3 hb
    have hfi : ∀ b : HalfEdge X Y, b.isInner = true → b ≠ .foot j t ∧ b ≠ .foot j t' :=
      fun b hb => ⟨(by rintro rfl; cases hb), (by rintro rfl; cases hb)⟩
    have hl1 : ∀ b, (∀ l, b ≠ .inner v l) → b = S.pair (.inner v 1) →
        S.pair (.inner v 1) ≠ .inner v 2 := fun b hbv h1 h12 => hbv 2 (h1.trans h12)
    have hl2 : ∀ b, (∀ l, b ≠ .inner v l) → b = S.pair (.inner v 2) →
        S.pair (.inner v 1) ≠ .inner v 2 := fun b hbv h2 h12 =>
      hbv 1 (by rw [h2, ← h12, S.pair_pair])
    constructor
    · intro hS e he
      rcases e with ⟨x, k⟩ | ⟨y, n⟩ | ⟨jj, tt⟩
      rotate_left
      · exact ⟨_, rfl, .refl⟩
      · exact ⟨_, rfl, .refl⟩
      have hxv : x ≠ v := by
        rintro rfl
        exact (T.pair_eq_self _).1 (hTv k) he
      have hxv' : ∀ l, HalfEdge.inner (X := X) (Y := Y) x k ≠ .inner v l :=
        fun l h => hxv (HalfEdge.inner.inj h).1
      have heS : HalfEdge.inner x k ∈ S.ends := by
        by_cases h1 : HalfEdge.inner x k = S.pair (.inner v 1)
        · rw [h1]; exact hpm _ (hmemk 1)
        by_cases h2 : HalfEdge.inner x k = S.pair (.inner v 2)
        · rw [h2]; exact hpm _ (hmemk 2)
        by_contra hn
        have := (S.pair_eq_self _).2 hn
        rw [← hTo _ (hif x k).1 (hif x k).2 h1 h2 hxv'] at this
        exact (T.pair_eq_self _).1 this he
      obtain ⟨u, hu, hp⟩ := hS _ heS
      have key : ∀ b, Relation.ReflTransGen (fun a b => b = S.pair a ∨
          ∃ x l l', a = .inner x l ∧ b = .inner x l') (.inner x k) b →
          (∃ u', u'.isInner = false ∧ Relation.ReflTransGen (fun a b => b = T.pair a ∨
            ∃ x l l', a = .inner x l ∧ b = .inner x l') (.inner x k) u') ∨
          (Relation.ReflTransGen (fun a b => b = T.pair a ∨
            ∃ x l l', a = .inner x l ∧ b = .inner x l') (.inner x k) b ∧
            ∀ l, b ≠ .inner v l) := by
        intro b hb
        induction hb with
        | refl => exact Or.inr ⟨.refl, hxv'⟩
        | @tail b c _ hbc ih =>
          rcases ih with hd | ⟨pb, hbv⟩
          · exact Or.inl hd
          cases hbi : b.isInner
          · exact Or.inl ⟨b, hbi, pb⟩
          obtain ⟨hbf, hbf'⟩ := hfi b hbi
          rcases hbc with rfl | ⟨y, l, l', rfl, rfl⟩
          · by_cases h1 : b = S.pair (.inner v 1)
            · exact Or.inl ⟨.foot j t', rfl,
                pb.tail (Or.inl (by rw [h1, hTp1 (hl1 b hbv h1)]))⟩
            by_cases h2 : b = S.pair (.inner v 2)
            · exact Or.inl ⟨.foot j t, rfl,
                pb.tail (Or.inl (by rw [h2, hTp2 (hl2 b hbv h2)]))⟩
            exact Or.inr ⟨pb.tail (Or.inl (hTo b hbf hbf' h1 h2 hbv).symm),
              hSv b hbf h1 h2⟩
          · exact Or.inr ⟨pb.tail (Or.inr ⟨y, l, l', rfl, rfl⟩),
              fun l'' h => hbv l (by rw [(HalfEdge.inner.inj h).1])⟩
      rcases key u hp with ⟨u', hu', p⟩ | ⟨p, -⟩
      · exact ⟨u', hu', p⟩
      · exact ⟨u, hu, p⟩
    · intro hT' e he
      rcases e with ⟨x, k⟩ | ⟨y, n⟩ | ⟨jj, tt⟩
      rotate_left
      · exact ⟨_, rfl, .refl⟩
      · exact ⟨_, rfl, .refl⟩
      by_cases hxv : x = v
      · subst hxv
        exact ⟨.foot j t, rfl, (Relation.ReflTransGen.single (r := fun a b => b = S.pair a ∨
          ∃ x l l', a = .inner x l ∧ b = .inner x l') (Or.inr ⟨x, k, 0, rfl, rfl⟩)).tail
            (Or.inl hS0.symm)⟩
      have hxv' : ∀ l, HalfEdge.inner (X := X) (Y := Y) x k ≠ .inner v l :=
        fun l h => hxv (HalfEdge.inner.inj h).1
      have heT : HalfEdge.inner x k ∈ T.ends := by
        by_contra hn
        have hTe := (T.pair_eq_self _).2 hn
        by_cases h1 : HalfEdge.inner x k = S.pair (.inner v 1)
        · rw [h1, hTp1 (hl1 _ hxv' h1)] at hTe; exact hp1f' hTe.symm
        by_cases h2 : HalfEdge.inner x k = S.pair (.inner v 2)
        · rw [h2, hTp2 (hl2 _ hxv' h2)] at hTe; exact hp2f hTe.symm
        rw [hTo _ (hif x k).1 (hif x k).2 h1 h2 hxv'] at hTe
        exact hpne _ he hTe
      obtain ⟨u, hu, hp⟩ := hT' _ heT
      have key : ∀ b, Relation.ReflTransGen (fun a b => b = T.pair a ∨
          ∃ x l l', a = .inner x l ∧ b = .inner x l') (.inner x k) b →
          (∃ u', u'.isInner = false ∧ Relation.ReflTransGen (fun a b => b = S.pair a ∨
            ∃ x l l', a = .inner x l ∧ b = .inner x l') (.inner x k) u') ∨
          (Relation.ReflTransGen (fun a b => b = S.pair a ∨
            ∃ x l l', a = .inner x l ∧ b = .inner x l') (.inner x k) b ∧
            ∀ l, b ≠ .inner v l) := by
        intro b hb
        induction hb with
        | refl => exact Or.inr ⟨.refl, hxv'⟩
        | @tail b c _ hbc ih =>
          rcases ih with hd | ⟨pb, hbv⟩
          · exact Or.inl hd
          cases hbi : b.isInner
          · exact Or.inl ⟨b, hbi, pb⟩
          obtain ⟨hbf, hbf'⟩ := hfi b hbi
          rcases hbc with rfl | ⟨y, l, l', rfl, rfl⟩
          · by_cases h1 : b = S.pair (.inner v 1)
            · exact Or.inl ⟨.foot j t, rfl, ((pb.tail (Or.inl (by rw [h1, S.pair_pair]))).tail
                (Or.inr ⟨v, 1, 0, rfl, rfl⟩)).tail (Or.inl hS0.symm)⟩
            by_cases h2 : b = S.pair (.inner v 2)
            · exact Or.inl ⟨.foot j t, rfl, ((pb.tail (Or.inl (by rw [h2, S.pair_pair]))).tail
                (Or.inr ⟨v, 2, 0, rfl, rfl⟩)).tail (Or.inl hS0.symm)⟩
            rw [hTo b hbf hbf' h1 h2 hbv]
            exact Or.inr ⟨pb.tail (Or.inl rfl), hSv b hbf h1 h2⟩
          · exact Or.inr ⟨pb.tail (Or.inr ⟨y, l, l', rfl, rfl⟩),
              fun l'' h => hbv l (by rw [(HalfEdge.inner.inj h).1])⟩
      rcases key u hp with ⟨u', hu', p⟩ | ⟨p, -⟩
      · exact ⟨u', hu', p⟩
      · exact ⟨u, hu, p⟩
  rw [Submodule.span_le]
  intro r hr
  have key : (Finsupp.linearCombination R fun D : JacobiDiagram X Y =>
      if D.IsBoundaryConnected then Finsupp.single D (1 : R) else 0) r = r ∨
      (Finsupp.linearCombination R fun D : JacobiDiagram X Y =>
      if D.IsBoundaryConnected then Finsupp.single D (1 : R) else 0) r = 0 := by
    cases hr with
    | @iso D D' h =>
      have hD' := fun hD => hiso h hD
      have hD := fun hD' => hiso ((isoSetoid X Y).iseqv.symm h) hD'
      simp only [map_sub, Finsupp.linearCombination_single,
        one_smul]
      by_cases h1 : D.IsBoundaryConnected
      · simp only [h1, hD' h1, ↓reduceIte, true_or]
      · simp only [h1, mt hD h1, ↓reduceIte, sub_self, or_true]
    | @as D D' _ h =>
      have hi := has h
      simp only [map_add, Finsupp.linearCombination_single,
        one_smul]
      by_cases h1 : D.IsBoundaryConnected
      · simp only [h1, hi.1 h1, ↓reduceIte, true_or]
      · simp only [h1, mt hi.2 h1, ↓reduceIte, add_zero, or_true]
    | @ihx D₁ D₂ D₃ _ h =>
      obtain ⟨i1, i2⟩ := hihx h
      simp only [map_add, Finsupp.linearCombination_single,
        one_smul]
      by_cases h1 : D₁.IsBoundaryConnected
      · simp only [h1, i1.1 h1, i2.1 (i1.1 h1), ↓reduceIte, true_or]
      · simp only [h1, mt i1.2 h1, mt (i1.2 ∘ i2.2) h1, ↓reduceIte, add_zero, or_true]
    | @stu S T U h =>
      obtain ⟨i1, i2⟩ := hstu h
      simp only [map_add, map_sub,
        Finsupp.linearCombination_single, one_smul]
      by_cases h1 : S.IsBoundaryConnected
      · simp only [h1, i1.1 h1, i2.1 (i1.1 h1), ↓reduceIte, true_or]
      · simp only [h1, mt i1.2 h1, mt (i1.2 ∘ i2.2) h1, ↓reduceIte, sub_self, add_zero,
          or_true]
  rcases key with h | h
  · rw [SetLike.mem_coe, Submodule.mem_comap, h]; exact Submodule.subset_span hr
  · rw [SetLike.mem_coe, Submodule.mem_comap, h]; exact zero_mem _

open Classical JacobiDiagram in
/-- The coproduct of diagrams, read modulo the relators in both factors, vanishes on the
relators. -/
theorem span_relator_le_ker_coproduct :
    Submodule.span R {r : JacobiDiagram X Y →₀ R | Relator R true r} ≤
      LinearMap.ker (TensorProduct.map
        (Submodule.span R {r : JacobiDiagram X Y →₀ R | Relator R true r}).mkQ
        (Submodule.span R {r : JacobiDiagram X Y →₀ R | Relator R true r}).mkQ ∘ₗ
          JacobiDiagram.linearCoproduct R) := by
  let Q := (Submodule.span R {r : JacobiDiagram X Y →₀ R | Relator R true r}).mkQ
  obtain ⟨cls, cls_of⟩ : ∃ cls : JacobiDiagram X Y → Finset (HalfEdge X Y) → JacobiSpace R X Y,
      ∀ {D : JacobiDiagram X Y} {S} (h : D.IsUnionOfComponents S),
        cls D S = Q (.single (D.restrict S h) 1) :=
    ⟨fun D S => if h : D.IsUnionOfComponents S then Q (.single (D.restrict S h) 1) else 0,
      fun h => dif_pos h⟩
  have pm (D : JacobiDiagram X Y) : ∀ e ∈ D.ends, D.pair e ∈ D.ends := fun e he => by
    by_contra hn
    exact (D.pair_eq_self e).1 (by rw [← (D.pair_eq_self _).2 hn, D.pair_pair]) he

  have rl_mem {σ : Equiv.Perm (HalfEdge X Y)} {D D' : JacobiDiagram X Y} (h : IsRelabel σ D D')
      (e) : σ e ∈ D'.ends ↔ e ∈ D.ends := by
    rw [← not_iff_not, ← D'.pair_eq_self, ← D.pair_eq_self, h, σ.apply_eq_iff_eq]

  have rl_ends {σ : Equiv.Perm (HalfEdge X Y)} {D D' : JacobiDiagram X Y} (h : IsRelabel σ D D') :
      D'.ends = D.ends.map σ.toEmbedding := Finset.ext fun e => by
    rw [Finset.mem_map_equiv, ← rl_mem h, Equiv.apply_symm_apply]

  have uoc_compl {D : JacobiDiagram X Y} {S} (h : D.IsUnionOfComponents S) :
      D.IsUnionOfComponents (D.ends \ S) := by
    refine ⟨Finset.sdiff_subset, fun e he => ?_, fun v k k' hv => ?_⟩
    · simp only [Finset.mem_sdiff] at he ⊢
      exact ⟨pm D e he.1, fun hp => he.2 (D.pair_pair e ▸ h.2.1 _ hp)⟩
    · simp only [Finset.mem_sdiff] at hv ⊢
      exact ⟨D.inner_mem v k k' hv.1, fun h' => hv.2 (h.2.2 v k' k h')⟩

  have uoc_map_aux {σ : Equiv.Perm (HalfEdge X Y)} {D D' : JacobiDiagram X Y}
      (h : IsRelabel σ D D') {S} (hc : D.IsUnionOfComponents S) :
      (∀ x k k', HalfEdge.inner x k ∈ S.map σ.toEmbedding →
        HalfEdge.inner x k' ∈ S.map σ.toEmbedding) →
      D'.IsUnionOfComponents (S.map σ.toEmbedding) := fun hv => by
    refine ⟨fun e he => ?_, fun e he => ?_, hv⟩
    · rw [Finset.mem_map_equiv] at he; rw [← Equiv.apply_symm_apply σ e, rl_mem h]; exact hc.1 he
    · rw [Finset.mem_map_equiv] at he ⊢
      have := h (σ.symm e); rw [Equiv.apply_symm_apply] at this
      rw [this, Equiv.symm_apply_apply]; exact hc.2.1 _ he

  have uoc_iff {σ : Equiv.Perm (HalfEdge X Y)} {D D' : JacobiDiagram X Y} (h : IsRelabel σ D D')
      (hv : ∀ v, ∃ w r, ∀ k, σ (.inner v k) = .inner w (k + r))
      (hin : ∀ e, (σ e).isInner = e.isInner) {S} (hS : S ⊆ D.ends) :
      D.IsUnionOfComponents S ↔ D'.IsUnionOfComponents (S.map σ.toEmbedding) := by
    constructor
    · intro hc
      refine ⟨fun e he => ?_, fun e he => ?_, fun y l l' hy => ?_⟩
      · rw [Finset.mem_map_equiv] at he; rw [← Equiv.apply_symm_apply σ e, rl_mem h]; exact hS he
      · rw [Finset.mem_map_equiv] at he ⊢
        have := h (σ.symm e); rw [Equiv.apply_symm_apply] at this
        rw [this, Equiv.symm_apply_apply]; exact hc.2.1 _ he
      · obtain ⟨a, ha, hae⟩ := Finset.mem_map.1 hy
        rcases a with ⟨x, k⟩ | ⟨y', n⟩ | ⟨j, t⟩
        · obtain ⟨w, r, hw⟩ := hv x
          change σ _ = _ at hae
          rw [hw] at hae
          obtain ⟨rfl, -⟩ := HalfEdge.inner.inj hae
          refine Finset.mem_map.2 ⟨.inner x (l' - r), hc.2.2 x k _ ha, ?_⟩
          change σ _ = _
          rw [hw, sub_add_cancel]
        · have := hin (.leg y' n); change σ _ = _ at hae; rw [hae] at this; cases this
        · have := hin (.foot j t); change σ _ = _ at hae; rw [hae] at this; cases this
    · intro hc
      refine ⟨hS, fun e he => ?_, fun x k k' hx => ?_⟩
      · have := hc.2.1 (σ e) (Finset.mem_map_of_mem σ.toEmbedding he)
        rw [h, Finset.mem_map_equiv, Equiv.symm_apply_apply] at this
        exact this
      · obtain ⟨w, r, hw⟩ := hv x
        have h1 := Finset.mem_map_of_mem σ.toEmbedding hx
        change σ _ ∈ _ at h1
        rw [hw] at h1
        have h2 := hc.2.2 w _ (k' + r) h1
        rw [← hw, Finset.mem_map_equiv] at h2
        change σ.symm (σ _) ∈ S at h2
        rwa [Equiv.symm_apply_apply] at h2

  have restrict_rl {σ : Equiv.Perm (HalfEdge X Y)} {D D' : JacobiDiagram X Y}
      (h : IsRelabel σ D D') {S} (hS hS') :
      IsRelabel σ (D.restrict S hS) (D'.restrict (S.map σ.toEmbedding) hS') := fun e => by
    dsimp only [restrict]
    by_cases he : e ∈ S
    · rw [if_pos (Finset.mem_map_equiv.2 (by rwa [Equiv.symm_apply_apply])), if_pos he, h]
    · rw [if_neg he, if_neg]; rwa [Finset.mem_map_equiv, Equiv.symm_apply_apply]

  have restrict_congr (D : JacobiDiagram X Y) {S S'} (h : S = S') (hS hS') :
      D.restrict S hS = D.restrict S' hS' := by subst h; rfl

  have eq_of_rl_fix {σ : Equiv.Perm (HalfEdge X Y)} {A B : JacobiDiagram X Y}
      (h : IsRelabel σ A B) (hf : ∀ e ∈ A.ends, σ e = e) : A = B := by
    have hp : ∀ x, B.pair x = A.pair x := fun x => by
      by_cases hx : x ∈ A.ends
      · have := h x; rw [hf x hx, hf _ (pm A x hx)] at this; exact this
      · have hy : σ.symm x ∉ A.ends := fun hy => hx (by
          have := hf _ hy; rw [Equiv.apply_symm_apply] at this; rw [this]; exact hy)
        have := h (σ.symm x)
        rw [(A.pair_eq_self _).2 hy, Equiv.apply_symm_apply] at this
        rw [this, (A.pair_eq_self x).2 hx]
    refine (JacobiDiagram.ext (Finset.ext fun e => ?_) (funext hp)).symm
    rw [← not_iff_not, ← A.pair_eq_self, ← B.pair_eq_self, hp]


  have q_iso {A B : JacobiDiagram X Y} (h : IsIso A B) :
      Q (.single A 1) = Q (.single B 1) :=
    (Submodule.Quotient.eq _).2 (Submodule.subset_span (Relator.iso h))

  have phi (D : JacobiDiagram X Y) :
      TensorProduct.map Q Q (JacobiDiagram.coproduct R D) = ∑ S ∈ D.ends.powerset,
        if D.IsUnionOfComponents S then cls D S ⊗ₜ cls D (D.ends \ S) else 0 := by
    rw [JacobiDiagram.coproduct, map_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases h : D.IsUnionOfComponents S
    · rw [dif_pos h, if_pos h, TensorProduct.map_tmul, cls_of h, cls_of (uoc_compl h)]
    · rw [dif_neg h, if_neg h, map_zero]

  have phi_rl {σ : Equiv.Perm (HalfEdge X Y)} {D D' : JacobiDiagram X Y} (h : IsRelabel σ D D')
      (hU : ∀ S ⊆ D.ends,
        D.IsUnionOfComponents S ↔ D'.IsUnionOfComponents (S.map σ.toEmbedding)) :
      TensorProduct.map Q Q (JacobiDiagram.coproduct R D') = ∑ S ∈ D.ends.powerset,
        if D.IsUnionOfComponents S then
          cls D' (S.map σ.toEmbedding) ⊗ₜ cls D' ((D.ends \ S).map σ.toEmbedding) else 0 := by
    rw [phi]
    symm
    refine Finset.sum_nbij' (fun S => S.map σ.toEmbedding) (fun S => S.map σ.symm.toEmbedding)
      (fun S hS => ?_) (fun S hS => ?_) (fun S _ => ?_) (fun S _ => ?_) (fun S hS => ?_)
    · rw [Finset.mem_powerset, rl_ends h]
      exact Finset.map_subset_map.2 (Finset.mem_powerset.1 hS)
    · rw [Finset.mem_powerset] at hS ⊢
      intro e he
      rw [Finset.mem_map_equiv, Equiv.symm_symm] at he
      rw [← rl_mem h]; exact hS he
    · ext e; simp only [Finset.mem_map_equiv, Equiv.symm_symm, Equiv.symm_apply_apply]
    · ext e; simp only [Finset.mem_map_equiv, Equiv.symm_symm, Equiv.apply_symm_apply]
    · have e : (D.ends \ S).map σ.toEmbedding = D'.ends \ S.map σ.toEmbedding := by
        rw [Finset.map_sdiff, rl_ends h]
      rw [e]
      by_cases hc : D.IsUnionOfComponents S
      · rw [if_pos hc, if_pos ((hU S (Finset.mem_powerset.1 hS)).1 hc)]
      · rw [if_neg hc, if_neg (fun h' => hc ((hU S (Finset.mem_powerset.1 hS)).2 h'))]

  have iso_case {D D' : JacobiDiagram X Y} (hi : IsIso D D') :
      TensorProduct.map Q Q (JacobiDiagram.coproduct R D) =
        TensorProduct.map Q Q (JacobiDiagram.coproduct R D') := by
    obtain ⟨σ, h, hv, hl, φ, hf, harc, hcyc⟩ := hi
    have hin : ∀ e, (σ e).isInner = e.isInner := by
      rintro (⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩)
      · obtain ⟨w, r, hw⟩ := hv v; rw [hw]; rfl
      · obtain ⟨m, hm⟩ := hl y n; rw [hm]; rfl
      · rw [hf]; rfl
    rw [phi, phi_rl h (fun S hS => uoc_iff h hv hin hS)]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hS := Finset.mem_powerset.1 hS
    by_cases hc : D.IsUnionOfComponents S
    · rw [if_pos hc, if_pos hc]
      have hc' := (uoc_iff h hv hin hS).1 hc
      have hcc := uoc_compl hc
      have hcc' := (uoc_iff h hv hin (Finset.sdiff_subset (s := D.ends) (t := S))).1 hcc
      rw [cls_of hc, cls_of hc', cls_of hcc, cls_of hcc']
      congr 1
      · exact q_iso ⟨σ, restrict_rl h hc hc', hv, hl, φ, hf,
          fun a s t hs ht => harc a s t (hc.1 hs) (hc.1 ht),
          fun j s t u hs ht hu => hcyc j s t u (hc.1 hs) (hc.1 ht) (hc.1 hu)⟩
      · exact q_iso ⟨σ, restrict_rl h hcc hcc', hv, hl, φ, hf,
          fun a s t hs ht => harc a s t (hcc.1 hs) (hcc.1 ht),
          fun j s t u hs ht hu => hcyc j s t u (hcc.1 hs) (hcc.1 ht) (hcc.1 hu)⟩
    · rw [if_neg hc, if_neg hc]



  have mv_swap {u w x x' : ℕ} (k k' : Fin 3) (hx : x = u ∨ x = w) (hx' : x' = u ∨ x' = w) :
      ∀ e, Equiv.swap (HalfEdge.inner (X := X) (Y := Y) x k) (.inner x' k') e = e ∨
        ∃ y l y' l', e = .inner y l ∧
          Equiv.swap (HalfEdge.inner (X := X) (Y := Y) x k) (.inner x' k') e = .inner y' l' ∧
            (y = u ∨ y = w) ∧ (y' = u ∨ y' = w) := by
    intro e
    rw [Equiv.swap_apply_def]
    split_ifs with h1 h2
    · exact Or.inr ⟨x, k, x', k', h1, rfl, hx, hx'⟩
    · exact Or.inr ⟨x', k', x, k, h2, rfl, hx', hx⟩
    · exact Or.inl rfl

  have mv_mul {u w : ℕ} {σ τ : Equiv.Perm (HalfEdge X Y)}
      (hσ : (∀ e, σ e = e ∨ ∃ y l y' l', e = .inner y l ∧ σ e = .inner y' l' ∧
        (y = u ∨ y = w) ∧ (y' = u ∨ y' = w)))
      (hτ : (∀ e, τ e = e ∨ ∃ y l y' l', e = .inner y l ∧ τ e = .inner y' l' ∧
        (y = u ∨ y = w) ∧ (y' = u ∨ y' = w))) :
      ∀ e, (σ * τ) e = e ∨ ∃ y l y' l', e = .inner y l ∧ (σ * τ) e = .inner y' l' ∧
        (y = u ∨ y = w) ∧ (y' = u ∨ y' = w) := by
    intro e
    rw [Equiv.Perm.mul_apply]
    rcases hτ e with h | ⟨x, k, x', k', rfl, h, hx, hx'⟩
    · rw [h]; exact hσ e
    · rw [h]
      rcases hσ (.inner x' k') with h' | ⟨y, l, y', l', he, h', -, hy'⟩
      · exact Or.inr ⟨x, k, x', k', rfl, h', hx, hx'⟩
      · exact Or.inr ⟨x, k, y', l', rfl, h', hx, hy'⟩

  have mv_inv {u w : ℕ} {σ : Equiv.Perm (HalfEdge X Y)}
      (hσ : (∀ e, σ e = e ∨ ∃ y l y' l', e = .inner y l ∧ σ e = .inner y' l' ∧
        (y = u ∨ y = w) ∧ (y' = u ∨ y' = w))) :
      ∀ e, σ⁻¹ e = e ∨ ∃ y l y' l', e = .inner y l ∧ σ⁻¹ e = .inner y' l' ∧
        (y = u ∨ y = w) ∧ (y' = u ∨ y' = w) := by
    intro e
    have := hσ (σ⁻¹ e)
    rw [show σ (σ⁻¹ e) = e from σ.apply_symm_apply e] at this
    rcases this with h | ⟨y, l, y', l', h1, h2, hy, hy'⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨y', l', y, l, h2, h1, hy', hy⟩

  have rl_inv {σ : Equiv.Perm (HalfEdge X Y)} {D D' : JacobiDiagram X Y}
      (h : IsRelabel σ D D') : IsRelabel σ⁻¹ D' D := fun e => by
    have := h (σ⁻¹ e)
    rw [show σ (σ⁻¹ e) = e from σ.apply_symm_apply e] at this
    rw [this]; exact (σ.symm_apply_apply _).symm

  have fixS {u w : ℕ} {σ : Equiv.Perm (HalfEdge X Y)} {D : JacobiDiagram X Y}
      (hσ : (∀ e, σ e = e ∨ ∃ y l y' l', e = .inner y l ∧ σ e = .inner y' l' ∧
        (y = u ∨ y = w) ∧ (y' = u ∨ y' = w)))

      (huw : u ≠ w → D.pair (.inner u 0) = .inner w 0) {S : Finset (HalfEdge X Y)}
      (hp : ∀ e ∈ S, D.pair e ∈ S) (hv : ∀ x k k', HalfEdge.inner x k ∈ S → .inner x k' ∈ S) :
      S.map σ.toEmbedding = S := by
    have key : ∀ y l, (y = u ∨ y = w) → (HalfEdge.inner y l ∈ S ↔ HalfEdge.inner u 0 ∈ S) := by
      intro y l hy
      rcases hy with rfl | rfl
      · exact ⟨hv _ _ _, hv _ _ _⟩
      · by_cases hne : u = y
        · subst hne; exact ⟨hv _ _ _, hv _ _ _⟩
        have e1 := huw hne
        have e2 : D.pair (.inner y 0) = .inner u 0 := by rw [← e1, D.pair_pair]
        exact ⟨fun h => e2 ▸ hp _ (hv _ _ _ h), fun h => hv _ 0 _ (e1 ▸ hp _ h)⟩
    have hs : ∀ e, σ e ∈ S ↔ e ∈ S := fun e => by
      rcases hσ e with h | ⟨y, l, y', l', rfl, h, hy, hy'⟩
      · rw [h]
      · rw [h, key _ _ hy, key _ _ hy']
    ext e
    rw [Finset.mem_map_equiv, ← hs, Equiv.apply_symm_apply]

  have phi_fix {u w : ℕ} {σ : Equiv.Perm (HalfEdge X Y)} {D D' : JacobiDiagram X Y}
      (h : IsRelabel σ D D')
      (hσ : (∀ e, σ e = e ∨ ∃ y l y' l', e = .inner y l ∧ σ e = .inner y' l' ∧
        (y = u ∨ y = w) ∧ (y' = u ∨ y' = w)))
      (huw : u ≠ w → D.pair (.inner u 0) = .inner w 0)
      (huw' : u ≠ w → D'.pair (.inner u 0) = .inner w 0) :
      D'.ends = D.ends ∧ (∀ S, D.IsUnionOfComponents S ↔ D'.IsUnionOfComponents S) ∧
      TensorProduct.map Q Q (JacobiDiagram.coproduct R D') = ∑ S ∈ D.ends.powerset,
        if D.IsUnionOfComponents S then cls D' S ⊗ₜ cls D' (D.ends \ S) else 0 := by
    have hE : D'.ends = D.ends := by
      rw [rl_ends h, fixS hσ huw (pm D) D.inner_mem]
    have fw : ∀ S, D.IsUnionOfComponents S → D'.IsUnionOfComponents S := fun S hc => by
      have hm := fixS hσ huw hc.2.1 hc.2.2
      have := uoc_map_aux h hc
      rw [hm] at this
      exact this hc.2.2
    have bw : ∀ S, D'.IsUnionOfComponents S → D.IsUnionOfComponents S := fun S hc => by
      have hm := fixS (mv_inv hσ) huw' hc.2.1 hc.2.2
      have := uoc_map_aux (rl_inv h) hc
      rw [hm] at this
      exact this hc.2.2
    refine ⟨hE, fun S => ⟨fw S, bw S⟩, ?_⟩
    rw [phi_rl h (fun S _ => ⟨fun hc => by rw [fixS hσ huw hc.2.1 hc.2.2]; exact fw S hc,
      fun hc => ?_⟩)]
    · refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hc : D.IsUnionOfComponents S
      · have hcc := uoc_compl hc
        rw [if_pos hc, if_pos hc, fixS hσ huw hc.2.1 hc.2.2, fixS hσ huw hcc.2.1 hcc.2.2]
      · rw [if_neg hc, if_neg hc]
    · have hm := fixS (mv_inv hσ) huw' hc.2.1 hc.2.2
      have h2 := bw _ hc
      have hm' : (S.map σ.toEmbedding).map (σ⁻¹ : Equiv.Perm _).toEmbedding = S := by
        ext e
        simp only [Finset.mem_map_equiv, Equiv.Perm.inv_def, Equiv.symm_symm,
          Equiv.symm_apply_apply]
      rw [hm'] at hm
      rw [hm]; exact h2

  have q_as {A B : JacobiDiagram X Y} (h : IsAS A B) :
      Q (.single A 1) + Q (.single B 1) = 0 := by
    rw [← map_add]
    exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span (Relator.as rfl h))

  have q_ihx {A B C : JacobiDiagram X Y} (h : IsIHX A B C) :
      Q (.single A 1) + Q (.single B 1) + Q (.single C 1) = 0 := by
    rw [← map_add, ← map_add]
    exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span (Relator.ihx rfl h))



  have keyS {u w : ℕ} {D : JacobiDiagram X Y}
      (huw : u ≠ w → D.pair (.inner u 0) = .inner w 0) {S : Finset (HalfEdge X Y)}
      (hp : ∀ e ∈ S, D.pair e ∈ S) (hv : ∀ x k k', HalfEdge.inner x k ∈ S → .inner x k' ∈ S) :
      ∀ y l, (y = u ∨ y = w) → (HalfEdge.inner y l ∈ S ↔ HalfEdge.inner u 0 ∈ S) := by
    intro y l hy
    rcases hy with rfl | rfl
    · exact ⟨hv _ _ _, hv _ _ _⟩
    · by_cases hne : u = y
      · subst hne; exact ⟨hv _ _ _, hv _ _ _⟩
      have e1 := huw hne
      have e2 : D.pair (.inner y 0) = .inner u 0 := by rw [← e1, D.pair_pair]
      exact ⟨fun h => e2 ▸ hp _ (hv _ _ _ h), fun h => hv _ 0 _ (e1 ▸ hp _ h)⟩

  have mv_fix {u w : ℕ} {σ : Equiv.Perm (HalfEdge X Y)} {D : JacobiDiagram X Y}

      (hσ : (∀ e, σ e = e ∨ ∃ y l y' l', e = .inner y l ∧ σ e = .inner y' l' ∧
        (y = u ∨ y = w) ∧ (y' = u ∨ y' = w)))
      (huw : u ≠ w → D.pair (.inner u 0) = .inner w 0) {S : Finset (HalfEdge X Y)}
      (hc : D.IsUnionOfComponents S) :
      (HalfEdge.inner u 0 ∈ S → ∀ e ∈ D.ends \ S, σ e = e) ∧
        (HalfEdge.inner u 0 ∉ S → ∀ e ∈ S, σ e = e) := by
    have key := keyS huw hc.2.1 hc.2.2
    refine ⟨fun hu e he => ?_, fun hu e he => ?_⟩
    · rcases hσ e with h | ⟨y, l, y', l', rfl, -, hy, -⟩
      · exact h
      · exact absurd ((key y l hy).2 hu) (Finset.mem_sdiff.1 he).2
    · rcases hσ e with h | ⟨y, l, y', l', rfl, -, hy, -⟩
      · exact h
      · exact absurd ((key y l hy).1 he) hu

  have as_case {D D' : JacobiDiagram X Y} (h : IsAS D D') :
      TensorProduct.map Q Q (JacobiDiagram.coproduct R D) +
        TensorProduct.map Q Q (JacobiDiagram.coproduct R D') = 0 := by
    obtain ⟨v, hv0, hσ⟩ := h
    have hmv := mv_swap (u := v) (w := v) 1 2 (Or.inl rfl) (Or.inl rfl)
    generalize hs : Equiv.swap (HalfEdge.inner (X := X) (Y := Y) v 1) (HalfEdge.inner v 2) = σ
      at hσ hmv
    have hn : v ≠ v → D.pair (.inner v 0) = .inner v 0 := fun h => absurd rfl h
    obtain ⟨-, hU, hφ⟩ := phi_fix hσ hmv hn (fun h => absurd rfl h)
    rw [phi D, hφ, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun S _ => ?_
    by_cases hc : D.IsUnionOfComponents S
    · rw [if_pos hc, if_pos hc]
      have hcc := uoc_compl hc
      have hm := fixS hmv hn hc.2.1 hc.2.2
      have hmc := fixS hmv hn hcc.2.1 hcc.2.2
      have hc' := (hU S).1 hc
      have hcc' := (hU _).1 hcc
      have r1 : IsRelabel σ (D.restrict S hc) (D'.restrict S hc') := by
        have := restrict_rl hσ hc (by rw [hm]; exact hc')
        rwa [restrict_congr D' hm _ hc'] at this
      have r2 : IsRelabel σ (D.restrict _ hcc) (D'.restrict _ hcc') := by
        have := restrict_rl hσ hcc (by rw [hmc]; exact hcc')
        rwa [restrict_congr D' hmc _ hcc'] at this
      obtain ⟨f1, f2⟩ := mv_fix hmv hn hc
      rw [cls_of hc, cls_of hc', cls_of hcc, cls_of hcc']
      by_cases hvS : HalfEdge.inner v 0 ∈ S
      · rw [← eq_of_rl_fix r2 (f1 hvS), ← TensorProduct.add_tmul,
          q_as ⟨v, hvS, by rw [hs]; exact r1⟩,
          TensorProduct.zero_tmul]
      · rw [← eq_of_rl_fix r1 (f2 hvS), ← TensorProduct.tmul_add,
          q_as ⟨v, (show HalfEdge.inner v 0 ∈ (D.restrict _ hcc).ends from
            Finset.mem_sdiff.2 ⟨hv0, hvS⟩), by rw [hs]; exact r2⟩, TensorProduct.tmul_zero]
    · rw [if_neg hc, if_neg hc, add_zero]

  have ihx_case {D₁ D₂ D₃ : JacobiDiagram X Y} (h : IsIHX D₁ D₂ D₃) :
      TensorProduct.map Q Q (JacobiDiagram.coproduct R D₁) +
        TensorProduct.map Q Q (JacobiDiagram.coproduct R D₂) +
        TensorProduct.map Q Q (JacobiDiagram.coproduct R D₃) = 0 := by
    obtain ⟨u, w, huw, hp, h12, h23⟩ := h
    have hmv := mv_mul (mv_swap (u := u) (w := w) 1 2 (Or.inl rfl) (Or.inl rfl))
      (mv_swap 2 1 (Or.inl rfl) (Or.inr rfl))
    have hfix : ∀ x, x = u ∨ x = w →
        (Equiv.swap (HalfEdge.inner (X := X) (Y := Y) u 1) (HalfEdge.inner u 2) *
          Equiv.swap (HalfEdge.inner u 2) (HalfEdge.inner w 1) : Equiv.Perm (HalfEdge X Y))
            (HalfEdge.inner x 0) = HalfEdge.inner x 0 := by
      intro x _
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def, HalfEdge.inner.injEq,
        Fin.reduceEq, and_false, if_false]
    have hp2 : D₂.pair (.inner u 0) = .inner w 0 := by
      rw [← hfix u (Or.inl rfl), h12, hp, hfix w (Or.inr rfl)]
    have hp3 : D₃.pair (.inner u 0) = .inner w 0 := by
      rw [← hfix u (Or.inl rfl), h23, hp2, hfix w (Or.inr rfl)]
    generalize hs : (Equiv.swap (HalfEdge.inner (X := X) (Y := Y) u 1) (HalfEdge.inner u 2) *
      Equiv.swap (HalfEdge.inner u 2) (HalfEdge.inner w 1)) = σ at h12 h23 hmv
    obtain ⟨hE2, hU2, hφ2⟩ := phi_fix h12 hmv (fun _ => hp) (fun _ => hp2)
    obtain ⟨-, hU3, hφ3⟩ := phi_fix h23 hmv (fun _ => hp2) (fun _ => hp3)
    rw [phi D₁, hφ2, hφ3, hE2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun S _ => ?_
    by_cases hc : D₁.IsUnionOfComponents S
    · have hc2 := (hU2 S).1 hc
      rw [if_pos hc, if_pos hc2, if_pos hc]
      have hc3 := (hU3 S).1 hc2
      have hcc := uoc_compl hc
      have hcc2 := (hU2 _).1 hcc
      have hcc3 := (hU3 _).1 hcc2
      have hm := fixS hmv (fun _ => hp) hc.2.1 hc.2.2
      have hmc := fixS hmv (fun _ => hp) hcc.2.1 hcc.2.2
      have r12 : IsRelabel σ (D₁.restrict S hc) (D₂.restrict S hc2) := by
        have := restrict_rl h12 hc (by rw [hm]; exact hc2)
        rwa [restrict_congr D₂ hm _ hc2] at this
      have r23 : IsRelabel σ (D₂.restrict S hc2) (D₃.restrict S hc3) := by
        have := restrict_rl h23 hc2 (by rw [hm]; exact hc3)
        rwa [restrict_congr D₃ hm _ hc3] at this
      have r12c : IsRelabel σ (D₁.restrict _ hcc) (D₂.restrict _ hcc2) := by
        have := restrict_rl h12 hcc (by rw [hmc]; exact hcc2)
        rwa [restrict_congr D₂ hmc _ hcc2] at this
      have r23c : IsRelabel σ (D₂.restrict _ hcc2) (D₃.restrict _ hcc3) := by
        have := restrict_rl h23 hcc2 (by rw [hmc]; exact hcc3)
        rwa [restrict_congr D₃ hmc _ hcc3] at this
      obtain ⟨f1, f2⟩ := mv_fix hmv (fun _ => hp) hc
      obtain ⟨g1, g2⟩ := mv_fix hmv (fun _ => hp2) hc2
      rw [cls_of hc, cls_of hc2, cls_of hc3, cls_of hcc, cls_of hcc2, cls_of hcc3]
      by_cases hu : HalfEdge.inner u 0 ∈ S
      · rw [← eq_of_rl_fix r23c (by rw [hE2] at g1; exact g1 hu), ← eq_of_rl_fix r12c (f1 hu),
          ← TensorProduct.add_tmul, ← TensorProduct.add_tmul,
          q_ihx ⟨u, w, huw, (by dsimp only [restrict]; rw [if_pos hu, hp]),
            by rw [hs]; exact r12, by rw [hs]; exact r23⟩,
          TensorProduct.zero_tmul]
      · have hu1 : HalfEdge.inner u 0 ∈ D₁.ends := by
          by_contra hn; rw [(D₁.pair_eq_self _).2 hn] at hp; cases hp; exact huw rfl
        have hu' : HalfEdge.inner u 0 ∈ D₁.ends \ S := Finset.mem_sdiff.2 ⟨hu1, hu⟩
        rw [← eq_of_rl_fix r23 (g2 hu), ← eq_of_rl_fix r12 (f2 hu),
          ← TensorProduct.tmul_add, ← TensorProduct.tmul_add,
          q_ihx ⟨u, w, huw, (by dsimp only [restrict]; rw [if_pos hu', hp]),
            by rw [hs]; exact r12c, by rw [hs]; exact r23c⟩,
          TensorProduct.tmul_zero]
    · rw [if_neg hc, if_neg (fun h => hc ((hU2 S).2 h)), if_neg hc, add_zero, add_zero]



  have iso_swap {j : Fin X.circles ⊕ Fin X.arcs} {t t' : ℕ} {A B : JacobiDiagram X Y}
      (htt : t < t') (hgap : ∀ s, t < s → s < t' → HalfEdge.foot j s ∉ A.ends)
      (hn : ¬ (HalfEdge.foot j t ∈ A.ends ∧ HalfEdge.foot j t' ∈ A.ends))
      (h : IsRelabel (Equiv.swap (HalfEdge.foot j t) (HalfEdge.foot j t')) A B) : IsIso A B := by
    let φ : Fin X.circles ⊕ Fin X.arcs → ℕ → ℕ := fun j' s =>
      if j' = j then (if s = t then t' else if s = t' then t else s) else s
    have hf : ∀ j' s, Equiv.swap (HalfEdge.foot (Y := Y) j t) (.foot j t') (.foot j' s) =
        .foot j' (φ j' s) := by
      intro j' s
      rw [Equiv.swap_apply_def]
      by_cases hj : j' = j
      · subst hj
        by_cases h1 : s = t
        · subst h1
          simp only [φ, ↓reduceIte]
        · by_cases h2 : s = t'
          · subst h2
            simp only [φ, HalfEdge.foot.injEq, Nat.ne_of_gt htt, and_false, ↓reduceIte]
          · simp only [φ, HalfEdge.foot.injEq, h1, h2, and_false, ↓reduceIte]
      · simp only [φ, HalfEdge.foot.injEq, hj, false_and, ↓reduceIte]
    have hmono : ∀ j' s s', HalfEdge.foot j' s ∈ A.ends → HalfEdge.foot j' s' ∈ A.ends → s < s' →
        φ j' s < φ j' s' := by
      intro j' s s' hs hs' hlt
      simp only [φ]
      by_cases hj : j' = j
      · subst hj
        have g1 : s ≤ t ∨ t' ≤ s := by
          by_contra hc; simp only [not_or, not_le] at hc; exact hgap s hc.1 hc.2 hs
        have g2 : s' ≤ t ∨ t' ≤ s' := by
          by_contra hc; simp only [not_or, not_le] at hc; exact hgap s' hc.1 hc.2 hs'
        have n1 : ¬ (s = t ∧ s' = t') := fun ⟨h1, h2⟩ => hn ⟨h1 ▸ hs, h2 ▸ hs'⟩
        have n2 : ¬ (s' = t ∧ s = t') := fun ⟨h1, h2⟩ => hn ⟨h1 ▸ hs', h2 ▸ hs⟩
        rw [if_pos rfl, if_pos rfl]
        split_ifs <;> omega
      · rw [if_neg hj, if_neg hj]; exact hlt
    refine ⟨_, h, fun v => ⟨v, 0, fun k => ?_⟩, fun y n => ⟨n, ?_⟩, φ, hf,
      fun a s s' hs hs' hlt => hmono _ s s' hs hs' hlt,
      fun j' s s' s'' hs hs' hs'' h1 h2 =>
        Or.inl ⟨hmono _ _ _ hs hs' h1, hmono _ _ _ hs' hs'' h2⟩⟩
    · rw [add_zero, Equiv.swap_apply_of_ne_of_ne (by intro h; cases h) (by intro h; cases h)]
    · rw [Equiv.swap_apply_of_ne_of_ne (by intro h; cases h) (by intro h; cases h)]

  have q_stu {A B C : JacobiDiagram X Y} (h : IsSTU A B C) :
      Q (.single A 1) = Q (.single B 1) - Q (.single C 1) := by
    have : Q (.single A 1) - Q (.single B 1) + Q (.single C 1) = 0 := by
      rw [← map_sub, ← map_add]
      exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span (Relator.stu h))
    rw [← sub_eq_zero, ← this]; abel



  have stu_case {S T U : JacobiDiagram X Y} (h : IsSTU S T U) :
      TensorProduct.map Q Q (JacobiDiagram.coproduct R S) -
        TensorProduct.map Q Q (JacobiDiagram.coproduct R T) +
        TensorProduct.map Q Q (JacobiDiagram.coproduct R U) = 0 := by
    obtain ⟨v, j, t, t', htt, hS0, hgap, hTU, hT⟩ := h
    set τ := Equiv.swap (HalfEdge.foot (X := X) (Y := Y) j t) (.foot j t') with hτ
    have hne : HalfEdge.foot (X := X) (Y := Y) j t' ≠ .foot j t := fun h =>
      (Nat.ne_of_gt htt) (HalfEdge.foot.inj h).2
    have hif : ∀ x k, HalfEdge.inner (X := X) (Y := Y) x k ≠ .foot j t ∧
        HalfEdge.inner (X := X) (Y := Y) x k ≠ .foot j t' := fun _ _ => ⟨nofun, nofun⟩
    have hSf : S.pair (.foot j t) = .inner v 0 := by rw [← hS0, S.pair_pair]
    have hpne : ∀ e ∈ S.ends, S.pair e ≠ e := fun e he h => (S.pair_eq_self e).1 h he
    have hpm := pm S
    have hmemk : ∀ k, HalfEdge.inner v k ∈ S.ends := fun k => S.inner_mem v 0 k (by
      by_contra hn
      have := (S.pair_eq_self _).2 hn
      rw [hS0] at this
      cases this)
    have hftS : HalfEdge.foot j t ∈ S.ends := hS0 ▸ hpm _ (hmemk 0)
    have hf'S : HalfEdge.foot j t' ∉ S.ends := hgap t' htt le_rfl
    have hvf : ∀ k, S.pair (.inner v k) = .foot j t → k = 0 := fun k hk => by
      have := congrArg S.pair hk
      rw [S.pair_pair, hSf] at this
      exact (HalfEdge.inner.inj this).2
    have hp1v : S.pair (.inner v 1) ≠ .inner v 2 → ∀ k, S.pair (.inner v 1) ≠ .inner v k := by
      intro h12 k hk
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hk
      · have := congrArg S.pair hk; rw [S.pair_pair, hS0] at this; cases this
      · exact hpne _ (hmemk 1) hk
      · exact h12 hk
    have hp2v : S.pair (.inner v 1) ≠ .inner v 2 → ∀ k, S.pair (.inner v 2) ≠ .inner v k := by
      intro h12 k hk
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hk
      · have := congrArg S.pair hk; rw [S.pair_pair, hS0] at this; cases this
      · exact h12 (by rw [← hk, S.pair_pair])
      · exact hpne _ (hmemk 2) hk
    have hp1f : S.pair (.inner v 1) ≠ .foot j t := fun h => absurd (hvf 1 h) (by decide)
    have hp2f : S.pair (.inner v 2) ≠ .foot j t := fun h => absurd (hvf 2 h) (by decide)
    have hp1f' : S.pair (.inner v 1) ≠ .foot j t' := fun h => hf'S (h ▸ hpm _ (hmemk 1))
    have hp2f' : S.pair (.inner v 2) ≠ .foot j t' := fun h => hf'S (h ▸ hpm _ (hmemk 2))
    have hp12 : S.pair (.inner v 1) ≠ S.pair (.inner v 2) := fun h => by
      have := congrArg S.pair h
      rw [S.pair_pair, S.pair_pair] at this
      exact absurd (HalfEdge.inner.inj this).2 (by decide)
    have hTp1 : S.pair (.inner v 1) ≠ .inner v 2 →
        T.pair (S.pair (.inner v 1)) = .foot j t' := fun h12 => by
      rw [hT, if_neg hp1f, if_neg hp1f', if_neg (fun ⟨k, hk⟩ => hp1v h12 k hk), if_pos rfl]
    have hTp2 : S.pair (.inner v 1) ≠ .inner v 2 →
        T.pair (S.pair (.inner v 2)) = .foot j t := fun h12 => by
      rw [hT, if_neg hp2f, if_neg hp2f', if_neg (fun ⟨k, hk⟩ => hp2v h12 k hk),
        if_neg hp12.symm, if_pos rfl]
    have hTv : ∀ k, T.pair (.inner v k) = .inner v k := fun k => by
      rw [hT, if_neg (hif v k).1, if_neg (hif v k).2, if_pos ⟨k, rfl⟩]
    have hTo : ∀ e, e ≠ .foot j t → e ≠ .foot j t' → e ≠ S.pair (.inner v 1) →
        e ≠ S.pair (.inner v 2) → (∀ k, e ≠ .inner v k) → T.pair e = S.pair e :=
      fun e h1 h2 h3 h4 h5 => by
        rw [hT, if_neg h1, if_neg h2, if_neg (fun ⟨k, hk⟩ => h5 k hk), if_neg h3, if_neg h4]
    have hSv : ∀ b, b ≠ .foot j t → b ≠ S.pair (.inner v 1) → b ≠ S.pair (.inner v 2) →
        ∀ k, S.pair b ≠ .inner v k := by
      intro b h1 h2 h3 k hk
      have hb := congrArg S.pair hk
      rw [S.pair_pair] at hb
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hb
      · exact h1 (hb.trans hS0)
      · exact h2 hb
      · exact h3 hb
    have hTft : T.pair (.foot j t) = if S.pair (.inner v 1) = .inner v 2 then .foot j t' else
        S.pair (.inner v 2) := by rw [hT, if_pos rfl]
    have hTft' : T.pair (.foot j t') = if S.pair (.inner v 1) = .inner v 2 then .foot j t else
        S.pair (.inner v 1) := by rw [hT, if_neg hne, if_pos rfl]
    have hL2 : S.pair (.inner v 1) = .inner v 2 → S.pair (.inner v 2) = .inner v 1 := fun hL => by
      rw [← hL, S.pair_pair]
    have F1a : ∀ e ∈ S.ends, (∀ k, e ≠ .inner v k) → e ∈ T.ends := by
      intro e he hev
      by_contra hn
      have hTe := (T.pair_eq_self e).2 hn
      have e0 : e ≠ .foot j t' := fun h => hf'S (h ▸ he)
      by_cases e1 : e = .foot j t
      · subst e1; rw [hTft] at hTe; split_ifs at hTe
        · exact hne hTe
        · exact hp2f hTe
      by_cases e2 : e = S.pair (.inner v 1)
      · have hL : S.pair (.inner v 1) ≠ .inner v 2 := fun hL => hev 2 (e2.trans hL)
        rw [e2, hTp1 hL] at hTe; exact hp1f' hTe.symm
      by_cases e3 : e = S.pair (.inner v 2)
      · have hL : S.pair (.inner v 1) ≠ .inner v 2 := fun hL => hev 1 (e3.trans (hL2 hL))
        rw [e3, hTp2 hL] at hTe; exact hp2f hTe.symm
      rw [hTo e e1 e0 e2 e3 hev] at hTe
      exact hpne e he hTe
    have F1b : ∀ e ∈ T.ends, e ≠ .foot j t' → e ∈ S.ends ∧ ∀ k, e ≠ .inner v k := by
      intro e he e0
      have hev : ∀ k, e ≠ .inner v k := fun k h => (T.pair_eq_self e).1 (h ▸ hTv k) he
      refine ⟨?_, hev⟩
      by_contra hn
      by_cases e1 : e = .foot j t
      · exact hn (e1 ▸ hftS)
      by_cases e2 : e = S.pair (.inner v 1)
      · exact hn (e2 ▸ hpm _ (hmemk 1))
      by_cases e3 : e = S.pair (.inner v 2)
      · exact hn (e3 ▸ hpm _ (hmemk 2))
      exact (T.pair_eq_self e).1 (by rw [hTo e e1 e0 e2 e3 hev, (S.pair_eq_self e).2 hn]) he
    have F1c : HalfEdge.foot j t' ∈ T.ends := by
      by_contra hn
      have h0 := (T.pair_eq_self _).2 hn
      rw [hTft'] at h0
      split_ifs at h0
      · exact hne h0.symm
      · exact hp1f' h0
    have F1d : ∀ k, HalfEdge.inner v k ∉ T.ends := fun k h => (T.pair_eq_self _).1 (hTv k) h
    have hgapT : ∀ s, t < s → s < t' → HalfEdge.foot j s ∉ T.ends := fun s h1 h2 hs =>
      hgap s h1 h2.le (F1b _ hs (fun h => (Nat.ne_of_lt h2) (HalfEdge.foot.inj h).2)).1
    let V : Finset (HalfEdge X Y) := {.inner v 0, .inner v 1, .inner v 2}
    have hV : ∀ e, e ∈ V ↔ ∃ k, e = .inner v k := fun e => by
      simp only [V, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (h | h | h) <;> exact ⟨_, h⟩
      · rintro ⟨k, rfl⟩
        obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 :=
          (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) k
        exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
    have memJ : ∀ (K : Finset (HalfEdge X Y)) e, e ∈ insert (.foot j t') (K \ V) ↔
        e = .foot j t' ∨ (e ∈ K ∧ ∀ k, e ≠ .inner v k) := fun K e => by
      rw [Finset.mem_insert, Finset.mem_sdiff, hV, not_exists]
    have hfi : ∀ k, HalfEdge.foot (X := X) (Y := Y) j t ≠ .inner v k := fun _ => nofun
    have spec_in : ∀ {K}, S.IsUnionOfComponents K → HalfEdge.inner v 0 ∈ K →
        HalfEdge.foot j t ∈ K ∧ S.pair (.inner v 1) ∈ K ∧ S.pair (.inner v 2) ∈ K ∧
          ∀ k, HalfEdge.inner v k ∈ K := fun hK hv0 =>
      ⟨hS0 ▸ hK.2.1 _ hv0, hK.2.1 _ (hK.2.2 v 0 1 hv0), hK.2.1 _ (hK.2.2 v 0 2 hv0),
        fun k => hK.2.2 v 0 k hv0⟩
    have spec_out : ∀ {K}, S.IsUnionOfComponents K → HalfEdge.inner v 0 ∉ K →
        HalfEdge.foot j t ∉ K ∧ S.pair (.inner v 1) ∉ K ∧ S.pair (.inner v 2) ∉ K ∧
          (∀ k, HalfEdge.inner v k ∉ K) ∧ HalfEdge.foot j t' ∉ K := fun hK hv0 =>
      ⟨fun h => hv0 (hSf ▸ hK.2.1 _ h),
        fun h => hv0 (hK.2.2 v 1 0 (S.pair_pair (.inner v 1) ▸ hK.2.1 _ h)),
        fun h => hv0 (hK.2.2 v 2 0 (S.pair_pair (.inner v 2) ▸ hK.2.1 _ h)),
        fun k h => hv0 (hK.2.2 v k 0 h), fun h => hf'S (hK.1 h)⟩
    have P1 : ∀ K (hK : S.IsUnionOfComponents K), HalfEdge.inner v 0 ∈ K →
        ∃ hJ : T.IsUnionOfComponents (insert (.foot j t') (K \ V)),
          HalfEdge.foot j t ∈ insert (.foot j t') (K \ V) ∧
          ∀ hJ' : U.IsUnionOfComponents ((insert (.foot j t') (K \ V)).map τ.toEmbedding),
            IsSTU (S.restrict K hK) (T.restrict _ hJ) (U.restrict _ hJ') := by
      intro K hK hv0
      obtain ⟨hftK, h1K, h2K, hVK⟩ := spec_in hK hv0
      have hftJ : HalfEdge.foot j t ∈ insert (.foot j t') (K \ V) :=
        (memJ K _).2 (Or.inr ⟨hftK, hfi⟩)
      have hJ : T.IsUnionOfComponents (insert (.foot j t') (K \ V)) := by
        refine ⟨fun e he => ?_, fun e he => ?_, fun x k k' hx => ?_⟩
        · rcases (memJ K e).1 he with rfl | ⟨heK, hev⟩
          · exact F1c
          · exact F1a e (hK.1 heK) hev
        · rcases (memJ K e).1 he with rfl | ⟨heK, hev⟩
          · rw [hTft']
            split_ifs with hL
            · exact hftJ
            · exact (memJ K _).2 (Or.inr ⟨h1K, hp1v hL⟩)
          by_cases e1 : e = .foot j t
          · subst e1
            rw [hTft]
            split_ifs with hL
            · exact (memJ K _).2 (Or.inl rfl)
            · exact (memJ K _).2 (Or.inr ⟨h2K, hp2v hL⟩)
          have e0 : e ≠ .foot j t' := fun h => hf'S (h ▸ hK.1 heK)
          by_cases e2 : e = S.pair (.inner v 1)
          · have hL : S.pair (.inner v 1) ≠ .inner v 2 := fun hL => hev 2 (e2.trans hL)
            rw [e2, hTp1 hL]; exact (memJ K _).2 (Or.inl rfl)
          by_cases e3 : e = S.pair (.inner v 2)
          · have hL : S.pair (.inner v 1) ≠ .inner v 2 := fun hL => hev 1 (e3.trans (hL2 hL))
            rw [e3, hTp2 hL]; exact hftJ
          rw [hTo e e1 e0 e2 e3 hev]
          exact (memJ K _).2 (Or.inr ⟨hK.2.1 e heK, hSv e e1 e2 e3⟩)
        · rcases (memJ K _).1 hx with h | ⟨hxK, hxv⟩
          · cases h
          · exact (memJ K _).2 (Or.inr ⟨hK.2.2 x k k' hxK,
              fun l hl => hxv k (by rw [(HalfEdge.inner.inj hl).1])⟩)
      refine ⟨hJ, hftJ, fun hJ' => ⟨v, j, t, t', htt, ?_,
        fun s h1 h2 hs => hgap s h1 h2 (hK.1 hs),
        ?_, fun e => ?_⟩⟩
      · change (if _ ∈ K then _ else _) = _
        rw [if_pos hv0, hS0]
      · exact restrict_rl hTU hJ hJ'
      · have hr : ∀ k, (S.restrict K hK).pair (.inner v k) = S.pair (.inner v k) :=
          fun k => if_pos (hVK k)
        rw [hr 1, hr 2]
        by_cases heJ : e ∈ insert (.foot j t') (K \ V)
        · rw [show (T.restrict _ hJ).pair e = T.pair e from if_pos heJ, hT e]
          by_cases e' : e = .foot j t'
          · subst e'
            simp only [if_neg hne, if_true]
          · have heK := (((memJ K e).1 heJ).resolve_left e').1
            rw [show (S.restrict K hK).pair e = S.pair e from if_pos heK]
        · rw [show (T.restrict _ hJ).pair e = e from if_neg heJ]
          have e1 : e ≠ .foot j t := fun h => heJ (by rw [h]; exact hftJ)
          have e0 : e ≠ .foot j t' := fun h => heJ ((memJ K e).2 (Or.inl h))
          rw [if_neg e1, if_neg e0]
          by_cases hv : ∃ k, e = .inner v k
          · rw [if_pos hv]
          have hev : ∀ k, e ≠ .inner v k := fun k h => hv ⟨k, h⟩
          have heK : e ∉ K := fun h => heJ ((memJ K e).2 (Or.inr ⟨h, hev⟩))
          have n1 : e ≠ S.pair (.inner v 1) := fun h => heK (by rw [h]; exact h1K)
          have n2 : e ≠ S.pair (.inner v 2) := fun h => heK (by rw [h]; exact h2K)
          rw [if_neg hv, if_neg n1, if_neg n2, show (S.restrict K hK).pair e = e from if_neg heK]
    have P2 : ∀ K (hK : S.IsUnionOfComponents K), HalfEdge.inner v 0 ∉ K →
        ∃ hK' : T.IsUnionOfComponents K, S.restrict K hK = T.restrict K hK' := by
      intro K hK hv0
      obtain ⟨o1, o2, o3, o4, o5⟩ := spec_out hK hv0
      have ptS : ∀ e ∈ K, T.pair e = S.pair e := fun e he =>
        hTo e (fun h => o1 (h ▸ he)) (fun h => o5 (h ▸ he)) (fun h => o2 (h ▸ he))
          (fun h => o3 (h ▸ he)) (fun k h => o4 k (h ▸ he))
      have hK' : T.IsUnionOfComponents K := ⟨fun e he => F1a e (hK.1 he)
        (fun k h => o4 k (h ▸ he)), fun e he => (ptS e he) ▸ hK.2.1 e he, hK.2.2⟩
      refine ⟨hK', JacobiDiagram.ext rfl (funext fun e => ?_)⟩
      change (if e ∈ K then _ else _) = (if e ∈ K then _ else _)
      split_ifs with he
      · exact (ptS e he).symm
      · rfl
    have P3 : ∀ J, T.IsUnionOfComponents J → HalfEdge.foot j t ∈ J → HalfEdge.foot j t' ∈ J →
        S.IsUnionOfComponents (J.erase (.foot j t') ∪ V) := by
      intro J hJ hft hft'
      have mem : ∀ e, e ∈ J.erase (.foot j t') ∪ V ↔
          (e ≠ .foot j t' ∧ e ∈ J) ∨ ∃ k, e = .inner v k :=
        fun e => by rw [Finset.mem_union, Finset.mem_erase, hV]
      refine ⟨fun e he => ?_, fun e he => ?_, fun x k k' hx => ?_⟩
      · rcases (mem e).1 he with ⟨e0, heJ⟩ | ⟨k, rfl⟩
        · exact (F1b e (hJ.1 heJ) e0).1
        · exact hmemk k
      · rcases (mem e).1 he with ⟨e0, heJ⟩ | ⟨k, rfl⟩
        · obtain ⟨-, hev⟩ := F1b e (hJ.1 heJ) e0
          by_cases e1 : e = .foot j t
          · subst e1; rw [hSf]; exact (mem _).2 (Or.inr ⟨0, rfl⟩)
          by_cases e2 : e = S.pair (.inner v 1)
          · rw [e2, S.pair_pair]; exact (mem _).2 (Or.inr ⟨1, rfl⟩)
          by_cases e3 : e = S.pair (.inner v 2)
          · rw [e3, S.pair_pair]; exact (mem _).2 (Or.inr ⟨2, rfl⟩)
          rw [← hTo e e1 e0 e2 e3 hev]
          refine (mem _).2 (Or.inl ⟨fun h => ?_, hJ.2.1 e heJ⟩)
          rw [hTo e e1 e0 e2 e3 hev] at h
          exact hf'S (h ▸ hpm e (F1b e (hJ.1 heJ) e0).1)
        · obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 :=
          (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) k
          · rw [hS0]
            exact (mem _).2 (Or.inl ⟨hne.symm, hft⟩)
          · by_cases hL : S.pair (.inner v 1) = .inner v 2
            · exact (mem _).2 (Or.inr ⟨2, hL⟩)
            · have := hJ.2.1 _ hft'
              rw [hTft', if_neg hL] at this
              exact (mem _).2 (Or.inl ⟨hp1f', this⟩)
          · by_cases hL : S.pair (.inner v 1) = .inner v 2
            · exact (mem _).2 (Or.inr ⟨1, hL2 hL⟩)
            · have := hJ.2.1 _ hft
              rw [hTft, if_neg hL] at this
              exact (mem _).2 (Or.inl ⟨hp2f', this⟩)
      · rcases (mem _).1 hx with ⟨-, hxJ⟩ | ⟨l, hl⟩
        · exact (mem _).2 (Or.inl ⟨nofun, hJ.2.2 x k k' hxJ⟩)
        · obtain ⟨rfl, -⟩ := HalfEdge.inner.inj hl
          exact (mem _).2 (Or.inr ⟨k', rfl⟩)
    have P4 : ∀ J, T.IsUnionOfComponents J → HalfEdge.foot j t ∉ J → HalfEdge.foot j t' ∉ J →
        S.IsUnionOfComponents J := by
      intro J hJ hft hft'
      refine ⟨fun e he => (F1b e (hJ.1 he) (fun h => hft' (h ▸ he))).1, fun e he => ?_, hJ.2.2⟩
      have e1 : e ≠ .foot j t := fun h => hft (h ▸ he)
      have e0 : e ≠ .foot j t' := fun h => hft' (h ▸ he)
      have hev := (F1b e (hJ.1 he) e0).2
      have e2 : e ≠ S.pair (.inner v 1) := fun h => by
        by_cases hL : S.pair (.inner v 1) = .inner v 2
        · exact hev 2 (h.trans hL)
        · have := hJ.2.1 e he; rw [h, hTp1 hL] at this; exact hft' this
      have e3 : e ≠ S.pair (.inner v 2) := fun h => by
        by_cases hL : S.pair (.inner v 1) = .inner v 2
        · exact hev 1 (h.trans (hL2 hL))
        · have := hJ.2.1 e he; rw [h, hTp2 hL] at this; exact hft this
      rw [← hTo e e1 e0 e2 e3 hev]; exact hJ.2.1 e he
    have C1 : ∀ K, S.IsUnionOfComponents K → HalfEdge.inner v 0 ∈ K →
        S.ends \ K = T.ends \ insert (.foot j t') (K \ V) := by
      intro K hK hv0
      obtain ⟨-, -, -, i4⟩ := spec_in hK hv0
      ext e
      rw [Finset.mem_sdiff, Finset.mem_sdiff, memJ]
      constructor
      · rintro ⟨he, heK⟩
        have hev : ∀ k, e ≠ .inner v k := fun k h => heK (by rw [h]; exact i4 k)
        exact ⟨F1a e he hev, fun h => h.elim (fun h => hf'S (h ▸ he)) (fun h => heK h.1)⟩
      · rintro ⟨he, hn⟩
        obtain ⟨heS, hev⟩ := F1b e he (fun h => hn (Or.inl h))
        exact ⟨heS, fun heK => hn (Or.inr ⟨heK, hev⟩)⟩
    have C2 : ∀ K, S.IsUnionOfComponents K → HalfEdge.inner v 0 ∉ K →
        insert (.foot j t') ((S.ends \ K) \ V) = T.ends \ K := by
      intro K hK hv0
      obtain ⟨-, -, -, -, o5⟩ := spec_out hK hv0
      ext e
      rw [memJ, Finset.mem_sdiff, Finset.mem_sdiff]
      constructor
      · rintro (rfl | ⟨⟨he, heK⟩, hev⟩)
        · exact ⟨F1c, o5⟩
        · exact ⟨F1a e he hev, heK⟩
      · rintro ⟨he, heK⟩
        by_cases e0 : e = .foot j t'
        · exact Or.inl e0
        · obtain ⟨heS, hev⟩ := F1b e he e0
          exact Or.inr ⟨⟨heS, heK⟩, hev⟩
    have hvτ : ∀ x, ∃ w r, ∀ k, τ (.inner x k) = .inner w (k + r) := fun x =>
      ⟨x, 0, fun k => by
        rw [add_zero]; exact Equiv.swap_apply_of_ne_of_ne (hif x k).1 (hif x k).2⟩
    have hinτ : ∀ e, (τ e).isInner = e.isInner := fun e => by
      rw [hτ, Equiv.swap_apply_def]
      split_ifs with h1 h2
      · rw [h1]; rfl
      · rw [h2]; rfl
      · rfl
    have hUiff := fun J (hJ : J ⊆ T.ends) => uoc_iff hTU hvτ hinτ hJ
    have clsU : ∀ J (hJ : T.IsUnionOfComponents J),
        ¬ (HalfEdge.foot j t ∈ J ∧ HalfEdge.foot j t' ∈ J) →
          cls U (J.map τ.toEmbedding) = cls T J := fun J hJ hn => by
      have hJ' := (hUiff J hJ.1).1 hJ
      rw [cls_of hJ, cls_of hJ']
      exact (q_iso (iso_swap htt (fun s h1 h2 hs => hgapT s h1 h2 (hJ.1 hs)) hn
        (restrict_rl hTU hJ hJ'))).symm
    rw [phi S, phi T, phi_rl hTU (fun J hJ => hUiff J hJ), sub_add, sub_eq_zero,
      ← Finset.sum_sub_distrib]
    have hR : ∀ J ∈ T.ends.powerset,
        ((if T.IsUnionOfComponents J then cls T J ⊗ₜ[R] cls T (T.ends \ J) else 0) -
          (if T.IsUnionOfComponents J then cls U (J.map τ.toEmbedding) ⊗ₜ[R]
            cls U ((T.ends \ J).map τ.toEmbedding) else 0)) =
        if T.IsUnionOfComponents J ∧ (HalfEdge.foot j t ∈ J ↔ HalfEdge.foot j t' ∈ J) then
          cls T J ⊗ₜ[R] cls T (T.ends \ J) - cls U (J.map τ.toEmbedding) ⊗ₜ[R]
            cls U ((T.ends \ J).map τ.toEmbedding) else 0 := by
      intro J _
      by_cases hJ : T.IsUnionOfComponents J
      · rw [if_pos hJ, if_pos hJ]
        by_cases hi : (HalfEdge.foot j t ∈ J ↔ HalfEdge.foot j t' ∈ J)
        · rw [if_pos ⟨hJ, hi⟩]
        · rw [if_neg (fun h => hi h.2), clsU J hJ (fun h => hi (iff_of_true h.1 h.2)),
            clsU _ (uoc_compl hJ) (fun h => hi (iff_of_false (Finset.mem_sdiff.1 h.1).2
              (Finset.mem_sdiff.1 h.2).2)), sub_self]
      · rw [if_neg hJ, if_neg hJ, if_neg (fun h => hJ h.1), sub_zero]
    rw [Finset.sum_congr rfl hR, ← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_nbij'
      (fun K => if HalfEdge.inner v 0 ∈ K then insert (.foot j t') (K \ V) else K)
      (fun J => if HalfEdge.foot j t ∈ J then J.erase (.foot j t') ∪ V else J)
      (fun K hK => ?_) (fun J hJ => ?_) (fun K hK => ?_) (fun J hJ => ?_) (fun K hK => ?_)
    · simp only [Finset.mem_filter, Finset.mem_powerset] at hK ⊢
      obtain ⟨-, hK⟩ := hK
      split_ifs with hv0
      · obtain ⟨hJ, hftJ, -⟩ := P1 K hK hv0
        exact ⟨hJ.1, hJ, iff_of_true hftJ ((memJ K _).2 (Or.inl rfl))⟩
      · obtain ⟨hK', -⟩ := P2 K hK hv0
        obtain ⟨o1, -, -, -, o5⟩ := spec_out hK hv0
        exact ⟨hK'.1, hK', iff_of_false o1 o5⟩
    · simp only [Finset.mem_filter, Finset.mem_powerset] at hJ ⊢
      obtain ⟨-, hJ, hi⟩ := hJ
      split_ifs with hft
      · have h3 := P3 J hJ hft (hi.1 hft); exact ⟨h3.1, h3⟩
      · have h4 := P4 J hJ hft (fun h => hft (hi.2 h)); exact ⟨h4.1, h4⟩
    · simp only [Finset.mem_filter, Finset.mem_powerset] at hK
      obtain ⟨-, hK⟩ := hK
      by_cases hv0 : HalfEdge.inner v 0 ∈ K
      · obtain ⟨_, hftJ, _⟩ := P1 K hK hv0
        obtain ⟨-, -, -, i4⟩ := spec_in hK hv0
        simp only [if_pos hv0, if_pos hftJ]
        ext e
        rw [Finset.mem_union, Finset.mem_erase, memJ, hV]
        constructor
        · rintro (⟨h1, rfl | ⟨h2, -⟩⟩ | ⟨k, rfl⟩)
          · exact absurd rfl h1
          · exact h2
          · exact i4 k
        · intro he
          by_cases hev : ∃ k, e = .inner v k
          · exact Or.inr hev
          · exact Or.inl ⟨fun h => hf'S (h ▸ hK.1 he), Or.inr ⟨he, fun k h => hev ⟨k, h⟩⟩⟩
      · simp only [if_neg hv0, if_neg (spec_out hK hv0).1]
    · simp only [Finset.mem_filter, Finset.mem_powerset] at hJ
      obtain ⟨-, hJ, hi⟩ := hJ
      by_cases hft : HalfEdge.foot j t ∈ J
      · have hft' := hi.1 hft
        have hv0 : HalfEdge.inner v 0 ∈ J.erase (.foot j t') ∪ V :=
          Finset.mem_union_right _ ((hV _).2 ⟨0, rfl⟩)
        simp only [if_pos hft, if_pos hv0]
        ext e
        rw [memJ, Finset.mem_union, Finset.mem_erase, hV]
        constructor
        · rintro (rfl | ⟨⟨-, h⟩ | ⟨k, rfl⟩, hk⟩)
          · exact hft'
          · exact h
          · exact absurd rfl (hk k)
        · intro he
          by_cases e0 : e = .foot j t'
          · exact Or.inl e0
          · exact Or.inr ⟨Or.inl ⟨e0, he⟩, fun k h => F1d k (h ▸ hJ.1 he)⟩
      · have hv0 : HalfEdge.inner v 0 ∉ J := fun h => F1d 0 (hJ.1 h)
        simp only [if_neg hft, if_neg hv0]
    · simp only [Finset.mem_filter, Finset.mem_powerset] at hK
      obtain ⟨-, hK⟩ := hK
      have hKc := uoc_compl hK
      by_cases hv0 : HalfEdge.inner v 0 ∈ K
      · obtain ⟨hJ, hftJ, hstu⟩ := P1 K hK hv0
        obtain ⟨i1, i2, i3, i4⟩ := spec_in hK hv0
        simp only [if_pos hv0]
        have hJc := uoc_compl hJ
        have hc1 := C1 K hK hv0
        have hX : S.IsUnionOfComponents (T.ends \ insert (.foot j t') (K \ V)) := hc1 ▸ hKc
        have eq1 : cls S (S.ends \ K) = cls T (T.ends \ insert (.foot j t') (K \ V)) := by
          rw [hc1, cls_of hX, cls_of hJc]
          refine congrArg (fun D => Q (.single D 1)) (JacobiDiagram.ext rfl (funext fun e => ?_))
          change (if e ∈ _ then _ else _) = (if e ∈ _ then _ else _)
          split_ifs with he
          · rw [← hc1] at he
            obtain ⟨heS, heK⟩ := Finset.mem_sdiff.1 he
            exact (hTo e (fun h => heK (h ▸ i1)) (fun h => hf'S (h ▸ heS)) (fun h => heK (h ▸ i2))
              (fun h => heK (h ▸ i3)) (fun k h => heK (h ▸ i4 k))).symm
          · rfl
        have eq2 := clsU _ hJc (fun h => (Finset.mem_sdiff.1 h.1).2 hftJ)
        have eq3 : cls S K = cls T (insert (.foot j t') (K \ V)) -
            cls U ((insert (.foot j t') (K \ V)).map τ.toEmbedding) := by
          have hJ' := (hUiff _ hJ.1).1 hJ
          rw [cls_of hK, cls_of hJ, cls_of hJ']
          exact q_stu (hstu hJ')
        rw [eq1, eq2, eq3, TensorProduct.sub_tmul]
      · obtain ⟨hK', heq⟩ := P2 K hK hv0
        obtain ⟨o1, -, -, -, -⟩ := spec_out hK hv0
        simp only [if_neg hv0]
        have hv0c : HalfEdge.inner v 0 ∈ S.ends \ K := Finset.mem_sdiff.2 ⟨hmemk 0, hv0⟩
        obtain ⟨hJ2, -, hstu⟩ := P1 _ hKc hv0c
        have eq1 : cls S K = cls T K := by rw [cls_of hK, cls_of hK', heq]
        have eq2 := clsU K hK' (fun h => o1 h.1)
        have eq3 : cls S (S.ends \ K) = cls T (T.ends \ K) -
            cls U ((T.ends \ K).map τ.toEmbedding) := by
          have hJ2' := (hUiff _ hJ2.1).1 hJ2
          rw [cls_of hKc, q_stu (hstu hJ2'), ← cls_of hJ2, ← cls_of hJ2', C2 K hK hv0]
        rw [eq1, eq2, eq3, TensorProduct.tmul_sub]
  rw [Submodule.span_le]
  intro r hr
  rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply]
  have hs : ∀ D : JacobiDiagram X Y,
      TensorProduct.map Q Q (linearCoproduct R (.single D 1)) =
        TensorProduct.map Q Q (JacobiDiagram.coproduct R D) := fun D => by
    rw [linearCoproduct, Finsupp.linearCombination_single, one_smul]
  change Relator R true r at hr
  cases hr with
  | iso h => rw [map_sub, map_sub, hs, hs, iso_case h, sub_self]
  | as _ h => rw [map_add, map_add, hs, hs, as_case h]
  | ihx _ h => rw [map_add, map_add, map_add, map_add, hs, hs, hs, ihx_case h]
  | stu h => rw [map_add, map_sub, map_add, map_sub, hs, hs, hs, stu_case h]

open Classical JacobiDiagram in
/-- The coproduct of the space of Jacobi diagrams, induced by the coproduct of diagrams. -/
def coproduct : JacobiSpace R X Y →ₗ[R] JacobiSpace R X Y ⊗[R] JacobiSpace R X Y :=
  Submodule.liftQ _ (TensorProduct.map (Submodule.mkQ _) (Submodule.mkQ _) ∘ₗ
    JacobiDiagram.linearCoproduct R) (span_relator_le_ker_coproduct R X Y)

end JacobiSpace

/-- The algebra of Jacobi diagrams without skeleton whose legs carry labels in `L`, before
completion: the free algebra on the diagrams modulo the relations `JacobiDiagram.AlgRel`, so
that the product of two diagrams is their disjoint union. -/
abbrev JacobiAlgebra (R : Type*) [CommRing R] (L : Type*) : Type _ :=
  RingQuot (JacobiDiagram.AlgRel R L)

namespace JacobiAlgebra

open JacobiDiagram

variable (R : Type*) [CommRing R] (L : Type*)

open Classical in
/-- Disjoint union of diagrams does not depend on the order of the two diagrams. -/
protected theorem mul_comm (a b : JacobiAlgebra R L) : a * b = b * a := by
  revert a b
  let mk := RingQuot.mkAlgHom R (AlgRel R L)
  have hnofoot : ∀ j : Fin (TangleSkeleton.twist 0).circles ⊕ Fin (TangleSkeleton.twist 0).arcs,
      False := fun j => j.elim (fun i => i.elim0) (fun i => i.elim0)
  have gen : ∀ D E : JacobiDiagram (.twist 0) L,
      mk (FreeAlgebra.ι R D) * mk (FreeAlgebra.ι R E) =
        mk (FreeAlgebra.ι R E) * mk (FreeAlgebra.ι R D) := by
    intro D E
    let idx : HalfEdge (.twist 0) L → ℕ
      | .inner v _ => v
      | .leg _ n => n
      | .foot _ t => t
    obtain ⟨τ, hτ, hτN⟩ : ∃ τ : ℕ → ℕ, (∀ v, τ (τ v) = v) ∧
        ∀ v, v < (D.ends ∪ E.ends).sup idx + 1 → (D.ends ∪ E.ends).sup idx + 1 ≤ τ v := by
      refine ⟨fun v => if v < (D.ends ∪ E.ends).sup idx + 1 then
        v + ((D.ends ∪ E.ends).sup idx + 1) else
        if v < 2 * ((D.ends ∪ E.ends).sup idx + 1) then v - ((D.ends ∪ E.ends).sup idx + 1)
        else v, fun v => ?_, fun v hv => ?_⟩
      · dsimp only; split_ifs <;> omega
      · dsimp only; split_ifs; omega
    have hidx : ∀ e ∈ D.ends ∪ E.ends, idx e < (D.ends ∪ E.ends).sup idx + 1 :=
      fun e he => Nat.lt_succ_of_le (Finset.le_sup he)
    let s : HalfEdge (.twist 0) L → HalfEdge (.twist 0) L
      | .inner v k => .inner (τ v) k
      | .leg y n => .leg y (τ n)
      | .foot j t => .foot j t
    have hs : Function.Involutive s := by
      rintro (⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩) <;> simp only [s, hτ]
    let σ := Function.Involutive.toPerm s hs
    have hσσ : ∀ e, σ (σ e) = e := hs
    let D' : JacobiDiagram (.twist 0) L :=
      { ends := D.ends.map σ.toEmbedding
        pair := fun e => σ (D.pair (σ e))
        pair_pair := fun e => by simp only [hσσ, D.pair_pair]
        pair_eq_self := fun e => by
          rw [Finset.mem_map_equiv, ← D.pair_eq_self]
          change _ ↔ D.pair (σ e) = σ e
          exact ⟨fun h => by have := congrArg σ h; rwa [hσσ] at this, fun h => by
            rw [h, hσσ]⟩
        inner_mem := fun v k k' h => by
          rw [Finset.mem_map_equiv] at h ⊢
          exact D.inner_mem (τ v) k k' h }
    have hiso : IsIso D D' := ⟨σ, fun e => by
        change σ (D.pair (σ (σ e))) = σ (D.pair e); rw [hσσ],
      fun v => ⟨τ v, 0, fun k => by rw [add_zero]; rfl⟩, fun y n => ⟨τ n, rfl⟩,
      fun _ t => t, fun _ _ => rfl, fun _ _ _ _ _ h => h,
      fun _ _ _ _ _ _ _ h1 h2 => Or.inl ⟨h1, h2⟩⟩
    have hdisj : Disjoint D'.ends E.ends := by
      rw [Finset.disjoint_left]
      intro a ha haE
      have ha' : σ a ∈ D.ends := (Finset.mem_map_equiv).1 ha
      have h1 := hidx _ (Finset.mem_union_left _ ha')
      have h2 := hidx _ (Finset.mem_union_right _ haE)
      rcases a with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩
      · have := hτN v h2; change τ v < _ at h1; omega
      · have := hτN n h2; change τ n < _ at h1; omega
      · exact hnofoot j
    have hD'p : ∀ e ∈ D'.ends, D'.pair e ∈ D'.ends := fun e he => by
      by_contra hn
      exact (D'.pair_eq_self e).1 (by rw [← (D'.pair_eq_self _).2 hn, D'.pair_pair]) he
    have hEp : ∀ e ∈ E.ends, E.pair e ∈ E.ends := fun e he => by
      by_contra hn
      exact (E.pair_eq_self e).1 (by rw [← (E.pair_eq_self _).2 hn, E.pair_pair]) he
    let F : JacobiDiagram (.twist 0) L :=
      { ends := D'.ends ∪ E.ends
        pair := fun e => if e ∈ D'.ends then D'.pair e else E.pair e
        pair_pair := fun e => by
          by_cases he : e ∈ D'.ends
          · simp only [he, if_true, hD'p e he, D'.pair_pair]
          · by_cases hE : e ∈ E.ends
            · have : E.pair e ∉ D'.ends := Finset.disjoint_right.1 hdisj (hEp e hE)
              simp only [he, if_false, this, E.pair_pair]
            · have h' := (E.pair_eq_self e).2 hE
              simp only [he, if_false, h']
        pair_eq_self := fun e => by
          by_cases he : e ∈ D'.ends
          · simp only [he, if_true, Finset.mem_union, true_or, not_true_eq_false,
              iff_false]
            exact fun h => (D'.pair_eq_self e).1 h he
          · simp only [he, if_false, Finset.mem_union, false_or, E.pair_eq_self]
        inner_mem := fun v k k' h => by
          rw [Finset.mem_union] at h ⊢
          exact h.imp (D'.inner_mem v k k') (E.inner_mem v k k') }
    have hu1 : IsDisjUnion D' E F := ⟨hdisj, fun e => Finset.mem_union,
      fun e he => if_pos he, fun e he => if_neg (Finset.disjoint_right.1 hdisj he)⟩
    have hu2 : IsDisjUnion E D' F := ⟨hdisj.symm, fun e => Finset.mem_union.trans or_comm,
      fun e he => if_neg (Finset.disjoint_right.1 hdisj he), fun e he => if_pos he⟩
    have hDD' : mk (FreeAlgebra.ι R D) = mk (FreeAlgebra.ι R D') := by
      have := RingQuot.mkAlgHom_rel R (AlgRel.relator (R := R) (L := L) (Relator.iso hiso))
      simp only [map_sub, Finsupp.linearCombination_single, one_smul, map_zero] at this
      exact sub_eq_zero.1 this
    have h1 := RingQuot.mkAlgHom_rel R (AlgRel.union (R := R) hu1)
    have h2 := RingQuot.mkAlgHom_rel R (AlgRel.union (R := R) hu2)
    rw [map_mul] at h1 h2
    change mk _ * mk _ = mk _ at h1 h2
    rw [hDD', h1, h2]
  have hgen : ∀ D y, mk (FreeAlgebra.ι R D) * y = y * mk (FreeAlgebra.ι R D) := by
    intro D y
    obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective R _ y
    induction a using FreeAlgebra.induction with
    | grade0 r => rw [AlgHom.commutes]; exact (Algebra.commutes r _).symm
    | grade1 E => exact gen D E
    | mul a b ha hb => rw [map_mul, ← mul_assoc, ha, mul_assoc, hb, mul_assoc]
    | add a b ha hb => rw [map_add, mul_add, add_mul, ha, hb]
  intro x y
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective R _ x
  induction a using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact Algebra.commutes r _
  | grade1 D => exact hgen D y
  | mul a b ha hb => rw [map_mul, mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  | add a b ha hb => rw [map_add, add_mul, mul_add, ha, hb]

/-- The algebra of Jacobi diagrams is commutative: the disjoint union does not depend on the
order of the two diagrams. -/
instance instCommRing : CommRing (JacobiAlgebra R L) where
  mul_comm := JacobiAlgebra.mul_comm R L

/-- The ideal of the algebra of Jacobi diagrams generated by the diagrams of degree at least
`n`.

See more: bar-natan-le-thurston-wheels p.8
See more: bar-natan-le-thurston-wheels p.7 -/
def degreeIdeal (n : ℕ) : Ideal (JacobiAlgebra R L) :=
  Ideal.span ((fun D => RingQuot.mkAlgHom R (AlgRel R L) (FreeAlgebra.ι R D)) ''
    {D | n ≤ D.degree})

/-- The ideals of the degree filtration decrease. -/
theorem degreeIdeal_le_of_le {m n : ℕ} (h : m ≤ n) : degreeIdeal R L n ≤ degreeIdeal R L m :=
  Ideal.span_mono (Set.image_mono fun _ hD => le_trans h hD)

/-- The completion of the algebra of Jacobi diagrams by the degree, as a subalgebra of the
product of its quotients by the degree ideals: the families of classes that are compatible under
the maps from one quotient to the next.

See more: bar-natan-le-thurston-wheels p.8
See more: bar-natan-le-thurston-wheels p.7 -/
def completionSubalgebra :
    Subalgebra R (∀ n : ℕ, JacobiAlgebra R L ⧸ degreeIdeal R L n) where
  carrier := {x | ∀ m n (h : m ≤ n), Ideal.Quotient.factor
    (degreeIdeal_le_of_le R L h) (x n) = x m}
  mul_mem' hx hy m n h := by rw [Pi.mul_apply, map_mul, hx m n h, hy m n h, Pi.mul_apply]
  add_mem' hx hy m n h := by rw [Pi.add_apply, map_add, hx m n h, hy m n h, Pi.add_apply]
  algebraMap_mem' r m n h := by
    rw [Pi.algebraMap_apply, Pi.algebraMap_apply, ← Ideal.Quotient.mk_algebraMap,
      ← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.factor_mk]

/-- The completion of the algebra of Jacobi diagrams by the degree. -/
abbrev Completion : Type _ := ↥(completionSubalgebra R L)

/-- The classes of an element modulo the degree ideals are compatible. -/
theorem pi_mkₐ_mem_completionSubalgebra (x : JacobiAlgebra R L) :
    AlgHom.pi (fun n => Ideal.Quotient.mkₐ R (degreeIdeal R L n)) x ∈
      completionSubalgebra R L :=
  fun m n h => by
    rw [AlgHom.pi_apply, AlgHom.pi_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.factor_mk, Ideal.Quotient.mkₐ_eq_mk]

/-- The map from the algebra of Jacobi diagrams to its completion: an element is sent to the
family of its classes modulo the degree ideals.

See more: bar-natan-le-thurston-wheels p.8
See more: bar-natan-le-thurston-wheels p.7 -/
def toCompletion : JacobiAlgebra R L →ₐ[R] Completion R L :=
  (AlgHom.pi fun n => Ideal.Quotient.mkₐ R (degreeIdeal R L n)).codRestrict
    (completionSubalgebra R L) (pi_mkₐ_mem_completionSubalgebra R L)

open Classical in
/-- Keeping the diagrams with a leg in every component and sending the others to zero respects
the relations of the algebra. -/
theorem lift_univalent_eq_of_algRel :
    ∀ ⦃x y : FreeAlgebra R (JacobiDiagram (.twist 0) L)⦄, AlgRel R L x y →
      FreeAlgebra.lift R (fun D => if D.IsBoundaryConnected then
        RingQuot.mkAlgHom R (AlgRel R L) (FreeAlgebra.ι R D) else 0) x =
      FreeAlgebra.lift R (fun D => if D.IsBoundaryConnected then
        RingQuot.mkAlgHom R (AlgRel R L) (FreeAlgebra.ι R D) else 0) y := by
  intro x y h
  cases h with
  | @union D E F hu =>
    obtain ⟨hdj, hF, hFD, hFE⟩ := hu
    have hpart : ∀ G : JacobiDiagram (.twist 0) L, (∀ e ∈ G.ends, F.pair e = G.pair e) →
        ∀ e ∈ G.ends, ∀ b,
          (Relation.ReflTransGen (fun a b => b = G.pair a ∨
            ∃ x l l', a = .inner x l ∧ b = .inner x l') e b →
            b ∈ G.ends ∧ Relation.ReflTransGen (fun a b => b = F.pair a ∨
              ∃ x l l', a = .inner x l ∧ b = .inner x l') e b) ∧
          (Relation.ReflTransGen (fun a b => b = F.pair a ∨
            ∃ x l l', a = .inner x l ∧ b = .inner x l') e b →
            b ∈ G.ends ∧ Relation.ReflTransGen (fun a b => b = G.pair a ∨
              ∃ x l l', a = .inner x l ∧ b = .inner x l') e b) := by
      intro G hG e he b
      have hpm : ∀ a ∈ G.ends, G.pair a ∈ G.ends := fun a ha => by
        by_contra hn
        exact (G.pair_eq_self a).1 (by rw [← (G.pair_eq_self _).2 hn, G.pair_pair]) ha
      constructor
      · intro hp
        induction hp with
        | refl => exact ⟨he, .refl⟩
        | tail _ hbc ih =>
          obtain ⟨hb, p⟩ := ih
          rcases hbc with rfl | ⟨x, l, l', rfl, rfl⟩
          · exact ⟨hpm _ hb, p.tail (Or.inl (hG _ hb).symm)⟩
          · exact ⟨G.inner_mem x l l' hb, p.tail (Or.inr ⟨x, l, l', rfl, rfl⟩)⟩
      · intro hp
        induction hp with
        | refl => exact ⟨he, .refl⟩
        | tail _ hbc ih =>
          obtain ⟨hb, p⟩ := ih
          rcases hbc with rfl | ⟨x, l, l', rfl, rfl⟩
          · rw [hG _ hb]; exact ⟨hpm _ hb, p.tail (Or.inl rfl)⟩
          · exact ⟨G.inner_mem x l l' hb, p.tail (Or.inr ⟨x, l, l', rfl, rfl⟩)⟩
    have hbc : ∀ G : JacobiDiagram (.twist 0) L, (∀ e ∈ G.ends, e ∈ F.ends) →
        (∀ e ∈ G.ends, F.pair e = G.pair e) → F.IsBoundaryConnected →
        G.IsBoundaryConnected := fun G hGF hG hFc e he => by
      obtain ⟨u, hu, p⟩ := hFc e (hGF e he)
      exact ⟨u, hu, ((hpart G hG e he u).2 p).2⟩
    have hiff : F.IsBoundaryConnected ↔ D.IsBoundaryConnected ∧ E.IsBoundaryConnected := by
      refine ⟨fun h => ⟨hbc D (fun e he => (hF e).2 (Or.inl he)) hFD h,
        hbc E (fun e he => (hF e).2 (Or.inr he)) hFE h⟩, fun ⟨hD, hE⟩ e he => ?_⟩
      rcases (hF e).1 he with he | he
      · obtain ⟨u, hu, p⟩ := hD e he
        exact ⟨u, hu, ((hpart D hFD e he u).1 p).2⟩
      · obtain ⟨u, hu, p⟩ := hE e he
        exact ⟨u, hu, ((hpart E hFE e he u).1 p).2⟩
    rw [map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
    by_cases hD : D.IsBoundaryConnected
    · by_cases hE : E.IsBoundaryConnected
      · rw [if_pos hD, if_pos hE, if_pos (hiff.2 ⟨hD, hE⟩), ← map_mul]
        exact RingQuot.mkAlgHom_rel R (AlgRel.union ⟨hdj, hF, hFD, hFE⟩)
      · rw [if_neg hE, mul_zero, if_neg fun h => hE (hiff.1 h).2]
    · rw [if_neg hD, zero_mul, if_neg fun h => hD (hiff.1 h).1]
  | @empty D hD =>
    rw [FreeAlgebra.lift_ι_apply, map_one, if_pos (show D.IsBoundaryConnected from
      fun e he => absurd (hD ▸ he) (Finset.notMem_empty e))]
    exact (RingQuot.mkAlgHom_rel R (AlgRel.empty (R := R) hD)).trans (map_one _)
  | @relator r hr =>
    let g : (JacobiDiagram (.twist 0) L →₀ R) →ₗ[R] JacobiAlgebra R L :=
      Finsupp.linearCombination R fun D => RingQuot.mkAlgHom R (AlgRel R L) (FreeAlgebra.ι R D)
    have hg : Submodule.span R {r | Relator R true r} ≤ LinearMap.ker g := by
      rw [Submodule.span_le]
      intro r' hr'
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      have := RingQuot.mkAlgHom_rel R (AlgRel.relator (R := R) (L := L) hr')
      rw [map_zero, ← AlgHom.toLinearMap_apply, Finsupp.apply_linearCombination] at this
      exact this
    let f : (JacobiDiagram (.twist 0) L →₀ R) →ₗ[R] (JacobiDiagram (.twist 0) L →₀ R) :=
      Finsupp.linearCombination R fun D =>
        if D.IsBoundaryConnected then Finsupp.single D 1 else 0
    have h0 : f r ∈ Submodule.span R {r | Relator R true r} :=
      JacobiSpace.span_relator_le_comap_univalent R (.twist 0) L (Submodule.subset_span hr)
    have hl : FreeAlgebra.lift R (fun D => if D.IsBoundaryConnected then
        RingQuot.mkAlgHom R (AlgRel R L) (FreeAlgebra.ι R D) else 0)
          (Finsupp.linearCombination R (FreeAlgebra.ι R) r) =
        g (f r) := by
      rw [← AlgHom.toLinearMap_apply, Finsupp.apply_linearCombination]
      clear h0 hr
      induction r using Finsupp.induction_linear with
      | zero => rw [map_zero, map_zero, map_zero]
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
      | single D c =>
        rw [Finsupp.linearCombination_single,
          Finsupp.linearCombination_single, Function.comp_apply, AlgHom.toLinearMap_apply,
          FreeAlgebra.lift_ι_apply]
        split_ifs
        · rw [map_smul, Finsupp.linearCombination_single, one_smul]
        · rw [smul_zero, smul_zero, map_zero]
    rw [hl, hg h0, map_zero]

end JacobiAlgebra

/-- The completed algebra of open Jacobi diagrams: diagrams without skeleton whose legs all
carry the same label, with the disjoint union as product.

See more: bar-natan-le-thurston-wheels p.8
See more: bar-natan-le-thurston-wheels p.7 -/
abbrev OpenJacobiAlgebra (R : Type*) [CommRing R] : Type _ := JacobiAlgebra.Completion R Unit

/-- The completed algebra of Jacobi diagrams without skeleton and without legs, with the
disjoint union as product.

See more: habiro-le-unified-simple-lie p.9
See more: le-murakami-ohtsuki p.3 -/
abbrev VacuumJacobiAlgebra (R : Type*) [CommRing R] : Type _ :=
  JacobiAlgebra.Completion R Empty

namespace JacobiDiagram

variable {X : TangleSkeleton} {Y : Type*}

/-- The half-edges on `X ∪ Y` split into two copies: the half-edges at the trivalent vertices
with an even number, with all legs and feet, and the half-edges at the vertices with an odd
number, which stand for the half-edges of a diagram without skeleton and labels. -/
def vacuumSplit : HalfEdge X Y ≃ HalfEdge X Y ⊕ HalfEdge (.twist 0) Empty where
  toFun
    | .inner v k => if v % 2 = 0 then .inl (.inner (v / 2) k) else .inr (.inner (v / 2) k)
    | e => .inl e
  invFun
    | .inl (.inner v k) => .inner (2 * v) k
    | .inl e => e
    | .inr (.inner v k) => .inner (2 * v + 1) k
    | .inr (.leg y _) => y.elim
    | .inr (.foot j _) => j.elim (fun i => i.elim0) (fun i => i.elim0)
  left_inv
    | .inner v k => by
      by_cases h : v % 2 = 0
      · simp only [h, if_true]; congr 1; omega
      · simp only [h, if_false]; congr 1; omega
    | .leg .. | .foot .. => rfl
  right_inv
    | .inl (.inner v k) => by
      simp only [Nat.mul_mod_right, if_true, Nat.mul_div_cancel_left v two_pos]
    | .inl (.leg ..) | .inl (.foot ..) => rfl
    | .inr (.inner v k) => by
      simp only [show (2 * v + 1) % 2 = 1 by omega, show (2 * v + 1) / 2 = v by omega]; rfl
    | .inr (.leg y _) => y.elim
    | .inr (.foot j _) => j.elim (fun i => i.elim0) (fun i => i.elim0)

/-- The pairing of the union with a vacuum diagram is an involution. -/
theorem vacuumUnion_pair_pair (V : JacobiDiagram (.twist 0) Empty) (D : JacobiDiagram X Y)
    (e : HalfEdge X Y) :
    vacuumSplit.symm (Sum.map D.pair V.pair (vacuumSplit (vacuumSplit.symm
      (Sum.map D.pair V.pair (vacuumSplit e))))) = e := by
  rw [Equiv.apply_symm_apply, Equiv.symm_apply_eq]
  rcases vacuumSplit e with a | b
  · rw [Sum.map_inl, Sum.map_inl, D.pair_pair]
  · rw [Sum.map_inr, Sum.map_inr, V.pair_pair]

/-- The pairing of the union with a vacuum diagram fixes exactly the half-edges that are not
in use. -/
theorem vacuumUnion_pair_eq_self (V : JacobiDiagram (.twist 0) Empty) (D : JacobiDiagram X Y)
    (e : HalfEdge X Y) :
    vacuumSplit.symm (Sum.map D.pair V.pair (vacuumSplit e)) = e ↔
      e ∉ (D.ends.disjSum V.ends).map vacuumSplit.symm.toEmbedding := by
  rw [Equiv.symm_apply_eq, Finset.mem_map_equiv, Equiv.symm_symm]
  rcases vacuumSplit e with a | b
  · rw [Sum.map_inl, Sum.inl.injEq, Finset.inl_mem_disjSum, D.pair_eq_self]
  · rw [Sum.map_inr, Sum.inr.injEq, Finset.inr_mem_disjSum, V.pair_eq_self]

/-- In the union with a vacuum diagram a vertex has all three half-edges in use as soon as it
has one. -/
theorem vacuumUnion_inner_mem (V : JacobiDiagram (.twist 0) Empty) (D : JacobiDiagram X Y)
    (v : ℕ) (k k' : Fin 3)
    (h : HalfEdge.inner v k ∈ (D.ends.disjSum V.ends).map vacuumSplit.symm.toEmbedding) :
    HalfEdge.inner v k' ∈ (D.ends.disjSum V.ends).map vacuumSplit.symm.toEmbedding := by
  rw [Finset.mem_map_equiv, Equiv.symm_symm] at h ⊢
  by_cases hv : v % 2 = 0
  · change (if v % 2 = 0 then _ else _) ∈ _ at h
    change (if v % 2 = 0 then _ else _) ∈ _
    rw [if_pos hv, Finset.inl_mem_disjSum] at h ⊢
    exact D.inner_mem _ _ _ h
  · change (if v % 2 = 0 then _ else _) ∈ _ at h
    change (if v % 2 = 0 then _ else _) ∈ _
    rw [if_neg hv, Finset.inr_mem_disjSum] at h ⊢
    exact V.inner_mem _ _ _ h

/-- The disjoint union of a diagram `D` on `X ∪ Y` and a diagram `V` without skeleton and
labels: the vertex `v` of `D` becomes the vertex `2 v`, and the vertex `v` of `V` the vertex
`2 v + 1`. -/
def vacuumUnion (V : JacobiDiagram (.twist 0) Empty) (D : JacobiDiagram X Y) :
    JacobiDiagram X Y where
  ends := (D.ends.disjSum V.ends).map vacuumSplit.symm.toEmbedding
  pair e := vacuumSplit.symm (Sum.map D.pair V.pair (vacuumSplit e))
  pair_pair := vacuumUnion_pair_pair V D
  pair_eq_self := vacuumUnion_pair_eq_self V D
  inner_mem := vacuumUnion_inner_mem V D

end JacobiDiagram
