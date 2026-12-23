/-
The principal graph of a subfactor planar algebra, after V. F. R. Jones and D. Penneys.
-/
import Canon.PlanarAlgebra.Shaded.Subfactor
import Canon.PlanarAlgebra.GraphPlanarAlgebra
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# The principal graph of a subfactor planar algebra

The vertices of depth `n` are the Murray–von Neumann classes of the minimal projections of
`P (+, n)` outside the ideal of the last Jones projection. A vertex `[p]` of depth `n` and a vertex
`[q]` of depth `n + 1` are joined by as many edges as the dimension of `q P (+, n + 1) ι(p)`, and
each vertex is weighted by the unnormalised trace.

## Main definitions

* `ShadedPlanar.Operations.loopParameter`: the value of a closed loop, which is `δ` when loops
  count `δ` (`ShadedPlanar.Operations.loopParameter_eq`).
* `ShadedPlanar.Operations.jonesProjection`, `ShadedPlanar.Operations.basicIdeal`.
* `ShadedPlanar.Operations.IsMinimalProjection`, `ShadedPlanar.Operations.MvNEquiv`.
* `ShadedPlanar.Operations.principalGraph`, `ShadedPlanar.Operations.vertexDim`.
* `ShadedPlanar.Operations.HasFiniteDepth`.
-/

namespace ShadedPlanar

universe u

/-- The tangle without discs which consists of one closed loop in an unshaded region. -/
def Picture.loop : Picture (Empty.elim : Empty → Colour) (false, 0) where
  word := [Slice.min 0, Slice.max 0]
  valid := ⟨Nat.le_refl 0, Nat.le_refl 2, rfl⟩
  nodup := List.nodup_nil
  mem := nofun

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]

namespace Operations

variable (O : Operations P)

/-- The loop parameter of `O`: the number by which one closed loop multiplies the empty diagram.
It is `δ` whenever `O` has loop value `δ` and the empty diagram is non-zero; it is zero when the
closed loop is not a unique multiple of the empty diagram. -/
noncomputable def loopParameter : ℂ :=
  O.scalar false (O.act Picture.loop nofun)

/-- When contractible loops count `c` and the empty diagram is not zero, the loop parameter is
`c`. -/
theorem loopParameter_eq {c : ℂ} (hc : HasLoopValue O c) (hne : O.empty false ≠ 0) :
    O.loopParameter = c := by
  have hl : O.act Picture.loop nofun = c • O.empty false :=
    hc (Picture.empty false) Picture.loop [] [] 0 rfl rfl nofun
  have hu : ∃! a : ℂ, a • O.empty false = c • O.empty false :=
    ⟨c, rfl, fun a ha => smul_left_injective ℂ hne ha⟩
  rw [loopParameter, hl, scalar, dif_pos hu]
  exact smul_left_injective ℂ hne hu.exists.choose_spec

/-- The loop parameter of a subfactor planar algebra is its `δ`. -/
theorem loopParameter_of_isSubfactor {δ : ℝ} (h : IsSubfactor O δ) :
    O.loopParameter = (δ : ℂ) :=
  O.loopParameter_eq h.loop (h.empty_ne_zero false)

/-- The Jones projection of `P (+, m + 2)`: `δ⁻¹` times the diagram with `m` through strands and a
cap and a cup on the last two strands, where `δ` is the loop parameter of `O`.

See more: jones-penneys-embedding-theorem-finite p.11
Convention: the projection is `e = δ⁻¹ E` for the diagram `E` of the source; `δ` is read off `O` as the value of a closed loop, so it is the `δ` of `HasLoopValue O δ` when the empty diagram is non-zero; where there is no such value, or it is zero, the default is zero. -/
noncomputable def jonesProjection (m : ℕ) : P (false, m + 2) :=
  O.loopParameter⁻¹ • O.act (Picture.capCup false m) nofun

/-- The ideal of the last Jones projection `E` in `P (+, k)`: it is spanned by the products
`ι(x) E ι(y)` with `x` and `y` in the space below, and it is zero for `k = 0` and `k = 1`.

See more: jones-planar-algebras-i p.68
Convention: as usual `I 0 = I 1 = 0`, there being no Jones projection there; the map `ι` from the space below adds a through strand on the right. -/
noncomputable def basicIdeal : (k : ℕ) → Submodule ℂ (P (false, k))
  | 0 => ⊥
  | 1 => ⊥
  | m + 2 => Submodule.span ℂ
      {z | ∃ x y : P (false, m + 1),
        O.mul (O.mul (O.incl x) (O.jonesProjection m)) (O.incl y) = z}

/-- Finite depth: some Jones projection ideal is the whole space.

See more: jones-morrison-snyder-index-5 p.14
Convention: depth is finite when `I (k + 1) = P (+, k + 1)` for some `k ≥ 0`, which for a subfactor planar algebra is the finiteness of the principal graph. -/
def HasFiniteDepth : Prop :=
  ∃ k : ℕ, O.basicIdeal (k + 1) = ⊤

variable {s : Bool} {n : ℕ}

/-- A projection of `P (s, n)`: an element equal to its adjoint and to its square. -/
def IsProjection (p : P (s, n)) : Prop :=
  O.star p = p ∧ O.mul p p = p

/-- A minimal projection: a non-zero projection `p` such that the only projections `q` with
`p q = q` are zero and `p`.

See more: jones-planar-algebras-i p.68 -/
def IsMinimalProjection (p : P (s, n)) : Prop :=
  O.IsProjection p ∧ p ≠ 0 ∧ ∀ q, O.IsProjection q → O.mul p q = q → q = 0 ∨ q = p

/-- Murray–von Neumann equivalence: `p` and `q` are `u* u` and `u u*` for some `u`.

See more: standard textbooks -/
def MvNEquiv (p q : P (s, n)) : Prop :=
  ∃ u, O.mul (O.star u) u = p ∧ O.mul u (O.star u) = q

/-- A vertex of depth `n` of the principal graph: a class of minimal projections of `P (+, n)`
which are outside the ideal of the last Jones projection.

See more: jones-planar-algebras-i p.68
Convention: classes are those of the equivalence generated by the relation. -/
def Vertex (n : ℕ) : Type u :=
  Quot fun p q : {p : P (false, n) // O.IsMinimalProjection p ∧ p ∉ O.basicIdeal n} =>
    O.MvNEquiv p.1 q.1

/-- The vertices of the principal graph: a depth `n` with a vertex of depth `n`.

See more: chen-standard-lambda-lattices p.58 -/
def GraphVertex : Type u :=
  Σ n, O.Vertex n

/-- The vertex `[p]` of a minimal projection `p` outside the ideal: its depth and its class.

See more: standard textbooks -/
def vertexMk (p : P (false, n)) (h : O.IsMinimalProjection p ∧ p ∉ O.basicIdeal n) :
    O.GraphVertex :=
  ⟨n, Quot.mk _ ⟨p, h⟩⟩

variable {O}

/-- A projection representing a vertex. -/
noncomputable def GraphVertex.rep (v : O.GraphVertex) : P (false, v.1) :=
  v.2.out.1

variable (O)

/-- The dimension of `q P (+, n) ι(p)`, for `p` in the level below `n` and `q` in the level
`n`.

See more: jones-planar-algebras-i p.68
Convention: the corner is `q P ι(p)`, whose dimension is that of its adjoint `ι(p) P q` in a planar ∗-algebra; `P (+, n)` is finite-dimensional, and an infinite-dimensional space counts zero. -/
noncomputable def edgeDim {m : ℕ} (p : P (false, m)) (q : P (false, m + 1)) : ℕ :=
  Module.finrank ℂ (Submodule.span ℂ {z | ∃ x, O.mul (O.mul q x) (O.incl p) = z})

/-- The number of edges from a vertex up to a vertex one level higher, computed on representing
projections; zero when the second vertex is not one level higher. -/
noncomputable def upEdges (v w : O.GraphVertex) : ℕ :=
  if h : w.1 = v.1 + 1 then O.edgeDim (GraphVertex.rep v) (h ▸ GraphVertex.rep w) else 0

theorem upEdges_ne_zero {v w : O.GraphVertex} (h : O.upEdges v w ≠ 0) : w.1 = v.1 + 1 := by
  by_contra hn
  exact h (dif_neg hn)

/-- The edges of the principal graph with the side of every vertex: `[p]` of depth `n` and `[q]` of
depth `n + 1` are joined by `dim (q P (+, n + 1) ι(p))` edges and there are no other edges; the
vertices of even depth are on the side `+` and those of odd depth on the side `-`. -/
noncomputable def depthGraph : BipartiteMultigraph (O.GraphVertex) where
  adj v w := O.upEdges v w + O.upEdges w v
  adj_comm _ _ := Nat.add_comm _ _
  side v := v.1.bodd
  side_ne v w h := by
    by_cases hv : O.upEdges v w = 0
    · have hw := O.upEdges_ne_zero (v := w) (w := v) (by omega)
      cases hb : w.1.bodd <;> simp [hw, Nat.bodd_succ, hb]
    · have hw := O.upEdges_ne_zero hv
      cases hb : v.1.bodd <;> simp [hw, Nat.bodd_succ, hb]

variable {O} {δ : ℝ}

/-- In a subfactor planar algebra the empty diagram is a minimal projection, outside the zero ideal
of depth zero. -/
theorem isMinimalProjection_unit_zero (h : IsSubfactor O δ) :
    O.IsMinimalProjection (O.unit false 0) ∧ O.unit false 0 ∉ O.basicIdeal 0 := by
  have hne : O.unit false 0 ≠ 0 := h.empty_ne_zero false
  have hstar : O.star (O.unit false 0) = O.unit false 0 := by
    refine (h.act_mirror (Picture.unit false 0) nofun).symm.trans ?_
    exact congrArg (O.act (Picture.unit false 0)) (funext nofun)
  have hmul : O.mul (O.unit false 0) (O.unit false 0) = O.unit false 0 := by
    let X : Bool → Empty → Colour := fun _ => Empty.elim
    let e : Empty ≃ Σ _ : Bool, Empty := ⟨Empty.elim, fun q => q.2, nofun, fun q => q.2.elim⟩
    let x : ∀ q : Σ _ : Bool, Empty, P (X q.1 q.2) := fun q => q.2.elim
    have hg := h.act_glue (X := X) (Picture.mul false 0) (fun _ => Picture.unit false 0) x
    rw [← h.act_relabel _ e x] at hg
    refine Eq.trans (congrArg (O.act (Picture.mul false 0)) (funext fun b => ?_)) (hg.symm.trans ?_)
    · cases b <;> exact congrArg (O.act (Picture.unit false 0)) (funext fun i => i.elim)
    · have hX : (fun q : Σ _ : Bool, Empty => X q.1 q.2) ∘ e = Empty.elim := funext nofun
      have key : ∀ {Z : Empty → Colour} (_ : Z = Empty.elim) (T : Picture Z (false, 0))
          (_ : T.word = []) (z : ∀ i, P (Z i)), O.act T z = O.unit false 0 := by
        rintro Z rfl T hT z
        obtain rfl : T = Picture.unit false 0 := by
          obtain ⟨w, _, _, _⟩ := T
          cases hT
          rfl
        exact congrArg _ (funext nofun)
      exact key hX _ rfl _
  refine ⟨⟨⟨hstar, hmul⟩, hne, fun q hq _ => ?_⟩,
    fun hmem => hne ((Submodule.mem_bot ℂ).1 hmem)⟩
  obtain ⟨c, rfl⟩ : ∃ c : ℂ, c • O.unit false 0 = q := h.exists_smul_empty false q
  obtain ⟨f, hf⟩ := h.multilinear (Picture.mul false 0)
  have hcc : O.mul (c • O.unit false 0) (c • O.unit false 0) = (c * c) • O.unit false 0 := by
    show O.act (Picture.mul false 0)
      (fun b => bif b then c • O.unit false 0 else c • O.unit false 0) = _
    rw [← hf, show (fun b : Bool => bif b then c • O.unit false 0 else c • O.unit false 0) =
        fun b : Bool => c • O.unit false 0 from funext fun b => by cases b <;> rfl,
      f.map_smul_univ (fun _ => c), hf, Fintype.prod_bool]
    exact congrArg ((c * c) • ·)
      ((congrArg _ (funext fun b => by cases b <;> rfl)).trans hmul)
  have hc : c * c = c := smul_left_injective ℂ hne (hcc.symm.trans hq.2)
  rcases IsIdempotentElem.iff_eq_zero_or_one.1 hc with rfl | rfl
  · exact Or.inl (zero_smul ℂ _)
  · exact Or.inr (one_smul ℂ _)

/-- The principal graph of a subfactor planar algebra: the bipartite graph whose vertices of depth
`n` are the Murray–von Neumann classes of minimal projections of `P (+, n)` outside the ideal of
the Jones projection, `[p]` of depth `n` and `[q]` of depth `n + 1` being joined by
`dim (q P (+, n + 1) ι(p))` edges, with no other edges and with even depths on the side `+`,
together with its distinguished vertex, the class of the empty diagram in depth zero.

See more: jones-planar-algebras-i p.68
Convention: the value is the pair of the graph and the distinguished vertex; vertices are classes for the equivalence generated by the relation, itself an equivalence for subfactor planar algebras; edges are counted on chosen representatives, their number not depending on the choice. -/
noncomputable def principalGraph (h : IsSubfactor O δ) :
    BipartiteMultigraph (O.GraphVertex) × O.GraphVertex :=
  (O.depthGraph, O.vertexMk (O.unit false 0) (isMinimalProjection_unit_zero h))

variable (O)

/-- The weight of a vertex `[p]`: the unnormalised trace of `p`.

See more: chen-standard-lambda-lattices p.78
Convention: the trace is unnormalised, `δ ^ n` times the normalised one at depth `n`; it is evaluated on a chosen representative, and its real part is taken, the trace being real and positive for a subfactor planar algebra. -/
noncomputable def vertexDim (v : O.GraphVertex) : ℝ :=
  (O.rightTrace (GraphVertex.rep v)).re

variable {O}

/-- In a subfactor planar algebra the weight of every vertex is positive. -/
theorem vertexDim_pos (h : IsSubfactor O δ) (v : O.GraphVertex) : 0 < O.vertexDim v := by
  obtain ⟨⟨hstar, hmul⟩, hne, -⟩ := (Quot.out v.2).2.1
  obtain ⟨r, hr, he⟩ := h.positive v.1 (GraphVertex.rep v) hne
  rw [show O.star (GraphVertex.rep v) = GraphVertex.rep v from hstar,
    show O.mul (GraphVertex.rep v) (GraphVertex.rep v) = GraphVertex.rep v from hmul] at he
  show 0 < (O.rightTrace (GraphVertex.rep v)).re
  rw [he]
  exact hr

end Operations

end ShadedPlanar
