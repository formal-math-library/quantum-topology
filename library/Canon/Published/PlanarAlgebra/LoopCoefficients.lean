/-
The coefficients of an element of a subfactor planar algebra at the loops of a graph, after
S. Morrison and K. Walker.
-/
import Canon.Published.PlanarAlgebra.EdgeBasis

/-!
# The coefficients of an element of a subfactor planar algebra at the loops of a graph

An edge basis of a finite bipartite graph in a subfactor planar algebra turns an element with `2n`
points into a function on the loops of length `2n` of the graph. The maps of the edges of a loop
are composed to one element, whose points are those of the base vertex, then one point for every
edge, then those of the base vertex again. The strings of the edges are joined to the given element,
the other strings are joined around it, and this gives a number.

For the principal graph this is the map of the planar algebra to the graph planar algebra of its
principal graph.

## Main definitions

* `Published.PlanarAlgebra.EdgeBasis.pathBox`: the element of an edge path.
* `Published.PlanarAlgebra.EdgeBasis.loopDiagram`: the closed diagram of an element and a loop.
* `Published.PlanarAlgebra.EdgeBasis.loopCoeff`: the coefficients of an element at the loops.
-/

noncomputable section

open ShadedPlanar BipartiteMultigraph

universe u v

namespace Published.PlanarAlgebra

/-- The closed tangle in which a second disc lies inside the strings of a first one: its `2 * n`
strings are joined to the middle strings of the first disc, and the first `a` strings of the first
disc are joined to its last `a` strings around the second disc. -/
def pairTangle {s : Bool} {a n k : ℕ} (hs : a.bodd = s) (hk : k = a + n) :
    Picture (fun i : Bool => (bif i then (s, n) else (false, k) : Colour)) (false, 0) where
  word := Slice.disc 0 false :: Slice.disc (a + 2 * n) true :: (maxes a (2 * n) ++ maxes 0 a)
  valid := by
    subst hk
    have h₁ := valid_maxes (fun i : Bool => (bif i then (s, n) else (false, a + n) : Colour)) false
      (p := a) (a := 2 * a) (by omega) (2 * n)
    have h₂ := valid_maxes (fun i : Bool => (bif i then (s, n) else (false, a + n) : Colour)) false
      (p := 0) (a := 0) (by omega) a
    refine ⟨⟨Nat.le_refl 0, by simp [shade]⟩, ⟨by simp [Slice.inp, Slice.out]; omega,
      by simp [shade, hs]⟩, ?_⟩
    refine Valid.append (b := 2 * a) ?_ (by simpa using h₂)
    convert h₁ using 1
    simp [Slice.inp, Slice.out]
    omega
  nodup := by simp [discs_append, discs_cons, discs_maxes, Slice.name?]
  mem i := by cases i <;> simp [discs_append, discs_cons, Slice.name?]

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)] {V : Type v}
  [Fintype V] {O : Operations P} {G : BipartiteMultigraph V}

namespace EdgeBasis

variable (B : EdgeBasis O G)

/-- The element of an edge path has an even number of points. -/
theorem exists_two_mul_eq {l : List G.Dart} {v w : V} (h : IsPath v l w) :
    2 * ((B.depth w + l.length + B.depth v) / 2) = B.depth w + l.length + B.depth v := by
  induction l generalizing v with
  | nil => cases h; simp; omega
  | cons d l ih =>
    obtain ⟨rfl, h⟩ := h
    have h₁ := ih h
    have h₂ := two_mul_mid B.bodd_depth d.index
    simp only [List.length_cons]
    omega

/-- The map of an edge path, from the strands at its start `v` and one more strand for every edge to
the strands at its end `w`: the maps of the edges, one after the other. The map of the path without
edges is the projection. -/
def pathBox : ∀ (l : List G.Dart) {v w : V}, IsPath v l w →
    P (false, (B.depth w + l.length + B.depth v) / 2)
  | [], v, w, h => join O (B.depth v) (B.proj v) (B.proj v) (by omega) (by omega) (by
      cases h; simp; omega)
  | d :: l, v, w, h => join O (B.depth d.dst) (pathBox l h.2) (B.box d.src d.dst d.index)
      (by have := B.exists_two_mul_eq h.2; omega)
      (by have := two_mul_mid B.bodd_depth d.index; omega) (by
        have h₁ := B.exists_two_mul_eq h.2
        have h₂ := two_mul_mid B.bodd_depth d.index
        have h₃ := B.exists_two_mul_eq h
        obtain ⟨rfl, h⟩ := h
        simp only [List.length_cons] at h₃ ⊢
        omega)

/-- The closed diagram of an element and a loop: the strings of the element are joined to the
strings of the edges of the loop. -/
def loopDiagram {c : Colour} (x : P c) (γ : G.Loop c) : P (false, 0) :=
  O.act (pairTangle (s := c.1) (a := B.depth γ.1.1) (n := c.2)
      (k := (B.depth γ.1.1 + γ.1.2.length + B.depth γ.1.1) / 2)
      ((B.bodd_depth _).trans γ.2.1) (by have := γ.2.2.1; omega)) fun
    | false => B.pathBox γ.1.2 γ.2.2.2
    | true => x

/-- The closed diagram depends linearly on the element. -/
theorem exists_linearMap_loopDiagram (h : IsPlanarAlgebra O) {c : Colour} (γ : G.Loop c) :
    ∃ f : P c →ₗ[ℂ] P (false, 0), ∀ x, f x = B.loopDiagram x γ := by
  obtain ⟨m, hm⟩ := h.multilinear (pairTangle (s := c.1) (a := B.depth γ.1.1) (n := c.2)
      (k := (B.depth γ.1.1 + γ.1.2.length + B.depth γ.1.1) / 2)
      ((B.bodd_depth _).trans γ.2.1) (by have := γ.2.2.1; omega))
  let y : ∀ i : Bool, P (bif i then (c.1, c.2) else (false, (B.depth γ.1.1 + γ.1.2.length +
      B.depth γ.1.1) / 2)) := fun
    | false => B.pathBox γ.1.2 γ.2.2.2
    | true => (0 : P c)
  refine ⟨m.toLinearMap y true, fun x => (hm _).trans (congrArg _ (funext fun i => ?_))⟩
  cases i
  · exact Function.update_of_ne (by simp) _ _
  · exact Function.update_self _ _ _

end EdgeBasis

/-- In a subfactor planar algebra every element without points is its scalar times the empty
diagram. -/
theorem scalar_smul_empty {δ : ℝ} (h : IsSubfactor O δ) {s : Bool} (x : P (s, 0)) :
    O.scalar s x • O.empty s = x := by
  obtain ⟨c, hc⟩ := h.exists_smul_empty s x
  have hu : ∃! c : ℂ, c • O.empty s = x := ⟨c, hc, fun d hd =>
    smul_left_injective ℂ (h.empty_ne_zero s) (hd.trans hc.symm)⟩
  rw [Operations.scalar, dif_pos hu]
  exact hu.exists.choose_spec

namespace EdgeBasis

variable (B : EdgeBasis O G)

/-- The coefficients of an element of a subfactor planar algebra at the loops of a graph with an
edge basis: the value of the closed diagram of the element and the loop, divided by the weight of
the base vertex.

For the principal graph, with the projections that its vertices stand for, this is the map of the
planar algebra to the graph planar algebra of its principal graph. The graph planar algebra has the
weights of the edge basis.

See more: standard notion (Jones and Penneys, The embedding theorem for finite depth subfactor planar algebras,
arXiv:1007.3173, §§3–4; Grossman, Morrison, Penneys, Peters and Snyder, The Extended Haagerup fusion
categories, arXiv:1810.06076, §3 (after Morrison and Walker, 2010)) -/
def loopCoeff {δ : ℝ} (h : IsSubfactor O δ) (c : Colour) : P c →ₗ[ℂ] (G.Loop c → ℂ) where
  toFun x γ := O.scalar false (B.loopDiagram x γ) / B.weight γ.1.1
  map_add' x y := funext fun γ => by
    obtain ⟨f, hf⟩ := B.exists_linearMap_loopDiagram h.toIsPlanarAlgebra γ
    rw [Pi.add_apply, ← add_div]
    refine congrArg (· / _) (smul_left_injective ℂ (h.empty_ne_zero false) ?_)
    simp only [add_smul, scalar_smul_empty h, ← hf, map_add]
  map_smul' a x := funext fun γ => by
    obtain ⟨f, hf⟩ := B.exists_linearMap_loopDiagram h.toIsPlanarAlgebra γ
    rw [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, ← mul_div_assoc]
    refine congrArg (· / _) (smul_left_injective ℂ (h.empty_ne_zero false) ?_)
    simp only [mul_smul, scalar_smul_empty h, ← hf, map_smul]

end EdgeBasis

end Published.PlanarAlgebra
