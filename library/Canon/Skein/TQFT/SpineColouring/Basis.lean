import Canon.Skein.TQFT.SpineColouring

/-!
# The colourings of a spine that index a basis

The weights of a degree `d` colouring of the modified graph of a spine are given modulo `2ℤ` only, so
that there can be infinitely many colourings.  A maximal tree of the graph and a lift to `ℂ` of the
values on the meridians select finitely many of them, and these index a basis of the degree `-d` part
of the state space of the surface.

## Main definitions

* `RefinedNotions.SpineColouring.MaximalTree`: a maximal tree that leaves out the edge `e₁`.
* `RefinedNotions.SpineColouring.basisColourings`: the set `B_d` of the colourings that index the basis.
-/

open QuantumSl2 SpineGraph

noncomputable section

namespace RefinedNotions.SpineColouring

variable {V E : Type} [Fintype E] [DecidableEq V]

/-- A maximal tree of the graph that does not contain the edge `e₁`: a set of edges that links any
two vertices, while no smaller set does.  For a circle it is empty.

See more: standard textbooks -/
structure MaximalTree (Γ : SpineGraph V E) (e₁ : E) where
  /-- The edges of the tree. -/
  edges : Set E
  minimal : Minimal (fun T : Set E => ∀ v w, Relation.ReflTransGen
    (fun a b => ∃ e ∈ T, s(Γ.src e, Γ.tgt e) = s(some a, some b)) v w) edges
  notMem : e₁ ∉ edges

/-- The set `H_r⁺`: the positive elements of `H_r` for even `r`, and all of `H_r` for odd `r`. -/
def weightSetHPos (r : ℕ) : Finset ℤ := (weightSetH r).filter fun h => Even r → 0 < h

variable [DecidableEq E] {Γ : SpineGraph V E} {e₁ : E} {r : ℕ} [r.AtLeastTwo] {g : E → DegreeGroup}
  {d : ℤ}

/-- The weight of an edge of the graph.  For `e₁` it is that of the last piece, which bears this
name in the modified graph. -/
def edgeWeight (c : Γ.DegreeColouring e₁ r g d) (e : E) : ℂ :=
  c.weight (if h : e = e₁ then .inr 3 else .inl ⟨e, h⟩)

/-- The set `B_d`, for a maximal tree `T` of the graph of a spine and a lift `ω` of the values of the
cohomology class on the meridians of the edges: the colourings of degree `d` of the modified graph in
which the weight of every edge `e` outside `T`, the edge `e₁` among them, lies in `ω e + H_r⁺`.

See more: bcgp-non-semisimple-tqft p.44
Convention: a SpineGraph and any values ω on its meridians stand for spine and class. -/
def basisColourings (T : MaximalTree Γ e₁) (r : ℕ) [r.AtLeastTwo] (ω : E → ℂ) (d : ℤ) :
    Set (Γ.DegreeColouring e₁ r (fun e => ω e) d) :=
  {c | ∀ e ∉ T.edges, ∃ h ∈ weightSetHPos r, edgeWeight c e = ω e + h}

end RefinedNotions.SpineColouring
