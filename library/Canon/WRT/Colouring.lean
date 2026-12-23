/-
Colourings of banded graphs with vertices of degree three and one.
-/
import Canon.TuraevViro.Admissible
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Basic

/-!
# Colourings of a banded graph

In the skein-theoretic construction of the Witten–Reshetikhin–Turaev spaces at a level `N`, a basis
of the space of a surface with coloured banded points is indexed by colourings of a graph in a
handlebody whose vertices have degree three, except for the ends at the banded points.  The
colours depend on the parity of the level.  For odd `N`, the `SO(3)` theory, they are the even
numbers up to `N - 2`; for `N = 2 r`, the `SU(2)` theory, they are all the numbers up to `r - 2`.
In both cases the colours at a vertex of degree three form an admissible triple for the bound
`N`, respectively `r`, and an edge that ends at a banded point carries the colour of that point.

For odd `N` odd colours are admissible as well, but they give no new vectors: an odd colour `c`
stands for the even colour `N - 2 - c`, on an edge and at a banded point.  So the admissible
colourings with colours of both parities, which are those at the level `2 N`, are in general too
many for a basis, and the banded points have even colours too.

Only the incidences of the graph matter.  They are recorded by a map `ends : V → Fin 3 → E`, where
`V` is the type of vertices of degree three and `E` the type of edges: the three half-edges at the
vertex `v` lie on the edges `ends v 0`, `ends v 1` and `ends v 2`.  A loop at `v` occurs twice in
this list, and a closed edge without vertices, such as the core circle of a solid torus, does not
occur in any.  The banded points form a type `P`, and `leg x` is the edge that ends at the banded
point `x`.  For a closed surface `P` is empty.

## Main definitions

* `WRT.colourings N ends leg colour`: the set of the colourings at the level `N` of the graph
  with incidences `ends`, whose edges `leg x` end at banded points of colours `colour x`.
* `WRT.colourLevel N`: the bound that governs the colours, `N` for odd `N` and `r` for `N = 2 r`.
-/

namespace WRT

variable {V E P : Type*}

/-- The bound that governs the colours at the level `N`: `N` itself if it is odd, `r` if
`N = 2 r`. -/
def colourLevel (N : ℕ) : ℕ := if Odd N then N else N / 2

/-- The colourings at the level `N` of a banded graph whose vertices have degree three or one,
the ends of degree one being banded points of the boundary surface, that index the skein-theoretic
basis of the space of the surface and are counted by its dimension: for an odd level the even
admissible colourings, not all the admissible ones, which are the colourings at the level `2 N`,
and for an even level the labellings of the `SU(2)` theory.  At an odd level the banded points have
even colours too.  The graph enters through its incidences only: `ends v i` is the edge on which the
`i`-th half-edge at the vertex `v` of degree three lies, and `leg x` is the edge that ends at the
banded point `x`, which has the colour `colour x`.  Put `M = N` for odd `N` and `M = r` for
`N = 2 r`.  A colouring is a map `σ` from the edges to the natural numbers such that

* every colour lies between `0` and `M - 2`, and is even if `N` is odd;
* at every vertex of degree three the colours `a`, `b`, `c` of the three half-edges are an
  admissible triple: `a ≤ b + c`, `b ≤ a + c`, `c ≤ a + b`, and `a + b + c` is even and at most
  `2 M - 4`;
* an edge that ends at a banded point has the colour of that point.

See more: koberda-santharoubane-quotients-surface-groups-homology p.7; entries p.10258; koberda-santharoubane-quotients-surface-groups-homology p.15; freedman-walker-wang p.6
Convention: sources differ on p-admissible at odd p: KS list (1)-(4), then require all colours even (p.7; counted at p.15); we take the usual sense, with all colours even, as entries p.10258. At N = 2r, outside KS's domain, the labels 0..r-2 of FWW Fact 2.4. Loops count twice; any incidence data are allowed. -/
def colourings (N : ℕ) (ends : V → Fin 3 → E) (leg : P → E) (colour : P → ℕ) : Set (E → ℕ) :=
  {σ | (∀ e, σ e + 2 ≤ colourLevel N ∧ (Odd N → Even (σ e))) ∧
    (∀ v, TuraevViro.Admissible (colourLevel N) (σ (ends v 0)) (σ (ends v 1)) (σ (ends v 2))) ∧
    ∀ x, σ (leg x) = colour x}

instance (N : ℕ) (ends : V → Fin 3 → E) (leg : P → E) (colour : P → ℕ) [Fintype V] [Fintype E]
    [Fintype P] (σ : E → ℕ) : Decidable (σ ∈ colourings N ends leg colour) := by
  unfold colourings colourLevel
  infer_instance

end WRT
