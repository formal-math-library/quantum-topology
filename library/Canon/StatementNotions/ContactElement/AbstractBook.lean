/-
The contact element of an abstract open book, in the terms of Honda, Kazez and Matić.
-/
import Canon.Manifold.Orientation.Interval
import Canon.Manifold.Orientation.Prod
import Canon.StatementNotions.ContactElement

/-!
# The contact element of an abstract open book

An abstract open book is a compact oriented surface `S` with a diffeomorphism `h` that is the
identity on the boundary.  It gives the closed manifold `S × [0, 1] / ∼`, in which `(x, 1)` is
`(h x, 0)` and each segment `{x} × [0, 1]` over the boundary is one point.

Honda, Kazez and Matić cut `S` into a disc by arcs `a i` and push them a little to arcs `b i`.  The
boundaries of the discs `a i × [0, 1/2]` and `b i × [1/2, 1]` are the circles of a Heegaard diagram,
and the crossings of `a i` with `b i` are a generator of its chain complex.  The class of this
generator is the contact element.

## Main definitions

* `StatementNotions.AbstractOpenBook`: the pair of `S` and `h`.
* `StatementNotions.AbstractOpenBook.Supports`: the manifold of the book is `M`, and the book supports
  the contact structure of a form on `M`.
* `StatementNotions.AbstractOpenBook.IsBasis`: the arcs `a i` and `b i` with the thin regions between
  them.
* `StatementNotions.AbstractOpenBook.IsDiagram`: the diagram and its generator.
* `StatementNotions.AbstractOpenBook.IsContactElement`: the contact element.
-/

open FloerAnalysis HeegaardFloer Manifold Set

open scoped ContDiff DirectSum

noncomputable section

namespace StatementNotions

/-- An *abstract open book* `(S, h)`: a compact oriented surface `S`, the page, and a diffeomorphism
`h` of it that fixes every point of the boundary, the monodromy. -/
structure AbstractOpenBook where
  /-- The page `S`. -/
  Page : Type
  [topologicalSpace : TopologicalSpace Page]
  [t2Space : T2Space Page]
  [compactSpace : CompactSpace Page]
  [chartedSpace : ChartedSpace (EuclideanHalfSpace 2) Page]
  [isManifold : IsManifold (𝓡∂ 2) ∞ Page]
  /-- The orientation of the page. -/
  orientation : Manifold.Orientation (𝓡∂ 2) Page
  /-- The monodromy `h`. -/
  monodromy : Page ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ Page
  /-- The monodromy is the identity on the boundary. -/
  monodromy_apply : ∀ x ∈ (𝓡∂ 2).boundary Page, monodromy x = x

namespace AbstractOpenBook

variable (B : AbstractOpenBook)

instance : TopologicalSpace B.Page := B.topologicalSpace

instance : T2Space B.Page := B.t2Space

instance : CompactSpace B.Page := B.compactSpace

instance : ChartedSpace (EuclideanHalfSpace 2) B.Page := B.chartedSpace

instance : IsManifold (𝓡∂ 2) ∞ B.Page := B.isManifold

/-- The identifications in `S × [0, 1]`: the point `(x, 1)` is `(h x, 0)`, and for `x` on the
boundary all points `(x, t)` are one. -/
inductive Glues : B.Page × unitInterval → B.Page × unitInterval → Prop
  | monodromy (x : B.Page) : Glues (x, 1) (B.monodromy x, 0)
  | boundary (x : B.Page) (hx : x ∈ (𝓡∂ 2).boundary B.Page) (t t' : unitInterval) :
    Glues (x, t) (x, t')

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The map `q` from `S × [0, 1]` makes the oriented manifold `(M, o)` the manifold
`S × [0, 1] / ∼` of the open book, and the book *supports* the contact structure of `α`.  The map is
smooth, an embedding on each page `S × {t}` and a positive local diffeomorphism off the boundary of
`S`, which it maps onto the binding; the page `S × {t}` has the angle `2πt`. -/
def Supports (o : Manifold.Orientation (𝓡 3) M)
    (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (q : B.Page × unitInterval → M) : Prop :=
  Topology.IsQuotientMap q ∧ (∀ y y', q y = q y' ↔ Relation.EqvGen B.Glues y y') ∧
  ContMDiff ((𝓡∂ 2).prod (𝓡∂ 1)) (𝓡 3) ∞ q ∧
  (∀ x t, Function.Injective (mfderiv (𝓡∂ 2) (𝓡 3) (fun x => q (x, t)) x)) ∧
  (∀ x ∈ (𝓡∂ 2).interior B.Page, ∀ t,
    (B.orientation.prod (Orientation.icc 0 1)).PreservesAt o q (x, t)) ∧
  ∃ (n : ℕ) (L : Knot.Link (𝓡 3) M n) (π : M → ℂ), Manifold3.IsSupportingOpenBook o α L π ∧
    (∀ x t, q (x, t) ∈ ⋃ i, range (L i) ↔ x ∈ (𝓡∂ 2).boundary B.Page) ∧
    ∀ x ∈ (𝓡∂ 2).interior B.Page, ∀ t, π (q (x, t)) = Circle.exp (2 * Real.pi * t)

/-- The sets `a i` are a *basis of arcs* of the page, the sets `b i` are small pushes of them and
`R i` is the thin region between `a i` and `b i`.  The arcs cut the page into a disc.  Each of them
is the middle line of an oriented rectangle `N` embedded in the page, with two sides on the boundary
and disjoint from the rectangles of the other arcs, and `b i` is the graph of a function `f` in this
rectangle.  The ends of `b i` are moved from those of `a i` in the direction of the boundary, and
the two arcs meet once, transversally and with sign `+1`. -/
def IsBasis {d : ℕ} (a b R : Fin d → Set B.Page) : Prop :=
  Nonempty (↥((𝓡∂ 2).interior B.Page \ ⋃ i, a i) ≃ₜ Metric.ball (0 : ℂ) 1) ∧
  ∃ (N : Fin d → unitInterval × unitInterval → B.Page) (f : Fin d → ℝ → ℝ),
    (Pairwise fun i j => Disjoint (range (N i)) (range (N j))) ∧
    ∀ i, ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ (N i) ∧ Function.Injective (N i) ∧
      ((Orientation.icc 0 1).prod (Orientation.icc 0 1)).Preserves B.orientation (N i) ∧
      (∀ p, N i p ∈ (𝓡∂ 2).boundary B.Page ↔ p.1 = 0 ∨ p.1 = 1) ∧
      ContDiff ℝ ∞ (f i) ∧ MapsTo (f i) (Icc 0 1) (Ioo 0 1) ∧ f i 0 < 1 / 2 ∧ 1 / 2 < f i 1 ∧
      (∃ s ∈ Icc (0 : ℝ) 1, 0 < deriv (f i) s ∧ ∀ t ∈ Icc (0 : ℝ) 1, f i t = 1 / 2 ↔ t = s) ∧
      a i = N i '' {p | (p.2 : ℝ) = 1 / 2} ∧ b i = N i '' {p | (p.2 : ℝ) = f i p.1} ∧
      R i = N i '' {p | (p.2 : ℝ) ∈ uIcc (1 / 2) (f i p.1)}

variable [T2Space M]

/-- The diagram `D` of `-M` with its generator `x` is one that Honda, Kazez and Matić attach to the
open book `(S, h)` and a basis of arcs.  The bodies are the halves `S × [0, 1/2]` and
`S × [1/2, 1]`, the upper circle `i` is the boundary of the disc `a i × [0, 1/2]`, the lower circle
`i` is that of `b i × [1/2, 1]`, the basepoint is on `S × {1/2}` off the thin regions between the
arcs, and `x` consists of the crossings of the arcs on `S × {1/2}`. -/
def IsDiagram (o : Manifold.Orientation (𝓡 3) M)
    (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (D : AnalyticDiagram (-o))
    (x : D.Generator) : Prop :=
  ∃ (q : B.Page × unitInterval → M) (a b R : Fin (D.genus + 1 - 1) → Set B.Page)
    (p : Fin (D.genus + 1 - 1) → D.Surface),
    B.Supports o α q ∧ B.IsBasis a b R ∧
    D.upperBody = q '' {y | (y.2 : ℝ) ≤ 1 / 2} ∧ D.lowerBody = q '' {y | 1 / 2 ≤ (y.2 : ℝ)} ∧
    (∀ i, range (D.inclusion ∘ D.upper i) = q '' {y | y.1 ∈ a i ∧ (y.2 = 0 ∨ (y.2 : ℝ) = 1 / 2)}) ∧
    (∀ i, range (D.inclusion ∘ D.lower i) = q '' {y | y.1 ∈ b i ∧ ((y.2 : ℝ) = 1 / 2 ∨ y.2 = 1)}) ∧
    D.inclusion D.basepoint ∈
      q '' {y | y.1 ∈ (𝓡∂ 2).interior B.Page \ ⋃ i, R i ∧ (y.2 : ℝ) = 1 / 2} ∧
    (∀ i, D.inclusion (p i) ∈ q '' {y | y.1 ∈ a i ∩ b i ∧ (y.2 : ℝ) = 1 / 2}) ∧
    SymmetricProductSpace.mk p = x.1

open scoped Classical in
/-- The element `c` of `ĤF(-Y, w)` is a *contact element of Honda, Kazez and Matić* for the
structure of `α` on `Y`: the class of the generator of a diagram that they attach to some abstract
open book supporting the structure and some basis of arcs, in the summand of the `Spin^c` structure
of the generator. -/
def IsContactElement (X : BasedThreeManifold)
    (α : (x : X.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (c : ⨁ s, FloerLimit (reversedBased X.orientation X.basepoint) Flavour.hat s) : Prop :=
  ∃ (B : AbstractOpenBook) (s : _)
    (n : FloerVertex (reversedBased X.orientation X.basepoint) Flavour.hat s)
    (x : ↥(n.diagram.spinGenerators s)) (h : n.floerGroup),
    B.IsDiagram X.orientation α n.diagram x.1 ∧
    IsGeneratorClass (R := ZMod 2) (G := ↥(n.diagram.spinGenerators s))
      (c := fun u v => levelCount SymmetricProductSpace.mk (range ∘ n.diagram.lower)
        (range ∘ n.diagram.upper) n.diagram.basepoint n.path u.1.1 v.1.1) x h ∧
    c = DirectSum.of _ s (FloerLimit.of n h)

end AbstractOpenBook

end StatementNotions

end
