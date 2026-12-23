import Canon.Skein.Spider.CutPath
import Canon.Skein.Spider.TemperleyLieb
import Canon.Skein.Spider.Weight
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Set.Card
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Topology.OpenPartialHomeomorph.Defs
import Mathlib.Topology.UnitInterval

open Set Metric
open scoped Topology

namespace Kuperberg

/-- The ground field `ℂ(q, q^{1/2}, q^{1/3}, …)`, the fraction field of `ℂ[q^ℚ]`.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §4, p. 11.
Catalogue: qt-not-ground-field-for-the-rank-2-combinatorial-spiders. -/
abbrev RankTwoField : Type := FractionRing (AddMonoidAlgebra ℂ ℚ)

/-- The power `q^r` (`r ∈ ℚ`) of the indeterminate in the ground field.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §4, p. 11.
Catalogue: qt-not-ground-field-for-the-rank-2-combinatorial-spiders. -/
noncomputable def fracQPow (r : ℚ) : RankTwoField :=
  algebraMap (AddMonoidAlgebra ℂ ℚ) _ (AddMonoidAlgebra.single r 1)

/-- A2 sign strings, words in `+ = 1` (`V(λ₁)`), `- = -1` (`V(λ₂)`); a `def` hiding Mathlib's star
only where the expected type is `A2Strand`: under `FreeMonoid.toList (α := ℤˣ) (star x)` the
reversal-only star of `FreeMonoid ℤˣ` is elaborated, so a use ascribes `(star x : A2Strand)`.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §4, p. 11.
Catalogue: qt-def-a2-spider-strand-set-and-duality. -/
def A2Strand : Type := FreeMonoid ℤˣ

/-- Sign strings multiply by concatenation.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §4, p. 11.
Catalogue: qt-def-a2-spider-strand-set-and-duality. -/
instance : Monoid A2Strand := inferInstanceAs (Monoid (FreeMonoid ℤˣ))

/-- The A2 duality: reverse the string and flip every sign, `(+--++)* = --++-`.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §4, p. 11.
Catalogue: qt-def-a2-spider-strand-set-and-duality. -/
instance : StarMul A2Strand where
  star s := FreeMonoid.ofList (((FreeMonoid.toList (α := ℤˣ) s).map (-·)).reverse)
  star_involutive s := by
    change FreeMonoid.ofList _ = s
    simp only [FreeMonoid.toList_ofList, List.map_reverse, List.map_map, neg_involutive,
      Function.Involutive.comp_self, List.map_id_fun, id_eq, List.reverse_reverse]
    rfl
  star_mul a b := congrArg FreeMonoid.ofList (by
    change (List.map _ (FreeMonoid.toList (α := ℤˣ) a ++ FreeMonoid.toList (α := ℤˣ) b)).reverse = _
    rw [List.map_append, List.reverse_append]; rfl)

/-- The sign string with letters `l`.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §4, p. 11.
Catalogue: qt-def-a2-spider-strand-set-and-duality. -/
def a2Word (l : List ℤˣ) : A2Strand := FreeMonoid.ofList l

/-- The B2, G2 strand symbols `1`, `2` (the two fundamental representations, both self-dual).
See more: Kuperberg, Spiders for rank 2 Lie algebras, §4, p. 11.
Catalogue: qt-def-b2-g2-spider-strand-set-and-duality. -/
inductive B2G2Label /-- `V(λ₁)`. -/ | one /-- `V(λ₂)`. -/ | two
  deriving DecidableEq

/-- B2, G2 strand strings: Mathlib's free monoid on `1`, `2`, whose `star` is string reversal.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §4, p. 11.
Catalogue: qt-def-b2-g2-spider-strand-set-and-duality. -/
abbrev B2G2Strand : Type := FreeMonoid B2G2Label

/-- `G` has the local model `(H, Γ)` at `x`: a chart `e`, `e x = 0`, carrying disc, `G` to `H`, `Γ`.
See more: Kuperberg, Spiders for rank 2 Lie algebras, p. 12, prose.
Catalogue: qt-def-trivalent-graph-properly-embedded-in-a-disk. -/
def HasDiskModel (G H Γ : Set ℂ) (x : ℂ) : Prop :=
  ∃ e : OpenPartialHomeomorph ℂ ℂ, x ∈ e.source ∧ e x = 0 ∧
    e '' (closedBall 0 1 ∩ e.source) = H ∩ e.target ∧ e '' (G ∩ e.source) = Γ ∩ e.target

/-- The trivalent vertex model: three arcs from `0`, the real line and the upper imaginary ray.
See more: Kuperberg, Spiders for rank 2 Lie algebras, p. 12, prose.
Catalogue: qt-def-trivalent-graph-properly-embedded-in-a-disk. -/
def diskTripod : Set ℂ := {z | z.im = 0} ∪ {z | z.re = 0 ∧ 0 ≤ z.im}

/-- A trivalent graph properly embedded in the disc: near each point no graph (inside or on the
rim), an interior strand or trivalent vertex, or an edge ending on the rim.
See more: Kuperberg, Spiders for rank 2 Lie algebras, p. 12, prose.
Catalogue: qt-def-trivalent-graph-properly-embedded-in-a-disk. -/
def IsTrivalentDiskGraph (G : Set ℂ) : Prop :=
  G ⊆ closedBall 0 1 ∧ ∀ x ∈ closedBall (0 : ℂ) 1, (∃ U ∈ 𝓝 x, G ∩ U = ∅) ∨
    (‖x‖ < 1 ∧ ∃ Γ ∈ ({{z | z.im = 0}, diskTripod} : Set (Set ℂ)), HasDiskModel G univ Γ x) ∨
    (‖x‖ = 1 ∧ HasDiskModel G {z | 0 ≤ z.im} {z | z.re = 0 ∧ 0 ≤ z.im} x)

/-- The edges of `G` (closed loops included): the components of `G` minus its trivalent vertices.
See more: Kuperberg, Spiders for rank 2 Lie algebras, p. 12, prose.
Catalogue: qt-def-bipartite-trivalent-graph-in-a-disk. -/
def diskEdges (G : Set ℂ) : Set (Set ℂ) :=
  let V := {x | ‖x‖ < 1 ∧ HasDiskModel G univ diskTripod x}
  {C | ∃ x ∈ G \ V, C = connectedComponentIn (G \ V) x}

/-- Bipartite with boundary `s`: rim points `e^{2πik/n}` labelled `sₖ`, each edge oriented from its
`+1` to its `-1` end (ends: limit vertices, rim points) for a charge `χ`, `-sₖ` at rim point `k`:
a rim point labelled `+` is the head of its edge, one labelled `-` is the tail (p. 12;
so drawn in the figures of pp. 12–13). The orientation is
not data of the predicate: the body asks only for a `χ` with opposite values at the two ends of
each edge, and does not record which end is the head.
See more: Kuperberg, Spiders for rank 2 Lie algebras, p. 12, prose.
Catalogue: qt-def-bipartite-trivalent-graph-in-a-disk. -/
noncomputable def IsA2BipartiteWeb (s : A2Strand) (G : Set ℂ) : Prop :=
  let l := FreeMonoid.toList (α := ℤˣ) s
  let P : Fin l.length → ℂ := fun k => Complex.exp (2 * Real.pi * Complex.I * k / l.length)
  IsTrivalentDiskGraph G ∧ G ∩ sphere 0 1 = range P ∧ ∃ χ : ℂ → SignType,
    (∀ k, χ (P k) = -SignType.sign (l[k] : ℤ)) ∧ ∀ C ∈ diskEdges G,
      let E := closure C \ C ∪ C ∩ sphere 0 1; ∀ p ∈ E, ∃ r ∈ E, χ p * χ r = -1

/-- Non-elliptic: each internal face (component of the open disc minus `G` whose closure misses the
rim) has at least six sides (edges on its frontier).
See more: Kuperberg, Spiders for rank 2 Lie algebras, p. 12, prose.
Catalogue: qt-def-non-elliptic-bipartite-trivalent-graph. -/
def IsA2NonEllipticWeb (s : A2Strand) (G : Set ℂ) : Prop :=
  IsA2BipartiteWeb s G ∧ ∀ x ∈ ball (0 : ℂ) 1 \ G,
    Disjoint (closure (connectedComponentIn (ball 0 1 \ G) x)) (sphere 0 1) →
      6 ≤ {C ∈ diskEdges G | C ⊆ frontier (connectedComponentIn (ball 0 1 \ G) x)}.ncard

/-- Isotopy rel boundary: `G' = H₁(G)`, `Hₜ` continuous bijections of the disc fixing the rim,
`H₀ = id`.
See more: Kuperberg, Spiders for rank 2 Lie algebras, p. 12, prose.
Catalogue: qt-def-a2-basis-web-set. -/
def IsIsotopicRelBoundary (G G' : Set ℂ) : Prop :=
  ∃ H : C(unitInterval × closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1),
    (∀ t, Function.Bijective fun x => H (t, x)) ∧ (∀ x, H (0, x) = x) ∧
    (∀ t (x : closedBall (0 : ℂ) 1), ‖(x : ℂ)‖ = 1 → H (t, x) = x) ∧
    G' = (fun x => (H (1, x) : ℂ)) '' {x : closedBall (0 : ℂ) 1 | (x : ℂ) ∈ G}

/-- The basis web set `B(s)`: non-elliptic webs with boundary `s` up to isotopy rel boundary.
See more: Kuperberg, Spiders for rank 2 Lie algebras, p. 12, prose.
Catalogue: qt-def-a2-basis-web-set. -/
def A2BasisWeb (s : A2Strand) : Type :=
  Quot fun G G' : {G // IsA2NonEllipticWeb s G} => IsIsotopicRelBoundary G G'

/-- The A2 web space `W(s)`: formal `R`-linear combinations of basis webs (`R` the ground field).
See more: Kuperberg, Spiders for rank 2 Lie algebras, p. 12, prose.
Catalogue: qt-def-a2-web-space. -/
abbrev A2DiskWebSpace (R : Type*) [Semiring R] (s : A2Strand) : Type _ := A2BasisWeb s →₀ R

variable {R : Type*} [CommRing R]

/-- The A2 generators: the vertices `+++` and `---`.
See more: Kuperberg, Spiders for rank 2 Lie algebras, p. 13, prose.
Catalogue: qt-con-a2-spider-by-generators-and-relations. -/
abbrev A2Vertex : A2Strand → Type :=
  fun s => PLift (s = a2Word [1, 1, 1] ∨ s = a2Word [-1, -1, -1])

/-- The webs of (2) on vertices `p` (`+++`), `m` (`---`): the bigon (legs `+-`) and the square
(legs `+-+-`, vertices `p m p m` around the face).
See more: Kuperberg, Spiders for rank 2 Lie algebras, equations (2), p. 12-13.
Catalogue: qt-def-a2-elliptic-face-reduction-rules. -/
def a2Webs (D : LinearSpiderData A2Strand R) (p : D.W (a2Word [1, 1, 1]))
    (m : D.W (a2Word [-1, -1, -1])) : D.W (a2Word [1, -1]) × D.W (a2Word [1, -1, 1, -1]) :=
  let j := D.join (a2Word [1, 1, 1]) (a2Word [-1, -1, -1]) p m
  let h : D.W (a2Word [1, 1, -1, -1]) :=
    D.toSpiderData.midStitch (a2Word [1, 1]) (a2Word [1]) (a2Word [-1, -1]) j
  (D.toSpiderData.midStitch (a2Word [1]) (a2Word [1, 1]) (a2Word [-1]) j,
    D.toSpiderData.midStitch (a2Word [1, -1]) (a2Word [-1]) (a2Word [1, -1])
      (D.toSpiderData.midStitch (a2Word [1, -1, -1]) (a2Word [1]) (a2Word [1, 1, -1])
        (D.join (a2Word [1, -1, -1, 1]) (a2Word [-1, 1, 1, -1])
          (D.rotate (a2Word [1]) (a2Word [1, -1, -1]) h)
          (D.rotate (a2Word [1, 1, -1]) (a2Word [-1]) h))))

variable (R) in
/-- The elliptic face rules (2) as relators, `t = q^{1/2}`: a loop (either orientation) is
`[3] = q + 1 + q⁻¹`, a bigon `-[2] = -(q^{1/2} + q^{-1/2})` times an arc, a square the sum of its
two resolutions by arcs; each vertex equals its rotation by one leg (vertices are unmarked).
See more: Kuperberg, Spiders for rank 2 Lie algebras, equations (2), p. 12-13.
Catalogue: qt-def-a2-elliptic-face-reduction-rules. -/
noncomputable def a2EllipticRelators (t : Rˣ) : ∀ s, Set ((LinearSpiderData.free R A2Vertex).W s) :=
  let F := LinearSpiderData.free R A2Vertex
  let p : F.W (a2Word [1, 1, 1]) := LinearSpiderData.generator R ⟨.inl rfl⟩
  let m : F.W (a2Word [-1, -1, -1]) := LinearSpiderData.generator R ⟨.inr rfl⟩
  let e : F.W 1 := F.bare 1
  let b : F.W (a2Word [1, -1]) := F.bare (a2Word [1])
  let a₀ : F.W (a2Word [1, -1, 1, -1]) := F.join (a2Word [1, -1]) (a2Word [1, -1]) b b
  let a₁ : F.W (a2Word [1, -1, 1, -1]) := F.rotate (a2Word [-1]) (a2Word [1, -1, 1])
    (F.join (a2Word [-1, 1]) (a2Word [-1, 1]) (F.bare (a2Word [-1])) (F.bare (a2Word [-1])))
  fun s => {x | (⟨s, x⟩ : (s : A2Strand) × F.W s) ∈ ({
    ⟨1, F.stitch (a2Word [1]) 1 (F.bare (a2Word [1])) - ((t : R) ^ 2 + 1 + ↑t⁻¹ ^ 2) • e⟩,
    ⟨1, F.stitch (a2Word [-1]) 1 (F.bare (a2Word [-1])) - ((t : R) ^ 2 + 1 + ↑t⁻¹ ^ 2) • e⟩,
    ⟨_, (a2Webs F p m).1 + ((t : R) + ↑t⁻¹) • b⟩, ⟨_, (a2Webs F p m).2 - a₀ - a₁⟩,
    ⟨a2Word [1, 1, 1],
      (show F.W (a2Word [1, 1, 1]) from F.rotate (a2Word [1]) (a2Word [1, 1]) p) - p⟩,
    ⟨a2Word [-1, -1, -1],
      (show F.W (a2Word [-1, -1, -1]) from F.rotate (a2Word [-1]) (a2Word [-1, -1]) m) - m⟩}
      : Set _)}

variable (R) in
/-- The A2 spider: the `+++`, `---` vertices modulo the relations (2); its rotation, join and stitch
(`σ_{a,b}` on `W(aa*b)`: only opposite signs are stitched) are those of a `LinearSpiderData`.
See more: Kuperberg, Spiders for rank 2 Lie algebras, p. 13, prose.
Catalogue: qt-con-a2-spider-by-generators-and-relations. -/
noncomputable def a2Spider (t : Rˣ) :=
  LinearSpiderData.presented R A2Vertex (a2EllipticRelators R t)

open B2G2Label FreeMonoid

/-- The B2 generator: the vertex with legs `1 1 2`.
See more: Kuperberg, Spiders for rank 2 Lie algebras, equations (3), p. 13-14.
Catalogue: qt-con-b2-spider-by-generators-and-relations. -/
abbrev B2Vertex : B2G2Strand → Type := fun s => PLift (s = ofList [one, one, two])

/-- The webs of (3) on a vertex `v`: the bigon (legs `22`) and the triangle (legs `222`) of single
edges, the H-web with a double middle edge (legs `1111`).
See more: Kuperberg, Spiders for rank 2 Lie algebras, equations (3), p. 13-14.
Catalogue: qt-con-b2-spider-by-generators-and-relations. -/
def b2Webs (D : LinearSpiderData B2G2Strand R) (v : D.W (ofList [one, one, two])) :
    D.W (ofList [two, two]) × D.W (ofList [two, two, two]) × D.W (ofList [one, one, one, one]) :=
  let v' : D.W (ofList [two, one, one]) := D.rotate (ofList [one, one]) (of two) v
  let u : D.W (ofList [one, one, two, two]) := D.rotate (of two) (ofList [one, one, two])
    (D.toSpiderData.midStitch (ofList [two, one]) (of one) (ofList [one, two])
      (D.join (ofList [two, one, one]) (ofList [one, one, two]) v' v))
  (D.toSpiderData.midStitch (of two) (ofList [one, one]) (of two)
      (D.join (ofList [two, one, one]) (ofList [one, one, two]) v' v),
    D.toSpiderData.midStitch (of two) (ofList [one, one]) (ofList [two, two])
      (D.join (ofList [two, one, one]) (ofList [one, one, two, two]) v' u),
    D.toSpiderData.midStitch (ofList [one, one]) (of two) (ofList [one, one])
      (D.join (ofList [one, one, two]) (ofList [two, one, one]) v v'))

variable (R) in
/-- The B2 relations (3): loops `-(q² + q + q⁻¹ + q⁻²)` (`1`), `q³ + q + 1 + q⁻¹ + q⁻³` (`2`);
needle (monogon), triangle `0`; bigon `-(q + 2 + q⁻¹)` times a double strand; `H - ρH = A - ρA`
(`A` the arcs pairing the legs as the H-web `H` does).
See more: Kuperberg, Spiders for rank 2 Lie algebras, equations (3), p. 13-14.
Catalogue: qt-con-b2-spider-by-generators-and-relations. -/
noncomputable def b2Relators (q : Rˣ) : ∀ s, Set ((LinearSpiderData.free R B2Vertex).W s) :=
  let F := LinearSpiderData.free R B2Vertex
  let v : F.W (ofList [one, one, two]) := LinearSpiderData.generator R ⟨rfl⟩
  let w := b2Webs F v
  let e : F.W 1 := F.bare 1
  let d : F.W (ofList [two, two]) := F.bare (of two)
  let h' : F.W (ofList [one, one, one, one]) := F.rotate (of one) (ofList [one, one, one]) w.2.2
  let a₀ : F.W (ofList [one, one, one, one]) :=
    F.join (ofList [one, one]) (ofList [one, one]) (F.bare (of one)) (F.bare (of one))
  let a₁ : F.W (ofList [one, one, one, one]) := F.bare (ofList [one, one])
  fun s => {x | (⟨s, x⟩ : (s : B2G2Strand) × F.W s) ∈ ({
    ⟨1, F.stitch (of one) 1 (F.bare (of one)) + ((q : R) ^ 2 + q + ↑q⁻¹ + ↑q⁻¹ ^ 2) • e⟩,
    ⟨1, F.stitch (of two) 1 (F.bare (of two)) - ((q : R) ^ 3 + q + 1 + ↑q⁻¹ + ↑q⁻¹ ^ 3) • e⟩,
    ⟨_, F.stitch (of one) (of two) v⟩, ⟨_, w.2.1⟩, ⟨_, w.1 + ((q : R) + 2 + ↑q⁻¹) • d⟩,
    ⟨_, w.2.2 - h' - a₀ + a₁⟩} : Set _)}

variable (R) in
/-- The B2 spider: generated by the `1 1 2` vertex subject to the relations (3).
See more: Kuperberg, Spiders for rank 2 Lie algebras, equations (3), p. 13-14.
Catalogue: qt-con-b2-spider-by-generators-and-relations. -/
noncomputable def b2Spider (q : Rˣ) := LinearSpiderData.presented R B2Vertex (b2Relators R q)

end Kuperberg
