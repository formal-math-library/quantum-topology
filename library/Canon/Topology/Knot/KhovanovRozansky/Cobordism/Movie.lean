/-
Movies of tangle cobordisms, after Khovanov and Rozansky, section 10.
-/
import Canon.Topology.Knot.KhovanovRozansky.Cobordism
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Movies of tangle cobordisms

The great circle of the ball is the unit circle of the plane `z = 0`, so the diagram of a tangle
is its projection to the first factor of `(ℝ × ℝ) × ℝ`, the third coordinate telling over from
under.  A diagram is kept as the tangle drawn by it.

## Main definitions

* `KhovanovRozansky.BallTangle.HasGenericProjection`: the tangle has a diagram.
* `KhovanovRozansky.ElementaryMove`: a step between two diagrams, namely a Reidemeister move, a
  planar isotopy or a Morse move, and `ElementaryMove.trace`, its trace in `B³ × [a, b]`.
* `KhovanovRozansky.IsLinkMoviePresentation`: a sequence of diagrams is a movie of a tangle
  cobordism.
-/

open Set Filter Topology

namespace KhovanovRozansky

variable {I : Type} [Fintype I] {p : I ↪ ℝ × ℝ} {s : I → ℤˣ} {hs : IsBalanced s}

namespace BallTangle

/-- The double points of the projection of a tangle to the plane of the great circle. -/
def doublePoints (L : BallTangle p s hs) : Set (ℝ × ℝ) :=
  {x | ∃ y y', y ≠ y' ∧ (L.emb y).1 = x ∧ (L.emb y').1 = x}

/-- The projection of the tangle is generic: it is an immersion, no three points of the tangle
lie over one point of the plane, the two branches through a double point are transverse and
there are finitely many double points. -/
def HasGenericProjection (L : BallTangle p s hs) : Prop :=
  (∀ y, ∀ w ∈ tangentConeAt ℝ (range L.emb) (L.emb y), w ≠ 0 → w.1 ≠ 0) ∧
    (∀ y y' y'', (L.emb y).1 = (L.emb y').1 → (L.emb y).1 = (L.emb y'').1 →
      y = y' ∨ y = y'' ∨ y' = y'') ∧
    (∀ y y', y ≠ y' → (L.emb y).1 = (L.emb y').1 →
      ∀ w ∈ tangentConeAt ℝ (range L.emb) (L.emb y), w ≠ 0 →
      ∀ v ∈ tangentConeAt ℝ (range L.emb) (L.emb y'), v ≠ 0 →
      w.1.1 * v.1.2 - w.1.2 * v.1.1 ≠ 0) ∧
    L.doublePoints.Finite

/-- Near the point `L'.emb y'` the map `f` carries the part of `L` in front of `y` onto the part
of `L'` in front of `y'`: the two orientations agree there. -/
def AgreeAt (f : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ) (L L' : BallTangle p s hs) (y : L.N.space)
    (y' : L'.N.space) : Prop :=
  ∀ᶠ v in 𝓝 (L'.emb y'),
    v ∈ f '' (L.emb '' L.N.forwardArc y) ↔ v ∈ L'.emb '' L'.N.forwardArc y'

/-- The map `f` carries the oriented tangle `L` onto the oriented tangle `L'`. -/
def CarriesOnto (f : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ) (L L' : BallTangle p s hs) : Prop :=
  f '' range L.emb = range L'.emb ∧ ∀ y y', f (L.emb y) = L'.emb y' → AgreeAt f L L' y y'

/-- An isotopy of tangles from `L` to `L'`: diffeomorphisms of space, continuously
differentiable in the time too, starting with the identity, keeping the boundary points fixed
and the rest of the tangle in the open ball, and ending with one that carries `L` onto `L'`. -/
def IsTangleIsotopy (L L' : BallTangle p s hs) (H : ℝ → (ℝ × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × ℝ) : Prop :=
  (ContDiff ℝ 1 (fun q : ℝ × ((ℝ × ℝ) × ℝ) => H q.1 q.2) ∧
      ContDiff ℝ 1 (fun q : ℝ × ((ℝ × ℝ) × ℝ) => (H q.1).symm q.2)) ∧
    (∀ v, H 0 v = v) ∧ (∀ t i, H t (p i, 0) = (p i, 0)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∉ range L.N.boundary,
      H t (L.emb y) ∈ _root_.interior unitBall) ∧
    CarriesOnto (H 1) L L'

/-- Over the disc `K` the tangle consists of the `m` disjoint arcs `γ k`, which lie over the rim
of `K` exactly at their two ends. -/
def HasArcsOver (L : BallTangle p s hs) (K : Set (ℝ × ℝ)) {m : ℕ}
    (γ : Fin m → unitInterval → L.N.space) : Prop :=
  (∀ k, IsEmbedding (γ k)) ∧ Pairwise (fun k l => Disjoint (range (γ k)) (range (γ l))) ∧
    (⋃ k, range (γ k)) = {y | (L.emb y).1 ∈ K} ∧
    ∀ k u, (L.emb (γ k u)).1 ∈ frontier K ↔ u = 0 ∨ u = 1

/-- The first Reidemeister move, directed: over `K` a single arc without double point in `L`
becomes a single arc with one double point in `L'`. -/
def IsCurlMove (K : Set (ℝ × ℝ)) (L L' : BallTangle p s hs) : Prop :=
  (∃ γ : Fin 1 → unitInterval → L.N.space, L.HasArcsOver K γ) ∧
    (∃ γ : Fin 1 → unitInterval → L'.N.space, L'.HasArcsOver K γ) ∧
    L.doublePoints ∩ K = ∅ ∧ ∃ x, L'.doublePoints ∩ K = {x}

/-- The second Reidemeister move, directed: over `K` two arcs without double points in `L` become
two arcs with the same ends in `L'`, neither crossing itself, that cross each other twice, the
first passing over the second at both crossings. -/
def IsTangencyMove (K : Set (ℝ × ℝ)) (L L' : BallTangle p s hs) : Prop :=
  L.doublePoints ∩ K = ∅ ∧ (L'.doublePoints ∩ K).ncard = 2 ∧
    ∃ (γ : Fin 2 → unitInterval → L.N.space) (γ' : Fin 2 → unitInterval → L'.N.space),
      L.HasArcsOver K γ ∧ L'.HasArcsOver K γ' ∧
      (∀ k, L.emb (γ k 0) = L'.emb (γ' k 0) ∧ L.emb (γ k 1) = L'.emb (γ' k 1)) ∧
      (∀ k, Function.Injective fun u => (L'.emb (γ' k u)).1) ∧
      ∀ u v, (L'.emb (γ' 0 u)).1 = (L'.emb (γ' 1 v)).1 →
        (L'.emb (γ' 1 v)).2 < (L'.emb (γ' 0 u)).2

/-- Over `K` the tangle is a triangle of three layered arcs, numbered from top to bottom: none
crosses itself, any two cross once, at three points in all, and there the arc with the smaller
number is over the other one. -/
def IsTriangleOver (L : BallTangle p s hs) (K : Set (ℝ × ℝ))
    (γ : Fin 3 → unitInterval → L.N.space) : Prop :=
  L.HasArcsOver K γ ∧ (∀ k, Function.Injective fun u => (L.emb (γ k u)).1) ∧
    (∀ k l, k ≠ l → ∃! x, x ∈ range (fun u => (L.emb (γ k u)).1) ∧
      x ∈ range (fun u => (L.emb (γ l u)).1)) ∧
    (L.doublePoints ∩ K).ncard = 3 ∧
    ∀ k l, k < l → ∀ u v, (L.emb (γ k u)).1 = (L.emb (γ l v)).1 →
      (L.emb (γ l v)).2 < (L.emb (γ k u)).2

/-- The third Reidemeister move: over `K` both tangles are layered triangles of arcs with the
same ends in the same layers, and every arc meets the other two in the opposite order. -/
def IsTriangleMove (K : Set (ℝ × ℝ)) (L L' : BallTangle p s hs) : Prop :=
  ∃ γ γ', L.IsTriangleOver K γ ∧ L'.IsTriangleOver K γ' ∧
    (∀ k, L.emb (γ k 0) = L'.emb (γ' k 0) ∧ L.emb (γ k 1) = L'.emb (γ' k 1)) ∧
    ∀ k l m, k ≠ l → k ≠ m → l ≠ m → ∀ u v u' v',
      (L.emb (γ k u)).1 ∈ range (fun x => (L.emb (γ l x)).1) →
      (L.emb (γ k v)).1 ∈ range (fun x => (L.emb (γ m x)).1) →
      (L'.emb (γ' k u')).1 ∈ range (fun x => (L'.emb (γ' l x)).1) →
      (L'.emb (γ' k v')).1 ∈ range (fun x => (L'.emb (γ' m x)).1) →
      (u < v ↔ v' < u')

/-- One Reidemeister move in the closed disc `K` of the plane: a curl or a tangency move in
either direction, or a triangle move.  Over `K` the tangles end only on the rim, so no boundary
point is inside. -/
def IsReidemeisterMove (K : Set (ℝ × ℝ)) (L L' : BallTangle p s hs) : Prop :=
  CurveDiagram.IsClosedDisc (ℝ × ℝ) K ∧
    (IsCurlMove K L L' ∨ IsCurlMove K L' L ∨ IsTangencyMove K L L' ∨ IsTangencyMove K L' L ∨
      IsTriangleMove K L L')

/-- The points over times `t ∈ [a, b]` of the tangle `L` moved by the isotopy `H`, run through
once between `a` and `b`. -/
def isotopyTrace (L : BallTangle p s hs) (H : ℝ → (ℝ × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × ℝ) (a b : ℝ) :
    Set (((ℝ × ℝ) × ℝ) × ℝ) :=
  {q | q.2 ∈ Icc a b ∧ q.1 ∈ H ((q.2 - a) / (b - a)) '' range L.emb}

/-- The elementary cobordism over `[a, b]` of a Morse move: outside the cylinder over the
interior of `K` it stands still on `L`, inside it is the standard handle of the index `h`, read
through the diffeomorphisms `Θ`. -/
def morseTrace (h : Fin 3) (K : Set (ℝ × ℝ)) (Θ : ℝ → (ℝ × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × ℝ)
    (L : BallTangle p s hs) (a b : ℝ) : Set (((ℝ × ℝ) × ℝ) × ℝ) :=
  {q | q.2 ∈ Icc a b ∧ q.1 ∈ range L.emb ∧ q.1.1 ∉ _root_.interior K} ∪
    (fun q => (Θ q.2 q.1, a + (b - a) * q.2)) '' Khovanov.standardHandle h (1 / 2) (1 / 2)

/-- One Morse move in the closed disc `K` of the plane, `h` being `0` for the creation of a
circle, `1` for a saddle and `2` for the annihilation of a circle: neither diagram has a double
point over `K`, outside they are the same oriented diagram, and `L'` is reached from `L` by one
standard handle of that index, carried by diffeomorphisms `Θ t` that take the cylinder over the
open disc of radius `2` onto the one over the interior of `K`, the trace being closed, in
the ball, and running from `L` to `L'`. -/
def IsMorseMove (h : Fin 3) (K : Set (ℝ × ℝ)) (Θ : ℝ → (ℝ × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × ℝ)
    (L L' : BallTangle p s hs) : Prop :=
  (CurveDiagram.IsClosedDisc (ℝ × ℝ) K ∧
      L.doublePoints ∩ K = ∅ ∧ L'.doublePoints ∩ K = ∅) ∧
    (ContDiff ℝ 1 (fun q : ℝ × ((ℝ × ℝ) × ℝ) => Θ q.1 q.2) ∧
      ContDiff ℝ 1 (fun q : ℝ × ((ℝ × ℝ) × ℝ) => (Θ q.1).symm q.2) ∧
      ∀ t v, (Θ t v).1 ∈ _root_.interior K ↔ v.1.1 ^ 2 + v.1.2 ^ 2 < 4) ∧
    (IsClosed (morseTrace h K Θ L 0 1) ∧ morseTrace h K Θ L 0 1 ⊆ unitBall ×ˢ Icc 0 1 ∧
      Khovanov.levelSet (morseTrace h K Θ L 0 1) 0 = range L.emb ∧
      Khovanov.levelSet (morseTrace h K Θ L 0 1) 1 = range L'.emb) ∧
    ∀ y y', L.emb y = L'.emb y' → (L.emb y).1 ∉ K → AgreeAt id L L' y y'

end BallTangle

/-- An elementary step of a movie, from the diagram of `L` to the diagram of `L'`, with what
determines its trace.  It is a Reidemeister move in a disc, with an isotopy of tangles that moves
nothing outside the cylinder over that disc; a planar isotopy, namely an isotopy of tangles that
carries vertical lines upwards onto vertical lines, so that it projects to an isotopy of the
plane fixing the boundary points, possibly the identity; or a Morse move.

See more: khovanov-rozansky-matrix-factorizations-i p.98
See more: khovanov-rozansky-matrix-factorizations-i p.100
See more: khovanov-rozansky-matrix-factorizations-i p.98
Convention: a diagram is the tangle drawn by it, with generic projection to the plane of the great circle (`BallTangle.HasGenericProjection`, required of the frames of a movie); isotopies are of class C¹, as in `TangleCobordism.IsIsotopic`; Morse moves are numbered 0 creation, 1 saddle, 2 annihilation. -/
inductive ElementaryMove (L L' : BallTangle p s hs) where
  /-- A Reidemeister move in the disc `K`, with an isotopy supported over it. -/
  | reidemeister (K : Set (ℝ × ℝ)) (H : ℝ → (ℝ × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × ℝ)
      (isotopy : BallTangle.IsTangleIsotopy L L' H)
      (support : ∀ t v, v.1 ∉ interior K → H t v = v)
      (move : BallTangle.IsReidemeisterMove K L L')
  /-- A planar isotopy. -/
  | planarIsotopy (H : ℝ → (ℝ × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × ℝ)
      (isotopy : BallTangle.IsTangleIsotopy L L' H)
      (vertical : ∀ t v v', ((H t v).1 = (H t v').1 ↔ v.1 = v'.1) ∧
        (v.1 = v'.1 → v.2 < v'.2 → (H t v).2 < (H t v').2))
  /-- A Morse move of index `h` in the disc `K`. -/
  | morse (h : Fin 3) (K : Set (ℝ × ℝ)) (Θ : ℝ → (ℝ × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × ℝ)
      (move : BallTangle.IsMorseMove h K Θ L L')

/-- The trace of a step in `B³ × [a, b]`: for a Reidemeister move and a planar isotopy the trace
of the isotopy, for a Morse move the elementary cobordism with one critical point. -/
def ElementaryMove.trace {L L' : BallTangle p s hs} :
    ElementaryMove L L' → ℝ → ℝ → Set (((ℝ × ℝ) × ℝ) × ℝ)
  | .reidemeister _ H _ _ _ => BallTangle.isotopyTrace L H
  | .planarIsotopy H _ _ => BallTangle.isotopyTrace L H
  | .morse h K Θ _ => BallTangle.morseTrace h K Θ L

/-- Two subsets of `B³ × [a, b]` are isotopic by homeomorphisms that are diffeomorphisms of
`B³ × [a, b]`, differentiable in the parameter too, and fix its boundary. -/
def IsIsotopicRelBoundary (T P : Set (((ℝ × ℝ) × ℝ) × ℝ)) (a b : ℝ) : Prop :=
  ∃ H : ℝ → ((ℝ × ℝ) × ℝ) × ℝ ≃ₜ ((ℝ × ℝ) × ℝ) × ℝ,
    ContDiffOn ℝ 1 (fun x : ℝ × (((ℝ × ℝ) × ℝ) × ℝ) => H x.1 x.2)
        (Icc (0 : ℝ) 1 ×ˢ (unitBall ×ˢ Icc a b)) ∧
      ContDiffOn ℝ 1 (fun x : ℝ × (((ℝ × ℝ) × ℝ) × ℝ) => (H x.1).symm x.2)
        (Icc (0 : ℝ) 1 ×ˢ (unitBall ×ˢ Icc a b)) ∧
      (∀ v, H 0 v = v) ∧ (∀ r v, v ∉ interior unitBall ×ˢ Ioo a b → H r v = v) ∧ H 1 '' T = P

/-- The cross-section of `S` at the time `t` is the oriented tangle `L`: the slice is that set
and is cut out transversally, the orientation of the surface being the direction of the tangle
followed by a vector that points forward in time. -/
def TangleCobordism.IsSlice {L₀ L₁ : BallTangle p s hs} (S : TangleCobordism L₀ L₁)
    (L : BallTangle p s hs) (t : ℝ) : Prop :=
  Khovanov.levelSet S.carrier t = range L.emb ∧
    ∀ (q : S.carrier) (x : L.N.space), q.1 = (L.emb x, t) →
      ∀ w ∈ posTangentConeAt (L.emb '' L.N.forwardArc x) (L.emb x), w ≠ 0 →
        ∃ v : Fin 4 → ℝ, 0 < v 3 ∧ S.orientation.toFun q = fun i j =>
          ![w.1.1, w.1.2, w.2, 0] i * v j - ![w.1.1, w.1.2, w.2, 0] j * v i

/-- The diagrams `z 0, …, z m` are a movie of the tangle cobordism `S`.  For some representative
`S'` of the isotopy class of `S` and some times `0 = time 0 < ⋯ < time m = 1` every `z i` is a
diagram of the cross-section of `S'` at `time i`, and each two consecutive ones differ by an
elementary move whose trace is, up to isotopy fixing the boundary, the part of `S'` between
their two times.

See more: khovanov-rozansky-matrix-factorizations-i p.98
See more: khovanov-rozansky-matrix-factorizations-i p.100
See more: khovanov-rozansky-matrix-factorizations-i p.98
Convention: since `S` is taken up to isotopy fixing the boundary, a movie of any representative is a movie of `S`; the time interval is `[0, 1]`, so a movie has at least one step. -/
def IsLinkMoviePresentation {L₀ L₁ : BallTangle p s hs} (S : TangleCobordism L₀ L₁) {m : ℕ}
    (z : Fin (m + 1) → BallTangle p s hs) : Prop :=
  ∃ S' : TangleCobordism L₀ L₁, S'.IsIsotopic S ∧ ∃ time : Fin (m + 1) → ℝ,
    StrictMono time ∧ time 0 = 0 ∧ time (Fin.last m) = 1 ∧
    (∀ i, (z i).HasGenericProjection ∧ S'.IsSlice (z i) (time i)) ∧
    ∀ i : Fin m, ∃ μ : ElementaryMove (z i.castSucc) (z i.succ),
      IsIsotopicRelBoundary (μ.trace (time i.castSucc) (time i.succ))
        (S'.carrier ∩ {q | q.2 ∈ Icc (time i.castSucc) (time i.succ)})
        (time i.castSucc) (time i.succ)

end KhovanovRozansky
