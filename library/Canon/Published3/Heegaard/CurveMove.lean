import Canon.CombinatorialMap.Basic

/-!
# Finger moves and handleslides of Heegaard diagrams with disc regions

The lower circles `α` and the upper circles `β` of a Heegaard diagram cut the surface into regions.
When all regions are discs, the diagram is a cell decomposition of the surface: its vertices are the
crossings, its edges the arcs between neighbouring crossings, and its faces the regions. Here it is
given by a combinatorial map `M` with the set `β` of the edges on upper circles and the set `W` of
the faces that hold a basepoint. A dart `d` of `M` is an arc with a direction, away from the
crossing at which it starts; the region `M.face d` is on its left.

The algorithm of Sarkar and Wang changes such a diagram by pushing a finger of an upper circle
through a row of regions and by sliding one upper circle over another.

## Main definitions

* `Published3.Heegaard.IsFingerMove`: a finger move of an arc of an upper circle across a sequence
  of arcs of lower circles.
* `Published3.Heegaard.IsHandleslide`: a handleslide of an upper circle over another one, with a
  band in one region.
-/

namespace Published3.Heegaard

variable {D V E F D' V' E' F' : Type*} [Finite D] [Finite D']

/-- The cell decomposition `M` is made by two families of circles, `β` being the set of the edges on
the circles of the second family: four darts leave each vertex, and in turn they lie on a circle of
the one and of the other family. -/
def IsCurveDiagram (M : CombinatorialMapB D V E F) (β : Set E) : Prop :=
  ∀ d, M.rot (M.rot d) ≠ d ∧ M.rot (M.rot (M.rot (M.rot d))) = d ∧
    (M.edge (M.rot d) ∈ β ↔ M.edge d ∉ β)

/-- What a move keeps of the diagram `(M, β)` in the diagram `(M', β')`: each dart `d` of `M` is the
dart `ι d` of `M'`, and the order of the darts around a crossing and the families of the circles are
the same. So `M` is made by two families of circles, since `M'` is. -/
def IsKeptBy (M : CombinatorialMapB D V E F) (β : Set E) (M' : CombinatorialMapB D' V' E' F')
    (β' : Set E') (ι : D → D') : Prop :=
  IsCurveDiagram M' β' ∧ (∀ d, M'.rot (ι d) = ι (M.rot d)) ∧
    ∀ d, M'.edge (ι d) ∈ β' ↔ M.edge d ∈ β

/-- The diagram `(M', β', W')` arises from `(M, β, W)` by the *finger move* that pushes the arc of
the dart `t`, on an upper circle, across the arcs of the darts `a 0, …, a n`, on lower circles.

The finger leaves its arc to the left, into the region `M.face t`; it leaves this region across the
arc of `a 0`, enters the region beyond, leaves that one across the arc of `a 1`, and so on, and ends
in the region beyond the arc of `a n`. It runs through different regions and crosses different arcs,
and no basepoint is inside the finger.

The upper circle now goes out along the left side of the finger and comes back along its right side.
So it crosses the arc of each `a i` twice, at two new crossings: one on the way out, where `x i` is
the dart that leads along the crossed arc to the right, into the finger, and one on the way back,
where `y i` is the dart that leads on to the right, out of the finger. All other arcs are kept.

See more: sarkar-wang-algorithm-heegaard-floer p.11 ; sarkar-wang-algorithm-heegaard-floer p.15
Convention: the diagrams have only disc regions and are given by their cell decompositions, ι being the inclusion of the old darts; the finger runs through each region at most once, as it does in the algorithm. -/
structure IsFingerMove (M : CombinatorialMapB D V E F) (β : Set E) (W : Set F)
    (M' : CombinatorialMapB D' V' E' F') (β' : Set E') (W' : Set F') (ι : D → D') {n : ℕ}
    (t : D) (a : Fin (n + 1) → D) (x y : Fin (n + 1) → D') : Prop where
  /-- The old crossings and the two families of circles are kept. -/
  isKeptBy : IsKeptBy M β M' β' ι
  /-- The arc pushed lies on an upper circle, and the arcs crossed lie on lower circles. -/
  edge_mem : M.edge t ∈ β ∧ ∀ i, M.edge (a i) ∉ β
  /-- The finger begins in the region on the left of the pushed arc. -/
  face_zero : M.face (a 0) = M.face t
  /-- Beyond each arc crossed lies the region that has the next one on its boundary. -/
  face_succ : ∀ i : Fin n, M.face (a i.succ) = M.face (M.flip (a i.castSucc))
  /-- The finger runs through different regions. -/
  face_injective : Function.Injective fun i => M.face (a i)
  /-- The darts of the new diagram are the old ones and the four at each of the new crossings; so no
  arc is crossed twice. -/
  bijective : Function.Bijective (Sum.elim ι
    fun p : (Fin (n + 1) ⊕ Fin (n + 1)) × Fin 4 => M'.rot^[p.2] (Sum.elim x y p.1))
  /-- Arcs that are neither pushed nor crossed are kept. -/
  flip_apply : ∀ d, M.edge d ≠ M.edge t → (∀ i, M.edge d ≠ M.edge (a i)) →
    M'.flip (ι d) = ι (M.flip d)
  /-- Each arc crossed is cut into three pieces, the middle one inside the finger. -/
  flip_crossed : ∀ i, M'.flip (ι (a i)) = y i ∧ M'.flip (M'.rot (M'.rot (y i))) = x i ∧
    M'.flip (M'.rot (M'.rot (x i))) = ι (M.flip (a i))
  /-- The pushed arc starts along the left side of the finger and ends along its right side. -/
  flip_pushed : M'.flip (ι t) = M'.rot⁻¹ (x 0) ∧ M'.flip (ι (M.flip t)) = M'.rot⁻¹ (y 0)
  /-- Both sides of the finger run on from one crossed arc to the next one. -/
  flip_side : ∀ i : Fin n, M'.flip (M'.rot (x i.castSucc)) = M'.rot⁻¹ (x i.succ) ∧
    M'.flip (M'.rot (y i.castSucc)) = M'.rot⁻¹ (y i.succ)
  /-- Beyond the last crossed arc the two sides are joined by the tip of the finger. -/
  flip_tip : M'.flip (M'.rot (x (Fin.last n))) = M'.rot (y (Fin.last n))
  /-- Each basepoint stays in its region, in a part outside the finger. -/
  basepoint : ∃ w : W ≃ W', ∀ f : W, ∃ d, M.face d = f ∧ M'.face (ι d) = w f

/-- The next dart on the same circle and in the same direction: run along the arc of the dart and
go straight on at the crossing. -/
def straightOn (M : CombinatorialMapB D V E F) : Equiv.Perm D :=
  M.rot * M.rot * M.flip

/-- The darts on the circle of the dart `u`, in the direction of `u`. -/
abbrev CircleDart (M : CombinatorialMapB D V E F) (u : D) : Type _ :=
  {c // (straightOn M).SameCycle u c}

/-- The diagram `(M', β', W')` arises from `(M, β, W)` by the *handleslide* of the algorithm of
Sarkar and Wang that slides the upper circle of the dart `t` over the upper circle of the dart `u`.

The two circles are different, and the arcs of `t` and `u` have the same region on their left, so
that a band through this region joins them. The circle of `t` is replaced by its band sum with a
parallel copy of the circle of `u`, on the left of that circle. The old circle, the new one and the
circle of `u` bound a pair of pants, in which there is no basepoint.

The darts `c` on the circle of `u`, in the direction of `u`, each start at a crossing of this
circle. The lower circle leaves this crossing to the left along the dart `M.rot c`; there it crosses
the copy, at a new crossing from which `z c` is the dart along the copy in the direction of `c`. The
copy is cut open along `u`, and so is the arc of `t`, and their ends are joined along the band.

See more: sarkar-wang-algorithm-heegaard-floer p.13 ; sarkar-wang-algorithm-heegaard-floer p.14 ; sarkar-wang-algorithm-heegaard-floer p.16
Convention: the diagrams have only disc regions and are given by their cell decompositions, ι being the inclusion of the old darts; the band lies in one region, as in the algorithm, while the band of a general handleslide may cross lower circles. -/
structure IsHandleslide (M : CombinatorialMapB D V E F) (β : Set E) (W : Set F)
    (M' : CombinatorialMapB D' V' E' F') (β' : Set E') (W' : Set F') (ι : D → D')
    (t u : D) (z : CircleDart M u → D') : Prop where
  /-- The old crossings and the two families of circles are kept. -/
  isKeptBy : IsKeptBy M β M' β' ι
  /-- Both arcs lie on upper circles. -/
  edge_mem : M.edge t ∈ β ∧ M.edge u ∈ β
  /-- The two circles are different. -/
  not_sameCycle : ¬ (straightOn M).SameCycle u t ∧ ¬ (straightOn M).SameCycle u (M.flip t)
  /-- The band lies in a region that has both arcs on its boundary. -/
  face_eq : M.face t = M.face u
  /-- The darts of the new diagram are the old ones and the four at each of the new crossings. -/
  bijective : Function.Bijective (Sum.elim ι
    fun p : CircleDart M u × Fin 4 => M'.rot^[p.2] (z p.1))
  /-- Arcs that are neither slid nor crossed by the copy are kept. -/
  flip_apply : ∀ d, M.edge d ≠ M.edge t → (∀ c : CircleDart M u, M.edge d ≠ M.edge (M.rot c)) →
    M'.flip (ι d) = ι (M.flip d)
  /-- From the circle slid over the lower circles lead to the copy. -/
  flip_left : ∀ c : CircleDart M u, M'.flip (ι (M.rot c)) = M'.rot⁻¹ (z c)
  /-- Beyond the copy they go on to the old crossing at the other end of the arc. -/
  flip_beyond : ∀ c : CircleDart M u, (∀ c' : CircleDart M u, M.flip (M.rot c) ≠ M.rot c') →
    M'.flip (M'.rot (z c)) = ι (M.flip (M.rot c))
  /-- If the arc comes back to the circle slid over from the left, they first cross the copy again.
  -/
  flip_between : ∀ c c' : CircleDart M u, M.flip (M.rot c) = M.rot c' →
    M'.flip (M'.rot (z c)) = M'.rot (z c')
  /-- The copy runs from crossing to crossing, except along the arc of `u`. -/
  flip_copy : ∀ c c' : CircleDart M u, (c : D) ≠ u → (c' : D) = straightOn M c →
    M'.flip (z c) = M'.rot (M'.rot (z c'))
  /-- The arc of `t` leads into the copy. -/
  flip_into : ∀ c : CircleDart M u, (c : D) = straightOn M u →
    M'.flip (ι t) = M'.rot (M'.rot (z c))
  /-- After its last crossing the copy leads back to the end of the arc of `t`. -/
  flip_back : ∀ c : CircleDart M u, (c : D) = u → M'.flip (z c) = ι (M.flip t)
  /-- Each basepoint stays in its region, in a part outside the pair of pants: on the left of an old
  upper arc or of the copy. -/
  basepoint : ∃ w : W ≃ W', ∀ f : W, (∃ c : CircleDart M u, M.face c = f ∧ M'.face (z c) = w f) ∨
    ∃ d, M.edge d ∈ β ∧ ¬ (straightOn M).SameCycle u d ∧ M.face d = f ∧ M'.face (ι d) = w f

end Published3.Heegaard
