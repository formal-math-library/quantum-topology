import Canon.Other.Proofs.Lemmas.QuantumInvariant.TuraevViro.PolygonSides

/-!
# The product decomposition of a cylinder

Over every polygon stands a prism, over every edge a rectangle and over every vertex a vertical
edge: these are the cells of a cylinder between two copies of one gluing. The prisms are flattened
by putting a rectangle next to each bottom side and the
top polygon inside last.
-/

noncomputable section

namespace Canon.TuraevViro

namespace SphereFlattening

universe t s

variable {κ : Type t} {O : Type s} {word : O → List (TangleEnd κ)}

/-- A flattening read with an equal list of free sides. -/
def reindex {L L' : List (TangleEnd κ)} (h : L = L') (N : SphereFlattening word L) :
    SphereFlattening word L' :=
  h ▸ N

/-- Reading with an equal list changes no polygon. -/
@[simp]
theorem polygons_reindex {L L' : List (TangleEnd κ)} (h : L = L') (N : SphereFlattening word L) :
    (N.reindex h).polygons = N.polygons := by
  subst h; rfl

/-- Free sides nested inside one another are glued pair by pair. -/
def closeNested : ∀ (L l r : List (TangleEnd κ)),
    SphereFlattening word (l ++ (L ++ (reverseEnds L ++ r))) → SphereFlattening word (l ++ r)
  | [], _, _, N => N
  | a :: L, l, r, N =>
    .glue l r a <| reindex (by simp) <|
      closeNested L (l ++ [a]) (a.flip :: r) (reindex (by simp [reverseEnds]) N)

/-- Closing nested sides uses no new polygon. -/
@[simp]
theorem polygons_closeNested : ∀ (L l r : List (TangleEnd κ))
    (N : SphereFlattening word (l ++ (L ++ (reverseEnds L ++ r)))),
    (closeNested L l r N).polygons = N.polygons
  | [], _, _, _ => rfl
  | a :: L, l, r, N => by
    simp [closeNested, polygons, polygons_closeNested L]

end SphereFlattening

variable (G : PolygonGluing)

/-- An edge of the product: vertical over a vertex, at the bottom or at the top. -/
abbrev ProductEdge : Type :=
  (G.Vertex ⊕ G.Edge) ⊕ G.Edge

/-- The rectangle over an edge: along the bottom edge, up, back along the top edge, down. -/
abbrev rectangle (e : G.Edge) : List (TangleEnd (ProductEdge G)) :=
  [(.inl (.inr e), true), (.inl (.inl (G.origin (e, false))), true), (.inr e, false),
    (.inl (.inl (G.origin (e, true))), false)]

/-- The oriented rectangle in a prism next to the bottom side `d`. -/
def rectangleAt : G.Edge × Bool → (G.Face ⊕ G.Edge) ⊕ (G.Edge ⊕ G.Face)
  | (e, true) => .inr (.inl e)
  | (e, false) => .inl (.inr e)

/-- The first side of that rectangle that is taken, so that it begins along the bottom. -/
def rectangleShift : G.Edge × Bool → ℕ
  | (_, true) => 3
  | (_, false) => 0

/-- The bottom copy of a side. -/
abbrev bottomEnd (d : G.Edge × Bool) : TangleEnd (ProductEdge G) :=
  (.inl (.inr d.1), d.2)

/-- The top copy of a side. -/
abbrev topEnd (d : G.Edge × Bool) : TangleEnd (ProductEdge G) :=
  (.inr d.1, d.2)

/-- The vertical edge at the start of a side, upwards. -/
abbrev upEnd (d : G.Edge × Bool) : TangleEnd (ProductEdge G) :=
  (.inl (.inl (G.origin d)), true)

/-- The vertical edge at the end of a side, downwards. -/
abbrev downEnd (d : G.Edge × Bool) : TangleEnd (ProductEdge G) :=
  (.inl (.inl (G.origin (G.reverse d))), false)

/-- The rectangle next to a side seen from the prism. -/
theorem rotate_rectangleAt : ∀ d : G.Edge × Bool,
    (boundaryWord G G (rectangle G) (rectangleAt G d)).rotate (rectangleShift G d) =
      [(bottomEnd G d).flip, upEnd G d, topEnd G d, downEnd G d]
  | (e, true) => by
    simp [boundaryWord, rectangleAt, rectangleShift, reverseEnds, TangleEnd.flip, upEnd, topEnd,
      downEnd, List.rotate]
  | (e, false) => by
    simp [boundaryWord, rectangleAt, rectangleShift, rectangle, TangleEnd.flip, upEnd, topEnd,
      downEnd, List.rotate]

open SphereFlattening in
/-- One rectangle put next to its bottom side and glued along it. -/
def coverSide (d : G.Edge × Bool) (l r : List (TangleEnd (ProductEdge G)))
    (N : SphereFlattening (boundaryWord G G (rectangle G)) (l ++ ([bottomEnd G d] ++ r))) :
    SphereFlattening (boundaryWord G G (rectangle G))
      (l ++ ([upEnd G d, topEnd G d, downEnd G d] ++ r)) :=
  .glue l ([upEnd G d, topEnd G d, downEnd G d] ++ r) (bottomEnd G d) <|
    reindex (by rw [rotate_rectangleAt]; simp) <|
      .polygon (l ++ [bottomEnd G d]) r (reindex (by simp) N) (rectangleAt G d)
        (rectangleShift G d)

/-- Covering a side puts in one rectangle. -/
theorem polygons_coverSide (d : G.Edge × Bool) (l r : List (TangleEnd (ProductEdge G))) N :
    (coverSide G d l r N).polygons = rectangleAt G d :: N.polygons := by
  unfold coverSide
  exact (SphereFlattening.polygons_reindex _ _).trans
    (congrArg (List.cons _) (SphereFlattening.polygons_reindex _ _))

open SphereFlattening in
/-- The rectangles put next to a run of bottom sides, glued along the vertical edges where two
of them meet. -/
def coverSides : ∀ (d : G.Edge × Bool) (L : List (G.Edge × Bool)),
    (d :: L).IsChain (fun a b => G.origin (G.reverse a) = G.origin b) →
    ∀ l r : List (TangleEnd (ProductEdge G)),
      SphereFlattening (boundaryWord G G (rectangle G))
        (l ++ ((d :: L).map (bottomEnd G) ++ r)) →
      SphereFlattening (boundaryWord G G (rectangle G))
        (l ++ (upEnd G d :: (d :: L).map (topEnd G) ++
          downEnd G ((d :: L).getLast (List.cons_ne_nil d L)) :: r))
  | d, [], _, l, r, N => reindex (by simp) (coverSide G d l r (reindex (by simp) N))
  | d, d₂ :: L, h, l, r, N =>
    reindex (by simp [List.getLast_cons]) <|
      .glue (l ++ [upEnd G d, topEnd G d])
        ((d₂ :: L).map (topEnd G) ++ downEnd G ((d₂ :: L).getLast (List.cons_ne_nil d₂ L)) :: r)
        (downEnd G d) <|
        reindex (by
            have e := (List.isChain_cons_cons.1 h).1
            rw [PolygonGluing.reverse_apply] at e
            simp [TangleEnd.flip, ← e]) <|
          coverSides d₂ L (List.isChain_cons_cons.1 h).2
            (l ++ [upEnd G d, topEnd G d, downEnd G d]) r <|
            reindex (by simp) <|
              coverSide G d l ((d₂ :: L).map (bottomEnd G) ++ r) (reindex (by simp) N)

/-- The polygons used next to a run of sides. -/
theorem polygons_coverSides : ∀ (d : G.Edge × Bool) (L : List (G.Edge × Bool)) h l r N,
    (coverSides G d L h l r N).polygons = ((d :: L).map (rectangleAt G)).reverse ++ N.polygons
  | d, [], _, _, _, _ => by
    unfold coverSides
    erw [SphereFlattening.polygons_reindex, polygons_coverSide, SphereFlattening.polygons_reindex]
    rfl
  | d, d₂ :: L, _, _, _, _ => by
    unfold coverSides
    erw [SphereFlattening.polygons_reindex, SphereFlattening.polygons,
      SphereFlattening.polygons_reindex, polygons_coverSides d₂ L,
      SphereFlattening.polygons_reindex, polygons_coverSide, SphereFlattening.polygons_reindex]
    simp

open SphereFlattening in
/-- The prism over a polygon, flattened. -/
def prism (p : G.Face) : SphereFlattening (boundaryWord G G (rectangle G)) [] :=
  match hL : polygonSides G p with
  | [] => (polygonSides_ne_nil G p hL).elim
  | d :: L =>
    have hc : G.origin (G.reverse ((d :: L).getLast (List.cons_ne_nil d L))) = G.origin d := by
      simpa [hL] using origin_reverse_getLast_polygonSides G p
    .glue [] [] (upEnd G d) <| reindex (by simp) <|
      closeNested ((d :: L).map (topEnd G)) [upEnd G d] [(upEnd G d).flip] <|
        reindex (by
          rw [PolygonGluing.reverse_apply] at hc
          simp [topSides, hL, TangleEnd.flip, hc]) <|
          .polygon (upEnd G d :: (d :: L).map (topEnd G))
            [downEnd G ((d :: L).getLast (List.cons_ne_nil d L))]
            (reindex (by simp)
              (coverSides G d L (hL ▸ isChain_polygonSides G p) [] []
                (reindex (by simp [boundaryWord, bottomSides, hL])
                  (.polygon [] [] .empty (.inl (.inl p)) 0))))
            (.inr (.inr p)) 0

/-- The polygons of a prism: the top, the rectangles over the sides and the bottom. -/
theorem polygons_prism (p : G.Face) : (prism G p).polygons =
    .inr (.inr p) :: ((polygonSides G p).map (rectangleAt G)).reverse ++ [.inl (.inl p)] := by
  unfold prism
  split
  · next hL => exact absurd hL (polygonSides_ne_nil G p)
  · next d L hL =>
    erw [SphereFlattening.polygons, SphereFlattening.polygons_reindex,
      SphereFlattening.polygons_closeNested, SphereFlattening.polygons_reindex,
      SphereFlattening.polygons, SphereFlattening.polygons_reindex, polygons_coverSides,
      SphereFlattening.polygons_reindex]
    simp [SphereFlattening.polygons, hL]

/-- The polygon over which the prism with a given boundary piece stands. -/
def prismOf : (G.Face ⊕ G.Edge) ⊕ (G.Edge ⊕ G.Face) → G.Face
  | .inl (.inl p) | .inr (.inr p) => p
  | .inl (.inr e) => (G.side.symm (e, false)).1
  | .inr (.inl e) => (G.side.symm (e, true)).1

/-- A piece is in the prism over `p` exactly when it stands over `p`. -/
theorem mem_polygons_prism (p : G.Face) (x : (G.Face ⊕ G.Edge) ⊕ (G.Edge ⊕ G.Face)) :
    x ∈ (prism G p).polygons ↔ prismOf G x = p := by
  rcases x with (q | e) | (e | q) <;>
    simp [polygons_prism, prismOf, rectangleAt, Prod.exists, mem_polygonSides]

/-- No piece is twice in one prism. -/
theorem nodup_polygons_prism (p : G.Face) : (prism G p).polygons.Nodup := by
  have hinj : Function.Injective (rectangleAt G) := by
    rintro ⟨e, _ | _⟩ ⟨e', _ | _⟩ h <;> simp_all [rectangleAt]
  simp [polygons_prism, List.nodup_append, (nodup_polygonSides G p).map hinj, rectangleAt]

/-- Each oriented 2-cell of the product decomposition is in one prism, once. -/
theorem existsUnique_prism (x : (G.Face ⊕ G.Edge) ⊕ (G.Edge ⊕ G.Face)) :
    ∃! c : Σ p : G.Face, Fin (prism G p).polygons.length, (prism G c.1).polygons[c.2] = x := by
  obtain ⟨i, hi, hx⟩ := List.getElem_of_mem ((mem_polygons_prism G _ x).2 rfl)
  refine ⟨⟨prismOf G x, ⟨i, hi⟩⟩, hx, ?_⟩
  rintro ⟨q, j⟩ hj
  obtain rfl : q = prismOf G x :=
    ((mem_polygons_prism G q x).1 (hj ▸ List.getElem_mem j.2)).symm
  exact congrArg (Sigma.mk _) (Fin.ext
    ((nodup_polygons_prism G _).getElem_inj_iff.1 (hj.trans hx.symm)))

end Canon.TuraevViro
