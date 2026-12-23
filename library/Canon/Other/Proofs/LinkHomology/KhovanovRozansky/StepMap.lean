import Canon.Other.Proofs.LinkHomology.Khovanov.Movie
import Canon.Other.Proofs.LinkHomology.KhovanovRozansky.LocalMap
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Maps on Khovanov–Rozansky homology of the steps of a movie

For each step of a movie the two diagrams differ inside a disc. The step induces in homology a
map that comes from an isomorphism inside the disc for a relabelling or a Reidemeister move, and
from the unit `ι`, the trace `ε` or the map `η` for a birth, a death or a saddle. The map of a
movie is the composite of those of its steps.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

namespace LinkMarking

variable {D : LinkDiagram} (μ : LinkMarking D)

/-- The mark of the diagram on whose edge or circle a mark lies. -/
def toMark : μ.InternalMark → Mark D
  | .inl ⟨⟨.inl y, h⟩, _⟩ => .inl ⟨y, h⟩
  | .inl ⟨⟨.inr i, _⟩, _⟩ => i.elim0
  | .inr m => .inr m.1

/-- Setting all marks on one edge or circle equal. -/
def collapse : μ.Ring →+* MarkRing D :=
  MvPolynomial.eval₂Hom
    ((algebraMap ℚ (MarkRing D)).comp (MvPolynomial.constantCoeff (σ := Fin 0) (R := ℚ)))
    fun m => MvPolynomial.X (μ.toMark m)

/-- An arc of the free circle `k`. -/
lemma exists_mem_circleArcs (h : ∀ k, 0 < μ.circleMarks k) (k : Fin D.numFreeCircles) :
    ∃ a, a ∈ μ.circleArcs k ∧ a ∈ μ.arcs := by
  have hl : (μ.circleArcs k).length = μ.circleMarks k := by
    simp [Marking.circleArcs, Marking.circlePoints]
  obtain ⟨a, ha⟩ := List.exists_mem_of_length_pos (hl ▸ h k)
  exact ⟨a, ha, List.mem_append_right _ (List.mem_flatMap.2 ⟨k, List.mem_finRange k, ha⟩)⟩

/-- The first arc among those on the free circle `k`. -/
def circleRow (h : ∀ k, 0 < μ.circleMarks k) (k : Fin D.numFreeCircles) : Fin μ.arcs.length :=
  ⟨μ.arcs.findIdx (fun a => @decide (a ∈ μ.circleArcs k) (Classical.propDecidable _)),
    List.findIdx_lt_length_of_exists (by
      obtain ⟨a, ha, ha'⟩ := μ.exists_mem_circleArcs h k
      exact ⟨a, ha', by simpa using ha⟩)⟩

/-- The rows of the diagram with one mark on each edge and circle among those of the marking. -/
def keptRow (h : ∀ k, 0 < μ.circleMarks k) : Fin (numRows D) → Fin μ.numRows :=
  Fin.append (Fin.castAdd _) fun k => Fin.natAdd _ (μ.circleRow h k)

/-- The homomorphism that excludes every mark but one on each edge and circle, onto the cube with
one mark on each: it keeps the components without the rows of the other arcs and makes the marks
on one edge or circle equal.



-/
def forget (h : ∀ k, 0 < μ.circleMarks k) : μ.Chain →ₗ[ℚ] CubeChain D where
  toFun v s S := μ.collapse (v s (S.image (μ.keptRow h)))
  map_add' v w := by funext s S; simp
  map_smul' q v := by
    funext s S
    exact map_rat_smul μ.collapse.toAddMonoidHom q _

/-- `1` in no row of the resolution without wide edges. -/
def baseChain : μ.Chain :=
  Pi.single ∅ (Pi.single ∅ 1)

/-- Putting in the row of an arc, from the left. -/
def addArc (j : Fin μ.arcs.length) : μ.Chain →ₗ[ℚ] μ.Chain :=
  μ.rowUp (Fin.natAdd _ j)

end LinkMarking

namespace DiagramMatching

variable {D D' : LinkDiagram} (L : DiagramMatching D D')

/-- The variable of a place on the boundary of what is inside the first diagram: a slot of a
crossing inside or an end of an arc inside. -/
def innerEnd :
    {y : Fin D.numCrossings × Fin 4 // L.crossings y.1 = none} ⊕
      {j : Fin L.marking.arcs.length // L.arcs j = none} × Bool → L.marking.Ring :=
  Sum.elim (fun y => L.marking.slotVariable y.1) fun j =>
    if j.2 then (L.marking.arcs.get j.1).1 else (L.marking.arcs.get j.1).2

/-- The points where the disc meets the first diagram have different marks: an outside mark is at
most one end of what is inside. -/
def HasDistinctBoundary : Prop :=
  ∀ e e' m m', m' ∈ L.marks m → L.innerEnd e = MvPolynomial.X m →
    L.innerEnd e' = MvPolynomial.X m → e = e'

/-- The two diagrams differ exactly as prescribed: the crossings of `D` outside `S` go on as `old`
says and its free circles to points allowed by `point`; the marks inside are those on the sides,
one on each; `k`, `k'` arcs lie inside; and the boundary of the disc has different marks. -/
def IsPrescribed (S : Finset (Fin D.numCrossings))
    (old : Fin D.numCrossings → Fin D'.numCrossings)
    (point : Fin D.numFreeCircles → (Fin D'.numCrossings × Fin 4) ⊕ Fin D'.numFreeCircles → Prop)
    (sides : List ((Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles))
    (sides' : List ((Fin D'.numCrossings × Fin 4) ⊕ Fin D'.numFreeCircles)) (k k' : ℕ) : Prop :=
  (∀ c c', c' ∈ L.crossings c ↔ c ∉ S ∧ old c = c') ∧
  (∀ i m m', L.marking.MarkLiesOn m (.inr i) → m' ∈ L.marks m →
    ∃ z, point i z ∧ L.marking'.MarkLiesOn m' z) ∧
  L.HasDistinctBoundary ∧ L.symm.HasDistinctBoundary ∧
  (∀ m, L.marks m = none ↔ ∃ z ∈ sides, L.marking.MarkLiesOn m z) ∧
  (∀ m', L.marks.symm m' = none ↔ ∃ z ∈ sides', L.marking'.MarkLiesOn m' z) ∧
  (∀ z ∈ sides, ∀ m l, L.marking.MarkLiesOn m z → L.marking.MarkLiesOn l z → m = l) ∧
  (∀ z ∈ sides', ∀ m l, L.marking'.MarkLiesOn m z → L.marking'.MarkLiesOn l z → m = l) ∧
  Nat.card {j // L.arcs j = none} = k ∧ Nat.card {j // L.arcs.symm j = none} = k'

/-- The two arcs inside have their heads on the edges or circles at the points `z` and `z'`. -/
def HasInnerArcsAt (z z' : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles) : Prop :=
  ∃ j j' m m', j ≠ j' ∧ L.arcs j = none ∧ L.arcs j' = none ∧
    (L.marking.arcs.get j).1 = MvPolynomial.X m ∧ L.marking.MarkLiesOn m z ∧
    (L.marking.arcs.get j').1 = MvPolynomial.X m' ∧ L.marking.MarkLiesOn m' z'

/-- The replacement is made by a Reidemeister move: its crossings and sides are inside, a first
move has one arc in place of them and a second two, and after a third the marks next to the
triangle follow the slide.




-/
def IsMove : ReidemeisterMove D D' → Prop
  | .one M => L.IsPrescribed ∅ M.old (fun i z => z = kinkPoint M.crossing M.s i) []
      ((ReidemeisterMove.one M).newSides.map .inl) 1 0
  | .two M => L.IsPrescribed ∅ M.old
      (fun i z => markedCircle z {M.crossingB} = markedCircle (M.freeCircle i) {M.crossingB}) []
      ((ReidemeisterMove.two M).newSides.map .inl) 2 0
  | .three M =>
      L.IsPrescribed {M.crossingA, M.crossingB, M.crossingC} M.samePlace
        (fun i z => z = .inr (Fin.cast M.numFreeCircles_eq i))
        ((ReidemeisterMove.three M).oldSides.map .inl)
        ((ReidemeisterMove.three M).newSides.map .inl) 0 0 ∧
      ∀ x m m' l, m' ∈ L.marks m → L.marking.slotVariable x = MvPolynomial.X m →
        L.marking'.slotVariable (slidSlot M.numCrossings_eq M.three_le M.s M.t M.u x) =
          MvPolynomial.X l → m' = l
  | .mirrorThree M =>
      let a : Fin D.numCrossings := M.crossingA
      let b : Fin D.numCrossings := M.crossingB
      let c : Fin D.numCrossings := M.crossingC
      L.IsPrescribed {a, b, c} M.samePlace (fun i z => z = .inr (Fin.cast M.numFreeCircles_eq i))
        ((ReidemeisterMove.mirrorThree M).oldSides.map .inl)
        ((ReidemeisterMove.mirrorThree M).newSides.map .inl) 0 0 ∧
      ∀ x m m' l, m' ∈ L.marks m →
        L.marking.slotVariable (D.rotateSlots (fun c => if D.isPositive c then 3 else 1) x) =
          MvPolynomial.X m →
        L.marking'.slotVariable (D'.rotateSlots (fun c => if D'.isPositive c then 3 else 1)
          (slidSlot M.numCrossings_eq M.three_le M.s M.t M.u x)) = MvPolynomial.X l → m' = l

/-- The replacement is made by the birth of the last free circle: nothing is inside before, and
after it that circle with one mark. -/
def IsBirth (E : LinkDiagram) (L : DiagramMatching E E.addCircle) : Prop :=
  L.IsPrescribed ∅ (fun c => c) (fun i z => z = .inr (i.castSucc : Fin (E.numFreeCircles + 1))) []
    [.inr (Fin.last E.numFreeCircles)] 0 1

/-- The replacement is made by a saddle: two arcs at the ends of the band become two arcs at its
sides. A free circle divided by the band gives its marks to the two circles on its sides.




-/
def IsSaddle {D : LinkDiagram} (b : D.SaddleBand) (L : DiagramMatching D (D.saddle b)) : Prop :=
  L.IsPrescribed ∅ (fun c => c)
    (fun i z => z = b.point (.inr i) ∨ (b.ends.1 = .inr i ∧ z = b.newEnds.2)) [] [] 2 2 ∧
    L.HasInnerArcsAt b.ends.1 b.ends.2 ∧ L.symm.HasInnerArcsAt b.newEnds.1 b.newEnds.2

/-- The replacement is the one that the step makes.




-/
def IsMadeBy {D D' : LinkDiagram} (L : DiagramMatching D D') (step : MovieStep D D') : Prop :=
  match step, L with
  | .relabel M, L => L.IsPrescribed ∅ M.crossing (fun i z => z = .inr (M.circle i)) [] [] 0 0
  | .move m, L => L.IsMove m
  | .unmove m, L => L.symm.IsMove m
  | .birth E, L => IsBirth E L
  | .death E, L => IsBirth E L.symm
  | .saddle _ b, L => IsSaddle b L


/-- The unit `ι` of the algebra of a circle, tensored with the identity outside the disc of a
birth: it sends `1` to the unit on the arc of the new circle.




-/
def IsUnitMap {E : LinkDiagram} (L : DiagramMatching E E.addCircle)
    (f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain) : Prop :=
  L.IsMadeBy (.birth E) ∧ L.IsOutsideLinear 1 0 f ∧
    ∃ j : Fin L.marking'.arcs.length, L.arcs.symm j = none ∧
      f L.marking.baseChain = L.marking'.addArc j L.marking'.baseChain

/-- The trace `ε` of the algebra of a circle with the chosen non-zero number `ζ`, tensored with the
identity outside the disc of a death: of the powers of the mark `x` of the circle, it sends
`x ^ (n - 1)` on its arc to `ζ` and the others to zero.




-/
def IsCounitMap (n : ℕ) (ζ : ℚ) {E : LinkDiagram} (L : DiagramMatching E.addCircle E)
    (f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain) : Prop :=
  L.IsMadeBy (.death E) ∧ L.IsOutsideLinear 1 0 f ∧ ζ ≠ 0 ∧
    ∃ (j : Fin L.marking.arcs.length) (m : L.marking.InternalMark),
      L.arcs j = none ∧ L.marks m = none ∧ ∀ k : ℕ,
        let x : L.marking.Ring := MvPolynomial.X m ^ k
        f (x • L.marking.baseChain) = 0 ∧
        f (x • L.marking.addArc j L.marking.baseChain) =
          if k + 1 = n then ζ • L.marking'.baseChain else 0

/-- Half the sum of the monomials of degree `n - 1` in three elements, zero for `n = 0`. -/
def halfTripleSum {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (u v w : R) : R :=
  (2⁻¹ : ℚ) • ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range (n - a),
    u ^ a * v ^ b * w ^ (n - 1 - a - b)

/-- The map `η` of a saddle, tensored with the identity outside its disc and taken up to sign,
with `r = 0`. The boundary marks are `x 0`, …, `x 3`: before, the arcs run from `x 3` to `x 0` and
from `x 1` to `x 2`; after, from `x 1` to `x 0` and from `x 3` to `x 2`.




-/
def IsSaddleMap (n : ℕ) {D : LinkDiagram} {b : D.SaddleBand}
    (L : DiagramMatching D (D.saddle b)) (f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain) : Prop :=
  L.IsMadeBy (.saddle D b) ∧ L.IsOutsideLinear 1 0 f ∧
    ∃ (j₁ j₂ : Fin L.marking.arcs.length) (j₁' j₂' : Fin L.marking'.arcs.length)
      (x : Fin 4 → L.marking.InternalMark) (y : Fin 4 → L.marking'.InternalMark) (a : ℚ),
      (a = 1 ∨ a = -1) ∧ L.arcs j₁ = none ∧ L.arcs j₂ = none ∧ L.arcs.symm j₁' = none ∧
      L.arcs.symm j₂' = none ∧ (∀ i, y i ∈ L.marks (x i)) ∧
      L.marking.arcs.get j₁ = (MvPolynomial.X (x 0), MvPolynomial.X (x 3)) ∧
      L.marking.arcs.get j₂ = (MvPolynomial.X (x 2), MvPolynomial.X (x 1)) ∧
      L.marking'.arcs.get j₁' = (MvPolynomial.X (y 0), MvPolynomial.X (y 1)) ∧
      L.marking'.arcs.get j₂' = (MvPolynomial.X (y 2), MvPolynomial.X (y 3)) ∧
      let e (i j k : Fin 4) : L.marking'.Ring :=
        halfTripleSum n (MvPolynomial.X (y i)) (MvPolynomial.X (y j)) (MvPolynomial.X (y k))
      let v := L.marking.baseChain
      let w := L.marking'.baseChain
      let w₁ := L.marking'.addArc j₁' w
      let w₂ := L.marking'.addArc j₂' w
      let w₁₂ := L.marking'.addArc j₂' w₁
      f v = a • ((e 0 1 2 + e 0 1 3) • w₁ - (e 0 2 3 + e 1 2 3) • w₂) ∧
      f (L.marking.addArc j₂ (L.marking.addArc j₁ v)) = a • (w₁ + w₂) ∧
      f (L.marking.addArc j₁ v) = -(a • (w + (e 0 1 2 + e 1 2 3) • w₁₂)) ∧
      f (L.marking.addArc j₂ v) = a • (w - (e 0 2 3 + e 0 1 3) • w₁₂)

end DiagramMatching

/-- A graded linear map between the bigraded homologies of two diagrams: it keeps the homological
degree and shifts the quantum degree by `degree`. It is given by its components from quantum
degree `j` to `j'`, which vanish unless `j' = j + degree`.


-/
@[ext]
structure GradedMap (n : ℕ) (D D' : LinkDiagram) where
  /-- The shift of the quantum degree. -/
  degree : ℤ
  /-- The components. -/
  component : ∀ i j j' : ℤ,
    khovanovRozanskyHomology n D i j →ₗ[ℚ] khovanovRozanskyHomology n D' i j'
  component_eq_zero : ∀ i j j', j' ≠ j + degree → component i j j' = 0

instance {n : ℕ} {D D' : LinkDiagram} : CoeFun (GradedMap n D D') (fun _ => ∀ i j j' : ℤ,
    khovanovRozanskyHomology n D i j →ₗ[ℚ] khovanovRozanskyHomology n D' i j') :=
  ⟨GradedMap.component⟩

instance {n : ℕ} {D D' : LinkDiagram} : SMul ℚ (GradedMap n D D') :=
  ⟨fun a φ => ⟨φ.degree, a • φ.component, fun i j j' h => by
    simp [φ.component_eq_zero i j j' h]⟩⟩

/-- The map `φ` has quantum degree `q` and is induced in homology by the chain map `f` of the
marked cubes: every class has a cycle over it in the marked cube of the first diagram whose image
under `f` lies over the image of the class.




-/
def DiagramMatching.Induces {D D' : LinkDiagram} (L : DiagramMatching D D') (n : ℕ) (q : ℤ)
    (f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain) (φ : GradedMap n D D') : Prop :=
  φ.degree = q ∧
  ∀ i j, ∀ w : complexCycles n D i j, ∃ v ∈ L.marking.part n (resolutionParity D) i j,
    L.marking.forget L.circleMarks_pos v = w ∧ L.marking.totalDifferential n v = 0 ∧
    L.marking.edgeDifferential n v ∈ LinearMap.range (L.marking.totalDifferential n) ∧
    ∃ h : L.marking'.forget L.circleMarks_pos' (f v) ∈ complexCycles n D' i (j + q),
      φ i j (j + q) (Submodule.Quotient.mk w) =
        Submodule.Quotient.mk (⟨_, h⟩ : complexCycles n D' i (j + q))

/-- The map of a movie step in homology: one induced by a map that is, tensored with the
identity outside the disc of the step, an isomorphism of complexes of factorizations up to
homotopy for a relabelling, a Reidemeister move or its inverse, and is the unit `ι` for a birth,
the trace `ε` for a death and `η` for a saddle, up to non-zero factors. Its quantum degree is
`1 - n` times the degree of the step.




-/
def IsStepMap (n : ℕ) {D D' : LinkDiagram} (step : MovieStep D D') (φ : GradedMap n D D') : Prop :=
  ∃ (L : DiagramMatching D D') (f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain),
    L.IsMadeBy step ∧
    (match step, L, f with
    | .relabel _, L, f | .move _, L, f | .unmove _, L, f =>
        L.IsHomotopyEquivalence n (resolutionParity D' - resolutionParity D) f
    | .birth _, L, f => ∃ a : ℚ, a ≠ 0 ∧ L.IsUnitMap (a • f)
    | .death _, L, f => ∃ ζ : ℚˣ, L.IsCounitMap n ζ f
    | .saddle _ _, L, f => ∃ a : ℚ, a ≠ 0 ∧ L.IsSaddleMap n (a • f)) ∧
    L.Induces n ((1 - (n : ℤ)) * step.degree) f φ

/-- The composite of `φ` and `ψ`, first `φ`; the degrees add.

-/
def GradedMap.comp {n : ℕ} {D D' D'' : LinkDiagram} (φ : GradedMap n D D')
    (ψ : GradedMap n D' D'') : GradedMap n D D'' where
  degree := φ.degree + ψ.degree
  component i j j'' := ψ i (j + φ.degree) j'' ∘ₗ φ i j (j + φ.degree)
  component_eq_zero i j j'' h := by
    rw [ψ.component_eq_zero i _ j'' (by omega), LinearMap.zero_comp]

/-- The identity map of the homology of a diagram.

-/
def GradedMap.id (n : ℕ) (D : LinkDiagram) : GradedMap n D D where
  degree := 0
  component _ j j' := if h : j = j' then h ▸ LinearMap.id else 0
  component_eq_zero _ j j' h := dif_neg (by omega)

/-- A map of a movie in homology: a composite, in their order, of maps of its steps. So it has
quantum degree `1 - n` times the degree of the movie.


-/
def IsMovieMap (n : ℕ) {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} : ∀ {D : LinkDiagram} {L : Link}
    {a : ℝ} {V : D.Drawing L} {D' : LinkDiagram} {L' : Link} {b : ℝ} {V' : D'.Drawing L'},
    Movie T a V b V' → GradedMap n D D' → Prop
  | _, _, _, _, _, _, _, _, .nil _, φ => φ = GradedMap.id n _
  | _, _, _, _, _, _, _, _, .cons init step _ _ _, φ =>
      ∃ ψ χ, IsMovieMap n init ψ ∧ IsStepMap n step χ ∧ φ = GradedMap.comp ψ χ

/-- The map `C(S)` of a cobordism `S` in homology, between diagrams drawn on its two ends: the map
of a movie presenting `S`, preceded and followed by the maps that identify the diagrams of the
movie's ends with these.


-/
def IsCobordismMap (n : ℕ) {L₀ L₁ : Link} (S : LinkCobordism L₀ L₁) {D₀ D₁ : LinkDiagram}
    (V₀ : D₀.Drawing L₀) (V₁ : D₁.Drawing L₁) (φ : GradedMap n D₀ D₁) : Prop :=
  ∃ (J : S.Representation) (e₀ : D₀.Relabelling J.first) (e₁ : J.last.Relabelling D₁),
    V₀.IsMatched J.firstDrawing e₀.crossing e₀.circle ∧
    J.lastDrawing.IsMatched V₁ e₁.crossing e₁.circle ∧
    ∃ ψ ρ₀ ρ₁, IsMovieMap n J.movie ψ ∧ IsStepMap n (.relabel e₀) ρ₀ ∧
      IsStepMap n (.relabel e₁) ρ₁ ∧
      φ = GradedMap.comp (GradedMap.comp ρ₀ ψ) ρ₁

end Canon.LinkHomology.KhovanovRozansky
