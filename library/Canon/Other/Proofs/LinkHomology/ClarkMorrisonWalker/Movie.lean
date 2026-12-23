import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.MoveMaps

/-!
# The chain maps of movies on disoriented complexes

A relabelling carries each smoothing to its copy, with the sign of reordering the disoriented
crossings; a birth, a death or a saddle applies its surface in every state with all marks on
vertical seams; a Reidemeister move has its map. A movie has the composite.

## Main definitions

* `MovieStep.IsDisorientedStepMap`, `Movie.IsDisorientedMovieMap`.
-/

namespace Canon.LinkHomology

open ClarkMorrisonWalker CategoryTheory Sum

variable {D D' : LinkDiagram} {R : Type} [CommRing R] {ω : Rˣ}

namespace MovieStep

/-- The state `B'` is the copy of `B` along a bijection of crossings. -/
abbrev IsCopyState (e : Fin D.numCrossings → Fin D'.numCrossings)
    (B : Finset (Fin D.numCrossings)) (B' : Finset (Fin D'.numCrossings)) : Prop :=
  B' = B.image e

/-- The sign of a relabelling at a state: that of reordering its disoriented crossings. -/
def relabelSign (e : Fin D.numCrossings ≃ Fin D'.numCrossings)
    (B : Finset (Fin D.numCrossings)) : ℤ :=
  (-1) ^ inversionsOn e (Finset.univ.filter (IsDisorientedAt D B))

variable (R ω)

/-- The entry of the map of a relabelling: the copy of the smoothing, with the sign by which the
crossings resolved in the disoriented way are reordered. -/
noncomputable def disorientedRelabelEntry (M : D.Relabelling D')
    (B : Finset (Fin D.numCrossings)) (B' : Finset (Fin D'.numCrossings)) : StateHom R ω B B' :=
  if IsCopyState M.crossing B B' then
    (relabelSign M.crossing B : R) •
      stateHom R ω (isSeamPairing_crossingMate M.crossing B B') (alongMap M.point)
  else 0

/-- The entry of a step that keeps the crossings: in equal states the surface with vertical seams
and the given points joined. -/
noncomputable def sameStateEntry {D D' : LinkDiagram} (hn : D.numCrossings = D'.numCrossings)
    (join : EndPoint D D' → EndPoint D D' → Prop) (B : Finset (Fin D.numCrossings))
    (B' : Finset (Fin D'.numCrossings)) : StateHom R ω B B' :=
  if IsCopyState (finCongr hn) B B' then
    stateHom R ω (isSeamPairing_crossingMate (finCongr hn) B B') join
  else 0

/-- The points that a birth joins. -/
def birthJoin (D : LinkDiagram) : EndPoint D D.addCircle → EndPoint D D.addCircle → Prop :=
  alongMap (keptPoint D)

/-- The points that a death joins. -/
def deathJoin (D : LinkDiagram) : EndPoint D.addCircle D → EndPoint D.addCircle D → Prop :=
  fun p q => ∃ x, p = inl (keptPoint D x) ∧ q = inr x

/-- The points that a saddle joins: each point with its copy, and both ends of the band with both
its sides. -/
def saddleJoin (band : D.SaddleBand) :
    EndPoint D (D.saddle band) → EndPoint D (D.saddle band) → Prop :=
  fun p q => alongMap band.point p q ∨
    ((p = inl band.ends.1 ∨ p = inl band.ends.2) ∧
      (q = inr band.newEnds.1 ∨ q = inr band.newEnds.2))

variable {R ω}

/-- The chain map of disoriented complexes of a step of a movie.



-/
def IsDisorientedStepMap : ∀ {D D' : LinkDiagram}, MovieStep D D' →
    ∀ ⦃h : IsSquareZero R ω D⦄ ⦃h' : IsSquareZero R ω D'⦄,
      (disorientedComplex D h ⟶ disorientedComplex D' h') → Prop
  | _, _, .relabel M => fun _ _ φ => ∀ B B', mapEntry φ B B' = disorientedRelabelEntry R ω M B B'
  | _, _, .move m => fun _ _ φ => m.IsDisorientedMoveMap φ
  | _, _, .unmove m => fun _ _ φ => m.IsDisorientedInverseMoveMap φ
  | _, _, .birth D => fun _ _ φ => ∀ B B', mapEntry φ B B' =
      sameStateEntry R ω (D := D) (D' := D.addCircle) rfl (birthJoin D) B B'
  | _, _, .death D => fun _ _ φ => ∀ B B', mapEntry φ B B' =
      sameStateEntry R ω (D := D.addCircle) (D' := D) rfl (deathJoin D) B B'
  | _, _, .saddle D band => fun _ _ φ => ∀ B B', mapEntry φ B B' =
      sameStateEntry R ω (D := D) (D' := D.saddle band) rfl (saddleJoin band) B B'

end MovieStep

namespace Movie

/-- The chain map of disoriented complexes of a movie: a composite of maps of its steps, in their
order.



-/
def IsDisorientedMovieMap {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} (R : Type) [CommRing R]
    (ω : Rˣ) :
    ∀ {D : LinkDiagram} {L : Link} {a : ℝ} {V : D.Drawing L} {D' : LinkDiagram} {L' : Link}
      {b : ℝ} {V' : D'.Drawing L'}, Movie T a V b V' →
      ∀ (h : IsSquareZero R ω D) (h' : IsSquareZero R ω D'),
        (disorientedComplex D h ⟶ disorientedComplex D' h') → Prop
  | _, _, _, _, _, _, _, _, .nil _, _, _, φ => φ = 𝟙 _
  | _, _, _, _, _, _, _, _, .cons (D' := E) init step _ _ _, h, h', φ =>
      ∃ (hE : IsSquareZero R ω E) (ψ : _) (χ : _),
        IsDisorientedMovieMap R ω init h hE ψ ∧ step.IsDisorientedStepMap (h := hE) (h' := h') χ ∧
          φ = ψ ≫ χ

end Movie

end Canon.LinkHomology
