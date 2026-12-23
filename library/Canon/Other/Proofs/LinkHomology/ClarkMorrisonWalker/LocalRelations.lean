import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.Operations
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Data.Finsupp.SMul

/-!
# The local relations of disoriented surfaces

Local pictures are disoriented surfaces from a diagram on the boundary of a ball to nothing.
Besides the relations S, T and 4Tu, which take place away from the seams, there are the three
fringe relations: a small closed seam is removed at the price of `ω` or `ω⁻¹`, and two seams with
fringes facing each other are reconnected at the price of `ω⁻¹`.
-/

namespace Canon.ClarkMorrisonWalker

open BarNatan Sum

namespace LocalPictures

/-- A closed connected surface of genus `g` without seams. -/
def closedRegion (g : ℕ) :
    DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty where
  Seam := Empty
  seamOf m := m.elim Empty.elim Empty.elim
  card_ends_le z := z.elim
  card_entries_eq z := z.elim
  regions := {⟨∅, 8 - 8 * g, 0⟩}
  countP_eq_one a := by rcases a with a | a | a <;> exact isEmptyElim a
  isRegion p hp := by
    obtain rfl := Multiset.mem_singleton.1 hp
    exact ⟨fun x => x.1.elim Empty.elim Empty.elim, g, by simp [regionSides]; ring⟩

/-- Discs on four circles, two of which, `i` and `j`, are joined by a tube. -/
noncomputable def tube (i j : Fin 4) :
    DisorientedSurface (DisorientedSmoothing.ofCircles (Fin 4)) DisorientedSmoothing.empty :=
  DisorientedSurface.ofPieces (fun m => m.elim Empty.elim Empty.elim) (fun z => (z : Empty).elim)
    (fun z => z.elim)
    (Sum.elim (fun c => if c = j then i else c) (Sum.elim Fin.elim0 fun x => x.1.elim))
    fun x => x.1.elim Empty.elim Empty.elim

/-- The disc on a circle. -/
noncomputable def disc :
    DisorientedSurface (DisorientedSmoothing.ofCircles Unit) DisorientedSmoothing.empty :=
  DisorientedSurface.ofPieces (fun m => m.elim Empty.elim Empty.elim) (fun z => (z : Empty).elim)
    (fun z => z.elim) (fun _ => ()) fun _ => rfl

/-- The disc on a circle with a small closed seam inside it, the fringe of which points into the
small disc it bounds if `inward` holds. -/
noncomputable def seamDisc (inward : Bool) :
    DisorientedSurface (DisorientedSmoothing.ofCircles Unit) DisorientedSmoothing.empty :=
  DisorientedSurface.ofPieces (Z := Unit) (fun m => m.elim Empty.elim Empty.elim)
    (fun z => by simp [Finset.filter_eq_empty_iff]) (fun z => by simp [Finset.filter_eq_empty_iff])
    (Sum.elim (fun _ => !inward) (Sum.elim Fin.elim0 Prod.snd))
    fun x => x.1.elim Empty.elim Empty.elim

/-- A surface with the given numbers of dots on its regions, told apart by their boundaries. -/
def withDots {M : DisorientedSmoothing} (Y : DisorientedSurface M DisorientedSmoothing.empty)
    (d : Finset (SurfaceAtom M DisorientedSmoothing.empty Y.Seam) → ℕ) :
    DisorientedSurface M DisorientedSmoothing.empty where
  Seam := Y.Seam
  seamOf := Y.seamOf
  card_ends_le := Y.card_ends_le
  card_entries_eq := Y.card_entries_eq
  regions := Y.regions.map fun p => ⟨p.boundary, p.degree, d p.boundary⟩
  countP_eq_one a := by
    rw [Multiset.countP_map, ← Multiset.countP_eq_card_filter]
    exact Y.countP_eq_one a
  isRegion p hp := by
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
    exact Y.isRegion q hq

/-- Two circles, joined by a tube if `joined`, with discs if not. -/
noncomputable def twoCircles (joined : Bool) :
    DisorientedSurface (DisorientedSmoothing.ofCircles Bool) DisorientedSmoothing.empty :=
  DisorientedSurface.ofPieces (fun m => m.elim Empty.elim Empty.elim) (fun z => (z : Empty).elim)
    (fun z => z.elim)
    (Sum.elim (fun c => joined || c) (Sum.elim Fin.elim0 fun x => x.1.elim))
    fun x => x.1.elim Empty.elim Empty.elim

/-- A circle with four marks, alternately sources and sinks: the mark `(t, r)` is at the top if
`t`, on the right if `r`. The fringed sides face along the top and along the bottom. -/
abbrev fourMarks : DisorientedSmoothing where
  Circle := Empty
  Mark := Bool × Bool
  isSink m := m.1 == m.2
  interval :=
    { toFun := fun x => if x.2 then ((x.1.1, !x.1.2), true) else ((!x.1.1, x.1.2), false)
      invFun := fun x => if x.2 then ((x.1.1, !x.1.2), true) else ((!x.1.1, x.1.2), false)
      left_inv := by decide
      right_inv := by decide }
  interval_interval := by decide
  isSink_interval := by decide

/-- Two upright seams in a disc, with fringes facing each other. -/
noncomputable def facingSeams : DisorientedSurface fourMarks DisorientedSmoothing.empty :=
  DisorientedSurface.ofPieces (Z := Bool) (Sum.elim Prod.snd Empty.elim) (by decide) (by decide)
    (Sum.elim Empty.elim (Sum.elim Fin.elim0 fun x => if x.2 then none else some x.1))
    (by decide)

/-- The reconnection of the facing seams: a seam at the top and one at the bottom, each with
its fringe towards its own side of the disc. -/
noncomputable def turnedSeams : DisorientedSurface fourMarks DisorientedSmoothing.empty :=
  DisorientedSurface.ofPieces (Z := Bool) (Sum.elim Prod.fst Empty.elim) (by decide) (by decide)
    (Sum.elim Empty.elim (Sum.elim Fin.elim0 fun x => if x.2 then some x.1 else none))
    (by decide)

end LocalPictures

/-- A linear combination of local pictures: disoriented surfaces from one diagram to nothing. -/
abbrev DisorientedPicture (R : Type*) [CommRing R] : Type _ :=
  Σ M : DisorientedSmoothing, DisorientedSurface M DisorientedSmoothing.empty →₀ R

open LocalPictures in
/-- The local relations of disoriented surfaces: a sphere vanishes, a torus is two, the 4Tu
relation, and the fringe relations with parameter `ω`. By the latter a closed seam bounding a disc
is `ω` if its fringe points into the disc and `ω⁻¹` if out of it, and two seams with fringes
facing each other are `ω⁻¹` times their reconnection.



-/
noncomputable def disorientedRelations (R : Type*) [CommRing R] (ω : Rˣ) :
    Set (DisorientedPicture R) :=
  {⟨DisorientedSmoothing.empty, Finsupp.single (closedRegion 0) 1⟩,
    ⟨DisorientedSmoothing.empty,
      Finsupp.single (closedRegion 1) 1 - Finsupp.single (DisorientedSurface.refl _) 2⟩,
    ⟨DisorientedSmoothing.ofCircles (Fin 4), Finsupp.single (tube 0 1) 1 +
      Finsupp.single (tube 2 3) 1 - Finsupp.single (tube 0 2) 1 - Finsupp.single (tube 1 3) 1⟩,
    ⟨DisorientedSmoothing.ofCircles Unit,
      Finsupp.single (seamDisc true) 1 - Finsupp.single disc (ω : R)⟩,
    ⟨DisorientedSmoothing.ofCircles Unit,
      Finsupp.single (seamDisc false) 1 - Finsupp.single disc ((ω⁻¹ : Rˣ) : R)⟩,
    ⟨fourMarks, Finsupp.single facingSeams 1 - Finsupp.single turnedSeams ((ω⁻¹ : Rˣ) : R)⟩}

open LocalPictures in
/-- The local relations of disoriented surfaces with the genus three surface left unevaluated, carried
to every ring by dots that stand for half a handle: a sphere vanishes, a sphere with a dot is one,
a tube is the sum of the two ways of dotting one of its two discs, the fringe relations, and a dot
slides across a seam from its fringed side at the price of `ω⁻²`.



-/
noncomputable def dottedNeckRelations (R : Type*) [CommRing R] (ω : Rˣ) :
    Set (DisorientedPicture R) :=
  {⟨DisorientedSmoothing.empty, Finsupp.single (closedRegion 0) 1⟩,
    ⟨DisorientedSmoothing.empty, Finsupp.single (withDots (closedRegion 0) fun _ => 1) 1 -
      Finsupp.single (DisorientedSurface.refl _) 1⟩,
    ⟨DisorientedSmoothing.ofCircles Bool, Finsupp.single (twoCircles true) 1 -
      Finsupp.single (withDots (twoCircles false) fun s => if inl true ∈ s then 1 else 0) 1 -
      Finsupp.single (withDots (twoCircles false) fun s => if inl false ∈ s then 1 else 0) 1⟩,
    ⟨DisorientedSmoothing.ofCircles Unit,
      Finsupp.single (seamDisc true) 1 - Finsupp.single disc (ω : R)⟩,
    ⟨DisorientedSmoothing.ofCircles Unit,
      Finsupp.single (seamDisc false) 1 - Finsupp.single disc ((ω⁻¹ : Rˣ) : R)⟩,
    ⟨fourMarks, Finsupp.single facingSeams 1 - Finsupp.single turnedSeams ((ω⁻¹ : Rˣ) : R)⟩,
    ⟨DisorientedSmoothing.ofCircles Unit,
      Finsupp.single (withDots (seamDisc true) fun s => if inl () ∈ s then 0 else 1) 1 -
        Finsupp.single (withDots (seamDisc true) fun s => if inl () ∈ s then 1 else 0)
          (((ω⁻¹ : Rˣ) : R) ^ 2)⟩,
    ⟨DisorientedSmoothing.ofCircles Unit,
      Finsupp.single (withDots (seamDisc false) fun s => if inl () ∈ s then 1 else 0) 1 -
        Finsupp.single (withDots (seamDisc false) fun s => if inl () ∈ s then 0 else 1)
          (((ω⁻¹ : Rˣ) : R) ^ 2)⟩}

open LocalPictures in
/-- The local relations of dotted disoriented surfaces in Khovanov's theory: those of
`dottedNeckRelations`, that is the sphere, the dotted sphere, neck cutting, the fringe relations
and the slide of a dot across a seam, and in addition two dots on a sheet vanish.



-/
noncomputable def dottedDisorientedRelations (R : Type*) [CommRing R] (ω : Rˣ) :
    Set (DisorientedPicture R) :=
  insert ⟨DisorientedSmoothing.ofCircles Unit, Finsupp.single (withDots disc fun _ => 2) 1⟩
    (dottedNeckRelations R ω)

end Canon.ClarkMorrisonWalker
