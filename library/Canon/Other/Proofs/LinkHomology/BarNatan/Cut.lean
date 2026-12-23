import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.FilledBracket
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.Component

/-!
# The bracket of a cut diagram

A cut of a diagram writes it, crossing by crossing and free circle by free circle, as an arc
diagram filled with pieces. Its bracket is then the tensor product of theirs, along the action of
the arc diagram, by signed cylinders that carry the component through each point to the component
through that point.

## Main definitions

* `Canon.BarNatan.Cut`: a cut of a diagram;
* `Canon.BarNatan.Cut.iso`: the isomorphism of complexes.

## Main results

* `Canon.BarNatan.Cut.iso_entry`, `Canon.BarNatan.Cut.iso_entry_eq_zero`: its matrix;
* `Canon.BarNatan.Cut.stateComponent_circleEquiv`: the points it carries.
-/

noncomputable section

namespace Canon.UnorientedVirtualTangleDiagram

open BarNatan Sum

variable {b : ℕ} {D D' : UnorientedVirtualTangleDiagram b}
  {e : Fin D.numCrossings ≃ Fin D'.numCrossings}

/-- A renumbering carries the component through each point to that through the same point. -/
theorem IsRenumbering.stateComponent_eq (he : IsRenumbering e)
    (φ : Fin D.numFreeCircles ≃ Fin D'.numFreeCircles) (hD : D.IsPlanar) (hD' : D'.IsPlanar)
    (B : Finset (Fin D.numCrossings)) (y : D.Spot) :
    Smoothing.Component.map (renumberCircle e he φ hD hD' B) (he.matching_eq hD hD' B)
        (stateComponent hD B y) =
      stateComponent hD' (B.map e.toEmbedding) (Sum.map (renumberPlace e) φ y) := by
  rcases y with x | f
  swap
  · rfl
  show _ = stateComponent hD' _ (inl (renumberPlace e x))
  by_cases hx : ∃ o, D.stateSetoid B x (inr o)
  · obtain ⟨o, ho⟩ := hx
    rw [stateComponent_of_rim hD B ho,
      stateComponent_of_rim hD' _ (o := o) (he.stateSetoid_iff.2 ho)]
    rfl
  · have hx' := not_exists.1 hx
    rw [stateComponent_of_circle hD B hx',
      stateComponent_of_circle hD' _ (x := renumberPlace e x) fun o ho =>
        hx' o (he.stateSetoid_iff (y := inr o) |>.1 ho)]
    refine congrArg (Smoothing.circleComponent (S := stateSmoothing hD' (B.map e.toEmbedding))) ?_
    exact congrArg inl (Subtype.ext (he.closureUnder_eq B x))

end Canon.UnorientedVirtualTangleDiagram

namespace Canon.BarNatan

open UnorientedVirtualTangleDiagram CategoryTheory

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ}

/-- A way to write a diagram as an arc diagram filled with pieces: the in and out strings of the
pieces and of the diagram direct the arcs, its edges are those of the filling, its crossings those
of the pieces with their signs, and its free circles the closed curves of the filling.


-/
structure Cut (A : ArcCode k l) (T : ∀ i, VirtualTangleDiagram (k i))
    (D : VirtualTangleDiagram l) where
  /-- The crossing of the diagram at each crossing of a piece. -/
  crossing : (Σ i, Fin (T i).numCrossings) ≃ Fin D.numCrossings
  /-- The free circle of the diagram at each closed curve of the filling. -/
  circle : A.FillFree (fun i => (T i).toUnorientedVirtualTangleDiagram) ⊕
      A.EdgeLoop (fun i => (T i).toUnorientedVirtualTangleDiagram) ≃ Fin D.numFreeCircles
  isPositive_eq : ∀ i c, D.isPositive (crossing ⟨i, c⟩) = (T i).isPositive c
  isDirected : A.IsDirected (fun i => (T i).isInward) D.isInward
  isRenumbering : IsRenumbering
    (D := A.fill fun i => (T i).toUnorientedVirtualTangleDiagram)
    (D' := D.toUnorientedVirtualTangleDiagram)
    ((A.fillCrossing fun i => (T i).toUnorientedVirtualTangleDiagram).symm.trans crossing)

namespace Cut

variable {A : ArcCode k l} {T : ∀ i, VirtualTangleDiagram (k i)} {D : VirtualTangleDiagram l}
  (c : Cut A T D)

/-- The pieces without orientations. -/
abbrev pieces (_c : Cut A T D) : ∀ i, UnorientedVirtualTangleDiagram (k i) :=
  fun i => (T i).toUnorientedVirtualTangleDiagram

/-- The crossings of the filling as those of the diagram. -/
abbrev renumber : Fin (A.fill c.pieces).numCrossings ≃ Fin D.numCrossings :=
  (A.fillCrossing c.pieces).symm.trans c.crossing

/-- The free circles of the filling as those of the diagram. -/
abbrev freeEquiv : Fin (A.fill c.pieces).numFreeCircles ≃ Fin D.numFreeCircles :=
  (A.fillFreeEquiv c.pieces).trans c.circle

/-- The state of the diagram given by states of the pieces. -/
abbrev state (B : ∀ i, Finset (Fin (T i).numCrossings)) : Finset (Fin D.numCrossings) :=
  (A.joinedState c.pieces B).map c.renumber.toEmbedding

/-- The point of the filling at a point of the diagram. -/
def spot (y : D.Spot) : A.FillSpot fun i => (c.pieces i).Spot :=
  A.fillSpot c.pieces
    (((renumberPlace (D := A.fill c.pieces) c.renumber).sumCongr c.freeEquiv).symm y)

variable (hT : ∀ i, (T i).IsPlanar) (hD : D.IsPlanar)

/-- The circles of the smoothings of the pieces placed in the arc diagram, as those of the state
of the filled arc diagram: each goes to the circle through the same points.

-/
def filledCircleEquiv (B : ∀ i, Finset (Fin (T i).numCrossings)) :
    (A.fillSmoothing (ArcCode.stateFamily c.pieces hT B)).Circle ≃
      (stateSmoothing (A.isPlanar_fill hT) (A.joinedState c.pieces B)).Circle :=
  A.stateCircleEquiv c.pieces B hT (A.isPlanar_fill hT)

/-- The circles of the filling of the states of the pieces as those of the state of the
diagram: each goes to the circle through the same points.

-/
def circleEquiv (B : ∀ i, Finset (Fin (T i).numCrossings)) :
    (A.fillSmoothing (ArcCode.stateFamily c.pieces hT B)).Circle ≃
      (stateSmoothing hD (c.state B)).Circle :=
  (c.filledCircleEquiv hT B).trans
    (renumberCircle c.renumber c.isRenumbering c.freeEquiv (A.isPlanar_fill hT) hD _)

theorem matching_eq (B : ∀ i, Finset (Fin (T i).numCrossings)) :
    (stateSmoothing hD (c.state B)).matching =
      (A.fillSmoothing (ArcCode.stateFamily c.pieces hT B)).matching :=
  (c.isRenumbering.matching_eq (A.isPlanar_fill hT) hD _).trans
    (A.fill_matching c.pieces B hT (A.isPlanar_fill hT))

/-- The circles of the filling carry the component through each point to that through the same
point of the diagram. -/
theorem stateComponent_circleEquiv (B : ∀ i, Finset (Fin (T i).numCrossings)) (y : D.Spot) :
    Smoothing.Component.map (c.circleEquiv hT hD B) (c.matching_eq hT hD B)
        (A.pieceComponent c.pieces hT B (c.spot y)) =
      stateComponent hD (c.state B) y := by
  obtain ⟨z, rfl⟩ :=
    ((renumberPlace (D := A.fill c.pieces) c.renumber).sumCongr c.freeEquiv).surjective y
  rw [spot, Equiv.symm_apply_apply]
  refine (Smoothing.Component.map_map (A.stateCircleEquiv c.pieces B hT (A.isPlanar_fill hT))
    (A.fill_matching c.pieces B hT (A.isPlanar_fill hT))
    (renumberCircle c.renumber c.isRenumbering c.freeEquiv (A.isPlanar_fill hT) hD _)
    (c.isRenumbering.matching_eq (A.isPlanar_fill hT) hD _) _).symm.trans ?_
  rw [A.stateComponent_fill c.pieces hT B]
  exact c.isRenumbering.stateComponent_eq c.freeEquiv (A.isPlanar_fill hT) hD _ z

include c in
theorem numNegative_eq : D.numNegative = ∑ i, (T i).numNegative := by
  classical
  simp only [VirtualTangleDiagram.numNegative]
  rw [← Finset.card_sigma]
  refine (Finset.card_equiv c.crossing fun p => ?_).symm
  simp [c.isPositive_eq p.1 p.2]

theorem card_state (B : ∀ i, Finset (Fin (T i).numCrossings)) :
    ((c.state B).card : ℤ) - D.numNegative =
      ∑ i, (((B i).card : ℤ) - (T i).numNegative) := by
  rw [Finset.card_map, A.card_joinedState, c.numNegative_eq, Nat.cast_sum, Nat.cast_sum,
    Finset.sum_sub_distrib]

variable {R : Type} [CommRing R]

/-- The states of the diagram in a degree as the summands of that degree of the tensor product. -/
def layerEquiv (r : ℤ) : TensorLayer R T hT r ≃ D.Layer r :=
  Equiv.ofBijective
    (fun x => ⟨c.state fun i => summandState (x.1 i), by
      refine (c.card_state _).trans (Eq.trans ?_ x.2)
      exact Finset.sum_congr rfl fun i _ => summandState_degree _⟩)
    ⟨fun x y h => Subtype.ext (funext fun i => summandState_injective
        (congrFun (A.joinedState_injective c.pieces
          (Finset.map_injective _ (congrArg Subtype.val h))) i)),
      fun ⟨S, hS⟩ => by
        obtain ⟨B, hB⟩ := A.joinedState_surjective c.pieces (S.map c.renumber.symm.toEmbedding)
        have hS' : c.state B = S := by
          show (A.joinedState c.pieces B).map _ = S
          rw [hB]
          ext z
          simp
        subst hS'
        let x : ∀ i, Σ s, (((T i).bracket R (hT i)).X s).ι := fun i =>
          ⟨((B i).card : ℤ) - (T i).numNegative, (⟨B i, rfl⟩ : (T i).Layer _)⟩
        exact ⟨⟨x, (c.card_state B).symm.trans hS⟩, rfl⟩⟩

theorem layerEquiv_val (r : ℤ) (x : TensorLayer R T hT r) :
    (c.layerEquiv hT r x).1 = c.state fun i => summandState (x.1 i) :=
  rfl

variable (R) in
/-- The signed cylinder of one family of states: it renames the circles along the cut. The sign is
that of putting the `1`-smoothed crossings of the pieces in the order of the diagram, changed once
for each of them and each negative crossing of an earlier piece. -/
def summandIso (B : ∀ i, Finset (Fin (T i).numCrossings)) :
    (A.cobFunctor R).obj (fun i => ⟨ArcCode.stateFamily c.pieces hT B i⟩) ≅
      ⟨stateSmoothing hD (c.state B)⟩ :=
  UndottedCob.signedIso
    (ArcCode.stateWeight c.pieces (fun i => (T i).numNegative) B +
      invertedPairs c.renumber (A.joinedState c.pieces B))
    (UndottedCob.relabelIso (c.circleEquiv hT hD B) (c.matching_eq hT hD B))

/-- Each signed cylinder renames the circles along the cut, the sign that of reordering the
`1`-smoothed crossings. -/
theorem summandIso_hom (B : ∀ i, Finset (Fin (T i).numCrossings)) :
    (c.summandIso hT hD R B).hom = ((-1) ^ (ArcCode.stateWeight c.pieces
        (fun i => (T i).numNegative) B + invertedPairs c.renumber (A.joinedState c.pieces B)) : R) •
      (UndottedCob.relabelIso (c.circleEquiv hT hD B) (c.matching_eq hT hD B)).hom :=
  rfl

/-- Each signed cylinder is that of the filling followed by the renumbering. -/
theorem summandIso_eq (B : ∀ i, Finset (Fin (T i).numCrossings)) :
    c.summandIso hT hD R B =
      UndottedCob.signedIso
        (ArcCode.stateWeight c.pieces (fun i => (T i).numNegative) B)
        (A.stateIso c.pieces hT (A.isPlanar_fill hT) R B) ≪≫
      renumberState R c.isRenumbering c.freeEquiv (A.isPlanar_fill hT) hD
        (A.joinedState c.pieces B) := by
  refine Iso.ext (Eq.symm ?_)
  refine (UndottedCob.neg_one_pow_smul_comp _ _ _ _).trans (congrArg _ ?_)
  refine (UndottedCob.ofCobordism_comp _ _ (UndottedCob.isUndotted_relabel _ _) _).trans ?_
  exact Subtype.ext (congrArg (localClass _) (Cobordism.relabel_comp_relabel _ _ _ _))

/-- The bracket of a cut diagram is the tensor product of the brackets of the pieces, by signed
renaming cylinders. -/
theorem exists_iso :
    ∃ e : (A.cobFunctor R).tensorComplex (fun i => (T i).bracket R (hT i)) ≅ D.bracket R hD,
      (∀ r (x : TensorLayer R T hT r), e.hom.f r x (c.layerEquiv hT r x) =
        (c.summandIso hT hD R fun i => summandState (x.1 i)).hom) ∧
        ∀ r (x : TensorLayer R T hT r) B, B ≠ c.layerEquiv hT r x → e.hom.f r x B = 0 := by
  obtain ⟨g, hg, hg0⟩ := VirtualTangleDiagram.exists_bracketAlong_iso (k := R)
      hD (c.layerEquiv (R := R) hT)
  obtain ⟨g', hg', hg'0⟩ :=
    Functor.exists_tensorComplex_iso
      (inst := fun r => inferInstanceAs (Fintype (TensorLayer R T hT r)))
      (A.cobFunctor R) (fun i => (T i).bracket R (hT i))
      (fun r x => ⟨stateSmoothing hD (c.layerEquiv hT r x).1⟩)
      (fun r x y => edgeEntry R hD (c.layerEquiv hT r x).1 (c.layerEquiv hT (r + 1) y).1)
      (fun r => Mat_.hom_ext _ _ fun i j => (Mat_.comp_apply _ _ i j).trans
        (VirtualTangleDiagram.sum_edgeEntry_comp hD (c.layerEquiv hT)
          (c.layerEquiv hT r i) (c.layerEquiv hT (r + 1 + 1) j)))
      (fun r x => c.summandIso hT hD R fun i => summandState (x.1 i))
      (fun r x y => by
        rw [summandIso_eq, summandIso_eq]
        refine (Category.assoc _ _ _).trans ?_
        refine (congrArg (_ ≫ ·) (renumberState_comp_edgeEntry c.isRenumbering c.freeEquiv
          (A.isPlanar_fill hT) hD _ _)).trans ?_
        refine (Category.assoc _ _ _).symm.trans ?_
        refine (congrArg (· ≫ _) (stateIso_comp_edgeEntry A T hT (A.isPlanar_fill hT) x.1 y.1)).trans
          ?_
        exact Category.assoc _ _ _)
  have key : ∀ {M N K : Mat_ (UndottedCob R l)} (F : M ⟶ N) (G : N ⟶ K) (x : M.ι) (z : N.ι),
      (∀ z', z' ≠ z → F x z' = 0) → ∀ B, (F ≫ G) x B = F x z ≫ G z B := fun F G x z h B =>
    (Mat_.comp_apply F G x B).trans (Finset.sum_eq_single z
      (fun z' _ hz => by rw [h z' hz, Limits.zero_comp]) fun h => absurd (Finset.mem_univ _) h)
  refine ⟨g' ≪≫ g, fun r x => ?_, fun r x B hB => ?_⟩
  · refine (key (g'.hom.f r) (g.hom.f r) x x (fun z hz => hg'0 r x z (Ne.symm hz)) _).trans ?_
    exact (congrArg₂ (· ≫ ·) (hg' r x) (hg r x)).trans (Category.comp_id _)
  · refine (key (g'.hom.f r) (g.hom.f r) x x (fun z hz => hg'0 r x z (Ne.symm hz)) B).trans ?_
    exact (congrArg (_ ≫ ·) (hg0 r x B hB)).trans Limits.comp_zero

variable (R) in
/-- The signed cylinder from a family of states of the pieces to the state of the diagram that it
gives, and zero to every other state. -/
def isoEntry (r : ℤ) (x : TensorLayer R T hT r) (B : D.Layer r) :
    (A.cobFunctor R).obj
        (fun i => ⟨ArcCode.stateFamily c.pieces hT (fun i => summandState (x.1 i)) i⟩) ⟶
      ⟨stateSmoothing hD B.1⟩ :=
  if h : c.layerEquiv hT r x = B then
    (c.summandIso hT hD R fun i => summandState (x.1 i)).hom ≫ eqToHom (by subst h; rfl)
  else 0

variable (R) in
/-- The matrix of signed cylinders in a degree. -/
def isoMatrix (r : ℤ) :
    ((A.cobFunctor R).tensorComplex fun i => (T i).bracket R (hT i)).X r ⟶
      (D.bracket R hD).X r :=
  fun x B => c.isoEntry hT hD R r x B

/-- The matrices of signed cylinders are those of an isomorphism of complexes. -/
theorem exists_iso_hom_f_eq :
    ∃ e : (A.cobFunctor R).tensorComplex (fun i => (T i).bracket R (hT i)) ≅ D.bracket R hD,
      ∀ r, e.hom.f r = c.isoMatrix hT hD R r := by
  obtain ⟨e, he, he0⟩ := c.exists_iso (R := R) hT hD
  refine ⟨e, fun r => funext fun x => funext fun B => ?_⟩
  show e.hom.f r x B = c.isoEntry hT hD R r x B
  unfold isoEntry
  split_ifs with h
  · subst h
    exact (he r x).trans (Category.comp_id _).symm
  · exact he0 r x B (Ne.symm h)

variable (R) in
/-- The chain map of signed cylinders. -/
def isoHom : (A.cobFunctor R).tensorComplex (fun i => (T i).bracket R (hT i)) ⟶ D.bracket R hD where
  f := c.isoMatrix hT hD R
  comm' i j _ := by
    obtain ⟨e, he⟩ := c.exists_iso_hom_f_eq (R := R) hT hD
    rw [← he, ← he]
    exact e.hom.comm i j

instance isIso_isoHom : IsIso (c.isoHom hT hD R) := by
  obtain ⟨e, he⟩ := c.exists_iso_hom_f_eq (R := R) hT hD
  rw [show c.isoHom hT hD R = e.hom from HomologicalComplex.hom_ext _ _ fun r => (he r).symm]
  infer_instance

variable (R) in
/-- The isomorphism of complexes given by a cut: signed cylinders between the states.


-/
def iso : (A.cobFunctor R).tensorComplex (fun i => (T i).bracket R (hT i)) ≅ D.bracket R hD :=
  asIso (c.isoHom hT hD R)

/-- The entries of the isomorphism of a cut are its signed cylinders. -/
theorem iso_entry_eq (r : ℤ) (x : TensorLayer R T hT r) :
    (c.iso hT hD R).hom.f r x (c.layerEquiv hT r x) =
      (c.summandIso hT hD R fun i => summandState (x.1 i)).hom :=
  show c.isoEntry hT hD R r x (c.layerEquiv hT r x) = _ from
    (dif_pos rfl).trans (Category.comp_id _)

/-- The entries of the isomorphism of a cut are signed renaming cylinders. -/
theorem iso_entry (r : ℤ) (x : TensorLayer R T hT r) :
    ∃ m : ℕ, (c.iso hT hD R).hom.f r x (c.layerEquiv hT r x) = ((-1) ^ m : R) •
      (UndottedCob.relabelIso (c.circleEquiv hT hD fun i => summandState (x.1 i))
        (c.matching_eq hT hD fun i => summandState (x.1 i))).hom :=
  ⟨_, (c.iso_entry_eq hT hD r x).trans (c.summandIso_hom hT hD _)⟩

/-- The other entries vanish. -/
theorem iso_entry_eq_zero {r : ℤ} {x : TensorLayer R T hT r} {B : D.Layer r}
    (h : B ≠ c.layerEquiv hT r x) : (c.iso hT hD R).hom.f r x B = 0 :=
  show c.isoEntry hT hD R r x B = 0 from dif_neg (Ne.symm h)

end Cut

end Canon.BarNatan

end
