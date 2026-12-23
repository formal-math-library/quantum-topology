import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.DiagonalMirror
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Adjunction
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.MapFunctor

/-!
# Adjunctions with the first direction read backwards

A map to a marked space from another one read backwards in the first direction reverses the
edges and their composition and keeps the direction of the cells.  So it carries an adjunction to
one with the two adjoints exchanged, whose unit is the image of the unit.

## Main definitions and results

* `TangleGeneral.Values.MirrorMap`: such maps, with their comparisons of composites and identities.
* `TangleGeneral.Values.MirrorMap.exists_adjunction`: the image of an adjunction.
* `TangleGeneral.Values.MirrorMap.exists_unit`: a unit on a simplex is carried to a unit.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart

namespace TangleGeneral.Values

variable {W W' : SimplicialObject (SimplicialObject SSet.{u})} {S S' : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {σ' : W' _⦋0⦌ ⟶ discreteSpace S'}

/-- A map from a marked space read backwards in the first direction to a marked space, with a map
of marks. -/
structure MirrorMap (h : IsMarked σ) (h' : IsMarked σ') where
  /-- The map of spaces. -/
  space : reverseFirst.obj W ⟶ W'
  /-- The map of marks. -/
  marks : S → S'
  markOf_antiPoint (x : levelPoint W 0) : markOf σ' (antiPoint space x) = marks (markOf σ x)

namespace MirrorMap

variable {h : IsMarked σ} {h' : IsMarked σ'} (F : MirrorMap h h') {a b c d : MarkedBicat h}
  {N M : ℕ} {ω : levelPoint W N} {ω' : levelPoint W M} {i j k : Fin (N + 1)}
  {i' j' k' : Fin (M + 1)}

/-- The image of a mark. -/
def obj (a : MarkedBicat h) : MarkedBicat h' :=
  ⟨F.marks a.mark⟩

/-- A vertex read backwards. -/
theorem rev_map_const {N : ℕ} (i : Fin (N + 1)) :
    SimplexCategory.rev.map (SimplexCategory.const ⦋0⦌ ⦋N⦌ i) =
      SimplexCategory.const ⦋0⦌ ⦋N⦌ i.rev :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl))

/-- The vertices of an image simplex. -/
theorem markAt_antiPoint {N : ℕ} {ω : levelPoint W N} {i : Fin (N + 1)}
    (hi : markAt σ ω i = a.mark) : markAt σ' (antiPoint F.space ω) i.rev = (F.obj a).mark := by
  refine (congrArg (markOf σ') (levelMap_antiPoint F.space _ ω)).trans
    ((F.markOf_antiPoint _).trans (congrArg F.marks ?_))
  refine Eq.trans ?_ hi
  rw [rev_map_const, Fin.rev_rev]

/-- The image of an edge. -/
def arr (f : MarkedArr h a b) : MarkedArr h' (F.obj b) (F.obj a) where
  edge := antiPoint F.space f.edge
  start_eq := (congrArg (markOf σ') (levelMap_antiPoint F.space _ f.edge)).trans
    ((F.markOf_antiPoint _).trans (congrArg F.marks ((congrArg
      (fun θ ↦ markOf σ (levelMap θ f.edge))
      (SimplexCategory.rev_map_δ (1 : Fin 2))).trans f.end_eq)))
  end_eq := (congrArg (markOf σ') (levelMap_antiPoint F.space _ f.edge)).trans
    ((F.markOf_antiPoint _).trans (congrArg F.marks ((congrArg
      (fun θ ↦ markOf σ (levelMap θ f.edge))
      (SimplexCategory.rev_map_δ (0 : Fin 2))).trans f.start_eq)))

/-- The image of the edge between two vertices. -/
theorem antiPoint_edge (ω : levelPoint W N) {i j : Fin (N + 1)} (hij : i ≤ j) :
    antiPoint F.space (edgeOf W ω i j) = edgeOf W' (antiPoint F.space ω) j.rev i.rev := by
  refine Eq.trans ?_ (IsPinned.antiPoint_edgeOf F.space ω (Fin.rev_le_rev.2 hij))
  rw [Fin.rev_rev, Fin.rev_rev]

/-- The image of the triangle on three vertices. -/
theorem antiPoint_triangle (ω : levelPoint W N) {i j k : Fin (N + 1)} (hij : i ≤ j) (hjk : j ≤ k) :
    antiPoint F.space (triangleOf W ω i j k) =
      triangleOf W' (antiPoint F.space ω) k.rev j.rev i.rev := by
  refine Eq.trans ?_ (IsPinned.antiPoint_triangleOf F.space ω (Fin.rev_le_rev.2 hjk)
    (Fin.rev_le_rev.2 hij))
  rw [Fin.rev_rev, Fin.rev_rev, Fin.rev_rev]

/-- The image of a cell between sides of two simplices. -/
noncomputable abbrev toEdge (hij : i ≤ j) (hij' : i' ≤ j')
    (α : h.isPinned.Cell (edgeOf W ω i j) (edgeOf W ω' i' j')) :
    h'.isPinned.Cell (edgeOf W' (antiPoint F.space ω) j.rev i.rev)
      (edgeOf W' (antiPoint F.space ω') j'.rev i'.rev) :=
  IsPinned.antiCell F.space h.isPinned h'.isPinned (F.antiPoint_edge ω hij)
    (F.antiPoint_edge ω' hij') α

/-- The image of a cell from an edge of a simplex to an edge. -/
noncomputable abbrev toArr (hij : i ≤ j) {f : MarkedArr h a b}
    (α : h.isPinned.Cell (edgeOf W ω i j) f.edge) :
    h'.isPinned.Cell (edgeOf W' (antiPoint F.space ω) j.rev i.rev) (F.arr f).edge :=
  IsPinned.antiCell F.space h.isPinned h'.isPinned (F.antiPoint_edge ω hij) rfl α

/-- The image of a cell between edges. -/
noncomputable abbrev cell {f g : MarkedArr h a b} (α : f.point ⟶ g.point) :
    (F.arr f).point ⟶ (F.arr g).point :=
  IsPinned.antiCell F.space h.isPinned h'.isPinned (hx := rfl) (hy := rfl) α

/-- Images of composites into an edge. -/
theorem toArr_comp (hij : i ≤ j) {f g : MarkedArr h a b}
    (α : h.isPinned.Cell (edgeOf W ω i j) f.edge) (β : f.point ⟶ g.point) :
    F.toArr hij (α ≫ β) = F.toArr hij α ≫ F.cell β :=
  IsPinned.antiCell_comp F.space h.isPinned h'.isPinned α β

/-- The image of an invertible cell into an edge is invertible. -/
theorem isIso_toArr (hij : i ≤ j) {f : MarkedArr h a b}
    (α : h.isPinned.Cell (edgeOf W ω i j) f.edge) [IsIso α] : IsIso (F.toArr hij α) :=
  IsPinned.isIso_antiCell F.space h.isPinned h'.isPinned α

/-- The image of a pasting is the pasting of the images in the opposite order. -/
theorem toEdge_paste (hij : i ≤ j) (hjk : j ≤ k) (hij' : i' ≤ j') (hjk' : j' ≤ k')
    (α : h.isPinned.Cell (edgeOf W ω i j) (edgeOf W ω' i' j'))
    (β : h.isPinned.Cell (edgeOf W ω j k) (edgeOf W ω' j' k')) :
    F.toEdge (hij.trans hjk) (hij'.trans hjk')
        (paste h.isPinned hij hjk hij' hjk' α β) =
      paste h'.isPinned (Fin.rev_le_rev.2 hjk) (Fin.rev_le_rev.2 hij) (Fin.rev_le_rev.2 hjk')
        (Fin.rev_le_rev.2 hij') (F.toEdge hjk hjk' β) (F.toEdge hij hij' α) := by
  obtain ⟨w, ⟨h₂, h₀⟩, -⟩ := h.isPinned.existsUnique_two (IsPinned.levelMap_δ_two ω i j k)
    (IsPinned.levelMap_δ_zero ω hij hjk) (IsPinned.levelMap_δ_two ω' i' j' k')
    (IsPinned.levelMap_δ_zero ω' hij' hjk') α β
  have key : ∀ {θ θ' : ⦋1⦌ ⟶ ⦋2⦌} (_ : SimplexCategory.rev.map θ = θ')
      {x₁ y₁ : levelPoint W 1} {x₁' y₁' : levelPoint W' 1}
      (h₁ : levelMap θ' (triangleOf W ω i j k) = x₁)
      (h₂ : levelMap θ' (triangleOf W ω' i' j' k') = y₁)
      (k₁ : antiPoint F.space x₁ = x₁') (k₂ : antiPoint F.space y₁ = y₁')
      (l₁ : levelMap θ (triangleOf W' (antiPoint F.space ω) k.rev j.rev i.rev) = x₁')
      (l₂ : levelMap θ (triangleOf W' (antiPoint F.space ω') k'.rev j'.rev i'.rev) = y₁'),
      IsPinned.antiCell F.space h.isPinned h'.isPinned k₁ k₂ (h.isPinned.face θ' h₁ h₂ w) =
        h'.isPinned.face θ l₁ l₂ (IsPinned.antiCell F.space h.isPinned h'.isPinned
          (F.antiPoint_triangle ω hij hjk) (F.antiPoint_triangle ω' hij' hjk') w) := by
    rintro θ _ rfl _ _ _ _ h₁ h₂ k₁ k₂ l₁ l₂
    exact IsPinned.antiCell_face F.space h.isPinned h'.isPinned θ h₁ h₂ k₁ k₂ l₁ l₂ w
  have r : ∀ {t : Fin 3}, SimplexCategory.rev.map (SimplexCategory.δ t) =
      SimplexCategory.δ t.rev := fun {t} ↦ SimplexCategory.rev_map_δ t
  rw [paste_eq_face h.isPinned w h₂ h₀,
    paste_eq_face h'.isPinned (IsPinned.antiCell F.space h.isPinned h'.isPinned
      (F.antiPoint_triangle ω hij hjk) (F.antiPoint_triangle ω' hij' hjk') w)]
  · exact key (r (t := 1)) _ _ _ _ _ _
  · exact (key (r (t := 2)) _ _ _ _ _ _).symm.trans (congrArg _ h₀)
  · exact (key (r (t := 0)) _ _ _ _ _ _).symm.trans (congrArg _ h₂)

/-- The comparison of the image of a composite with the composite of the images. -/
noncomputable def compCell (f : MarkedArr h a b) (g : MarkedArr h b c) :
    (F.arr (compArr f g)).point ⟶ (compArr (F.arr g) (F.arr f)).point :=
  IsPinned.antiCell F.space h.isPinned h'.isPinned (hx := rfl)
      (hy := F.antiPoint_edge (filler f g) (of_decide_eq_true rfl : (0 : Fin 3) ≤ 2))
      (𝟙 (⟨edgeOf W (filler f g) 0 2⟩ : HoPoint (h.isPinned.segal 1))) ≫
    bracket (ω := antiPoint F.space (filler f g)) (i := (2 : Fin 3).rev) (j := (1 : Fin 3).rev)
      (k := (0 : Fin 3).rev) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
      (F.toArr (of_decide_eq_true rfl) (fillerSecond f g).hom)
      (F.toArr (of_decide_eq_true rfl) (fillerFirst f g).hom)

/-- The image of an identity, between two names of the image of its edge, is invertible. -/
theorem isIso_antiCell_id {x : levelPoint W 1} {x' y' : levelPoint W' 1}
    (hx : antiPoint F.space x = x') (hy : antiPoint F.space x = y') :
    IsIso (IsPinned.antiCell F.space h.isPinned h'.isPinned hx hy
      (𝟙 (⟨x⟩ : HoPoint (h.isPinned.segal 1)))) :=
  IsPinned.isIso_antiCell F.space h.isPinned h'.isPinned _

/-- The comparison of composites is invertible. -/
instance isIso_compCell (f : MarkedArr h a b) (g : MarkedArr h b c) : IsIso (F.compCell f g) :=
  have := F.isIso_toArr (of_decide_eq_true rfl : (0 : Fin 3) ≤ 1) (fillerFirst f g).hom
  have := F.isIso_toArr (of_decide_eq_true rfl : (1 : Fin 3) ≤ 2) (fillerSecond f g).hom
  @IsIso.comp_isIso _ _ _ _ _ _ _ (F.isIso_antiCell_id _ _) (isIso_bracket _ _)

/-- The comparison reads brackets in image simplices. -/
theorem toArr_bracket {f : MarkedArr h a b} {g : MarkedArr h b c} (hij : i ≤ j) (hjk : j ≤ k)
    (α : h.isPinned.Cell (edgeOf W ω i j) f.edge) (β : h.isPinned.Cell (edgeOf W ω j k) g.edge) :
    F.toArr (hij.trans hjk) (bracket hij hjk α β) ≫ F.compCell f g =
      bracket (Fin.rev_le_rev.2 hjk) (Fin.rev_le_rev.2 hij) (F.toArr hjk β) (F.toArr hij α) := by
  refine (Category.assoc _ _ _).symm.trans ?_
  refine Eq.trans (congrArg (· ≫ _) ((IsPinned.antiCell_comp F.space h.isPinned h'.isPinned
    _ _).symm.trans (congrArg _ (Category.comp_id (obj := HoPoint (h.isPinned.segal 1)) _)))) ?_
  refine Eq.trans (congrArg (· ≫ _) (F.toEdge_paste hij hjk _ _ _ _)) ?_
  rw [paste_bracket]
  refine congrArg₂ (bracket _ _) ?_ ?_
  · refine (IsPinned.antiCell_comp F.space h.isPinned h'.isPinned _ _).symm.trans (congrArg _ ?_)
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · refine (IsPinned.antiCell_comp F.space h.isPinned h'.isPinned _ _).symm.trans (congrArg _ ?_)
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The comparison of the image of an identity with the identity. -/
noncomputable def idCell (a : MarkedBicat h) :
    (F.arr (idArr a)).point ⟶ (idArr (F.obj a)).point :=
  IsPinned.antiCell F.space h.isPinned h'.isPinned (hx := rfl)
      (hy := F.antiPoint_edge (basePoint a) (le_refl (0 : Fin 1)))
      (𝟙 (⟨edgeOf W (basePoint a) 0 0⟩ : HoPoint (h.isPinned.segal 1))) ≫
    unitCell (antiPoint F.space (basePoint a)) (0 : Fin 1).rev
      (F.markAt_antiPoint (markAt_basePoint a))

/-- The comparison of identities is invertible. -/
instance isIso_idCell (a : MarkedBicat h) : IsIso (F.idCell a) :=
  @IsIso.comp_isIso _ _ _ _ _ _ _ (F.isIso_antiCell_id _ _) inferInstance

/-- The comparison of identities reads degenerate edges in image simplices. -/
theorem toArr_unitCell (hi : markAt σ ω i = a.mark) :
    F.toArr le_rfl (unitCell ω i hi) ≫ F.idCell a =
      unitCell (antiPoint F.space ω) i.rev (F.markAt_antiPoint hi) := by
  obtain ⟨κ, hκ⟩ := exists_vertexCell_comp_unitCell (h := h') (F.markAt_antiPoint hi)
    (F.markAt_antiPoint (markAt_basePoint a))
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ hκ)
  refine congrArg (· ≫ _) (((IsPinned.antiCell_comp F.space h.isPinned h'.isPinned _ _).symm.trans
    (congrArg _ (Category.comp_id (obj := HoPoint (h.isPinned.segal 1)) _))).trans ?_)
  have hv : ∀ {N : ℕ} (ω : levelPoint W N) (l : Fin (N + 1)),
      antiPoint F.space (levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ l) ω) =
        levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ l.rev) (antiPoint F.space ω) := fun ω l ↦ by
    rw [levelMap_antiPoint, rev_map_const, Fin.rev_rev]
  apply HoPoint.arrow_injective
  rw [h'.isPinned.cell_zero_eq κ (IsPinned.antiCell F.space h.isPinned h'.isPinned (hv ω i)
    (hv (basePoint a) 0) (h.nonempty_iso_of_mark_eq (hi.trans (markAt_basePoint a).symm)).some.hom)]
  refine (IsPinned.arrow_antiCell F.space h.isPinned h'.isPinned _).trans ?_
  refine (congrArg (HoArrow.map _) (h.isPinned.arrow_face _ _ _ _)).trans (Eq.trans ?_
    ((h'.isPinned.arrow_face _ _ _ _).trans
      (congrArg (HoArrow.map _) (IsPinned.arrow_antiCell F.space h.isPinned h'.isPinned _))).symm)
  refine (HoArrow.map_map _ _ _).trans (Eq.trans (congrArg (HoArrow.map · _) ?_)
    (HoArrow.map_map _ _ _).symm)
  refine Eq.trans ?_ (F.space.naturality (SimplexCategory.σ (0 : Fin 1)).op)
  exact congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ ↦ W.map θ.op ≫ F.space.app (op ⦋1⦌))
    (Subsingleton.elim _ _)

/-- The comparison of composites is natural. -/
theorem cell_horCell {f f' : MarkedArr h a b} {g g' : MarkedArr h b c} (φ : f.point ⟶ f'.point)
    (ψ : g.point ⟶ g'.point) :
    F.cell (horCell φ ψ) ≫ F.compCell f' g' = F.compCell f g ≫ horCell (F.cell ψ) (F.cell φ) := by
  have e : F.cell (horCell φ ψ) = IsPinned.antiCell F.space h.isPinned h'.isPinned (hx := rfl)
      (hy := F.antiPoint_edge (filler f g) (of_decide_eq_true rfl : (0 : Fin 3) ≤ 2))
      (𝟙 (⟨edgeOf W (filler f g) 0 2⟩ : HoPoint (h.isPinned.segal 1))) ≫
        F.toArr (of_decide_eq_true rfl) (horCell φ ψ) :=
    (congrArg _ (Category.id_comp (obj := HoPoint (h.isPinned.segal 1)) _).symm).trans
      (IsPinned.antiCell_comp F.space h.isPinned h'.isPinned _ _)
  refine (congrArg (· ≫ _) e).trans ((Category.assoc _ _ _).trans ?_)
  refine (congrArg (_ ≫ ·) (F.toArr_bracket (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    _ _)).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (_ ≫ ·) (Eq.symm ?_)
  rw [bracket_horCell, toArr_comp, toArr_comp]

/-- The comparison of composites is compatible with the associators. -/
theorem cell_assocIso (f : MarkedArr h a b) (g : MarkedArr h b c) (k : MarkedArr h c d) :
    F.cell (assocIso f g k).hom ≫ F.compCell f (compArr g k) ≫
        horCell (F.compCell g k) (𝟙 (F.arr f).point) ≫
          (assocIso (F.arr k) (F.arr g) (F.arr f)).hom =
      F.compCell (compArr f g) k ≫ horCell (𝟙 (F.arr k).point) (F.compCell f g) := by
  have := F.isIso_toArr (of_decide_eq_true rfl : (0 : Fin 5) ≤ 3) (leftBracketing f g k)
  refine (cancel_epi (F.toArr (of_decide_eq_true rfl) (leftBracketing f g k))).1 ?_
  conv_lhs => rw [← Category.assoc, ← toArr_comp, leftBracketing, bracket_bracket_associator,
    ← Category.assoc, toArr_bracket, ← Category.assoc, bracket_horCell, Category.comp_id,
    toArr_bracket, bracket_bracket_associator]
  conv_rhs => rw [leftBracketing, ← Category.assoc, toArr_bracket, bracket_horCell,
    Category.comp_id, toArr_bracket]

/-- The left unitor becomes the right one. -/
theorem cell_leftUnitorIso (f : MarkedArr h a b) :
    F.cell (leftUnitorIso f).hom = F.compCell (idArr a) f ≫
      horCell (𝟙 (F.arr f).point) (F.idCell a) ≫ (rightUnitorIso (F.arr f)).hom := by
  have := F.isIso_toArr (of_decide_eq_true rfl : (0 : Fin 2) ≤ 1) (leftUnitBracket f)
  refine (cancel_epi (F.toArr (of_decide_eq_true rfl) (leftUnitBracket f))).1 ?_
  rw [← toArr_comp, leftUnitBracket, bracket_leftUnitor, ← Category.assoc, toArr_bracket,
    ← Category.assoc, bracket_horCell, toArr_unitCell, Category.comp_id, bracket_rightUnitor]

/-- The right unitor becomes the left one. -/
theorem cell_rightUnitorIso (f : MarkedArr h a b) :
    F.cell (rightUnitorIso f).hom = F.compCell f (idArr b) ≫
      horCell (F.idCell b) (𝟙 (F.arr f).point) ≫ (leftUnitorIso (F.arr f)).hom := by
  have := F.isIso_toArr (of_decide_eq_true rfl : (0 : Fin 2) ≤ 1) (rightUnitBracket f)
  refine (cancel_epi (F.toArr (of_decide_eq_true rfl) (rightUnitBracket f))).1 ?_
  rw [← toArr_comp, rightUnitBracket, bracket_rightUnitor, ← Category.assoc, toArr_bracket,
    ← Category.assoc, bracket_horCell, toArr_unitCell, Category.comp_id, bracket_leftUnitor]

/-- Images of composites of cells between edges. -/
theorem cell_comp {f g k : MarkedArr h a b} (α : f.point ⟶ g.point) (β : g.point ⟶ k.point) :
    F.cell (α ≫ β) = F.cell α ≫ F.cell β :=
  IsPinned.antiCell_comp F.space h.isPinned h'.isPinned α β

/-- Images of identity cells. -/
theorem cell_id (f : MarkedArr h a b) : F.cell (𝟙 f.point) = 𝟙 (F.arr f).point :=
  IsPinned.antiCell_id F.space h.isPinned h'.isPinned

/-- The image of an invertible cell is invertible. -/
instance isIso_cell {f g : MarkedArr h a b} (α : f.point ⟶ g.point) [IsIso α] :
    IsIso (F.cell α) :=
  IsPinned.isIso_antiCell F.space h.isPinned h'.isPinned α

/-- The comparison of composites is compatible with the inverses of the associators. -/
theorem cell_assocIso_inv (f : MarkedArr h a b) (g : MarkedArr h b c) (k : MarkedArr h c d) :
    F.compCell f (compArr g k) ≫ horCell (F.compCell g k) (𝟙 (F.arr f).point) ≫
        (assocIso (F.arr k) (F.arr g) (F.arr f)).hom =
      F.cell (assocIso f g k).inv ≫ F.compCell (compArr f g) k ≫
        horCell (𝟙 (F.arr k).point) (F.compCell f g) := by
  rw [← cancel_epi (F.cell (assocIso f g k).hom), ← Category.assoc _ (F.cell _), ← F.cell_comp,
    Iso.hom_inv_id, F.cell_id, Category.id_comp]
  exact F.cell_assocIso f g k

section Adjunction

variable {f : MarkedArr h a b} {g : MarkedArr h b a}
  (η : (idArr a).point ⟶ (compArr f g).point) (ε : (compArr g f).point ⟶ (idArr b).point)

/-- The image of a unit. -/
noncomputable def mirrorUnit : (idArr (F.obj a)).point ⟶ (compArr (F.arr g) (F.arr f)).point :=
  inv (F.idCell a) ≫ F.cell η ≫ F.compCell f g

/-- The image of a counit. -/
noncomputable def mirrorCounit : (compArr (F.arr f) (F.arr g)).point ⟶ (idArr (F.obj b)).point :=
  inv (F.compCell g f) ≫ F.cell ε ≫ F.idCell b

/-- The left zigzag of the images is the image of the right one. -/
theorem zigLeft_mirror :
    zigLeft (F.mirrorUnit η) (F.mirrorCounit ε) = F.cell (zigRight η ε) := by
  have h₁ := F.cell_horCell (𝟙 g.point) η
  have h₂ := F.cell_horCell ε (𝟙 g.point)
  rw [F.cell_id] at h₁ h₂
  have hu : horCell (F.idCell a) (𝟙 (F.arr g).point) ≫
      horCell (F.mirrorUnit η) (𝟙 (F.arr g).point) =
        horCell (F.cell η) (𝟙 (F.arr g).point) ≫ horCell (F.compCell f g) (𝟙 _) := by
    rw [horCell_comp, horCell_comp, mirrorUnit, IsIso.hom_inv_id_assoc]
  have hv : horCell (𝟙 (F.arr g).point) (F.compCell g f) ≫
      horCell (𝟙 _) (F.mirrorCounit ε) =
        horCell (𝟙 (F.arr g).point) (F.cell ε) ≫ horCell (𝟙 _) (F.idCell b) := by
    rw [horCell_comp, horCell_comp, mirrorCounit, IsIso.hom_inv_id_assoc]
  rw [← cancel_epi (F.cell (rightUnitorIso g).hom), ← F.cell_comp, zigRight,
    Iso.hom_inv_id_assoc, F.cell_rightUnitorIso, zigLeft]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, F.cell_comp, F.cell_leftUnitorIso]
  rw [reassoc_of% hu, ← reassoc_of% h₁, reassoc_of% (F.cell_assocIso_inv g f g), reassoc_of% hv,
    reassoc_of% h₂]

/-- The right zigzag of the images is the image of the left one. -/
theorem zigRight_mirror :
    zigRight (F.mirrorUnit η) (F.mirrorCounit ε) = F.cell (zigLeft η ε) := by
  have h₁ := F.cell_horCell η (𝟙 f.point)
  have h₂ := F.cell_horCell (𝟙 f.point) ε
  rw [F.cell_id] at h₁ h₂
  have hu : horCell (𝟙 (F.arr f).point) (F.idCell a) ≫
      horCell (𝟙 (F.arr f).point) (F.mirrorUnit η) =
        horCell (𝟙 (F.arr f).point) (F.cell η) ≫ horCell (𝟙 _) (F.compCell f g) := by
    rw [horCell_comp, horCell_comp, mirrorUnit, IsIso.hom_inv_id_assoc]
  have hv : horCell (F.compCell g f) (𝟙 (F.arr f).point) ≫
      horCell (F.mirrorCounit ε) (𝟙 _) =
        horCell (F.cell ε) (𝟙 (F.arr f).point) ≫ horCell (F.idCell b) (𝟙 _) := by
    rw [horCell_comp, horCell_comp, mirrorCounit, IsIso.hom_inv_id_assoc]
  have hα : F.compCell (compArr f g) f ≫ horCell (𝟙 (F.arr f).point) (F.compCell f g) ≫
      (assocIso (F.arr f) (F.arr g) (F.arr f)).inv =
        F.cell (assocIso f g f).hom ≫ F.compCell f (compArr g f) ≫
          horCell (F.compCell g f) (𝟙 (F.arr f).point) := by
    rw [← Category.assoc, ← F.cell_assocIso f g f]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [← cancel_epi (F.cell (leftUnitorIso f).hom), ← F.cell_comp, zigLeft,
    Iso.hom_inv_id_assoc, F.cell_leftUnitorIso, zigRight]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, F.cell_comp, F.cell_rightUnitorIso]
  rw [reassoc_of% hu, ← reassoc_of% h₁, reassoc_of% hα, reassoc_of% hv, reassoc_of% h₂]

end Adjunction

/-- **An adjunction read backwards** is one with the two adjoints exchanged, whose unit is the
image of the unit. -/
theorem exists_adjunction {f : a ⟶ b} {g : b ⟶ a} (adj : Bicategory.Adjunction f g) :
    ∃ adj' : Bicategory.Adjunction (a := F.obj a) (b := F.obj b) (F.arr g) (F.arr f),
      F.idCell a ≫ adj'.unit = F.cell adj.unit ≫ F.compCell f g := by
  obtain ⟨hl, hr⟩ := (triangles_iff adj.unit adj.counit).1 ⟨adj.left_triangle, adj.right_triangle⟩
  obtain ⟨hl', hr'⟩ := (triangles_iff (a := F.obj a) (b := F.obj b) (f := F.arr g) (g := F.arr f)
    (F.mirrorUnit adj.unit) (F.mirrorCounit adj.counit)).2
      ⟨(F.zigLeft_mirror adj.unit adj.counit).trans ((congrArg _ hr).trans (F.cell_id g)),
        (F.zigRight_mirror adj.unit adj.counit).trans ((congrArg _ hl).trans (F.cell_id f))⟩
  exact ⟨⟨_, _, hl', hr'⟩, IsIso.hom_inv_id_assoc (F.idCell a) _⟩

/-- **A unit on a simplex read backwards** is a unit on the image simplex. -/
theorem exists_unit {f : a ⟶ b} {g : b ⟶ a} (adj : Bicategory.Adjunction f g) (hij : i ≤ j)
    (hjk : j ≤ k) (hij' : i' ≤ j') {A : h.isPinned.Cell (edgeOf W ω i j) f.edge}
    {B : h.isPinned.Cell (edgeOf W ω j k) g.edge}
    {φ : h.isPinned.Cell (edgeOf W ω' i' j') (idArr a).edge} [IsIso φ]
    {w : h.isPinned.Cell (edgeOf W ω' i' j') (edgeOf W ω i k)}
    (hw : w ≫ bracket hij hjk A B = φ ≫ adj.unit) :
    ∃ (φ' : h'.isPinned.Cell (edgeOf W' (antiPoint F.space ω') j'.rev i'.rev)
        (idArr (F.obj a)).edge)
      (adj' : Bicategory.Adjunction (a := F.obj a) (b := F.obj b) (F.arr g) (F.arr f)),
      IsIso φ' ∧ F.toEdge hij' (hij.trans hjk) w ≫
        bracket (Fin.rev_le_rev.2 hjk) (Fin.rev_le_rev.2 hij) (F.toArr hjk B) (F.toArr hij A) =
          φ' ≫ adj'.unit := by
  obtain ⟨adj', hu⟩ := F.exists_adjunction adj
  have := F.isIso_toArr hij' φ
  refine ⟨F.toArr hij' φ ≫ F.idCell a, adj', inferInstance, ?_⟩
  rw [← F.toArr_bracket hij hjk A B]
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) ((IsPinned.antiCell_comp F.space h.isPinned h'.isPinned _ _).symm.trans
    ((congrArg _ hw).trans (F.toArr_comp hij' φ adj.unit)))).trans ?_
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hu.symm).trans (Category.assoc _ _ _).symm)

end MirrorMap

end TangleGeneral.Values
