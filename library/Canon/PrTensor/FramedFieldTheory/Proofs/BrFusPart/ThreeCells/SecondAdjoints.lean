/-
Adjoints of adjoints of the 3-morphisms of BrFus inside BrTens.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.ThreeCells.RegularCells
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.ThreeCells.AdjointCells
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.ThreeCells.AdjointLabels
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.ThreeCells.LabelAdjunctions

/-!
# Adjoints of adjoints of 3-morphisms of BrFus

In a space presented as `BrTens` both adjoints of a labelled 3-morphism of `BrFus` are again
labelled 3-morphisms of `BrFus`, so they have adjoints themselves. This is independent of the
space of arrows in which the cell is read.

* `BraidedDualizability.FFT.HasSecondAdjoints`: in every adjunction on a cell the other cell has
  adjoints.
* `BraidedDualizability.FFT.hasSecondAdjoints_threeTop`.
* `BraidedDualizability.FFT.HasSecondAdjoints.of_map`: invariance.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Theorem 5.21.
-/

noncomputable section

universe v u w

open CategoryTheory Bicategory PrTensor Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open HigherCat.Bridge CobordismLow.DimensionTwo.DualPart
open BraidedDualizability.Reading BraidedDualizability.ThreeCells

namespace BraidedDualizability.FFT

/-- In every adjunction cell on a 1-morphism the other 1-morphism has adjoints. -/
def HasSecondAdjoints (Y : SimplicialObject (SimplicialObject SSet.{w})) (f : levelPoint Y 1) :
    Prop :=
  ∀ ω : levelPoint Y 4, AdmitsAdjoints.IsAdjunctionCell Y ω →
    (SSet.π₀.mk (edgeOf Y ω 1 2) = SSet.π₀.mk f → HasAdjointCells Y (edgeOf Y ω 2 3)) ∧
      (SSet.π₀.mk (edgeOf Y ω 2 3) = SSet.π₀.mk f → HasAdjointCells Y (edgeOf Y ω 1 2))

section Pinned

variable {Y : SimplicialObject (SimplicialObject SSet.{w})} {hr : ∀ a, IsSegalSpace (Y.obj a)}
  {hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)} {a b : MarkedBicat (isMarked_pinned hr hc)}

/-- An adjunction cell on the cell under a 1-morphism gives that 1-morphism a right adjoint over
the other edge. -/
theorem exists_rightAdjoint_of_edge (hc₂ : IsCompleteSegalSpace (Y _⦋2⦌)) (F : a ⟶ b)
    {z : levelPoint Y 4} (hz : AdmitsAdjoints.IsAdjunctionCell Y z)
    (e : SSet.π₀.mk (edgeOf Y z 1 2) = SSet.π₀.mk (mapPoint (pinnedι Y) F.edge)) :
    ∃ g : b ⟶ a, SSet.π₀.mk (mapPoint (pinnedι Y) g.edge) = SSet.π₀.mk (edgeOf Y z 2 3) ∧
      Nonempty (F ⊣ g) := by
  obtain ⟨ω, α, β, _, _, η, ε, hω, hω', hd⟩ :=
    CobordismGeneral.Algebras.exists_pinned_adjunction_left hr hc hc₂ hz F.edge e.symm
  obtain ⟨b', a', f, g, hf, hg, ⟨adj⟩⟩ := exists_adjunction (h := isMarked_pinned hr hc) hd
  have ef : SSet.π₀.mk f.edge = SSet.π₀.mk F.edge := hf ▸ hω
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  obtain ⟨a'⟩ := a'
  obtain ⟨b'⟩ := b'
  obtain rfl : b' = a := f.start_eq.symm.trans
    ((IsMarked.mark_eq_of_π₀_eq _ (IsMarked.π₀_levelMap_eq _ ef)).trans F.start_eq)
  obtain rfl : a' = b := f.end_eq.symm.trans
    ((IsMarked.mark_eq_of_π₀_eq _ (IsMarked.π₀_levelMap_eq _ ef)).trans F.end_eq)
  obtain ⟨i⟩ := HoPoint.nonempty_iso_of_π₀_eq
    (hZ := (isMarked_pinned hr hc).isPinned.segal 1) (p := f.point) (q := F.point) ef
  exact ⟨g, hg ▸ hω', ⟨adj.ofIsoLeft (isoOfCell i)⟩⟩

/-- An adjunction cell on the cell under a 1-morphism gives that 1-morphism a left adjoint over
the other edge. -/
theorem exists_leftAdjoint_of_edge (hc₂ : IsCompleteSegalSpace (Y _⦋2⦌)) (F : a ⟶ b)
    {z : levelPoint Y 4} (hz : AdmitsAdjoints.IsAdjunctionCell Y z)
    (e : SSet.π₀.mk (edgeOf Y z 2 3) = SSet.π₀.mk (mapPoint (pinnedι Y) F.edge)) :
    ∃ g : b ⟶ a, SSet.π₀.mk (mapPoint (pinnedι Y) g.edge) = SSet.π₀.mk (edgeOf Y z 1 2) ∧
      Nonempty (g ⊣ F) := by
  obtain ⟨f, g, hg, hf, ⟨adj⟩⟩ := exists_adjunction_of_edge hr hc hc₂ F hz e
  obtain ⟨i⟩ := HoPoint.nonempty_iso_of_π₀_eq
    (hZ := (isMarked_pinned hr hc).isPinned.segal 1) (p := g.point) (q := F.point) hg
  exact ⟨f, hf, ⟨adj.ofIsoRight (isoOfCell i)⟩⟩

end Pinned

section Arrows

variable {n : ℕ} {V : NUpleSimplicialSpace.{w} (n + 2)} (hV : IsCompleteNFoldSegal V)
  {x y : V.Obj}

/-- Second adjoints from the adjoints of all adjoints in the homotopy bicategory. -/
theorem hasSecondAdjoints_cellOfArrow (g : (V.homSpace x y).Obj)
    (hr : ∀ G : markedObj hV y ⟶ markedObj hV x,
      Nonempty ((markedHom hV x y).obj (hoCat.mk g) ⊣ G) →
        (∃ H, Nonempty (G ⊣ H)) ∧ ∃ H, Nonempty (H ⊣ G))
    (hl : ∀ G : markedObj hV y ⟶ markedObj hV x,
      Nonempty (G ⊣ (markedHom hV x y).obj (hoCat.mk g)) →
        (∃ H, Nonempty (G ⊣ H)) ∧ ∃ H, Nonempty (H ⊣ G)) :
    HasSecondAdjoints (V.cells 1) (cellOfArrow g) := by
  intro ω hω
  have eF := congrArg SSet.π₀.mk (mapPoint_pinnedι_markedHom hV g)
  have hrow : ∀ a, IsSegalSpace ((V.cells 1).obj a) := fun a =>
    hV.1.1.isSegalSpace_cells_row (by omega) a
  have hcol : ∀ b, IsSegalSpace (V.cells 1 ⋙ (evaluation _ _).obj b) := fun b =>
    hV.1.1.isSegalSpace_cells_column one_pos (by omega) b
  constructor
  · intro e
    obtain ⟨G, hG, hadj⟩ := exists_rightAdjoint_of_edge (hr := hrow) (hc := hcol)
      (isCompleteSegalSpace_oneCells_two hV)
      ((markedHom hV x y).obj (hoCat.mk g)) hω (e.trans eF.symm)
    exact hasAdjointCells_pinnedι_of_adjunctions
      (hrows := hrow) (hcols := hcol) (f := G) hG (hr G hadj).1 (hr G hadj).2
  · intro e
    obtain ⟨G, hG, hadj⟩ := exists_leftAdjoint_of_edge (hr := hrow) (hc := hcol)
      (isCompleteSegalSpace_oneCells_two hV)
      ((markedHom hV x y).obj (hoCat.mk g)) hω (e.trans eF.symm)
    exact hasAdjointCells_pinnedι_of_adjunctions
      (hrows := hrow) (hcols := hcol) (f := G) hG (hl G hadj).1 (hl G hadj).2

end Arrows

/-- The same, at a named length of indices. -/
theorem hasSecondAdjoints_cellOfArrowTwo {V : NUpleSimplicialSpace.{w} 2}
    (hV : IsCompleteNFoldSegal V) {x y : V.Obj} (g : (V.homSpace x y).Obj)
    (hr : ∀ G : markedObj (n := 0) hV y ⟶ markedObj (n := 0) hV x,
      Nonempty ((markedHom (n := 0) hV x y).obj (hoCat.mk g) ⊣ G) →
        (∃ H, Nonempty (G ⊣ H)) ∧ ∃ H, Nonempty (H ⊣ G))
    (hl : ∀ G : markedObj (n := 0) hV y ⟶ markedObj (n := 0) hV x,
      Nonempty (G ⊣ (markedHom (n := 0) hV x y).obj (hoCat.mk g)) →
        (∃ H, Nonempty (G ⊣ H)) ∧ ∃ H, Nonempty (H ⊣ G)) :
    HasSecondAdjoints (V.cells 1) (cellOfArrowTwo g) :=
  hasSecondAdjoints_cellOfArrow hV g hr hl

/-- Second adjoints of the cell of a labelled 3-morphism from those of its image. -/
theorem hasSecondAdjoints_threeCell {k : Type u} [Field k] {S : SubBrTens k}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} (P : BrTensPresentation S A) {X Y : S.Obj}
    {C D : S.One X Y} {M N : S.Two C D} (f : S.Three M N)
    (hr : ∀ G, Nonempty (labelImage P f ⊣ G) → (∃ H, Nonempty (G ⊣ H)) ∧ ∃ H, Nonempty (H ⊣ G))
    (hl : ∀ G, Nonempty (G ⊣ labelImage P f) → (∃ H, Nonempty (G ⊣ H)) ∧ ∃ H, Nonempty (H ⊣ G)) :
    HasSecondAdjoints _ (threeCell P f) :=
  hasSecondAdjoints_cellOfArrowTwo (isComplete_twoHom P C D) (P.three f) hr hl

variable {k : Type u} [Field k] [CharZero k] {S : SubBrTens k}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} (P : BrTensPresentation (⊤ : SubBrTens k) A)
  (hS : S.IsBrFus) {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D}

include hS

/-- An adjoint of a labelled 3-morphism of `BrFus` has both adjoints. -/
theorem exists_adjunctions_of_iso_threeTop
    {G : (threeComparison P (oneTop C) (oneTop D)).obj (P.two (twoTop N)) ⟶
      (threeComparison P (oneTop C) (oneTop D)).obj (P.two (twoTop M))}
    (g : S.Three N M) (e : labelImage P (threeTop g) ≅ G) :
    (∃ H, Nonempty (G ⊣ H)) ∧ ∃ H, Nonempty (H ⊣ G) := by
  obtain ⟨⟨R, ⟨r⟩⟩, ⟨L, ⟨l⟩⟩⟩ :=
    exists_adjunctions_threeLabel P (threeTop g) (hasAdjointCells_threeTop P hS g)
  let T := (threeLabels P (oneTop C) (oneTop D)).transportData
    (threeComparison P (oneTop C) (oneTop D))
  exact ⟨⟨_, ⟨(T.mapAdjunction r).ofIsoLeft e⟩⟩, ⟨_, ⟨(T.mapAdjunction l).ofIsoRight e⟩⟩⟩

/-- **The adjoints of a labelled 3-morphism of `BrFus` have adjoints.** -/
theorem hasSecondAdjoints_threeTop (f : S.Three M N) :
    HasSecondAdjoints _ (threeCell P (threeTop f)) := by
  let K := threeComparison P (oneTop C) (oneTop D)
  let T := (threeLabels P (oneTop C) (oneTop D)).transportData K
  refine hasSecondAdjoints_threeCell P (threeTop f) (fun G hG => ?_) (fun G hG => ?_)
  · obtain ⟨g₁, ⟨e₁⟩⟩ := exists_iso_labelImage P (M := twoTop N) (N := twoTop M) G
    obtain ⟨R⟩ := hG
    obtain ⟨g, ⟨i⟩⟩ := exists_iso_topHom_of_adjunction_right K hS f
      (T.liftAdjunction (a := ⟨twoTop M⟩) (b := ⟨twoTop N⟩) (f := threeTop f) (g := g₁)
        (R.ofIsoRight e₁.symm))
    exact exists_adjunctions_of_iso_threeTop P hS g
      (((T.map ⟨twoTop N⟩ ⟨twoTop M⟩).mapIso i).symm ≪≫ e₁)
  · obtain ⟨g₁, ⟨e₁⟩⟩ := exists_iso_labelImage P (M := twoTop N) (N := twoTop M) G
    obtain ⟨L⟩ := hG
    obtain ⟨g, ⟨i⟩⟩ := exists_iso_topHom_of_adjunction_left K hS f
      (T.liftAdjunction (a := ⟨twoTop N⟩) (b := ⟨twoTop M⟩) (f := g₁) (g := threeTop f)
        (L.ofIsoLeft e₁.symm))
    exact exists_adjunctions_of_iso_threeTop P hS g
      (((T.map ⟨twoTop N⟩ ⟨twoTop M⟩).mapIso i).symm ≪≫ e₁)

omit hS

section Invariance

variable {Y Y' : SimplicialObject (SimplicialObject SSet.{w})} (φ : Y ⟶ Y')
  (hY : ∀ a b, SSet.KanComplex ((Y.obj a).obj b))
  (hY' : ∀ a b, SSet.KanComplex ((Y'.obj a).obj b))
  (hφ : ∀ a b, IsWeakEquivalence ((φ.app a).app b))

include hY hY' hφ

/-- Levelwise weak equivalences reflect second adjoints. -/
theorem HasSecondAdjoints.of_map {f : levelPoint Y 1}
    (h : HasSecondAdjoints Y' (mapPoint φ f)) : HasSecondAdjoints Y f := by
  intro ω hω
  have key : ∀ (a b : Fin 5), SSet.π₀.mk (edgeOf Y ω a b) = SSet.π₀.mk f →
      SSet.π₀.mk (edgeOf Y' (mapPoint φ ω) a b) = SSet.π₀.mk (mapPoint φ f) := fun a b e =>
    (π₀_mk_edgeOf_map φ ω a b).trans ((congrArg (SSet.mapπ₀ _) e).trans (SSet.mapπ₀_mk _ _))
  have H := h (mapPoint φ ω) (UnitCounitCell.map φ hω)
  constructor
  · intro e
    refine HasAdjointCells.of_map φ hY hY' hφ ?_
    rw [← edgeOf_map]
    exact H.1 (key 1 2 e)
  · intro e
    refine HasAdjointCells.of_map φ hY hY' hφ ?_
    rw [← edgeOf_map]
    exact H.2 (key 2 3 e)

/-- Levelwise weak equivalences preserve second adjoints. -/
theorem HasSecondAdjoints.map {f : levelPoint Y 1} (h : HasSecondAdjoints Y f) :
    HasSecondAdjoints Y' (mapPoint φ f) := by
  intro ω' hω'
  obtain ⟨c, hc⟩ := (hφ (op ⦋4⦌) (op ⦋0⦌)).bijective_mapπ₀.2 (SSet.π₀.mk ω')
  obtain ⟨ω, rfl⟩ := SSet.π₀.mk_surjective c
  rw [SSet.mapπ₀_mk] at hc
  have hω : AdmitsAdjoints.IsAdjunctionCell Y ω :=
    AdmitsAdjoints.IsAdjunctionCell.of_map φ hY hY' hφ (isAdjunctionCell_of_π₀_eq hY' hc.symm hω')
  have edge : ∀ a b : Fin 5, SSet.π₀.mk (edgeOf Y' ω' a b) =
      SSet.mapπ₀ ((φ.app (op ⦋1⦌)).app (op ⦋0⦌)) (SSet.π₀.mk (edgeOf Y ω a b)) := fun a b =>
    (((SSet.mapπ₀_mk _ _).symm.trans (congrArg (SSet.mapπ₀
      ((Y'.map (SimplexCategory.mkOfLe a (a ⊔ b) le_sup_left).op).app (op ⦋0⦌))) hc)).trans
        (SSet.mapπ₀_mk _ _)).symm.trans (π₀_mk_edgeOf_map φ ω a b)
  have back : ∀ a b : Fin 5, SSet.π₀.mk (edgeOf Y' ω' a b) = SSet.π₀.mk (mapPoint φ f) →
      SSet.π₀.mk (edgeOf Y ω a b) = SSet.π₀.mk f := fun a b e =>
    (hφ (op ⦋1⦌) (op ⦋0⦌)).bijective_mapπ₀.1
      ((edge a b).symm.trans (e.trans (SSet.mapπ₀_mk _ _).symm))
  have fwd : ∀ a b : Fin 5, HasAdjointCells Y (edgeOf Y ω a b) →
      HasAdjointCells Y' (edgeOf Y' ω' a b) := fun a b H =>
    (H.map φ).congr (((edge a b).trans (SSet.mapπ₀_mk _ _)).symm)
  exact ⟨fun e => fwd 2 3 ((h ω hω).1 (back 1 2 e)), fun e => fwd 1 2 ((h ω hω).2 (back 2 3 e))⟩

end Invariance

/-- Second adjoints only depend on the path component. -/
theorem HasSecondAdjoints.congr {Y : SimplicialObject (SimplicialObject SSet.{w})}
    {f f' : levelPoint Y 1} (e : SSet.π₀.mk f = SSet.π₀.mk f') (h : HasSecondAdjoints Y f) :
    HasSecondAdjoints Y f' :=
  fun ω hω => ⟨fun e' => (h ω hω).1 (e'.trans e.symm), fun e' => (h ω hω).2 (e'.trans e.symm)⟩

end BraidedDualizability.FFT

end
