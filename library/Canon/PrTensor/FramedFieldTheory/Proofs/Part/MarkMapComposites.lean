/-
The comparison cells of a map of marked spaces in marked simplices.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.MarkedComposites

/-!
# Comparison cells in marked simplices

The comparison of a map of marked spaces at a composite is the bracket of the image of the chosen
triangle followed by the images of the cells from its sides, and at an identity the cell from the
image of a degenerate edge. In a marked simplex over the image these give the composite and the
identity pointings.

* `BraidedDualizability.FFT.compCell_eq_bracket`
* `BraidedDualizability.FFT.PointedSimplex.exists_unit_pointing`
* `BraidedDualizability.FFT.idCell_arrow`
* `BraidedDualizability.FFT.exists_composite_filler_pointing`
-/

universe u

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace BraidedDualizability.FFT

variable {W W' : SimplicialObject (SimplicialObject SSet.{u})} {S S' : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {σ' : W' _⦋0⦌ ⟶ discreteSpace S'} {h : IsMarked σ}
  {h' : IsMarked σ'} (F : MarkMap h h') {a b c : MarkedBicat h}

/-- An equality of points has the arrow of an identity. -/
theorem arrow_eqToHom {Z : SimplicialObject SSet.{u}} {hZ : IsSegalSpace Z} {x y : HoPoint hZ}
    (e : x = y) : HoPoint.arrow (eqToHom e) = HoPoint.arrow (𝟙 x) := by
  subst e
  rfl

/-- The comparison at a composite, through the sides of the chosen triangle. -/
theorem compCell_eq_bracket (f : a ⟶ b) (g : b ⟶ c) {f' : a ⟶ b} {g' : b ⟶ c}
    (hf : f'.edge = edgeOf W (filler f g) 0 1) (hg : g'.edge = edgeOf W (filler f g) 1 2)
    (φ : f'.point ⟶ f.point) (ψ : g'.point ⟶ g.point)
    (hφ : eqToHom (congrArg HoPoint.mk hf.symm) ≫ φ = (fillerFirst f g).hom)
    (hψ : eqToHom (congrArg HoPoint.mk hg.symm) ≫ ψ = (fillerSecond f g).hom) :
    F.compCell f g = F.sideCell (filler f g) 0 2 ≫
      bracket (ω := mapPoint F.space (filler f g)) (i := 0) (j := 1) (k := 2) (by decide)
        (by decide) (F.toArr (f := f') (eqToHom (congrArg HoPoint.mk hf.symm)))
        (F.toArr (f := g') (eqToHom (congrArg HoPoint.mk hg.symm))) ≫
      horCell (F.cell φ) (F.cell ψ) := by
  rw [bracket_horCell, ← MarkMap.toArr_comp, ← MarkMap.toArr_comp, hφ, hψ]
  rfl

/-- The comparison at an identity has the arrow of the cell from the image of the chosen
degenerate edge. -/
theorem idCell_arrow (a : MarkedBicat h) :
    HoPoint.arrow (F.idCell a) = HoPoint.arrow
      (unitCell (mapPoint F.space (basePoint a)) 0 (F.markAt_mapPoint (markAt_basePoint a))) := by
  refine Eq.trans (congrArg HoPoint.arrow (congrArg (· ≫ _) ?_))
    (arrow_eqToHom_comp (congrArg HoPoint.mk (IsPinned.mapPoint_edgeOf F.space _ 0 0)) _)
  exact mapCell_one _ _ _ _ _

/-- The pointing of the degenerate edge of a marked vertex is the unit pointing moved along the
cell of the vertex. -/
theorem PointedSimplex.exists_unit_pointing (P : PointedSimplex h 0) (y : P.chain.Marking)
    {p : a ⟶ b} (hp : p.edge = P.point 0) :
    ∃ (hb : markAt σ P.simplex 0 = b.mark) (f₁ : b ⟶ b) (c : 𝟙 b ≅ f₁),
      f₁.edge = edgeOf W P.simplex 0 0 ∧
        HoPoint.arrow ((ρ_ p).inv ≫ p ◁ c.hom) = HoPoint.arrow (y.pointing 0 0 le_rfl) ∧
        HoPoint.arrow c.inv = HoPoint.arrow (unitCell P.simplex 0 hb) := by
  obtain rfl : (⟨P.base⟩ : MarkedBicat h) = a := congrArg MarkedBicat.mk
    ((P.point_start 0).symm.trans
      ((congrArg (fun t => markOf σ (startOf t)) hp.symm).trans p.start_eq))
  obtain rfl : (⟨markAt σ P.simplex 0⟩ : MarkedBicat h) = b := congrArg MarkedBicat.mk
    ((P.point_end 0).symm.trans
      ((congrArg (fun t => markOf σ (endOf t)) hp.symm).trans p.end_eq))
  obtain rfl : p = P.chain.point 0 := markedArr_ext hp
  exact ⟨rfl, P.chain.arr 0 0 le_rfl, isoOfCell (P.chain.unit 0), rfl,
    congrArg HoPoint.arrow (y.pointing_unit 0).symm, rfl⟩

/-- In a marked simplex over the image of the chosen triangle the pointing of the long side is
the composite pointing of the sides, moved along an identification through which the comparison
at the composite factors. -/
theorem exists_composite_filler_pointing {a' : MarkedBicat h'} {P : PointedSimplex h' 2}
    (y : P.chain.Marking)
    (f : a ⟶ b) (g : b ⟶ c) (hP : P.simplex = mapPoint F.space (filler f g))
    {f' : a ⟶ b} {g' : b ⟶ c} (hf : f'.edge = edgeOf W (filler f g) 0 1)
    (hg : g'.edge = edgeOf W (filler f g) 1 2) (φ : f' ⟶ f) (ψ : g' ⟶ g)
    (hφ : eqToHom (congrArg HoPoint.mk hf.symm) ≫ φ = (fillerFirst f g).hom)
    (hψ : eqToHom (congrArg HoPoint.mk hg.symm) ≫ ψ = (fillerSecond f g).hom)
    {p : a' ⟶ F.obj a} {q : a' ⟶ F.obj b} {r : a' ⟶ F.obj c} (hp : p.edge = P.point 0)
    (hq : q.edge = P.point 1) (hr : r.edge = P.point 2)
    {π : q ⟶ p ≫ F.pseudofunctor.map f'} {ρ : r ⟶ q ≫ F.pseudofunctor.map g'}
    (hπ : HoPoint.arrow π = HoPoint.arrow (y.pointing 0 1 (by decide)))
    (hρ : HoPoint.arrow ρ = HoPoint.arrow (y.pointing 1 2 (by decide))) :
    ∃ e : F.pseudofunctor.map f' ≫ F.pseudofunctor.map g' ≅ F.pseudofunctor.map (f ≫ g),
      HoPoint.arrow (ρ ≫ π ▷ F.pseudofunctor.map g' ≫ (α_ p _ _).hom ≫ p ◁ e.hom) =
          HoPoint.arrow (y.pointing 0 2 (by decide)) ∧
        e.hom ≫ (F.pseudofunctor.mapComp f g).hom =
          F.pseudofunctor.map₂ φ ▷ F.pseudofunctor.map g' ≫
            F.pseudofunctor.map f ◁ F.pseudofunctor.map₂ ψ := by
  obtain ⟨s, base, point, h₁, h₂⟩ := P
  subst hP
  let ω := filler f g
  obtain ⟨f₁, e, he, hc, hb⟩ := PointedSimplex.exists_chain_eq _ y hp hq hr
    ((congrArg (mapPoint F.space) hf).trans (IsPinned.mapPoint_edgeOf F.space ω 0 1))
    ((congrArg (mapPoint F.space) hg).trans (IsPinned.mapPoint_edgeOf F.space ω 1 2)) hπ hρ
  obtain rfl : f₁ = F.pseudofunctor.map (f ≫ g) :=
    markedArr_ext (he.trans (IsPinned.mapPoint_edgeOf F.space ω 0 2).symm)
  refine ⟨e, hc, ?_⟩
  have hα := hb (F.toArr (f := f') (eqToHom (congrArg HoPoint.mk hf.symm)))
    (F.toArr (f := g') (eqToHom (congrArg HoPoint.mk hg.symm))) ?_ ?_
  · have hcomp : (F.pseudofunctor.mapComp f g).hom =
        e.inv ≫ horCell (F.cell φ) (F.cell ψ) := by
      refine (compCell_eq_bracket F f g hf hg φ ψ hφ hψ).trans ?_
      refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (HoPoint.arrow_injective ?_))
      refine Eq.trans ?_ hα
      refine Eq.trans (congrArg HoPoint.arrow (congrArg (· ≫ _) ?_))
        (arrow_eqToHom_comp (congrArg HoPoint.mk (IsPinned.mapPoint_edgeOf F.space ω 0 2)) _)
      exact mapCell_one _ _ _ _ _
    refine ((congrArg (e.hom ≫ ·) hcomp).trans (e.hom_inv_id_assoc _)).trans ?_
    exact ((horCell_comp _ _ _ _).trans
      (congrArg₂ horCell (Category.comp_id _) (Category.id_comp _))).symm
  · refine (IsPinned.arrow_mapCell _ _ _ _).trans ?_
    rw [arrow_eqToHom, HoPoint.arrow_id, HoArrow.map_id_arrow, HoPoint.arrow_id]
    exact congrArg HoArrow.id (IsPinned.mapPoint_edgeOf F.space ω 0 1)
  · refine (IsPinned.arrow_mapCell _ _ _ _).trans ?_
    rw [arrow_eqToHom, HoPoint.arrow_id, HoArrow.map_id_arrow, HoPoint.arrow_id]
    exact congrArg HoArrow.id (IsPinned.mapPoint_edgeOf F.space ω 1 2)

end BraidedDualizability.FFT

end
