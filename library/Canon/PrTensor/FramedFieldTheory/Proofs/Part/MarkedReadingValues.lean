/-
The values of the reading of the marked part.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.PathSquare
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.EdgeClass
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.MarkedReading
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PointReadingFull

/-!
# The values of the reading of the marked part

An object is read as the pinned edge of its new object, and a morphism, up to isomorphisms of
arrows, as the value of any marked simplex in the component of the marking of its edge. The
reading is full, and faithful when the reading of the fixed rows is.

## Main definitions and results

* `BraidedDualizability.FFT.nonempty_arrow_iso_of_edgeClass_eq`
* `BraidedDualizability.FramedPart.markedLabel`, `point_obj_markedReading`
* `BraidedDualizability.FramedPart.nonempty_iso_markedReading`: the values of morphisms.
* `BraidedDualizability.FramedPart.full_markedReading`, `faithful_markedReading`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart
open HigherCat.HoPoint (arrow)

noncomputable section

namespace BraidedDualizability.FFT

variable {Z : SimplicialObject SSet.{u}} {hZ : IsSegalSpace Z}

/-- The morphisms of two edges in one component are isomorphic. -/
theorem nonempty_arrow_iso_edgeHom {a b : (Z _⦋1⦌) _⦋0⦌} (h : SSet.π₀.mk a = SSet.π₀.mk b)
    {p q p' q' : HoPoint hZ} (hs : edgeSource Z a = p.point) (ht : edgeTarget Z a = q.point)
    (hs' : edgeSource Z b = p'.point) (ht' : edgeTarget Z b = q'.point) :
    Nonempty (Arrow.mk (HoPoint.edgeHom a hs ht) ≅ Arrow.mk (HoPoint.edgeHom b hs' ht')) := by
  have := hZ.1 0
  have := hZ.1 1
  obtain ⟨γ⟩ := nonempty_edge_of_π₀_mk_eq _ h
  let E : Δ[1] ⟶ Z _⦋1⦌ := SSet.yonedaEquiv.symm γ.edge
  have hE₀ : intervalVertex 0 ≫ E = SSet.const a := intervalVertex_zero_comp_edge γ
  have hE₁ : intervalVertex 1 ≫ E = SSet.const b := intervalVertex_one_comp_edge γ
  let f : Fin 2 → (Z _⦋1⦌ ⟶ Z _⦋0⦌) := fun v => Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op
  have hend : ∀ (v i : Fin 2) {e : (Z _⦋1⦌) _⦋0⦌}, intervalVertex i ≫ E = SSet.const e →
      pathEnd (E ≫ f v) i = (f v).app (op ⦋0⦌) e := fun v i e he => by
    rw [pathEnd, ← Category.assoc, he, SSet.const_comp, SSet.yonedaEquiv_const]
  obtain ⟨u, hu, hu'⟩ := HoPoint.exists_isPath (hZ := hZ) (pathArrow (E ≫ f 0))
    (p := p) (q := p') ((hend 0 0 hE₀).trans hs) ((hend 0 1 hE₁).trans hs')
  obtain ⟨v, hv, hv'⟩ := HoPoint.exists_isPath (hZ := hZ) (pathArrow (E ≫ f 1))
    (p := q) (q := q') ((hend 1 0 hE₀).trans ht) ((hend 1 1 hE₁).trans ht')
  have := hu'.isIso
  have := hv'.isIso
  exact ⟨Arrow.isoMk (asIso u) (asIso v)
      (HoPoint.comp_eq_comp_of_edgePath E hE₀ hE₁ (E ≫ f 0) (E ≫ f 1)
    rfl rfl _ (HoPoint.arrow_edgeHom _ _ _) _ (HoPoint.arrow_edgeHom _ _ _) u hu v hv).symm⟩

/-- **Morphisms with edges in one component are isomorphic arrows.** -/
theorem nonempty_arrow_iso_of_edgeClass_eq {p q p' q' : HoPoint hZ} {f : p ⟶ q} {g : p' ⟶ q'}
    (h : (arrow f).edgeClass = (arrow g).edgeClass) :
    Nonempty (Arrow.mk f ≅ Arrow.mk g) := by
  obtain ⟨a, s, t, hs, ht, i, j, hi, hj, ha, hf⟩ := exists_edge_between_isos f
  obtain ⟨b, s', t', hs', ht', i', j', hi', hj', hb, hg⟩ := exists_edge_between_isos g
  obtain ⟨e⟩ := nonempty_arrow_iso_edgeHom (ha.trans (h.trans hb.symm)) hs ht hs' ht'
  refine ⟨(Arrow.isoMk (asIso i) (asIso j).symm ?_ : Arrow.mk f ≅ Arrow.mk _) ≪≫ e ≪≫
    (Arrow.isoMk (asIso i') (asIso j').symm ?_ : Arrow.mk g ≅ Arrow.mk _).symm⟩
  · simp [hf]
  · simp [hg]

/-- The functor of a map moves the edge class of a morphism along the map. -/
theorem edgeClass_arrow_map {Z' : SimplicialObject SSet.{u}} {hZ' : IsSegalSpace Z'} (φ : Z ⟶ Z')
    {p q : HoPoint hZ} (c : p ⟶ q) :
    (arrow ((HoPoint.map (hZ' := hZ') φ).map c)).edgeClass =
      SSet.mapπ₀ (φ.app (op ⦋1⦌)) (arrow c).edgeClass :=
  (SSet.mapπ₀_comp_apply (mapSpace.map φ p.point q.point) _ c).symm.trans
    ((congrArg (fun k => SSet.mapπ₀ k c) (hoPullback.map_fst _ _ _ _ _)).trans
      (SSet.mapπ₀_comp_apply _ _ c))

/-- A functor with a full and faithful right inverse reflects isomorphisms of arrows. -/
theorem nonempty_iso_of_map_iso {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    [F.Full] [F.Faithful] {a b : Arrow C} (h : Nonempty (F.mapArrow.obj a ≅ F.mapArrow.obj b)) :
    Nonempty (a ≅ b) := by
  obtain ⟨e⟩ := h
  refine ⟨Arrow.isoMk (F.preimageIso (Arrow.leftFunc.mapIso e))
    (F.preimageIso (Arrow.rightFunc.mapIso e)) (F.map_injective ?_)⟩
  rw [Functor.map_comp, Functor.map_comp]
  exact (congrArg (· ≫ F.map b.hom) (F.map_preimage _)).trans
    ((Arrow.w e.hom).trans (congrArg (F.map a.hom ≫ ·) (F.map_preimage _).symm))

end BraidedDualizability.FFT

namespace BraidedDualizability.FramedPart

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {e : (A.obj (0 : ℕ)).Obj}
  {Q : SegalGamma ⥤ SSet.{u}} {τ : Q ⟶ pointFibre A e} {hA : ∀ m, IsNUpleSegal (A.obj m)}
  {m : SegalGamma} [SSet.KanComplex (Q.obj m)] {hC : IsSegalSpace (markedLine (τ := τ) hA m)}

/-- The new object of an object of the first direction. -/
abbrev markedLabel (b : HoPoint hC) : (Q.obj m) _⦋0⦌ :=
  repointedObject (rowCell ((rowFunctor hA m hC).obj b).point.1) (0 : Fin 1)

/-- The fixed vertex of an object lies over it. -/
theorem fixedι_toFixedRow (p : HoPoint (isSegalSpace_readingRow hA m hC)) :
    (fixedFunctor hA m hC).obj ((toFixedRow hA m hC).obj p) = p :=
  FFT.obj_objectOver (fixedFunctor hA m hC) (bijective_obj_fixedFunctor hA m hC) p

/-- The new object of a fixed vertex is that of the marking below it. -/
theorem fixedLabel_toFixedRow (p : HoPoint (isSegalSpace_readingRow hA m hC)) :
    fixedLabel ((toFixedRow hA m hC).obj p).point 0 =
      repointedObject (rowCell p.point.1) (0 : Fin 1) :=
  congrArg (fun q : HoPoint (isSegalSpace_readingRow hA m hC) =>
    repointedObject (rowCell q.point.1) (0 : Fin 1)) (fixedι_toFixedRow p)

/-- **An object is read as the edge of its new object.** -/
theorem point_obj_markedReading (b : HoPoint hC) :
    ((markedReading hA m hC).obj b).point.edge =
      pointEdge ((τ.app m).app (op ⦋0⦌) (markedLabel b)) :=
  (point_obj_pointEdgeFunctor ((toFixedRow hA m hC).obj ((rowFunctor hA m hC).obj b)).point).trans
    (congrArg (fun q : (Q.obj m) _⦋0⦌ => pointEdge ((τ.app m).app (op ⦋0⦌) q))
      (fixedLabel_toFixedRow ((rowFunctor hA m hC).obj b)))

/-- A morphism of the fixed row is read as the value of its edge. -/
theorem mapArrow_pointReading (hR : IsSegalSpace (readingRow (τ := τ) hA m))
    {p q : HoPoint (isSegalSpace_fixedRow (τ := τ) hA m hR)} (c : p ⟶ q)
    {w : ((fixedRow (τ := τ) hA m) _⦋1⦌) _⦋0⦌} (hc : (arrow c).edgeClass = SSet.π₀.mk w) :
    (pointReading hA m hR).mapArrow.obj (Arrow.mk c) =
      valueArrowAt (((fixedι (rowLabels hA m)).app _).app _ w).1
        (((fixedι (rowLabels hA m)).app _).app _ w).2 (Fin.zero_le (1 : Fin 2)) :=
  ((pointEdgeFunctor hA m).mk_map c).trans
    ((congrArg (pointEdgeFunctor hA m).arrow hc).trans (arrow_pointEdgeFunctor hA m w))

/-- Every vertex of the fixed row at `⦋1⦌` is the edge of a morphism, and so is its image. -/
theorem exists_fixed_hom (w : ((fixedRow (τ := τ) hA m) _⦋1⦌) _⦋0⦌) :
    ∃ (p q : HoPoint (isSegalSpace_fixedRow (τ := τ) hA m (isSegalSpace_readingRow hA m hC)))
      (c : p ⟶ q), (arrow c).edgeClass = SSet.π₀.mk w ∧
        (arrow ((fixedFunctor hA m hC).map c)).edgeClass =
          SSet.π₀.mk (((fixedι (rowLabels hA m)).app _).app _ w) := by
  obtain ⟨c, hc⟩ := FFT.EdgeFunctor.exists_hom_fst_eq
    (hW := isSegalSpace_fixedRow (τ := τ) hA m (isSegalSpace_readingRow hA m hC))
    ⟨((fixedRow hA m).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) w⟩
    ⟨((fixedRow hA m).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) w⟩
    (SSet.π₀.mk w) (SSet.mapπ₀_mk _ _) (SSet.mapπ₀_mk _ _)
  exact ⟨_, _, c, hc, (FFT.edgeClass_arrow_map _ c).trans
    ((congrArg (SSet.mapπ₀ _) hc).trans (SSet.mapπ₀_mk _ _))⟩

/-- A morphism of the fixed row is isomorphic to the one over a morphism of the row in the same
component. -/
theorem nonempty_iso_toFixedRow {p q : HoPoint (isSegalSpace_readingRow (τ := τ) hA m hC)}
    (ψ : p ⟶ q)
    {p' q' : HoPoint (isSegalSpace_fixedRow (τ := τ) hA m (isSegalSpace_readingRow hA m hC))}
    (c : p' ⟶ q') (h : (arrow ψ).edgeClass = (arrow ((fixedFunctor hA m hC).map c)).edgeClass) :
    Nonempty (Arrow.mk ((toFixedRow hA m hC).map ψ) ≅ Arrow.mk c) := by
  have hcomp : Arrow.mk ((fixedFunctor hA m hC).map ((toFixedRow hA m hC).map ψ)) = Arrow.mk ψ :=
    congrArg (fun G : HoPoint (isSegalSpace_readingRow (τ := τ) hA m hC) ⥤ _ =>
      G.mapArrow.obj (Arrow.mk ψ))
      (FFT.inverseOfBijective_comp (fixedFunctor hA m hC) (bijective_obj_fixedFunctor hA m hC)
        (bijective_map_fixedFunctor hA m hC))
  obtain ⟨i⟩ := FFT.nonempty_arrow_iso_of_edgeClass_eq h
  have : (fixedFunctor hA m hC).Full :=
    ⟨fun {p q} => (bijective_map_fixedFunctor hA m hC p q).2⟩
  have : (fixedFunctor hA m hC).Faithful :=
    ⟨fun {p q} _ _ e => (bijective_map_fixedFunctor hA m hC p q).1 e⟩
  exact FFT.nonempty_iso_of_map_iso (fixedFunctor hA m hC) ⟨eqToIso hcomp ≪≫ i⟩

/-- The reading of a morphism goes through the fixed row. -/
theorem mk_map_markedReading {b b' : HoPoint hC} (φ : b ⟶ b') :
    Arrow.mk ((markedReading hA m hC).map φ) =
      (pointReading hA m (isSegalSpace_readingRow hA m hC)).mapArrow.obj
        (Arrow.mk ((toFixedRow hA m hC).map ((rowFunctor hA m hC).map φ))) := by
  unfold markedReading
  rfl

/-- **A morphism is read as the value of any marked simplex in the component of the marking of
its edge.** -/
theorem nonempty_iso_markedReading {b b' : HoPoint hC} (φ : b ⟶ b')
    (s : ((readingRow (τ := τ) hA m) _⦋1⦌) _⦋0⦌)
    (h : (arrow ((rowFunctor hA m hC).map φ)).edgeClass = SSet.π₀.mk s) :
    Nonempty (Arrow.mk ((markedReading hA m hC).map φ) ≅
      valueArrowAt s.1 s.2 (Fin.zero_le (1 : Fin 2))) := by
  obtain ⟨w, rfl⟩ := app_fixedι_surjective (d := rowLabels (τ := τ) hA m) (op ⦋1⦌) s
  obtain ⟨p, q, c, hc, hc'⟩ := exists_fixed_hom (hC := hC) w
  obtain ⟨j⟩ := nonempty_iso_toFixedRow ((rowFunctor hA m hC).map φ) c (h.trans hc'.symm)
  exact ⟨eqToIso (mk_map_markedReading φ) ≪≫
    (pointReading hA m (isSegalSpace_readingRow hA m hC)).mapArrow.mapIso j ≪≫
    eqToIso (mapArrow_pointReading (isSegalSpace_readingRow hA m hC) c hc)⟩

/-- The reading of the marked part is full. -/
theorem full_markedReading : (markedReading (τ := τ) hA m hC).Full := by
  have : (rowFunctor hA m hC).Full :=
    ⟨fun {p q} => (bijective_map_rowFunctor hA m hC p q).2⟩
  have := FFT.full_inverseOfBijective (fixedFunctor hA m hC) (bijective_obj_fixedFunctor hA m hC)
    (bijective_map_fixedFunctor hA m hC)
  have := full_pointReading (τ := τ) (hA := hA) (m := m) (isSegalSpace_readingRow hA m hC)
  unfold markedReading toFixedRow
  infer_instance

/-- The reading of the marked part is faithful when that of the fixed row is. -/
theorem faithful_markedReading
    [(pointReading hA m (isSegalSpace_readingRow (τ := τ) hA m hC)).Faithful] :
    (markedReading (τ := τ) hA m hC).Faithful := by
  have : (rowFunctor hA m hC).Faithful :=
    ⟨fun {p q} _ _ e => (bijective_map_rowFunctor hA m hC p q).1 e⟩
  have := FFT.faithful_inverseOfBijective (fixedFunctor hA m hC)
    (bijective_obj_fixedFunctor hA m hC) (bijective_map_fixedFunctor hA m hC)
  unfold markedReading toFixedRow
  infer_instance

end BraidedDualizability.FramedPart

end
