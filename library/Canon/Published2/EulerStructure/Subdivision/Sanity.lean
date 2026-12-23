/-
Tests for the subdivision of spiders.
-/
import Canon.Lemmas.EulerStructure.Spider
import Canon.Lemmas.EulerStructure.SubdivisionImage
import Canon.Published2.CellularSubdivision.Sanity
import Canon.Published2.EulerStructure.Subdivision

/-!
# Tests for the subdivision of spiders

* The segment between two points of an open cell lies in the cell.
* The Euler structure of the subdivided spider is the image of that of the spider under the
  canonical map to the Euler structures of the subdivision.
* **An example.**  On the circle with one vertex and one edge, subdivided at the point `1 / 2`, the
  leg to the second half of the edge ends in `3 / 4`.
-/

namespace Published2.EulerStructure.SubdivisionSanity

universe u

open Topology Topology.CWComplex AlgebraicTopology Set Metric

variable {X : Type u} [TopologicalSpace X]

/-- A segment of an open cell lies in the cell. -/
theorem cellSegment_mem {cw : CWComplex (univ : Set X)} {c : Σ n, cw.cell n}
    (x y : cw.map c.1 c.2 '' ball 0 1) (t : unitInterval) :
    cellSegment cw c x y t ∈ cw.map c.1 c.2 '' ball 0 1 := by
  obtain ⟨_, v, hv, rfl⟩ := x
  obtain ⟨_, w, hw, rfl⟩ := y
  refine ⟨AffineMap.lineMap v w (t : ℝ), (convex_ball _ _).lineMap_mem hv hw t.2, ?_⟩
  simp [cellSegment, (cw.map c.1 c.2).left_inv (cw.source_eq c.1 c.2 ▸ hv),
    (cw.map c.1 c.2).left_inv (cw.source_eq c.1 c.2 ▸ hw)]

/-- An alternating sum over the cells of a complex is one over the cells of a subdivision. -/
theorem signedCellSum_carrier [T2Space X] {cw' cw : CWComplex (univ : Set X)}
    {fin' : @RelCWComplex.Finite X _ univ ∅ (@instRelCWComplex X _ univ cw')}
    {fin : @RelCWComplex.Finite X _ univ ∅ (@instRelCWComplex X _ univ cw)}
    (h : IsSubdivision cw' cw) {M : Type*} [AddCommGroup M] (m : (Σ n, cw.cell n) → M) :
    @signedCellSum X _ cw' _ _ (fun c' => m (CellularSubdivision.carrier h c')) =
      @signedCellSum X _ cw _ _ m := by
  classical
  have hf' : _root_.Finite (Σ n, cw'.cell n) :=
    @RelCWComplex.finite_cells_of_finite X _ univ ∅ (@instRelCWComplex X _ univ cw') fin'
  have hf : _root_.Finite (Σ n, cw.cell n) :=
    @RelCWComplex.finite_cells_of_finite X _ univ ∅ (@instRelCWComplex X _ univ cw) fin
  have := Fintype.ofFinite (Σ n, cw'.cell n)
  have := Fintype.ofFinite (Σ n, cw.cell n)
  unfold signedCellSum
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  refine (Finset.sum_fiberwise _ (CellularSubdivision.carrier h) _).symm.trans
    (Finset.sum_congr rfl fun c _ => ?_)
  rw [← CellularSubdivision.Sanity.finsum_carrier_eq h fin' fin c,
    finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _), Finset.sum_smul]
  refine Finset.sum_congr (by ext; simp) fun c' hc' => ?_
  have hc : CellularSubdivision.carrier h c' = c := by simpa using hc'
  exact congrArg (fun c => (-1 : ℤ) ^ c'.1 • m c) hc

/-- The Euler chain of a spider in the complex is, up to a boundary, the alternating sum of chains
that agree with its legs up to boundaries. -/
theorem toEulerChain_sub_mem_range [CWComplex (univ : Set X)] [CWComplex.Finite (univ : Set X)]
    {C : (Σ n, RelCWComplex.cell (univ : Set X) n) → Set X} (s : Spider C)
    (hC : ∀ c, MapsTo (ContinuousMap.id X) (C c) (RelCWComplex.openCell c.1 c.2))
    (hX : signedCellSum (fun _ : Σ n, RelCWComplex.cell (univ : Set X) n => (1 : ℤ)) = 0)
    (σ : (Σ n, RelCWComplex.cell (univ : Set X) n) →
      (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).X 1)
    (h : ∀ c, simplexChain ((s.leg c).toContinuousMap.comp
      (stdSimplexHomeomorphUnitInterval : C(stdSimplex ℝ (Fin 2), unitInterval))) - σ c ∈
        LinearMap.range ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 2 1).hom) :
    (s.toEulerChain (.id X) hC hX).chain - signedCellSum σ ∈
      LinearMap.range ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 2 1).hom := by
  have := signedCellSum_mem_range_d _ h
  rwa [signedCellSum_sub] at this

/-- The leg of the subdivided spider in a cell is, up to a boundary, the sum of the leg of the
spider and of any path in the cell of the complex from its foot to the centre of the smaller
cell. -/
theorem simplexChain_leg_subdivide_sub_mem_range [T2Space X] {cw' cw : CWComplex (univ : Set X)}
    (h : IsSubdivision cw' cw) (s : Spider fun c : Σ n, cw.cell n => cw.map c.1 c.2 '' ball 0 1)
    (c' : Σ n, cw'.cell n) (γ : C(stdSimplex ℝ (Fin 2), X))
    (hr : range γ ⊆ cw.map (CellularSubdivision.carrier h c').1
      (CellularSubdivision.carrier h c').2 '' ball 0 1)
    (h0 : γ (stdSimplex.vertex 0) = s.foot (CellularSubdivision.carrier h c'))
    (h1 : γ (stdSimplex.vertex 1) = cw'.map c'.1 c'.2 0) :
    simplexChain (((s.subdivide h).leg c').toContinuousMap.comp
      (stdSimplexHomeomorphUnitInterval : C(stdSimplex ℝ (Fin 2), unitInterval))) -
        (simplexChain ((s.leg (CellularSubdivision.carrier h c')).toContinuousMap.comp
          (stdSimplexHomeomorphUnitInterval : C(stdSimplex ℝ (Fin 2), unitInterval))) +
            simplexChain γ) ∈
      LinearMap.range ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 2 1).hom := by
  let p := cellSegment cw _ (s.foot (CellularSubdivision.carrier h c')) ⟨cw'.map c'.1 c'.2 0,
    CellularSubdivision.Sanity.image_ball_subset_carrier h c' ⟨0, mem_ball_self one_pos, rfl⟩⟩
  obtain ⟨w, hw⟩ := exists_d_eq_simplexChain_path_trans
    (s.leg (CellularSubdivision.carrier h c')) p
  have := @RelCWComplex.contractibleSpace_openCell X _ univ ∅ (@instRelCWComplex X _ univ cw)
    (CellularSubdivision.carrier h c').1 (CellularSubdivision.carrier h c').2
  obtain ⟨w', hw'⟩ := exists_d_eq_simplexChain_sub
    (@RelCWComplex.openCell X _ univ ∅ (@instRelCWComplex X _ univ cw)
      (CellularSubdivision.carrier h c').1 (CellularSubdivision.carrier h c').2)
    (p.toContinuousMap.comp
      (stdSimplexHomeomorphUnitInterval : C(stdSimplex ℝ (Fin 2), unitInterval))) γ
    (by rintro _ ⟨t, rfl⟩; exact cellSegment_mem _ _ _) hr (p.source.trans h0.symm)
    (p.target.trans h1.symm)
  have hab {M : Type u} [AddCommGroup M] (a b t g : M) : b - g - (a + b - t) = t - (a + g) := by
    abel
  refine ⟨w' - w, ?_⟩
  rw [map_sub, hw, hw']
  exact hab _ _ _ _

/-- The Euler structure of the subdivided spider is the image of the Euler structure of the spider
under the canonical map to the Euler structures of the subdivision. -/
theorem isSubdivisionImage_subdivide [T2Space X] {cw' cw : CWComplex (univ : Set X)}
    {fin' : @RelCWComplex.Finite X _ univ ∅ (@instRelCWComplex X _ univ cw')}
    {fin : @RelCWComplex.Finite X _ univ ∅ (@instRelCWComplex X _ univ cw)}
    (h : IsSubdivision cw' cw) (s : Spider fun c : Σ n, cw.cell n => cw.map c.1 c.2 '' ball 0 1)
    (hX : @signedCellSum X _ cw _ _ (fun _ => (1 : ℤ)) = 0)
    (hX' : @signedCellSum X _ cw' _ _ (fun _ => (1 : ℤ)) = 0) :
    EulerStructure.IsSubdivisionImage
      (s.eulerStructure (cw := cw) (fin := fin) (.id X) (fun _ => mapsTo_id _) hX)
      ((s.subdivide h).eulerStructure (cw := cw') (fin := fin') (.id X) (fun _ => mapsTo_id _)
        hX') := by
  let ξ := s.toEulerChain (cw := cw) (fin := fin) (.id X) (fun _ => mapsTo_id _) hX
  obtain ⟨ξ', γ, hpt, hγ, hc⟩ := EulerChain.exists_subdivision (fin' := fin') (fin := fin) h ξ
    (fun c' => (s.subdivide h).foot c') fun c' => ((s.subdivide h).foot c').2
  refine ⟨h, ξ, ξ', γ, rfl, Quot.sound ?_, hγ, hc⟩
  refine EulerChain.isQuotient_zero_of_sub_mem_range (cw := cw') (fin := fin') (funext fun c' =>
    (hpt c').symm) ?_
  have hsum : @EulerChain.chain X _ cw' fin' ξ' = @signedCellSum X _ cw' _ _ fun c' =>
      simplexChain ((s.leg (CellularSubdivision.carrier h c')).toContinuousMap.comp
        (stdSimplexHomeomorphUnitInterval : C(stdSimplex ℝ (Fin 2), unitInterval))) +
          simplexChain (γ c') :=
    hc.trans (((@signedCellSum_add X _ cw' fin' _ _ _ _).trans (congrArg (· + _)
      (signedCellSum_carrier (fin' := fin') (fin := fin) h fun c => simplexChain
        ((s.leg c).toContinuousMap.comp
          (stdSimplexHomeomorphUnitInterval : C(stdSimplex ℝ (Fin 2), unitInterval)))))).symm)
  rw [hsum]
  refine @toEulerChain_sub_mem_range X _ cw' fin' _ _ _ _ _ fun c' => ?_
  obtain ⟨c, hr, h0, h1⟩ := hγ c'
  obtain rfl : CellularSubdivision.carrier h c' = c :=
    CellularSubdivision.Sanity.carrier_eq_of_mem h ((s.subdivide h).foot c').2
      (hpt c' ▸ h1 ▸ hr ⟨_, rfl⟩)
  exact simplexChain_leg_subdivide_sub_mem_range h s c' (γ c') hr h0 (h1.trans (hpt c'))

section Circle

open UnitAddCircle

attribute [local instance] UnitAddCircle.cwComplex UnitAddCircle.finite_cwComplex

/-- On the circle with one vertex and one edge, subdivided at the point `1 / 2`, the leg to the
second half of the edge continues a leg that ends in the point `1 / 2` to the point `3 / 4`, the
centre of the half edge. -/
theorem subdivide_leg_edge (h : IsSubdivision subdividedCWComplex cwComplex)
    (s : Spider fun c : Σ n, cwComplex.cell n => cwComplex.map c.1 c.2 '' ball 0 1)
    (hs : (s.foot ⟨1, edge⟩ : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle)) :
    (s.subdivide h).leg ⟨1, subdividedEdge true⟩ ⟨1 / 2, by norm_num, by norm_num⟩ =
        ((1 / 2 : ℝ) : UnitAddCircle) ∧
      (s.subdivide h).leg ⟨1, subdividedEdge true⟩ ⟨3 / 4, by norm_num, by norm_num⟩ =
        ((5 / 8 : ℝ) : UnitAddCircle) ∧
      ((s.subdivide h).foot ⟨1, subdividedEdge true⟩ : UnitAddCircle) =
        ((3 / 4 : ℝ) : UnitAddCircle) := by
  have hfoot : ((s.subdivide h).foot ⟨1, subdividedEdge true⟩ : UnitAddCircle) =
      ((3 / 4 : ℝ) : UnitAddCircle) := by
    change arcMap 3 0 = _
    rw [arcMap_apply]
    norm_num
  have hmem : subdividedCWComplex.map 1 (subdividedEdge true) 0 ∈ cwComplex.map 1 edge '' ball 0 1 :=
    (CellularSubdivision.Sanity.carrier_eq_iff h _ _).1
      (CellularSubdivision.Sanity.carrier_edge h true) ⟨0, mem_ball_self one_pos, rfl⟩
  have hleg (t : unitInterval) : (s.subdivide h).leg ⟨1, subdividedEdge true⟩ t =
      (s.leg ⟨1, edge⟩).trans (cellSegment cwComplex ⟨1, edge⟩ (s.foot ⟨1, edge⟩) ⟨_, hmem⟩) t := by
    have (c : Σ n, cwComplex.cell n)
        (hc : CellularSubdivision.carrier h ⟨1, subdividedEdge true⟩ = c)
        (hm : subdividedCWComplex.map 1 (subdividedEdge true) 0 ∈ cwComplex.map c.1 c.2 '' ball 0 1) :
        (s.subdivide h).leg ⟨1, subdividedEdge true⟩ t =
          (s.leg c).trans (cellSegment cwComplex c (s.foot c) ⟨_, hm⟩) t := by
      subst hc
      rfl
    exact this _ (CellularSubdivision.Sanity.carrier_edge h true) hmem
  refine ⟨?_, ?_, hfoot⟩
  · rw [hleg, Path.trans_apply, dif_pos le_rfl]
    simp [hs]
  · have e0 : edgeMap.symm ((1 / 2 : ℝ) : UnitAddCircle) = 0 := by
      have : edgeMap 0 = ((1 / 2 : ℝ) : UnitAddCircle) := by
        rw [edgeMap_apply]
        norm_num
      rw [← this]
      exact edgeMap.left_inv (edgeMap_source ▸ mem_ball_self one_pos)
    have e1 : edgeMap.symm ((3 / 4 : ℝ) : UnitAddCircle) = fun _ => 1 / 2 := by
      have : edgeMap (fun _ => 1 / 2) = ((3 / 4 : ℝ) : UnitAddCircle) := by
        rw [edgeMap_apply]
        norm_num
      rw [← this]
      refine edgeMap.left_inv ?_
      rw [edgeMap_source, mem_ball_iff, abs_of_pos] <;> norm_num
    rw [hleg, Path.trans_apply, dif_neg (by norm_num)]
    change edgeMap (AffineMap.lineMap (edgeMap.symm (s.foot ⟨1, edge⟩ : UnitAddCircle))
      (edgeMap.symm ((s.subdivide h).foot ⟨1, subdividedEdge true⟩ : UnitAddCircle))
        (2 * (3 / 4) - 1 : ℝ)) = _
    rw [hs, hfoot, e0, e1, edgeMap_apply, AffineMap.lineMap_apply]
    norm_num

end Circle

end Published2.EulerStructure.SubdivisionSanity
