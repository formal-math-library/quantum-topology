import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.SimpleClassDual
import Canon.Lemmas.TuraevViro.LoopValues
import Canon.Lemmas.TuraevViro.VertexLink
import Canon.TensorCat.DimSqrtChoice.Sanity
import Canon.TensorCat.GlobalDimension.Sanity
import Canon.TuraevViro.CombinatorialManifold.Sanity
import Canon.TuraevViro.StateSumInvariant
import Canon.TuraevViro.StateSumInvariant.Witnesses.LabelledSphere

/-!
# Tests for the Turaev–Viro invariant

* The 3-sphere glued from two balls has the invariant `D⁻²`: twice the vertex number is two,
  and only the unit label contributes, with weight one.
* The ball bounded by a loop has the vector of the empty graph times `D⁻¹` times the square root
  of the dimension of the unit object: its only edge and vertex lie on the boundary.
* With any object on the edge of that 3-sphere, the vectors of the two balls pair to the number of
  linearly independent morphisms from the unit object to it.
* With unit labels the vector of any manifold is the product of the colours of the empty graph:
  the evaluation of every interior 2-cell gives one.
* The square roots are those of `TensorCat.DimSqrtChoice` and `TensorCat.IsGlobalDimension`, which
  exist, and the global dimension is not zero.
* The contraction does not depend on which side of a 2-cell comes first, and isomorphic labels
  have corresponding vectors.
* The invariant is defined for manifolds only: the link of a vertex is connected, and it is a sphere
  away from the boundary.
-/

namespace TuraevViro.StateSumInvariantSanity

/-- The link of a vertex of a combinatorial 3-manifold is connected: a chain of glued 2-cells and of
rotations in the 3-cells joins any two darts that start there. -/
theorem link_connected (M : CombinatorialThreeManifold) {d d' : Σ p, M.Dart p}
    (h : M.toCellGluing.vertexOf d = M.toCellGluing.vertexOf d') :
    Relation.EqvGen (fun x y => y = M.toCellGluing.rot x ∨
      M.toCellGluing.IsInterior x ∧ y = M.toCellGluing.opposite x) d d' :=
  M.toCellGluing.eqvGen_of_vertexOf_eq h

/-- **The link of an interior vertex of a combinatorial 3-manifold is a sphere.** -/
theorem link_hasGenus_zero (M : CombinatorialThreeManifold) {v : M.toCellGluing.MVertex}
    (hv : ¬ M.toCellGluing.IsBoundaryVertex v) : (CellGluing.linkMap hv).HasGenus 0 :=
  (CellGluing.linkMap_hasGenus_zero_iff hv).2 ((M.twiceLinkEulerChar_eq v).2 hv)

universe w v u

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet CombinatorialMapB
open scoped TensorProduct DirectSum

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    ∀ i, r (SimpleClass.dual k i) = r i})
  (Dg : {a : k // a ^ 2 • 𝟙 (𝟙_ C) =
    ∑ᶠ i : SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out})

omit [MonoidalPreadditive C] [MonoidalLinear k C] [IsAlgClosed k] [CharZero k] in
/-- The square roots of the global dimension in the sense of the invariant are the global
dimensions of `C`. -/
theorem sq_smul_id_iff (a : k) :
    a ^ 2 • 𝟙 (𝟙_ C) =
        ∑ᶠ i : SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out ↔
      IsGlobalDimension k C a := by
  have hu : Function.Bijective (algebraMap k (End (𝟙_ C))) := IsFusion.unit_end
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ := Fintype.ofFinite (SimpleClass C)
  unfold IsGlobalDimension
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  have hd : ∀ i : SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out =
      PivotalCategoryB.scalarDim k i.out ^ 2 • 𝟙 (𝟙_ C) := fun i => by
    rw [← (GlobalDimensionSanity.finite_simpleClass_and_existsUnique_smul_id_eq_dim k C).2 i.out |>.2, sq,
      Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul]
  simp only [hd, ← Finset.sum_smul]
  exact ⟨fun h => smul_id_injective k (id_ne_zero_of_bijective_algebraMap hu) h,
    fun h => congrArg (· • 𝟙 (𝟙_ C)) h⟩

include Dg in
omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The global dimension is not zero, so its inverse is no default value. -/
theorem globalDimension_ne_zero : Dg.1 ≠ 0 :=
  GlobalDimensionSanity.IsGlobalDimension.ne_zero ((sq_smul_id_iff k Dg.1).1 Dg.2)

omit [MonoidalPreadditive C] [MonoidalLinear k C] [IsAlgClosed k] [CharZero k] [IsSpherical C] in
/-- A consistent choice of square roots of dimensions gives square roots for the invariant. -/
theorem roots_of_dimSqrtChoice (s : DimSqrtChoice k C) :
    (∀ i : SimpleClass C, s.sqrt i.out ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      ∀ i : SimpleClass C, s.sqrt (SimpleClass.dual k i).out = s.sqrt i.out := by
  refine ⟨fun i => by
    rw [s.sq_sqrt]
    exact ((GlobalDimensionSanity.finite_simpleClass_and_existsUnique_smul_id_eq_dim k C).2 i.out).2, fun i => ?_⟩
  obtain ⟨e⟩ := SimpleClass.nonempty_exactPairing_out_dual k i
  exact @DimSqrtChoice.sqrt_dual k _ C _ _ _ _ _ _ s i.out (SimpleClass.dual k i).out _ _ e

omit [MonoidalPreadditive C] [MonoidalLinear k C] [CharZero k] in
/-- The square roots exist. -/
theorem exists_roots :
    (∃ r : SimpleClass C → k, (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      ∀ i, r (SimpleClass.dual k i) = r i) ∧
    ∃ a : k, a ^ 2 • 𝟙 (𝟙_ C) =
      ∑ᶠ i : SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out := by
  have : IsSphericalFusion k C := { }
  obtain ⟨s⟩ := DimSqrtChoiceSanity.nonempty_of_isSphericalFusion (k := k) (C := C)
  obtain ⟨a, ha⟩ := GlobalDimensionSanity.exists_isGlobalDimension k C
  exact ⟨⟨fun i => s.sqrt i.out, roots_of_dimSqrtChoice k s⟩, a, (sq_smul_id_iff k a).2 ha⟩

/-- With unit labels every interior 2-cell evaluates to one. -/
theorem labelledInvariant_unit_labels (M : CombinatorialThreeManifold) (o : M.EdgeOrientation)
    (b : M.FirstSides) :
    M.labelledInvariant k o b (fun _ => 𝟙_ C) =
      ⨂ₜ[k] t : M.BoundaryFace, M.unitColour o b t.1 :=
  M.labelledInvariant_unit k o b

/-- The 3-sphere from two balls with the label `A` on its edge: the vectors of the two balls pair to
the number of linearly independent morphisms from the unit object to `A`. -/
theorem labelledInvariant_twoBalls (o : twoBalls.EdgeOrientation) (b : twoBalls.FirstSides) (A : C) :
    twoBalls.labelledInvariant k o b (fun _ => A) =
      (Module.finrank k (𝟙_ C ⟶ A) : k) • ⨂ₜ[k] t : twoBalls.BoundaryFace, isEmptyElim t :=
  LabelledSphere.labelledInvariant_twoBalls k o b A

/-- Isomorphic labels have corresponding vectors. -/
theorem labelledInvariant_iso_labels (M : CombinatorialThreeManifold) (o : M.EdgeOrientation)
    (b : M.FirstSides) {X Y : M.toCellGluing.MEdge → C} (e : ∀ i, X i ≅ Y i) :
    PiTensorProduct.map (fun t : M.BoundaryFace => M.colourMap o b e k t.1)
        (M.labelledInvariant k o b X) =
      M.labelledInvariant k o b Y :=
  M.labelledInvariant_iso k o b e

omit [IsAlgClosed k] [CharZero k] [IsSpherical C] in
/-- The contraction is the product of the evaluations for any choice of the first sides. -/
theorem contractInterior_value (M : CombinatorialThreeManifold) (o : M.EdgeOrientation)
    (b : M.FirstSides) (X : M.toCellGluing.MEdge → C) (S : M.SideChoice b)
    (ψ : ∀ i, M.faceColours o b X i) :
    M.contractInterior b k o X (⨂ₜ[k] i, ψ i) =
      (∏ᶠ s : S.chosen, M.sidePairing o b X k s.1 (S.partner_ne s.1 s.2) (ψ s.1)
        (ψ (M.partner b s.1))) • ⨂ₜ[k] t : M.BoundaryFace, ψ t.1 :=
  M.contractInterior_tprod b k o X S ψ

open Classical in
/-- The invariant of the 3-sphere from two balls is `D⁻²`. -/
theorem stateSumInvariant_twoBalls (o : twoBalls.EdgeOrientation) (b : twoBalls.FirstSides) :
    twoBalls.stateSumInvariant k o b r Dg =
      Dg.1⁻¹ ^ 2 • DirectSum.lof k (twoBalls.BoundaryEdge → SimpleClass C)
        (fun l => ⨂[k] t : twoBalls.BoundaryFace,
          (𝟙_ C ⟶ listObj (twoBalls.freeLabel o l) (twoBalls.freeSides b t)))
        isEmptyElim (⨂ₜ[k] t : twoBalls.BoundaryFace, isEmptyElim t) := by
  have hedge := CombinatorialManifoldSanity.twoBalls_edge
  unfold CombinatorialThreeManifold.stateSumInvariant
  rw [CombinatorialManifoldSanity.twoBalls_twiceVertexNumber]
  refine congrArg (Dg.1⁻¹ ^ 2 • ·) ?_
  rw [finsum_eq_single _ (fun _ => SimpleClass.unit k C) fun l hl => ?_]
  · have hw : ∀ e, twoBalls.edgeWeight k r.1 (fun _ => SimpleClass.unit k C) e = 1 := fun e => by
      rw [CombinatorialThreeManifold.edgeWeight, if_neg fun ⟨d, hd, _⟩ =>
        hd (CombinatorialManifoldSanity.twoBalls_isInterior d),
        ← PivotalCategoryB.scalarDim_eq_of_iso (k := k) (unitOutIso k (C := C))]
      exact PivotalCategoryB.scalarDim_unit k IsFusion.unit_end
    rw [finprod_eq_one_of_forall_eq_one hw, one_smul, labelledInvariant_unitClass]
    unfold CombinatorialThreeManifold.boundaryIncl
    erw [LinearMap.comp_apply, PiTensorProduct.map_tprod]
    have key : ∀ (l l' : twoBalls.BoundaryEdge → SimpleClass C) (_ : l = l')
        (u : ∀ t : twoBalls.BoundaryFace,
          𝟙_ C ⟶ listObj (twoBalls.freeLabel o l) (twoBalls.freeSides b t)),
        DirectSum.lof k (twoBalls.BoundaryEdge → SimpleClass C)
            (fun l => ⨂[k] t : twoBalls.BoundaryFace,
              (𝟙_ C ⟶ listObj (twoBalls.freeLabel o l) (twoBalls.freeSides b t)))
            l (⨂ₜ[k] t, u t) =
          DirectSum.lof k (twoBalls.BoundaryEdge → SimpleClass C)
            (fun l => ⨂[k] t : twoBalls.BoundaryFace,
              (𝟙_ C ⟶ listObj (twoBalls.freeLabel o l) (twoBalls.freeSides b t)))
            l' (⨂ₜ[k] t : twoBalls.BoundaryFace, isEmptyElim t) := by
      rintro l _ rfl u
      exact congrArg _ (congrArg _ (funext isEmptyElim))
    exact key _ _ (funext isEmptyElim) _
  · have h : l (twoBalls.toCellGluing.edgeOf ⟨true, (0 : Fin 2)⟩) ≠ SimpleClass.unit k C :=
      fun h => hl (funext fun e => (congrArg l (hedge _ _)).trans h)
    rw [labelledInvariant_twoBalls_eq_zero k o b l hedge h, map_zero, smul_zero]

/-- The ball bounded by a loop has the vector of the empty graph times the square root of the
dimension of the unit object over `D`. -/
theorem stateSumInvariant_loopBall (o : loopBall.EdgeOrientation) (b : loopBall.FirstSides) :
    loopBall.stateSumInvariant k o b r Dg =
      (Dg.1⁻¹ * r.1 (SimpleClass.unit k C)) •
        loopBall.boundaryIncl k o b (fun _ => SimpleClass.unit k C)
          (⨂ₜ[k] t : loopBall.BoundaryFace,
            loopBall.colourMap o b (fun _ => unitOutIso k) k t.1 (loopBall.unitColour o b t.1)) := by
  have hedge : ∀ e : loopBall.toCellGluing.MEdge,
      e = loopBall.toCellGluing.edgeOf ⟨(), (0 : Fin 2)⟩ := fun e => by
    induction e using Quot.ind with
    | mk w => exact congrArg (Quot.mk _) (Sigma.ext rfl (heq_of_eq (@Subsingleton.elim (Fin 1) _ _ _)))
  have : Subsingleton loopBall.toCellGluing.MEdge := ⟨fun e e' => (hedge e).trans (hedge e').symm⟩
  unfold CombinatorialThreeManifold.stateSumInvariant
  rw [CombinatorialManifoldSanity.loopBall_twiceVertexNumber, pow_one, mul_smul]
  refine congrArg (Dg.1⁻¹ • ·) ?_
  rw [finsum_eq_single _ (fun _ => SimpleClass.unit k C) fun l hl => ?_]
  · rw [finprod_eq_single _ (loopBall.toCellGluing.edgeOf ⟨(), (0 : Fin 2)⟩)
      fun e he => absurd (hedge e) he, labelledInvariant_unitClass,
      CombinatorialThreeManifold.edgeWeight,
      if_pos ⟨⟨(), (0 : Fin 2)⟩, fun h => h rfl, rfl⟩]
  · have h : l (loopBall.toCellGluing.edgeOf ⟨(), (0 : Fin 2)⟩) ≠ SimpleClass.unit k C :=
      fun h => hl (funext fun e => (congrArg l (hedge e)).trans h)
    rw [labelledInvariant_loopBall_eq_zero k o b l h, map_zero, smul_zero]

end TuraevViro.StateSumInvariantSanity
