/-
Tests for incompressible vertical tori.
-/
import Canon.Lemmas.Links3.Seifert.ProductRegular
import Canon.Lemmas.Manifold3.CuspSeifertPiece
import Canon.Lemmas.Manifold3.IncompressibleExclusions
import Canon.Lemmas.Manifold3.Pi1Injective
import Canon.Lemmas.Manifold3.SeifertFibred.RegimeModels
import Canon.Lemmas.Manifold3.SeifertFibred.TubeOfFibred
import Canon.Lemmas.Manifold3.SliceComponents
import Canon.Lemmas.Manifold3.SurfaceCounterexamples
import Canon.Published3.Seifert.IncompressibleVerticalTorus
import Canon.Published3.Seifert.VerticalTorus.Sanity

/-!
# Tests for incompressible vertical tori

* The middle torus of a fibred collar is an incompressible vertical torus exactly when it is
  injective on fundamental groups.  Every incompressible vertical torus is an incompressible
  surface, so a simply connected 3-manifold has none.
* In the 3-torus, fibred by the circles of its last factor, the torus over a circle of the base is
  an incompressible vertical torus; the torus that crosses all the fibres is not.
* In the open solid torus `ℂ × S¹` the torus over the unit circle is vertical, but compressible.
-/

namespace Published3.Seifert

open Set Topology Metric Manifold3

section General

variable {M : Type*} [TopologicalSpace M] {S : SeifertFibration M}

/-- Property. The core of a fibred solid torus neighbourhood of multiplicity one is a regular
fibre. -/
theorem mem_regularPoints_of_fibredTube [T2Space M] (V : S.FibredTube) (hV : V.α = 1) {x : M}
    (hx : x ∈ V.core) : Quotient.mk S.fibres x ∈ regularPoints S := by
  have hcore : Quotient.mk S.fibres ⁻¹' {Quotient.mk S.fibres x} ⊆ V.core := by
    intro y hy
    rw [V.core_eq_fibre_centre] at hx ⊢
    exact S.fibres.trans hx (S.fibres.symm (Quotient.exact hy))
  let e := V.isClosedEmbedding.isEmbedding.toHomeomorph
  refine ⟨range V.toFun, e.symm.trans (solidTorusTwist (-V.p)),
    nhdsSet_mono hcore V.range_mem_nhdsSet, V.mem_range_of_rel, Setoid.ext fun x y => ?_⟩
  obtain ⟨a, rfl⟩ := e.surjective x
  obtain ⟨b, rfl⟩ := e.surjective y
  have h := comap_solidTorusTwist V.p 1 (-V.p)
  rw [mul_one, add_neg_cancel] at h
  have h1 := V.comap_fibres
  rw [hV, Nat.cast_one, ← h] at h1
  change S.fibres (V.toFun a) (V.toFun b) ↔ fibredSolidTorus 0 1
    (solidTorusTwist (-V.p) (e.symm (e a))) (solidTorusTwist (-V.p) (e.symm (e b)))
  rw [e.symm_apply_apply, e.symm_apply_apply]
  exact Setoid.ext_iff.1 h1 a b

/-- Property. The middle torus of a fibred collar is an incompressible vertical torus exactly when
it is injective on fundamental groups. -/
theorem IsFibredCollar.isIncompressibleVerticalTorus_iff [T2Space M]
    {c : (Circle × Circle) × ℝ → M} (h : IsFibredCollar S c) :
    IsIncompressibleVerticalTorus S (range fun p => c (p, 0)) ↔
      IsPi1Injective (range fun p => c (p, 0)) := by
  refine ⟨fun h => h.2.2.1, fun hinj => ⟨?_, isTwoSided_range_of_isOpenEmbedding_real h.1, hinj,
    h.isVertical 0, ?_⟩⟩
  · have h1 : IsEmbedding fun p : Circle × Circle => (p, (0 : ℝ)) := isEmbedding_prodMkLeft 0
    exact ⟨(h.1.isEmbedding.comp h1).toHomeomorph.symm⟩
  · rintro _ ⟨⟨u, v⟩, rfl⟩
    obtain ⟨V, hV, hcore⟩ := h.exists_fibredTube u 0
    exact mem_regularPoints_of_fibredTube V hV (hcore ▸ ⟨v, rfl⟩)

/-- Property. An incompressible vertical torus is an incompressible surface. -/
theorem IsIncompressibleVerticalTorus.isIncompressible {T : Set M}
    (h : IsIncompressibleVerticalTorus S T) : IsIncompressible T := by
  obtain ⟨h1, h2, cs, -⟩ := S.isOrientableManifold
  exact h.2.2.1.isLoopContractible.isIncompressible_of_torus
    (TopManifold.isTopologicalManifold_iff_nonempty_chartedSpace.2 ⟨h2, h1, ⟨cs⟩⟩) h.1

/-- Property. A simply connected 3-manifold has no incompressible vertical torus. -/
theorem IsIncompressibleVerticalTorus.not_simplyConnectedSpace {T : Set M}
    (h : IsIncompressibleVerticalTorus S T) : ¬ SimplyConnectedSpace M := by
  intro hM
  obtain ⟨⟨e⟩, -, hinj, -⟩ := h
  have : PathConnectedSpace T := e.symm.surjective.pathConnectedSpace e.symm.continuous
  have hT : SimplyConnectedSpace T := simply_connected_iff_loops_nullhomotopic.2
    ⟨inferInstance, fun {x} γ => Quotient.exact (hinj x (Subsingleton.elim _ _))⟩
  exact not_simplyConnectedSpace_prod_circle Circle
    (e.symm.toHomotopyEquiv.simplyConnectedSpace_iff.2 hT)

end General

/-! ### Examples -/

/-- Example. In the 3-torus, fibred by the circles of its last factor, the torus over the circle
`S¹ × {1}` of the base is an incompressible vertical torus. -/
theorem isIncompressibleVerticalTorus_torus3 :
    IsIncompressibleVerticalTorus
      (SeifertFibration.prodCircle hasDiscNhds_circle_prod_circle isOrientableManifold_torus3)
      {x | x.1.2 = 1} := by
  let e : (Circle × Circle) × Circle ≃ₜ (Circle × Circle) × Circle :=
    { toFun := fun x => ((x.1.1, x.2), x.1.2)
      invFun := fun x => ((x.1.1, x.2), x.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h : e '' {x | x.2 = 1} = {x | x.1.2 = 1} := by
    rw [e.image_eq_preimage_symm]
    rfl
  refine ⟨⟨(Homeomorph.setCongr h.symm).trans ((e.image _).symm.trans
    (sliceCircleHomeomorph (Circle × Circle) 1))⟩, ?_, ?_, fun x hx y hxy => ?_,
      fun x _ => mem_regularPoints_prodCircle _ _ _⟩
  · rw [← h]
    exact (isTwoSided_slice_circle _ 1).image_homeomorph e
  · exact isPi1Injective_of_retraction (fun x => ((x.1.1, 1), x.2)) (by fun_prop) (fun _ => rfl)
      fun x hx => Prod.ext (Prod.ext rfl (Eq.symm hx)) rfl
  · have h1 : x.1 = y.1 := hxy
    exact (congrArg Prod.snd h1).symm.trans hx

/-- Non-example. The torus that crosses all the fibres of the 3-torus is an incompressible two-sided
torus, but it is not vertical. -/
theorem not_isIncompressibleVerticalTorus_horizontal :
    ¬ IsIncompressibleVerticalTorus
      (SeifertFibration.prodCircle hasDiscNhds_circle_prod_circle isOrientableManifold_torus3)
      {x | x.2 = 1} := by
  intro h
  have h1 := h.2.2.2.1 ((1, 1), 1) rfl ((1, 1), Circle.exp Real.pi) rfl
  have h2 := congrArg (fun z : Circle => (z : ℂ).re) (show Circle.exp Real.pi = 1 from h1)
  norm_num [Circle.coe_exp] at h2

/-- Non-example. In the open solid torus `ℂ × S¹`, fibred by the circles of the second factor, the
torus over the unit circle is two-sided and vertical, but its meridian bounds a disc. -/
theorem not_isIncompressibleVerticalTorus_standardTorus :
    ¬ IsIncompressibleVerticalTorus
      (SeifertFibration.prodCircle CuspSeifertPiece.hasDiscNhds_complex
        isOrientableManifold_complex_prod_circle)
      {x | ‖x.1‖ = 1} :=
  fun h => StandardTorus.not_isLoopContractible h.2.2.1.isLoopContractible

end Published3.Seifert
