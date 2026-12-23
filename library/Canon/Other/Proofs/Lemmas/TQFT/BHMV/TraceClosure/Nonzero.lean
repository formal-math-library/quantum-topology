import Canon.Other.Proofs.Lemmas.Manifold.Interior.Inverse
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.Neck.ConnectedSpan
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.TraceClosure.Trace

/-!
# The product of a surface with the circle has non-zero value

The links in the bent cylinder span the space of two copies of the surface. One of the vectors
there, of the two sides of the cut sphere, pairs with the bent cylinder to a power of `κ` times
`η`, so some closure has non-zero value, and by the trace formula so has the empty link.

## Main results

* `Canon.TraceClosure.apply_empty_ne_zero`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff ComplexConjugate

namespace Canon.TraceClosure

open StandardPair

section Cylinder

variable {T : ClosedOrientedManifold 2}

/-- The thickened surface is a local diffeomorphism into the bent cylinder. -/
theorem isLocalDiffeomorphAt_cylinderMap (q : T.reverse.carrier × openUnitInterval) :
    IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) (collarModel 2) ∞ (cylinderMap (T := T)) q :=
  isLocalDiffeomorphAt_of_bijective_mfderiv_of_interior_image
    BoundarylessManifold.isInteriorPoint (isInteriorPoint_cylinderMap q) Filter.univ_mem
    contMDiff_cylinderMap.contMDiffOn (isOrientationPreserving_cylinderMap q).bijective

/-- The interior of the bent cylinder is the thickened surface. -/
theorem interior_subset_range_cylinderMap :
    (collarModel 2).interior (Bordism.bentCylinder T).carrier ⊆ range (cylinderMap (T := T)) := by
  intro z hz
  change z ∈ ((𝓡 2).prod (𝓡∂ 1)).interior (T.carrier × Icc (0 : ℝ) 1) at hz
  rw [ModelWithCorners.interior_prod] at hz
  have hb : z.2 ∉ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) := fun h =>
    ((𝓡∂ 1).isInteriorPoint_iff_not_isBoundaryPoint z.2).1 hz.2 h
  rw [boundary_Icc, mem_insert_iff, mem_singleton_iff, not_or] at hb
  have h0 : (0 : ℝ) < z.2 := z.2.2.1.lt_of_ne fun h => hb.1 (Subtype.ext h.symm)
  have h1 : (z.2 : ℝ) < 1 := z.2.2.2.lt_of_ne fun h => hb.2 (Subtype.ext h)
  exact ⟨(z.1, ⟨1 - (z.2 : ℝ), by linarith, by linarith⟩),
    Prod.ext rfl (Subtype.ext (sub_sub_cancel 1 (z.2 : ℝ)))⟩

end Cylinder

variable {S : ClosedOrientedManifold 2} [ConnectedSpace S.carrier]
  {N : ClosedOrientedManifold 3} [ConnectedSpace N.carrier]
  (e : (S.carrier × Circle) ≃ₘ^∞⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ N.carrier)
  (he : IsOrientationPreserving (S.orientation.prod TQFT.circleOrientation) N.orientation e)
  {p : ℕ} (hp : 3 ≤ p) {a : ℂˣ} (ha : IsPrimitiveRoot (a : ℂ) (2 * p))
  (Φ : SkeinModule N.orientation ℂ a →ₗ[ℂ] ℂ)
  (hΦ : ∀ (K : FramedLink (𝓡 3) N.carrier) v, N.IsPairValue p a K v →
    v = Φ (SkeinModule.mk N.orientation ℂ a K))

include hp ha hΦ in
/-- Some skein of the thickened surface has a closure of non-zero value. -/
theorem exists_apply_closure_ne_zero : ∃ x, Φ (closure e he ℂ a x) ≠ 0 := by
  by_contra! hz
  obtain ⟨T, rfl⟩ : ∃ T : ClosedOrientedManifold 2, S = T.reverse :=
    ⟨S.reverse, S.reverse_reverse.symm⟩
  have : ConnectedSpace T.carrier := ‹ConnectedSpace T.reverse.carrier›
  have := ClosedOrientedManifold.finiteDimensional_realFirstCohomology T
  have := ClosedOrientedManifold.finiteDimensional_realFirstCohomology T.reverse
  obtain ⟨l, hl⟩ := exists_isLagrangian T.cupForm_isAlt
  obtain ⟨l', hl'⟩ := exists_isLagrangian T.reverse.cupForm_isAlt
  obtain ⟨genera, c, p₀, hc, hp₀⟩ := StandardPair.exists_collar T
  obtain ⟨hex, -⟩ := exists_bhmv_tqft_of p hp a ha fun _ hθ _ _ _ _ _ _ _ h _ L hL =>
    WeightedBordism.vector_mem_linkSpan_of_isSurgeryAlong hp ha hθ h L hL
  let θ := fun W => (hex W).choose
  have hθ : ∀ W, LinkedBordism.IsThetaValue p a W (θ W) := fun W => (hex W).choose_spec.1
  have hconj := LinkedBordism.thetaValue_reverse ha hp hθ fun W x y hx hy =>
    ((hex W).choose_spec.2 x hx).trans ((hex W).choose_spec.2 y hy).symm
  have hinv : ∀ {W W'}, LinkedBordism.IsEquivalent W W' → θ W = θ W' :=
    fun {W W'} h => LinkedBordism.thetaValue_congr hp ha hθ h
  let x₀ : WeightedBordism ExtendedSurface.empty
      (ExtendedSurface.disjointUnion ⟨T.reverse, l', hl'⟩ ⟨T, l, hl⟩) :=
    ⟨Bordism.bentCylinder T, 0⟩
  have : ConnectedSpace (Icc (0 : ℝ) 1) := Subtype.connectedSpace (isConnected_Icc zero_le_one)
  have : ConnectedSpace x₀.bordism.carrier :=
    inferInstanceAs (ConnectedSpace (T.carrier × Icc (0 : ℝ) 1))
  obtain ⟨w, hw⟩ := exists_thetaValue_bentDouble hθ hl hl' e he Φ hΦ
  have hκ := LinkDiagram.bhmvKappa_ne_zero ha hp
  have hE : ∀ i t, ((FramedLink.emptyLink (collarModel 2) x₀.bordism.carrier).band
      i t).proj ∈ (collarModel 2).interior x₀.bordism.carrier := fun i => i.elim0
  set y := (x₀.withLink (FramedLink.emptyLink _ _) hE).reverse
  -- every link in the bent cylinder is a link in the thickened surface
  have hy : ∀ v, bhmvSpace.evaluate θ y v = 0 := fun v => by
    induction (Neck.linkSpan_disjointUnion_eq_top hp ha hθ x₀).ge
      (Submodule.mem_top (x := v)) using Submodule.span_induction with
    | zero => exact map_zero _
    | add u u' _ _ h h' => rw [map_add, h, h', add_zero]
    | smul r u _ h => rw [map_smul, h, smul_zero]
    | mem u hu =>
      obtain ⟨⟨L, hL⟩, rfl⟩ := hu
      have : Nonempty (T.reverse.carrier × openUnitInterval) :=
        ⟨(Classical.arbitrary T.carrier, ⟨1 / 2, by norm_num⟩)⟩
      obtain ⟨K, -, hK⟩ := L.exists_lift_of_injective (f := cylinderMap (T := T))
        injective_cylinderMap isOpen_univ
        (fun q _ => isLocalDiffeomorphAt_cylinderMap q) (fun z hzL => by
          obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hzL
          exact image_univ ▸ interior_subset_range_cylinderMap (hL i t))
      have hK' : ∀ i t, ((K.map contMDiff_cylinderMap injective_cylinderMap
          isOrientationPreserving_cylinderMap.injective_mfderiv).band i t).proj ∈
            (collarModel 2).interior x₀.bordism.carrier :=
        fun i t => isInteriorPoint_cylinderMap _
      show bhmvSpace.evaluate θ y (bhmvSpace.vector θ (x₀.withLink L hL)) = 0
      rw [bhmvSpace.vector_congr hinv (WeightedBordism.isEquivalent_withLink x₀
          (L := L) (L' := K.map contMDiff_cylinderMap injective_cylinderMap
            isOrientationPreserving_cylinderMap.injective_mfderiv)
          (FramedLink.isIsotopic_of_support_eq
            (hK.symm.trans (FramedLink.support_map K _ _ _).symm)) hL hK'),
        bhmvSpace.evaluate_vector, hw K hK' hE, hz, mul_zero]
  -- the two sides of the cut sphere pair with it to a multiple of the value of the sphere
  have hC : ∀ i t, ((FramedLink.emptyLink (collarModel 2) (cutFilling hc hp₀).carrier).band
      i t).proj ∈ (collarModel 2).interior (cutFilling hc hp₀).carrier := fun i => i.elim0
  let Y : LinkedBordism ExtendedSurface.empty
      (ExtendedSurface.disjointUnion ⟨T.reverse, l', hl'⟩ ⟨T, l, hl⟩) :=
    (⟨cutFilling hc hp₀, 0⟩ : WeightedBordism ExtendedSurface.empty
      (ExtendedSurface.disjointUnion ⟨T.reverse, l', hl'⟩ ⟨T, l, hl⟩)).withLink
        (FramedLink.emptyLink _ _) hC
  have h0 : θ (Y.comp y) = 0 := by rw [← bhmvSpace.evaluate_vector (θ := θ) y Y]; exact hy _
  have h0' : θ ((x₀.withLink (FramedLink.emptyLink _ _) hE).comp Y.reverse) = 0 := by
    refine (map_eq_zero (starRingEnd ℂ)).1 ?_
    rw [← hconj, hinv ((LinkedBordism.reverse_comp _ _).trans
      ((LinkedBordism.reverse_reverse Y).comp (LinkedBordism.IsEquivalent.refl _))), h0]
  obtain ⟨Ψ, -, -, -, hΨo⟩ := exists_diffeomorph_cutSphere hc hp₀
  have := Neck.connectedSpace_sphereThree
  obtain ⟨Φ₃, hΦ₃, -⟩ := orientedSphereThree.exists_pairFunctional hp ha
  obtain ⟨L, hLs, hLv⟩ := orientedSphereThree_isPairValue_empty hp ha
  set W := (x₀.withLink (FramedLink.emptyLink _ _) hE).comp Y.reverse
  let Ψ' : W.bordism.carrier ≃ₘ^∞⟮collarModel 2, 𝓡 3⟯ orientedSphereThree.carrier := Ψ
  have hval := LinkedBordism.thetaValue_eq_apply_of_diffeomorph hθ (X := orientedSphereThree)
    hΦ₃ W Ψ' hΨo L (by
      refine (LinkedBordism.image_support_comp _ _ (g := Ψ')
        fun z _ => Ψ'.mdifferentiable (by simp) z).trans ?_
      rw [hLs]
      simp [FramedLink.support, FramedLink.emptyLink, Y, WeightedBordism.withLink,
        LinkedBordism.reverse])
  rw [h0', ← hΦ₃ L _ hLv] at hval
  refine hκ ?_
  rw [LinkDiagram.bhmvKappa, (mul_eq_zero.1 hval.symm).resolve_left (zpow_ne_zero _ hκ), zero_mul]

include he hp ha hΦ in
/-- The invariant of the product of a connected surface with the circle is not zero. -/
theorem apply_empty_ne_zero :
    Φ (SkeinModule.mk N.orientation ℂ a (FramedLink.emptyLink _ _)) ≠ 0 := fun h0 => by
  obtain ⟨x, hx⟩ := exists_apply_closure_ne_zero e he hp ha Φ hΦ
  obtain ⟨genera, c, hc⟩ := StandardCollar.exists_isBoundaryCollar_closedSurface S
  rcases subsingleton_or_nontrivial (bhmvStateSpace ℂ a genera) with hV | hV
  · exact hx (apply_closure_eq_zero e he hp ha hc Φ hΦ (Subsingleton.elim _ _))
  have h := finrank_mul_apply_closure e he hp ha hc Φ hΦ x
  rw [h0, mul_zero] at h
  have h2p : orderOf a = 2 * p := (IsPrimitiveRoot.coe_units_iff.1 ha).eq_orderOf.symm
  have : Module.Finite ℂ (bhmvStateSpace ℂ a genera) :=
    BHMVPlanar.finite_bhmvStateSpace (orderOf_pos_iff.1 (by omega)) (fun h => by
      have := Nat.le_of_dvd (by norm_num) (h2p ▸ orderOf_dvd_of_pow_eq_one h)
      omega) genera
  exact hx ((mul_eq_zero.1 h).resolve_left (Nat.cast_ne_zero.2 Module.finrank_pos.ne'))

end Canon.TraceClosure

end
