import Canon.Other.Proofs.Lemmas.Algebra.LagrangianExistence
import Canon.Other.Proofs.Lemmas.Manifold.Cup.FormProperties
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.FieldTheory.Assembly
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.TraceClosure.CutSphereValue

/-!
# Skeins killed by the representation have closures of value zero

The closure of a skein round the circle is paired in the space of two copies of the surface, which
is spanned by the two sides of the cut sphere; there the skein acts by the representation.

## Main results

* `Canon.TraceClosure.apply_closure_eq_zero`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff TensorProduct

namespace Canon.TraceClosure

open StandardPair

/-- The invariant of the product with the circle vanishes on the closure of a skein that the
representation on the state space kills. -/
theorem apply_closure_eq_zero {S : ClosedOrientedManifold 2} [ConnectedSpace S.carrier]
    {N : ClosedOrientedManifold 3} [ConnectedSpace N.carrier]
    (e : (S.carrier × Circle) ≃ₘ^∞⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ N.carrier)
    (he : IsOrientationPreserving (S.orientation.prod TQFT.circleOrientation) N.orientation e)
    {p : ℕ} (hp : 3 ≤ p) {a : ℂˣ} (ha : IsPrimitiveRoot (a : ℂ) (2 * p)) {genera : List ℕ}
    {c : S.carrier × openUnitInterval → standardHandlebodyUnion genera}
    (hc : IsBoundaryCollar (Skein.thickeningOrientation S.orientation)
      (standardHandlebodyOrientation genera) c)
    (Φ : SkeinModule N.orientation ℂ a →ₗ[ℂ] ℂ)
    (hΦ : ∀ (K : FramedLink (𝓡 3) N.carrier) v, N.IsPairValue p a K v →
      v = Φ (SkeinModule.mk N.orientation ℂ a K))
    {x : SkeinAlgebra S.orientation ℂ a} (hx : bhmvRepresentation ℂ a hc x = 0) :
    Φ (closure e he ℂ a x) = 0 := by
  obtain ⟨T, rfl⟩ : ∃ T : ClosedOrientedManifold 2, S = T.reverse :=
    ⟨S.reverse, S.reverse_reverse.symm⟩
  have : ConnectedSpace T.carrier := ‹ConnectedSpace T.reverse.carrier›
  have := ClosedOrientedManifold.finiteDimensional_realFirstCohomology T
  have := ClosedOrientedManifold.finiteDimensional_realFirstCohomology T.reverse
  obtain ⟨l, hl⟩ := exists_isLagrangian T.cupForm_isAlt
  obtain ⟨l', hl'⟩ := exists_isLagrangian T.reverse.cupForm_isAlt
  obtain ⟨hex, htqft⟩ := exists_bhmv_tqft_of p hp a ha fun _ hθ _ _ _ _ _ _ _ h _ L hL =>
    WeightedBordism.vector_mem_linkSpan_of_isSurgeryAlong hp ha hθ h L hL
  let θ := fun W => (hex W).choose
  have hθ : ∀ W, LinkedBordism.IsThetaValue p a W (θ W) := fun W => (hex W).choose_spec.1
  have hinv : ∀ W W', LinkedBordism.IsEquivalent W W' → θ W = θ W' := fun W W' h =>
    LinkedBordism.thetaValue_congr hp ha hθ h
  obtain ⟨-, ⟨F, -, -, -, hF⟩, -, hform⟩ := htqft θ hθ
  obtain ⟨B, hB⟩ := hform (ExtendedSurface.disjointUnion ⟨T.reverse, l', hl'⟩ ⟨T, l, hl⟩)
  have : Nonempty T.reverse.carrier := inferInstance
  obtain ⟨p₀, hp₀⟩ := exists_notMem_range (S := T.reverse) hc
  let x₀ : WeightedBordism ExtendedSurface.empty
      (ExtendedSurface.disjointUnion ⟨T.reverse, l', hl'⟩ ⟨T, l, hl⟩) :=
    ⟨Bordism.bentCylinder T, 0⟩
  obtain ⟨q, hq⟩ := x₀.exists_skeinVector hθ hinv fun A hA =>
    let ⟨Φ, h, _⟩ := @ClosedOrientedManifold.exists_pairFunctional p a A hA hp ha
    ⟨Φ, h⟩
  obtain ⟨w, hw⟩ := exists_thetaValue_bentDouble hθ hl hl' e he Φ hΦ
  let cyl : SkeinAlgebra T.reverse.orientation ℂ a →ₗ[ℂ]
      SkeinModule (I := collarModel 2) (Bordism.bentCylinder T).orientation ℂ a :=
    SkeinModule.map ℂ a contMDiff_cylinderMap injective_cylinderMap
      isOrientationPreserving_cylinderMap
  -- the skein is orthogonal to the space of the two copies
  have hzero : ∀ v, B (q (cyl x)) v = 0 := by
    intro v
    have : ConnectedSpace (outerPart hc hp₀ l' hl').bordism.carrier :=
      connectedSpace_complement (S := T) (isBoundaryCollar_shiftCollar hc)
        (notMem_range_shiftCollar hp₀)
    have : ConnectedSpace (innerPart (p₀ := p₀) hc l hl).bordism.carrier :=
      connectedSpace_handlebodies (S := T) hc hp₀
    have hV := bhmvSpace.span_vector_avoiding_eq_top hp ha hθ (outerPart hc hp₀ l' hl')
      (infinityPoint hc hp₀ l' hl')
    have hU := bhmvSpace.span_vector_avoiding_eq_top hp ha hθ (innerPart (p₀ := p₀) hc l hl)
      (Classical.arbitrary _)
    obtain ⟨r, rfl⟩ := (F.tensor _ _).surjective v
    induction r using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | add r r' h h' => rw [map_add, map_add, h, h', add_zero]
    | tmul v u =>
      induction hV.ge (Submodule.mem_top (x := v)) using Submodule.span_induction with
      | zero => rw [TensorProduct.zero_tmul, map_zero, map_zero]
      | add v v' _ _ h h' => rw [TensorProduct.add_tmul, map_add, map_add, h, h', add_zero]
      | smul r v _ h => rw [← TensorProduct.smul_tmul', map_smul, map_smulₛₗ, h, smul_zero]
      | mem v hv =>
        obtain ⟨Lv, hLv, hLv', rfl⟩ := hv
        induction hU.ge (Submodule.mem_top (x := u)) using Submodule.span_induction with
        | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero]
        | add u u' _ _ h h' => rw [TensorProduct.tmul_add, map_add, map_add, h, h', add_zero]
        | smul r u _ h => rw [TensorProduct.tmul_smul, map_smul, map_smulₛₗ, h, smul_zero]
        | mem u hu =>
          obtain ⟨Lu, hLu, -, rfl⟩ := hu
          rw [hF]
          exact pairing_join_eq_zero hc hp₀ l' hl' l hl hp ha hθ hB q hq hx Lv hLv hLv' Lu hLu
  have hE : ∀ i t, ((FramedLink.emptyLink (collarModel 2) (Bordism.bentCylinder T).carrier).band
      i t).proj ∈ (collarModel 2).interior (Bordism.bentCylinder T).carrier := fun i => i.elim0
  have key : LinkDiagram.bhmvKappa p a ^ w * Φ (closure e he ℂ a x) =
      B (q (cyl x)) (bhmvSpace.vector θ (x₀.withLink (FramedLink.emptyLink _ _) hE)) := by
    refine LinearMap.congr_fun (SkeinModule.hom_ext
      (o := Skein.thickeningOrientation T.reverse.orientation)
      (g := (LinkDiagram.bhmvKappa p a ^ w) • Φ.comp (closure e he ℂ a))
      (h := (B.flip (bhmvSpace.vector θ (x₀.withLink (FramedLink.emptyLink _ _) hE))).comp
        (q.comp cyl)) fun L => ?_) x
    show LinkDiagram.bhmvKappa p a ^ w *
        Φ (closure e he ℂ a (SkeinAlgebra.mk T.reverse.orientation ℂ a L)) =
      B (q (SkeinModule.map ℂ a _ _ _ (SkeinModule.mk _ ℂ a L))) _
    have hK : ∀ i t, ((L.map contMDiff_cylinderMap injective_cylinderMap
        isOrientationPreserving_cylinderMap.injective_mfderiv).band i t).proj ∈
          (collarModel 2).interior (Bordism.bentCylinder T).carrier :=
      fun i t => isInteriorPoint_cylinderMap _
    rw [SkeinModule.map_mk, hq _ hK, hB, ← hw L hK hE]
  rw [hzero] at key
  exact (mul_eq_zero.1 key).resolve_left (zpow_ne_zero _ (LinkDiagram.bhmvKappa_ne_zero ha hp))

end Canon.TraceClosure

end
