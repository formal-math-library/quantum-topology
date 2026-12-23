import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.TypicalModules
import Canon.Other.Proofs.Lemmas.Skein.KinkValue
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.ClosedDrawing
import Canon.Other.Proofs.Lemmas.Skein.RibbonLinking.SelfLinkingInCube
import Canon.Other.Proofs.Lemmas.Skein.RibbonLinking.Substitution

/-!
# The self-linking of a drawn graph is the exponent of its diagram

For any colours and coupons: the self-linking of a closed graph in space that is the drawing of a
sliced diagram is the sum over the crossings of their signs times the degrees of the two strands.
The graph is compared with the empty one after its colours are replaced by weight modules whose
weights are the degrees.

## Main statements

* `Canon.Skein.RibbonLinking.selfLinking_eq_sum_sliceExponent`
-/

noncomputable section

open Set CategoryTheory
open scoped Manifold

namespace Canon.Skein.RibbonLinking

open ChainLinking RibbonTangle UnrolledWeightModule

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- **The self-linking of a drawn closed graph is the exponent of the diagram.** -/
theorem selfLinking_eq_sum_sliceExponent {T : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) V}
    {d : SlicedTangle κ Coupon [] []} (hd : IsDrawing (RibbonPicture.ofGraph T.1) d) (deg : κ → ℤ)
    (hbal : IsBalanced T.1 deg) :
    selfLinking deg T.1 = ((d.slices.map (sliceExponent deg)).sum : ℤ) := by
  let colour : ℤ → UnrolledWeightModule 2 := fun k => highestWeightModule 2 (k : ℂ)
  have hinj : Function.Injective colour := fun a b h =>
    Int.cast_injective (eq_of_highestWeightModule_iso (eqToIso h))
  let deg' : UnrolledWeightModule 2 → ℤ := Function.invFun colour
  let f : κ → UnrolledWeightModule 2 := fun x => colour (deg x)
  let g : ∀ {s t : List (TangleEnd κ)}, Coupon s t → CouponColour (UnrolledWeightModule 2)
      (s.map (Prod.map f _root_.id)) (t.map (Prod.map f _root_.id)) := fun {_ _} _ => 0
  have hdeg : deg' ∘ f = deg := funext fun x => Function.leftInverse_invFun hinj (deg x)
  let T₀ := ClosedEmbeddedRibbonGraph.empty (UnrolledWeightModule 2)
    (CouponColour (UnrolledWeightModule 2)) (𝓡 3) V
  let D : Fin 2 → ClosedEmbeddedRibbonGraph (UnrolledWeightModule 2)
      (CouponColour (UnrolledWeightModule 2)) (𝓡 3) V := ![T₀, T.substitute f g]
  let e : Fin 2 → ClosedRibbonGraphDiagram (UnrolledWeightModule 2) :=
    ![SlicedTangle.id [], d.mapColours f g]
  have hempty : RibbonPicture.ofGraph T₀.1 = (∅, ∅) := by
    refine Prod.ext (Set.eq_empty_iff_forall_notMem.2 ?_) (Set.eq_empty_iff_forall_notMem.2 ?_)
    · rintro _ ⟨(i | i), -⟩
      exacts [i.elim0, i.elim0]
    · rintro _ ⟨i, -⟩
      exact i.elim0
  have hdraw : ∀ i, IsDrawing (RibbonPicture.ofGraph (D i).1) (e i) := Fin.forall_fin_two.2
    ⟨by
      show IsDrawing (RibbonPicture.ofGraph T₀.1) _
      rw [hempty]
      refine ⟨by simp [RibbonPicture.points, RibbonPicture.ribbonSet, RibbonPicture.ribbons,
        RibbonPicture.coupons], ?_, ⟨0, Fin.elim0, Fin.elim0, by simp, by simp, by
          simp [RibbonPicture.ribbons]⟩⟩
      refine ⟨by simp [RibbonPicture.restrict, RibbonPicture.coupons], fun i => i.elim0,
        ⟨fun i => i.elim0, fun i => i.elim0, ?_, ?_⟩, fun i => i.elim0⟩
      · simp [RibbonPicture.ribbonSet, RibbonPicture.restrict, RibbonPicture.ribbons]
      · simp [RibbonPicture.restrict, RibbonPicture.ribbons],
    by
      show IsDrawing (RibbonPicture.ofGraph (T.substitute f g).1) (d.mapColours f g)
      rw [RibbonPicture.ofGraph_substitute]
      exact hd.mapColours⟩
  have hagree : ∀ i, GraphAgreesWith id (∅, ∅) (RibbonPicture.ofGraph (D i).1) (D i) := fun i =>
    ⟨by simp [RibbonPicture.points, RibbonPicture.ribbonSet, RibbonPicture.ribbons,
      RibbonPicture.coupons],
      by simp [RibbonPicture.union, RibbonPicture.map, RibbonPicture.ribbons,
        RibbonPicture.coupons, tangentMap_id],
      fun x hx h => absurd h (RibbonLevel.abs_lt_of_isDrawing (hdraw i) (.inl ⟨x, hx, rfl⟩)).ne⟩
  obtain ⟨K₀, hK⟩ := exists_shift_selfLinking_agrees (d := e)
    (P := fun i => RibbonPicture.ofGraph (D i).1) (T := D) deg'
    Closure.isPositiveEmbedding_identity fun i => ⟨hdraw i, hagree i⟩
  have h₀ := hK 0 fun c => c.elim0
  have h₁ := hK 1 (by
    show IsBalanced (T.substitute f g).1 deg'
    rw [isBalanced_substitute, hdeg]
    exact hbal)
  have hSL : selfLinking deg' T₀.1 = 0 := by
    obtain ⟨N, hN, hpos⟩ := (constFamily (T := T₀.1)).exists_positiveField T₀.2
    have : IsEmpty (FlowPiece T₀.1) := ⟨by
      rintro ((i | i) | ⟨c, p⟩)
      exacts [i.elim0, i.elim0, c.elim0]⟩
    have hflow : (ownPlacement T₀.1).flowChain deg' = 0 := by
      simp [Placement.flowChain, ChainLinking.family]
    have hderiv : ∀ x, deriv (fun η : ℝ => x + η • N 0 x) 0 = N 0 x := fun x =>
      ((((hasDerivAt_id (0 : ℝ)).smul_const (N 0 x)).const_add x).congr_deriv (one_smul ℝ _)).deriv
    have hΨ : (ownPlacement T₀.1).IsPushOff fun ε x => x + ε • N 0 x :=
      ⟨contDiff_snd.add (contDiff_fst.smul
        ((hN.of_le (by simp)).comp (contDiff_const.prodMk contDiff_snd))),
        fun x => by simp, by simp only [hderiv]; exact hpos 0 (left_mem_Icc.2 zero_le_one)⟩
    obtain ⟨ε, hε⟩ := (selfLinking_spec deg' T₀.2 (fun c => c.elim0) hΨ).exists
    rw [← hε, Placement.pushedPairing, hflow]
    simp
  have hexp : ((e 1).slices.map (sliceExponent deg')).sum =
      (d.slices.map (sliceExponent deg)).sum := by
    show ((d.slices.map (SlicedTangle.Slice.mapColours f g)).map _).sum = _
    rw [List.map_map, ← hdeg]
    exact congrArg List.sum (List.map_congr_left fun x _ => sliceExponent_mapColours f g deg' x)
  change selfLinking deg' T₀.1 = K₀ + (((SlicedTangle.id []).slices.map _).sum : ℤ) at h₀
  change selfLinking deg' (T.substitute f g).1 = _ at h₁
  rw [hexp, selfLinking_substitute f g T deg' (hdeg ▸ hbal), hdeg] at h₁
  have hK₀ : K₀ = 0 := by simpa [SlicedTangle.id, hSL] using h₀.symm
  rw [h₁, hK₀, zero_add]

end Canon.Skein.RibbonLinking

end
