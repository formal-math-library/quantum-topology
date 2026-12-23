import Canon.Other.Proofs.Lemmas.Skein.Threading.Coloured
import Canon.Other.Proofs.Lemmas.Skein.Threading.VerticalStack
import Canon.Other.Proofs.Lemmas.Skein.Tubular.Threading
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SliceProjection
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.TraceClosure.Trace

/-!
# A skein stacked on two circles, closed round the circle

A link of the thickened surface raised above two threaded curves, all closed round the circle, is
the link at times in the second half turn beside the curves at the times of one third and one
sixth of a turn, framed along the circle. Where the two curves and the polynomials define a slice,
the value of this closure is the trace of the skein on the slice.

## Main results

* `Canon.TraceClosure.exists_threadEach_eq_closure_stack`
* `Canon.TraceClosure.finrank_mul_apply_closure_basis`
-/

noncomputable section

open Set Function Polynomial
open scoped Manifold ContDiff Real

namespace Canon.TraceClosure

variable {S : ClosedOrientedManifold 2} {N : ClosedOrientedManifold 3}
  (e : (S.carrier × Circle) ≃ₘ^∞⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ N.carrier)
  (he : IsOrientationPreserving (S.orientation.prod TQFT.circleOrientation) N.orientation e)

/-- The closure sends a vertical vector to the vector along the circle with `2π` times its
length. -/
theorem tangentMap_closureMap_verticalBand (γ : SimpleClosedCurve (𝓡 2) S.carrier)
    (h : openUnitInterval) (w t : ℝ) :
    tangentMap ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (closureMap e) (γ.verticalBand h w t) =
      tangentMap ((𝓡 2).prod (𝓡 1)) (𝓡 3) e ⟨(γ t, Circle.exp (2 * π * h)),
        ((0 : EuclideanSpace ℝ (Fin 2)),
          TQFT.circleVelocity (Circle.exp (2 * π * h)) (2 * π * w))⟩ := by
  let G : openUnitInterval → Circle := fun u => Circle.exp (2 * π * u)
  have hs : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun u : ℝ => 2 * π * u) (h : ℝ)
      (ContinuousLinearMap.toSpanSingleton ℝ (2 * π)) :=
    HasFDerivAt.hasMFDerivAt (((hasDerivAt_id (h : ℝ)).const_mul (2 * π)).hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext fun y => by simp; rfl))
  have hv : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (Subtype.val : openUnitInterval → ℝ) h
      (ContinuousLinearMap.id ℝ ℝ) := by
    have := (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (x := h) (by simp)).hasMFDerivAt
      (I := 𝓘(ℝ)) (I' := 𝓘(ℝ))
    rwa [mfderiv_opens_val] at this
  have hG := ((contMDiff_circleExp (m := 1) (2 * π * (h : ℝ))).mdifferentiableAt
    one_ne_zero).hasMFDerivAt.comp h (hs.comp h hv)
  have hGd : MDifferentiableAt 𝓘(ℝ) (𝓡 1) G h := hG.mdifferentiableAt
  have hP := HasMFDerivAt.prodMap (p := (γ t, h))
    (mdifferentiableAt_id (I := 𝓡 2) (x := γ t)).hasMFDerivAt hG
  refine (tangentMap_comp_at (g := e) (f := Prod.map (id : S.carrier → S.carrier) G)
    (γ.verticalBand h w t) (e.contMDiff.mdifferentiableAt (by simp))
    (mdifferentiableAt_id.prodMap hGd)).trans (congrArg _ ?_)
  refine congrArg (Bundle.TotalSpace.mk _) ?_
  show mfderiv ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod (𝓡 1))
      (Prod.map (id : S.carrier → S.carrier) G) (γ t, h)
      (((0 : EuclideanSpace ℝ (Fin 2)), w) : EuclideanSpace ℝ (Fin 2) × ℝ) =
    (((0 : EuclideanSpace ℝ (Fin 2)), TQFT.circleVelocity (Circle.exp (2 * π * h)) (2 * π * w)) :
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))
  rw [show Prod.map (id : S.carrier → S.carrier) G = Prod.map id
    (Circle.exp ∘ (fun u : ℝ => 2 * π * u) ∘ Subtype.val) from rfl, hP.mfderiv]
  refine Prod.ext ((mfderiv (𝓡 2) (𝓡 2) (id : S.carrier → S.carrier) (γ t)).map_zero) ?_
  refine (DFunLike.congr_fun hG.mfderiv w).trans ?_
  show mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp (2 * π * (h : ℝ))
    (ContinuousLinearMap.toSpanSingleton ℝ (2 * π) w) = _
  rw [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm w]
  exact DFunLike.congr_fun (TQFT.differential_circleExp _) _

include he in
/-- **A link raised above two threaded curves, closed round the circle**: the link at times in the
second half turn beside the curves at the times of one third and one sixth of a turn. -/
theorem exists_threadEach_eq_closure_stack {a : ℂˣ} (c l : SimpleClosedCurve (𝓡 2) S.carrier)
    (L : FramedLink ((𝓡 2).prod 𝓘(ℝ)) (S.carrier × openUnitInterval)) :
    ∃ (LG CG : FramedLink (𝓡 3) N.carrier) (hd : Disjoint LG.image CG.image)
      (hCG : CG.numComponents = 2),
      LG.support = tangentMap ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (closureMap e ∘ Skein.raise) '' L.support ∧
      (∀ t, CG.band (Fin.cast hCG.symm 0) t = tangentMap ((𝓡 2).prod (𝓡 1)) (𝓡 3) e
        ⟨(c t, Circle.exp (2 * π * (1 / 3))), ((0 : EuclideanSpace ℝ (Fin 2)),
          TQFT.circleVelocity (Circle.exp (2 * π * (1 / 3))) 1)⟩) ∧
      (∀ t, CG.band (Fin.cast hCG.symm 1) t = tangentMap ((𝓡 2).prod (𝓡 1)) (𝓡 3) e
        ⟨(l t, Circle.exp (2 * π * (1 / 6))), ((0 : EuclideanSpace ℝ (Fin 2)),
          TQFT.circleVelocity (Circle.exp (2 * π * (1 / 6))) 1)⟩) ∧
      ∀ P Q : ℂ[X],
        SkeinModule.threadEach N.orientation a (LG.union CG hd)
            (Fin.append (fun _ => X) fun i => if (i : ℕ) = 0 then P else Q) =
          closure e he ℂ a (SkeinAlgebra.mk S.orientation ℂ a L *
            (aeval (SkeinAlgebra.mk S.orientation ℂ a c.flatLift) P *
              aeval (SkeinAlgebra.mk S.orientation ℂ a l.flatLift) Q)) := by
  let γ : Fin 2 → SimpleClosedCurve (𝓡 2) S.carrier := ![c, l]
  let h : Fin 2 → openUnitInterval :=
    ![⟨2 / 3, by norm_num, by norm_num⟩, ⟨1 / 3, by norm_num, by norm_num⟩]
  have hanti : StrictAnti h := Fin.strictAnti_iff_succ_lt.2 fun i => by
    fin_cases i
    show (1 / 3 : ℝ) < 2 / 3
    norm_num
  have hw : ∀ _j : Fin 2, (0 : ℝ) < 1 / π := fun _ => by positivity
  let L₀ : FramedLink ((𝓡 2).prod 𝓘(ℝ)) (S.carrier × openUnitInterval) :=
    ⟨2, fun j => (γ j).verticalBand (h j) (1 / π),
      isFramedLinkBand_verticalBand _ _ _ hw fun i j hij => .inr (hanti hij)⟩
  have hcl := contMDiff_closureMap e
  have hf := hcl.comp (Skein.contMDiff_raise (I := 𝓡 2) (F := S.carrier))
  have hg := hcl.comp (Skein.contMDiff_lower (I := 𝓡 2) (F := S.carrier))
  have hfi := (injective_closureMap e).comp (Skein.raise_injective (F := S.carrier))
  have hgi := (injective_closureMap e).comp (Skein.lower_injective (F := S.carrier))
  have hfo := (isOrientationPreserving_closureMap e he).comp
    (Skein.isOrientationPreserving_raise S.orientation) (hcl.mdifferentiable (by simp))
    (Skein.contMDiff_raise.mdifferentiable (by simp))
  have hgo := (isOrientationPreserving_closureMap e he).comp
    (Skein.isOrientationPreserving_lower S.orientation) (hcl.mdifferentiable (by simp))
    (Skein.contMDiff_lower.mdifferentiable (by simp))
  have hfg : Disjoint (range (closureMap e ∘ Skein.raise))
      (range (closureMap e ∘ Skein.lower)) := by
    rw [range_comp, range_comp, disjoint_image_iff (injective_closureMap e)]
    exact Skein.disjoint_range_raise_lower
  have hd : Disjoint (L.map hf hfi hfo.injective_mfderiv).image
      (L₀.map hg hgi hgo.injective_mfderiv).image := by
    rw [FramedLink.image_map, FramedLink.image_map]
    exact hfg.mono (image_subset_range _ _) (image_subset_range _ _)
  have hband : ∀ (j : Fin 2) (τ : ℝ), (h j : ℝ) / 2 = τ → ∀ t,
      tangentMap ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (closureMap e ∘ Skein.lower) (L₀.band j t) =
        tangentMap ((𝓡 2).prod (𝓡 1)) (𝓡 3) e ⟨(γ j t, Circle.exp (2 * π * τ)),
          ((0 : EuclideanSpace ℝ (Fin 2)),
            TQFT.circleVelocity (Circle.exp (2 * π * τ)) 1)⟩ := by
    intro j τ hτ t
    show tangentMap _ _ _ ((γ j).verticalBand (h j) (1 / π) t) = _
    rw [tangentMap_comp_at _ (hcl.mdifferentiable (by simp) _)
      (Skein.contMDiff_lower.mdifferentiable (by simp) _), Skein.lower_eq_vmap,
      tangentMap_vmap_verticalBand, tangentMap_closureMap_verticalBand,
      show ((Skein.lowerHalf.toFun (h j) : openUnitInterval) : ℝ) = τ by
        show Skein.lowerHalf.lo + (Skein.lowerHalf.hi - Skein.lowerHalf.lo) * (h j : ℝ) = τ
        simp [Skein.lowerHalf, ← hτ]; ring,
      show 2 * π * ((Skein.lowerHalf.hi - Skein.lowerHalf.lo) * (1 / π)) = 1 by
        simp [Skein.lowerHalf]; field_simp]
  refine ⟨L.map hf hfi hfo.injective_mfderiv, L₀.map hg hgi hgo.injective_mfderiv, hd, rfl,
    FramedLink.support_map _ _ _ _, fun t => hband 0 (1 / 3) (by norm_num [h]) t,
    fun t => hband 1 (1 / 6) (by norm_num [h]) t, fun P Q => ?_⟩
  refine (SkeinModule.threadEach_union_map L L₀ (fun _ => X)
    (fun i => if (i : ℕ) = 0 then P else Q) hf hfi hfo hg hgi hgo hfg hd).trans ?_
  rw [SkeinModule.threadEach_X]
  have hstack : (SkeinModule.threadEach (Skein.thickeningOrientation S.orientation) a L₀
      (fun i => if (i : ℕ) = 0 then P else Q) : SkeinAlgebra S.orientation ℂ a) =
      aeval (SkeinAlgebra.mk S.orientation ℂ a c.flatLift) P *
        aeval (SkeinAlgebra.mk S.orientation ℂ a l.flatLift) Q :=
    (SkeinAlgebra.threadEach_verticalBand γ (L := L₀) (Equiv.refl _) hanti hw (fun _ => rfl)
      fun i => if (i : ℕ) = 0 then P else Q).trans (by simp [γ, List.ofFn_succ])
  rw [← hstack]
  generalize (SkeinModule.threadEach (Skein.thickeningOrientation S.orientation) a L₀
      (fun i => if (i : ℕ) = 0 then P else Q) : SkeinAlgebra S.orientation ℂ a) = y
  show SkeinModule.union₂ ℂ a hf hfi hfo hg hgi hgo hfg (SkeinModule.mk _ ℂ a L) y = _
  induction y using SkeinAlgebra.induction_on with
  | h0 =>
    rw [mul_zero, map_zero]
    exact map_zero _
  | hadd y z hy hz => rw [mul_add, map_add, ← hy, ← hz]; exact map_add _ _ _
  | hmk s K =>
    rw [mul_smul_comm, map_smul, SkeinAlgebra.mk_mul_mk]
    refine (map_smul _ _ _).trans (congrArg (s • ·) ?_)
    refine (SkeinModule.union₂_mk (R := ℂ) (A := a) hf hfi hfo hg hgi hgo hfg L K).trans
      (Eq.trans ?_ (SkeinModule.map_mk hcl (injective_closureMap e)
        (isOrientationPreserving_closureMap e he) (L.stack K)).symm)
    refine SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_)
    rw [FramedLink.support_union, FramedLink.support_map, FramedLink.support_map,
      FramedLink.support_map, FramedLink.stack, FramedLink.support_union, FramedLink.support_map,
      FramedLink.support_map, image_union, image_image, image_image,
      tangentMap_comp (hcl.mdifferentiable (by simp))
        (Skein.contMDiff_raise.mdifferentiable (by simp)),
      tangentMap_comp (hcl.mdifferentiable (by simp))
        (Skein.contMDiff_lower.mdifferentiable (by simp))]
    rfl

open BHMVPlanar StandardSurface HandlebodyProfile RegularFunction
open Skein.Encircling (loopEigen)

/-- **The trace on a slice as a value of a closure**: the closure of a skein that keeps the slice,
stacked on the projections to the slice, has the value of the trace on the slice. -/
theorem finrank_mul_apply_closure_basis {g : ℕ} {N : ClosedOrientedManifold 3}
    [ConnectedSpace N.carrier]
    (d : (Surface (g + 1) × Circle) ≃ₘ^∞⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ N.carrier)
    (hd : IsOrientationPreserving
      ((StandardCollar.surface (g + 1)).orientation.prod TQFT.circleOrientation) N.orientation d)
    {r j : ℕ} (hr : 3 ≤ r) {A : ℂˣ} (hA : IsPrimitiveRoot A (4 * r)) (hjr : j + 1 < r)
    (Φ : SkeinModule N.orientation ℂ A →ₗ[ℂ] ℂ)
    (hΦ : ∀ (K : FramedLink (𝓡 3) N.carrier) v, N.IsPairValue (2 * r) A K v →
      v = Φ (SkeinModule.mk N.orientation ℂ A K))
    (y : SkeinAlgebra (StandardCollar.orientation (g + 1)) ℂ A)
    (hy : ∀ v ∈ petalSlice A g j,
      bhmvRepresentation ℂ A (StandardCollar.isBoundaryCollar (g + 1)) y v ∈ petalSlice A g j) :
    (Module.finrank ℂ (bhmvStateSpace ℂ A [g + 1]) : ℂ) *
        Φ (closure (S := StandardCollar.surface (g + 1)) d hd ℂ A (y *
          (aeval (SkeinAlgebra.mk (StandardCollar.orientation (g + 1)) ℂ A
              (chordCurve (g + 1) g.succ_pos).flatLift)
              (Lagrange.basis (Finset.range (r - 1)) (loopEigen A) j) *
            aeval (SkeinAlgebra.mk (StandardCollar.orientation (g + 1)) ℂ A
              (arcCurve (g + 1) true g.succ_pos).flatLift)
              (Lagrange.basis (Finset.range (r - 1)) (loopEigen A) (j / 2))))) =
      LinearMap.trace ℂ (petalSlice A g j)
          ((bhmvRepresentation ℂ A (StandardCollar.isBoundaryCollar (g + 1)) y).restrict hy) *
        Φ (SkeinModule.mk N.orientation ℂ A (FramedLink.emptyLink _ _)) := by
  have := finite_bhmvStateSpace (orderOf_pos_iff.1 (by rw [← hA.eq_orderOf]; omega)) (fun h => by
    have := Nat.le_of_dvd (by norm_num) (hA.dvd_of_pow_eq_one 4 h)
    omega) [g + 1]
  have : ConnectedSpace (StandardCollar.surface (g + 1)).carrier :=
    inferInstanceAs (ConnectedSpace (Surface (g + 1)))
  refine (finrank_mul_apply_closure (S := StandardCollar.surface (g + 1)) d hd (p := 2 * r)
    (by omega) (by rw [← mul_assoc]; exact IsPrimitiveRoot.coe_units_iff.2 hA)
    (StandardCollar.isBoundaryCollar (g + 1)) Φ hΦ _).trans ?_
  have key := trace_mul_aeval_basis_petalSlice hA (by omega : 2 ≤ r)
    (Nat.cast_ne_zero.2 (by omega)) hjr
    (bhmvRepresentation ℂ A (StandardCollar.isBoundaryCollar (g + 1)) y) hy
  rw [aeval_algHom_apply, aeval_algHom_apply, ← map_mul, ← map_mul] at key
  exact congrArg (· * Φ (SkeinModule.mk N.orientation ℂ A (FramedLink.emptyLink _ _))) key

end Canon.TraceClosure

end
