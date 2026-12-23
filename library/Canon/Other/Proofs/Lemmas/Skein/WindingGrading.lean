import Canon.Other.Proofs.Lemmas.Skein.FramedLink.CyclicWinding
import Canon.Other.Proofs.Skein.SkeinAlgebra

/-!
# The automorphisms of the skein algebra by the parity of winding

For a map of the surface to the circle the sign of the total winding is multiplicative on stacks
and is the same on the three links of a skein relation. Multiplying each link by it is an
involutive automorphism of the skein algebra, at every parameter.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]

omit [FiniteDimensional ℝ E] in
/-- The winding sign of a stack is the product of those of the two links. -/
theorem FramedLink.windingSign_stack (p : F → Circle)
    (L K : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)) :
    (L.stack K).windingSign (fun x => p x.1) =
      L.windingSign (fun x => p x.1) * K.windingSign (fun x => p x.1) := by
  unfold windingSign
  refine (Fin.prod_univ_add _).trans (congrArg₂ (· * ·) ?_ ?_) <;>
    refine Finset.prod_congr rfl fun i _ => congrArg loopSign (funext fun t => ?_)
  · simp only [curve, stack, union, map]
    erw [Fin.append_left]
    rfl
  · simp only [curve, stack, union, map]
    erw [Fin.append_right]
    rfl

variable [T2Space F] {p : F → Circle}
  (hp : MDifferentiable I 𝓘(ℝ, ℂ) fun x => (p x : ℂ))
  (o : ManifoldOrientation I F) (R : Type*) [CommRing R] (A : Rˣ)

namespace SkeinAlgebra

/-- The linear map that multiplies each link by the sign of its winding. -/
def windingMap : SkeinAlgebra o R A →ₗ[R] SkeinAlgebra o R A :=
  have hπ : MDifferentiable (I.prod 𝓘(ℝ)) 𝓘(ℝ, ℂ) fun x : F × openUnitInterval => (p x.1 : ℂ) :=
    hp.comp mdifferentiable_fst
  SkeinModule.lift (fun L => ((L.windingSign (fun x => p x.1) : ℤ) : R) • mk o R A L)
    (fun L L' h => by
      rw [FramedLink.windingSign_of_isotopyStep
        (Topology.IsInducing.subtypeVal.continuous_iff.2 hπ.continuous) h,
        mk_eq_of_isIsotopic o R A (.rel _ _ h)])
    (fun L LA LB h => by
      obtain ⟨φ, K, hφ, hL, hLA, hLB⟩ := h
      rw [← FramedLink.windingSign_eq_of_agreesWith hφ hπ hL hLA,
        ← FramedLink.windingSign_eq_of_agreesWith hφ hπ hL hLB]
      have key : mk o R A L = (A : R) • mk o R A LA + (↑A⁻¹ : R) • mk o R A LB :=
        SkeinModule.mk_kauffmanTriple ⟨φ, K, hφ, hL, hLA, hLB⟩
      rw [key, smul_add, smul_comm, smul_comm (_ : R) (↑A⁻¹ : R)])
    fun L L' h => by
      obtain ⟨φ, hφ, hU⟩ := h
      have h0 : Skein.AgreesWith φ L.support ∅ L := ⟨hU.1, by simp [Skein.localPiece]⟩
      rw [FramedLink.windingSign_eq_of_agreesWith hφ hπ h0 hU]
      have key : mk o R A L' = -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) • mk o R A L :=
        SkeinModule.mk_trivialCircleExtension ⟨φ, hφ, hU⟩
      rw [key, smul_comm]

theorem windingMap_mk (L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)) :
    windingMap hp o R A (mk o R A L) =
      ((L.windingSign (fun x => p x.1) : ℤ) : R) • mk o R A L := by
  unfold windingMap
  exact SkeinModule.lift_mk _ _ _ _ L

/-- The winding map is an involution. -/
theorem windingMap_windingMap (x : SkeinAlgebra o R A) :
    windingMap hp o R A (windingMap hp o R A x) = x := by
  induction x using induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hmk r L =>
    simp only [map_smul, windingMap_mk, smul_smul]
    rw [mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
      Int.cast_one, mul_one]

/-- The automorphism of the skein algebra that multiplies each link by the sign of its winding
under a map to the circle. -/
def windingEquiv : SkeinAlgebra o R A ≃ₐ[R] SkeinAlgebra o R A :=
  AlgEquiv.ofLinearEquiv
    (LinearEquiv.ofInvolutive (windingMap hp o R A) (windingMap_windingMap hp o R A))
    (by
      show windingMap hp o R A (mk o R A _) = _
      have he : (FramedLink.emptyLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)).windingSign
          (fun x => p x.1) = 1 := Finset.prod_eq_one fun i _ => Fin.elim0 i
      rw [windingMap_mk, he, Units.val_one, Int.cast_one, one_smul]
      rfl)
    (fun x y => by
      show windingMap hp o R A (x * y) = windingMap hp o R A x * windingMap hp o R A y
      induction x using induction_on with
      | h0 => simp
      | hadd a b ha hb => simp only [add_mul, map_add, ha, hb]
      | hmk r L =>
      induction y using induction_on with
      | h0 => simp
      | hadd a b ha hb => simp only [mul_add, map_add, ha, hb]
      | hmk s K =>
        simp only [smul_mul_assoc, mul_smul_comm, map_smul, mk_mul_mk, windingMap_mk,
          FramedLink.windingSign_stack, Units.val_mul, Int.cast_mul, smul_smul]
        ring_nf)

theorem windingEquiv_mk (L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)) :
    windingEquiv hp o R A (mk o R A L) =
      ((L.windingSign (fun x => p x.1) : ℤ) : R) • mk o R A L :=
  windingMap_mk hp o R A L

end SkeinAlgebra

end Canon
