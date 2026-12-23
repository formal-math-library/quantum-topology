import Canon.Other.Proofs.Lemmas.QuantumInvariant.NullSkein
import Canon.Other.Proofs.Lemmas.Skein.Peripheral.FilledLoop
import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket
import Canon.Other.Proofs.QuantumInvariant.QuantumRep.Coloured

/-!
# Forgetting punctures of colour zero

A loop around a puncture is a trivial circle in the surface with the puncture filled in, and
colour `0` gives it that value.  So the operators of a surface with all punctures coloured `0` map
to the operators of the surface without marked points, commuting with the mapping classes.

## Main definitions

* `Canon.QuantumRep.forgetPointsClass`: the mapping class of the surface without marked points;
* `Canon.QuantumRep.forgetColourZero`: the map of operator algebras.

## Main results

* `Canon.QuantumRep.forgetColourZero_representation`: it commutes with the representations;
* `Canon.QuantumRep.not_isOfFinOrder_of_forget`: an operator moved by every power of the forgotten
  class gives an image of infinite order.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.QuantumRep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  (o : ManifoldOrientation I M) {P : Finset M}

/-- A diffeomorphism preserving the marked points, as one of the surface without marked points. -/
def forgetPointsDiffeo : markedDiffeomorphismGroup o (P : Set M) →*
    markedDiffeomorphismGroup o (∅ : Set M) where
  toFun f := ⟨(f : M ≃ₜ M), f.2.1, f.2.2.1, Set.image_empty _⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The mapping class of the surface without marked points given by one with marked points. -/
def forgetPointsClass : MappingClassGroup o (P : Set M) →* MappingClassGroup o (∅ : Set M) :=
  QuotientGroup.map _ _ (forgetPointsDiffeo o) fun _ ⟨F, G, hF, hG, hGF, hFG, _, h0, h1⟩ =>
    ⟨F, G, hF, hG, hGF, hFG, fun _ _ hp => (Set.notMem_empty _ hp).elim, h0, h1⟩

variable [Fact (Module.finrank ℝ E = 2)] (R : Type*) [CommRing R] (A : Rˣ)

/-- The inclusion of the punctured surface carries null skeins to null skeins. -/
lemma map_val_mem_nullSkeinIdeal {x : SkeinAlgebra (o.restrict (puncturedOpens P)) R A}
    (hx : x ∈ nullSkeinIdeal (o.restrict (puncturedOpens P)) R A) :
    SkeinAlgebra.inducedMap R A contMDiff_subtype_val Subtype.val_injective
      (o.isOrientationPreserving_restrict _) x ∈ nullSkeinIdeal o R A :=
  (mem_nullSkeinIdeal o R A).2 fun G genera c hc e he hei heo => by
    rw [← SkeinAlgebra.map_map he hei heo contMDiff_subtype_val Subtype.val_injective
      (o.isOrientationPreserving_restrict _) x]
    exact (mem_nullSkeinIdeal _ R A).1 hx G genera c hc _ _ _ _

/-- The operators of the punctured surface as operators of the surface. -/
def fillOperator : OperatorAlgebra (o.restrict (puncturedOpens P)) R A →ₐ[R]
    OperatorAlgebra o R A :=
  Ideal.quotientMapₐ _ _ fun _ hx => map_val_mem_nullSkeinIdeal o R A hx

variable [BoundarylessManifold I M] {o}

/-- In the operators of the surface a loop around a marked point has the eigenvalue of
colour `0`. -/
theorem fillOperator_flatLift {p : M} {γ : SimpleClosedCurve I (puncturedOpens P)}
    (hγ : γ.IsPeripheralAt p) :
    fillOperator o R A (Ideal.Quotient.mk _ (SkeinAlgebra.mk _ R A γ.flatLift)) =
      algebraMap R _ (meridianEigenvalue A 0) := by
  have hδ : meridianEigenvalue A 0 = -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) := by
    simp only [meridianEigenvalue, ← inv_pow, Units.val_pow_eq_pow_val]
    ring
  rw [hδ, ← Ideal.Quotient.mk_algebraMap]
  show Ideal.Quotient.mk _ (SkeinAlgebra.inducedMap R A contMDiff_subtype_val Subtype.val_injective
    (o.isOrientationPreserving_restrict (puncturedOpens P))
    (SkeinAlgebra.mk (o.restrict (puncturedOpens P)) R A γ.flatLift)) = _
  refine Ideal.Quotient.eq.2 ((mem_nullSkeinIdeal o R A).2 fun G genera c hc e he hei heo => ?_)
  have hs : ContMDiff (I.prod 𝓘(ℝ)) (𝓡 3) ∞ (Subtype.val ∘ c ∘ Prod.map e id) :=
    contMDiff_subtype_val.comp (hc.contMDiff.comp (Skein.contMDiff_thicken he))
  have hi : Function.Injective (Subtype.val ∘ c ∘ Prod.map e id) :=
    Subtype.val_injective.comp (hc.injective.comp (hei.prodMap Function.injective_id))
  have ho : IsOrientationPreserving (Skein.thickeningOrientation o) (standardOrientation 3)
      (Subtype.val ∘ c ∘ Prod.map e id) :=
    (isOrientationPreserving_standardHandlebodyOrientation genera).comp
      (hc.isOrientationPreserving.comp (Skein.isOrientationPreserving_thicken he heo)
        (hc.contMDiff.mdifferentiable (by simp))
        ((Skein.contMDiff_thicken he).mdifferentiable (by simp)))
      (contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp))
      ((hc.contMDiff.comp (Skein.contMDiff_thicken he)).mdifferentiable (by simp))
  have h := Skein.map_val_flatLift_of_isPeripheralAt Fact.out o hs hi ho
    (Units.val_mk0 (two_ne_zero (α := ℂ))) (Skein.SpaceBracket.spaceBracket _)
    (by rw [SkeinAlgebra.one_eq_mk]
        refine ne_of_eq_of_ne ((congrArg _ ((SkeinModule.map_mk ..).trans ?_)).trans
          (Skein.SpaceBracket.spaceBracket_empty _)) one_ne_zero
        exact SkeinModule.mk_eq_mk_of_isIsotopic
          (FramedLink.isIsotopic_of_band_eq (Equiv.refl _) fun i => i.elim0)) hγ R A
  rw [h, sub_self, map_zero, map_zero]

variable {R A} {c : ↥(P : Set M) → suTwoColours (orderOf (A ^ 4))}

lemma meridianIdeal_le_ker_fillOperator (hc : ∀ p, (c p : ℕ) = 0) {x}
    (hx : x ∈ meridianIdeal o R A fun p => (c p : ℕ)) : fillOperator o R A x = 0 :=
  (TwoSidedIdeal.mem_ker _).1 (mem_of_mem_meridianIdeal
    (J := TwoSidedIdeal.ker (fillOperator o R A)) (fun p γ hγ => (TwoSidedIdeal.mem_ker _).2 (by
      rw [map_sub, fillOperator_flatLift R A hγ, AlgHom.commutes, hc p, sub_self])) hx)

/-- The operators of a surface with all marked points coloured `0` as operators of the surface
without marked points. -/
def forgetColourZero (hc : ∀ p, (c p : ℕ) = 0) :
    ColouredOperatorAlgebra o R A c →ₐ[R] OperatorAlgebra o R A :=
  Ideal.Quotient.liftₐ _ (fillOperator o R A) fun _ hx =>
    meridianIdeal_le_ker_fillOperator hc hx

/-- Forgetting the points of colour `0` commutes with the representations. -/
theorem forgetColourZero_representation (hc : ∀ p, (c p : ℕ) = 0)
    (φ : colourPreservingSubgroup o (fun p => (c p : ℕ))) (x : ColouredOperatorAlgebra o R A c) :
    forgetColourZero hc (colouredQuantumRepresentation o R A c φ x) =
      quantumRepresentation o R A (forgetPointsClass o (φ : MappingClassGroup o (P : Set M)))
        (forgetColourZero hc x) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨φ, hφ⟩ := φ
  obtain ⟨f, rfl⟩ := MappingClassGroup.mk_surjective o (P : Set M) φ
  have hv := o.isOrientationPreserving_restrict (puncturedOpens P)
  have h₁ := SkeinAlgebra.map_map (contMDiff_subtype_val (n := ∞)) Subtype.val_injective hv
    (contMDiff_puncturedMap f) (injective_puncturedMap f) (isOrientationPreserving_puncturedMap f) x
  have h₂ := SkeinAlgebra.map_map f.2.1.1 (f : M ≃ₜ M).injective f.2.2.1
    (contMDiff_subtype_val (n := ∞)) Subtype.val_injective hv x
  exact congrArg (Ideal.Quotient.mk (nullSkeinIdeal o R A)) (h₁.symm.trans h₂)

/-- If every positive power of the class without marked points moves an operator that comes from
the punctured surface, the image at colour `0` has infinite order. -/
theorem not_isOfFinOrder_of_forget (hc : ∀ p, (c p : ℕ) = 0)
    (φ : colourPreservingSubgroup o (fun p => (c p : ℕ)))
    (h : ∀ k, 0 < k → ∃ x : ColouredOperatorAlgebra o R A c,
      quantumRepresentation o R A (forgetPointsClass o (φ : MappingClassGroup o (P : Set M)) ^ k)
        (forgetColourZero hc x) ≠ forgetColourZero hc x) :
    ¬ IsOfFinOrder (colouredQuantumRepresentation o R A c φ) := fun hf => by
  obtain ⟨k, hk, e⟩ := isOfFinOrder_iff_pow_eq_one.1 hf
  obtain ⟨x, hx⟩ := h k hk
  refine hx ?_
  rw [← map_pow] at e
  rw [← map_pow, ← SubmonoidClass.coe_pow,
    ← forgetColourZero_representation hc, e,
    AlgEquiv.one_apply]

end Canon.QuantumRep

end
