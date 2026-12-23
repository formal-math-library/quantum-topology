import Canon.Other.Proofs.Lemmas.Manifold.Surface.MarkedTransport
import Canon.Other.Proofs.Lemmas.QuantumInvariant.QuantumRep.Transport
import Canon.Other.Proofs.QuantumInvariant.QuantumRep.Coloured

/-!
# Quantum representations of diffeomorphic coloured surfaces

An orientation preserving diffeomorphism that carries one set of coloured points onto another
restricts to the punctured surfaces. It carries the loops around the punctures to such loops, so
maps one coloured operator algebra onto the other, and the action of a mapping class to that of
the conjugated class.

## Main definitions

* `Canon.QuantumRep.puncturedDiffeo`: the diffeomorphism of the punctured surfaces;
* `Canon.QuantumRep.colouredMap`: the map of coloured operator algebras.

## Main results

* `Canon.QuantumRep.colouredMap_surjective`;
* `Canon.QuantumRep.colouredQuantumRepresentation_classEquiv`.
-/

noncomputable section

open Set Canon.MarkedTransport
open scoped Manifold ContDiff

namespace Canon.QuantumRep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {M' : Type*} [TopologicalSpace M'] [T2Space M'] [ChartedSpace H M'] [IsManifold I ∞ M']
  {o : ManifoldOrientation I M} {o' : ManifoldOrientation I M'}
  {P : Finset M} {P' : Finset M'}
  (Θ : M ≃ₘ⟮I, I⟯ M') (hΘ : IsOrientationPreserving o o' Θ)
  (hP : Θ '' (P : Set M) = (P' : Set M'))

/-- A diffeomorphism carrying the marked points onto the marked points, on the punctured
surfaces. -/
def puncturedDiffeo : puncturedOpens P ≃ₘ⟮I, I⟯ puncturedOpens P' where
  toFun p := ⟨Θ p, fun h => p.2 (Θ.injective.mem_set_image.1 (hP.symm ▸ h))⟩
  invFun q := ⟨Θ.symm q, fun h => q.2 (hP ▸ ⟨_, h, Θ.apply_symm_apply q⟩)⟩
  left_inv p := Subtype.ext (Θ.symm_apply_apply p)
  right_inv q := Subtype.ext (Θ.apply_symm_apply q)
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff (puncturedOpens P') _).1
    (Θ.contMDiff.comp contMDiff_subtype_val)
  contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff (puncturedOpens P) _).1
    (Θ.symm.contMDiff.comp contMDiff_subtype_val)

include hΘ in
/-- The restriction preserves orientations. -/
theorem isOrientationPreserving_puncturedDiffeo :
    IsOrientationPreserving (o.restrict (puncturedOpens P)) (o'.restrict (puncturedOpens P'))
      (puncturedDiffeo Θ hP) := fun p => by
  have hg := (puncturedDiffeo Θ hP).contMDiff
  have hd : differential I I (Subtype.val : puncturedOpens P' → M') (puncturedDiffeo Θ hP p) ∘L
      differential I I (puncturedDiffeo Θ hP) p =
      differential I I Θ (p : M) ∘L
        differential I I (Subtype.val : puncturedOpens P → M) p :=
    ((mfderiv_comp p ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (hg.mdifferentiableAt (by simp))).symm).trans
      (mfderiv_comp (f := (Subtype.val : puncturedOpens P → M)) (g := (Θ : M → M')) p
        (Θ.contMDiff.mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)))
  refine PreservesOrientation.of_comp_left
    (o'.isOrientationPreserving_restrict (puncturedOpens P') (puncturedDiffeo Θ hP p)) ?_
  have h := (o.isOrientationPreserving_restrict (puncturedOpens P) p).comp (hΘ (p : M))
  rw [← ContinuousLinearMap.toLinearMap_comp] at h ⊢
  rw [hd]
  exact h

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold I ∞ M'] in
/-- A loop around a puncture goes to one around the image puncture. -/
theorem isPeripheralAt_mapCurve_puncturedDiffeo {p : M}
    {γ : SimpleClosedCurve I (puncturedOpens P)} (h : γ.IsPeripheralAt p) :
    (MarkedTransport.mapCurve (puncturedDiffeo Θ hP) γ).IsPeripheralAt (Θ p) := by
  obtain ⟨d, hd, hdγ, hdP⟩ := h
  refine ⟨Θ ∘ d, Θ.toHomeomorph.isEmbedding.comp hd, ?_, ?_⟩
  · rw [image_comp, hdγ, range_mapCurve, image_image, image_image]
    rfl
  · simp only [puncturedOpens, TopologicalSpace.Opens.coe_mk, sdiff_compl] at hdP ⊢
    rw [range_comp, ← hP, ← image_inter (f := ⇑Θ) Θ.injective]
    simpa [inf_eq_inter] using congrArg (Θ '' ·) hdP

variable [Fact (Module.finrank ℝ E = 2)] (R : Type*) [CommRing R] (A : Rˣ)

/-- The isomorphism of operator algebras of the punctured surfaces carries the meridian ideal of
a colouring into that of the colouring carried along. -/
theorem meridianIdeal_le_comap_operatorEquiv {c : ↥(P : Set M) → ℕ} {c' : ↥(P' : Set M') → ℕ}
    (hc : ∀ (p : ↥(P : Set M)) h, c' ⟨Θ p, h⟩ = c p) :
    meridianIdeal o R A c ≤ (meridianIdeal o' R A c').comap
      (operatorEquiv R A (puncturedDiffeo Θ hP)
        (isOrientationPreserving_puncturedDiffeo Θ hΘ hP)).toAlgHom := by
  obtain ⟨J, hJ⟩ : ∃ J : TwoSidedIdeal (OperatorAlgebra (o'.restrict (puncturedOpens P')) R A),
      J.asIdeal = meridianIdeal o' R A c' := ⟨_, rfl⟩
  have hJ' : ∀ y, y ∈ meridianIdeal o' R A c' ↔ y ∈ J := fun y => by
    rw [← hJ, TwoSidedIdeal.mem_asIdeal]
  intro x hx
  refine Ideal.mem_comap.2 ((hJ' _).2 ((TwoSidedIdeal.mem_comap _).1
    (mem_of_mem_meridianIdeal (fun p γ hγ => (TwoSidedIdeal.mem_comap _).2 ((hJ' _).1 ?_)) hx)))
  have hm : Θ (p : M) ∈ (P' : Set M') := hP ▸ mem_image_of_mem Θ p.2
  rw [map_sub, AlgHom.commutes, ← hc p hm]
  refine Set.mem_of_eq_of_mem ?_ (sub_mem_meridianIdeal (p := (⟨Θ p, hm⟩ : ↥(P' : Set M')))
    (isPeripheralAt_mapCurve_puncturedDiffeo Θ hP hγ))
  exact congrArg (Ideal.Quotient.mk _ · - _) (SkeinAlgebra.map_mk_flatLift R A
    (puncturedDiffeo Θ hP).contMDiff (puncturedDiffeo Θ hP).injective
    (isOrientationPreserving_puncturedDiffeo Θ hΘ hP) γ
    (MarkedTransport.mapCurve (puncturedDiffeo Θ hP) γ) fun _ => rfl)

variable {c : ↥(P : Set M) → suTwoColours (orderOf (A ^ 4))}
  {c' : ↥(P' : Set M') → suTwoColours (orderOf (A ^ 4))}
  (hc : ∀ (p : ↥(P : Set M)) h, c' ⟨Θ p, h⟩ = c p)

/-- The map of coloured operator algebras of a diffeomorphism of coloured surfaces. -/
def colouredMap : ColouredOperatorAlgebra o R A c →ₐ[R] ColouredOperatorAlgebra o' R A c' :=
  Ideal.quotientMapₐ _ _ (meridianIdeal_le_comap_operatorEquiv Θ hΘ hP R A
    fun p h => congrArg Subtype.val (hc p h))

/-- It is onto. -/
theorem colouredMap_surjective : Function.Surjective (colouredMap Θ hΘ hP R A hc) := by
  intro y
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨x, rfl⟩ := (operatorEquiv R A (puncturedDiffeo Θ hP)
    (isOrientationPreserving_puncturedDiffeo Θ hΘ hP)).surjective y
  exact ⟨Ideal.Quotient.mk _ x, rfl⟩

/-- The action of a class goes to that of the conjugated class. -/
theorem colouredQuantumRepresentation_classEquiv {φ : MappingClassGroup o (P : Set M)}
    (h : φ ∈ colourPreservingSubgroup o fun p => (c p : ℕ))
    (h' : classEquiv Θ hΘ hP φ ∈ colourPreservingSubgroup o' fun p => (c' p : ℕ))
    (z : ColouredOperatorAlgebra o R A c) :
    colouredQuantumRepresentation o' R A c' ⟨_, h'⟩ (colouredMap Θ hΘ hP R A hc z) =
      colouredMap Θ hΘ hP R A hc (colouredQuantumRepresentation o R A c ⟨φ, h⟩ z) := by
  obtain ⟨f, rfl⟩ := MappingClassGroup.mk_surjective o (P : Set M) φ
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  let e := puncturedDiffeo Θ hP
  have he := isOrientationPreserving_puncturedDiffeo Θ hΘ hP
  rw [colouredQuantumRepresentation_apply]
  show colouredQuantumRepresentation o' R A c' _ (Ideal.Quotient.mk _
      (operatorEquiv R A e he (Ideal.Quotient.mk _ x))) = _
  rw [colouredQuantumRepresentation_apply]
  show _ = Ideal.Quotient.mk _ (operatorEquiv R A e he
      (quantumRepresentation _ R A (MappingClassGroup.mk _ _ (restrictDiffeo f))
        (Ideal.Quotient.mk _ x)))
  rw [show restrictClass o' P' (classEquiv Θ hΘ hP (MappingClassGroup.mk o _ f)) =
    MappingClassGroup.mk _ _ (restrictDiffeo (markedEquiv Θ hΘ hP f)) from rfl]
  show Ideal.Quotient.mk _ (quantumRepresentation _ R A _
      (Ideal.Quotient.mk _ (SkeinAlgebra.inducedMap R A e.contMDiff e.injective he x))) = _
  rw [quantumRepresentation_mk_apply, quantumRepresentation_mk_apply]
  refine congrArg (Ideal.Quotient.mk _) (congrArg (Ideal.Quotient.mk _) ?_)
  refine (SkeinAlgebra.map_map _ _ _ e.contMDiff e.injective he x).symm.trans (Eq.trans ?_
    (SkeinAlgebra.map_map e.contMDiff e.injective he _ _ _ x))
  congr 2
  funext p
  exact Subtype.ext (congrArg (fun q => Θ ((f : M ≃ₜ M) q)) (Θ.symm_apply_apply p))

end Canon.QuantumRep

end
