import Canon.Other.Proofs.Lemmas.Manifold.Surface.MarkedTransport
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ForgetPuncture
import Canon.Other.Proofs.Lemmas.QuantumInvariant.QuantumRep.PuncturedTransport
import Canon.Other.Proofs.QuantumInvariant.QuantumRep.AMU

/-!
# The SO(3) property from the surface without marked points, on diffeomorphic surfaces

An operator of the punctured surface that every power of the forgotten class moves is carried by a
diffeomorphism to one of the other surface that every power of the conjugated class moves, so with
all marked points of colour `0` the conjugated class has infinite order.

## Main results

* `Canon.QuantumRep.quantumRepresentation_classEquiv`: the representation of a conjugated class;
* `Canon.QuantumRep.satisfiesSOThreeAMU_classEquiv_of_forget`: the SO(3) property of the
  conjugated class.
-/

noncomputable section

open Set Canon.MarkedTransport
open scoped Manifold ContDiff

namespace Canon.QuantumRep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Fact (Module.finrank ℝ E = 2)]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {M' : Type*} [TopologicalSpace M'] [T2Space M'] [ChartedSpace H M'] [IsManifold I ∞ M']
  {o : ManifoldOrientation I M} {o' : ManifoldOrientation I M'}
  (Θ : M ≃ₘ⟮I, I⟯ M') (hΘ : IsOrientationPreserving o o' Θ)

/-- A conjugated mapping class acts through the isomorphism of operator algebras. -/
theorem quantumRepresentation_classEquiv (R : Type*) [CommRing R] (A : Rˣ)
    (φ : MappingClassGroup o (∅ : Set M)) (x : OperatorAlgebra o R A) :
    quantumRepresentation o' R A (classEquiv Θ hΘ (image_empty Θ) φ)
        (operatorEquiv R A Θ hΘ x) =
      operatorEquiv R A Θ hΘ (quantumRepresentation o R A φ x) := by
  obtain ⟨f, rfl⟩ := MappingClassGroup.mk_surjective o (∅ : Set M) φ
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  show quantumRepresentation o' R A _
    (Ideal.Quotient.mk _ (SkeinAlgebra.inducedMap R A Θ.contMDiff Θ.injective hΘ x)) = _
  rw [classEquiv_mk, quantumRepresentation_mk_apply, quantumRepresentation_mk_apply]
  refine congrArg (Ideal.Quotient.mk _) ?_
  refine (SkeinAlgebra.map_map _ _ _ Θ.contMDiff Θ.injective hΘ x).symm.trans (Eq.trans ?_
    (SkeinAlgebra.map_map Θ.contMDiff Θ.injective hΘ f.2.1.1 (f : M ≃ₜ M).injective f.2.2.1 x))
  congr 2
  funext p
  exact congrArg (fun q => Θ ((f : M ≃ₜ M) q)) (Θ.symm_apply_apply p)

variable {P : Finset M} {P' : Finset M'} (hP : Θ '' (P : Set M) = (P' : Set M'))

omit [Fact (Module.finrank ℝ E = 2)] [T2Space M] [T2Space M'] in
/-- Forgetting the marked points commutes with conjugation. -/
theorem forgetPointsClass_classEquiv (φ : MappingClassGroup o (P : Set M)) :
    forgetPointsClass o' (classEquiv Θ hΘ hP φ) =
      classEquiv Θ hΘ (image_empty Θ) (forgetPointsClass o φ) := by
  obtain ⟨f, rfl⟩ := MappingClassGroup.mk_surjective o (P : Set M) φ
  rfl

include hΘ hP in
/-- A diffeomorphism carries operators of the punctured surface to operators of the punctured
surface. -/
theorem operatorEquiv_mem_range_fillOperator (R : Type*) [CommRing R] (A : Rˣ)
    {x : OperatorAlgebra o R A} (hx : x ∈ range (fillOperator o R A (P := P))) :
    operatorEquiv R A Θ hΘ x ∈ range (fillOperator o' R A (P := P')) := by
  obtain ⟨y, rfl⟩ := hx
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  let g := puncturedDiffeo Θ hP
  have hg : ContMDiff I I ∞ g := g.contMDiff
  have hgo := isOrientationPreserving_puncturedDiffeo Θ hΘ hP
  have hgi : Function.Injective g := g.injective
  have key : SkeinAlgebra.inducedMap R A (contMDiff_subtype_val (n := ∞)) Subtype.val_injective
      (o'.isOrientationPreserving_restrict (puncturedOpens P'))
        (SkeinAlgebra.inducedMap R A hg hgi hgo y) =
      SkeinAlgebra.inducedMap R A Θ.contMDiff Θ.injective hΘ
        (SkeinAlgebra.inducedMap R A (contMDiff_subtype_val (n := ∞)) Subtype.val_injective
          (o.isOrientationPreserving_restrict (puncturedOpens P)) y) :=
    (SkeinAlgebra.map_map (contMDiff_subtype_val (n := ∞)) Subtype.val_injective
      (o'.isOrientationPreserving_restrict (puncturedOpens P')) hg hgi hgo y).symm.trans
    (SkeinAlgebra.map_map Θ.contMDiff Θ.injective hΘ (contMDiff_subtype_val (n := ∞))
      Subtype.val_injective (o.isOrientationPreserving_restrict (puncturedOpens P)) y)
  refine ⟨operatorMap R A hg hgi hgo (Ideal.Quotient.mk _ y), ?_⟩
  exact congrArg (Ideal.Quotient.mk (nullSkeinIdeal o' R A)) key

variable [BoundarylessManifold I M']

/-- If at all large odd levels every power of the class without marked points moves an operator
that comes from the punctured surface, the conjugated class satisfies the SO(3) AMU property. -/
theorem satisfiesSOThreeAMU_classEquiv_of_forget {φ : MappingClassGroup o (P : Set M)}
    (h : ∃ r₀ : ℕ, ∀ r ≥ r₀, Odd r → ∀ A : ℂˣ, IsPrimitiveRoot A (2 * r) → ∀ N : ℕ, 0 < N →
      ∃ x ∈ range (fillOperator o ℂ A (P := P)),
        (quantumRepresentation o ℂ A (forgetPointsClass o φ) ^ N) x ≠ x) :
    HasInfiniteOrderAtLargeSOThreeLevels (classEquiv Θ hΘ hP φ) := by
  obtain ⟨r₀, hr₀⟩ := h
  refine ⟨max r₀ 2, fun r hr hodd A hA => ?_⟩
  have hord : orderOf (A ^ 4) = r := by
    have h4 := (hA.pow (by omega) rfl).pow_of_coprime 2 (Nat.coprime_two_left.2 hodd)
    rw [← pow_mul] at h4
    exact h4.eq_orderOf.symm
  have hzero : 0 ∈ suTwoColours (orderOf (A ^ 4)) := by
    simp only [suTwoColours, hord, Finset.mem_range]
    omega
  refine ⟨fun _ => ⟨0, hzero⟩, fun _ => ?_, fun _ => rfl, ?_⟩
  · simp only [soThreeColours, suTwoColours, Finset.mem_filter, Finset.mem_range, Even.zero,
      and_true]
    omega
  refine not_isOfFinOrder_of_forget (fun _ => rfl) _ fun k hk => ?_
  obtain ⟨x, hx, hne⟩ := hr₀ r (le_of_max_le_left hr) hodd A hA k hk
  obtain ⟨y, hy⟩ := operatorEquiv_mem_range_fillOperator Θ hΘ hP ℂ A hx
  refine ⟨Ideal.Quotient.mk _ y, fun e => hne ?_⟩
  have e' : quantumRepresentation o' ℂ A (forgetPointsClass o' (classEquiv Θ hΘ hP φ) ^ k)
      (fillOperator o' ℂ A y) = fillOperator o' ℂ A y := e
  rw [hy, forgetPointsClass_classEquiv, ← map_pow, quantumRepresentation_classEquiv,
    map_pow] at e'
  exact (operatorEquiv ℂ A Θ hΘ).injective e'

end Canon.QuantumRep

end
