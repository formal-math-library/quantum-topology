import Mathlib.Algebra.FreeAlgebra
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Canon.Other.Proofs.Lemmas.Skein.Torus.Assembly
import Canon.Other.Proofs.Lemmas.Skein.Torus.PeripheralSpanning
import Canon.Other.Proofs.Lemmas.Skein.Torus.ThreeGenerator.Independence

/-!
# The skein algebra of the torus by generators and relations

The three capped standard curves generate the skein algebra of the torus and satisfy the three
deformed commutators and the long relation. Under an embedding into the quantum torus that sends
them to the symmetric elements no other relations hold.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.Skein.Torus

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- The relators: three deformed commutators and the long relation, in a free algebra. -/
def torusRelators : Set (FreeAlgebra R (Fin 3)) :=
  let g : Fin 3 → FreeAlgebra R (Fin 3) := FreeAlgebra.ι R
  Set.range (fun i : Fin 3 => (A : R) • (g i * g (i + 1)) -
      ((A⁻¹ : Rˣ) : R) • (g (i + 1) * g i) -
        (((A ^ 2 : Rˣ) : R) - ((A ^ (-2 : ℤ) : Rˣ) : R)) • g (i + 2)) ∪
    {ThreeGenerator.longElement A g}

/-- The map of the free algebra onto the three capped curves. -/
def cappedLift : FreeAlgebra R (Fin 3) →ₐ[R] SkeinAlgebra orientation R A :=
  FreeAlgebra.lift R ![capping A (puncturedClass A x₁), capping A (puncturedClass A x₂),
    capping A (puncturedClass A x₃)]

/-- The capped curves generate the skein algebra of the torus. -/
lemma cappedLift_surjective : Function.Surjective (cappedLift A) := by
  rw [← AlgHom.range_eq_top, eq_top_iff]
  intro y _
  obtain ⟨z, rfl⟩ := capping_surjective R A y
  have hle : threeCurveSubalgebra A ≤ (cappedLift A).range.comap (capping A) := by
    refine Algebra.adjoin_le ?_
    rintro _ (rfl | rfl | rfl)
    exacts [⟨FreeAlgebra.ι R 0, by simp [cappedLift]⟩, ⟨FreeAlgebra.ι R 1, by simp [cappedLift]⟩,
      ⟨FreeAlgebra.ι R 2, by simp [cappedLift]⟩]
  refine hle ?_
  rw [threeCurveSubalgebra_eq_top (top_le_span_peripheralFamily A)]
  exact Algebra.mem_top

/-- The relators hold among the capped curves. -/
lemma cappedLift_relator {r : FreeAlgebra R (Fin 3)} (hr : r ∈ torusRelators A) :
    cappedLift A r = 0 := by
  have hsq : ((A ^ (-2 : ℤ) : Rˣ) : R) = (↑A⁻¹ : R) ^ 2 := by
    rw [zpow_neg, ← inv_zpow, zpow_two, Units.val_mul, pow_two]
  rcases hr with ⟨i, rfl⟩ | rfl
  · obtain ⟨h₁, h₂, h₃⟩ := commutator_relations A
    have e₁ := congrArg (capping A) h₁
    have e₂ := congrArg (capping A) h₂
    have e₃ := congrArg (capping A) h₃
    simp only [map_sub, map_smul, map_mul] at e₁ e₂ e₃
    fin_cases i <;>
      simp only [cappedLift, map_sub, map_smul, map_mul, FreeAlgebra.lift_ι_apply,
        Units.val_pow_eq_pow_val, hsq, sub_eq_zero] <;>
      assumption
  · have h := capping_longElement A
    simpa [longElement, ThreeGenerator.longElement, cappedLift, map_sub, map_add] using h

/-- Under an embedding into the quantum torus that sends threaded curves to symmetric elements,
the relators generate the kernel. -/
theorem ker_cappedLift
    (Υ : SkeinAlgebra orientation R A ≃ₐ[R] QuantumTorus.symmetricSubalgebra (A ^ 2))
    (hΥ : ∀ p q : ℤ, (Υ (threaded A p q) : QuantumTorus R (A ^ 2)) =
      QuantumTorus.symmetricMonomial A p q) :
    RingHom.ker (cappedLift A).toRingHom = (TwoSidedIdeal.span (torusRelators A)).asIdeal := by
  set J := (TwoSidedIdeal.span (torusRelators A)).asIdeal
  have hJ : J ≤ RingHom.ker (cappedLift A).toRingHom := fun y hy => by
    have hle : TwoSidedIdeal.span (torusRelators A) ≤ TwoSidedIdeal.ker (cappedLift A) :=
      TwoSidedIdeal.span_le.2 fun r hr => (TwoSidedIdeal.mem_ker _).2 (cappedLift_relator A hr)
    simpa [TwoSidedIdeal.mem_ker] using hle (TwoSidedIdeal.mem_asIdeal.1 hy)
  refine le_antisymm (fun y hy => ?_) hJ
  set π := Ideal.Quotient.mkₐ R J
  have hzero : ∀ r ∈ torusRelators A, π r = 0 := fun r hr =>
    Ideal.Quotient.eq_zero_iff_mem.2 (TwoSidedIdeal.mem_asIdeal.2 (TwoSidedIdeal.subset_span hr))
  let x : Fin 3 → FreeAlgebra R (Fin 3) ⧸ J := π ∘ FreeAlgebra.ι R
  have hgen : Algebra.adjoin R (Set.range x) = ⊤ := by
    rw [Set.range_comp, ← AlgHom.map_adjoin, FreeAlgebra.adjoin_range_ι, Algebra.map_top,
      AlgHom.range_eq_top]
    exact Ideal.Quotient.mkₐ_surjective R J
  have hsq : ((A ^ (-2 : ℤ) : Rˣ) : R) = (↑A⁻¹ : R) ^ 2 := by
    rw [zpow_neg, ← inv_zpow, zpow_two, Units.val_mul, pow_two]
  have hcyc : ThreeGenerator.CyclicRelations A x := fun i => by
    have h := hzero _ (Or.inl ⟨i, rfl⟩)
    simp only [map_sub, map_smul, map_mul, sub_eq_zero, Units.val_pow_eq_pow_val, hsq] at h
    exact h
  have hlong : ThreeGenerator.longElement A x = 0 := by
    have h := hzero _ (Or.inr rfl)
    simpa [ThreeGenerator.longElement, x, map_sub, map_add] using h
  let e : SkeinAlgebra orientation R A →ₐ[R] QuantumTorus R (A ^ 2) :=
    (QuantumTorus.symmetricSubalgebra (A ^ 2)).val.comp Υ.toAlgHom
  let φ : FreeAlgebra R (Fin 3) ⧸ J →ₐ[R] QuantumTorus R (A ^ 2) :=
    Ideal.Quotient.liftₐ J (e.comp (cappedLift A)) fun a ha =>
      (congrArg e (show cappedLift A a = 0 from hJ ha)).trans (map_zero e)
  have hinj := ThreeGenerator.injective_of_relations A hgen hcyc hlong φ fun i => by
    show e (cappedLift A (FreeAlgebra.ι R i)) = _
    obtain ⟨c₁, c₂, c₃⟩ := capping_standardCurves A
    rw [cappedLift, FreeAlgebra.lift_ι_apply]
    fin_cases i
    · exact (congrArg e c₁).trans (hΥ _ _)
    · exact (congrArg e c₂).trans (hΥ _ _)
    · exact (congrArg e c₃).trans (hΥ _ _)
  refine Ideal.Quotient.eq_zero_iff_mem.1 (hinj ?_)
  rw [map_zero]
  exact (congrArg e (show cappedLift A y = 0 from hy)).trans (map_zero e)

end Canon.Skein.Torus
