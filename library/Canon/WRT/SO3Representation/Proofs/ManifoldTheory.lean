/-
The SO(3) quantum representation is the action by mapping cylinders, at order r and at order 2r.
-/
import Canon.Lemmas.RefinedNotions.SO3Theory.Sign
import Canon.WRT.SO3Representation.Proofs.ManifoldSpan

/-!
# The `SO(3)` representation by mapping cylinders

Let `r ≥ 5` be prime and `A²` a primitive `r`-th root of unity, so that `A` has order `r` or `2r`.
The universal construction at `A`, on 3-manifolds without links, gives a space `V_r(S)` for every
surface `S`, on which the mapping cylinders of diffeomorphisms act.  This is the representation that
`WRT.IsSO3Representation` describes by coloured curves.

## Main results

* `RefinedNotions.SO3Theory.exists_linearEquiv_isSO3Representation_iff`: the comparison.
* `WRT.IsSO3Representation.isTheoryRepresentation`: the representation is that of the theory.
-/

open scoped Manifold ContDiff
open BordismB Function Set Skein WRT FurtherNotions FurtherNotions.QuantumAction

noncomputable section

namespace RefinedNotions.SO3Theory

variable {r : ℕ} {A : ℂˣ} {S : ExtendedSurface}

/-- The kernels at `A` and at `-A` are equal. -/
theorem stateKernel_neg (hr : Odd r) : stateKernel r (-A) S = stateKernel r A S := by
  ext x
  simp only [stateKernel, Submodule.mem_iInf, LinearMap.mem_ker]
  exact forall₂_congr fun E' N =>
    ⟨fun hx z => hx ⟨z.1, fun M => (isGluedValue_neg_iff hr).2 (z.2 M)⟩,
      fun hx z => hx ⟨z.1, fun M => (isGluedValue_neg_iff hr).1 (z.2 M)⟩⟩

/-- Two operators of one bordism are equal. -/
theorem eq_of_isBordismOperator {S' : ExtendedSurface} {C : ExtendedBordismB S S'}
    {U U' : StateSpace r A S →ₗ[ℂ] StateSpace r A S'}
    (hU : IsBordismOperator (fun M _ => StateSpace.mk r A M) C U)
    (hU' : IsBordismOperator (fun M _ => StateSpace.mk r A M) C U') : U = U' := by
  refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun M => LinearMap.ext_ring ?_)
  have := M.1.2
  obtain ⟨X, j₁, j₂, hg⟩ := ExtendedBordismB.exists_extendedGluing M.2 C
  exact (hU M.2 X ∅ ∅ j₁ j₂ hg (by simp)).trans (hU' M.2 X ∅ ∅ j₁ j₂ hg (by simp)).symm

variable {g : ℕ} {F : Type} [TopologicalSpace F] [T2Space F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]
  {Fg : Surface.ClosedOriented F g} {s : HeegaardSplitting Fg.orientation g}

/-- The quantum representation exists, at order `r` and at order `2r`. -/
theorem exists_isSO3Representation (s : HeegaardSplitting Fg.orientation g) (hr : Odd r)
    (h3 : 3 ≤ r) (hA : IsPrimitiveRoot (A ^ 2) r) : ∃ ρ, IsSO3Representation s r A ρ := by
  have h {B : ℂˣ} (hB : IsPrimitiveRoot B (2 * r)) : ∃ ρ, IsSO3Representation s r B ρ :=
    (existsUnique_isBHMVRepresentation s h3 hr hB).exists.imp fun _ =>
      (SO3Representation.isSO3Representation_iff_isBHMVRepresentation s hr h3 hB).2
  rcases isPrimitiveRoot_or_neg hr (IsPrimitiveRoot.coe_units_iff.2 hA) with h' | h'
  · exact h (IsPrimitiveRoot.coe_units_iff.1 h')
  · obtain ⟨B, rfl⟩ : ∃ B, A = -B := ⟨-A, (neg_neg A).symm⟩
    obtain ⟨ρ, hρ⟩ := h (B := B) (IsPrimitiveRoot.coe_units_iff.1 (by simpa using h'))
    exact hρ.exists_neg

/-- At order `2r` the space of a splitting is that of the theory, and the automorphisms which are
operators of mapping cylinders carry coloured curves. -/
private theorem exists_linearEquiv_of_two_mul (hr : r.Prime) (h5 : 5 ≤ r)
    (hA : IsPrimitiveRoot A (2 * r)) {e : F ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    {H : ExtendedBordismB ExtendedSurface.empty S}
    {j : H.toBordismB.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hH : IsFirstHandlebody s e H.toBordismB j) :
    ∃ Θ : BHMVSpace s ℂ A ≃ₗ[ℂ] StateSpace r A S,
      Θ (BHMVSpace.ofLink s ℂ A ∅) = StateSpace.mk r A H ∧
      ∀ (f : Surface.diffeoGroup Fg.orientation (∅ : Set F))
        (f' : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
        (hf' : S.surface.orientation.Preserves S.surface.orientation f'),
        (∀ x, f' (e x) = e ((f : F ≃ₜ F) x)) →
          ∃ T : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A, CarriesColouredCurves s A f T ∧
            IsBordismOperator (fun M _ => StateSpace.mk r A M)
              (ExtendedBordismB.mappingCylinder f' hf') (Θ.conj T.toLinearMap) := by
  have hodd : Odd r := hr.odd_of_ne_two (by omega)
  obtain ⟨ρ, hρ', -⟩ := existsUnique_isBHMVRepresentation s (by omega) hodd hA
  have hρ := (SO3Representation.isSO3Representation_iff_isBHMVRepresentation s hodd (by omega)
    hA).2 hρ'
  obtain ⟨Θ, hΘ, hop⟩ := hρ'.2.2 S e H j hH
  obtain ⟨Φ, hΦ⟩ := exists_linearEquiv_withLinks hr h5 hA hH
  refine ⟨Θ.trans Φ.symm, ?_, fun f f' hf' hff' => ?_⟩
  · exact (congrArg Φ.symm ((hΘ ∅ ∅ (by simp)).trans (hΦ H).symm)).trans (Φ.symm_apply_apply _)
  · obtain ⟨T, hT, hU⟩ := hop f f' hf' hff'
    refine ⟨T, (hρ.2.2.2 f T).1 hT.symm, fun M X L K j₁ j₂ hg _ => Φ.injective ?_⟩
    refine Eq.trans ?_ ((hU M X ∅ ∅ j₁ j₂ hg (by simp)).trans (hΦ X).symm)
    refine Eq.trans ?_ (congrArg (Θ.conj T.toLinearMap) (hΦ M))
    simp [LinearEquiv.conj_apply]

/-- **The space of a splitting is that of the theory**, and the automorphisms which are operators of
mapping cylinders carry coloured curves. -/
private theorem exists_linearEquiv_forall_exists (hr : r.Prime) (h5 : 5 ≤ r)
    (hA : IsPrimitiveRoot (A ^ 2) r) {e : F ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    {H : ExtendedBordismB ExtendedSurface.empty S}
    {j : H.toBordismB.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hH : IsFirstHandlebody s e H.toBordismB j) :
    ∃ Θ : BHMVSpace s ℂ A ≃ₗ[ℂ] StateSpace r A S,
      Θ (BHMVSpace.ofLink s ℂ A ∅) = StateSpace.mk r A H ∧
      ∀ (f : Surface.diffeoGroup Fg.orientation (∅ : Set F))
        (f' : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
        (hf' : S.surface.orientation.Preserves S.surface.orientation f'),
        (∀ x, f' (e x) = e ((f : F ≃ₜ F) x)) →
          ∃ T : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A, CarriesColouredCurves s A f T ∧
            IsBordismOperator (fun M _ => StateSpace.mk r A M)
              (ExtendedBordismB.mappingCylinder f' hf') (Θ.conj T.toLinearMap) := by
  have hodd : Odd r := hr.odd_of_ne_two (by omega)
  rcases isPrimitiveRoot_or_neg hodd (IsPrimitiveRoot.coe_units_iff.2 hA) with h | h
  · exact exists_linearEquiv_of_two_mul hr h5 (IsPrimitiveRoot.coe_units_iff.1 h) hH
  -- at order `r` the theory is carried over from `-A`
  obtain ⟨B, rfl⟩ : ∃ B, A = -B := ⟨-A, (neg_neg A).symm⟩
  obtain ⟨Θ, hΘ, hop⟩ := exists_linearEquiv_of_two_mul (A := B) hr h5
    (IsPrimitiveRoot.coe_units_iff.1 (by simpa using h)) hH
  obtain ⟨σ, hσ, hc⟩ := exists_linearEquiv_carriesColouredCurves_neg s B
  obtain ⟨ε, hε⟩ := hσ ∅
  let Ψ : StateSpace r B S ≃ₗ[ℂ] StateSpace r (-B) S :=
    Submodule.quotEquivOfEq _ _ (stateKernel_neg hodd).symm
  have hΨ {E : ExtendedSurface} [IsEmpty E.surface.carrier] (M : ExtendedBordismB E S) :
      Ψ (StateSpace.mk r B M) = StateSpace.mk r (-B) M := rfl
  let u : ℂˣ := Units.map (Int.castRingHom ℂ).toMonoidHom ε
  refine ⟨((σ.symm.trans Θ).trans Ψ).trans (LinearEquiv.smulOfUnit u), ?_,
    fun f f' hf' hff' => ?_⟩
  · have h0 : (u : ℂ) • σ.symm (BHMVSpace.ofLink s ℂ (-B) ∅) = BHMVSpace.ofLink s ℂ B ∅ := by
      rw [← map_smul, σ.symm_apply_eq]
      exact hε.symm
    refine Eq.trans ?_ ((congrArg Ψ ((congrArg Θ h0).trans hΘ)).trans (hΨ H))
    rw [map_smul, map_smul]
    rfl
  · obtain ⟨T, hT, hU⟩ := hop f f' hf' hff'
    refine ⟨(σ.symm.trans T).trans σ, (hc f T).2 hT, fun M X L K j₁ j₂ hg _ => ?_⟩
    refine Eq.trans ?_ ((congrArg Ψ (hU M X ∅ ∅ j₁ j₂ hg (by simp))).trans (hΨ X))
    have hM : Ψ.symm (StateSpace.mk r (-B) M) = StateSpace.mk r B M :=
      Ψ.symm_apply_eq.2 (hΨ M).symm
    simp [LinearEquiv.conj_apply, LinearEquiv.smulOfUnit, Units.smul_def, hM]

/-- **The quantum representation is the action by mapping cylinders.**  Let `r ≥ 5` be prime and let
`A²` be a primitive `r`-th root of unity, so that `A` has order `r` or `2r`; let `H` be the first
handlebody of the splitting, with boundary `S`.  The space of the splitting is the space `V_r(S)` of
the universal construction at `A`, the empty link standing for `H`, and a homomorphism `ρ` is the
`SO(3)` quantum representation exactly when it sends the class of every diffeomorphism to the class
of the operator of its mapping cylinder at `A`. -/
theorem exists_linearEquiv_isSO3Representation_iff (hr : r.Prime) (h5 : 5 ≤ r)
    (hA : IsPrimitiveRoot (A ^ 2) r) {e : F ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    {H : ExtendedBordismB ExtendedSurface.empty S}
    {j : H.toBordismB.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hH : IsFirstHandlebody s e H.toBordismB j) :
    ∃ Θ : BHMVSpace s ℂ A ≃ₗ[ℂ] StateSpace r A S,
      Θ (BHMVSpace.ofLink s ℂ A ∅) = StateSpace.mk r A H ∧
      ∀ ρ, IsSO3Representation s r A ρ ↔
        ∀ (f : Surface.diffeoGroup Fg.orientation (∅ : Set F))
          (f' : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
          (hf' : S.surface.orientation.Preserves S.surface.orientation f'),
          (∀ x, f' (e x) = e ((f : F ≃ₜ F) x)) →
            ∃ T : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A,
              ρ (QuotientGroup.mk f) = QuotientGroup.mk T ∧
              IsBordismOperator (fun M _ => StateSpace.mk r A M)
                (ExtendedBordismB.mappingCylinder f' hf') (Θ.conj T.toLinearMap) := by
  obtain ⟨Θ, h0, hop⟩ := exists_linearEquiv_forall_exists hr h5 hA hH
  refine ⟨Θ, h0, fun ρ => ⟨fun h f f' hf' hff' => ?_, fun h => ?_⟩⟩
  · obtain ⟨T, hT, hU⟩ := hop f f' hf' hff'
    exact ⟨T, ((h.2.2.2 f T).2 hT).symm, hU⟩
  · obtain ⟨ρ₀, hρ₀⟩ := exists_isSO3Representation s (hr.odd_of_ne_two (by omega)) (by omega) hA
    suffices h' : ρ = ρ₀ by rwa [h']
    refine MonoidHom.ext fun φ => ?_
    obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
    obtain ⟨f', hf', hff'⟩ := exists_diffeomorph_apply_eq hH.1 f
    obtain ⟨T, hT, hU⟩ := hop f f' hf' hff'
    obtain ⟨T', hT', hU'⟩ := h f f' hf' hff'
    have hTT : T' = T := LinearEquiv.toLinearMap_injective
      (Θ.conj.injective (eq_of_isBordismOperator hU' hU))
    rw [hT', hTT]
    exact (hρ₀.2.2.2 f T).2 hT

/-- **The quantum representation is that of the theory** `V_r` at `A`, at order `r` and at order
`2r`, with `r ≥ 5` prime. -/
theorem _root_.WRT.IsSO3Representation.isTheoryRepresentation (hr : r.Prime) (h5 : 5 ≤ r)
    {ρ : Surface.Mod Fg.orientation (∅ : Set F) →* (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A) ⧸
      Subgroup.center (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A)}
    (h : IsSO3Representation s r A ρ) : IsTheoryRepresentation s r A ρ := fun S e H j hH => by
  obtain ⟨Θ, h0, hρ⟩ := exists_linearEquiv_isSO3Representation_iff hr h5 h.2.2.1 hH
  exact ⟨Θ, fun _ _ _ => h0, (hρ ρ).1 h⟩

end RefinedNotions.SO3Theory

end
