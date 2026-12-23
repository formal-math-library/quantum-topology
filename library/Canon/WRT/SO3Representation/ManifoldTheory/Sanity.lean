/-
Tests for the SO(3) theory on 3-manifolds.
-/
import Canon.WRT.SO3Representation.ManifoldTheory
import Canon.Lemmas.FurtherNotions.MappingCylinder.IndexThree
import Canon.WRT.TQFT.Sanity

/-!
# Tests for the theory `V_r` on 3-manifolds

* Outside the theory, at `A = 1`, the spaces of surfaces vanish and there is no representation
  (`not_isTheoryRepresentation_one`).
* At the index three, given the surgery presentations of closed 3-manifolds, the spaces are lines
  and the trivial homomorphism is the representation (`isTheoryRepresentation_three_one`).

That the `SO(3)` quantum representation is the representation of this theory is
`WRT.IsSO3Representation.isTheoryRepresentation`.
-/

namespace RefinedNotions.SO3Theory.Sanity

open scoped Manifold ContDiff
open BordismB WRT Skein Set FurtherNotions.QuantumAction

noncomputable section

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ} (s : HeegaardSplitting oF g) {r : ℕ} {A : ℂˣ}
  {S E E' : ExtendedSurface} [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier]

/-- A combination of one 3-manifold has the value of this 3-manifold. -/
theorem linearCombination_single (z : Filling S → ℂ) (M : Filling S) :
    Finsupp.linearCombination ℂ z (Finsupp.single M 1) = z M :=
  (Finsupp.linearCombination_single ℂ (1 : ℂ) M).trans (one_smul ℂ _)

/-- Two 3-manifolds have the same vector as soon as all their gluings have the same values. -/
theorem mk_eq_mk (M : ExtendedBordismB E S) (M' : ExtendedBordismB E' S)
    (h : ∀ (E'' : ExtendedSurface) (_ : IsEmpty E''.surface.carrier) (N : ExtendedBordismB S E'')
      (z z' : ℂ), IsGluedValue r A M ∅ N ∅ z → IsGluedValue r A M' ∅ N ∅ z' → z = z') :
    StateSpace.mk r A M = StateSpace.mk r A M' := by
  refine (Submodule.Quotient.eq _).2 ?_
  simp only [stateKernel, Submodule.mem_iInf]
  rintro ⟨E'', hE⟩ N ⟨z, hz⟩
  exact LinearMap.mem_ker.2 ((map_sub _ _ _).trans (sub_eq_zero.2
    ((linearCombination_single z ⟨⟨E, inferInstance⟩, M⟩).trans
      ((h E'' hE N _ _ (hz ⟨⟨E, inferInstance⟩, M⟩) (hz ⟨⟨E', inferInstance⟩, M'⟩)).trans
        (linearCombination_single z ⟨⟨E', inferInstance⟩, M'⟩).symm))))

open Classical in
/-- A 3-manifold has a vector different from zero as soon as all gluings with some `N` have values
and its own has one different from zero. -/
theorem mk_ne_zero {E'' : ExtendedSurface} [IsEmpty E''.surface.carrier] (M : ExtendedBordismB E S)
    (N : ExtendedBordismB S E'') (hN : ∀ M' : Filling S, ∃ z, IsGluedValue r A M'.2 ∅ N ∅ z) {z : ℂ}
    (hz : z ≠ 0) (hM : IsGluedValue r A M ∅ N ∅ z) : StateSpace.mk r A M ≠ 0 := by
  choose v hv using hN
  let M₀ : Filling S := ⟨⟨E, inferInstance⟩, M⟩
  have hv' : ∀ M' : Filling S, IsGluedValue r A M'.2 ∅ N ∅ (if M' = M₀ then z else v M') := by
    intro M'
    split_ifs with h
    · subst h
      exact hM
    · exact hv M'
  intro h
  have h1 := (Submodule.Quotient.mk_eq_zero _).1 h
  simp only [stateKernel, Submodule.mem_iInf] at h1
  have h2 := LinearMap.mem_ker.1 (h1 ⟨E'', inferInstance⟩ N ⟨_, hv'⟩)
  exact hz ((if_pos rfl).symm.trans ((linearCombination_single _ M₀).symm.trans h2))

/-- Where `η` vanishes, the vector of a 3-manifold with a point is zero. -/
theorem mk_eq_zero (M : ExtendedBordismB E S) [Nonempty M.toBordismB.carrier]
    (hη : eta r A = 0) : StateSpace.mk r A M = 0 := by
  refine (Submodule.Quotient.mk_eq_zero _).2 ?_
  simp only [stateKernel, Submodule.mem_iInf]
  intro E' N z
  refine LinearMap.mem_ker.2 ((linearCombination_single z.1 ⟨⟨E, inferInstance⟩, M⟩).trans ?_)
  obtain ⟨X, LX, j₁, j₂, -, -, -, -, n, U, v, -, -, hcover, hval, hz⟩ :=
    z.2 ⟨⟨E, inferInstance⟩, M⟩
  obtain ⟨x₀⟩ : Nonempty X.toBordismB.carrier := ⟨j₁ (Classical.arbitrary M.toBordismB.carrier)⟩
  obtain ⟨i₀, -⟩ := mem_iUnion.1 (hcover ▸ mem_univ x₀ : x₀ ∈ ⋃ i, (U i : Set _))
  obtain ⟨oU, Λ, -, -, hpair⟩ := hval i₀
  rw [hz, Finset.prod_eq_zero (Finset.mem_univ i₀) (hpair.eq_zero_of_eta_eq_zero hη), mul_zero]

/-- **Outside the theory**, at `A = 1`, no homomorphism is the representation. -/
theorem not_isTheoryRepresentation_one (ρ : Surface.Mod oF (∅ : Set F) →*
    (BHMVSpace s ℂ 1 ≃ₗ[ℂ] BHMVSpace s ℂ 1) ⧸ Subgroup.center (BHMVSpace s ℂ 1 ≃ₗ[ℂ]
      BHMVSpace s ℂ 1)) : ¬ IsTheoryRepresentation s r 1 ρ := by
  intro h
  obtain ⟨S, e, H, j, hj, -⟩ := FurtherNotions.MappingCylinder.exists_isFirstHandlebody s
  obtain ⟨Θ, hΘ, -⟩ := h S e ⟨H, 0⟩ j hj
  obtain ⟨x⟩ : Nonempty F := (compactSpace_of_bicollar s.isHeegaardSplitting
    s.isLocalDiffeomorph s.injective s.image_zero).2.1.toNonempty
  have : Nonempty H.carrier := ⟨H.outEnd (e x)⟩
  refine s.mk_mk_empty_ne_zero ℂ 1 (Θ.map_eq_zero_iff.1 ((hΘ ∅ ∅ (by simp)).trans ?_))
  exact mk_eq_zero (M := (⟨H, 0⟩ : ExtendedBordismB ExtendedSurface.empty S)) (by simp [eta])

/-- **The index three.**  If every closed 3-manifold has a value, as it has by surgery, then at
`A = exp (π i / 3)` the spaces of surfaces are lines and the trivial homomorphism is the
representation. -/
theorem isTheoryRepresentation_three_one (hA : (A : ℂ) = Complex.exp (Real.pi * Complex.I / 3))
    (hval : ∀ {E E' : ExtendedSurface} [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier]
      (X : ExtendedBordismB E E') (L : FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier),
      ∃ z, IsExtendedValue 3 A X L z) : IsTheoryRepresentation s 3 A 1 := by
  have hone : ∀ {E E' : ExtendedSurface} [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier]
      (X : ExtendedBordismB E E') (L : FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier) (z : ℂ),
      IsExtendedValue 3 A X L z ↔ z = 1 := fun X L z =>
    ⟨TQFTSanity.eq_one_of_isExtendedValue_three_link A hA, fun h => by
      obtain ⟨w, hw⟩ := hval X L
      rwa [h, ← TQFTSanity.eq_one_of_isExtendedValue_three_link A hA hw]⟩
  have hmk : ∀ {S E E' : ExtendedSurface} [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier]
      (M : ExtendedBordismB E S) (M' : ExtendedBordismB E' S),
      StateSpace.mk 3 A M = StateSpace.mk 3 A M' := fun M M' =>
    mk_eq_mk M M' fun E'' _ N z z' h h' =>
      ((FurtherNotions.MappingCylinder.isGluedValue_iff hone M ∅ N ∅ z).1 h).trans
        ((FurtherNotions.MappingCylinder.isGluedValue_iff hone M' ∅ N ∅ z').1 h').symm
  intro S e H j hj
  obtain ⟨N⟩ := FurtherNotions.MappingCylinder.nonempty_bordism_empty s hj.1
  have hW : Submodule.span ℂ {BHMVSpace.ofLink s ℂ A ∅} = ⊤ := by
    rw [← Submodule.ker_mkQ (Submodule.span ℂ {BHMVSpace.ofLink s ℂ A ∅}), LinearMap.ker_eq_top]
    refine Submodule.linearMap_qext _ (SkeinModule.hom_ext _ ℂ A fun L => ?_)
    exact (Submodule.Quotient.mk_eq_zero _).2 (FurtherNotions.MappingCylinder.ofLink_eq_ofLink_empty s
      (TQFTSanity.constants_three A hA).2.2.2.2 L ▸ Submodule.mem_span_singleton_self _)
  have hV : Submodule.span ℂ {StateSpace.mk 3 A H} = ⊤ := by
    rw [← Submodule.ker_mkQ (Submodule.span ℂ {StateSpace.mk 3 A H}), LinearMap.ker_eq_top]
    refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun ⟨⟨E, hE⟩, M⟩ => LinearMap.ext_ring ?_)
    exact (Submodule.Quotient.mk_eq_zero _).2 (hmk M H ▸ Submodule.mem_span_singleton_self _)
  have hne : StateSpace.mk 3 A H ≠ 0 := mk_ne_zero H
    (⟨N, 0⟩ : ExtendedBordismB S ExtendedSurface.empty)
    (fun ⟨⟨E, hE⟩, M⟩ => ⟨1, (FurtherNotions.MappingCylinder.isGluedValue_iff hone M ∅ _ ∅ 1).2 rfl⟩)
    one_ne_zero ((FurtherNotions.MappingCylinder.isGluedValue_iff hone H ∅ _ ∅ 1).2 rfl)
  obtain ⟨Θ, hΘ⟩ := FurtherNotions.MappingCylinder.exists_linearEquiv_of_span_eq_top hne
    (s.mk_mk_empty_ne_zero ℂ A) hV hW
  refine ⟨Θ, fun _ _ _ => hΘ, fun f f' hf' _ => ⟨LinearEquiv.refl ℂ _, rfl, ?_⟩⟩
  intro E _ M X L K j₁ j₂ _ _
  rw [LinearEquiv.refl_toLinearMap, LinearEquiv.conj_id]
  exact hmk M X

end

end RefinedNotions.SO3Theory.Sanity
