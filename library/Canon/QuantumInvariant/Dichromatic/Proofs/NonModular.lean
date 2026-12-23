/-
A non-modular Crane–Yetter invariant is finer than signature and Euler characteristic: proof.
-/
import Canon.Bridge.Proofs.CraneYetter.NonModularPair
import Canon.QuantumInvariant.Dichromatic.Proofs.CraneYetter
import Canon.QuantumInvariant.Dichromatic.Proofs.IdentityModular
import Canon.QuantumInvariant.Dichromatic.Proofs.NonModularIdentity
import Canon.QuantumInvariant.Dichromatic.Statements

/-!
# Crane–Yetter invariants of non-modular categories: proof

The trivially braided `ℤ/2`-graded vector spaces, which are `Rep (ℤ/2)`, give every closed
four-manifold the state sum `2 ^ (b₀ - b₁ + b₂)` in Betti numbers modulo 2, so `1` to `S¹ × S³`
and `2` to `S¹ × (S¹ × S²)`, two manifolds of signature and Euler characteristic zero, while the
invariant of their identity functor is `1` on both.  For every ribbon fusion category the invariant
is that of its full inclusions in modular categories, and that of the identity exactly for the
modular ones.

## Main results

* `Dichromatic.exists_stateSum_ne_of_signature_eq_of_eulerCharacteristic_eq_proved`.
-/

universe v u

namespace Dichromatic

open CategoryTheory MonoidalCategory TensorCat TensorCat.VecG CraneYetter.Bridge
open groupCohomology groupCohomology.mulAbelianCocycles₃
open scoped Manifold ContDiff

/-- The proof of `Dichromatic.exists_stateSum_ne_of_signature_eq_of_eulerCharacteristic_eq`.

Route: the first claim is Müger's criterion
(`TensorCat.isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter`), the dimension being
nonzero, read on simple objects; the second is the comparison
`Dichromatic.isInvariant_id_iff_stateSum_proved`; that the identity functor gives this invariant
exactly in the modular case is `StatementNotions.forall_isInvariant_id_iff_craneYetter_iff_isModular`.
For the last one the source compares `S¹ × S³` with `S¹ × S¹ × S²`, and so do we: these are the
manifolds of `CraneYetter.Bridge.exists_fourManifold_stateSum_eq_one` and
`CraneYetter.Bridge.exists_fourManifold_stateSum_eq_two`.  Departure: the source evaluates their
Kirby diagrams, from the handle decompositions of Gompf and Stipsicz, by the killing property of the
Kirby colour, for any non-modular category.  Here, for `Rep G` with `G = ℤ/2`, the state sum is
counted directly (`CraneYetter.IsStateSum.eq_two_zpow_bettiModTwo`, cocycles modulo 2), as the
source does in its Dijkgraaf–Witten example; triangulations and state sums exist by
`CraneYetter.Bridge.exists_isStateSum_vecGTrivial`, so that the invariants are as in
`Dichromatic.isCraneYetterInvariant_gradedTwo_iff`.  The clause on full inclusions is the
comparison above at these two manifolds; the clause on the identity functor is the direct count
`Dichromatic.isInvariant_id_gradedTwo_iff`. -/
theorem exists_stateSum_ne_of_signature_eq_of_eulerCharacteristic_eq_proved :
    (∀ (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
      [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C), IsPremodular ℂ θ →
        (¬ IsModular ℂ θ ↔
          ∃ X : C, Simple X ∧ TensorCat.mugerCenter C X ∧ IsEmpty (X ≅ 𝟙_ C))) ∧
    (∀ (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
      [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C) (hC : IsPremodular ℂ θ),
      letI : PivotalCategoryB C := twistPivotal θ hC.2.1
      (∀ (W : BordismB.ClosedOrientedManifold 4) [ConnectedSpace W.carrier],
        ∃ z : ℂ,
          (∀ z', HandleCalculus.IsCraneYetterInvariant ℂ θ W.carrier W.orientation z' ↔ z' = z) ∧
          ∀ (D : Type u) [Category.{v} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
            [BraidedCategory D] [RightRigidCategory D] (θD : 𝟭 D ≅ 𝟭 D),
            IsModular ℂ θD → ∀ (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear ℂ] [F.Full],
              IsRibbonFunctor F θ θD →
                ∀ z', IsInvariant ℂ θD F W.carrier W.orientation z' ↔ z' = z) ∧
      ((∀ (W : BordismB.ClosedOrientedManifold 4) [ConnectedSpace W.carrier] (z : ℂ),
        IsInvariant ℂ θ (𝟭 C) W.carrier W.orientation z ↔
          HandleCalculus.IsCraneYetterInvariant ℂ θ W.carrier W.orientation z) ↔
            IsModular ℂ θ)) ∧
    (∃ (C : Type 1) (_ : Category.{0} C) (_ : Preadditive C) (_ : Linear ℂ C)
      (_ : MonoidalCategory C) (_ : BraidedCategory C) (_ : RightRigidCategory C)
      (θ : 𝟭 C ≅ 𝟭 C) (hC : IsPremodular ℂ θ),
      (∃ X : C, Simple X ∧ TensorCat.mugerCenter C X ∧ IsEmpty (X ≅ 𝟙_ C)) ∧
      ∃ (W₁ W₂ : BordismB.ClosedOrientedManifold 4) (z₁ z₂ : ℂ),
        ConnectedSpace W₁.carrier ∧ ConnectedSpace W₂.carrier ∧
        (∃ s : ℤ, Manifold.IsSignature 1 W₁.orientation s ∧
          Manifold.IsSignature 1 W₂.orientation s) ∧
        AlgebraicTopology.eulerCharacteristic W₁.carrier =
          AlgebraicTopology.eulerCharacteristic W₂.carrier ∧
        (∀ z, HandleCalculus.IsCraneYetterInvariant ℂ θ W₁.carrier W₁.orientation z ↔ z = z₁) ∧
        (∀ z, HandleCalculus.IsCraneYetterInvariant ℂ θ W₂.carrier W₂.orientation z ↔ z = z₂) ∧
        z₁ ≠ z₂ ∧
        (letI : PivotalCategoryB C := twistPivotal θ hC.2.1
        ∀ (D : Type 1) [Category.{0} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
          [BraidedCategory D] [RightRigidCategory D] (θD : 𝟭 D ≅ 𝟭 D),
          IsModular ℂ θD → ∀ (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear ℂ] [F.Full],
            IsRibbonFunctor F θ θD →
              (∀ z, IsInvariant ℂ θD F W₁.carrier W₁.orientation z ↔ z = z₁) ∧
              ∀ z, IsInvariant ℂ θD F W₂.carrier W₂.orientation z ↔ z = z₂) ∧
        (letI : PivotalCategoryB C := twistPivotal θ hC.2.1
        ∃ z₀ : ℂ, (∀ z, IsInvariant ℂ θ (𝟭 C) W₁.carrier W₁.orientation z ↔ z = z₀) ∧
          ∀ z, IsInvariant ℂ θ (𝟭 C) W₂.carrier W₂.orientation z ↔ z = z₀) ∧
        ∀ (T₁ : TriangulationB W₁.carrier) (T₂ : TriangulationB W₂.carrier) (s₁ s₂ : ℂ),
          T₁.IsOfClass (𝓡 4) 1 → T₂.IsOfClass (𝓡 4) 1 →
            CraneYetter.IsStateSum ℂ θ W₁.carrier W₁.orientation T₁ s₁ →
              CraneYetter.IsStateSum ℂ θ W₂.carrier W₂.orientation T₂ s₂ → s₁ ≠ s₂) := by
  refine ⟨fun C _ _ _ _ _ _ θ hC => ?_, fun C _ _ _ _ _ _ θ hC => ⟨fun W _ => ?_, ?_⟩, ?_⟩
  · have := hC.1
    have := IsFusion.simple_unit ℂ C
    rw [isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter ℂ θ hC
      fun X _ => IsLocallyFinite.bijective_algebraMap_end ℂ X,
      and_iff_right (HandleCalculus.premodularDim_ne_zero ℂ hC),
      hasTrivialMugerCenter_iff_forall_simple ℂ]
    simp only [not_forall, not_nonempty_iff, exists_prop]
  · have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 4)) W.carrier
    obtain ⟨z, hz, -, hF, -⟩ :=
      isInvariant_id_iff_stateSum_proved.{0, v, v, u, u} θ hC W.carrier W.orientation
    exact ⟨z, hz, hF⟩
  · refine Iff.trans ?_ (StatementNotions.forall_isInvariant_id_iff_craneYetter_iff_isModular θ hC)
    refine ⟨fun h W _ _ _ _ _ _ _ o => h ⟨W, o⟩, fun h W _ => ?_⟩
    have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 4)) W.carrier
    exact h W.carrier W.orientation
  refine ⟨VecG ℂ (toCocycle (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)),
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    twist 1, isPremodular_twist _, exists_simple_mugerCenter_one ℂ _, ?_⟩
  obtain ⟨W₁, _, _, _, _, _, _, _, o₁, hs₁, hχ₁, h₁⟩ := exists_fourManifold_stateSum_eq_one ℂ
  obtain ⟨W₂, _, _, _, _, _, _, _, o₂, hs₂, hχ₂, h₂⟩ := exists_fourManifold_stateSum_eq_two ℂ
  have hCY₁ := isCraneYetterInvariant_gradedTwo_iff o₁ hχ₁ h₁
  have hCY₂ := isCraneYetterInvariant_gradedTwo_iff o₂ hχ₂ h₂
  simp only [one_mul] at hCY₁
  refine ⟨⟨W₁, o₁⟩, ⟨W₂, o₂⟩, 2, 2 * 2, ‹_›, ‹_›, ⟨0, hs₁, hs₂⟩, hχ₁.trans hχ₂.symm, hCY₁, hCY₂,
    by norm_num, ?_,
    ⟨1, isInvariant_id_gradedTwo_iff W₁ o₁, isInvariant_id_gradedTwo_iff W₂ o₂⟩, ?_⟩
  · intro D _ _ _ _ _ _ θD hD F _ _ _ _ hF
    obtain ⟨y₁, hy₁, -, hF₁, -⟩ :=
      isInvariant_id_iff_stateSum_proved.{0, 0, 0, 1, 1}
        (twist (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)) (isPremodular_twist _) W₁ o₁
    obtain ⟨y₂, hy₂, -, hF₂, -⟩ :=
      isInvariant_id_iff_stateSum_proved.{0, 0, 0, 1, 1}
        (twist (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)) (isPremodular_twist _) W₂ o₂
    obtain rfl : y₁ = 2 := (hCY₁ y₁).1 ((hy₁ y₁).2 rfl)
    obtain rfl : y₂ = 2 * 2 := (hCY₂ y₂).1 ((hy₂ y₂).2 rfl)
    exact ⟨hF₁ D θD hD F hF, hF₂ D θD hD F hF⟩
  · intro T T' s s' _ _ hs hs'
    rw [h₁ T s hs, h₂ T' s' hs']
    norm_num

end Dichromatic
