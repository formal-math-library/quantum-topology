/-
Tests for the weight systems that come from simple Lie superalgebras.
-/
import Canon.LieSuper.ChordWeightSystem.Sanity
import Canon.LieSuper.DirectSum.Sanity
import Canon.LieSuper.WeightSystem.Sanity
import Canon.Published2.LieSuper.SimpleWeightSystems

/-!
# Tests for `Published2.LieSuper.simpleWeightSystems`

* Property: the members satisfy the four-term relations.
* Example: the rotation algebra gives a member that distinguishes the two diagrams of degree two.
* Non-example: a function on the diagrams of degree three that is not a member.
* Link: the weight system of a representation of a simple Lie superalgebra is a member.
-/

namespace Published2.LieSuper.SimpleWeightSystemsSanity

open LieSuperalgebraB _root_.LieSuper
open LieSuperalgebraB.Witness

universe u

/-- Property. Every member is a weight system: it satisfies the four-term relations. -/
theorem simpleWeightSystems_le (K : Type u) [Field K] [CharZero K] (n : ℕ) :
    simpleWeightSystems K n ≤ ChordDiagram.weightSystem K n := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨L, _, _, _, g, B, h, ξ, -, rfl⟩
  exact WeightSystemSanity.universalWeightSystem_mem_weightSystem g h ξ n

/-- Non-example. The function that is `1` at the diagram of three chords that cross pairwise, and
`0` at the other diagrams of degree three, is not a member. -/
theorem single_triangle_notMem (K : Type u) [Field K] [CharZero K] :
    Pi.single ChordDiagram.WeightSystemSanity.triangle (1 : K) ∉ simpleWeightSystems K 3 := fun h =>
  (ChordDiagram.WeightSystemSanity.single_triangle_not_mem_weightSystem K).1
    (simpleWeightSystems_le K 3 h)

/-- Link. The weight system of a representation of a simple metrized Lie superalgebra is a member,
in every degree. -/
theorem chordWeightSystem_mem {K L : Type u} [Field K] [CharZero K] [AddCommGroup L] [Module K L]
    [FiniteDimensional K L] {g : LieSuperalgebraB K L} (hs : g.IsSimple)
    {B : LinearMap.BilinForm K L} (h : g.IsMetrized B) {κ : Type*} [Fintype κ] [DecidableEq κ]
    {ε : κ → ZMod 2} {ρ : L →ₗ[K] Matrix κ κ K} (hρ : g.IsRepresentation ε ρ) (n : ℕ) :
    (fun D : {D : ChordDiagram.OnCircles 1 // D.order = n} =>
      g.chordWeightSystem K B ε ρ (ChordDiagram.Space.of K D.1)) ∈ simpleWeightSystems K n := by
  exact Submodule.subset_span ⟨L, ‹_›, ‹_›, ‹_›, g, B, h, Matrix.supertrace ε ∘ₗ
    hρ.envelopingMap.toLinearMap ∘ₗ Submodule.subtype _,
    DirectSumSanity.IsSimple.isDirectSumOfSimple g hs,
    funext fun D => ChordWeightSystemSanity.chordWeightSystem_of K h hρ D.1⟩

/-- The rotation algebra is simple. -/
theorem rotation_isSimple : rotation.IsSimple := by
  refine ⟨⟨![1, 0, 0], ![0, 1, 0], fun h => ?_⟩, fun I hI => or_iff_not_imp_left.2 fun hne => ?_⟩
  · rw [rotation_bracket] at h
    simpa [cross_apply] using congrFun h 2
  have key : ∀ v ∈ I, ∀ i j : Fin 3, i ≠ j → v j ≠ 0 → Pi.single i 1 ∈ I := by
    intro v hv i j hij hj
    have h1 := hI.2 (Pi.single j 1) _ (hI.2 (Pi.single i 1) v hv)
    rw [rotation_bracket, rotation_bracket] at h1
    have h2 : crossProduct (Pi.single j 1) (crossProduct (Pi.single i 1) v) =
        v j • (Pi.single i 1 : Fin 3 → ℚ) := by
      ext k
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [cross_apply]
    exact (I.smul_mem_iff hj).1 (h2 ▸ h1)
  obtain ⟨v, hv, hv0⟩ := I.ne_bot_iff.1 hne
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hv0
  have hall : ∀ l : Fin 3, Pi.single l (1 : ℚ) ∈ I := by
    intro l
    rcases eq_or_ne l j with rfl | hl
    · obtain ⟨i, hi⟩ := exists_ne l
      exact key _ (key v hv i l hi hj) l i hi.symm (by simp)
    · exact key v hv l j hl hj
  refine eq_top_iff.2 fun w _ => ?_
  rw [← Finset.univ_sum_single w]
  refine I.sum_mem fun l _ => ?_
  have h := I.smul_mem (w l) (hall l)
  rwa [← Pi.single_smul, smul_eq_mul, mul_one] at h

/-- Example. The rotation algebra gives a member of degree two that takes different values at the
diagrams of two crossing and of two parallel chords. -/
theorem exists_crossing_ne_parallel :
    ∃ w ∈ simpleWeightSystems ℚ 2,
      w ⟨ChordDiagram.OnCircles.mk (fun _ => [0, 1, 0, 1]) (by decide), by decide⟩ ≠
        w ⟨ChordDiagram.OnCircles.mk (fun _ => [0, 0, 1, 1]) (by decide), by decide⟩ := by
  have h := WeightSystemSanity.so3_universalWeightSystem_cross_ne_parallel _ _
    LieSuperalgebraB.MetrizedSanity.rotation_isMetrized_dotForm evenPart_one rotation_bracket
    dotForm_apply
  obtain ⟨ξ, hξ⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff ℚ _).1 (sub_ne_zero.2 h))
  refine ⟨_, Submodule.subset_span ⟨_, _, _, inferInstance, rotation, dotForm,
    LieSuperalgebraB.MetrizedSanity.rotation_isMetrized_dotForm, ξ,
    DirectSumSanity.IsSimple.isDirectSumOfSimple _ rotation_isSimple, rfl⟩, fun e => hξ ?_⟩
  rw [map_sub, sub_eq_zero]
  exact e

end Published2.LieSuper.SimpleWeightSystemsSanity
