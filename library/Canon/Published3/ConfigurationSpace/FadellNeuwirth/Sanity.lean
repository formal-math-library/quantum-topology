/-
Tests for the maps between ordered configuration spaces.
-/
import Canon.Braid.ErasingStrand
import Canon.Lemmas.ConfigurationSpace.Manifold.Bundle
import Canon.Published3.ConfigurationSpace.FadellNeuwirth
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Tests for the maps between ordered configuration spaces

* `forgetLast`: a value; over the plane it is the map that erases the last strand of a pure braid,
  it has a section, and it is a fibre bundle whose fibre is the plane with `n` punctures; on a space
  with two points it is not onto;
* `fibreInclusion`: a value; it is an embedding onto the fibre; for `(1, …, n)` in the plane it is
  the map that lets the last strand of a braid move among straight strands;
* `permAction`: a value; the action is free and its orbits are the unordered configurations; a
  permutation of the first `n` labels commutes with forgetting the last point.
-/

namespace Published3.ConfigurationSpaceMapsSanity

open Function Set Topology Published3.ConfigurationSpace

/-- The configuration of the points `3, 1, 2` of the real line, in this order. -/
def sample : TopCat.configurationSpace (Fin 3) ℝ :=
  ⟨![3, 1, 2], by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all⟩

/-- Forgetting the last of the points `3, 1, 2` leaves `3, 1`. -/
theorem forgetLast_sample : (forgetLast ℝ 2 sample).1 = ![3, 1] := by
  ext k
  fin_cases k <;> rfl

/-- Over the plane this is the map of spaces that erases the last strand of a pure braid. -/
theorem forgetLast_plane (n : ℕ) :
    forgetLast ℂ n = Braid.ConfigPureBraidGroup.eraseLast n :=
  rfl

/-- Over the plane there is a section: a new point far to the right. -/
theorem forgetLast_section (n : ℕ) : ∃ s : C(TopCat.configurationSpace (Fin n) ℂ,
    TopCat.configurationSpace (Fin (n + 1)) ℂ), (forgetLast ℂ n).comp s = ContinuousMap.id _ :=
  ⟨Braid.ConfigPureBraidGroup.adjoinRight n, ContinuousMap.ext fun _ =>
    Subtype.ext (funext fun k => Fin.snoc_castSucc (α := fun _ => ℂ) _ _ k)⟩

/-- Configurations of one point in the complement of a configuration are points of the
complement. -/
def onePoint {n : ℕ} (x : TopCat.configurationSpace (Fin n) ℂ) :
    TopCat.configurationSpace PUnit.{1} ↥(range x.1)ᶜ ≃ₜ {w : ℂ // ∀ k, x.1 k ≠ w} where
  toFun w := ⟨w.1 PUnit.unit, fun k hk => (w.1 PUnit.unit).2 ⟨k, hk⟩⟩
  invFun w := ⟨fun _ => ⟨w.1, fun ⟨k, hk⟩ => w.2 k hk⟩, fun _ _ _ => rfl⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (continuous_subtype_val.comp (UnorderedConfigurationSpace.continuous_entry _)).subtype_mk _
  continuous_invFun := UnorderedConfigurationSpace.continuous_tuple fun _ =>
    continuous_subtype_val.subtype_mk _

/-- Over the plane it is a fibre bundle, whose fibre is the complement of `n` points. -/
theorem isFiberBundle_forgetLast {n : ℕ} (x : TopCat.configurationSpace (Fin n) ℂ) :
    Bundle.IsFiberBundle {w : ℂ // ∀ k, x.1 k ≠ w} (forgetLast ℂ n) :=
  (_root_.ConfigurationSpace.isFiberBundle_forget (E := ℂ)
    (by rw [Complex.finrank_real_complex]; norm_num)
    ((Equiv.sumCongr (Equiv.refl _) (Equiv.equivPUnit (Fin 1)).symm).trans finSumFinEquiv)
    (p := forgetLast ℂ n) (fun _ _ => rfl) x).congr_fiber (onePoint x)

/-- On a space with two points it is not onto: a third point has no place. -/
theorem not_surjective_forgetLast_bool : ¬ Surjective (forgetLast Bool 2) := fun h => by
  obtain ⟨w, -⟩ := h ⟨![false, true], by decide⟩
  have := Fintype.card_le_of_injective w.1 w.2
  simp at this

/-- The point `5` in the complement of `1, 2` gives the configuration `1, 2, 5`. -/
theorem fibreInclusion_sample (h : ∀ k, (Braid.orderedBase 2).1 k ≠ (5 : ℂ)) :
    (fibreInclusion (Braid.orderedBase 2) ⟨5, h⟩).1 = ![1, 2, 5] := by
  ext k
  fin_cases k
  · show ((0 : ℕ) : ℂ) + 1 = 1
    simp
  · show ((1 : ℕ) : ℂ) + 1 = 2
    norm_num
  · rfl

/-- At `(1, …, n)` in the plane this is the map under which the last strand of a braid moves among
straight strands. -/
theorem fibreInclusion_plane {n : ℕ} (w : Braid.ConfigPureBraidGroup.PuncturedPlane n) :
    fibreInclusion (Braid.orderedBase n) ⟨w.1, w.2⟩ = Braid.ConfigPureBraidGroup.fibreIncl n w :=
  rfl

/-- The image is the fibre of `forgetLast` over the configuration. -/
theorem range_fibreInclusion {M : Type*} [TopologicalSpace M] {n : ℕ}
    (x : TopCat.configurationSpace (Fin n) M) :
    range (fibreInclusion x) = forgetLast M n ⁻¹' {x} := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    exact Subtype.ext (funext fun k => Fin.snoc_castSucc (α := fun _ => M) _ _ k)
  · rintro rfl
    exact ⟨⟨z.1 (Fin.last n), fun k h => (Fin.castSucc_lt_last k).ne (z.2 h)⟩,
      Subtype.ext (Fin.snoc_init_self z.1)⟩

/-- The inclusion of the fibre is an embedding. -/
theorem isEmbedding_fibreInclusion {M : Type*} [TopologicalSpace M] {n : ℕ}
    (x : TopCat.configurationSpace (Fin n) M) : IsEmbedding (fibreInclusion x) := by
  refine IsEmbedding.of_comp (fibreInclusion x).continuous
    (UnorderedConfigurationSpace.continuous_entry (Fin.last n)) ?_
  have : (fun w : TopCat.configurationSpace (Fin (n + 1)) M => w.1 (Fin.last n)) ∘
      fibreInclusion x = Subtype.val := funext fun w => Fin.snoc_last (α := fun _ => M) _ _
  exact this ▸ IsEmbedding.subtypeVal

/-- The cycle `0 ↦ 1 ↦ 2 ↦ 0` moves the point with the label `k` to the label `k + 1`: it sends
the configuration `3, 1, 2` to `2, 3, 1`. -/
theorem permAction_sample : (permAction (Fin 3) ℝ (finRotate 3) sample).1 = ![2, 3, 1] := by
  ext k
  fin_cases k <;> rfl

/-- A permutation `χ` gives the label `χ k` to the point with the label `k`. -/
theorem permAction_apply {I M : Type*} [TopologicalSpace M] (χ : Equiv.Perm I)
    (z : TopCat.configurationSpace I M) (k : I) : (permAction I M χ z).1 (χ k) = z.1 k :=
  congrArg z.1 (χ.symm_apply_apply k)

/-- The action is free. -/
theorem permAction_free {I M : Type*} [TopologicalSpace M] {χ : Equiv.Perm I}
    {z : TopCat.configurationSpace I M} (h : permAction I M χ z = z) : χ = 1 :=
  Equiv.ext fun k => z.2 (by
    have := permAction_apply χ z k
    rwa [h] at this)

/-- The orbits are the unordered configurations. -/
theorem mk_eq_mk_iff {I M : Type*} [TopologicalSpace M] {z z' : TopCat.configurationSpace I M} :
    UnorderedConfigurationSpace.mk z = UnorderedConfigurationSpace.mk z' ↔
      ∃ χ, permAction I M χ z = z' := by
  rw [UnorderedConfigurationSpace.mk_eq_mk_iff]
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨σ⁻¹, Subtype.ext hσ.symm⟩
  · rintro ⟨χ, rfl⟩
    exact ⟨χ⁻¹, rfl⟩

/-- Permuting the first `n` labels commutes with forgetting the last point. -/
theorem forgetLast_permAction {M : Type*} [TopologicalSpace M] {n : ℕ}
    {χ : Equiv.Perm (Fin (n + 1))} {ψ : Equiv.Perm (Fin n)}
    (h : ∀ k, χ (Fin.castSucc k) = Fin.castSucc (ψ k))
    (z : TopCat.configurationSpace (Fin (n + 1)) M) :
    forgetLast M n (permAction _ M χ z) = permAction _ M ψ (forgetLast M n z) := by
  refine Subtype.ext (funext fun k => ?_)
  obtain ⟨k, rfl⟩ := ψ.surjective k
  rw [permAction_apply]
  show (permAction _ M χ z).1 (Fin.castSucc (ψ k)) = z.1 (Fin.castSucc k)
  rw [← h, permAction_apply]

end Published3.ConfigurationSpaceMapsSanity
