/-
Tests for the relations of Milnor's presentation.
-/
import Canon.Published2.MilnorPresentation
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Tactic.FinCases

/-!
# Tests for Milnor's presentation

* the universal property, and the dependence on the words only up to a term of the lower central
  series;
* the trivial link and the Hopf link;
* the Borromean rings, whose longitudes are commutators: they give no relation in class two, and do
  in class three.
-/

namespace Published2.MilnorPresentation.Sanity

open scoped commutatorElement

variable {ι : Type*}

/-- Property. The universal property: a homomorphism to a group that is nilpotent of class at most
`n` kills the relations exactly when the image of every generator commutes with that of its word. -/
theorem relations_le_ker_iff {H : Type*} [Group H] {n : ℕ}
    (hH : (⊤ : Subgroup H).lowerCentralSeries n = ⊥) (w : ι → FreeGroup ι)
    (f : FreeGroup ι →* H) :
    relations w n ≤ f.ker ↔ ∀ i, f (FreeGroup.of i) * f (w i) = f (w i) * f (FreeGroup.of i) := by
  have h : (⊤ : Subgroup (FreeGroup ι)).lowerCentralSeries n ≤ f.ker := by
    rw [← Subgroup.map_eq_bot_iff, Subgroup.map_lowerCentralSeries, eq_bot_iff, ← hH]
    exact Subgroup.lowerCentralSeries_mono n le_top
  rw [relations, sup_le_iff, and_iff_left h, ← Subgroup.normalClosure_subset_iff,
    Set.range_subset_iff]
  refine forall_congr' fun i => ?_
  rw [SetLike.mem_coe, MonoidHom.mem_ker, map_commutatorElement,
    commutatorElement_eq_one_iff_mul_comm]

/-- Property. The relations form a normal subgroup, so that the quotient is a group. -/
theorem relations_normal (w : ι → FreeGroup ι) (n : ℕ) : (relations w n).Normal := by
  unfold relations
  infer_instance

/-- Property. Only the classes of the words matter, modulo the term of the lower central series
before the last. -/
theorem relations_congr (w w' : ι → FreeGroup ι) (n : ℕ)
    (h : ∀ i, (w i)⁻¹ * w' i ∈ (⊤ : Subgroup (FreeGroup ι)).lowerCentralSeries n) :
    relations w (n + 1) = relations w' (n + 1) := by
  have key : ∀ w w' : ι → FreeGroup ι,
      (∀ i, (w i)⁻¹ * w' i ∈ (⊤ : Subgroup (FreeGroup ι)).lowerCentralSeries n) →
        relations w' (n + 1) ≤ relations w (n + 1) := by
    intro w w' h
    have hn := relations_normal w (n + 1)
    refine sup_le (Subgroup.normalClosure_le_normal ?_) le_sup_right
    rintro _ ⟨i, rfl⟩
    have h1 : ⁅FreeGroup.of i, w i⁆ ∈ relations w (n + 1) :=
      Subgroup.mem_sup_left (Subgroup.subset_normalClosure ⟨i, rfl⟩)
    have h2 : ⁅FreeGroup.of i, (w i)⁻¹ * w' i⁆ ∈ relations w (n + 1) := by
      refine Subgroup.mem_sup_right ?_
      rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_comm]
      exact Subgroup.commutator_mem_commutator trivial (h i)
    have h3 : ⁅FreeGroup.of i, w' i⁆ = ⁅FreeGroup.of i, w i⁆ *
        (w i * ⁅FreeGroup.of i, (w i)⁻¹ * w' i⁆ * (w i)⁻¹) := by
      simp only [commutatorElement_def]
      group
    show ⁅FreeGroup.of i, w' i⁆ ∈ relations w (n + 1)
    rw [h3]
    exact mul_mem h1 (hn.conj_mem _ h2 _)
  refine le_antisymm (key w' w fun i => ?_) (key w w' h)
  simpa using inv_mem (h i)

/-- Example. For the trivial link, whose longitudes are trivial, the relations are those of the free
nilpotent group. -/
theorem relations_one (n : ℕ) :
    relations (1 : ι → FreeGroup ι) n = (⊤ : Subgroup (FreeGroup ι)).lowerCentralSeries n := by
  refine sup_eq_right.mpr (Subgroup.normalClosure_le_normal ?_)
  rintro _ ⟨i, rfl⟩
  simp

/-- Value. For the Hopf link each of the two longitudes is the meridian of the other component.  The
relations are then the commutator subgroup, so that the quotient is free abelian. -/
theorem relations_hopf (n : ℕ) :
    relations ![FreeGroup.of (1 : Fin 2), FreeGroup.of (0 : Fin 2)] (n + 1) = commutator _ := by
  have hN := relations_normal ![FreeGroup.of (1 : Fin 2), FreeGroup.of (0 : Fin 2)] (n + 1)
  refine le_antisymm (sup_le (Subgroup.normalClosure_le_normal ?_) ?_) ?_
  · rintro _ ⟨i, rfl⟩
    exact Subgroup.commutator_mem_commutator trivial trivial
  · exact Subgroup.lowerCentralSeries_antitone _ (Nat.le_add_left 1 n)
  · have h1 : ⁅FreeGroup.of (0 : Fin 2), FreeGroup.of (1 : Fin 2)⁆ ∈
        relations ![FreeGroup.of (1 : Fin 2), FreeGroup.of (0 : Fin 2)] (n + 1) :=
      Subgroup.mem_sup_left (Subgroup.subset_normalClosure ⟨0, rfl⟩)
    revert h1 hN
    generalize relations ![FreeGroup.of (1 : Fin 2), FreeGroup.of (0 : Fin 2)] (n + 1) = N
    intro hN h1
    have h2 : ∀ g h : FreeGroup (Fin 2), ⁅g, h⁆ ∈ N ↔
        Commute (QuotientGroup.mk' N g) (QuotientGroup.mk' N h) := fun g h => by
      rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement, ← MonoidHom.mem_ker,
        QuotientGroup.ker_mk']
    have h3 : ∀ i j : Fin 2, Commute (QuotientGroup.mk' N (FreeGroup.of i))
        (QuotientGroup.mk' N (FreeGroup.of j)) := by
      have := (h2 _ _).mp h1
      intro i j
      fin_cases i <;> fin_cases j
      exacts [Commute.refl _, this, this.symm, Commute.refl _]
    have h4 : ∀ (i : Fin 2) (g : FreeGroup (Fin 2)), Commute (QuotientGroup.mk' N (FreeGroup.of i))
        (QuotientGroup.mk' N g) := by
      intro i g
      induction g using FreeGroup.induction_on with
      | C1 => rw [map_one]; exact Commute.one_right _
      | of j => exact h3 i j
      | inv_of j h => rw [map_inv]; exact h.inv_right
      | mul x y hx hy => rw [map_mul]; exact hx.mul_right hy
    refine Subgroup.commutator_le.mpr fun g hg h hh => (h2 g h).mpr ?_
    clear hg hh
    induction g using FreeGroup.induction_on with
    | C1 => rw [map_one]; exact Commute.one_left _
    | of i => exact h4 i h
    | inv_of i h => rw [map_inv]; exact h.inv_left
    | mul x y hx hy => rw [map_mul]; exact hx.mul_left hy

/-- Property. Longitudes that lie in the commutator subgroup, such as those of the Borromean rings,
give no relation in class two. -/
theorem relations_two_of_mem_commutator (w : ι → FreeGroup ι) (h : ∀ i, w i ∈ commutator _) :
    relations w 2 = (⊤ : Subgroup (FreeGroup ι)).lowerCentralSeries 2 := by
  rw [← relations_one 2]
  exact relations_congr w 1 1 fun i => by
    rw [Pi.one_apply, mul_one]
    exact inv_mem (h i)

/-- Non-example. In class three the longitudes of the Borromean rings do give new relations, so that
the quotient is no longer a free nilpotent group. -/
theorem relations_borromean_ne :
    relations ![⁅FreeGroup.of (1 : Fin 3), FreeGroup.of (2 : Fin 3)⁆,
        ⁅FreeGroup.of (2 : Fin 3), FreeGroup.of (0 : Fin 3)⁆,
        ⁅FreeGroup.of (0 : Fin 3), FreeGroup.of (1 : Fin 3)⁆] 3 ≠
      (⊤ : Subgroup (FreeGroup (Fin 3))).lowerCentralSeries 3 := by
  let A : Subgroup (DihedralGroup 8) :=
    { carrier := {x | x ∈ ({.r 0, .r 2, .r 4, .r 6} : Finset (DihedralGroup 8))}
      mul_mem' := fun {a b} => by revert a b; decide
      one_mem' := by decide
      inv_mem' := fun {a} => by revert a; decide }
  let B : Subgroup (DihedralGroup 8) :=
    { carrier := {x | x ∈ ({.r 0, .r 4} : Finset (DihedralGroup 8))}
      mul_mem' := fun {a b} => by revert a b; decide
      one_mem' := by decide
      inv_mem' := fun {a} => by revert a; decide }
  have h1 : ∀ g h : DihedralGroup 8, ⁅g, h⁆ ∈
      ({.r 0, .r 2, .r 4, .r 6} : Finset (DihedralGroup 8)) := by decide
  have h2 : ∀ g ∈ ({.r 0, .r 2, .r 4, .r 6} : Finset (DihedralGroup 8)), ∀ h : DihedralGroup 8,
      ⁅g, h⁆ ∈ ({.r 0, .r 4} : Finset (DihedralGroup 8)) := by decide
  have h3 : ∀ g ∈ ({.r 0, .r 4} : Finset (DihedralGroup 8)), ∀ h : DihedralGroup 8,
      ⁅g, h⁆ = 1 := by decide
  have hA : (⊤ : Subgroup (DihedralGroup 8)).lowerCentralSeries 1 ≤ A :=
    Subgroup.commutator_le.mpr fun g _ h _ => h1 g h
  have hB : (⊤ : Subgroup (DihedralGroup 8)).lowerCentralSeries 2 ≤ B :=
    Subgroup.commutator_le.mpr fun g hg h _ => h2 g (hA hg) h
  have hC : (⊤ : Subgroup (DihedralGroup 8)).lowerCentralSeries 3 = ⊥ :=
    eq_bot_iff.mpr (Subgroup.commutator_le.mpr fun g hg h _ => h3 g (hB hg) h)
  intro h
  let f : FreeGroup (Fin 3) →* DihedralGroup 8 := FreeGroup.lift ![.sr 0, .sr 0, .sr 1]
  have hf : (⊤ : Subgroup (FreeGroup (Fin 3))).lowerCentralSeries 3 ≤ f.ker := by
    rw [← relations_one 3, relations_le_ker_iff hC]
    simp
  have := (relations_le_ker_iff hC _ f).mp (h.trans_le hf) 0
  simp only [Matrix.cons_val_zero, map_commutatorElement, f, FreeGroup.lift_apply_of,
    Matrix.cons_val_one, Matrix.cons_val] at this
  revert this
  decide

end Published2.MilnorPresentation.Sanity
