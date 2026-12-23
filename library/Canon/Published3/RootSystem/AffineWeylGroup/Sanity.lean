/-
Tests for the affine Weyl group at a root of unity.
-/
import Canon.Published3.RootSystem.AffineWeylGroup
import Canon.Published3.RootSystem.RootOfUnity.Sanity
import Canon.RootSystem.Alcove.Sanity

/-!
# Tests for `Canon.Published3.RootSystem.AffineWeylGroup`

* It is the semidirect product of the Weyl group and the translations by the elements of the lattice
  `M`.
* For the datum of a simple Lie algebra it is the affine Weyl group of the library if the ratio `D`
  of the square lengths of the roots does not divide `l′`.  For `l = 0` it is the Weyl group.
* Type `B₂`: at a root of unity of order `8` it contains the translation by twice the long simple
  root, but not that by twice the short one.
-/

namespace Published3.AffineWeylGroupSanity

open QuantumGroup RootOfUnity

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-- For a datum of finite type the affine Weyl group consists of the maps `x ↦ w x + t` for `w` in
the Weyl group and `t` in the lattice `M`. -/
theorem mem_affineWeylGroup_iff [DecidableEq I] (hC : C.IsFiniteType) (l : ℕ)
    (s : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)) : s ∈ affineWeylGroup C l ↔
      ∃ w ∈ C.weylGroup, ∃ t ∈ translationLattice C l, ∀ x, s x = w x + C.toWeight t := by
  refine ⟨fun hs => RootOfUnitySanity.exists_apply_eq_of_mem_closure C l hs, ?_⟩
  rintro ⟨w, hw, t, ht, hs⟩
  have h1 : w.toAffineEquiv ∈ affineWeylGroup C l := by
    refine C.weylGroup_induction (p := fun w => w.toAffineEquiv ∈ affineWeylGroup C l)
      (one_mem _) ?_ hw
    intro i v _ hv
    refine mul_mem (a := (C.simpleReflectionEquiv i).toAffineEquiv) ?_ hv
    refine Subgroup.subset_closure ⟨i, 0, fun x => ?_⟩
    rw [zero_mul, sub_zero]
    exact C.simpleReflectionEquiv_apply i x
  have h2 : s = AffineEquiv.constVAdd ℤ (I → ℤ) (C.toWeight t) * w.toAffineEquiv :=
    AffineEquiv.ext fun x => (hs x).trans (add_comm _ _)
  rw [h2]
  exact mul_mem ((RootOfUnitySanity.constVAdd_toWeight_mem_closure_iff C hC l t).2 ht) h1

/-- If the numbers `l′_i` are all equal to `ℓ`, the affine Weyl group is that of the library at
`ℓ`. -/
theorem affineWeylGroup_eq (hC : C.IsFiniteType) {l ℓ : ℕ} (h : ∀ i, signOrder C l i = ℓ) :
    affineWeylGroup C l = C.affineWeylGroup ℓ := by
  classical
  ext s
  rw [mem_affineWeylGroup_iff C hC, CartanDatum.AlcoveSanity.mem_affineWeylGroup_iff C hC]
  refine exists_congr fun w => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨t, ht, hs⟩
    rw [RootOfUnitySanity.mem_translationLattice_iff] at ht
    choose c hc using ht
    refine ⟨c, fun x => ?_⟩
    rw [hs, ← C.toWeight_smul]
    congr 2
    funext i
    rw [hc, h, Pi.smul_apply, smul_eq_mul]
  · rintro ⟨c, hs⟩
    refine ⟨(ℓ : ℤ) • c, ?_, fun x => ?_⟩
    · rw [RootOfUnitySanity.mem_translationLattice_iff]
      intro i
      rw [h]
      exact dvd_mul_right _ _
    · rw [hs, C.toWeight_smul]

/-- For the Cartan datum of a simple Lie algebra and an order `l` for which the ratio `D` of the
square lengths of the roots does not divide `l′`, the affine Weyl group is that of the library at
`l′`: its translations are `l′` times the root lattice. -/
theorem affineWeylGroup_of_not_dvd (hC : C.IsSimple) {l : ℕ}
    (h : ¬ C.lacingNumber ∣ CartanDatum.reducedOrder l) :
    affineWeylGroup C l = C.affineWeylGroup (CartanDatum.reducedOrder l) :=
  affineWeylGroup_eq C hC.1 fun i => by
    rw [RootOfUnitySanity.signOrder_eq_of_isSimple C hC, if_neg h]

/-- For `l = 0`, a parameter of infinite order, the affine Weyl group is the Weyl group. -/
theorem mem_affineWeylGroup_zero_iff (hC : C.IsFiniteType) (s : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)) :
    s ∈ affineWeylGroup C 0 ↔ ∃ w ∈ C.weylGroup, s = w.toAffineEquiv := by
  classical
  have h0 : ∀ i, signOrder C 0 i = 0 := fun i => by simp [signOrder, CartanDatum.reducedOrder]
  rw [mem_affineWeylGroup_iff C hC]
  refine exists_congr fun w => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨t, ht, hs⟩
    rw [RootOfUnitySanity.mem_translationLattice_iff] at ht
    have h1 : t = 0 := funext fun i => by simpa [h0] using ht i
    exact AffineEquiv.ext fun x => by rw [hs, h1, C.toWeight_zero, add_zero]; rfl
  · rintro rfl
    exact ⟨0, zero_mem _, fun x => by rw [C.toWeight_zero, add_zero]; rfl⟩

/-- Type `B₂`, whose first simple root is short: at a root of unity of order `8` the affine Weyl
group contains the translation by twice the long simple root, but not that by twice the short
one. -/
theorem constVAdd_mem_affineWeylGroup_typeB2 :
    AffineEquiv.constVAdd ℤ (Fin 2 → ℤ) (CartanDatum.typeB2.toWeight (Pi.single 1 2)) ∈
        affineWeylGroup CartanDatum.typeB2 8 ∧
      AffineEquiv.constVAdd ℤ (Fin 2 → ℤ) (CartanDatum.typeB2.toWeight (Pi.single 0 2)) ∉
        affineWeylGroup CartanDatum.typeB2 8 := by
  have hC := CartanDatum.RootSanity.isFiniteType_small.2.1
  have h := RootOfUnitySanity.single_mem_translationLattice_typeB2
  rw [← RootOfUnitySanity.constVAdd_toWeight_mem_closure_iff _ hC,
    ← RootOfUnitySanity.constVAdd_toWeight_mem_closure_iff _ hC] at h
  exact h

end Published3.AffineWeylGroupSanity
