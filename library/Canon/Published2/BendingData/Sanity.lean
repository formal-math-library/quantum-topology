/-
Tests for bending data.
-/
import Canon.Lemmas.Links2.BendingData.Diagonal
import Canon.Lemmas.Links2.BendingData.Splittings
import Canon.Lemmas.Links2.BendingData.Values
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Tests for bending data

* The splittings of a group are those of `Group.SplitsOver`; a finite group has none.
* The values of a bent representation, for both kinds of splittings; at the parameter `0` nothing is
  bent, and the bent representation depends continuously on the parameter.
* The free group on two generators can be bent along the trivial subgroup, and the traces change.
* The group of the integers is an HNN extension of the trivial group, and bending multiplies the
  image of the generator.
* A representation cannot be bent by diagonal matrices if an element of the subgroup over which the
  group splits has a matrix that is not diagonal.
-/

namespace Published2.BendingData.Sanity

open Matrix Monoid
open scoped MatrixGroups

/-- A group splits over a subgroup exactly if it has a splitting over it. -/
theorem splitsOver_iff {G : Type*} [Group G] (C : Subgroup G) :
    Group.SplitsOver C ↔ ∃ S : Splitting G, S.edge = C := by
  constructor
  · rintro (⟨K, h₁, h₂, rfl, h⟩ | ⟨A, C, B, φ, s, hs, rfl, h⟩)
    · exact ⟨.amalgam K (Bool.forall_bool.2 ⟨h₂, h₁⟩) h, rfl⟩
    · exact ⟨.hnn A C B φ s hs h, rfl⟩
  · rintro ⟨S, rfl⟩
    cases S with
    | amalgam K hK h => exact .inl ⟨K, hK true, hK false, rfl, h⟩
    | hnn A C B φ s hs h => exact .inr ⟨A, C, B, φ, s, hs, rfl, h⟩

/-- A finite group has no splitting. -/
theorem isEmpty_splitting {G : Type*} [Group G] [Finite G] : IsEmpty (Splitting G) := by
  refine ⟨fun S => ?_⟩
  obtain ⟨g, hg⟩ : ∃ g : G, orderOf g = 0 := by
    cases S with
    | amalgam K hK h =>
      exact PushoutI.exists_orderOf_eq_zero_of_bijective K _ (PushoutI.lift_subtype_of K) h
        (hK true) (hK false)
    | hnn A C B φ s hs h =>
      obtain ⟨f, hf, -⟩ := HNNExtension.exists_hom_int_of_bijective _ h
      exact ⟨_, HNNExtension.orderOf_eq_zero_of_apply_eq_ofAdd_one f hf⟩
  exact (orderOf_pos g).ne' hg

section General

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- On an amalgamated free product the bent representation is the one that is kept on the first
factor and conjugated on the second. -/
theorem eq_bend_iff_amalgam (D : BendingData G H) {K hK h} (hD : D.splitting = .amalgam K hK h)
    (t : ℝ) (ρ : G →* H) : ρ = D.bend t ↔ (∀ g ∈ K false, ρ g = D.rep g) ∧
      ∀ g ∈ K true, ρ g = D.param (.ofAdd t) * D.rep g * (D.param (.ofAdd t))⁻¹ := by
  obtain ⟨S, ρ', c, hc⟩ := D
  dsimp only at hD
  subst hD
  exact Splitting.eq_bend_iff_amalgam _

/-- On an HNN extension the bent representation is the one that is kept on the base and multiplied
by the element of the one-parameter subgroup on the stable letter. -/
theorem eq_bend_iff_hnn (D : BendingData G H) {A C B φ s hs h}
    (hD : D.splitting = .hnn A C B φ s hs h) (t : ℝ) (ρ : G →* H) :
    ρ = D.bend t ↔ (∀ g ∈ A, ρ g = D.rep g) ∧ ρ s = D.rep s * D.param (.ofAdd t) := by
  obtain ⟨S, ρ', c, hc⟩ := D
  dsimp only at hD
  subst hD
  exact Splitting.eq_bend_iff_hnn _

/-- At the parameter `0` the representation is not bent. -/
theorem bend_zero (D : BendingData G H) : D.bend 0 = D.rep :=
  BendingData.bend_zero D

/-- The bent representation depends continuously on the parameter. -/
theorem continuous_bend (D : BendingData G H) (g : G) : Continuous fun t => D.bend t g := by
  have hc : Continuous fun t : ℝ => D.param (.ofAdd t) := D.param.continuous.comp continuous_ofAdd
  let S : Subgroup G :=
    { carrier := {g | Continuous fun t => D.bend t g}
      one_mem' := continuous_const.congr fun t => (map_one (D.bend t)).symm
      mul_mem' := fun {a b} ha hb =>
        (Continuous.mul ha hb).congr fun t => (map_mul (D.bend t) a b).symm
      inv_mem' := fun {a} ha => (Continuous.inv ha).congr fun t => (map_inv (D.bend t) a).symm }
  change g ∈ S
  rcases hD : D.splitting with ⟨K, hK, h⟩ | ⟨A, C, B, φ, s, hs, h⟩
  · have hb (t : ℝ) := (eq_bend_iff_amalgam D hD t _).1 rfl
    have hK : K true ⊔ K false ≤ S := sup_le
      (fun g hg => ((hc.mul continuous_const).mul hc.inv).congr fun t => ((hb t).2 g hg).symm)
      fun g hg => (continuous_const (y := D.rep g)).congr fun t => ((hb t).1 g hg).symm
    rw [PushoutI.sup_eq_top_of_surjective K _ (PushoutI.lift_subtype_of K) h.surjective] at hK
    exact hK (Subgroup.mem_top g)
  · have hb (t : ℝ) := (eq_bend_iff_hnn D hD t _).1 rfl
    obtain ⟨x, rfl⟩ := h.surjective g
    induction x using HNNExtension.induction_on with
    | of a =>
      rw [HNNExtension.lift_of]
      exact (continuous_const (y := D.rep a)).congr fun t => ((hb t).1 a a.2).symm
    | t =>
      rw [HNNExtension.lift_t]
      exact (continuous_const.mul hc).congr fun t => (hb t).2.symm
    | mul x y hx hy => exact (map_mul (HNNExtension.lift A.subtype s hs) x y) ▸ mul_mem hx hy
    | inv x hx => exact (map_inv (HNNExtension.lift A.subtype s hs) x) ▸ inv_mem hx

end General

/-- Bend the representation of the free group on two generators that sends both of them to the
matrix with the rows `(2, 1)` and `(1, 1)` by diagonal matrices, along the trivial subgroup.  The
trace of the product of the generators becomes `5 + exp (2 t) + exp (-2 t)`. -/
theorem exists_freeGroup : ∃ D : BendingData (FreeGroup Bool) SL(2, ℂ), D.splitting.edge = ⊥ ∧
    D.param = diagonalSubgroup 1 ∧ ∀ t : ℝ, (D.bend t (.of false * .of true)).1.trace =
      5 + Complex.exp (2 * t) + Complex.exp (-(2 * t)) := by
  let A : SL(2, ℂ) := ⟨!![2, 1; 1, 1], by norm_num [Matrix.det_fin_two_of]⟩
  let D : BendingData (FreeGroup Bool) SL(2, ℂ) :=
    ⟨.amalgam _ zpowers_of_ne_top bijective_amalgamHom_freeGroup, FreeGroup.lift fun _ => A,
      diagonalSubgroup 1, fun t g hg => by
        rw [show g = 1 from Subgroup.mem_bot.1 (iInf_zpowers_of ▸ hg), map_one]
        exact .one_right _⟩
  refine ⟨D, iInf_zpowers_of, rfl, fun t => ?_⟩
  obtain ⟨h₀, h₁⟩ := (eq_bend_iff_amalgam D rfl t _).1 rfl
  have hA (i : Bool) : D.rep (.of i) = A := FreeGroup.lift_apply_of
  rw [map_mul, h₀ _ (Subgroup.mem_zpowers _), h₁ _ (Subgroup.mem_zpowers _), hA, hA,
    SpecialLinearGroup.coe_mul]
  rw [coe_conj_diagonalSubgroup 1 t A]
  rw [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [A]
  ring

/-- A representation of the group of the integers can be bent along the trivial subgroup by every
one-parameter subgroup; the image of the generator is multiplied by the elements of that subgroup.
-/
theorem exists_int {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (ρ : Multiplicative ℤ →* H) (c : Multiplicative ℝ →ₜ* H) :
    ∃ D : BendingData (Multiplicative ℤ) H, D.splitting.edge = ⊥ ∧ D.rep = ρ ∧ D.param = c ∧
      ∀ t, D.bend t (.ofAdd 1) = ρ (.ofAdd 1) * c (.ofAdd t) := by
  have hC : (Splitting.hnn _ _ _ _ _ _ bijective_lift_int).edge = ⊥ := Subgroup.map_bot _
  refine ⟨⟨.hnn _ _ _ _ _ _ bijective_lift_int, ρ, c, fun t g hg => ?_⟩, hC, rfl, rfl,
    fun t => ((eq_bend_iff_hnn _ rfl t _).1 rfl).2⟩
  rw [hC, Subgroup.mem_bot] at hg
  rw [hg, map_one]
  exact .one_right _

/-- A representation cannot be bent by diagonal matrices if it sends an element of the subgroup over
which the group splits to a matrix with the entry `1` beside the diagonal. -/
theorem not_exists_of_mem_edge {G : Type*} [Group G] (g : G) : ¬ ∃ D : BendingData G SL(2, ℂ),
    g ∈ D.splitting.edge ∧ D.param = diagonalSubgroup 1 ∧ (D.rep g).1 0 1 = 1 := by
  rintro ⟨D, hC, hc, hρ⟩
  obtain ⟨t, ht⟩ := exists_exp_ne_one one_ne_zero
  have h₁ := (D.commute t g hC).mul_inv_cancel
  rw [hc] at h₁
  have h₂ := congrFun (congrFun ((coe_conj_diagonalSubgroup 1 t (D.rep g)).symm.trans
    (congrArg Subtype.val h₁)) 0) 1
  refine ht ?_
  simpa [hρ] using h₂

end Published2.BendingData.Sanity
