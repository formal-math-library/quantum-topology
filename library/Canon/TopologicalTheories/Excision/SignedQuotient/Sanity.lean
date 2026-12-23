/-
Tests for chain groups of oriented points and signed counts.
-/
import Mathlib.Tactic
import Canon.TopologicalTheories.Excision.SignedQuotient

/-!
# Tests for signed quotients

Two orientations of one point give opposite elements of an infinite cyclic group, a configuration
counts with its sign, and the stated defaults of the count hold.
-/

noncomputable section

namespace FarTopology.Excision.SignedQuotientSanity

/-- `false` and `true` are one point with opposite orientations. -/
def Opposite (a b : Bool) (e : ℤ) : Prop := a = false ∧ b = true ∧ e = -1

/-- `false` is related to `true` by a number that is no sign. -/
def Double (a b : Bool) (e : ℤ) : Prop := a = false ∧ b = true ∧ e = 2

/-- No relation. -/
def Free (_ _ : Bool) (_ : ℤ) : Prop := False

/-- The homomorphism of a quotient given on the two points. -/
theorem exists_hom (R : Bool → Bool → ℤ → Prop) (f : Bool → ℤ)
    (h : ∀ p q e, R p q e → IsUnit e → f p = e * f q) :
    ∃ φ : SignedQuotient R →+ ℤ, ∀ b, φ (SignedQuotient.point R b) = f b := by
  let g : (Bool →₀ ℤ) →+ ℤ := Finsupp.liftAddHom fun b => zmultiplesHom ℤ (f b)
  have hle : signedRelations R ≤ g.ker := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro z ⟨p, q, e, hR, he, rfl⟩
    simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, g, map_sub, Finsupp.liftAddHom_apply_single,
      zmultiplesHom_apply, h p q e hR he, smul_eq_mul, one_mul, sub_self]
  exact ⟨QuotientAddGroup.lift _ g hle, fun b => by simp [SignedQuotient.point, g]⟩

/-- The two orientations of a point are opposite, and neither has order one or two. -/
theorem point_opposite :
    SignedQuotient.point Opposite false = -SignedQuotient.point Opposite true ∧
      SignedQuotient.point Opposite true + SignedQuotient.point Opposite true ≠ 0 := by
  refine ⟨(SignedQuotient.point_eq_zsmul ⟨rfl, rfl, rfl⟩ isUnit_one.neg).trans
    (neg_one_zsmul _), fun e => ?_⟩
  obtain ⟨φ, hφ⟩ := exists_hom Opposite (fun b => if b then 1 else -1) (by
    rintro p q e ⟨rfl, rfl, rfl⟩ -
    simp)
  simpa [hφ] using congrArg φ e

/-- Only signs relate points. -/
theorem point_double :
    SignedQuotient.point Double false ≠ (2 : ℤ) • SignedQuotient.point Double true := fun e => by
  obtain ⟨φ, hφ⟩ := exists_hom Double (fun b => if b then 0 else 1) (by
    rintro p q e ⟨rfl, rfl, rfl⟩ he
    norm_num [Int.isUnit_iff] at he)
  simpa [hφ] using congrArg φ e

/-- A configuration with the sign `-1` counts as minus its end point. -/
theorem countValue_neg :
    countValue Free (fun (_ : Unit) (_ : Unit) (q : Bool) σ => q = true ∧ σ = -1) () =
      -SignedQuotient.point Free true := by
  have h : ∃! v : SignedQuotient Free, ∃ q σ, (q = true ∧ σ = (-1 : ℤ)) ∧ IsUnit σ ∧
      v = σ • SignedQuotient.point Free q :=
    ⟨_, ⟨true, -1, ⟨rfl, rfl⟩, isUnit_one.neg, rfl⟩, fun v ⟨q, σ, e, _, hv⟩ => by
      rw [hv, e.1, e.2]⟩
  rw [countValue, finsum_eq_single _ () fun x hx => absurd rfl hx, dif_pos h]
  obtain ⟨q, σ, e, -, hv⟩ := (Exists.choose_spec h).1
  exact hv.trans (by rw [e.1, e.2, neg_one_zsmul])

/-- A configuration that leads to two different elements contributes nothing. -/
theorem countValue_ambiguous :
    countValue Free (fun (_ : Unit) (_ : Unit) (_ : Bool) σ => σ = 1) () = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun x => dif_neg fun h => ?_
  have e := h.unique ⟨true, 1, rfl, isUnit_one, rfl⟩ ⟨false, 1, rfl, isUnit_one, rfl⟩
  obtain ⟨φ, hφ⟩ := exists_hom Free (fun b => if b then 1 else 0) (fun _ _ _ hf => hf.elim)
  simpa [hφ] using congrArg φ e

/-- A count that is no sign contributes nothing. -/
theorem countValue_double :
    countValue Free (fun (_ : Unit) (_ : Unit) (q : Bool) σ => q = true ∧ σ = 2) () = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun x => dif_neg fun h => ?_
  obtain ⟨-, ⟨q, σ, ⟨-, rfl⟩, hσ, -⟩, -⟩ := h
  norm_num [Int.isUnit_iff] at hσ

/-- A count that does not respect the relations gives the zero homomorphism. -/
theorem countHom_not_respecting :
    countHom Opposite Free (fun (_ : Bool) (_ : Unit) (q : Bool) σ => q = true ∧ σ = 1) = 0 := by
  refine dif_neg fun h => ?_
  have hv : ∀ p : Bool, countValue Free
      (fun (_ : Bool) (_ : Unit) (q : Bool) σ => q = true ∧ σ = (1 : ℤ)) p =
        SignedQuotient.point Free true := fun p => by
    have hu : ∃! v : SignedQuotient Free, ∃ q σ, (q = true ∧ σ = (1 : ℤ)) ∧ IsUnit σ ∧
        v = σ • SignedQuotient.point Free q :=
      ⟨_, ⟨true, 1, ⟨rfl, rfl⟩, isUnit_one, rfl⟩, fun v ⟨q, σ, e, _, hv⟩ => by rw [hv, e.1, e.2]⟩
    rw [countValue, finsum_eq_single _ () fun x hx => absurd rfl hx, dif_pos hu]
    obtain ⟨q, σ, e, -, hv⟩ := (Exists.choose_spec hu).1
    exact hv.trans (by rw [e.1, e.2, one_zsmul])
  have hmem : Finsupp.single false 1 - Finsupp.single true (-1) ∈ signedRelations Opposite :=
    AddSubgroup.subset_closure ⟨false, true, -1, ⟨rfl, rfl, rfl⟩, isUnit_one.neg, rfl⟩
  have h0 := h hmem
  simp [hv] at h0
  obtain ⟨φ, hφ⟩ := exists_hom Free (fun b => if b then 1 else 0) (fun _ _ _ hf => hf.elim)
  have := congrArg φ h0
  simp [hφ] at this

end FarTopology.Excision.SignedQuotientSanity

end
