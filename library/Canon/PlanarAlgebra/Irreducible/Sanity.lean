import Canon.PlanarAlgebra.Irreducible
import Canon.PlanarAlgebra.Trace.Sanity

/-!
# Tests for irreducible planar algebras

A planar algebra is irreducible exactly when every box with one string is a scalar multiple of
the unit; then the string of every such box can be taken straight. Every planar algebra without
labels is irreducible: these are the planar algebras of Temperley and Lieb and their quotients,
and the one with loop value `2` over the rationals is an instance. The planar algebra of
charges, all of whose levels are the scalars, is irreducible, and the planar algebra of tensors
is irreducible exactly when there is one colour: on two colours it is a planar algebra whose
space of boxes with one string has dimension four.
-/

namespace PlanarAlgebraB.IrreducibleSanity

open PlanarAlgebraB.BasicSanity Presentation

section General

universe u v w

variable {K : Type w} [Field K] {L : ℕ → Type u} {P : ℕ → Type v} [∀ k, Ring (P k)]
  [∀ k, Algebra K (P k)] {incl : ∀ k, P k →ₐ[K] P (k + 1)}

/-- **The boxes with one string are the scalars.** A planar algebra is irreducible exactly when
every element of `P 1` is a scalar multiple of the unit. -/
theorem isIrreducible_iff_forall_exists_algebraMap_eq (Φ : Presentation K L P incl) :
    Φ.IsIrreducible ↔ Φ.IsPlanar ∧ ∀ x : P 1, ∃ c : K, algebraMap K (P 1) c = x := by
  refine and_congr_right fun hΦ => ?_
  have h1 : (1 : P 1) ≠ 0 := fun h =>
    one_ne_zero (hΦ.algebraMap_injective_one ((map_one _).trans (h.trans (map_zero _).symm)))
  rw [finrank_eq_one_iff_of_nonzero' (1 : P 1) h1]
  exact forall_congr' fun x => exists_congr fun c => by rw [Algebra.algebraMap_eq_smul_one]

/-- In an irreducible planar algebra the scalar of a box with one string is unique. -/
theorem IsIrreducible.existsUnique_algebraMap_eq {Φ : Presentation K L P incl}
    (h : Φ.IsIrreducible) (x : P 1) : ∃! c : K, algebraMap K (P 1) c = x := by
  obtain ⟨c, hc⟩ := ((isIrreducible_iff_forall_exists_algebraMap_eq Φ).1 h).2 x
  exact ⟨c, hc, fun d hd => h.1.algebraMap_injective_one (hd.trans hc.symm)⟩

/-- In an irreducible planar algebra every box with one string is a combination of tangles
whose string is straight. -/
theorem IsIrreducible.straight_one_one {Φ : Presentation K L P incl} (h : Φ.IsIrreducible) :
    Φ.straight 1 1 = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨c, rfl⟩ := ((isIrreducible_iff_forall_exists_algebraMap_eq Φ).1 h).2 x
  exact Subalgebra.algebraMap_mem _ c

/-- **Temperley and Lieb.** Every planar algebra without labels is irreducible: a tangle with
one string and no labels is the straight string with closed loops beside it, a scalar multiple
of the unit. These are the planar algebras of Temperley and Lieb and their quotients. -/
theorem isIrreducible_of_isEmpty [∀ k, IsEmpty (L k)] {Φ : Presentation K L P incl}
    (hΦ : Φ.IsPlanar) : Φ.IsIrreducible := by
  refine (isIrreducible_iff_forall_exists_algebraMap_eq Φ).2 ⟨hΦ, fun x => ?_⟩
  obtain ⟨y, rfl⟩ := Φ.surjective 1 x
  obtain ⟨c, hc⟩ := Φ.exists_smul_one_eq_toFun
    ((TraceSanity.toFun_loop hΦ).trans (Algebra.algebraMap_eq_smul_one _).symm)
    ((TraceSanity.toFun_loop_shaded hΦ).trans (Algebra.algebraMap_eq_smul_one _).symm)
    (Nat.le_refl 1) y
  exact ⟨c, (Algebra.algebraMap_eq_smul_one c).trans hc⟩

end General

section Examples

/-- The planar algebra of Temperley and Lieb with loop value `2` over the rationals, presented
without labels by the two relations that a closed loop is twice the empty tangle, is
irreducible. -/
theorem exists_isIrreducible_loopRelations :
    ∃ Φ : Presentation ℚ Presented.NoLabel (fun k => Presented ℚ (Presented.loopRelations 2) k)
      (Presented.incl ℚ (Presented.loopRelations 2)),
      (∀ k, Φ.toFun k = Presented.mk ℚ (Presented.loopRelations 2) k) ∧ Φ.IsIrreducible := by
  obtain ⟨Φ, hΦ, hplanar, -⟩ := exists_isPlanar_loopRelations
  exact ⟨Φ, hΦ, isIrreducible_of_isEmpty hplanar⟩

/-- The planar algebra of charges, all of whose levels are the scalars, is irreducible, also
when its two loop values differ. -/
theorem charged_isIrreducible {K : Type*} [Field K] (L : ℕ → Type*) (c : Kˣ) :
    (charged L c).IsIrreducible :=
  ⟨charged_isPlanar L c, Module.finrank_self K⟩

/-- The planar algebra of tensors is irreducible exactly when there is one colour: its boxes
with one string are the matrices on the colours. -/
theorem tensor_isIrreducible_iff (K : Type*) [Field K] (I : Type*) [Fintype I] [DecidableEq I]
    [Nonempty I] : (tensor K I).IsIrreducible ↔ Fintype.card I = 1 := by
  have hfin : Module.finrank K (Matrix (Fin 1 → I) (Fin 1 → I) K) =
      Fintype.card I * Fintype.card I := by
    rw [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fun, Fintype.card_fin,
      pow_one]
  constructor
  · rintro ⟨-, h⟩
    rw [hfin] at h
    exact Nat.eq_one_of_mul_eq_one_right h
  · intro h
    refine ⟨(tensor_isPlanar_iff K I).2 ?_, ?_⟩
    · rw [h, Nat.cast_one]
      exact one_ne_zero
    · rw [hfin, h]

/-- A planar algebra that is not irreducible: over the rationals, the planar algebra of tensors
on two colours, whose space of boxes with one string has dimension four. -/
theorem tensor_rat_isPlanar_not_isIrreducible :
    (tensor ℚ (Fin 2)).IsPlanar ∧ ¬ (tensor ℚ (Fin 2)).IsIrreducible := by
  refine ⟨tensor_isPlanar ℚ (Fin 2), fun h => ?_⟩
  have h1 := (tensor_isIrreducible_iff ℚ (Fin 2)).1 h
  rw [Fintype.card_fin] at h1
  exact absurd h1 (by norm_num)

end Examples

end PlanarAlgebraB.IrreducibleSanity
