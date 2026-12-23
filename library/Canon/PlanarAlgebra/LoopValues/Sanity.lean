import Canon.PlanarAlgebra.LoopValues
import Canon.PlanarAlgebra.Trace.Sanity

/-!
# Tests for planar algebras and their loop values

The notion is the planar algebra of the theorem library, `Presentation.IsPlanar`, which asks
that the two closed strings are not zero as elements: here the same is said through their values.
In a planar algebra each of the two spaces of closed networks is the ground field in exactly one
way, the empty networks have the value one, and a closed string is its loop value times the
empty network.

The planar algebra of tensors on two colours over the rationals is a planar algebra with both
loop values `2`, and the planar algebra of charges has the loop values `2` and `1 / 2`. Over the
field with two elements the tensors on two colours have one-dimensional spaces of closed
networks and are not a planar algebra, the loop values being zero; the universal planar algebra
without labels is not one either, its closed networks spanning a larger space.
-/

namespace PlanarAlgebraB.LoopValuesSanity

open PlanarAlgebraB.BasicSanity PlanarAlgebraB.TraceSanity Presentation

section General

universe u v w

variable {K : Type w} [Field K] {L : ℕ → Type u} {P : ℕ → Type v} [∀ k, Ring (P k)]
  [∀ k, Algebra K (P k)] {incl : ∀ k, P k →ₐ[K] P (k + 1)}

/-- **The notion is the planar algebra of the theorem library.** The two loop values are not
zero exactly when the two closed strings are not zero as elements of their levels. -/
theorem isPlanarAlgebra_iff_isPlanar (Φ : Presentation K L P incl) :
    Φ.IsPlanarAlgebra ↔ Φ.IsPlanar := by
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    refine ⟨h0, h1, fun h => h2 ?_, fun h => h3 ?_⟩
    · by_cases hinj : Function.Injective (algebraMap K (P 0))
      · exact Φ.partitionFunction_false_eq hinj _ 0 (by rw [h, map_zero])
      · exact partitionFunction_false_eq_zero Φ hinj _
    · by_cases hinj : Function.Injective (algebraMap K (P 1))
      · refine Φ.partitionFunction_true_eq hinj _ 0 ?_
        rw [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single, ← MonoidAlgebra.of_apply, h,
          map_zero]
      · exact partitionFunction_true_eq_zero Φ hinj _
  · intro h
    exact ⟨h.1, h.2.1, loopParameter_ne_zero h false, loopParameter_ne_zero h true⟩

/-- **The two spaces of closed networks are the ground field.** In a planar algebra every
closed network with unshaded outer region is a scalar multiple of the empty one, and every
tangle on one straight string is a scalar multiple of the string, each in exactly one way. -/
theorem IsPlanarAlgebra.existsUnique_algebraMap_eq {Φ : Presentation K L P incl}
    (h : Φ.IsPlanarAlgebra) :
    (∀ x : P 0, ∃! c : K, algebraMap K (P 0) c = x) ∧
      ∀ x ∈ Φ.straight 1 1, ∃! c : K, algebraMap K (P 1) c = x := by
  have hΦ := (isPlanarAlgebra_iff_isPlanar Φ).1 h
  constructor
  · intro x
    obtain ⟨y, rfl⟩ := Φ.surjective 0 x
    obtain ⟨c, hc⟩ := BasicSanity.IsPlanar.exists_algebraMap_eq_false hΦ y
    exact ⟨c, hc, fun d hd => hΦ.algebraMap_injective_zero (hd.trans hc.symm)⟩
  · intro x hx
    rw [BasicSanity.IsPlanar.straight_one_one hΦ] at hx
    obtain ⟨c, hc⟩ := Algebra.mem_bot.mp hx
    exact ⟨c, hc, fun d hd => hΦ.algebraMap_injective_one (hd.trans hc.symm)⟩

/-- **The empty networks have the value one.** The partition function of a planar algebra is
`1` on the empty network of each shading. -/
theorem IsPlanarAlgebra.partitionFunction_one {Φ : Presentation K L P incl}
    (h : Φ.IsPlanarAlgebra) (s : Bool) : Φ.partitionFunction s 1 = 1 :=
  BasicSanity.IsPlanar.partitionFunction_one ((isPlanarAlgebra_iff_isPlanar Φ).1 h) s

/-- **A closed string is its loop value.** In a planar algebra the closed string with unshaded
outer region is the first loop value times the unit of `P 0`, and the closed string with shaded
outer region, on the right of a straight string, is the second loop value times the unit of
`P 1`. -/
theorem IsPlanarAlgebra.toFun_loop {Φ : Presentation K L P incl} (h : Φ.IsPlanarAlgebra) :
    Φ.toFun 0 (MonoidAlgebra.of K _ (TangleB.closeRight (1 : TangleB L false 1 1))) =
        Φ.loopParameter false • 1 ∧
      Φ.toFun 1 (MonoidAlgebra.of K _
          (TangleB.addStrandLeft (TangleB.closeRight (1 : TangleB L true 1 1)))) =
        Φ.loopParameter true • 1 :=
  ⟨TraceSanity.toFun_loop ((isPlanarAlgebra_iff_isPlanar Φ).1 h),
    TraceSanity.toFun_loop_shaded ((isPlanarAlgebra_iff_isPlanar Φ).1 h)⟩

end General

section Examples

/-- **Tensors on two colours.** Over the rationals the planar algebra of tensors on two colours
is a planar algebra, and both its loop values are `2`. -/
theorem tensor_rat_isPlanarAlgebra :
    (tensor ℚ (Fin 2)).IsPlanarAlgebra ∧ (tensor ℚ (Fin 2)).loopParameter false = 2 ∧
      (tensor ℚ (Fin 2)).loopParameter true = 2 := by
  refine ⟨(isPlanarAlgebra_iff_isPlanar _).2 (tensor_isPlanar ℚ (Fin 2)), ?_, ?_⟩ <;>
    rw [tensor_loopParameter, Fintype.card_fin] <;> norm_num

/-- **Two different loop values.** Over the rationals the planar algebra of charges of the unit
`2` is a planar algebra with the loop values `2` and `1 / 2`. -/
theorem charged_two_isPlanarAlgebra (L : ℕ → Type*) :
    (charged L (Units.mk0 (2 : ℚ) two_ne_zero)).IsPlanarAlgebra ∧
      (charged L (Units.mk0 (2 : ℚ) two_ne_zero)).loopParameter false = 2 ∧
      (charged L (Units.mk0 (2 : ℚ) two_ne_zero)).loopParameter true = 1 / 2 :=
  ⟨(isPlanarAlgebra_iff_isPlanar _).2 (charged_isPlanar L _), (charged_two L).1,
    (charged_two L).2.1⟩

/-- **Loop values zero.** Over the field with two elements the general planar algebra of tensors
on two colours has one-dimensional spaces of closed networks of both shadings, and it is not a
planar algebra: its loop values are the number of colours, which is zero in the field. -/
theorem tensor_zmod_two_not_isPlanarAlgebra :
    Module.finrank (ZMod 2) (Matrix (Fin 0 → Fin 2) (Fin 0 → Fin 2) (ZMod 2)) = 1 ∧
      Module.finrank (ZMod 2) ((tensor (ZMod 2) (Fin 2)).straight 1 1) = 1 ∧
      ¬ (tensor (ZMod 2) (Fin 2)).IsPlanarAlgebra := by
  refine ⟨?_, ?_, fun h => ?_⟩
  · rw [Module.finrank_matrix, Fintype.card_unique, Module.finrank_self]
  · rw [tensor_straight_one_one]
    exact Subalgebra.finrank_bot
  · have h1 := (tensor_isPlanar_iff (ZMod 2) (Fin 2)).1 ((isPlanarAlgebra_iff_isPlanar _).1 h)
    rw [Fintype.card_fin] at h1
    exact h1 (by decide)

/-- **Closed networks spanning more than a line.** The universal planar algebra, whose levels
are the formal combinations of tangles, is a general planar algebra that is not a planar
algebra, whatever the labels: the empty network and the closed string are independent in it. -/
theorem not_isPlanarAlgebra_universal (K : Type*) [Field K] (L : ℕ → Type*)
    (Φ : Presentation K L (fun k => MonoidAlgebra K (TangleB L false k k)) (universalIncl K L)) :
    ¬ Φ.IsPlanarAlgebra :=
  fun h => finrank_universal_zero_ne_one K L h.1

end Examples

end PlanarAlgebraB.LoopValuesSanity
