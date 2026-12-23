import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelTwist
import Canon.Other.Proofs.Lemmas.QuantumGroup.RankOne.Fusion
import Canon.Other.Proofs.Lemmas.QuantumGroup.RankOne.Pivotal
import Canon.Other.Proofs.Lemmas.QuantumGroup.RankOne.Splitting
import Canon.Other.Proofs.Lemmas.QuantumGroup.Tilting.Existence

/-!
# The twist on the Weyl modules of quantum `sl₂`

At a parameter `ζ = s ^ 2` the inverse ribbon element is `s ^ (a (a + 2))` on the Weyl module of
weight `a`, and in the quotient by negligible morphisms no other values occur.

## Main results

* `Canon.LusztigSpecialisation.twist_weylTilting`
* `Canon.LusztigSpecialisation.eq_zero_of_twist_eq_smul`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.LusztigSpecialisation

open CartanDatum (typeA)

variable {k : Type} [Field k] [CharZero k] {ζ s : kˣ} {ℓ : ℕ}
  (hne : ∀ m, m + 1 < ℓ → qNat ζ (m + 1) ≠ 0)

/-- An inverse ribbon action on the Weyl module of weight `a` is `s ^ (a (a + 2))`. -/
theorem twist_weylTilting {a : ℕ} (ha : a < ℓ) (f : weylTilting hne a ha ⟶ weylTilting hne a ha)
    (hf : IsInverseRibbonAction (typeA 1) ζ s [0] (weylTilting hne a ha).obj
      f.hom.hom.hom.hom) :
    f = ((s ^ (a * (a + 2)) : kˣ) : k) • 𝟙 (weylTilting hne a ha) := by
  obtain ⟨c, hc⟩ := hom_weylTilting_eq_smul hne ha f
  suffices c = ((s ^ (a * (a + 2)) : kˣ) : k) by rw [hc, this]
  have h := hf.apply_of_isMaximalWeight CartanDatum.TypeA.isFiniteType
    (isGreatestWeight_weylModule (ζ := ζ) (n := fun _ : Fin 1 => a)
      CartanDatum.TypeA.isFiniteType).isMaximalWeight (rankOneTop_mem (ζ := ζ) a)
  have e : c • rankOneTop ζ a = tiltingMap f (rankOneTop ζ a) :=
    (congrArg (fun g => tiltingMap g (rankOneTop ζ a)) hc).symm
  refine smul_left_injective k (rankOneTop_ne_zero (ζ := ζ) a) ((e.trans h).trans ?_)
  congr 1
  rw [NaturalModule.symmetriserGcd_A1, NaturalModule.weightExponent_A1, ← zpow_natCast]
  simp [CartanDatum.weylVector]

include hne in
attribute [local instance] rankOneRightRigid in
/-- In the quotient by negligible morphisms an object on which the twist is a scalar other than
the `s ^ (a (a + 2))`, `a < ℓ - 1`, is zero. -/
theorem eq_zero_of_twist_eq_smul (hzero : qNat ζ ℓ = 0) (hs : s ^ 2 = ζ) (h1 : 1 < ℓ)
    [BraidedCategory (RankOneTilting ζ)] [R : RibbonCategory (RankOneTilting ζ)]
    (hP : (RibbonCategory.pivotalCategory : PivotalCategory (RankOneTilting ζ)) = tiltingPivotal ζ)
    (hθ : ∀ X : RankOneTilting ζ, IsInverseRibbonAction (typeA 1) ζ s [0] X.obj
      (RibbonCategory.twist X).hom.hom.hom.hom.hom)
    {c : k} (hc : ∀ a : ℕ, a < ℓ - 1 → c ≠ ((s ^ (a * (a + 2)) : kˣ) : k))
    (X : NegligibleQuotient (RankOneTilting ζ))
    (hX : (RibbonCategory.twist X).hom = c • 𝟙 X) : 𝟙 X = 0 := by
  let Q := NegligibleQuotient.functor (RankOneTilting ζ)
  let w : Fin (ℓ - 1) → RankOneTilting ζ :=
    fun a => weylTilting hne a (lt_of_lt_of_le a.2 (Nat.sub_le ℓ 1))
  have hsplit : IsSplittingFamily k fun a => Q.obj (w a) := by
    have key : ∀ P : PivotalCategory (RankOneTilting ζ), P = tiltingPivotal ζ →
        letI := P
        IsSplittingFamily k fun a =>
          (NegligibleQuotient.functor (RankOneTilting ζ)).obj (w a) := by
      rintro P rfl
      let := tiltingPivotal ζ
      have := isSpherical_rankOne hs
      exact isSplittingFamily_weylClass (rankOneSplits_all (hne := hne) hzero h1)
    exact key _ hP
  obtain ⟨n, idx, u, v, huv⟩ := hsplit.exists_sum_eq_id X
  rw [← huv]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h := RibbonCategory.twist_naturality (u i)
  rw [show (RibbonCategory.twist (Q.obj (w (idx i)))).hom =
      ((s ^ ((idx i : ℕ) * ((idx i : ℕ) + 2)) : kˣ) : k) • 𝟙 (Q.obj (w (idx i))) from
    (congrArg Q.map (twist_weylTilting hne _ _ (hθ (w (idx i))))).trans rfl, hX,
    Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp, ← sub_eq_zero,
    ← sub_smul, smul_eq_zero, sub_eq_zero] at h
  rw [(h.resolve_left (hc _ (idx i).2).symm), Limits.zero_comp]

end Canon.LusztigSpecialisation

end
