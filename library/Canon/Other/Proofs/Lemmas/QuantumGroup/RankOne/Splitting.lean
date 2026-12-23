import Canon.Other.Proofs.Lemmas.QuantumGroup.RankOne.Generation
import Canon.Other.Proofs.Lemmas.QuantumGroup.RankOne.Quotient

/-!
# Every tilting module of quantum `sl₂` splits through the Weyl modules below `ℓ`

The identity of a tilting module is a combination of composites through tensor powers of the
module of weight one, and these split through the Weyl modules below `ℓ` up to negligible maps.

## Main results

* `Canon.LusztigSpecialisation.rankOneSplits_all`
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits

namespace Canon.LusztigSpecialisation

open CartanDatum (typeA)

variable {k : Type} [Field k] [CharZero k] {ζ : kˣ}

attribute [local instance] rankOneRightRigid rankOnePivotal

variable {ℓ : ℕ} {hne : ∀ m, m + 1 < ℓ → qNat ζ (m + 1) ≠ 0} [IsSpherical (RankOneTilting ζ)]

/-- The tensor powers of the module of weight one are tilting and split. -/
lemma exists_split_tensorPow_one (hzero : qNat ζ ℓ = 0) (h1 : 1 < ℓ) (n : ℕ) :
    ∃ P : RankOneTilting ζ, RankOneSplits hne P ∧ P.obj = tensorPow (rankOneWeyl ζ 1) n := by
  induction n with
  | zero =>
    exact ⟨𝟙_ _, (rankOneSplits_weylTilting hne hzero 0 (by omega)).of_iso
      (ObjectProperty.isoMk _ (rankOneWeylZeroIso ζ)), rfl⟩
  | succ n ih =>
    obtain ⟨P, hP, e⟩ := ih
    refine ⟨weylTilting hne 1 h1 ⊗ P, hP.tensor_one hzero h1, ?_⟩
    show rankOneWeyl ζ 1 ⊗ P.obj = rankOneWeyl ζ 1 ⊗ tensorPow (rankOneWeyl ζ 1) n
    rw [e]

/-- Every tilting module splits through the Weyl modules below `ℓ` up to negligible maps. -/
theorem rankOneSplits_all (hzero : qNat ζ ℓ = 0) (h1 : 1 < ℓ) (X : RankOneTilting ζ) :
    RankOneSplits hne X := by
  have hspan : Submodule.span k {rankOneTop ζ 1, rankOneBottom ζ} = ⊤ := by
    refine eq_top_iff.2 ((rankOneBasis ζ 1).span_eq.ge.trans (Submodule.span_mono ?_))
    rintro _ ⟨r, rfl⟩
    rw [rankOneBasis_apply]
    fin_cases r <;> simp
  have h := id_mem_span_throughPowers (V := rankOneWeyl ζ 1)
    (tiltingModules_rankOneWeyl fun m hm => hne m (by omega))
    (by simpa using rankOneTop_mem (ζ := ζ) 1) rankOneBottom_mem (rankOneTop_ne_zero 1) hspan
    X.property
  rw [RankOneSplits, ← CategoryTheory.Functor.map_id]
  suffices ∀ g ∈ Submodule.span k (throughPowers (rankOneWeyl ζ 1) X.obj),
      (NegligibleQuotient.functor (RankOneTilting ζ)).map (ObjectProperty.homMk g : X ⟶ X) ∈
        Submodule.span k {f | ∃ a,
          ∃ u : (NegligibleQuotient.functor (RankOneTilting ζ)).obj X ⟶ weylClass hne a,
          ∃ v : weylClass hne a ⟶ (NegligibleQuotient.functor (RankOneTilting ζ)).obj X,
            u ≫ v = f} from
    this (𝟙 X.obj) h
  intro g hg
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨n, a, b, rfl⟩ := hg
    obtain ⟨P, hP, e⟩ := exists_split_tensorPow_one (hne := hne) hzero h1 n
    convert hP.comp_mem (ObjectProperty.homMk (a ≫ eqToHom e.symm) : X ⟶ P)
      (ObjectProperty.homMk (eqToHom e ≫ b)) using 2
    exact ObjectProperty.hom_ext _ (by simp)
  | zero =>
    rw [show (ObjectProperty.homMk (0 : X.obj ⟶ X.obj) : X ⟶ X) = 0 from rfl,
      Functor.map_zero]
    exact zero_mem _
  | add a b _ _ ha hb =>
    rw [show (ObjectProperty.homMk (a + b) : X ⟶ X) =
      ObjectProperty.homMk a + ObjectProperty.homMk b from rfl, Functor.map_add]
    exact add_mem ha hb
  | smul c a _ ha =>
    rw [show (ObjectProperty.homMk (c • a) : X ⟶ X) = c • ObjectProperty.homMk a from rfl,
      Functor.map_smul]
    exact Submodule.smul_mem _ c ha

end Canon.LusztigSpecialisation

end
