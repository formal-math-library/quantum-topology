import Canon.Published3.HeegaardFloer.ReducedEuler
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.Tactic

/-!
# Tests of the Euler characteristic of the reduced Floer homology

A tower has Euler characteristic zero, and for a module that a power of `U` kills the number is the
ordinary Euler characteristic. A tower together with one more class, which `U` kills, has the Euler
characteristic `1` or `-1`, depending on the degree of the class.
-/

namespace Published3.ReducedEulerSanity

open Polynomial Module

variable {V : Type} [AddCommGroup V] [Module (ZMod 2)[X] V]

/-- A module on which `U` is surjective, such as a tower, has Euler characteristic zero. -/
theorem reducedEuler_of_surjective (h : ∀ v : V, ∃ w : V, (X : (ZMod 2)[X]) • w = v)
    (P : ℤ → AddSubgroup V) (d : ℤ) : reducedEuler P d = 0 := by
  have h1 (N : ℕ) (v : V) : ∃ w : V, (X ^ N : (ZMod 2)[X]) • w = v := by
    induction N generalizing v with
    | zero => exact ⟨v, by simp⟩
    | succ N ih =>
      obtain ⟨w, rfl⟩ := ih v
      obtain ⟨u, rfl⟩ := h w
      exact ⟨u, by rw [pow_succ, mul_smul]⟩
  have : Subsingleton (V ⧸ towerPart (ZMod 2) V) := Submodule.Quotient.subsingleton_iff.2 <|
    eq_top_iff.2 fun v _ => (Submodule.mem_iInf _).2 fun N => h1 N v
  exact finsum_eq_zero_of_forall_eq_zero fun k => by
    rw [Nat.card_of_subsingleton 0, Nat.log_one_right, Nat.cast_zero, mul_zero]

/-- On a module that a power of `U` kills it is the ordinary Euler characteristic. -/
theorem reducedEuler_of_pow_smul_eq_zero {N : ℕ} (h : ∀ v : V, (X ^ N : (ZMod 2)[X]) • v = 0)
    (P : ℤ → AddSubgroup V) (d : ℤ) :
    reducedEuler P d = ∑ᶠ k : ℤ, ((k - d).negOnePow : ℤ) * Nat.log 2 (Nat.card (P k)) := by
  have h1 : towerPart (ZMod 2) V = ⊥ := by
    refine eq_bot_iff.2 fun v hv => ?_
    obtain ⟨w, rfl⟩ := (Submodule.mem_iInf _).1 hv N
    exact h w
  refine finsum_congr fun k => ?_
  rw [Nat.card_congr ((P k).equivMapOfInjective (towerPart (ZMod 2) V).mkQ.toAddMonoidHom ?_).toEquiv]
  exact LinearMap.ker_eq_bot.1 ((Submodule.ker_mkQ _).trans h1)

/-- A finite module in one degree `e` counts with the sign of that degree. -/
theorem reducedEuler_of_eq_top {N : ℕ} (h : ∀ v : V, (X ^ N : (ZMod 2)[X]) • v = 0)
    {P : ℤ → AddSubgroup V} {e : ℤ} (h1 : P e = ⊤) (h2 : ∀ k, k ≠ e → P k = ⊥) (d : ℤ) :
    reducedEuler P d = ((e - d).negOnePow : ℤ) * Nat.log 2 (Nat.card V) := by
  rw [reducedEuler_of_pow_smul_eq_zero h, finsum_eq_single _ e fun k hk => by simp [h2 k hk], h1,
    Nat.card_congr AddSubgroup.topEquiv.toEquiv]

/-- The action of `U` on a tower with the basis `e₀, e₁, …` and one more class: `U` sends `e_{n+1}`
to `e_n` and kills `e₀` and the other class. -/
noncomputable def shift : Module.End (ZMod 2) ((ℕ →₀ ZMod 2) × ZMod 2) :=
  (Finsupp.lcomapDomain Nat.succ Nat.succ_injective).prodMap 0

/-- The parts of the tower with the class in degree `e`; the degree of `e_n` is `2 n`. -/
noncomputable def piece (e k : ℤ) : AddSubgroup (AEval' shift) where
  carrier := {v | (∀ n : ℕ, 2 * (n : ℤ) ≠ k → ((AEval'.of shift).symm v).1 n = 0) ∧
    (k ≠ e → ((AEval'.of shift).symm v).2 = 0)}
  zero_mem' := by simp
  add_mem' hv hw := ⟨fun n hn => by simp [hv.1 n hn, hw.1 n hn], fun hk => by
    simp [hv.2 hk, hw.2 hk]⟩
  neg_mem' hv := ⟨fun n hn => by simp [hv.1 n hn], fun hk => by simp [hv.2 hk]⟩

/-- The tower consists of the elements without the additional class. -/
theorem of_mem_towerPart_iff (v : (ℕ →₀ ZMod 2) × ZMod 2) :
    AEval'.of shift v ∈ towerPart (ZMod 2) (AEval' shift) ↔ v.2 = 0 := by
  constructor
  · intro h
    obtain ⟨w, hw⟩ := (Submodule.mem_iInf _).1 h 1
    obtain ⟨u, rfl⟩ := (AEval'.of shift).surjective w
    rw [LinearMap.lsmul_apply, pow_one, AEval'.X_smul_of, EmbeddingLike.apply_eq_iff_eq] at hw
    rw [← hw]
    rfl
  · intro h
    refine (Submodule.mem_iInf _).2 fun N => ?_
    obtain ⟨u, hu⟩ : ∃ u, (shift ^ N) u = v := by
      induction N generalizing v with
      | zero => exact ⟨v, rfl⟩
      | succ N ih =>
        obtain ⟨u, hu⟩ := ih (v.1.mapDomain Nat.succ, 0) rfl
        refine ⟨u, ?_⟩
        rw [pow_succ', Module.End.mul_apply, hu]
        refine Prod.ext (Finsupp.ext fun n => ?_) h.symm
        exact Finsupp.mapDomain_apply Nat.succ_injective v.1 n
    refine ⟨AEval'.of shift u, ?_⟩
    rw [LinearMap.lsmul_apply, AEval'.X_pow_smul_of]
    exact congrArg _ hu

/-- The dimension of a part of the reduced homology, read through a map whose kernel is the
tower. -/
private theorem card_map_mkQ (f : V →+ ZMod 2) (hf : ∀ v, v ∈ towerPart (ZMod 2) V ↔ f v = 0)
    (P : AddSubgroup V) :
    Nat.card (P.map (towerPart (ZMod 2) V).mkQ.toAddMonoidHom) = Nat.card (P.map f) := by
  let g : V ⧸ (towerPart (ZMod 2) V).toAddSubgroup →+ ZMod 2 :=
    QuotientAddGroup.lift _ f fun v hv => (hf v).1 hv
  have hg : Function.Injective g := by
    refine (injective_iff_map_eq_zero g).2 fun x hx => ?_
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact (QuotientAddGroup.eq_zero_iff v).2 ((hf v).2 hx)
  have h : P.map f = (P.map (QuotientAddGroup.mk' (towerPart (ZMod 2) V).toAddSubgroup)).map g := by
    rw [AddSubgroup.map_map]
    rfl
  rw [h]
  exact Nat.card_congr (AddSubgroup.equivMapOfInjective _ g hg).toEquiv

/-- The coefficient of the additional class. -/
noncomputable def classPart : AEval' shift →+ ZMod 2 :=
  (AddMonoidHom.snd (ℕ →₀ ZMod 2) (ZMod 2)).comp (AEval'.of shift).symm.toAddMonoidHom

/-- The additional class alone counts. -/
theorem reducedEuler_piece (e d : ℤ) : reducedEuler (piece e) d = (e - d).negOnePow := by
  have h0 (v : AEval' shift) : v ∈ towerPart (ZMod 2) (AEval' shift) ↔ classPart v = 0 := by
    obtain ⟨u, rfl⟩ := (AEval'.of shift).surjective v
    exact of_mem_towerPart_iff u
  have h1 (k : ℤ) (hk : k ≠ e) : (piece e k).map classPart = ⊥ := by
    refine eq_bot_iff.2 ?_
    rintro _ ⟨v, hv, rfl⟩
    exact hv.2 hk
  have h2 : (piece e e).map classPart = ⊤ := by
    refine eq_top_iff.2 fun c _ => ⟨AEval'.of shift (0, c), ⟨fun _ _ => rfl, fun h => absurd rfl h⟩,
      rfl⟩
  rw [reducedEuler, finsum_eq_single _ e]
  · have h3 : Nat.log 2 2 = 1 := Nat.log_pow one_lt_two 1
    rw [card_map_mkQ classPart h0, h2]
    simp [h3]
  · intro k hk
    rw [card_map_mkQ classPart h0, h1 k hk]
    simp

end Published3.ReducedEulerSanity
