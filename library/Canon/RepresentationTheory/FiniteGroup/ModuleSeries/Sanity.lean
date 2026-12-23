import Canon.RepresentationTheory.FiniteGroup.ModuleSeries
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

namespace Module.ModuleSeriesSanity

open Module

section General

variable (R M : Type*) [Ring R] [AddCommGroup M] [Module R M]

/-- The trivial representation acts on `R` by the identity for every `g`, and `R` has rank `1`,
for every commutative ring `R` (the zero ring included).
Catalogue: rt-def-trivial-representation. -/
theorem trivial_apply_eq_id_and_finrank (G : Type*) [Group G] (A : Type*) [CommRing A] :
    (∀ g : G, Representation.trivial A G A g = LinearMap.id) ∧ Module.finrank A A = 1 := by
  refine ⟨fun _ => LinearMap.ext fun _ => rfl, ?_⟩
  rcases subsingleton_or_nontrivial A with _ | _
  · exact Module.finrank_subsingleton
  · exact Module.finrank_self A

/-- Webb's form of the step of the radical series: `Radⁿ⁺¹ U` is the radical
`Module.jacobson` of the submodule `Radⁿ U`, mapped into `U`.
Catalogue: rt-def-radical-series-module. -/
theorem radicalSeries_succ_eq_map_jacobson (n : ℕ) :
    radicalSeries R M (n + 1) =
      (jacobson R (radicalSeries R M n)).map (radicalSeries R M n).subtype := by
  have key : ∀ m : Submodule R (radicalSeries R M n),
      IsCoatom m ↔ m.map (radicalSeries R M n).subtype ⋖ radicalSeries R M n := fun m =>
    ((radicalSeries R M n).mapIic.isCoatom_iff m).symm.trans Set.Iic.isCoatom_iff
  show radicalSeries R M n ⊓ sInf {N | N ⋖ radicalSeries R M n} = _
  ext x
  simp only [Submodule.mem_inf, Submodule.mem_sInf, Set.mem_ofPred_eq, Submodule.mem_map,
    jacobson, Submodule.subtype_apply]
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨⟨x, hx⟩, fun m hm => ?_, rfl⟩
    obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.1 (h _ ((key m).1 hm))
    rwa [show (⟨x, hx⟩ : radicalSeries R M n) = y from Subtype.ext hyx.symm]
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y.2, fun N hN => Submodule.mem_comap.1 (hy (N.comap (radicalSeries R M n).subtype)
      ((key _).2 ?_))⟩
    rwa [Submodule.map_comap_subtype, inf_eq_right.2 hN.le]

/-- The first term of the radical series is Mathlib's radical `Module.jacobson`.
Catalogue: rt-def-radical-series-module. -/
theorem radicalSeries_one : radicalSeries R M 1 = jacobson R M := by
  rw [radicalSeries_succ_eq_map_jacobson]
  exact map_jacobson_of_bijective
    ⟨(⊤ : Submodule R M).injective_subtype, fun x => ⟨⟨x, Submodule.mem_top⟩, rfl⟩⟩

/-- A simple module has radical `0`: `Rad¹ S = 0`.
Catalogue: rt-def-radical-series-module. -/
theorem radicalSeries_one_eq_bot_of_isSimpleModule [IsSimpleModule R M] :
    radicalSeries R M 1 = ⊥ := by
  rw [radicalSeries_one]
  exact le_bot_iff.1 (sInf_le isCoatom_bot)

/-- A semisimple module is its own socle.
Catalogue: rt-def-socle-series-module.
Catalogue: rt-def-socle. -/
theorem socle_eq_top_of_isSemisimpleModule [IsSemisimpleModule R M] : socle R M = ⊤ :=
  IsSemisimpleModule.sSup_simples_eq_top R M

/-- A semisimple module is reached by the socle series in one step: `Soc¹ U = U`.
Catalogue: rt-def-socle-series-module. -/
theorem socleSeries_one_eq_top_of_isSemisimpleModule [IsSemisimpleModule R M] :
    socleSeries R M 1 = ⊤ := by
  show (socle R (M ⧸ socleSeries R M 0)).comap (socleSeries R M 0).mkQ = ⊤
  rw [socleSeries_zero, socle_eq_top_of_isSemisimpleModule, Submodule.comap_top]

/-- An injective linear map sends the socle into the socle. -/
theorem socle_map_le {M' : Type*} [AddCommGroup M'] [Module R M'] (f : M →ₗ[R] M')
    (hf : Function.Injective f) : (socle R M).map f ≤ socle R M' := by
  unfold socle
  rw [Submodule.map_le_iff_le_comap]
  refine sSup_le fun N hN => ?_
  rw [← Submodule.map_le_iff_le_comap]
  have : IsSimpleModule R N := hN
  have : IsSimpleModule R (N.map f) :=
    IsSimpleModule.congr (Submodule.equivMapOfInjective f hf N).symm
  exact le_sSup this

/-- A linear equivalence sends the socle onto the socle. -/
theorem socle_map_equiv {M' : Type*} [AddCommGroup M'] [Module R M'] (e : M ≃ₗ[R] M') :
    (socle R M).map (e : M →ₗ[R] M') = socle R M' := by
  refine le_antisymm (socle_map_le R M _ e.injective) ?_
  rw [Submodule.map_equiv_eq_comap_symm, ← Submodule.map_le_iff_le_comap]
  exact socle_map_le R M' _ e.symm.injective

/-- `Soc¹ U = Soc U`: the quotient by `Soc⁰ U = 0` is `U`. -/
theorem socleSeries_one_eq_socle : socleSeries R M 1 = socle R M := by
  show (socle R (M ⧸ socleSeries R M 0)).comap (socleSeries R M 0).mkQ = socle R M
  generalize hN : socleSeries R M 0 = N
  rw [socleSeries_zero] at hN
  subst hN
  rw [← socle_map_equiv R M (Submodule.quotEquivOfEqBot (⊥ : Submodule R M) rfl).symm]
  ext x
  simp only [Submodule.mem_comap, Submodule.mem_map_equiv, LinearEquiv.symm_symm,
    Submodule.mkQ_apply, Submodule.quotEquivOfEqBot_apply_mk]

/-- The zero module has Loewy length `0`.
Catalogue: rt-def-loewy-length-module. -/
theorem loewyLength_eq_zero_of_subsingleton [Subsingleton M] : loewyLength R M = 0 := by
  have h0 : radicalSeries R M 0 = ⊥ :=
    (Submodule.eq_bot_iff _).2 fun x _ => Subsingleton.elim x 0
  refine le_antisymm ?_ zero_le
  calc loewyLength R M ≤ ((0 : ℕ) : ℕ∞) :=
        iInf₂_le (f := fun (n : ℕ) (_ : radicalSeries R M n = ⊥) => (n : ℕ∞)) 0 h0
    _ = 0 := Nat.cast_zero

/-- A simple module has Loewy length `1`.
Catalogue: rt-def-loewy-length-module. -/
theorem loewyLength_eq_one_of_isSimpleModule [IsSimpleModule R M] : loewyLength R M = 1 := by
  refine le_antisymm
    (iInf₂_le 1 (radicalSeries_one_eq_bot_of_isSimpleModule R M)) (le_iInf₂ fun n hn => ?_)
  rcases n with _ | n
  · exact absurd hn (by rw [radicalSeries_zero]; exact IsSimpleOrder.bot_ne_top.symm)
  · exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)

/-- The zero module is uniserial.
Catalogue: rt-def-uniserial-module. -/
theorem isUniserial_of_subsingleton [Subsingleton M] : IsUniserial R M := fun N _ =>
  Or.inr fun x _ => by rw [Subsingleton.elim x 0]; exact N.zero_mem

/-- A simple module is uniserial.
Catalogue: rt-def-uniserial-module. -/
theorem isUniserial_of_isSimpleModule [IsSimpleModule R M] : IsUniserial R M := fun N _ => by
  rcases IsSimpleOrder.eq_bot_or_eq_top N with rfl | rfl
  · exact Or.inl bot_le
  · exact Or.inr le_top

/-- `k × k` over a division ring is not uniserial: the two coordinate axes are incomparable.
Catalogue: rt-def-uniserial-module. -/
theorem not_isUniserial_prod (k : Type*) [DivisionRing k] : ¬ IsUniserial k (k × k) := by
  intro h
  rcases h (LinearMap.ker (LinearMap.fst k k k)) (LinearMap.ker (LinearMap.snd k k k)) with h | h
  · have := h (show ((0 : k), (1 : k)) ∈ LinearMap.ker (LinearMap.fst k k k) by
      simp only [LinearMap.mem_ker, LinearMap.fst_apply])
    simp only [LinearMap.mem_ker, LinearMap.snd_apply, one_ne_zero] at this
  · have := h (show ((1 : k), (0 : k)) ∈ LinearMap.ker (LinearMap.snd k k k) by
      simp only [LinearMap.mem_ker, LinearMap.snd_apply])
    simp only [LinearMap.mem_ker, LinearMap.fst_apply, one_ne_zero] at this

/-- The sign representation of `ℤ/2` (as the multiplicative group `Multiplicative (ZMod 2)`) on
`ℚ`: the generator acts by `-1`. -/
def signRep : Representation ℚ (Multiplicative (ZMod 2)) ℚ where
  toFun g := if Multiplicative.toAdd g = 0 then 1 else -1
  map_one' := by simp only [toAdd_one, ↓reduceIte]
  map_mul' g h := by
    induction g using Multiplicative.rec with | ofAdd a => ?_
    induction h using Multiplicative.rec with | ofAdd b => ?_
    fin_cases a <;> fin_cases b <;> ext <;>
      simp only [Nat.reduceAdd, Fin.zero_eta, Fin.mk_one, Fin.isValue, toAdd_mul, toAdd_eq_zero,
        mul_ite, mul_one, mul_neg] <;> decide

/-- The sign representation of `ℤ/2` on `ℚ` is not the trivial representation: the generator acts
by `-1 ≠ 1`.
Catalogue: rt-def-trivial-representation. -/
theorem signRep_ne_trivial : signRep ≠ Representation.trivial ℚ (Multiplicative (ZMod 2)) ℚ := by
  intro h
  have := LinearMap.congr_fun (DFunLike.congr_fun h (Multiplicative.ofAdd 1)) 1
  simp only [signRep, toAdd_eq_zero, MonoidHom.coe_mk, OneHom.coe_mk, ofAdd_eq_one, one_ne_zero,
    ↓reduceIte, LinearMap.neg_apply, End.one_apply, Representation.isTrivial_def, LinearMap.id_coe,
    id_eq] at this
  norm_num at this

end General

section ZModFour

/-- The ideal `2ℤ/4` of `ℤ/4`. -/
def two4 : Submodule (ZMod 4) (ZMod 4) := Submodule.span (ZMod 4) {2}

/-- The elements of `2ℤ/4` are `0` and `2`. -/
lemma mem_two4 (x : ZMod 4) : x ∈ two4 ↔ x = 0 ∨ x = 2 := by
  rw [two4, Submodule.mem_span_singleton]
  simp only [smul_eq_mul]
  revert x
  decide

/-- Every element of `ℤ/4` is `0`, `1`, `2` or `3`. -/
lemma zmod4_cases : ∀ y : ZMod 4, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by decide

/-- `3` is its own inverse in `ℤ/4`. -/
lemma three_mul_three : (3 : ZMod 4) • (3 : ZMod 4) = 1 := by
  rw [smul_eq_mul]
  decide

/-- Every submodule of `ℤ/4` is `0`, `2ℤ/4` or `ℤ/4`. -/
lemma submodule_cases (P : Submodule (ZMod 4) (ZMod 4)) : P = ⊥ ∨ P = two4 ∨ P = ⊤ := by
  by_cases h1 : (1 : ZMod 4) ∈ P
  · refine Or.inr (Or.inr (Submodule.eq_top_iff'.2 fun x => ?_))
    have := P.smul_mem x h1
    rwa [smul_eq_mul, mul_one] at this
  have h3 : (3 : ZMod 4) ∉ P := fun h => h1 (three_mul_three ▸ P.smul_mem 3 h)
  by_cases h2 : (2 : ZMod 4) ∈ P
  · refine Or.inr (Or.inl (le_antisymm (fun x hx => ?_) ?_))
    · rw [mem_two4]
      rcases zmod4_cases x with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd hx h1
      · exact Or.inr rfl
      · exact absurd hx h3
    · rw [two4, Submodule.span_le, Set.singleton_subset_iff]
      exact h2
  · refine Or.inl ((Submodule.eq_bot_iff _).2 fun x hx => ?_)
    rcases zmod4_cases x with rfl | rfl | rfl | rfl
    · rfl
    · exact absurd hx h1
    · exact absurd hx h2
    · exact absurd hx h3

/-- `2ℤ/4` is not the zero submodule. -/
lemma two4_ne_bot : two4 ≠ ⊥ := fun h => by
  have h2 := (mem_two4 2).2 (Or.inr rfl)
  rw [h, Submodule.mem_bot] at h2
  exact absurd h2 (by decide)

/-- `2ℤ/4` is not all of `ℤ/4`. -/
lemma two4_ne_top : two4 ≠ ⊤ := fun h => by
  have h1 : (1 : ZMod 4) ∈ two4 := h ▸ Submodule.mem_top
  rw [mem_two4] at h1
  exact absurd h1 (by decide)

/-- `2ℤ/4` is a maximal submodule of `ℤ/4`. -/
lemma isCoatom_two4 : IsCoatom two4 :=
  ⟨two4_ne_top, fun P hP => by
    rcases submodule_cases P with rfl | rfl | rfl
    · exact absurd hP not_lt_bot
    · exact absurd hP (lt_irrefl _)
    · rfl⟩

/-- `2ℤ/4` is a minimal nonzero submodule of `ℤ/4`. -/
lemma isAtom_two4 : IsAtom two4 :=
  ⟨two4_ne_bot, fun P hP => by
    rcases submodule_cases P with rfl | rfl | rfl
    · rfl
    · exact absurd hP (lt_irrefl _)
    · exact absurd hP not_top_lt⟩

/-- The radical of `ℤ/4` is `2ℤ/4`, its only maximal submodule. -/
lemma jacobson_zmod4 : jacobson (ZMod 4) (ZMod 4) = two4 := by
  refine le_antisymm (sInf_le isCoatom_two4) (le_sInf fun P (hP : IsCoatom P) => ?_)
  rcases submodule_cases P with rfl | rfl | rfl
  · exact absurd (hP.2 two4 (bot_lt_iff_ne_bot.2 two4_ne_bot)) two4_ne_top
  · exact le_rfl
  · exact absurd rfl hP.1

/-- The radical series of `ℤ/4` is `ℤ/4 ⊃ 2ℤ/4 ⊃ 0`: `Rad¹ = 2ℤ/4` and `Rad² = 0`.
Catalogue: rt-def-radical-series-module. -/
theorem radicalSeries_zmod4 :
    radicalSeries (ZMod 4) (ZMod 4) 1 = two4 ∧ radicalSeries (ZMod 4) (ZMod 4) 2 = ⊥ := by
  have h1 : radicalSeries (ZMod 4) (ZMod 4) 1 = two4 := by
    rw [radicalSeries_one, jacobson_zmod4]
  refine ⟨h1, ?_⟩
  have : IsSimpleModule (ZMod 4) (radicalSeries (ZMod 4) (ZMod 4) 1) :=
    isSimpleModule_iff_isAtom.2 (h1 ▸ isAtom_two4)
  have hj : jacobson (ZMod 4) (radicalSeries (ZMod 4) (ZMod 4) 1) = ⊥ :=
    le_bot_iff.1 (sInf_le isCoatom_bot)
  rw [radicalSeries_succ_eq_map_jacobson, hj, Submodule.map_bot]

/-- `ℤ/4` has Loewy length `2` (a uniserial module with two composition factors).
Catalogue: rt-def-loewy-length-module. -/
theorem loewyLength_zmod4 : loewyLength (ZMod 4) (ZMod 4) = 2 := by
  refine le_antisymm (iInf₂_le 2 radicalSeries_zmod4.2) (le_iInf₂ fun n hn => ?_)
  rcases n with _ | _ | n
  · exact absurd hn (by
      rw [radicalSeries_zero]
      exact fun h => two4_ne_bot (eq_bot_iff.2 (h ▸ le_top)))
  · exact absurd (radicalSeries_zmod4.1.symm.trans hn) two4_ne_bot
  · exact_mod_cast Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n))

/-- The socle of `ℤ/4` is `2ℤ/4`: `ℤ/4` is not semisimple.
Catalogue: rt-def-socle-series-module.
Catalogue: rt-def-socle. -/
theorem socle_zmod4 : socle (ZMod 4) (ZMod 4) = two4 := by
  refine le_antisymm (sSup_le fun P (hP : IsSimpleModule (ZMod 4) P) => ?_)
    (le_sSup (isSimpleModule_iff_isAtom.2 isAtom_two4))
  have hA := isSimpleModule_iff_isAtom.1 hP
  rcases submodule_cases P with rfl | rfl | rfl
  · exact bot_le
  · exact le_rfl
  · exact absurd (hA.2 two4 (lt_top_iff_ne_top.2 two4_ne_top)) two4_ne_bot

/-- The socle series of `ℤ/4` is `0 ⊂ 2ℤ/4 ⊂ ℤ/4`: `Soc² = ℤ/4`, while `Soc¹ ≠ ℤ/4`.
Catalogue: rt-def-socle-series-module. -/
theorem socleSeries_zmod4 :
    socleSeries (ZMod 4) (ZMod 4) 2 = ⊤ ∧ socleSeries (ZMod 4) (ZMod 4) 1 ≠ ⊤ := by
  have h1 : socleSeries (ZMod 4) (ZMod 4) 1 = two4 := by
    rw [socleSeries_one_eq_socle, socle_zmod4]
  refine ⟨?_, h1 ▸ two4_ne_top⟩
  show (socle (ZMod 4) (ZMod 4 ⧸ socleSeries (ZMod 4) (ZMod 4) 1)).comap
    (socleSeries (ZMod 4) (ZMod 4) 1).mkQ = ⊤
  generalize hN : socleSeries (ZMod 4) (ZMod 4) 1 = N
  rw [h1] at hN
  subst hN
  have : IsSimpleModule (ZMod 4) (ZMod 4 ⧸ two4) := isSimpleModule_iff_isCoatom.2 isCoatom_two4
  rw [socle_eq_top_of_isSemisimpleModule, Submodule.comap_top]

/-- `ℤ/4` is uniserial: its submodules form the chain `0 ⊂ 2ℤ/4 ⊂ ℤ/4`.
Catalogue: rt-def-uniserial-module. -/
theorem isUniserial_zmod4 : IsUniserial (ZMod 4) (ZMod 4) := fun N P => by
  rcases submodule_cases N with rfl | rfl | rfl <;>
    rcases submodule_cases P with rfl | rfl | rfl <;>
    first
    | exact Or.inl le_rfl
    | exact Or.inl bot_le
    | exact Or.inr bot_le
    | exact Or.inl le_top
    | exact Or.inr le_top

end ZModFour

section GroupAlgebraC2

local notation "U₂" => MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))
local notation "gU₂" =>
  MonoidAlgebra.of (ZMod 2) (Multiplicative (ZMod 2)) (Multiplicative.ofAdd 1)
local notation "E₂" => Submodule.span U₂ {gU₂ + 1}

/-- The generator of `C₂` squares to `1` in `𝔽₂[C₂]`. -/
lemma gen_mul_gen : gU₂ * gU₂ = 1 := by
  rw [← map_mul, show Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 by decide,
    map_one]

/-- `2 = 0` in `𝔽₂[C₂]`. -/
lemma two_eq_zero_groupAlgebraC2 : (2 : U₂) = 0 := by
  rw [← MonoidAlgebra.coeff_inj, MonoidAlgebra.coeff_ofNat, MonoidAlgebra.coeff_zero,
    show (2 : ZMod 2) = 0 from rfl, Finsupp.single_zero]

/-- The augmentation element `g + 1` squares to `0`. -/
lemma gen_add_one_mul_self : (gU₂ + 1) * (gU₂ + 1) = 0 := by
  have h : (gU₂ + 1) * (gU₂ + 1) = gU₂ * gU₂ + 1 + 2 * gU₂ := by ring
  rw [h, gen_mul_gen, one_add_one_eq_two, two_eq_zero_groupAlgebraC2, zero_mul, add_zero]

/-- The generator fixes the augmentation element: `g (g + 1) = g + 1`. -/
lemma gen_mul_gen_add_one : gU₂ * (gU₂ + 1) = gU₂ + 1 := by
  rw [mul_add, gen_mul_gen, mul_one, add_comm]

/-- Every element of `𝔽₂[C₂]` is `0`, `1`, `g` or `g + 1`. -/
lemma groupAlgebraC2_cases (x : U₂) : x = 0 ∨ x = 1 ∨ x = gU₂ ∨ x = gU₂ + 1 := by
  have hg : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
  have hx : x = MonoidAlgebra.single 1 (x.coeff 1) +
      MonoidAlgebra.single (Multiplicative.ofAdd 1) (x.coeff (Multiplicative.ofAdd 1)) := by
    rw [← MonoidAlgebra.coeff_inj]
    ext m
    induction m using Multiplicative.rec with | ofAdd t => ?_
    rcases (by decide : ∀ t : ZMod 2, Multiplicative.ofAdd t = 1 ∨
      Multiplicative.ofAdd t = Multiplicative.ofAdd 1) t with h | h <;> rw [h]
    · simp [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single, hg]
    · simp [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single]
  rw [hx, MonoidAlgebra.of_apply]
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (x.coeff 1) with h1 | h1 <;>
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (x.coeff (Multiplicative.ofAdd 1))
      with h2 | h2 <;>
    simp only [h1, h2, MonoidAlgebra.single_zero, ← MonoidAlgebra.one_def, add_zero, zero_add,
      add_comm, true_or, or_true]

/-- The coefficients of `0`, `1`, `g` and `g + 1` at `1` and at `g` are `00`, `10`, `01`, `11`,
so these four elements are distinct. -/
lemma groupAlgebraC2_coeff :
    (0 : U₂).coeff 1 = 0 ∧ (0 : U₂).coeff (Multiplicative.ofAdd 1) = 0 ∧
    (1 : U₂).coeff 1 = 1 ∧ (1 : U₂).coeff (Multiplicative.ofAdd 1) = 0 ∧
    (gU₂).coeff 1 = 0 ∧ (gU₂).coeff (Multiplicative.ofAdd 1) = 1 ∧
    (gU₂ + 1).coeff 1 = 1 ∧ (gU₂ + 1).coeff (Multiplicative.ofAdd 1) = 1 := by
  have hg : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
  simp [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single,
    MonoidAlgebra.one_def, hg, hg.symm]

/-- `g + 1 ≠ 0`. -/
lemma gen_add_one_ne_zero : gU₂ + 1 ≠ 0 := fun h => by
  have := congrArg (fun x : U₂ => x.coeff 1) h
  simp only [groupAlgebraC2_coeff] at this
  exact absurd this (by decide)

/-- `1 ≠ 0` and `1 ≠ g + 1`. -/
lemma one_ne_zero_and_ne_gen_add_one : (1 : U₂) ≠ 0 ∧ (1 : U₂) ≠ gU₂ + 1 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := congrArg (fun x : U₂ => x.coeff 1) h
    simp only [groupAlgebraC2_coeff] at this
    exact absurd this (by decide)
  · have := congrArg (fun x : U₂ => x.coeff (Multiplicative.ofAdd 1)) h
    simp only [groupAlgebraC2_coeff] at this
    exact absurd this (by decide)

/-- `g ≠ 0` and `g ≠ g + 1`. -/
lemma gen_ne_zero_and_ne_gen_add_one : gU₂ ≠ 0 ∧ gU₂ ≠ gU₂ + 1 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := congrArg (fun x : U₂ => x.coeff (Multiplicative.ofAdd 1)) h
    simp only [groupAlgebraC2_coeff] at this
    exact absurd this (by decide)
  · have := congrArg (fun x : U₂ => x.coeff 1) h
    simp only [groupAlgebraC2_coeff] at this
    exact absurd this (by decide)

/-- The elements of the augmentation line are `0` and `g + 1`. -/
lemma mem_augLine (x : U₂) : x ∈ E₂ ↔ x = 0 ∨ x = gU₂ + 1 := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    rw [smul_eq_mul]
    rcases groupAlgebraC2_cases a with rfl | rfl | rfl | rfl
    · exact Or.inl (zero_mul _)
    · exact Or.inr (one_mul _)
    · exact Or.inr gen_mul_gen_add_one
    · exact Or.inl gen_add_one_mul_self
  · rintro (rfl | rfl)
    · exact ⟨0, zero_smul _ _⟩
    · exact ⟨1, one_smul _ _⟩

/-- Every submodule of `𝔽₂[C₂]` is `0`, the augmentation line or everything. -/
lemma groupAlgebraC2_submodule_cases (P : Submodule U₂ U₂) : P = ⊥ ∨ P = E₂ ∨ P = ⊤ := by
  by_cases h1 : (1 : U₂) ∈ P
  · refine Or.inr (Or.inr (Submodule.eq_top_iff'.2 fun x => ?_))
    have := P.smul_mem x h1
    rwa [smul_eq_mul, mul_one] at this
  have hg : gU₂ ∉ P := fun h => h1 (by
    have := P.smul_mem gU₂ h
    rwa [smul_eq_mul, gen_mul_gen] at this)
  by_cases he : gU₂ + 1 ∈ P
  · refine Or.inr (Or.inl (le_antisymm (fun x hx => ?_) ?_))
    · rw [mem_augLine]
      rcases groupAlgebraC2_cases x with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd hx h1
      · exact absurd hx hg
      · exact Or.inr rfl
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact he
  · refine Or.inl ((Submodule.eq_bot_iff _).2 fun x hx => ?_)
    rcases groupAlgebraC2_cases x with rfl | rfl | rfl | rfl
    · rfl
    · exact absurd hx h1
    · exact absurd hx hg
    · exact absurd hx he

/-- The augmentation line is not the zero submodule. -/
lemma augLine_ne_bot : E₂ ≠ ⊥ := fun h => by
  have he := (mem_augLine (gU₂ + 1)).2 (Or.inr rfl)
  rw [h, Submodule.mem_bot] at he
  exact gen_add_one_ne_zero he

/-- The augmentation line is not all of `𝔽₂[C₂]`. -/
lemma augLine_ne_top : E₂ ≠ ⊤ := fun h => by
  have h1 : (1 : U₂) ∈ E₂ := h ▸ Submodule.mem_top
  rw [mem_augLine] at h1
  rcases h1 with h1 | h1
  · exact one_ne_zero_and_ne_gen_add_one.1 h1
  · exact one_ne_zero_and_ne_gen_add_one.2 h1

/-- The augmentation line is a maximal submodule of `𝔽₂[C₂]`. -/
lemma isCoatom_augLine : IsCoatom E₂ :=
  ⟨augLine_ne_top, fun P hP => by
    rcases groupAlgebraC2_submodule_cases P with rfl | rfl | rfl
    · exact absurd hP not_lt_bot
    · exact absurd hP (lt_irrefl _)
    · rfl⟩

/-- The augmentation line is a minimal nonzero submodule of `𝔽₂[C₂]`. -/
lemma isAtom_augLine : IsAtom E₂ :=
  ⟨augLine_ne_bot, fun P hP => by
    rcases groupAlgebraC2_submodule_cases P with rfl | rfl | rfl
    · rfl
    · exact absurd hP (lt_irrefl _)
    · exact absurd hP not_top_lt⟩

/-- The radical of `𝔽₂[C₂]` is the augmentation line, its only maximal submodule. -/
lemma jacobson_groupAlgebraC2 : jacobson U₂ U₂ = E₂ := by
  refine le_antisymm (sInf_le isCoatom_augLine) (le_sInf fun P (hP : IsCoatom P) => ?_)
  rcases groupAlgebraC2_submodule_cases P with rfl | rfl | rfl
  · exact absurd (hP.2 _ (bot_lt_iff_ne_bot.2 augLine_ne_bot)) augLine_ne_top
  · exact le_rfl
  · exact absurd rfl hP.1

/-- The radical series of `𝔽₂[C₂]`: `Rad¹` is the augmentation line and `Rad² = 0`. -/
lemma radicalSeries_groupAlgebraC2 :
    radicalSeries U₂ U₂ 1 = E₂ ∧ radicalSeries U₂ U₂ 2 = ⊥ := by
  have h1 : radicalSeries U₂ U₂ 1 = E₂ := by
    rw [radicalSeries_one, jacobson_groupAlgebraC2]
  refine ⟨h1, ?_⟩
  have : IsSimpleModule U₂ (radicalSeries U₂ U₂ 1) :=
    isSimpleModule_iff_isAtom.2 (h1 ▸ isAtom_augLine)
  have hj : jacobson U₂ (radicalSeries U₂ U₂ 1) = ⊥ :=
    le_bot_iff.1 (sInf_le isCoatom_bot)
  rw [radicalSeries_succ_eq_map_jacobson, hj, Submodule.map_bot]

/-- `U₂ = 𝔽₂[C₂]` (`G` cyclic of order `2`, `k = 𝔽₂`; Webb) is uniserial: its
submodules form the chain `0 ⊂ Rad U₂ ⊂ U₂`.
Catalogue: rt-def-uniserial-module. -/
theorem isUniserial_U2 :
    Module.IsUniserial (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2)))
      (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))) := fun N P => by
  rcases groupAlgebraC2_submodule_cases N with rfl | rfl | rfl <;>
    rcases groupAlgebraC2_submodule_cases P with rfl | rfl | rfl <;>
    first
    | exact Or.inl le_rfl
    | exact Or.inl bot_le
    | exact Or.inr bot_le
    | exact Or.inl le_top
    | exact Or.inr le_top

/-- The socle of `U₂ = 𝔽₂[C₂]` is the augmentation line spanned by `g + 1`: `U₂` is not
semisimple.
Catalogue: rt-def-socle. -/
theorem socle_U2_eq_span :
    Module.socle (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2)))
        (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2)))
      = Submodule.span (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2)))
        {MonoidAlgebra.of (ZMod 2) (Multiplicative (ZMod 2)) (Multiplicative.ofAdd 1) + 1} := by
  refine le_antisymm (sSup_le fun P (hP : IsSimpleModule U₂ P) => ?_)
    (le_sSup (isSimpleModule_iff_isAtom.2 isAtom_augLine))
  have hA := isSimpleModule_iff_isAtom.1 hP
  rcases groupAlgebraC2_submodule_cases P with rfl | rfl | rfl
  · exact bot_le
  · exact le_rfl
  · exact absurd (hA.2 _ (lt_top_iff_ne_top.2 augLine_ne_top)) augLine_ne_bot

/-- The socle of `U₂ = 𝔽₂[C₂]` is its radical `Rad¹ U₂`.
Catalogue: rt-def-socle. -/
theorem socle_U2_eq_radicalSeries_one :
    Module.socle (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2)))
        (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2)))
      = Module.radicalSeries (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2)))
        (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))) 1 := by
  rw [socle_U2_eq_span, radicalSeries_groupAlgebraC2.1]

/-- The socle series of `U₂ = 𝔽₂[C₂]` reaches `U₂` in two steps: `Soc² U₂ = U₂`.
Catalogue: rt-def-socle-series-module. -/
theorem socleSeries_U2_two :
    Module.socleSeries (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2)))
      (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))) 2 = ⊤ := by
  have h1 : socleSeries U₂ U₂ 1 = E₂ := by
    rw [socleSeries_one_eq_socle, socle_U2_eq_span]
  show (socle U₂ (U₂ ⧸ socleSeries U₂ U₂ 1)).comap (socleSeries U₂ U₂ 1).mkQ = ⊤
  generalize hN : socleSeries U₂ U₂ 1 = N
  rw [h1] at hN
  subst hN
  have : IsSimpleModule U₂ (U₂ ⧸ E₂) := isSimpleModule_iff_isCoatom.2 isCoatom_augLine
  rw [socle_eq_top_of_isSemisimpleModule, Submodule.comap_top]

/-- `U₂ = 𝔽₂[C₂]` has Loewy length `2`: `Rad² U₂ = 0` while `Rad¹ U₂ ≠ 0`.
Catalogue: rt-def-loewy-length-module. -/
theorem loewyLength_U2 :
    Module.loewyLength (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2)))
      (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))) = 2 := by
  refine le_antisymm (iInf₂_le 2 radicalSeries_groupAlgebraC2.2) (le_iInf₂ fun n hn => ?_)
  rcases n with _ | _ | n
  · exact absurd hn (by
      rw [radicalSeries_zero]
      exact fun h => augLine_ne_bot (eq_bot_iff.2 (h ▸ le_top)))
  · exact absurd (radicalSeries_groupAlgebraC2.1.symm.trans hn) augLine_ne_bot
  · exact_mod_cast Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n))

end GroupAlgebraC2

section Integers

/-- The radical of `ℤ` is `0`: a nonzero `x` lies outside the maximal ideal `pℤ` for a prime
`p > |x|`. -/
lemma jacobson_int : jacobson ℤ ℤ = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  by_contra hx0
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (x.natAbs + 1)
  have hmax : Ideal.IsMaximal (Ideal.span {(p : ℤ)}) :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 hpp).irreducible
  have hmem : x ∈ Ideal.span {(p : ℤ)} := Submodule.mem_sInf.1 hx _ (Ideal.isMaximal_def.1 hmax)
  rw [Ideal.mem_span_singleton, Int.natCast_dvd] at hmem
  have := Nat.le_of_dvd (Int.natAbs_pos.2 hx0) hmem
  omega

/-- `ℚ` has no maximal `ℤ`-submodule: if `x ∉ N` and `N` is maximal, then `(1 - 2k) x ∈ N` for
some `k`, and writing `x / (1 - 2k)` modulo `N` puts `x` in `N`. -/
lemma not_isCoatom_rat (N : Submodule ℤ ℚ) : ¬ IsCoatom N := by
  intro hN
  obtain ⟨x, hx⟩ : ∃ x, x ∉ N := by
    by_contra h
    exact hN.1 (Submodule.eq_top_iff'.2 fun y => not_not.1 fun hy => h ⟨y, hy⟩)
  have hsup : N ⊔ Submodule.span ℤ {x} = ⊤ :=
    hN.2 _ (lt_of_le_of_ne le_sup_left fun h =>
      hx (h ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)))
  have decomp : ∀ y : ℚ, ∃ n ∈ N, ∃ k : ℤ, n + (k : ℚ) * x = y := fun y => by
    have hy : y ∈ N ⊔ Submodule.span ℤ {x} := hsup ▸ Submodule.mem_top
    obtain ⟨n, hn, z, hz, rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.1 hz
    exact ⟨n, hn, k, by rw [zsmul_eq_mul]⟩
  obtain ⟨n, hn, k, hk⟩ := decomp (x / 2)
  have ha : ((1 - 2 * k : ℤ) : ℚ) * x ∈ N := by
    have : ((1 - 2 * k : ℤ) : ℚ) * x = (2 : ℤ) • n := by
      rw [zsmul_eq_mul]
      push_cast
      linear_combination (-2 : ℚ) * hk
    rw [this]
    exact N.smul_mem _ hn
  have ha0 : ((1 - 2 * k : ℤ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : (1 - 2 * k : ℤ) ≠ 0)
  obtain ⟨n', hn', k', hk'⟩ := decomp (x / ((1 - 2 * k : ℤ) : ℚ))
  apply hx
  have : x = (1 - 2 * k : ℤ) • n' + k' • (((1 - 2 * k : ℤ) : ℚ) * x) := by
    rw [zsmul_eq_mul, zsmul_eq_mul]
    field_simp at hk'
    linear_combination -hk'
  rw [this]
  exact N.add_mem (N.smul_mem _ hn') (N.smul_mem _ ha)

/-- The radical series of `ℚ` over `ℤ` is constant at `ℚ`. -/
lemma radicalSeries_int_rat (n : ℕ) : radicalSeries ℤ ℚ n = ⊤ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show radicalSeries ℤ ℚ n ⊓ sInf {N | N ⋖ radicalSeries ℤ ℚ n} = ⊤
    rw [ih, top_inf_eq, sInf_eq_top]
    intro N hN
    exact absurd (covBy_top_iff.1 hN) (not_isCoatom_rat N)

/-- `ℤ` over itself has Loewy length `1`: its radical is `0`.
Catalogue: rt-def-loewy-length-module. -/
theorem loewyLength_int_int : Module.loewyLength ℤ ℤ = 1 := by
  have h1 : radicalSeries ℤ ℤ 1 = ⊥ := by rw [radicalSeries_one, jacobson_int]
  refine le_antisymm (iInf₂_le 1 h1) (le_iInf₂ fun n hn => ?_)
  rcases n with _ | n
  · exact absurd hn (by rw [radicalSeries_zero]; exact top_ne_bot)
  · exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)

/-- `ℚ` over `ℤ` has Loewy length `⊤`: it has no maximal submodule, so its radical series never
reaches `0`.
Catalogue: rt-def-loewy-length-module. -/
theorem loewyLength_int_rat : Module.loewyLength ℤ ℚ = ⊤ := by
  refine le_antisymm le_top (le_iInf₂ fun n hn => ?_)
  rw [radicalSeries_int_rat] at hn
  exact absurd hn top_ne_bot

end Integers

end Module.ModuleSeriesSanity
