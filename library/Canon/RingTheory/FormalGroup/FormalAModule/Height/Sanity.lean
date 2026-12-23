import Canon.RingTheory.FormalGroup.FormalAModule.Height
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.ENat.Lattice
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.PowerSeries.Inverse

noncomputable section

open CategoryTheory IsLocalRing

namespace FormalAModule.HeightSanity

section AHeight

variable {A B : Type*} [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B] [Algebra A B]

/-- Characterisation: if `[π]_M(X) ≡ X^{q^n}` modulo `𝔪_B` then `M` has `A`-height `n` (e.g. the
Lubin–Tate module, `[π](X) = πX + X^q`, has `A`-height `1`). -/
theorem aHeight_eq_of_map_residue_eq [Finite (ResidueField A)] (M : FormalAModule A B) (π : A)
    (n : ℕ)
    (h : PowerSeries.map (residue B) (M.smul π) =
      PowerSeries.X ^ (Nat.card (ResidueField A) ^ n)) : M.aHeight π = n := by
  have hq : 1 < Nat.card (ResidueField A) := Finite.one_lt_card
  unfold aHeight
  rw [h, PowerSeries.order_X_pow]
  refine le_antisymm (iSup₂_le fun k hk ↦ ?_) (le_iSup₂_of_le n le_rfl le_rfl)
  have hk' : Nat.card (ResidueField A) ^ k ≤ Nat.card (ResidueField A) ^ n := by exact_mod_cast hk
  exact_mod_cast (pow_le_pow_iff_right₀ hq).1 hk'

/-- Degenerate case: the additive formal `A`-module (`[π](X) = πX ≡ 0 mod 𝔪_B`) has `A`-height
`∞`. -/
theorem aHeight_additive (π : A) (hπ : algebraMap A B π ∈ maximalIdeal B) :
    (additive A B).aHeight π = ⊤ := by
  have h0 : PowerSeries.map (residue B) ((additive A B).smul π) = 0 := by
    ext n
    change PowerSeries.coeff n (PowerSeries.map (residue B) (algebraMap A B π • PowerSeries.X)) = _
    rw [PowerSeries.coeff_map, PowerSeries.coeff_smul, smul_eq_mul, map_mul,
      (residue_eq_zero_iff _).2 hπ, zero_mul, map_zero]
  unfold aHeight
  rw [h0, PowerSeries.order_zero]
  simpa only [le_top, iSup_pos] using ENat.iSup_natCast

omit [IsLocalRing A] in
/-- Reducing `β ∘ [π]_N = [π]_M ∘ β` modulo `𝔪_B` and composing with `α` (`β ∘ α = X`): the
order of `[π]_N` modulo `𝔪_B` is at most that of `[π]_M`. -/
theorem order_map_smul_le (M N : FormalAModule A B) (β : N.Hom M) (α : PowerSeries B)
    (hα : α.constantCoeff = 0) (hβα : β.toPowerSeries.subst α = PowerSeries.X) (π : A) :
    (PowerSeries.map (residue B) (N.smul π)).order ≤
      (PowerSeries.map (residue B) (M.smul π)).order := by
  have h0 (f : PowerSeries B) (hf : f.constantCoeff = 0) :
      (PowerSeries.map (residue B) f).constantCoeff = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hf, map_zero]
  have hs {f : PowerSeries (ResidueField B)} (hf : f.constantCoeff = 0) :
      PowerSeries.HasSubst f := PowerSeries.HasSubst.of_constantCoeff_zero' hf
  have hb := h0 _ β.constantCoeff_eq_zero
  have ha := h0 _ hα
  have k1 : (PowerSeries.map (residue B) β.toPowerSeries).subst
      (PowerSeries.map (residue B) (N.smul π)) = (PowerSeries.map (residue B) (M.smul π)).subst
        (PowerSeries.map (residue B) β.toPowerSeries) := by
    have e1 := PowerSeries.map_subst (h := residue B) (PowerSeries.HasSubst.of_constantCoeff_zero'
      (N.constantCoeff_smul π)) β.toPowerSeries
    have e2 := PowerSeries.map_subst (h := residue B) (PowerSeries.HasSubst.of_constantCoeff_zero'
      β.constantCoeff_eq_zero) (M.smul π)
    have hm (f : PowerSeries B) : MvPowerSeries.map (residue B) f =
        PowerSeries.map (residue B) f := rfl
    rw [β.map_smul, hm, hm] at e1
    rw [hm, hm] at e2
    rw [← e1, e2]
  have k2 : (PowerSeries.map (residue B) β.toPowerSeries).subst
      (PowerSeries.map (residue B) α) = PowerSeries.X := by
    have e := PowerSeries.map_subst (h := residue B)
      (PowerSeries.HasSubst.of_constantCoeff_zero' hα) β.toPowerSeries
    have hm (f : PowerSeries B) : MvPowerSeries.map (residue B) f =
        PowerSeries.map (residue B) f := rfl
    rw [hβα, hm, hm, PowerSeries.map_X] at e
    exact e.symm
  calc (PowerSeries.map (residue B) (N.smul π)).order
      ≤ PowerSeries.order ((PowerSeries.map (residue B) β.toPowerSeries).subst
          (PowerSeries.map (residue B) (N.smul π))) :=
        PowerSeries.le_order_subst_right' (h0 _ (N.constantCoeff_smul π)) hb
    _ = PowerSeries.order ((PowerSeries.map (residue B) (M.smul π)).subst
          (PowerSeries.map (residue B) β.toPowerSeries)) := by rw [k1]
    _ ≤ PowerSeries.order (PowerSeries.subst (PowerSeries.map (residue B) α)
          ((PowerSeries.map (residue B) (M.smul π)).subst
            (PowerSeries.map (residue B) β.toPowerSeries))) := PowerSeries.le_order_subst_left' ha
    _ = (PowerSeries.map (residue B) (M.smul π)).order := by
        rw [PowerSeries.subst_comp_subst_apply (hs hb) (hs ha), k2, PowerSeries.X_subst]

/-- Isomorphic formal `A`-modules have the same `A`-height (an isomorphism is a pair of
mutually inverse formal `A`-module homomorphisms). -/
theorem aHeight_eq_of_iso (M N : FormalAModule A B) (α : M.Hom N) (β : N.Hom M)
    (hαβ : β.toPowerSeries.subst α.toPowerSeries = PowerSeries.X)
    (hβα : α.toPowerSeries.subst β.toPowerSeries = PowerSeries.X) (π : A) :
    M.aHeight π = N.aHeight π := by
  unfold aHeight
  rw [le_antisymm (order_map_smul_le N M α β.toPowerSeries β.constantCoeff_eq_zero hβα π)
    (order_map_smul_le M N β α.toPowerSeries α.constantCoeff_eq_zero hαβ π)]

end AHeight

section FunctionalEquation

variable {A B L : Type*} [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B] [Algebra A B]
  [Field L] [Algebra B L] (M : FormalAModule A B) (σ : L →+* L) (πL : B)

/-- Degenerate case: a module with an integral `A`-logarithm (e.g. `𝔾_a`, `f(X) = X`) is a
functional-equation module, with all `vᵢ = 0`. -/
theorem isFunctionalEquation_of_integral
    (hA : ∀ a, σ (algebraMap B L (algebraMap A B a)) = algebraMap B L (algebraMap A B a))
    (hσ : ∀ b, ∃ c, σ (algebraMap B L b) = algebraMap B L c ∧
      c - b ^ Nat.card (ResidueField A) ∈ maximalIdeal B)
    (f : PowerSeries L) (hf : M.IsALogarithm f)
    (hint : ∀ n, PowerSeries.coeff n f ∈ (algebraMap B L).range) :
    M.IsFunctionalEquation L σ πL :=
  ⟨hA, hσ, f, 0, hf, fun n ↦ by simpa using hint n⟩

/-- Characterisation (Lubin–Tate type, `v₁ = 1`): if `f(X) - π_L⁻¹ σ_* f(X^q) ∈ B[[X]]` then `M`
is a functional-equation module; the coefficient is `π_L⁻¹`, the twist `σ` and the power `q`. -/
theorem isFunctionalEquation_of_first
    (hA : ∀ a, σ (algebraMap B L (algebraMap A B a)) = algebraMap B L (algebraMap A B a))
    (hσ : ∀ b, ∃ c, σ (algebraMap B L b) = algebraMap B L c ∧
      c - b ^ Nat.card (ResidueField A) ∈ maximalIdeal B)
    (f : PowerSeries L) (hf : M.IsALogarithm f)
    (h1 : ∀ n, PowerSeries.coeff n f - (if Nat.card (ResidueField A) ∣ n then
      (algebraMap B L πL)⁻¹ * σ (PowerSeries.coeff (n / Nat.card (ResidueField A)) f) else 0) ∈
        (algebraMap B L).range) :
    M.IsFunctionalEquation L σ πL := by
  refine ⟨hA, hσ, f, fun i ↦ if i = 1 then 1 else 0, hf, fun n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Finset.range_zero, Finset.sum_empty, sub_zero,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hf.1.1]
    exact ⟨0, map_zero _⟩
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 hn) fun i _ hi ↦ ?_]
  · have h0 : Nat.succPNat 0 = 1 := rfl
    simpa [h0] using h1 n
  · have hi1 : i.succPNat ≠ 1 := fun h ↦ hi (by simpa using congrArg PNat.val h)
    simp [hi1]

/-- Non-instance: for `σ` moving an element of `A` (not a lift of Frobenius over `K`), no module
is a functional-equation module. -/
theorem not_isFunctionalEquation_of_moves (a : A)
    (ha : σ (algebraMap B L (algebraMap A B a)) ≠ algebraMap B L (algebraMap A B a)) :
    ¬ M.IsFunctionalEquation L σ πL := fun h ↦ ha (h.1 a)

end FunctionalEquation

section Standard

variable {A : Type*} [CommRing A] [IsDomain A] [IsLocalRing A] (K : Type*) [Field K] [Algebra A K]
  [IsFractionRing A K]

/-- `f_h^A(X) = Σ_k π^{-k} X^{q^{hk}}`: the coefficient of `X^{(q^h)^k}` is `π^{-k}`. -/
theorem standardLog_coeff_pow [Finite (ResidueField A)] (π : A) (h : ℕ+) (k : ℕ) :
    PowerSeries.coeff ((Nat.card (ResidueField A) ^ (h : ℕ)) ^ k) (standardLog A K π h) =
      (algebraMap A K π)⁻¹ ^ k := by
  have hq : 1 < Nat.card (ResidueField A) ^ (h : ℕ) :=
    Nat.one_lt_pow h.ne_zero Finite.one_lt_card
  rw [standardLog, FormalGroup.lubinTateLog, PowerSeries.coeff_mk, Nat.log_pow hq, if_pos rfl]

/-- For `h = 2` the logarithm has no `X^q` term (it is `X + π⁻¹X^{q²} + ⋯`, not the
height-one `X + π⁻¹X^q + ⋯`). -/
theorem standardLog_two_coeff_card [Finite (ResidueField A)] (π : A) :
    PowerSeries.coeff (Nat.card (ResidueField A)) (standardLog A K π 2) = 0 := by
  have hq : 1 < Nat.card (ResidueField A) := Finite.one_lt_card
  have hlt : Nat.card (ResidueField A) < Nat.card (ResidueField A) ^ ((2 : ℕ+) : ℕ) := by
    rw [show ((2 : ℕ+) : ℕ) = 2 from rfl, pow_two]
    nlinarith
  rw [standardLog, FormalGroup.lubinTateLog, PowerSeries.coeff_mk, Nat.log_of_lt hlt,
    if_neg (by rw [pow_zero]; omega)]

/-- Characterisation: `F_h^A` has `A`-logarithm `f_h^A` as soon as some formal `A`-module over `A`
does (the existence is the functional-equation lemma, a statement). -/
theorem standard_isALogarithm (π : A) (h : ℕ+)
    (hex : ∃ M : FormalAModule A A, M.IsALogarithm (standardLog A K π h)) :
    (standard A K π h).IsALogarithm (standardLog A K π h) :=
  Classical.epsilon_spec hex

/-- At `π = 0` (`0⁻¹ = 0`) the logarithm `f_h^A` is `X`. -/
theorem standardLog_zero (h : ℕ+) : standardLog A K 0 h = PowerSeries.X := by
  ext n
  rw [standardLog, FormalGroup.lubinTateLog, PowerSeries.coeff_mk, map_zero, inv_zero,
    PowerSeries.coeff_X]
  by_cases hk : Nat.log (Nat.card (ResidueField A) ^ (h : ℕ)) n = 0
  · rw [hk, pow_zero, pow_zero]
    by_cases hn : n = 1 <;> simp [hn, eq_comm]
  · have hn : n ≠ 1 := by
      rintro rfl
      exact hk (Nat.log_one_right _)
    rw [zero_pow hk, if_neg hn, ite_self]

omit [IsDomain A] [IsLocalRing A] in
/-- A formal `A`-module over `A` with `A`-logarithm `X` over `K` is the additive one: `A → K`
is injective, so the law is `X + Y` and `[a](X) = aX`. -/
theorem eq_additive_of_isALogarithm_X (M : FormalAModule A A)
    (hM : M.IsALogarithm (PowerSeries.X : PowerSeries K)) : M = additive A A := by
  have hinj := IsFractionRing.injective A K
  have hlaw : M.law = (additive A A).law := by
    have hF : ∀ F G : FormalGroup.FGL A, F.toFormalGroup = G.toFormalGroup → F = G := by
      rintro ⟨F, _⟩ ⟨G, _⟩ rfl
      rfl
    refine hF _ _ (FormalGroup.ext ?_)
    have h := hM.1.2.2
    rw [PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero
        (FormalGroup.zero_constantCoeff _)), PowerSeries.subst_X (PowerSeries.HasSubst.X 0),
      PowerSeries.subst_X (PowerSeries.HasSubst.X 1)] at h
    change MvPowerSeries.map (algebraMap A K) M.law.toFormalGroup.toPowerSeries = _ at h
    change M.law.toFormalGroup.toPowerSeries = (FormalGroup.𝔾ₐ (R := A)).toPowerSeries
    rw [FormalGroup.𝔾ₐ_toPowerSeries]
    ext d
    apply hinj
    have hd := congrArg (MvPowerSeries.coeff d) h
    rwa [MvPowerSeries.coeff_map, ← MvPowerSeries.map_X (algebraMap A K) 0,
      ← MvPowerSeries.map_X (algebraMap A K) 1, ← map_add, MvPowerSeries.coeff_map] at hd
  have hsmul : M.smul = (additive A A).smul := by
    funext a
    have h := hM.2 a
    rw [PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero' (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, M.constantCoeff_smul, map_zero]))] at h
    change M.smul a = algebraMap A A a • PowerSeries.X
    ext n
    apply hinj
    have hn := congrArg (PowerSeries.coeff n) h
    rwa [PowerSeries.coeff_map, ← PowerSeries.map_C, ← PowerSeries.map_X (algebraMap A K),
      ← map_mul, PowerSeries.coeff_map, ← PowerSeries.smul_eq_C_mul] at hn
  obtain ⟨law, smul, _, _, _, _, _, _⟩ := M
  change law = _ at hlaw
  change smul = _ at hsmul
  subst hlaw hsmul
  rfl

/-- Degenerate case decided by `0⁻¹ = 0`: `F_h^A` at `π = 0` is the additive module `𝔾_a`. -/
theorem standard_zero (h : ℕ+) : standard A K 0 h = additive A A := by
  have hadd : (additive A A).IsALogarithm (standardLog A K 0 h) := by
    rw [standardLog_zero]
    refine ⟨⟨PowerSeries.constantCoeff_X, PowerSeries.coeff_one_X, ?_⟩, fun a ↦ ?_⟩
    · rw [PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero
          (FormalGroup.zero_constantCoeff _)), PowerSeries.subst_X (PowerSeries.HasSubst.X 0),
        PowerSeries.subst_X (PowerSeries.HasSubst.X 1)]
      change MvPowerSeries.map (algebraMap A K) (FormalGroup.𝔾ₐ (R := A)).toPowerSeries = _
      rw [FormalGroup.𝔾ₐ_toPowerSeries, map_add, MvPowerSeries.map_X, MvPowerSeries.map_X]
    · change ((PowerSeries.X : PowerSeries K)).subst
        (PowerSeries.map (algebraMap A K) (algebraMap A A a • PowerSeries.X)) = _
      rw [PowerSeries.smul_eq_C_mul, map_mul, PowerSeries.map_C, PowerSeries.map_X,
        PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero' (by simp))]
  have hs := standard_isALogarithm K 0 h ⟨_, hadd⟩
  rw [standardLog_zero] at hs
  exact eq_additive_of_isALogarithm_X K _ hs

/-- `F̄_h^A` is the reduction of `F_h^A` modulo `𝔪_A`, coefficientwise on every `[a]` and on the
law. -/
theorem standardReduction_smul_law (π : A) (h : ℕ+) (a : A) :
    (standardReduction A K π h).smul a =
        PowerSeries.map (residue A) ((standard A K π h).smul a) ∧
      (standardReduction A K π h).law =
        (FormalGroup.FGL.baseChange (residue A)).obj (standard A K π h).law :=
  ⟨rfl, rfl⟩

/-- Degenerate case: `F̄_h^A` at `π = 0` is the additive module over `k = A/𝔪_A`. -/
theorem standardReduction_zero (h : ℕ+) :
    standardReduction A K 0 h = additive A (ResidueField A) := by
  rw [standardReduction, standard_zero]
  have hF : ∀ F G : FormalGroup.FGL (ResidueField A), F.toFormalGroup = G.toFormalGroup →
      F = G := by
    rintro ⟨F, _⟩ ⟨G, _⟩ rfl
    rfl
  have hlaw : ((additive A A).map (Algebra.ofId A (ResidueField A))).law =
      (additive A (ResidueField A)).law := by
    refine hF _ _ (FormalGroup.ext ?_)
    change MvPowerSeries.map _ (FormalGroup.𝔾ₐ (R := A)).toPowerSeries =
      (FormalGroup.𝔾ₐ (R := ResidueField A)).toPowerSeries
    rw [FormalGroup.𝔾ₐ_toPowerSeries, FormalGroup.𝔾ₐ_toPowerSeries, map_add, MvPowerSeries.map_X,
      MvPowerSeries.map_X]
  have hsmul : ((additive A A).map (Algebra.ofId A (ResidueField A))).smul =
      (additive A (ResidueField A)).smul := by
    funext a
    change PowerSeries.map _ (algebraMap A A a • PowerSeries.X) =
      algebraMap A (ResidueField A) a • PowerSeries.X
    rw [PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul, map_mul, PowerSeries.map_C,
      PowerSeries.map_X]
    rfl
  generalize (additive A A).map (Algebra.ofId A (ResidueField A)) = M at hlaw hsmul
  obtain ⟨law, smul, _, _, _, _, _, _⟩ := M
  change law = _ at hlaw
  change smul = _ at hsmul
  subst hlaw hsmul
  rfl

end Standard

section CharPoly

variable {A : Type*} [CommRing A] {k' : Type*} [Field k'] [Finite k'] [Algebra A k']
  {G : FormalAModule A k'} {kc : Type*} [Field kc] [IsAlgClosed kc] [Algebra k' kc] {Af : Type*}
  [CommRing Af] [IsDomain Af] [Algebra A Af] [Module.Finite A Af] [Algebra.FormallyUnramified A Af]
  {j : Af →+* k'}

omit [Finite k'] in
/-- Non-instance: `Ψ_G^A` is never the constant `1` (`1(φ) = id ≠ 0`): it has degree `e ≥ 1`. -/
theorem CharAPolynomial.one_le_natDegree (D : G.CharAPolynomial kc Af j) :
    1 ≤ D.poly.natDegree := by
  by_contra hd
  have h1 : D.poly = 1 := Polynomial.eq_one_of_monic_natDegree_zero D.monic (by omega)
  have hι : D.ι 1 = PowerSeries.X := by
    rw [← map_one (algebraMap A Af), D.ι_algebraMap, G.smul_one, PowerSeries.map_X]
  have h := D.eval_eq_zero
  rw [h1, frobeniusPolyEval] at h
  simp only [Polynomial.natDegree_one, zero_add, List.range_one, List.foldr_cons, List.foldr_nil,
    Polynomial.coeff_one_zero, hι, pow_zero, pow_one, PowerSeries.X_subst] at h
  exact PowerSeries.X_ne_zero ((FormalGroup.Xzero_eq_X _).symm.trans h)

omit [Finite k'] in
/-- Agreement: on `A ⊂ A_f` the action is the formal `A`-module structure, so `J(ι a) = a`. -/
theorem CharAPolynomial.coeff_one_ι_algebraMap (D : G.CharAPolynomial kc Af j) (a : A) :
    PowerSeries.coeff 1 (D.ι (algebraMap A Af a)) = algebraMap k' kc (algebraMap A k' a) := by
  rw [D.ι_algebraMap, PowerSeries.coeff_map, G.coeff_one_smul]

omit [IsDomain Af] [Module.Finite A Af] [Algebra.FormallyUnramified A Af] in
/-- Test, the height-one value `Ψ_G^A(x) = x − π(G)`: over `A_f = A`, if the Frobenius is
`φ = X^{q'} = ι(b)` then `Ψ(x) = x − b`. -/
theorem CharAPolynomial.poly_eq_X_sub_C [IsDomain A] {j : A →+* k'} (D : G.CharAPolynomial kc A j)
    (b : A) (hb : D.ι b = PowerSeries.X ^ Nat.card k') :
    D.poly = Polynomial.X - Polynomial.C b := by
  have hq : 1 < Nat.card k' := Finite.one_lt_card
  have hX : PowerSeries.HasSubst (PowerSeries.X ^ Nat.card k' : PowerSeries kc) :=
    PowerSeries.HasSubst.X_pow (by omega)
  have h0 : D.ι 0 = 0 := by
    have e : D.ι 0 = (D.ι 0).subst (PowerSeries.X ^ Nat.card k' : PowerSeries kc) := by
      rw [← hb, ← D.ι_mul, zero_mul]
    have hle := PowerSeries.le_order_subst _ hX (D.ι 0)
    rw [← e, ← PowerSeries.order_eq_order, ← PowerSeries.order_eq_order,
      PowerSeries.order_X_pow] at hle
    have hpos : 1 ≤ (D.ι 0).order := PowerSeries.one_le_order_iff_constCoeff_eq_zero.2
      (D.constantCoeff_ι 0)
    rw [← PowerSeries.order_eq_top]
    induction h : (D.ι 0).order using ENat.recTopCoe with
    | top => rfl
    | coe n =>
      rw [h] at hle hpos
      have hn : Nat.card k' * n ≤ n := by exact_mod_cast hle
      have hn1 : 1 ≤ n := by exact_mod_cast hpos
      nlinarith
  have hι1 : D.ι 1 = PowerSeries.X := by
    rw [← map_one (algebraMap A A), D.ι_algebraMap, G.smul_one, PowerSeries.map_X]
  have key (c : A) :
      G.frobeniusPolyEval kc D.ι (Polynomial.X + Polynomial.C c) = D.ι (c + b) := by
    rw [frobeniusPolyEval, Polynomial.natDegree_X_add_C, show List.range (1 + 1) = [0, 1] from rfl]
    simp only [List.foldr_cons, List.foldr_nil, Polynomial.coeff_add, Polynomial.coeff_X_zero,
      Polynomial.coeff_X_one, Polynomial.coeff_C, one_ne_zero, if_false,
      if_true, zero_add, add_zero, pow_zero, pow_one, PowerSeries.X_subst, hι1]
    rw [PowerSeries.subst_X hX, FormalGroup.add_zero _ hX, ← hb, D.ι_add]
  have hle := D.natDegree_le (Polynomial.X - Polynomial.C b) (Polynomial.monic_X_sub_C b) (by
    rw [sub_eq_add_neg, ← Polynomial.C_neg, key, neg_add_cancel, h0])
  rw [Polynomial.natDegree_X_sub_C] at hle
  have hd : D.poly.natDegree = 1 := le_antisymm hle (CharAPolynomial.one_le_natDegree D)
  have hp := D.monic.eq_X_add_C hd
  have hev := D.eval_eq_zero
  rw [hp, key, ← h0] at hev
  rw [hp, sub_eq_add_neg, ← Polynomial.C_neg, eq_neg_of_add_eq_zero_left (D.ι_injective hev)]

end CharPoly

section Lift

variable {A : Type*} [CommRing A] {R : Type*} [CommRing R] [IsLocalRing R]
  [IsAdicComplete (maximalIdeal R) R] [Algebra A R] {Φ : FormalAModule A (ResidueField R)}

/-- Every lift is strictly `*`-isomorphic to itself, by `α(X) = X`. -/
theorem Lift.isStrictlyStarIsomorphic_refl (F : Φ.Lift R) : F.IsStrictlyStarIsomorphic F :=
  ⟨⟨𝟙 F.toDef, fun a ↦ by
      change PowerSeries.X.subst (F.smul a) = (F.smul a).subst PowerSeries.X
      rw [PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero'
        (F.constantCoeff_smul a)), PowerSeries.X_subst]⟩,
    PowerSeries.coeff_one_X⟩

/-- Characterisation: a `*`-isomorphism has `α'(0) ≡ 1 mod 𝔪_R` (e.g. `[-1]` on `𝔾_a` is an
automorphism of the lift but not a `*`-isomorphism when `2 ∉ 𝔪_R`). -/
theorem Lift.StarIso.residue_coeff_one {F G : Φ.Lift R} (α : F.StarIso G) :
    residue R (PowerSeries.coeff 1 (FormalGroup.Iso.hom α.iso)) = 1 := by
  have h := congrArg (PowerSeries.coeff 1) α.map_residue
  rwa [PowerSeries.coeff_map, PowerSeries.coeff_one_X] at h

/-- Characterisation: `α` is strict iff `α(X) ≡ X` modulo degree `2`, exactly (not modulo `𝔪_R`). -/
theorem Lift.StarIso.isStrict_iff {F G : Φ.Lift R} (α : F.StarIso G) :
    α.IsStrict ↔ ∀ n < 2, PowerSeries.coeff n (FormalGroup.Iso.hom α.iso) =
      PowerSeries.coeff n (PowerSeries.X : PowerSeries R) := by
  unfold Lift.StarIso.IsStrict
  refine ⟨fun h n hn ↦ ?_, fun h ↦ by simpa using h 1 one_lt_two⟩
  interval_cases n
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, FormalGroup.Iso.constantCoeff_hom α.iso,
      PowerSeries.coeff_zero_X]
  · rw [h, PowerSeries.coeff_one_X]

end Lift

section Family

variable {A : Type*} [CommRing A] {R : Type*} [CommRing R] [IsLocalRing R] [Algebra A R] (h : ℕ+)
  (v : ℕ+ → R) (s : Fin h → maximalIdeal R)

/-- For `i < h`, `Vᵢ ↦ sᵢ`: the first `h - 1` parameters of the family are free. -/
theorem liftFamilySubst_X_of_lt (i : ℕ+) (hi : (i : ℕ) < h) :
    liftFamilySubst A h v s (MvPolynomial.X i) = (s ⟨i - 1, by have := i.pos; omega⟩ : R) := by
  rw [liftFamilySubst, MvPolynomial.aeval_X, if_pos hi, zero_add, dif_pos hi.le]

/-- `V_h ↦ v̄_h + s_h`. -/
theorem liftFamilySubst_X_self :
    liftFamilySubst A h v s (MvPolynomial.X h) =
      v h + (s ⟨h - 1, by have := h.pos; omega⟩ : R) := by
  rw [liftFamilySubst, MvPolynomial.aeval_X, if_neg (lt_irrefl _), dif_pos le_rfl]

/-- For `i > h`, `Vᵢ ↦ v̄ᵢ`: no parameter beyond the `h`-th. -/
theorem liftFamilySubst_X_of_gt (i : ℕ+) (hi : (h : ℕ) < i) :
    liftFamilySubst A h v s (MvPolynomial.X i) = v i := by
  rw [liftFamilySubst, MvPolynomial.aeval_X, if_neg (not_lt.2 hi.le), dif_neg (not_le.2 hi),
    add_zero]

/-- Catalogued conclusion: for `Φ = F_v` (`v₁ = ⋯ = v_{h-1} = 0`) and lifts `v̄ᵢ` of `vᵢ`
(`i ≥ h`), `F_Φ^(s)` reduces to `F_v` modulo `𝔪_R`: it is a lift of `Φ`. -/
theorem liftFamily_reduction [IsLocalRing A] [IsDomain A] [Finite (ResidueField A)] (K : Type*)
    [Field K] [Algebra A K] [IsFractionRing A K] (π : A)
    (w : ℕ+ → ResidueField R) (hw : ∀ i : ℕ+, (i : ℕ) < h → w i = 0)
    (hlift : ∀ i : ℕ+, (h : ℕ) ≤ i → residue R (v i) = w i) :
    (FormalGroup.FGL.baseChange (residue R)).obj (liftFamily A K π h v s).law =
        ((universalATypical A K π).map (MvPolynomial.aeval w)).law ∧
      ∀ a, PowerSeries.map (residue R) ((liftFamily A K π h v s).smul a) =
        ((universalATypical A K π).map (MvPolynomial.aeval w)).smul a := by
  have key : (residue R).comp (liftFamilySubst A h v s : MvPolynomial ℕ+ A →+* R) =
      ((MvPolynomial.aeval w : MvPolynomial ℕ+ A →ₐ[A] ResidueField R) :
        MvPolynomial ℕ+ A →+* ResidueField R) := by
    refine MvPolynomial.ringHom_ext (fun a ↦ ?_) (fun i ↦ ?_)
    · show residue R (MvPolynomial.aeval _ (MvPolynomial.C a)) =
        MvPolynomial.aeval w (MvPolynomial.C a)
      rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C]
      rfl
    · show residue R (MvPolynomial.aeval _ (MvPolynomial.X i)) =
        MvPolynomial.aeval w (MvPolynomial.X i)
      rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      by_cases hi : (i : ℕ) < h
      · rw [if_pos hi, dif_pos hi.le, zero_add, hw i hi]
        exact (residue_eq_zero_iff _).2 (s _).2
      · rw [if_neg hi, map_add, hlift i (not_lt.1 hi)]
        split_ifs
        · rw [(residue_eq_zero_iff _).2 (s _).2, add_zero]
        · rw [map_zero, add_zero]
  refine ⟨?_, fun a ↦ ?_⟩
  · have hF : ∀ F G : FormalGroup.FGL (ResidueField R), F.toFormalGroup = G.toFormalGroup →
        F = G := by
      rintro ⟨F, _⟩ ⟨G, _⟩ rfl
      rfl
    refine hF _ _ (FormalGroup.ext ?_)
    change MvPowerSeries.map _ (MvPowerSeries.map _ _) = MvPowerSeries.map _ _
    rw [← RingHom.comp_apply, ← MvPowerSeries.map_comp, key]
  · change PowerSeries.map _ (PowerSeries.map _ _) = PowerSeries.map _ _
    rw [← RingHom.comp_apply, ← PowerSeries.map_comp, key]

end Family

namespace MulWitness

open FormalGroup (𝔾ₘ 𝔾ₘ_toPowerSeries)

section Multiplicative

variable (R : Type*) [CommRing R]

/-- The unit `1 + X` of `R[[X]]`. -/
def onePlusX : (PowerSeries R)ˣ :=
  IsUnit.unit (PowerSeries.isUnit_iff_constantCoeff (φ := (1 + PowerSeries.X : PowerSeries R)).mpr
    (by rw [map_add, map_one, PowerSeries.constantCoeff_X, add_zero]; exact isUnit_one))

variable {R}

/-- Substitution of `g` as a monoid map (for `Units.map`). -/
abbrev substHom {τ : Type} {g : MvPowerSeries τ R} (hg : PowerSeries.HasSubst g) :
    PowerSeries R →* MvPowerSeries τ R :=
  ((PowerSeries.substAlgHom hg : PowerSeries R →ₐ[R] MvPowerSeries τ R) :
    PowerSeries R →+* MvPowerSeries τ R)

theorem val_onePlusX : (onePlusX R : PowerSeries R) = 1 + PowerSeries.X := rfl

theorem coeff_one_onePlusX_zpow (a : ℤ) :
    PowerSeries.coeff 1 (↑(onePlusX R ^ a) : PowerSeries R) = a := by
  have hc (a : ℤ) : (↑(onePlusX R ^ a) : PowerSeries R).constantCoeff = 1 := by
    have h : Units.map (PowerSeries.constantCoeff (R := R) : PowerSeries R →* R) (onePlusX R) =
        1 := Units.ext (by simp [val_onePlusX])
    have h' := Units.coe_map (PowerSeries.constantCoeff (R := R) : PowerSeries R →* R)
      (onePlusX R ^ a)
    rw [map_zpow, h, one_zpow, Units.val_one] at h'
    exact h'.symm
  have hs (a : ℤ) : PowerSeries.coeff 1 (↑(onePlusX R ^ (a + 1)) : PowerSeries R) =
      PowerSeries.coeff 1 (↑(onePlusX R ^ a) : PowerSeries R) + 1 := by
    rw [zpow_add_one, Units.val_mul, val_onePlusX, mul_add, mul_one, map_add,
      PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_zero_eq_constantCoeff_apply, hc]
  induction a using Int.induction_on with
  | zero => simp
  | succ n ih => rw [hs, ih]; push_cast; rfl
  | pred n ih =>
    have h := hs (-(n : ℤ) - 1)
    rw [sub_add_cancel, ih] at h
    push_cast at h ⊢
    linear_combination -h

theorem val_map_onePlusX {τ : Type} {g : MvPowerSeries τ R} (hg : PowerSeries.HasSubst g) :
    (↑(Units.map (substHom hg) (onePlusX R)) : MvPowerSeries τ R) = 1 + g := by
  rw [Units.coe_map, val_onePlusX]
  show PowerSeries.substAlgHom hg (1 + PowerSeries.X) = 1 + g
  rw [map_add, map_one, PowerSeries.coe_substAlgHom, PowerSeries.subst_X hg]

theorem constantCoeff_onePlusX_zpow_sub_one (a : ℤ) :
    ((↑(onePlusX R ^ a) : PowerSeries R) - 1).constantCoeff = 0 := by
  have hc : (↑(onePlusX R ^ a) : PowerSeries R).constantCoeff = 1 := by
    have h : Units.map (PowerSeries.constantCoeff (R := R) : PowerSeries R →* R) (onePlusX R) =
        1 := Units.ext (by simp [val_onePlusX])
    have h' := Units.coe_map (PowerSeries.constantCoeff (R := R) : PowerSeries R →* R)
      (onePlusX R ^ a)
    rw [map_zpow, h, one_zpow, Units.val_one] at h'
    exact h'.symm
  rw [map_sub, hc, map_one, sub_self]

theorem hasSubst_onePlusX_zpow_sub_one (a : ℤ) :
    PowerSeries.HasSubst ((↑(onePlusX R ^ a) : PowerSeries R) - 1) :=
  PowerSeries.HasSubst.of_constantCoeff_zero (constantCoeff_onePlusX_zpow_sub_one a)

theorem subst_onePlusX_zpow_sub_one {τ : Type} {g : MvPowerSeries τ R}
    (hg : PowerSeries.HasSubst g) (a : ℤ) :
    ((↑(onePlusX R ^ a) : PowerSeries R) - 1).subst g =
      ↑(Units.map (substHom hg) (onePlusX R) ^ a) - 1 := by
  have h : (↑(onePlusX R ^ a) : PowerSeries R).subst g =
      ↑(Units.map (substHom hg) (onePlusX R) ^ a) := by
    rw [← map_zpow, Units.coe_map, ← PowerSeries.coe_substAlgHom hg]
    rfl
  rw [← PowerSeries.coe_substAlgHom hg, map_sub, map_one, PowerSeries.coe_substAlgHom, h]

theorem map_onePlusX {S : Type*} [CommRing S] (f : R →+* S) :
    Units.map (PowerSeries.map f : PowerSeries R →* PowerSeries S) (onePlusX R) =
      onePlusX S := by
  ext1
  rw [Units.coe_map, val_onePlusX, val_onePlusX]
  simp

theorem fgl_eq {F G : _root_.FormalGroup.FGL R} (h : F.toFormalGroup = G.toFormalGroup) :
    F = G := by
  rcases F with ⟨F, _⟩
  rcases G with ⟨G, _⟩
  cases h
  rfl

theorem onePlusX_zpow_injective [Nontrivial R] :
    Function.Injective (onePlusX R ^ · : ℤ → _) := by
  have key (n : ℕ) (hn : onePlusX R ^ (n : ℤ) = 1) : n = 0 := by
    have h := congrArg Units.val hn
    rw [zpow_natCast, Units.val_pow_eq_pow_val, val_onePlusX, Units.val_one,
      ← Polynomial.coe_X, ← Polynomial.coe_one, ← Polynomial.coe_add, ← Polynomial.coe_pow,
      Polynomial.coe_inj] at h
    have hd := congrArg Polynomial.natDegree h
    rwa [add_comm, ← Polynomial.C_1, Polynomial.natDegree_pow_X_add_C,
      Polynomial.natDegree_C] at hd
  intro a b hab
  have h : onePlusX R ^ (a - b) = 1 := by
    simp only at hab
    rw [zpow_sub, hab, mul_inv_cancel]
  rcases Int.eq_nat_or_neg (a - b) with ⟨n, hn | hn⟩
  · rw [hn] at h
    have := key n h
    omega
  · rw [hn, zpow_neg, inv_eq_one] at h
    have := key n h
    omega

variable (R) in
/-- The multiplicative formal `ℤ`-module `𝔾̂_m` over `R`: law `X + Y + XY`,
`[a](X) = (1 + X)^a - 1` for `a ∈ ℤ`, `(1 + X)^a` taken in the unit group of `R[[X]]`. -/
def multiplicative : _root_.FormalAModule ℤ R where
  law := { toFormalGroup := 𝔾ₘ }
  smul a := ↑(onePlusX R ^ a) - 1
  constantCoeff_smul := constantCoeff_onePlusX_zpow_sub_one
  smul_map_add a := by
    have hG := PowerSeries.HasSubst.of_constantCoeff_zero (𝔾ₘ (R := R)).zero_constantCoeff
    have hs : MvPowerSeries.HasSubst fun i : Fin 2 ↦
        ((↑(onePlusX R ^ a) : PowerSeries R) - 1).subst
          (MvPowerSeries.X i : MvPowerSeries (Fin 2) R) :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦
        PowerSeries.constantCoeff_subst_eq_zero (MvPowerSeries.constantCoeff_X i) _
          (constantCoeff_onePlusX_zpow_sub_one a)
    have hw : Units.map (substHom hG) (onePlusX R) =
        Units.map (substHom (PowerSeries.HasSubst.X (0 : Fin 2))) (onePlusX R) *
        Units.map (substHom (PowerSeries.HasSubst.X (1 : Fin 2))) (onePlusX R) := by
      ext1
      rw [Units.val_mul, val_map_onePlusX, val_map_onePlusX, val_map_onePlusX,
        𝔾ₘ_toPowerSeries]
      ring
    show _ = (𝔾ₘ (R := R)).toPowerSeries.subst _
    rw [subst_onePlusX_zpow_sub_one hG, hw, mul_zpow, Units.val_mul, 𝔾ₘ_toPowerSeries,
      MvPowerSeries.subst_add hs, MvPowerSeries.subst_add hs, MvPowerSeries.subst_mul hs,
      MvPowerSeries.subst_X hs, MvPowerSeries.subst_X hs,
      subst_onePlusX_zpow_sub_one (PowerSeries.HasSubst.X 0),
      subst_onePlusX_zpow_sub_one (PowerSeries.HasSubst.X 1)]
    ring
  smul_add a b := by
    have hs : MvPowerSeries.HasSubst ![(↑(onePlusX R ^ a) : PowerSeries R) - 1,
        (↑(onePlusX R ^ b) : PowerSeries R) - 1] :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by
        fin_cases i
        exacts [constantCoeff_onePlusX_zpow_sub_one a, constantCoeff_onePlusX_zpow_sub_one b]
    show _ = (𝔾ₘ (R := R)).toPowerSeries.subst _
    rw [𝔾ₘ_toPowerSeries, MvPowerSeries.subst_add hs, MvPowerSeries.subst_add hs,
      MvPowerSeries.subst_mul hs, MvPowerSeries.subst_X hs, MvPowerSeries.subst_X hs,
      zpow_add, Units.val_mul]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  smul_mul a b := by
    have h : Units.map (substHom (hasSubst_onePlusX_zpow_sub_one (R := R) b)) (onePlusX R) =
        onePlusX R ^ b := by
      ext1
      rw [val_map_onePlusX, add_sub_cancel]
    rw [subst_onePlusX_zpow_sub_one (hasSubst_onePlusX_zpow_sub_one b), h, ← zpow_mul,
      mul_comm]
  smul_one := by rw [zpow_one, val_onePlusX, add_sub_cancel_left]
  coeff_one_smul a := by
    rw [map_sub, coeff_one_onePlusX_zpow, PowerSeries.coeff_one, if_neg one_ne_zero, sub_zero,
      algebraMap_int_eq, eq_intCast]

theorem multiplicative_smul (a : ℤ) :
    (multiplicative R).smul a = ↑(onePlusX R ^ a) - 1 := rfl

theorem map_multiplicative_smul {S : Type*} [CommRing S] (f : R →+* S) (a : ℤ) :
    PowerSeries.map f ((multiplicative R).smul a) = (multiplicative S).smul a := by
  rw [multiplicative_smul, multiplicative_smul, map_sub, map_one, ← map_onePlusX f, ← map_zpow,
    Units.coe_map]
  rfl

theorem law_map {S : Type*} [CommRing S] (f : R →+* S) :
    (multiplicative R).law.toFormalGroup.map f = (multiplicative S).law.toFormalGroup := by
  ext1
  change MvPowerSeries.map f (MvPowerSeries.X 0 + MvPowerSeries.X 1 +
    MvPowerSeries.X 0 * MvPowerSeries.X 1) = _
  simp only [map_add, map_mul, MvPowerSeries.map_X]
  rfl

end Multiplicative

section Scaled

variable {R : Type*} [CommRing R]

/-- The formal group law `X + Y + cXY`. -/
def scaledMulLaw (c : R) : _root_.FormalGroup R where
  toPowerSeries := MvPowerSeries.X 0 + MvPowerSeries.X 1 +
    c • (MvPowerSeries.X 0 * MvPowerSeries.X 1)
  zero_constantCoeff := by simp
  lin_coeff_X := by
    simp [MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial,
      MvPowerSeries.coeff_monomial, Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0)]
  lin_coeff_Y := by
    simp [MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial,
      MvPowerSeries.coeff_monomial, Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0)]
  assoc := by
    open MvPowerSeries in
    obtain aux₁ := HasSubst.cons_subst_zero_left
      (f := (X 0 + X 1 + c • (X 0 * X 1) : MvPowerSeries (Fin 2) R)) (0 : Fin 3) 1 2 (by simp)
    open MvPowerSeries in
    obtain aux₂ := HasSubst.cons_subst_zero_right
      (f := (X 0 + X 1 + c • (X 0 * X 1) : MvPowerSeries (Fin 2) R)) (0 : Fin 3) 1 2 (by simp)
    simp_rw [MvPowerSeries.subst_add aux₁, MvPowerSeries.subst_smul aux₁,
      MvPowerSeries.subst_mul aux₁, MvPowerSeries.subst_X aux₁, MvPowerSeries.subst_add aux₂,
      MvPowerSeries.subst_smul aux₂, MvPowerSeries.subst_mul aux₂, MvPowerSeries.subst_X aux₂]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, MvPowerSeries.subst_add .X_X, Fin.isValue,
      MvPowerSeries.subst_X .X_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, MvPowerSeries.subst_mul .X_X, MvPowerSeries.subst_smul .X_X]
    simp only [MvPowerSeries.smul_eq_C_mul]
    ring

variable (v : Rˣ)

/-- The unit `1 + v⁻¹X` of `R[[X]]`. -/
def onePlusCX : (PowerSeries R)ˣ :=
  IsUnit.unit (PowerSeries.isUnit_iff_constantCoeff
    (φ := (1 + (↑v⁻¹ : R) • PowerSeries.X : PowerSeries R)).mpr
    (by simp))

theorem scaledMulLaw_toPowerSeries (c : R) : (scaledMulLaw c).toPowerSeries =
    MvPowerSeries.X 0 + MvPowerSeries.X 1 +
      c • (MvPowerSeries.X 0 * MvPowerSeries.X 1) := rfl

theorem val_onePlusCX : (onePlusCX v : PowerSeries R) = 1 + (↑v⁻¹ : R) • PowerSeries.X := rfl

theorem coeff_one_onePlusCX_zpow (a : ℤ) :
    PowerSeries.coeff 1 (↑(onePlusCX v ^ a) : PowerSeries R) = a * ↑v⁻¹ := by
  have hc (a : ℤ) : (↑(onePlusCX v ^ a) : PowerSeries R).constantCoeff = 1 := by
    have h : Units.map (PowerSeries.constantCoeff (R := R) : PowerSeries R →* R)
        (onePlusCX v) = 1 := Units.ext (by simp [val_onePlusCX])
    have h' := Units.coe_map (PowerSeries.constantCoeff (R := R) : PowerSeries R →* R)
      (onePlusCX v ^ a)
    rw [map_zpow, h, one_zpow, Units.val_one] at h'
    exact h'.symm
  have hs (a : ℤ) : PowerSeries.coeff 1 (↑(onePlusCX v ^ (a + 1)) : PowerSeries R) =
      PowerSeries.coeff 1 (↑(onePlusCX v ^ a) : PowerSeries R) + ↑v⁻¹ := by
    rw [zpow_add_one, Units.val_mul, val_onePlusCX, mul_add, mul_one, map_add, mul_smul_comm,
      PowerSeries.coeff_smul, PowerSeries.coeff_succ_mul_X,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hc, smul_eq_mul, mul_one]
  induction a using Int.induction_on with
  | zero => simp
  | succ n ih => rw [hs, ih]; push_cast; ring
  | pred n ih =>
    have h := hs (-(n : ℤ) - 1)
    rw [sub_add_cancel, ih] at h
    push_cast at h ⊢
    linear_combination -h

theorem val_map_onePlusCX {τ : Type} {g : MvPowerSeries τ R} (hg : PowerSeries.HasSubst g) :
    (↑(Units.map (substHom hg) (onePlusCX v)) : MvPowerSeries τ R) = 1 + (↑v⁻¹ : R) • g := by
  rw [Units.coe_map, val_onePlusCX]
  show PowerSeries.substAlgHom hg (1 + (↑v⁻¹ : R) • PowerSeries.X) = _
  rw [map_add, map_one, map_smul, PowerSeries.coe_substAlgHom, PowerSeries.subst_X hg]

theorem constantCoeff_scaledSmul (a : ℤ) :
    ((v : R) • ((↑(onePlusCX v ^ a) : PowerSeries R) - 1)).constantCoeff = 0 := by
  have hc : (↑(onePlusCX v ^ a) : PowerSeries R).constantCoeff = 1 := by
    have h : Units.map (PowerSeries.constantCoeff (R := R) : PowerSeries R →* R)
        (onePlusCX v) = 1 := Units.ext (by simp [val_onePlusCX])
    have h' := Units.coe_map (PowerSeries.constantCoeff (R := R) : PowerSeries R →* R)
      (onePlusCX v ^ a)
    rw [map_zpow, h, one_zpow, Units.val_one] at h'
    exact h'.symm
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_smul,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, hc, map_one, sub_self, smul_zero]

theorem subst_scaledSmul {τ : Type} {g : MvPowerSeries τ R} (hg : PowerSeries.HasSubst g)
    (a : ℤ) : ((v : R) • ((↑(onePlusCX v ^ a) : PowerSeries R) - 1)).subst g =
      (v : R) • (↑(Units.map (substHom hg) (onePlusCX v) ^ a) - 1) := by
  rw [← PowerSeries.coe_substAlgHom hg, map_smul, map_sub, map_one, ← map_zpow]
  rfl

theorem inv_mul_v : (↑v⁻¹ : R) * v = 1 := v.inv_mul

instance (c : R) : (scaledMulLaw c).IsComm where
  comm := by
    simp [scaledMulLaw_toPowerSeries, MvPowerSeries.subst_add .X_X,
      MvPowerSeries.subst_mul .X_X, MvPowerSeries.subst_smul .X_X, MvPowerSeries.subst_X .X_X,
      add_comm, mul_comm]

/-- The formal `ℤ`-module `X + Y + v⁻¹XY`, `[a](X) = v((1 + v⁻¹X)^a - 1)`: `𝔾̂_m` transported
along the coordinate change `X ↦ vX`. -/
def scaledMul : _root_.FormalAModule ℤ R where
  law := { toFormalGroup := scaledMulLaw (↑v⁻¹ : R) }
  smul a := (v : R) • ((↑(onePlusCX v ^ a) : PowerSeries R) - 1)
  constantCoeff_smul := constantCoeff_scaledSmul v
  smul_map_add a := by
    have hG := PowerSeries.HasSubst.of_constantCoeff_zero
      (scaledMulLaw (↑v⁻¹ : R)).zero_constantCoeff
    have hs : MvPowerSeries.HasSubst fun i : Fin 2 ↦
        ((v : R) • ((↑(onePlusCX v ^ a) : PowerSeries R) - 1)).subst
          (MvPowerSeries.X i : MvPowerSeries (Fin 2) R) :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦
        PowerSeries.constantCoeff_subst_eq_zero (MvPowerSeries.constantCoeff_X i) _
          (constantCoeff_scaledSmul v a)
    have hw : Units.map (substHom hG) (onePlusCX v) =
        Units.map (substHom (PowerSeries.HasSubst.X (0 : Fin 2))) (onePlusCX v) *
        Units.map (substHom (PowerSeries.HasSubst.X (1 : Fin 2))) (onePlusCX v) := by
      ext1
      rw [Units.val_mul, val_map_onePlusCX, val_map_onePlusCX, val_map_onePlusCX,
        scaledMulLaw_toPowerSeries]
      simp only [MvPowerSeries.smul_eq_C_mul]
      ring
    show _ = (scaledMulLaw (↑v⁻¹ : R)).toPowerSeries.subst _
    rw [subst_scaledSmul v hG, hw, mul_zpow, Units.val_mul, scaledMulLaw_toPowerSeries,
      MvPowerSeries.subst_add hs, MvPowerSeries.subst_add hs, MvPowerSeries.subst_smul hs,
      MvPowerSeries.subst_mul hs, MvPowerSeries.subst_X hs, MvPowerSeries.subst_X hs,
      subst_scaledSmul v (PowerSeries.HasSubst.X 0), subst_scaledSmul v (PowerSeries.HasSubst.X 1)]
    have h1 : MvPowerSeries.C (↑v⁻¹ : R) * MvPowerSeries.C (v : R) =
        (1 : MvPowerSeries (Fin 2) R) := by rw [← map_mul, inv_mul_v, map_one]
    simp only [MvPowerSeries.smul_eq_C_mul]
    generalize (↑(Units.map (substHom (PowerSeries.HasSubst.X (0 : Fin 2))) (onePlusCX v) ^ a) :
      MvPowerSeries (Fin 2) R) = A
    generalize (↑(Units.map (substHom (PowerSeries.HasSubst.X (1 : Fin 2))) (onePlusCX v) ^ a) :
      MvPowerSeries (Fin 2) R) = B
    linear_combination (-(MvPowerSeries.C (v : R)) * (A - 1) * (B - 1)) * h1
  smul_add a b := by
    have hs : MvPowerSeries.HasSubst
        ![(v : R) • ((↑(onePlusCX v ^ a) : PowerSeries R) - 1),
          (v : R) • ((↑(onePlusCX v ^ b) : PowerSeries R) - 1)] :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by
        fin_cases i
        exacts [constantCoeff_scaledSmul v a, constantCoeff_scaledSmul v b]
    show _ = (scaledMulLaw (↑v⁻¹ : R)).toPowerSeries.subst _
    rw [scaledMulLaw_toPowerSeries, MvPowerSeries.subst_add hs, MvPowerSeries.subst_add hs,
      MvPowerSeries.subst_smul hs, MvPowerSeries.subst_mul hs, MvPowerSeries.subst_X hs,
      MvPowerSeries.subst_X hs, zpow_add, Units.val_mul]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have h1 : PowerSeries.C (↑v⁻¹ : R) * PowerSeries.C (v : R) = (1 : PowerSeries R) := by
      rw [← map_mul, inv_mul_v, map_one]
    simp only [PowerSeries.smul_eq_C_mul]
    generalize (↑(onePlusCX v ^ a) : PowerSeries R) = A
    generalize (↑(onePlusCX v ^ b) : PowerSeries R) = B
    linear_combination (-(PowerSeries.C (v : R)) * (A - 1) * (B - 1)) * h1
  smul_mul a b := by
    have hb := PowerSeries.HasSubst.of_constantCoeff_zero (constantCoeff_scaledSmul v b)
    have h : Units.map (substHom hb) (onePlusCX v) = onePlusCX v ^ b := by
      ext1
      rw [val_map_onePlusCX, smul_smul, inv_mul_v, one_smul, add_sub_cancel]
    rw [subst_scaledSmul v hb, h, ← zpow_mul, mul_comm]
  smul_one := by
    rw [zpow_one, val_onePlusCX, add_sub_cancel_left, smul_smul, mul_comm, inv_mul_v, one_smul]
  coeff_one_smul a := by
    rw [PowerSeries.coeff_smul, map_sub, coeff_one_onePlusCX_zpow, PowerSeries.coeff_one,
      if_neg one_ne_zero, sub_zero, smul_eq_mul, mul_left_comm, Units.mul_inv, mul_one,
      algebraMap_int_eq, eq_intCast]

/-- The coordinate change `α(X) = vX`, an isomorphism `𝔾̂_m → X + Y + v⁻¹XY`. -/
def scaleIso : _root_.FormalGroup.Iso (𝔾ₘ (R := R)) (scaledMulLaw (↑v⁻¹ : R)) :=
  have hs (c : R) {σ : Type} {g : MvPowerSeries σ R} (hg : PowerSeries.HasSubst g) :
      (c • PowerSeries.X : PowerSeries R).subst g = c • g := by
    rw [PowerSeries.subst_smul hg, PowerSeries.subst_X hg]
  have hX (c : R) : MvPowerSeries.HasSubst fun i : Fin 2 ↦
      c • (MvPowerSeries.X i : MvPowerSeries (Fin 2) R) :=
    MvPowerSeries.hasSubst_of_constantCoeff_nilpotent fun i ↦ PowerSeries.HasSubst.smul_X _ i
  have hf (c : R) : (fun i : Fin 2 ↦ (c • PowerSeries.X : PowerSeries R).subst
      (MvPowerSeries.X i : MvPowerSeries (Fin 2) R)) = fun i ↦ c • MvPowerSeries.X i :=
    funext fun i ↦ hs _ (PowerSeries.HasSubst.X i)
  have h1 : MvPowerSeries.C (↑v⁻¹ : R) * MvPowerSeries.C (v : R) =
      (1 : MvPowerSeries (Fin 2) R) := by rw [← map_mul, inv_mul_v, map_one]
  { hom := (v : R) • PowerSeries.X
    inv := (↑v⁻¹ : R) • PowerSeries.X
    constantCoeff_hom := by simp
    constantCoeff_inv := by simp
    inv_subst_hom := by
      rw [hs _ (PowerSeries.HasSubst.smul_X' _), smul_smul, inv_mul_v, one_smul]
    hom_subst_inv := by
      rw [hs _ (PowerSeries.HasSubst.smul_X' _), smul_smul, Units.mul_inv, one_smul]
    map_hom := by
      rw [hf, hs _ (PowerSeries.HasSubst.of_constantCoeff_zero (𝔾ₘ (R := R)).zero_constantCoeff),
        𝔾ₘ_toPowerSeries, scaledMulLaw_toPowerSeries, MvPowerSeries.subst_add (hX _),
        MvPowerSeries.subst_add (hX _), MvPowerSeries.subst_smul (hX _),
        MvPowerSeries.subst_mul (hX _), MvPowerSeries.subst_X (hX _), MvPowerSeries.subst_X (hX _)]
      simp only [MvPowerSeries.smul_eq_C_mul]
      linear_combination (-(MvPowerSeries.C (v : R)) * MvPowerSeries.X 0 *
        MvPowerSeries.X 1) * h1
    map_inv := by
      rw [hf, hs _ (PowerSeries.HasSubst.of_constantCoeff_zero
          (scaledMulLaw (↑v⁻¹ : R)).zero_constantCoeff),
        𝔾ₘ_toPowerSeries, scaledMulLaw_toPowerSeries, MvPowerSeries.subst_add (hX _),
        MvPowerSeries.subst_add (hX _), MvPowerSeries.subst_mul (hX _),
        MvPowerSeries.subst_X (hX _), MvPowerSeries.subst_X (hX _)]
      simp only [MvPowerSeries.smul_eq_C_mul]
      ring }

theorem scaledMul_smul (a : ℤ) :
    (scaledMul v).smul a = (v : R) • ((↑(onePlusCX v ^ a) : PowerSeries R) - 1) := rfl

theorem scaledMulLaw_map {S : Type*} [CommRing S] (f : R →+* S) (hv : f v = 1) :
    (scaledMulLaw (↑v⁻¹ : R)).map f = (multiplicative S).law.toFormalGroup := by
  have hv' : f (↑v⁻¹ : R) = 1 := by
    calc f ↑v⁻¹ = f v * f ↑v⁻¹ := by rw [hv, one_mul]
      _ = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  ext1
  change MvPowerSeries.map f (MvPowerSeries.X 0 + MvPowerSeries.X 1 +
    (↑v⁻¹ : R) • (MvPowerSeries.X 0 * MvPowerSeries.X 1)) = _
  simp only [MvPowerSeries.smul_eq_C_mul, map_add, map_mul, MvPowerSeries.map_X,
    MvPowerSeries.map_C, hv', map_one, one_mul]
  rfl

theorem map_scaledMul_smul {S : Type*} [CommRing S] (f : R →+* S) (hv : f v = 1) (a : ℤ) :
    PowerSeries.map f ((scaledMul v).smul a) = (multiplicative S).smul a := by
  have hv' : f (↑v⁻¹ : R) = 1 := by
    calc f ↑v⁻¹ = f v * f ↑v⁻¹ := by rw [hv, one_mul]
      _ = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  have hu : Units.map (PowerSeries.map f : PowerSeries R →* PowerSeries S) (onePlusCX v) =
      onePlusX S := by
    ext1
    rw [Units.coe_map, val_onePlusCX, val_onePlusX]
    simp [PowerSeries.smul_eq_C_mul, hv']
  rw [scaledMul_smul, multiplicative_smul, PowerSeries.smul_eq_C_mul, map_mul, PowerSeries.map_C,
    hv, map_one, one_mul, map_sub, map_one, ← hu, ← map_zpow, Units.coe_map]
  rfl

end Scaled

section Lift

variable (p : ℕ) [Fact p.Prime]

/-- `𝔾̂_m` over `ℤ_p` is a lift of `𝔾̂_m` over `𝔽_p = ℤ_p/(p)`. -/
def multiplicativeLift : (multiplicative (ResidueField ℤ_[p])).Lift ℤ_[p] where
  toFormalAModule := multiplicative ℤ_[p]
  reduction := fgl_eq <| by
    change (multiplicative _).law.toFormalGroup.map (RingHom.id _) =
      (multiplicative ℤ_[p]).law.toFormalGroup.map (residue ℤ_[p])
    rw [law_map, law_map]
  map_smul_residue a := map_multiplicative_smul _ a

/-- The unit `1 + p` of `ℤ_p`. -/
def onePlusP : ℤ_[p]ˣ :=
  have hp : (p : ℤ_[p]) ∈ maximalIdeal ℤ_[p] := by
    rw [PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.mem_span_singleton_self _
  (IsLocalRing.isUnit_one_sub_self_of_mem_nonunits (-(p : ℤ_[p]))
    ((mem_maximalIdeal _).1 (neg_mem hp))).unit

theorem residue_onePlusP : residue ℤ_[p] (onePlusP p) = 1 := by
  have hp : (p : ℤ_[p]) ∈ maximalIdeal ℤ_[p] := by
    rw [PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.mem_span_singleton_self _
  change residue ℤ_[p] (1 - -(p : ℤ_[p])) = 1
  rw [map_sub, map_one, (residue_eq_zero_iff _).2 (neg_mem hp), sub_zero]

/-- A second lift of `𝔾̂_m` over `𝔽_p` to `ℤ_p`: the law `X + Y + (1 + p)⁻¹XY`,
`[a](X) = (1 + p)((1 + (1 + p)⁻¹X)^a - 1)`. -/
def scaledLift : (multiplicative (ResidueField ℤ_[p])).Lift ℤ_[p] where
  toFormalAModule := scaledMul (onePlusP p)
  reduction := fgl_eq <| by
    change (multiplicative _).law.toFormalGroup.map (RingHom.id _) =
      (scaledMulLaw (↑(onePlusP p)⁻¹ : ℤ_[p])).map (residue ℤ_[p])
    rw [law_map, scaledMulLaw_map _ _ (residue_onePlusP p)]
  map_smul_residue a := map_scaledMul_smul _ _ (residue_onePlusP p) a

/-- The `*`-isomorphism `α(X) = (1 + p)X` from the lift `𝔾̂_m` to the lift `scaledLift p`:
`α ≡ X mod p`, `α ∘ [a] = [a] ∘ α`; it is not strict (`α'(0) = 1 + p ≠ 1`). -/
def scaleStarIso : (multiplicativeLift p).StarIso (scaledLift p) where
  iso := scaleIso (onePlusP p)
  i_eq := rfl
  map_residue := by
    change PowerSeries.map (residue ℤ_[p]) ((onePlusP p : ℤ_[p]) • PowerSeries.X) = _
    rw [PowerSeries.smul_eq_C_mul, map_mul, PowerSeries.map_C, residue_onePlusP, map_one,
      one_mul, PowerSeries.map_X]
  map_smul a := by
    have hX : PowerSeries.HasSubst ((onePlusP p : ℤ_[p]) • PowerSeries.X : PowerSeries ℤ_[p]) :=
      PowerSeries.HasSubst.smul_X' _
    have ha := PowerSeries.HasSubst.of_constantCoeff_zero
      (constantCoeff_onePlusX_zpow_sub_one (R := ℤ_[p]) a)
    have hu : Units.map (substHom hX) (onePlusCX (onePlusP p)) = onePlusX ℤ_[p] := by
      ext1
      rw [val_map_onePlusCX, smul_smul, inv_mul_v, one_smul, val_onePlusX]
    change ((onePlusP p : ℤ_[p]) • PowerSeries.X).subst ((multiplicative ℤ_[p]).smul a) =
      ((scaledMul (onePlusP p)).smul a).subst ((onePlusP p : ℤ_[p]) • PowerSeries.X)
    rw [scaledMul_smul, subst_scaledSmul _ hX, hu, multiplicative_smul,
      PowerSeries.subst_smul ha, PowerSeries.subst_X ha]

/-- The `*`-isomorphism `scaleStarIso p` is not strict. -/
theorem not_isStrict_scaleStarIso : ¬ (scaleStarIso p).IsStrict := by
  intro h
  change PowerSeries.coeff 1 ((onePlusP p : ℤ_[p]) • PowerSeries.X) = 1 at h
  rw [PowerSeries.coeff_smul, PowerSeries.coeff_one_X, smul_eq_mul, mul_one] at h
  change (1 - -(p : ℤ_[p])) = 1 at h
  rw [sub_neg_eq_add, add_eq_left, Nat.cast_eq_zero] at h
  exact (Fact.out : p.Prime).ne_zero h

end Lift

section CharPoly

variable (p : ℕ) [hp : Fact p.Prime]

local notation "kc" => AlgebraicClosure (ZMod p)

/-- The action `b ↦ [b](X) = (1 + X)^b - 1` of `ℤ` on `𝔾̂_m` over `𝔽_p^c`. -/
abbrev mulAction : ℤ → PowerSeries kc := (multiplicative kc).smul

theorem mulAction_natCast_prime : mulAction p p = PowerSeries.X ^ p := by
  have : CharP (PowerSeries kc) p :=
    charP_of_injective_algebraMap (PowerSeries.C_injective (R := kc)) p
  rw [mulAction, multiplicative_smul, zpow_natCast, Units.val_pow_eq_pow_val, val_onePlusX,
    add_pow_char, one_pow, add_sub_cancel_left]

/-- `[b]` commutes with the Frobenius `X^p` of `𝔾̂_m` over `𝔽_p`. -/
theorem mulAction_comm (b : ℤ) :
    (mulAction p b).subst (PowerSeries.X ^ p : PowerSeries kc) =
      (PowerSeries.X ^ p : PowerSeries kc).subst (mulAction p b) := by
  have : CharP (PowerSeries kc) p :=
    charP_of_injective_algebraMap (PowerSeries.C_injective (R := kc)) p
  have hX : PowerSeries.HasSubst (PowerSeries.X ^ p : PowerSeries kc) :=
    PowerSeries.HasSubst.X_pow hp.out.ne_zero
  have hu : Units.map (substHom hX) (onePlusX kc) = onePlusX kc ^ p := by
    ext1
    rw [val_map_onePlusX, Units.val_pow_eq_pow_val, val_onePlusX, add_pow_char, one_pow]
  rw [mulAction, multiplicative_smul, subst_onePlusX_zpow_sub_one hX, hu,
    ← PowerSeries.coe_substAlgHom (PowerSeries.HasSubst.of_constantCoeff_zero
      (constantCoeff_onePlusX_zpow_sub_one b)), map_pow, PowerSeries.coe_substAlgHom,
    PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero
      (constantCoeff_onePlusX_zpow_sub_one b)), sub_pow_char, one_pow, ← Units.val_pow_eq_pow_val,
    ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]

/-- The characteristic `ℤ`-polynomial `Ψ(x) = x - p` of the height-one formal group `𝔾̂_m`
over `𝔽_p`: `A = A_f = ℤ` acts by `[b](X) = (1 + X)^b - 1` over `𝔽_p^c`, the Frobenius is
`φ = X^p = [p]`, and `Ψ(φ) = [-p] +_𝔾 φ = 0`; no monic constant kills `φ`. -/
def multiplicativeCharAPolynomial :
    (multiplicative (ZMod p)).CharAPolynomial kc ℤ (Int.castRingHom (ZMod p)) where
  ι := mulAction p
  ι_injective a b hab := by
    have h : onePlusX kc ^ a = onePlusX kc ^ b := Units.ext (sub_left_injective hab)
    exact onePlusX_zpow_injective h
  constantCoeff_ι := (multiplicative kc).constantCoeff_smul
  ι_map_add b := by
    rw [law_map]
    exact (multiplicative kc).smul_map_add b
  ι_add b c := by
    rw [law_map]
    exact (multiplicative kc).smul_add b c
  ι_mul := (multiplicative kc).smul_mul
  ι_algebraMap a := by
    rw [map_multiplicative_smul]
    rfl
  ι_comm b := by
    rw [Nat.card_zmod]
    exact mulAction_comm p b
  coeff_one_ι b := by
    rw [(multiplicative kc).coeff_one_smul]
    simp
  ι_mem b := by
    refine ⟨1, by rw [(multiplicative (ZMod p)).smul_one]; exact PowerSeries.X_ne_zero,
      Polynomial.C b, ?_⟩
    rw [(multiplicative (ZMod p)).smul_one, PowerSeries.map_X,
      PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero'
        ((multiplicative kc).constantCoeff_smul b)),
      _root_.FormalAModule.frobeniusPolyEval, Polynomial.natDegree_C, law_map]
    simp only [zero_add, List.range_one, List.foldr_cons, List.foldr_nil, Polynomial.coeff_C_zero,
      pow_zero, pow_one, PowerSeries.X_subst, map_multiplicative_smul]
    exact (_root_.FormalGroup.add_zero _ (PowerSeries.HasSubst.of_constantCoeff_zero'
      ((multiplicative kc).constantCoeff_smul b))).symm
  maximal x h0 _ hcomm _ := by
    have : CharP kc p := charP_of_injective_algebraMap (algebraMap (ZMod p) kc).injective p
    have hX : PowerSeries.HasSubst (PowerSeries.X ^ p : PowerSeries kc) :=
      PowerSeries.HasSubst.X_pow hp.out.ne_zero
    rw [Nat.card_zmod] at hcomm
    obtain ⟨y, rfl⟩ := PowerSeries.X_dvd_iff.mpr h0
    have h1 := congrArg (PowerSeries.coeff p) hcomm
    rw [PowerSeries.subst_mul hX, PowerSeries.subst_X hX,
      PowerSeries.subst_pow (PowerSeries.HasSubst.of_constantCoeff_zero' h0),
      PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero' h0), mul_pow,
      PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul', if_pos le_rfl, if_pos le_rfl,
      Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.constantCoeff_subst_X_pow hp.out.ne_zero, map_pow, Algebra.algebraMap_self,
      RingHom.id_apply] at h1
    have hbot : PowerSeries.constantCoeff y ∈ (⊥ : Subfield kc) :=
      (Subfield.mem_bot_iff_pow_eq_self kc p).2 h1.symm
    rw [← ZMod.fieldRange_castHom_eq_bot p] at hbot
    obtain ⟨a, ha⟩ := hbot
    obtain ⟨b, rfl⟩ := ZMod.intCast_surjective a
    refine ⟨b, ?_⟩
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, ← ha,
      eq_intCast, map_intCast, map_intCast]
  poly := Polynomial.X - Polynomial.C (p : ℤ)
  monic := Polynomial.monic_X_sub_C _
  eval_eq_zero := by
    rw [_root_.FormalAModule.frobeniusPolyEval, law_map, Polynomial.natDegree_X_sub_C]
    rw [show List.range (1 + 1) = [0, 1] from rfl]
    simp only [List.foldr_cons, List.foldr_nil, Polynomial.coeff_sub, Polynomial.coeff_X_zero,
      Polynomial.coeff_X_one, Polynomial.coeff_C, one_ne_zero, if_false, if_true, zero_sub,
      sub_zero, pow_zero, pow_one, Nat.card_zmod]
    have hX : PowerSeries.HasSubst (PowerSeries.X ^ p : PowerSeries kc) :=
      PowerSeries.HasSubst.X_pow hp.out.ne_zero
    have hs : MvPowerSeries.HasSubst ![(PowerSeries.X ^ p : PowerSeries kc), 0] :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by
        fin_cases i <;> simp [hp.out.ne_zero]; exact PowerSeries.constantCoeff_X
    have h0 : MvPowerSeries.subst ![(PowerSeries.X ^ p : PowerSeries kc), 0]
        (multiplicative kc).law.toFormalGroup.toPowerSeries = PowerSeries.X ^ p := by
      change MvPowerSeries.subst _ (𝔾ₘ (R := kc)).toPowerSeries = _
      rw [𝔾ₘ_toPowerSeries, MvPowerSeries.subst_add hs, MvPowerSeries.subst_add hs,
        MvPowerSeries.subst_mul hs, MvPowerSeries.subst_X hs, MvPowerSeries.subst_X hs]
      simp
    rw [show mulAction p 1 = PowerSeries.X from (multiplicative kc).smul_one,
      PowerSeries.subst_X hX, h0, PowerSeries.X_subst,
      ← mulAction_natCast_prime]
    rw [← (multiplicative kc).smul_add, neg_add_cancel, multiplicative_smul, zpow_zero,
      Units.val_one, sub_self]
  natDegree_le P hP hev := by
    rw [Polynomial.natDegree_X_sub_C]
    by_contra hd
    have h1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hP (by omega)
    rw [h1, _root_.FormalAModule.frobeniusPolyEval] at hev
    simp only [Polynomial.natDegree_one, zero_add, List.range_one, List.foldr_cons,
      List.foldr_nil, Polynomial.coeff_one_zero, pow_zero, pow_one, PowerSeries.X_subst,
      show mulAction p 1 = PowerSeries.X from (multiplicative kc).smul_one] at hev
    exact PowerSeries.X_ne_zero ((_root_.FormalGroup.Xzero_eq_X _).symm.trans hev)

end CharPoly

end MulWitness

/-- Witness for `Lift` (Hazewinkel §22.4): `𝔾̂_m` over `ℤ_3` (`X + Y + XY`,
`[a](X) = (1 + X)^a - 1`) as a lift of `𝔾̂_m` over `𝔽_3 = ℤ_3/(3)`; here `A = ℤ`.
Catalogue: ht-def-lifts-of-a-formal-a-module-and-strict-isomorphism-of-lifts. -/
def multiplicativeLiftThree_prepWitness :
    (MulWitness.multiplicative (ResidueField ℤ_[3])).Lift ℤ_[3] :=
  MulWitness.multiplicativeLift 3

/-- Witness for `Lift.StarIso` (Hazewinkel §22.4): `α(X) = 4X` from the lift `𝔾̂_m` of
`𝔾̂_m / 𝔽_3` to `ℤ_3` onto the lift `X + Y + 4⁻¹XY`; `α ≡ X mod 3`, `ℤ`-linear, not strict.
Catalogue: ht-def-lifts-of-a-formal-a-module-and-strict-isomorphism-of-lifts. -/
def scaleStarIsoThree_prepWitness :
    (MulWitness.multiplicativeLift 3).StarIso (MulWitness.scaledLift 3) :=
  MulWitness.scaleStarIso 3

/-- The witness `*`-isomorphism `α(X) = 4X` is not strict: it is not the identity. -/
theorem scaleStarIsoThree_prepWitness_not_isStrict : ¬ scaleStarIsoThree_prepWitness.IsStrict :=
  MulWitness.not_isStrict_scaleStarIso 3

/-- Witness for `CharAPolynomial` (Hazewinkel §24.5): `Ψ(x) = x - 3` for the height-one formal
`ℤ`-module `𝔾̂_m` over `𝔽_3` (Frobenius `φ = X^3 = [3]`), `A_f = ℤ` acting over `𝔽_3^c`.
Catalogue: ht-con-characteristic-a-polynomial-of-a-formal-a-module-over-a-fini. -/
def charAPolyThree_prepWitness :
    (MulWitness.multiplicative (ZMod 3)).CharAPolynomial (AlgebraicClosure (ZMod 3)) ℤ
      (Int.castRingHom (ZMod 3)) :=
  MulWitness.multiplicativeCharAPolynomial 3

/-- The witness characteristic polynomial is `x - 3`, of degree one (height one). -/
theorem charAPolyThree_prepWitness_poly :
    charAPolyThree_prepWitness.poly = Polynomial.X - Polynomial.C 3 := rfl

end FormalAModule.HeightSanity
