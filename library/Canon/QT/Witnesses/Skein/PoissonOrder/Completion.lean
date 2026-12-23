import Canon.Skein.PoissonOrder.Completion
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.Algebra.Category.AlgCat.Limits
import Mathlib.CategoryTheory.Limits.Yoneda
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Topology.Sheaves.Forget
import Mathlib.Topology.Sheaves.LocalPredicate
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Kaehler

noncomputable section

open MvPolynomial

namespace QT.Witnesses.Skein.PoissonOrder.Completion

/-- `ℚ[x, y]`. -/
abbrev R2 := MvPolynomial (Fin 2) ℚ

/-- Mixed partial derivatives commute. -/
lemma pderiv_comm {σ : Type*} (i j : σ) (f : MvPolynomial σ ℚ) :
    pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  classical
  have hc : ∀ (m : σ) (q : Prop) [Decidable q],
      pderiv m (if q then (1 : MvPolynomial σ ℚ) else 0) = 0 := by
    intro m q _
    split_ifs <;> simp
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n h =>
    simp only [pderiv_mul, map_add, pderiv_X, Pi.single_apply, hc, mul_zero, add_zero, h]
    ring

/-- The Darboux bracket `{f, g} = ∂ₓf ∂ᵧg − ∂ᵧf ∂ₓg`. -/
def darbouxFun (f g : R2) : R2 :=
  pderiv 0 f * pderiv 1 g - pderiv 1 f * pderiv 0 g

/-- The Darboux Poisson algebra `ℚ[x, y]`, `{x, y} = 1`. -/
def darboux : PoissonAlgebra ℚ R2 where
  bracket := LinearMap.mk₂ ℚ darbouxFun
    (fun f f' g => by simp only [darbouxFun, map_add]; ring)
    (fun c f g => by simp only [darbouxFun, smul_eq_C_mul, pderiv_C_mul]; ring)
    (fun f g g' => by simp only [darbouxFun, map_add]; ring)
    (fun c f g => by simp only [darbouxFun, smul_eq_C_mul, pderiv_C_mul]; ring)
  bracket_self f := by simp only [LinearMap.mk₂_apply, darbouxFun]; ring
  leibniz f g h := by simp only [LinearMap.mk₂_apply, darbouxFun, pderiv_mul]; ring
  jacobi f g h := by
    simp only [LinearMap.mk₂_apply, darbouxFun, pderiv_mul, map_sub, LinearMap.sub_apply,
      pderiv_comm (σ := Fin 2) 1 0]
    ring

/-- The Darboux bracket, unfolded. -/
lemma darboux_bracket (f g : R2) :
    darboux.bracket f g = pderiv 0 f * pderiv 1 g - pderiv 1 f * pderiv 0 g := rfl

/-- A Poisson ideal of the Darboux plane is closed under `∂ₓ`, `∂ᵧ`. -/
lemma pderiv_mem {J : Ideal R2} (hJ : darboux.IsPoissonIdeal J) {f : R2} (hf : f ∈ J) :
    ∀ i : Fin 2, pderiv i f ∈ J
  | 0 => by
    simpa [darboux_bracket, pderiv_X_of_ne (show (1 : Fin 2) ≠ 0 by decide)] using hJ f hf (X 1)
  | 1 => by
    simpa [darboux_bracket, pderiv_X_of_ne (show (0 : Fin 2) ≠ 1 by decide)] using
      J.neg_mem (hJ f hf (X 0))

/-- `∂ᵢ` lowers the total degree of a polynomial it does not kill. -/
lemma totalDegree_pderiv_lt {f : R2} {i : Fin 2} (h : pderiv i f ≠ 0) :
    (pderiv i f).totalDegree < f.totalDegree := by
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.mpr h)
    fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e
  have hc : coeff (m + Finsupp.single i 1) f ≠ 0 := by
    have := MvPolynomial.mem_support_iff.mp hm
    rw [coeff_pderiv] at this
    exact left_ne_zero_of_mul this
  have hle := le_totalDegree (MvPolynomial.mem_support_iff.mpr hc)
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl] at hle
  rw [totalDegree, hmax]
  omega

/-- The proper Poisson ideals of the Darboux plane are `0`. -/
theorem eq_bot_of_isPoissonIdeal {J : Ideal R2} (hJ : darboux.IsPoissonIdeal J) (hne : J ≠ ⊤) :
    J = ⊥ := by
  suffices H : ∀ d, ∀ f ∈ J, f.totalDegree = d → f = 0 from
    eq_bot_iff.mpr fun f hf => Ideal.mem_bot.mpr (H _ f hf rfl)
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro f hf hd
  by_contra hf0
  by_cases hp : ∃ i, pderiv i f ≠ 0
  · obtain ⟨i, hi⟩ := hp
    exact hi (ih _ (hd ▸ totalDegree_pderiv_lt hi) _ (pderiv_mem hJ hf i) rfl)
  · simp only [not_exists, not_not] at hp
    have hconst : f = C (coeff 0 f) := by
      ext m
      rw [coeff_C]
      split_ifs with hm
      · rw [hm]
      · obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
          by_contra hcon
          simp only [not_exists, not_not] at hcon
          exact hm (Finsupp.ext fun j => (hcon j).symm)
        have h1 := congrArg (coeff (m - Finsupp.single i 1)) (hp i)
        rw [coeff_pderiv, coeff_zero,
          tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))] at h1
        exact (mul_eq_zero.mp h1).resolve_right (Nat.cast_add_one_ne_zero _)
    have hc : coeff 0 f ≠ 0 := fun h0 => hf0 (by rw [hconst, h0, map_zero])
    exact hne (Ideal.eq_top_of_isUnit_mem _ hf
      (by rw [hconst]; exact (isUnit_iff_ne_zero.mpr hc).map C))

/-- The Poisson core `P(I)` is a Poisson ideal (sums of Poisson ideals are Poisson). -/
theorem isPoissonIdeal_poissonCore (I : Ideal R2) :
    darboux.IsPoissonIdeal (darboux.poissonCore I) := by
  intro a ha b
  unfold PoissonAlgebra.poissonCore at ha ⊢
  rw [sSup_eq_iSup'] at ha ⊢
  refine Submodule.iSup_induction (fun J : {J : Ideal R2 | darboux.IsPoissonIdeal J ∧ J ≤ I} =>
    (J : Ideal R2)) (motive := fun a => darboux.bracket a b ∈
      ⨆ J : {J : Ideal R2 | darboux.IsPoissonIdeal J ∧ J ≤ I}, (J : Ideal R2)) ha ?_ ?_ ?_
  · intro J x hx
    have hJ : darboux.IsPoissonIdeal J ∧ (J : Ideal R2) ≤ I := J.2
    exact Submodule.mem_iSup_of_mem J (hJ.1 x hx b)
  · simp
  · intro x y hx hy
    rw [map_add, LinearMap.add_apply]
    exact add_mem hx hy

/-- The Darboux plane is a single symplectic core. -/
theorem symplecticCore_darboux (m : MaximalSpectrum R2) : darboux.symplecticCore m = Set.univ := by
  have H : ∀ m' : MaximalSpectrum R2, darboux.poissonCore m'.asIdeal = ⊥ := fun m' =>
    eq_bot_of_isPoissonIdeal (isPoissonIdeal_poissonCore _)
      (ne_top_of_le_ne_top m'.isMaximal.ne_top (sSup_le fun _ hJ => hJ.2))
  exact Set.eq_univ_of_forall fun m' => (H m').trans (H m).symm

/-- The ideal `(y)` of the line `L = V(y)`. -/
abbrev lineIdeal : Ideal R2 := Ideal.span {X 1}

lemma isPrime_lineIdeal : lineIdeal.IsPrime :=
  (Ideal.span_singleton_prime (X_ne_zero 1)).mpr MvPolynomial.X_prime

lemma eval_eq_zero_of_mem_lineIdeal {f : R2} (hf : f ∈ lineIdeal) (v : Fin 2 → ℚ) (hv : v 1 = 0) :
    eval v f = 0 := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hf
  simp [hv]

lemma pderiv_zero_mem_lineIdeal {f : R2} (hf : f ∈ lineIdeal) : pderiv 0 f ∈ lineIdeal := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hf
  rw [pderiv_mul, pderiv_X_of_ne (show (1 : Fin 2) ≠ 0 by decide), mul_zero, add_zero]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)

/-- `(y)` is not maximal: `x` is not invertible modulo `(y)`. -/
lemma lineIdeal_ne_asIdeal (m : MaximalSpectrum R2) : lineIdeal ≠ m.asIdeal := by
  intro h
  have hmax : lineIdeal.IsMaximal := h ▸ m.isMaximal
  have hx : (X 0 : R2) ∉ lineIdeal := fun hx => by
    simpa using eval_eq_zero_of_mem_lineIdeal hx ![1, 0] rfl
  obtain ⟨y, i, hi, e⟩ := hmax.exists_inv hx
  have := congrArg (eval 0) e
  rw [map_add, map_mul, eval_X, eval_eq_zero_of_mem_lineIdeal hi 0 rfl] at this
  simp at this

lemma ringKrullDim_R2 : ringKrullDim R2 = 2 := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, Nat.card_fin]
  rfl

lemma ringKrullDim_quotient_le : ringKrullDim (R2 ⧸ lineIdeal) ≤ 1 := by
  have h := ringKrullDim_quotient_succ_le_of_nonZeroDivisor
    (mem_nonZeroDivisors_of_ne_zero (X_ne_zero 1 : (X 1 : R2) ≠ 0))
  rw [ringKrullDim_R2] at h
  generalize ringKrullDim (R2 ⧸ lineIdeal) = d at h ⊢
  induction d using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe e =>
    induction e using ENat.recTopCoe with
    | top =>
      have h1 : (⊤ : ℕ∞) + 1 ≤ 2 := WithBot.coe_le_coe.mp h
      simp at h1
    | coe n =>
      have h1 : (n : ℕ∞) + 1 ≤ 2 := WithBot.coe_le_coe.mp h
      have h2 : n + 1 ≤ 2 := by exact_mod_cast h1
      exact WithBot.coe_le_coe.mpr (by exact_mod_cast (by omega : n ≤ 1))

/-- At a closed point `𝔪 ⊇ (y)`: `ht(𝔪 / (y)) = 1`, `ht 𝔪 = 2`. -/
lemma heights (m : MaximalSpectrum R2) (hm : lineIdeal ≤ m.asIdeal) :
    (m.asIdeal.map (Ideal.Quotient.mk lineIdeal)).height = 1 ∧ m.asIdeal.height = 2 := by
  have := isPrime_lineIdeal
  have hlt : lineIdeal < m.asIdeal := lt_of_le_of_ne hm (lineIdeal_ne_asIdeal m)
  have hI : 1 ≤ lineIdeal.height := by
    have := Ideal.height_add_one_le_of_lt_of_isPrime (I := (⊥ : Ideal R2)) (J := lineIdeal)
      (bot_lt_iff_ne_bot.mpr (by simp [X_ne_zero]))
    rwa [Ideal.height_bot, zero_add] at this
  have hm2 : m.asIdeal.height = 2 := by
    refine le_antisymm ?_ ?_
    · have := Ideal.height_le_ringKrullDim_of_ne_top m.isMaximal.ne_top
      rw [ringKrullDim_R2] at this
      exact WithBot.coe_le_coe.mp this
    · have := Ideal.height_add_one_le_of_lt_of_isPrime hlt
      calc (2 : ℕ∞) = 1 + 1 := rfl
        _ ≤ lineIdeal.height + 1 := by gcongr
        _ ≤ _ := this
  refine ⟨?_, hm2⟩
  set J := m.asIdeal.map (Ideal.Quotient.mk lineIdeal)
  have : J.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by rw [Ideal.mk_ker]; exact hm)
  refine le_antisymm ?_ ?_
  · have := (Ideal.height_le_ringKrullDim_of_ne_top (I := J) Ideal.IsPrime.ne_top').trans
      ringKrullDim_quotient_le
    exact WithBot.coe_le_coe.mp this
  · have hJ : J ≠ ⊥ := by
      rw [Ne, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
      exact not_le_of_gt hlt
    have := Ideal.height_add_one_le_of_lt_of_isPrime (I := (⊥ : Ideal (R2 ⧸ lineIdeal))) (J := J)
      (bot_lt_iff_ne_bot.mpr hJ)
    rwa [Ideal.height_bot, zero_add] at this

/-- The origin `(x, y)` of the plane. -/
def origin : MaximalSpectrum R2 :=
  ⟨RingHom.ker (eval (0 : Fin 2 → ℚ)),
    RingHom.ker_isMaximal_of_surjective _ fun q => ⟨C q, by simp⟩⟩

/-- `ℚ(x, y)` (a type synonym of `FractionRing ℚ[x, y]`, whose only `ℚ`-algebra structure is
that of a field of characteristic `0`). -/
def K2 := FractionRing R2

instance : Field K2 := inferInstanceAs (Field (FractionRing R2))

instance : Algebra R2 K2 := inferInstanceAs (Algebra R2 (FractionRing R2))

instance : IsFractionRing R2 K2 := inferInstanceAs (IsFractionRing R2 (FractionRing R2))

instance : CharZero K2 := charZero_of_injective_algebraMap (IsFractionRing.injective R2 K2)

lemma algebraMap_injective : Function.Injective (algebraMap R2 K2) :=
  IsFractionRing.injective R2 K2

lemma algebraMap_ne_zero {s : R2} (hs : s ≠ 0) : algebraMap R2 K2 s ≠ 0 :=
  fun h => hs (algebraMap_injective (h.trans (map_zero _).symm))

lemma exists_rep (f : K2) : ∃ a s : R2, s ≠ 0 ∧ f * algebraMap R2 K2 s = algebraMap R2 K2 a :=
  ⟨_, _, nonZeroDivisors.ne_zero (IsLocalization.sec (nonZeroDivisors R2) f).2.2,
    IsLocalization.sec_spec _ f⟩

/-- The quotient rule `D (a / s) = (D a · s − a · D s) / s²`, on a chosen representative. -/
def extFun (D : Derivation ℚ R2 R2) (f : K2) : K2 :=
  let p := IsLocalization.sec (nonZeroDivisors R2) f
  (algebraMap R2 K2 (D p.1) * algebraMap R2 K2 p.2 -
    algebraMap R2 K2 p.1 * algebraMap R2 K2 (D p.2)) / algebraMap R2 K2 p.2 ^ 2

/-- The quotient rule holds on every representative `f = a / s`. -/
lemma extFun_eq (D : Derivation ℚ R2 R2) {f : K2} {a s : R2} (hs : s ≠ 0)
    (h : f * algebraMap R2 K2 s = algebraMap R2 K2 a) :
    extFun D f = (algebraMap R2 K2 (D a) * algebraMap R2 K2 s -
      algebraMap R2 K2 a * algebraMap R2 K2 (D s)) / algebraMap R2 K2 s ^ 2 := by
  unfold extFun
  have h' := IsLocalization.sec_spec (nonZeroDivisors R2) f
  set p := IsLocalization.sec (nonZeroDivisors R2) f
  have hs' : (p.2 : R2) ≠ 0 := nonZeroDivisors.ne_zero p.2.2
  have hcross : a * p.2 = p.1 * s :=
    algebraMap_injective (by rw [map_mul, map_mul, ← h, ← h']; ring)
  have hD := congrArg D hcross
  rw [Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul] at hD
  have h1 := congrArg (algebraMap R2 K2) hcross
  have h2 := congrArg (algebraMap R2 K2) hD
  simp only [map_mul, map_add] at h1 h2
  rw [div_eq_div_iff (pow_ne_zero _ (algebraMap_ne_zero hs'))
    (pow_ne_zero _ (algebraMap_ne_zero hs))]
  linear_combination -(algebraMap R2 K2 s * algebraMap R2 K2 p.2) * h2 +
    (algebraMap R2 K2 (D p.2) * algebraMap R2 K2 s +
      algebraMap R2 K2 (D s) * algebraMap R2 K2 p.2) * h1

lemma ratCast_eq (q : ℚ) : algebraMap ℚ K2 q = algebraMap R2 K2 (algebraMap ℚ R2 q) := by
  rw [eq_ratCast (algebraMap ℚ K2)]
  exact (eq_ratCast ((algebraMap R2 K2).comp (algebraMap ℚ R2)) q).symm

/-- The quotient rule, as an additive map. -/
def extAdd (D : Derivation ℚ R2 R2) : K2 →+ K2 where
  toFun := extFun D
  map_zero' := by
    rw [extFun_eq D one_ne_zero (a := 0) (by rw [zero_mul, map_zero])]
    simp
  map_add' f g := by
    obtain ⟨a, s, hs, hf⟩ := exists_rep f
    obtain ⟨b, t, ht, hg⟩ := exists_rep g
    have hs' := algebraMap_ne_zero hs
    have ht' := algebraMap_ne_zero ht
    rw [extFun_eq D hs hf, extFun_eq D ht hg, extFun_eq D (mul_ne_zero hs ht)
      (a := a * t + b * s) (by rw [map_mul, map_add, map_mul, map_mul, ← hf, ← hg]; ring)]
    simp only [Derivation.leibniz, map_add, smul_eq_mul, map_mul]
    field_simp
    ring

/-- The quotient rule is a Leibniz rule. -/
lemma extFun_mul (D : Derivation ℚ R2 R2) (f g : K2) :
    extFun D (f * g) = f * extFun D g + g * extFun D f := by
  obtain ⟨a, s, hs, hf⟩ := exists_rep f
  obtain ⟨b, t, ht, hg⟩ := exists_rep g
  have hs' := algebraMap_ne_zero hs
  have ht' := algebraMap_ne_zero ht
  rw [extFun_eq D hs hf, extFun_eq D ht hg, extFun_eq D (mul_ne_zero hs ht)
    (a := a * b) (by rw [map_mul, map_mul, ← hf, ← hg]; ring)]
  have hf' : f = algebraMap R2 K2 a / algebraMap R2 K2 s := by
    rw [eq_div_iff hs', hf]
  have hg' : g = algebraMap R2 K2 b / algebraMap R2 K2 t := by
    rw [eq_div_iff ht', hg]
  subst hf' hg'
  simp only [Derivation.leibniz, smul_eq_mul, map_mul, map_add]
  field_simp
  ring

lemma extFun_algebraMap (D : Derivation ℚ R2 R2) (a : R2) :
    extFun D (algebraMap R2 K2 a) = algebraMap R2 K2 (D a) := by
  rw [extFun_eq D one_ne_zero (a := a) (by rw [map_one, mul_one])]
  simp

/-- A Leibniz map of `ℚ(x, y)` vanishing on `ℚ[x, y]` vanishes. -/
lemma eq_zero_of_leibniz (D : K2 → K2) (hD : ∀ f g, D (f * g) = f * D g + g * D f)
    (h : ∀ a, D (algebraMap R2 K2 a) = 0) (f : K2) : D f = 0 := by
  obtain ⟨a, s, hs, hf⟩ := exists_rep f
  have := congrArg D hf
  rw [hD, h, h, mul_zero, zero_add] at this
  exact (mul_eq_zero.mp this).resolve_left (algebraMap_ne_zero hs)

/-- `∂ₓ`, `∂ᵧ` on `ℚ(x, y)`. -/
def dK (i : Fin 2) : K2 →+ K2 := extAdd (pderiv i)

lemma dK_mul (i : Fin 2) (f g : K2) : dK i (f * g) = f * dK i g + g * dK i f :=
  extFun_mul _ f g

lemma dK_algebraMap (i : Fin 2) (a : R2) :
    dK i (algebraMap R2 K2 a) = algebraMap R2 K2 (pderiv i a) :=
  extFun_algebraMap _ a

lemma dK_comm (f : K2) : dK 1 (dK 0 f) = dK 0 (dK 1 f) :=
  sub_eq_zero.mp <| eq_zero_of_leibniz (fun f => dK 1 (dK 0 f) - dK 0 (dK 1 f))
    (fun f g => by simp only [dK_mul, map_add]; ring)
    (fun a => by rw [dK_algebraMap, dK_algebraMap, dK_algebraMap, dK_algebraMap, pderiv_comm,
      sub_self]) f

/-- The Darboux bracket on `ℚ(x, y)`. -/
def darbouxKFun (f g : K2) : K2 := dK 0 f * dK 1 g - dK 1 f * dK 0 g

/-- The Darboux Poisson algebra `ℚ(x, y)`, `{x, y} = 1`. -/
def darbouxK : PoissonAlgebra ℚ K2 where
  bracket := LinearMap.mk₂ ℚ darbouxKFun
    (fun f f' g => by simp only [darbouxKFun, map_add]; ring)
    (fun c f g => by
      simp only [darbouxKFun, map_rat_smul, smul_mul_assoc]; exact (smul_sub _ _ _).symm)
    (fun f g g' => by simp only [darbouxKFun, map_add]; ring)
    (fun c f g => by
      simp only [darbouxKFun, map_rat_smul, mul_smul_comm]; exact (smul_sub _ _ _).symm)
  bracket_self f := by simp only [LinearMap.mk₂_apply, darbouxKFun]; ring
  leibniz f g h := by
    simp only [LinearMap.mk₂_apply, darbouxKFun, dK_mul]; ring
  jacobi f g h := by
    simp only [LinearMap.mk₂_apply, darbouxKFun]
    simp only [dK_mul, map_sub, dK_comm]
    ring

lemma darbouxK_bracket (f g : K2) :
    darbouxK.bracket f g = dK 0 f * dK 1 g - dK 1 f * dK 0 g := rfl

/-- `D (a / s) · s² = D a · s − a · D s`. -/
lemma dK_mul_sq {f : K2} {a s : R2} (h : f * algebraMap R2 K2 s = algebraMap R2 K2 a)
    (i : Fin 2) : dK i f * algebraMap R2 K2 s ^ 2 =
      algebraMap R2 K2 (pderiv i a) * algebraMap R2 K2 s -
        algebraMap R2 K2 a * algebraMap R2 K2 (pderiv i s) := by
  have := congrArg (dK i) h
  rw [dK_mul, dK_algebraMap, dK_algebraMap] at this
  linear_combination algebraMap R2 K2 s * this - algebraMap R2 K2 (pderiv i s) * h

/-- The numerator of `{a / s, b / t}` over `s² t²`. -/
def bracketNum (a s b t : R2) : R2 :=
  (pderiv 0 a * s - a * pderiv 0 s) * (pderiv 1 b * t - b * pderiv 1 t) -
    (pderiv 1 a * s - a * pderiv 1 s) * (pderiv 0 b * t - b * pderiv 0 t)

lemma darbouxK_mul {f g : K2} {a s b t : R2} (hf : f * algebraMap R2 K2 s = algebraMap R2 K2 a)
    (hg : g * algebraMap R2 K2 t = algebraMap R2 K2 b) :
    darbouxK.bracket f g * algebraMap R2 K2 (s ^ 2 * t ^ 2) =
      algebraMap R2 K2 (bracketNum a s b t) := by
  have h00 := dK_mul_sq hf 0
  have h10 := dK_mul_sq hf 1
  have h01 := dK_mul_sq hg 0
  have h11 := dK_mul_sq hg 1
  rw [darbouxK_bracket, bracketNum]
  simp only [map_sub, map_mul, map_pow] at h00 h10 h01 h11 ⊢
  linear_combination (dK 1 g * algebraMap R2 K2 t ^ 2) * h00 +
    (algebraMap R2 K2 (pderiv 0 a) * algebraMap R2 K2 s -
      algebraMap R2 K2 a * algebraMap R2 K2 (pderiv 0 s)) * h11 -
    (dK 0 g * algebraMap R2 K2 t ^ 2) * h10 -
    (algebraMap R2 K2 (pderiv 1 a) * algebraMap R2 K2 s -
      algebraMap R2 K2 a * algebraMap R2 K2 (pderiv 1 s)) * h01

/-- `Spec ℚ[x, y]`. -/
abbrev X2 : TopCat.{0} := TopCat.of (PrimeSpectrum R2)

open CategoryTheory Opposite TopologicalSpace TopCat

/-- A function `U → ℚ(x, y)` is a fraction `a / s` with `s ∉ 𝔭` at every `𝔭 ∈ U`. -/
def isFractionPrelocal : PrelocalPredicate fun _ : X2 => K2 where
  pred {U} f := ∃ a s : R2, ∀ x : U, s ∉ x.1.asIdeal ∧ f x * algebraMap R2 K2 s = algebraMap R2 K2 a
  res := by
    rintro V U i f ⟨a, s, w⟩
    exact ⟨a, s, fun x => w ⟨x.1, i.le x.2⟩⟩

/-- Being locally a fraction. -/
def isLocallyFraction : LocalPredicate fun _ : X2 => K2 :=
  isFractionPrelocal.sheafify

lemma mul_notMem {x : X2} {s t : R2} (hs : s ∉ x.asIdeal) (ht : t ∉ x.asIdeal) :
    s * t ∉ x.asIdeal :=
  x.asIdeal.primeCompl.mul_mem hs ht

/-- The sections of the structure sheaf over `U`, a `ℚ`-subalgebra of `U → ℚ(x, y)`. -/
def sections (U : Opens X2) : Subalgebra ℚ (U → K2) where
  carrier := {f | isLocallyFraction.pred f}
  mul_mem' {f g} hf hg x := by
    obtain ⟨V₁, m₁, i₁, a, s, w₁⟩ := hf x
    obtain ⟨V₂, m₂, i₂, b, t, w₂⟩ := hg x
    refine ⟨V₁ ⊓ V₂, ⟨m₁, m₂⟩, Opens.infLELeft _ _ ≫ i₁, a * b, s * t, fun y => ⟨?_, ?_⟩⟩
    · exact mul_notMem (w₁ ⟨y, y.2.1⟩).1 (w₂ ⟨y, y.2.2⟩).1
    · let z : U := ⟨y.1, i₁.le y.2.1⟩
      have h₁ : f z * algebraMap R2 K2 s = algebraMap R2 K2 a := (w₁ ⟨y, y.2.1⟩).2
      have h₂ : g z * algebraMap R2 K2 t = algebraMap R2 K2 b := (w₂ ⟨y, y.2.2⟩).2
      change f z * g z * _ = _
      rw [map_mul, map_mul]
      linear_combination (g z * algebraMap R2 K2 t) * h₁ + algebraMap R2 K2 a * h₂
  add_mem' {f g} hf hg x := by
    obtain ⟨V₁, m₁, i₁, a, s, w₁⟩ := hf x
    obtain ⟨V₂, m₂, i₂, b, t, w₂⟩ := hg x
    refine ⟨V₁ ⊓ V₂, ⟨m₁, m₂⟩, Opens.infLELeft _ _ ≫ i₁, a * t + b * s, s * t,
      fun y => ⟨?_, ?_⟩⟩
    · exact mul_notMem (w₁ ⟨y, y.2.1⟩).1 (w₂ ⟨y, y.2.2⟩).1
    · let z : U := ⟨y.1, i₁.le y.2.1⟩
      have h₁ : f z * algebraMap R2 K2 s = algebraMap R2 K2 a := (w₁ ⟨y, y.2.1⟩).2
      have h₂ : g z * algebraMap R2 K2 t = algebraMap R2 K2 b := (w₂ ⟨y, y.2.2⟩).2
      change (f z + g z) * _ = _
      rw [map_mul, map_add, map_mul, map_mul]
      linear_combination algebraMap R2 K2 t * h₁ + algebraMap R2 K2 s * h₂
  algebraMap_mem' q x := ⟨_, x.2, 𝟙 _, algebraMap ℚ R2 q, 1, fun y =>
    ⟨y.1.isPrime.one_notMem, by
      change algebraMap ℚ K2 q * _ = _
      rw [map_one, mul_one, ratCast_eq]⟩⟩

lemma mem_sections {U : Opens X2} (f : sections U) : isLocallyFraction.pred f.1 := f.2

/-- Restriction of sections along `V ⟶ U`. -/
def restrict {U V : Opens X2} (i : V ⟶ U) : sections U →ₐ[ℚ] sections V where
  toFun f := ⟨fun x => f.1 ⟨x.1, i.le x.2⟩, isLocallyFraction.res i f.1 f.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- The structure presheaf of `Spec ℚ[x, y]`, in commutative `ℚ`-algebras. -/
def presheafO : TopCat.Presheaf (CommAlgCat.{0} ℚ) X2 where
  obj U := CommAlgCat.of ℚ (sections (unop U))
  map i := CommAlgCat.ofHom (restrict i.unop)
  map_id _ := CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)
  map_comp _ _ := CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)

/-- The structure presheaf of `Spec ℚ[x, y]`, in `ℚ`-algebras. -/
def presheafA : TopCat.Presheaf (AlgCat.{0} ℚ) X2 where
  obj U := AlgCat.of ℚ (sections (unop U))
  map i := AlgCat.ofHom (restrict i.unop)
  map_id _ := AlgCat.Hom.ext (AlgHom.ext fun _ => rfl)
  map_comp _ _ := AlgCat.Hom.ext (AlgHom.ext fun _ => rfl)

/-- The underlying type of a commutative `ℚ`-algebra is corepresented by `ℚ[t]`. -/
def coyonedaIsoForget :
    coyoneda.obj (op (CommAlgCat.of ℚ (Polynomial ℚ))) ≅ forget (CommAlgCat.{0} ℚ) :=
  NatIso.ofComponents (fun B => Equiv.toIso
    { toFun := fun f => f.hom Polynomial.X
      invFun := fun b => CommAlgCat.ofHom (Polynomial.aeval b)
      left_inv := fun f => CommAlgCat.hom_ext (Polynomial.algHom_ext (by simp))
      right_inv := fun b => by simp })
    fun f => rfl

instance : Limits.PreservesLimits (forget (CommAlgCat.{0} ℚ)) :=
  Limits.preservesLimits_of_natIso coyonedaIsoForget

/-- `O` has the locally-fraction functions as underlying sets. -/
def presheafOCompForget :
    (subsheafToTypes isLocallyFraction).obj ≅ presheafO ⋙ forget (CommAlgCat.{0} ℚ) :=
  NatIso.ofComponents fun _ => Iso.refl _

/-- `A` has the locally-fraction functions as underlying sets. -/
def presheafACompForget :
    (subsheafToTypes isLocallyFraction).obj ≅ presheafA ⋙ forget (AlgCat.{0} ℚ) :=
  NatIso.ofComponents fun _ => Iso.refl _

/-- The structure sheaf `O` of `Spec ℚ[x, y]`. -/
def sheafO : TopCat.Sheaf (CommAlgCat.{0} ℚ) X2 :=
  ⟨presheafO, (Presheaf.isSheaf_iff_isSheaf_comp (forget _) _).mpr
    (Presheaf.isSheaf_of_iso presheafOCompForget (subsheafToTypes isLocallyFraction).property)⟩

/-- The structure sheaf of `Spec ℚ[x, y]`, as a sheaf of `ℚ`-algebras `A`. -/
def sheafA : TopCat.Sheaf (AlgCat.{0} ℚ) X2 :=
  ⟨presheafA, (Presheaf.isSheaf_iff_isSheaf_comp (forget _) _).mpr
    (Presheaf.isSheaf_of_iso presheafACompForget (subsheafToTypes isLocallyFraction).property)⟩

/-- The Darboux bracket of two sections, pointwise. -/
def bracketSections (U : Opens X2) (f g : sections U) : sections U :=
  ⟨fun x => darbouxK.bracket (f.1 x) (g.1 x), fun x => by
    obtain ⟨V₁, m₁, i₁, a, s, w₁⟩ := mem_sections f x
    obtain ⟨V₂, m₂, i₂, b, t, w₂⟩ := mem_sections g x
    refine ⟨V₁ ⊓ V₂, ⟨m₁, m₂⟩, Opens.infLELeft _ _ ≫ i₁, bracketNum a s b t, s ^ 2 * t ^ 2,
      fun y => ⟨?_, darbouxK_mul (w₁ ⟨y, y.2.1⟩).2 (w₂ ⟨y, y.2.2⟩).2⟩⟩
    rw [pow_two, pow_two]
    exact mul_notMem (mul_notMem (w₁ ⟨y, y.2.1⟩).1 (w₁ ⟨y, y.2.1⟩).1)
      (mul_notMem (w₂ ⟨y, y.2.2⟩).1 (w₂ ⟨y, y.2.2⟩).1)⟩

/-- The Darboux Poisson bracket on the sections of `O` over `U`. -/
def poissonSections (U : Opens X2) : PoissonAlgebra ℚ (sections U) where
  bracket := LinearMap.mk₂ ℚ (bracketSections U)
    (fun f f' g => Subtype.ext <| funext fun x => by
      change darbouxK.bracket (f.1 x + f'.1 x) (g.1 x) = _
      rw [map_add, LinearMap.add_apply]; rfl)
    (fun c f g => Subtype.ext <| funext fun x => by
      change darbouxK.bracket (c • f.1 x) (g.1 x) = _
      rw [darbouxK.bracket.map_smul₂]; rfl)
    (fun f g g' => Subtype.ext <| funext fun x => by
      change darbouxK.bracket (f.1 x) (g.1 x + g'.1 x) = _
      rw [map_add]; rfl)
    (fun c f g => Subtype.ext <| funext fun x => by
      change darbouxK.bracket (f.1 x) (c • g.1 x) = _
      rw [(darbouxK.bracket _).map_smul]; rfl)
  bracket_self f := Subtype.ext <| funext fun x => darbouxK.bracket_self (f.1 x)
  jacobi f g h := Subtype.ext <| funext fun x => darbouxK.jacobi (f.1 x) (g.1 x) (h.1 x)
  leibniz f g h := Subtype.ext <| funext fun x => darbouxK.leibniz (f.1 x) (g.1 x) (h.1 x)

lemma poissonSections_bracket_apply (U : Opens X2) (f g : sections U) (x : U) :
    ((poissonSections U).bracket f g).1 x = darbouxK.bracket (f.1 x) (g.1 x) := rfl

/-- The Darboux bracket on the sections of the sheaf `O`. -/
def darbouxSheafBracket (U : (Opens X2)ᵒᵖ) : PoissonAlgebra ℚ (sheafO.obj.obj U) :=
  poissonSections (unop U)

/-- The Darboux bracket commutes with restriction. -/
theorem darbouxSheafBracket_map {U V : (Opens X2)ᵒᵖ} (i : U ⟶ V) (f g : sheafO.obj.obj U) :
    (sheafO.obj.map i).hom ((darbouxSheafBracket U).bracket f g) =
      (darbouxSheafBracket V).bracket ((sheafO.obj.map i).hom f) ((sheafO.obj.map i).hom g) :=
  rfl

/-- The structure sheaf of the Darboux plane `Spec ℚ[x, y]` (`{x, y} = 1`), a sheaf Poisson
order over itself: on every open `U`, `(O(U), O(U), id, {·, ·})` is a Poisson order, and the
Darboux bracket commutes with restriction. The bracket is symplectic (`{x, y} = 1`, see
`darbouxPO_bracket_X`). -/
def darbouxPO (U : (Opens X2)ᵒᵖ) :
    PoissonOrder (darbouxSheafBracket U) (sheafA.obj.obj U) :=
  { toAlgHom := AlgHom.id ℚ (sections (unop U))
    injective := Function.injective_id
    commute := fun z a => Commute.all (S := sections (unop U)) z a
    finite := ⟨{1}, fun a => ⟨fun _ => a, by rw [Finset.sum_singleton, mul_one]; rfl⟩⟩
    derivation := (poissonSections (unop U)).bracket
    derivation_mul := (poissonSections (unop U)).leibniz
    derivation_toAlgHom := fun _ _ => rfl }

/-- The embeddings of the functions commute with restriction. -/
theorem darbouxPO_map_toAlgHom {U V : (Opens X2)ᵒᵖ} (i : U ⟶ V) (f : sheafO.obj.obj U) :
    (sheafA.obj.map i).hom ((darbouxPO U).toAlgHom f) =
      (darbouxPO V).toAlgHom ((sheafO.obj.map i).hom f) :=
  rfl

/-- The derivations commute with restriction. -/
theorem darbouxPO_map_derivation {U V : (Opens X2)ᵒᵖ} (i : U ⟶ V) (f : sheafO.obj.obj U)
    (a : sheafA.obj.obj U) :
    (sheafA.obj.map i).hom ((darbouxPO U).derivation f a) =
      (darbouxPO V).derivation ((sheafO.obj.map i).hom f) ((sheafA.obj.map i).hom a) :=
  rfl

/-- The global section `a ∈ ℚ[x, y]` of `O`. -/
def globalSection (a : R2) : sections ⊤ :=
  ⟨fun _ => algebraMap R2 K2 a, fun x => ⟨⊤, x.2, 𝟙 _, a, 1, fun y =>
    ⟨y.1.isPrime.one_notMem, by rw [map_one, mul_one]⟩⟩⟩

/-- Non-degeneracy: on global sections, `{x, y} = 1`. -/
theorem darbouxPO_bracket_X :
    (darbouxSheafBracket (op ⊤)).bracket (globalSection (X 0)) (globalSection (X 1)) = 1 := by
  change (poissonSections ⊤).bracket (globalSection (X 0)) (globalSection (X 1)) = 1
  refine Subtype.ext (funext fun x => (poissonSections_bracket_apply _ _ _ x).trans ?_)
  change darbouxK.bracket (algebraMap R2 K2 (X 0)) (algebraMap R2 K2 (X 1)) = 1
  rw [darbouxK_bracket, dK_algebraMap, dK_algebraMap, dK_algebraMap, dK_algebraMap]
  simp [pderiv_X]

end QT.Witnesses.Skein.PoissonOrder.Completion
