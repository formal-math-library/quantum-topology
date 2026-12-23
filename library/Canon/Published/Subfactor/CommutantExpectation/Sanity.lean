import Canon.Published.Subfactor.CommutantExpectation
import Canon.Subfactor.TowerBasis.Sanity
import Canon.Lemmas.Subfactor.TowerExtremal
import Mathlib

/-!
# Tests for the conditional expectation between the commutants of two levels

Let `E` be the map `commutantExpectation h i hb` of the commutant of the level `T i` of a Jones
tower into the commutant of `T (i + 1)`.

* It is unital, fixes the commutant of `T (i + 1)`, is a map of bimodules over it, respects the star
  and sends `star x * x` to a sum of elements `star y * y`. It is the same for every basis.
* It sends the Jones projection `e (i + 1)` to `[M : N]⁻¹`, and relative commutants `(T i)' ∩ T n`
  to `(T (i + 1))' ∩ T n`.
* For an extremal inclusion it is, at `i = 0`, the conditional expectation of `(T 0)' ∩ T n` onto
  `(T 1)' ∩ T n` that preserves the trace of the tower.
* For a tower of von Neumann algebras on a Hilbert space on which the trace of `T (i + 1)` is the
  state of a cyclic vector, it is the conditional expectation of the commutant of `T i` onto that of
  `T (i + 1)` that preserves the trace of the commutant of `T i`.
* Example: for the subfactor of index two of the affine group of the rational line, with the
  translation operator `s` of `x ↦ -x`, it is `x ↦ (x + s * x * star s) / 2`.
-/

namespace Published.Subfactor

namespace CommutantExpectationSanity

open _root_.Subfactor

universe u

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}
  {i : ℕ} {ι : Type*} [Fintype ι] {b : ι → T (i + 1)}

/-- The inverse of the index is the trace of the first Jones projection. -/
theorem inv_toReal_jonesIndex (h : IsJonesTower N M T e tr) :
    ((VonNeumannAlgebra.jonesIndex N M).toReal⁻¹ : ℂ) = tr (e 1) := by
  obtain ⟨r, hr, hre⟩ := h.isAlgebraic.exists_tau_pos
  rw [h.jonesIndex_eq, hre, Complex.ofReal_re, ENNReal.toReal_ofReal (inv_nonneg.2 hr.le)]
  simp

/-- The commutants of the levels decrease. -/
theorem centralizer_succ_le (h : IsJonesTower N M T e tr) (i : ℕ) :
    StarSubalgebra.centralizer ℂ (T (i + 1) : Set B) ≤
      StarSubalgebra.centralizer ℂ (T i : Set B) :=
  StarSubalgebra.centralizer_le ℂ _ _ (h.level_le_succ i)

/-- The value of the map, in terms of the trace of the first Jones projection. -/
theorem coe_commutantExpectation (h : IsJonesTower N M T e tr)
    (hb : ∑ k, (b k : B) * e (i + 1) * star (b k : B) = 1)
    (x : StarSubalgebra.centralizer ℂ (T i : Set B)) :
    (commutantExpectation h i hb x : B) =
      tr (e 1) • ∑ k, (b k : B) * (x : B) * star (b k : B) := by
  rw [← inv_toReal_jonesIndex h]
  rfl

/-- The sum of the products `b k * star (b k)` over a basis is the index. -/
theorem smul_sum_mul_star (h : IsJonesTower N M T e tr)
    (hb : ∑ k, (b k : B) * e (i + 1) * star (b k : B) = 1) :
    tr (e 1) • ∑ k, (b k : B) * star (b k : B) = 1 := by
  have ha := h.isAlgebraic
  have hmem : ∑ k, (b k : B) * star (b k : B) ∈ T (i + 1) :=
    sum_mem fun k _ => mul_mem (b k).2 (star_mem (b k).2)
  refine sub_eq_zero.1 (ha.eq_zero_of_mul_e (i + 1) (sub_mem ((T (i + 2)).smul_mem
    (ha.mono (i + 1) hmem) _) (one_mem _)) ?_)
  rw [sub_mul, one_mul, sub_eq_zero]
  have h1 := congrArg (fun x => e (i + 2) * x * e (i + 2)) hb
  simp only [mul_one, ha.e_mul_self (i + 1), Finset.mul_sum, Finset.sum_mul] at h1
  rw [smul_mul_assoc, Finset.sum_mul, Finset.smul_sum]
  refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) h1
  calc tr (e 1) • ((b k : B) * star (b k : B) * e (i + 2))
      = (b k : B) * (tr (e 1) • e (i + 2)) * star (b k : B) := by
        rw [mul_assoc, ← ha.e_commute (i + 1) (star_mem (b k).2)]
        simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
    _ = (b k : B) * (e (i + 2) * e (i + 1) * e (i + 2)) * star (b k : B) := by
        rw [ha.e_succ_mul_e_mul_e_succ i]
    _ = ((b k : B) * e (i + 2)) * e (i + 1) * (e (i + 2) * star (b k : B)) := by
        simp only [mul_assoc]
    _ = e (i + 2) * ((b k : B) * e (i + 1) * star (b k : B)) * e (i + 2) := by
        rw [← ha.e_commute (i + 1) (b k).2, ha.e_commute (i + 1) (star_mem (b k).2)]
        simp only [mul_assoc]

/-- **Projection.** The map fixes the commutant of `T (i + 1)`. -/
theorem commutantExpectation_eq_self (h : IsJonesTower N M T e tr)
    (hb : ∑ k, (b k : B) * e (i + 1) * star (b k : B) = 1) {x : B}
    (hx : x ∈ StarSubalgebra.centralizer ℂ (T (i + 1) : Set B)) :
    commutantExpectation h i hb ⟨x, centralizer_succ_le h i hx⟩ = ⟨x, hx⟩ := by
  refine Subtype.ext ?_
  have h1 : ∀ k, (b k : B) * x = x * b k := fun k =>
    ((StarSubalgebra.mem_centralizer_iff ℂ).1 hx _ (b k).2).1
  have h2 : ∀ k, (b k : B) * x * star (b k : B) = x * (b k * star (b k : B)) := fun k => by
    rw [h1, mul_assoc]
  rw [coe_commutantExpectation, Finset.sum_congr rfl fun k _ => h2 k, ← Finset.mul_sum,
    ← mul_smul_comm, smul_sum_mul_star h hb, mul_one]

/-- **Unit.** The unit is sent to the unit. -/
theorem commutantExpectation_one (h : IsJonesTower N M T e tr)
    (hb : ∑ k, (b k : B) * e (i + 1) * star (b k : B) = 1) : commutantExpectation h i hb 1 = 1 :=
  commutantExpectation_eq_self h hb (one_mem _)

/-- **Bimodule map.** For `a` and `c` in the commutant of `T (i + 1)` and `x` in that of `T i`, the
product `a * x * c` is sent to `a * E x * c`. -/
theorem commutantExpectation_mul_mul (h : IsJonesTower N M T e tr)
    (hb : ∑ k, (b k : B) * e (i + 1) * star (b k : B) = 1)
    (a c : StarSubalgebra.centralizer ℂ (T (i + 1) : Set B))
    (x : StarSubalgebra.centralizer ℂ (T i : Set B)) :
    commutantExpectation h i hb
        (⟨a, centralizer_succ_le h i a.2⟩ * x * ⟨c, centralizer_succ_le h i c.2⟩) =
      a * commutantExpectation h i hb x * c := by
  refine Subtype.ext ?_
  have h1 : ∀ k, (b k : B) * a = a * b k := fun k =>
    ((StarSubalgebra.mem_centralizer_iff ℂ).1 a.2 _ (b k).2).1
  have h2 : ∀ k, star (b k : B) * c = c * star (b k : B) := fun k =>
    ((StarSubalgebra.mem_centralizer_iff ℂ).1 c.2 _ (b k).2).2
  simp only [coe_commutantExpectation, MulMemClass.coe_mul, mul_smul_comm, smul_mul_assoc,
    Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  calc (b k : B) * (a * x * c) * star (b k : B) = (b k * a) * x * (c * star (b k : B)) := by
        simp only [mul_assoc]
    _ = a * (b k * x * star (b k : B)) * c := by
        rw [h1, ← h2]
        simp only [mul_assoc]

/-- **Star.** The map respects the star. -/
theorem commutantExpectation_star (h : IsJonesTower N M T e tr)
    (hb : ∑ k, (b k : B) * e (i + 1) * star (b k : B) = 1)
    (x : StarSubalgebra.centralizer ℂ (T i : Set B)) :
    commutantExpectation h i hb (star x) = star (commutantExpectation h i hb x) := by
  obtain ⟨r, -, hre⟩ := h.isAlgebraic.exists_tau_pos
  refine Subtype.ext ?_
  simp [coe_commutantExpectation, hre, mul_assoc]

/-- **Positivity.** The element `star x * x` is sent to a finite sum of elements `star y * y`. -/
theorem exists_commutantExpectation_star_mul_self (h : IsJonesTower N M T e tr)
    (hb : ∑ k, (b k : B) * e (i + 1) * star (b k : B) = 1)
    (x : StarSubalgebra.centralizer ℂ (T i : Set B)) :
    ∃ y : ι → B, (commutantExpectation h i hb (star x * x) : B) = ∑ k, star (y k) * y k := by
  obtain ⟨r, hr, hre⟩ := h.isAlgebraic.exists_tau_pos
  refine ⟨fun k => ((√r : ℝ) : ℂ) • ((x : B) * star (b k : B)), ?_⟩
  rw [coe_commutantExpectation, hre, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [smul_smul, Real.mul_self_sqrt hr.le, mul_assoc]

/-- **Any basis.** The map is the same for any two bases of `T (i + 1)` over `T i`. -/
theorem commutantExpectation_eq (h : IsJonesTower N M T e tr)
    (hb : ∑ k, (b k : B) * e (i + 1) * star (b k : B) = 1) {κ : Type*} [Fintype κ]
    {c : κ → T (i + 1)} (hc : ∑ k, (c k : B) * e (i + 1) * star (c k : B) = 1) :
    commutantExpectation h i hb = commutantExpectation h i hc := by
  refine LinearMap.ext fun x => Subtype.ext ?_
  rw [coe_commutantExpectation, coe_commutantExpectation,
    sum_mul_mul_eq_sum_mul_mul h.isAlgebraic i (fun k => (b k).2) (fun k => star_mem (b k).2)
    (fun k => (c k).2) (fun k => star_mem (c k).2) hb hc x.2]

/-- **Value.** The Jones projection `e (i + 1)` commutes with `T i` and is sent to the inverse of
the index. -/
theorem commutantExpectation_e (h : IsJonesTower N M T e tr)
    (hb : ∑ k, (b k : B) * e (i + 1) * star (b k : B) = 1)
    (he : e (i + 1) ∈ StarSubalgebra.centralizer ℂ (T i : Set B)) :
    (commutantExpectation h i hb ⟨e (i + 1), he⟩ : B) =
      ((VonNeumannAlgebra.jonesIndex N M).toReal⁻¹ : ℂ) • (1 : B) := by
  simp [commutantExpectation, hb]

/-- **Relative commutants.** For `i < n` the relative commutant `(T i)' ∩ T n` is sent to
`(T (i + 1))' ∩ T n`. -/
theorem commutantExpectation_mem_relativeCommutant (h : IsJonesTower N M T e tr)
    (hb : ∑ k, (b k : B) * e (i + 1) * star (b k : B) = 1) {n : ℕ} (hn : i < n) {x : B}
    (hx : x ∈ relativeCommutant (T i) (T n)) :
    (commutantExpectation h i hb ⟨x, (StarSubalgebra.mem_inf.1 hx).1⟩ : B) ∈
      relativeCommutant (T (i + 1)) (T n) := by
  have hle : T (i + 1) ≤ T n := h.isAlgebraic.mono_le hn
  exact StarSubalgebra.mem_inf.2 ⟨Subtype.prop _, (T n).smul_mem (sum_mem fun k _ =>
    mul_mem (mul_mem (hle (b k).2) (StarSubalgebra.mem_inf.1 hx).2) (hle (star_mem (b k).2))) _⟩

/-- The trace of the sum `∑ k, b k * w * star (b k)` for an extremal inclusion and `w` in
`(T 0)' ∩ T (n + 1)`. -/
theorem tr_sum_mul_mul_star (h : IsJonesTower N M T e tr) (hext : IsExtremal N M)
    {b : ι → T (0 + 1)} (hb : ∑ k, (b k : B) * e (0 + 1) * star (b k : B) = 1) (n : ℕ) :
    ∀ w ∈ relativeCommutant (T 0) (T (n + 1)),
      tr (∑ k, (b k : B) * w * star (b k : B)) = (tr (e 1))⁻¹ * tr w := by
  have ha := h.isAlgebraic
  induction n with
  | zero =>
    intro w hw
    obtain ⟨m, a, c, ⟨ha1, hc1, hac⟩, hsum⟩ :=
      Tower.exists_isBasisPair_of_isExtremal h hext
    rw [sum_mul_mul_eq_sum_mul_mul ha 0 (fun k => (b k).2) (fun k => star_mem (b k).2) ha1 hc1 hb
      hac (StarSubalgebra.mem_inf.1 hw).1, hsum w hw, map_smul, ha.tr_one, smul_eq_mul, mul_one]
  | succ n ih =>
    intro w hw
    obtain ⟨hw0, hwn⟩ := StarSubalgebra.mem_inf.1 hw
    obtain ⟨v, hv, hvw, -⟩ := ha.e_mul_mul_e (n + 1) w hwn
    have hle : T (0 + 1) ≤ T (n + 1) := ha.mono_le (by omega)
    have hle0 : T 0 ≤ T (n + 1) := ha.mono_le (by omega)
    have hcomm : ∀ a ∈ T 0, a * v = v * a := fun a ha0 => by
      refine ha.eq_of_tr_mul_eq (mul_mem (hle0 ha0) hv) (mul_mem hv (hle0 ha0)) fun z hz => ?_
      have h1 : a * w = w * a := ((StarSubalgebra.mem_centralizer_iff ℂ).1 hw0 a ha0).1
      have han : a ∈ T (n + 2) := ha.mono (n + 1) (hle0 ha0)
      calc tr (a * v * z) = tr (v * (z * a)) := by
            rw [mul_assoc, ha.tr_mul_comm (n + 1) a (hle0 ha0) _ (mul_mem hv hz), mul_assoc]
        _ = tr (w * (z * a)) := hvw _ (mul_mem hz (hle0 ha0))
        _ = tr (a * w * z) := by
            rw [← mul_assoc, mul_assoc a,
              ha.tr_mul_comm (n + 2) a han _ (mul_mem hwn (ha.mono (n + 1) hz))]
        _ = tr (w * (a * z)) := by rw [h1, mul_assoc]
        _ = tr (v * (a * z)) := (hvw _ (mul_mem (hle0 ha0) hz)).symm
        _ = tr (v * a * z) := by rw [mul_assoc]
    have hv' : v ∈ relativeCommutant (T 0) (T (n + 1)) := StarSubalgebra.mem_inf.2
      ⟨(StarSubalgebra.mem_centralizer_iff ℂ).2 fun a ha0 => ⟨hcomm a ha0, hcomm _ (star_mem ha0)⟩,
        hv⟩
    have hvw1 : tr v = tr w := by simpa using hvw 1 (one_mem _)
    rw [← hvw1, ← ih v hv', map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hbk : (b k : B) ∈ T (n + 1) := hle (b k).2
    rw [mul_assoc, ha.tr_mul_comm (n + 2) _ (ha.mono (n + 1) hbk) _
      (mul_mem hwn (ha.mono (n + 1) (star_mem hbk))), mul_assoc,
      ← hvw _ (mul_mem (star_mem hbk) hbk), mul_assoc, ha.tr_mul_comm (n + 1) _ hbk _
      (mul_mem hv (star_mem hbk)), mul_assoc]

open Classical in
/-- **Extremal inclusions.** For an extremal inclusion and `n ≥ 1` the map is, at `i = 0`, the
conditional expectation of `(T 0)' ∩ T n` onto `(T 1)' ∩ T n` that preserves the trace. -/
theorem isTraceExpectation_commutantExpectation (h : IsJonesTower N M T e tr)
    (hext : IsExtremal N M) {b : ι → T (0 + 1)}
    (hb : ∑ k, (b k : B) * e (0 + 1) * star (b k : B) = 1) (n : ℕ) :
    IsTraceExpectation tr (relativeCommutant (T 1) (T (n + 1)))
      (relativeCommutant (T 0) (T (n + 1)))
      (fun x => if hx : x ∈ StarSubalgebra.centralizer ℂ (T 0 : Set B) then
        commutantExpectation h 0 hb ⟨x, hx⟩ else 0) := by
  have ha := h.isAlgebraic
  have hle : relativeCommutant (T 1) (T (n + 1)) ≤ relativeCommutant (T 0) (T (n + 1)) :=
    inf_le_inf_right _ (centralizer_succ_le h 0)
  refine ⟨hle, fun x hx => ?_, fun a ha' c hc => ha.tr_mul_comm (n + 1) a
    (StarSubalgebra.mem_inf.1 ha').2 c (StarSubalgebra.mem_inf.1 hc).2, fun y hy hy0 =>
      ha.tr_star_mul_self_pos (n + 1) y (StarSubalgebra.mem_inf.1 hy).2 hy0⟩
  have hx0 := (StarSubalgebra.mem_inf.1 hx).1
  rw [dif_pos hx0]
  refine ⟨commutantExpectation_mem_relativeCommutant h hb n.succ_pos hx, fun z hz => ?_⟩
  have hz0 := (StarSubalgebra.mem_inf.1 hz).1
  have h1 := congrArg Subtype.val (commutantExpectation_mul_mul h hb ⟨z, hz0⟩ 1 ⟨x, hx0⟩)
  have h2 : z * (commutantExpectation h 0 hb ⟨x, hx0⟩ : B) =
      tr (e 1) • ∑ k, (b k : B) * (z * x) * star (b k : B) := by
    rw [coe_commutantExpectation] at h1
    simpa using h1.symm
  rw [h2, map_smul, tr_sum_mul_mul_star h hext hb n _ (mul_mem (hle hz) hx), smul_eq_mul,
    mul_inv_cancel_left₀ ha.tau_ne_zero]

section OnSpace

variable {L : ℕ → VonNeumannAlgebra H} {p : ℕ → H →L[ℂ] H} {φ : (H →L[ℂ] H) →ₗ[ℂ] ℂ}

/-- A family in the level `L (i + 1)` of a tower on a Hilbert space is a basis over `L i`, in the
form with the Jones projection, exactly when it is a Pimsner–Popa basis. -/
theorem sum_mul_mul_star_eq_one_iff (h : IsJonesTowerOn N M L p φ) {E : (H →L[ℂ] H) → (H →L[ℂ] H)}
    (hE : IsConditionalExpectation (L i) (L (i + 1)) (fun x => φ x) E)
    (b : ι → (L (i + 1)).toStarSubalgebra) :
    ∑ k, (b k : H →L[ℂ] H) * p (i + 1) * star (b k : H →L[ℂ] H) = 1 ↔
      IsPimsnerPopaBasis (L i) (L (i + 1)) (fun x => φ x) E fun k => (b k : H →L[ℂ] H) := by
  have hfac := JonesTowerSanity.isIIOneFactor_level_of_isTrace h.1 h.2.2.2
  have hiff := h.1.isAlgebraic.isQuasiBasis_iff_sum_mul_e_mul_star i hE
    (b := fun k => (b k : H →L[ℂ] H))
  refine ⟨fun hb =>
      (hiff.2 ⟨fun k => (b k).2, hb⟩).isPimsnerPopaBasis (hfac i) (hfac (i + 1)) ?_ hE,
    fun hb => (hiff.1 hb.isQuasiBasis).2⟩
  rw [(JonesTowerSanity.isJonesTower_restart h.1 h.2.2.2 i).1]
  exact h.1.index_ne_top

/-- **Formula (4.1.5) of Jones at every level.** In a tower of von Neumann algebras on a Hilbert
space, let the trace of `L (i + 1)` be the state of a vector `Ω` with `L (i + 1) Ω` dense. Then the
commutant of `L i` has a trace, and for every trace `σ` of it the map is the conditional expectation
of the commutant of `L i` onto that of `L (i + 1)` that preserves `σ`. -/
theorem exists_isConditionalExpectation_commutant (h : IsJonesTowerOn N M L p φ) {Ω : H}
    (hcyc : Dense {v : H | ∃ x ∈ L (i + 1), x Ω = v})
    (hΩ : ∀ x ∈ L (i + 1), φ x = inner ℂ Ω (x Ω)) {n : ℕ}
    {b : Fin n → (L (i + 1)).toStarSubalgebra}
    (hb : ∑ k, (b k : H →L[ℂ] H) * p (i + 1) * star (b k : H →L[ℂ] H) = 1) :
    (∃ σ, (L i).commutant.IsTrace σ) ∧ ∀ σ, (L i).commutant.IsTrace σ →
      ∃ F, IsConditionalExpectation (L (i + 1)).commutant (L i).commutant σ F ∧
        ∀ x : StarSubalgebra.centralizer ℂ ((L i).toStarSubalgebra : Set (H →L[ℂ] H)),
          F x = commutantExpectation h.1 i hb x := by
  obtain ⟨E, hE, -⟩ := h.1.isAlgebraic.exists_isConditionalExpectation i
  have key := PimsnerPopaSanity.isConditionalExpectation_commutant_of_isPimsnerPopaBasis hcyc hΩ
    ((sum_mul_mul_star_eq_one_iff h hE b).1 hb)
  refine ⟨key.1, fun σ hσ => ⟨_, key.2 σ hσ, fun x => ?_⟩⟩
  rw [(JonesTowerSanity.isJonesTower_restart h.1 h.2.2.2 i).1, Complex.ofReal_inv]
  rfl

/-- For a subfactor of index two with a basis `1`, `s`, the map of the commutant of `N` to that of
`M` is `x ↦ (x + s * x * star s) / 2`; it sends the first Jones projection to `1 / 2`, so it moves
it. -/
theorem exists_commutantExpectation_eq {τ : (H →L[ℂ] H) → ℂ} {E : (H →L[ℂ] H) → (H →L[ℂ] H)}
    {s : H →L[ℂ] H} (hpp : IsPimsnerPopaBasis N M τ E ![1, s])
    (hidx : VonNeumannAlgebra.jonesIndex N M = 2) :
    ∃ (L : ℕ → VonNeumannAlgebra H) (p : ℕ → H →L[ℂ] H) (φ : (H →L[ℂ] H) →ₗ[ℂ] ℂ)
      (h : IsJonesTowerOn N M L p φ) (b : Fin 2 → (L (0 + 1)).toStarSubalgebra)
      (hb : ∑ k, (b k : H →L[ℂ] H) * p (0 + 1) * star (b k : H →L[ℂ] H) = 1)
      (hp : p 1 ∈ StarSubalgebra.centralizer ℂ ((L 0).toStarSubalgebra : Set (H →L[ℂ] H))),
      (∀ x : StarSubalgebra.centralizer ℂ ((L 0).toStarSubalgebra : Set (H →L[ℂ] H)),
        (commutantExpectation h.1 0 hb x : H →L[ℂ] H) =
          (2⁻¹ : ℂ) • ((x : H →L[ℂ] H) + s * x * star s)) ∧
      (commutantExpectation h.1 0 hb ⟨p 1, hp⟩ : H →L[ℂ] H) = (2⁻¹ : ℂ) • (1 : H →L[ℂ] H) ∧
      (commutantExpectation h.1 0 hb ⟨p 1, hp⟩ : H →L[ℂ] H) ≠ p 1 := by
  obtain ⟨L, p, φ, h⟩ := TowerBasisSanity.exists_isJonesTowerOn hpp.isIIOneFactor_left
    hpp.isIIOneFactor_right hpp.le hpp.jonesIndex_ne_top
  obtain ⟨hT, rfl, rfl, htr⟩ := id h
  have h2 := (hT.isAlgebraic.isQuasiBasis_iff_sum_mul_e_mul_star_of_isTrace 0
    hpp.isIIOneFactor_right.1 (htr 1) hpp.isTrace hpp.isConditionalExpectation).1 hpp.isQuasiBasis
  have hτ : ((VonNeumannAlgebra.jonesIndex (L 0) (L 1)).toReal⁻¹ : ℂ) = 2⁻¹ := by
    rw [hidx]
    norm_num
  have he : p 1 ∈ StarSubalgebra.centralizer ℂ ((L 0).toStarSubalgebra : Set (H →L[ℂ] H)) :=
    (StarSubalgebra.mem_centralizer_iff ℂ).2 fun a ha =>
      ⟨(hT.isAlgebraic.e_commute 0 ha).symm, (hT.isAlgebraic.e_commute 0 (star_mem ha)).symm⟩
  have hval := commutantExpectation_e (b := fun k => ⟨_, h2.1 k⟩) h.1 h2.2 he
  rw [hτ] at hval
  refine ⟨L, p, φ, h, fun k => ⟨_, h2.1 k⟩, h2.2, he, fun x => ?_, hval, fun h3 => ?_⟩
  · rw [← hτ]
    simp [commutantExpectation]
  · have h4 : (2⁻¹ : ℂ) • (1 : H →L[ℂ] H) = p 1 := hval.symm.trans h3
    have h5 := hT.isAlgebraic.e_mul_self 0
    rw [zero_add, ← h4, smul_mul_smul_comm, mul_one] at h5
    have h7 := congrArg φ h5
    rw [map_smul, map_smul, hT.isAlgebraic.tr_one] at h7
    norm_num at h7

/-- **Example.** There is a subfactor of index two, with a tower on its Hilbert space and a basis
`1`, `s`, for which the map is `x ↦ (x + s * x * star s) / 2` and sends the first Jones projection
to `1 / 2`: that of the orientation-preserving affine maps of the rational line in all its affine
maps. -/
theorem exists_commutantExpectation_index_two :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (L : ℕ → VonNeumannAlgebra H) (p : ℕ → H →L[ℂ] H)
      (φ : (H →L[ℂ] H) →ₗ[ℂ] ℂ) (h : IsJonesTowerOn N M L p φ)
      (b : Fin 2 → (L (0 + 1)).toStarSubalgebra)
      (hb : ∑ k, (b k : H →L[ℂ] H) * p (0 + 1) * star (b k : H →L[ℂ] H) = 1)
      (hp : p 1 ∈ StarSubalgebra.centralizer ℂ ((L 0).toStarSubalgebra : Set (H →L[ℂ] H)))
      (s : H →L[ℂ] H), VonNeumannAlgebra.jonesIndex N M = 2 ∧
      (∀ x : StarSubalgebra.centralizer ℂ ((L 0).toStarSubalgebra : Set (H →L[ℂ] H)),
        (commutantExpectation h.1 0 hb x : H →L[ℂ] H) =
          (2⁻¹ : ℂ) • ((x : H →L[ℂ] H) + s * x * star s)) ∧
      (commutantExpectation h.1 0 hb ⟨p 1, hp⟩ : H →L[ℂ] H) = (2⁻¹ : ℂ) • (1 : H →L[ℂ] H) ∧
      (commutantExpectation h.1 0 hb ⟨p 1, hp⟩ : H →L[ℂ] H) ≠ p 1 := by
  obtain ⟨-, -, hidx, hpp⟩ := PimsnerPopaSanity.isPimsnerPopaBasis_posAffine
  obtain ⟨L, p, φ, h, b, hb, hp, h1⟩ := exists_commutantExpectation_eq hpp hidx
  exact ⟨_, _, _, _, _, _, L, p, φ, h, b, hb, hp, _, hidx, h1⟩

end OnSpace

end CommutantExpectationSanity

end Published.Subfactor
