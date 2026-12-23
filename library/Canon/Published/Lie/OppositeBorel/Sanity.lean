/-
Tests of the opposite Borel subalgebras of a Lie algebra.
-/
import Canon.Published.Lie.OppositeBorel
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.SolvableLie
import Canon.Lemmas.Lie.Sl2Roots
import Mathlib.Algebra.Lie.Weights.RootSystem
import Mathlib.GroupTheory.CosetCover

/-!
# Tests of opposite Borel subalgebras

The upper and the lower triangular matrices are opposite Borel subalgebras of `𝔰𝔩₂`. In a solvable
Lie algebra only the whole algebra is a Borel subalgebra.

Let `H` be a splitting Cartan subalgebra of a semisimple Lie algebra, and `t` an element of `H` at
which the roots take rational values other than zero.

* The sum `upper t` of `H` and the root spaces of the roots that are positive at `t` is a Borel
  subalgebra.
* `upper t` and `upper t'` are opposite exactly when no root is positive both at `t` and at `t'`. So
  `upper t` is opposite to `upper (-t)`, and not to itself.
* Each semisimple Lie algebra has opposite Borel subalgebras; their sum is the whole Lie algebra, and
  each contains its orthogonal for the Killing form.
-/

namespace Published.Lie.OppositeBorelSanity

open LieAlgebra LieAlgebra.IsKilling LieModule

section

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- To be opposite is a symmetric relation. -/
theorem isOppositeBorelPair_comm {b b' : LieSubalgebra K L} (h : IsOppositeBorelPair b b') :
    IsOppositeBorelPair b' b :=
  ⟨h.2, h.1, inf_comm b b' ▸ h.3⟩

/-- A solvable subalgebra contains no `𝔰𝔩₂`-triple. -/
theorem notMem_of_isSl2Triple [CharZero K] {c : LieSubalgebra K L} (hc : IsSolvable c) {h e f : L}
    (t : IsSl2Triple h e f) (he : e ∈ c) : f ∉ c := by
  intro hf
  have hh : h ∈ c := t.lie_e_f ▸ c.lie_mem he hf
  have key : ∀ k, (⟨h, hh⟩ : c) ∈ derivedSeries K c k ∧ (⟨e, he⟩ : c) ∈ derivedSeries K c k ∧
      (⟨f, hf⟩ : c) ∈ derivedSeries K c k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      rw [derivedSeries_def, derivedSeriesOfIdeal_succ, ← derivedSeries_def]
      refine ⟨?_, ?_, ?_⟩
      · convert LieSubmodule.lie_mem_lie h2 h3
        exact t.lie_e_f.symm
      · have h4 := SMulMemClass.smul_mem (2⁻¹ : K) (LieSubmodule.lie_mem_lie h1 h2)
        convert h4
        show e = (2⁻¹ : K) • ⁅h, e⁆
        rw [t.lie_h_e_smul K, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
      · have h4 := SMulMemClass.smul_mem (-2⁻¹ : K) (LieSubmodule.lie_mem_lie h1 h3)
        convert h4
        show f = (-2⁻¹ : K) • ⁅h, f⁆
        rw [t.lie_lie_smul_f K, smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ two_ne_zero,
          one_smul]
  obtain ⟨k, hk⟩ := IsSolvable.solvable K c
  have := (key k).2.1
  rw [hk, LieSubmodule.mem_bot] at this
  exact t.e_ne_zero (congrArg Subtype.val this)

/-- A subalgebra whose brackets lie in an abelian subspace is solvable. -/
theorem isSolvable_of_lie_mem {c : LieSubalgebra K L} (V : Submodule K L)
    (h1 : ∀ x ∈ c, ∀ y ∈ c, ⁅x, y⁆ ∈ V) (h2 : ∀ x ∈ V, ∀ y ∈ V, ⁅x, y⁆ = 0) : IsSolvable c := by
  have hD : ∀ x ∈ derivedSeries K c 1, (x : L) ∈ V := by
    intro x hx
    have hx' : x ∈ ⁅(⊤ : LieIdeal K c), (⊤ : LieSubmodule K c c)⁆ := hx
    rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx'
    clear hx
    induction hx' using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, -, b, -, rfl⟩ := hy
      exact h1 a a.2 b b.2
    | zero => exact zero_mem V
    | add a b _ _ ha hb => exact add_mem ha hb
    | smul k a _ ha => exact V.smul_mem k ha
  refine IsSolvable.mk (R := K) (k := 2) ?_
  rw [derivedSeries_def, derivedSeriesOfIdeal_succ, ← derivedSeries_def, LieSubmodule.lie_eq_bot_iff]
  exact fun x hx y hy => Subtype.ext (h2 x (hD x hx) y (hD y hy))

open Sl2Chevalley in
/-- **The upper and the lower triangular matrices** of trace zero with two rows are opposite Borel
subalgebras of `𝔰𝔩₂`. -/
theorem isOppositeBorelPair_sl2 : IsOppositeBorelPair (upper ℚ) (lower ℚ) := by
  have ht : IsSl2Triple (h ℚ) (e ℚ) (f ℚ) := (basis ℚ).sl2 ()
  refine ⟨⟨?_, fun c hc hle x hx => ?_⟩, ⟨?_, fun c hc hle x hx => ?_⟩, ?_⟩
  · refine isSolvable_of_lie_mem (strictUpper ℚ).toSubmodule
      (fun x hx y hy => lie_mem_strictUpper ℚ hx hy) fun x hx y hy => ?_
    have hx' := decomp ℚ x
    have hy' := decomp ℚ y
    rw [hx.1, hx.2, zero_smul, zero_smul, zero_add, add_zero] at hx'
    rw [hy.1, hy.2, zero_smul, zero_smul, zero_add, add_zero] at hy'
    rw [hx', hy', smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
  · by_contra hx0
    have hx1 : x.val 1 0 ≠ 0 := hx0
    have he : e ℚ ∈ c := hle (e_val ℚ).2.2
    have hf := sub_mem hx (add_mem (c.smul_mem (x.val 0 1) he)
      (c.smul_mem (x.val 0 0) (hle (h_val ℚ).2.2)))
    nth_rw 1 [decomp ℚ x, add_assoc, add_sub_cancel_right] at hf
    refine notMem_of_isSl2Triple hc ht he ?_
    simpa [smul_smul, inv_mul_cancel₀ hx1] using c.smul_mem (x.val 1 0)⁻¹ hf
  · refine isSolvable_of_lie_mem (strictLower ℚ).toSubmodule
      (fun x hx y hy => lie_mem_strictLower ℚ hx hy) fun x hx y hy => ?_
    have hx' := decomp ℚ x
    have hy' := decomp ℚ y
    rw [hx.1, hx.2, zero_smul, zero_smul, add_zero, add_zero] at hx'
    rw [hy.1, hy.2, zero_smul, zero_smul, add_zero, add_zero] at hy'
    rw [hx', hy', smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
  · by_contra hx0
    have hx1 : x.val 0 1 ≠ 0 := hx0
    have hf : f ℚ ∈ c := hle (f_val ℚ).2.1
    have he := sub_mem hx (add_mem (c.smul_mem (x.val 1 0) hf)
      (c.smul_mem (x.val 0 0) (hle (h_val ℚ).2.1)))
    nth_rw 1 [decomp ℚ x, add_right_comm, add_sub_cancel_left] at he
    refine notMem_of_isSl2Triple hc ht ?_ hf
    simpa [smul_smul, inv_mul_cancel₀ hx1] using c.smul_mem (x.val 0 1)⁻¹ he
  · have h1 : upper ℚ ⊓ lower ℚ = cartan ℚ := by
      ext x
      rw [mem_cartan_iff]
      exact and_comm
    rw [h1]
    infer_instance

/-- Opposite Borel subalgebras of a solvable Lie algebra are the whole algebra. -/
theorem eq_top_of_isSolvable {K L : Type} [Field K] [LieRing L] [LieAlgebra K L] (hL : IsSolvable L)
    {b b' : LieSubalgebra K L} (h : IsOppositeBorelPair b b') : b = ⊤ ∧ b' = ⊤ := by
  have htop : IsSolvable (⊤ : LieSubalgebra K L) :=
    (LieAlgebra.solvable_iff_equiv_solvable LieSubalgebra.topEquiv).2 hL
  exact ⟨top_le_iff.1 (h.1.2 htop le_top), top_le_iff.1 (h.2.2 htop le_top)⟩

end

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] {H : LieSubalgebra K L}
  [LieRing.IsNilpotent H]

/-- The sum of the weight spaces of the weights whose value at `t` is rational and not negative. -/
def upper (t : H) : LieSubalgebra K L where
  __ := (⨆ χ, ⨆ (_ : χ ∈ {χ : H → K | ∃ q : ℚ, 0 ≤ q ∧ χ t = q}), rootSpace H χ :
    LieSubmodule K H L).toSubmodule
  lie_mem' := by
    intro x y hx hy
    exact mem_biSup_genWeightSpace_of (by
      rintro χ ⟨p, hp, hχ⟩ ψ ⟨q, hq, hψ⟩
      exact ⟨p + q, add_nonneg hp hq, by simp [hχ, hψ]⟩) hx hy

/-- The value of every root at `t` is rational and not zero. -/
def IsRegular (t : H) : Prop :=
  ∀ α : Weight K H L, α.IsNonZero → ∃ q : ℚ, q ≠ 0 ∧ α t = q

theorem mem_upper {t : H} {χ : H → K} {q : ℚ} (hq : 0 ≤ q) (h : χ t = q) {x : L}
    (hx : x ∈ rootSpace H χ) : x ∈ upper t :=
  LieSubmodule.mem_iSup_of_mem χ (LieSubmodule.mem_iSup_of_mem ⟨q, hq, h⟩ hx)

theorem upper_induction {t : H} {p : L → Prop}
    (h : ∀ (χ : H → K) (q : ℚ) (x : L), 0 ≤ q → χ t = q → x ∈ rootSpace H χ → p x)
    (hadd : ∀ x y, p x → p y → p (x + y)) {x : L} (hx : x ∈ upper t) : p x := by
  have h0 : p 0 := h 0 0 0 le_rfl (by simp) (zero_mem _)
  have hx' : x ∈ ⨆ χ, ⨆ (_ : χ ∈ {χ : H → K | ∃ q : ℚ, 0 ≤ q ∧ χ t = q}), rootSpace H χ := hx
  clear hx
  induction hx' using LieSubmodule.iSup_induction' with
  | zero => exact h0
  | add x y _ _ hx hy => exact hadd x y hx hy
  | mem χ x hx =>
    by_cases hχ : ∃ q : ℚ, 0 ≤ q ∧ χ t = q
    · obtain ⟨q, hq, hn⟩ := hχ
      exact h χ q x hq hn (by simpa [show ∃ q : ℚ, 0 ≤ q ∧ χ t = q from ⟨q, hq, hn⟩] using hx)
    · obtain rfl : x = 0 := by simpa [hχ] using hx
      exact h0

variable [FiniteDimensional K L] [H.IsCartanSubalgebra]

/-- A root vector of a weight that vanishes at a regular element lies in the Cartan subalgebra. -/
theorem mem_of_apply_eq_zero {t : H} (ht : IsRegular t) {χ : H → K} {x : L} (h0 : χ t = 0)
    (hx : x ∈ rootSpace H χ) : x ∈ H := by
  by_cases hx0 : x = 0
  · exact hx0 ▸ zero_mem _
  let α : Weight K H L := ⟨χ, fun h => hx0 (by
    have hx' : x ∈ genWeightSpace L χ := hx
    rwa [h, LieSubmodule.mem_bot] at hx')⟩
  by_cases hα : α.IsZero
  · have h1 : χ = 0 := hα
    rw [h1, rootSpace_zero_eq] at hx
    exact hx
  · obtain ⟨q, hq, h1⟩ := ht α hα
    exact absurd (Rat.cast_eq_zero.1 (h1.symm.trans h0)) hq

/-- The Cartan subalgebra is contained in the sum. -/
theorem le_upper (t : H) : H ≤ upper t := fun x hx =>
  mem_upper (χ := 0) le_rfl (by simp) (by rwa [rootSpace_zero_eq])

variable [IsKilling K L] [IsTriangularizable K H L]

/-- The sum is solvable. -/
theorem isSolvable_upper {t : H} (ht : IsRegular t) : IsSolvable (upper t) := by
  refine LieModule.isSolvable_of_forall_traceForm_lie (K := K) (M := L) ?_ fun x y z => ?_
  · intro x y hxy
    exact Subtype.ext (IsFaithful.injective_toEnd (R := K) (L := L) (M := L) hxy)
  · show killingForm K L x ⁅(y : L), (z : L)⁆ = 0
    obtain ⟨x, hx⟩ := x
    obtain ⟨y, hy⟩ := y
    obtain ⟨z, hz⟩ := z
    refine upper_induction (p := fun x => killingForm K L x ⁅y, z⁆ = 0) (fun χ m x hm hχ hx => ?_)
      (fun x x' h h' => by rw [map_add, LinearMap.add_apply, h, h', add_zero]) hx
    refine upper_induction (p := fun y => killingForm K L x ⁅y, z⁆ = 0) (fun ψ n y hn hψ hy => ?_)
      (fun y y' h h' => by rw [add_lie, map_add, h, h', add_zero]) hy
    refine upper_induction (p := fun z => killingForm K L x ⁅y, z⁆ = 0) (fun φ k z hk hφ hz => ?_)
      (fun z z' h h' => by rw [lie_add, map_add, h, h', add_zero]) hz
    by_cases h0 : χ + (ψ + φ) = 0
    · have h1 : m + (n + k) = 0 := by
        have h2 := congrFun h0 t
        simp only [Pi.add_apply, hχ, hψ, hφ, Pi.zero_apply] at h2
        exact_mod_cast h2
      obtain rfl : n = 0 := by linarith
      obtain rfl : k = 0 := by linarith
      have hy' := mem_of_apply_eq_zero ht (by simpa using hψ) hy
      have hz' := mem_of_apply_eq_zero ht (by simpa using hφ) hz
      have h3 : ⁅(⟨y, hy'⟩ : H), (⟨z, hz'⟩ : H)⁆ = 0 := trivial_lie_zero H H _ _
      have h4 : ⁅y, z⁆ = 0 := congrArg Subtype.val h3
      rw [h4, map_zero]
    · exact killingForm_apply_eq_zero_of_mem_rootSpace_of_add_ne_zero K L H hx
        (lie_mem_genWeightSpace_of_mem_genWeightSpace hy hz) h0

omit [CharZero K] [H.IsCartanSubalgebra] [IsKilling K L] in
/-- A subalgebra that contains `H` is contained in any subspace that contains its root vectors. -/
theorem le_of_forall_rootSpace {c : LieSubalgebra K L} (hH : H ≤ c) {V : Submodule K L}
    (h : ∀ (α : Weight K H L) (x : L), x ∈ c → x ∈ rootSpace H α → x ∈ V) : c.toSubmodule ≤ V := by
  let N : LieSubmodule K H L := { c.toSubmodule with lie_mem := fun {x m} hm => c.lie_mem (hH x.2) hm }
  have hN : N.toSubmodule ≤ V := by
    rw [LieModule.eq_iSup_inf_genWeightSpace K H L N, LieSubmodule.iSup_toSubmodule]
    exact iSup_le fun α x hx => h α x hx.1 hx.2
  exact hN

/-- The sum is a Borel subalgebra. -/
theorem isBorelSubalgebra_upper {t : H} (ht : IsRegular t) : IsBorelSubalgebra (upper t) := by
  refine ⟨isSolvable_upper ht, fun c hc hle => ?_⟩
  refine le_of_forall_rootSpace ((le_upper t).trans hle) fun α x hxc hxα => ?_
  by_cases hα : α.IsZero
  · exact mem_upper (t := t) (q := 0) le_rfl (by simp [hα.eq]) hxα
  obtain ⟨q, hq, hαq⟩ := ht α hα
  rcases lt_or_gt_of_ne hq with hq | hq
  · -- a root vector of a negative root would give an `𝔰𝔩₂`-triple in `c`
    by_cases hx0 : x = 0
    · exact hx0 ▸ zero_mem _
    obtain ⟨h, e, f, htr, he, hf⟩ := exists_isSl2Triple_of_weight_isNonZero hα
    obtain ⟨k, hk⟩ := (finrank_eq_one_iff_of_nonzero' (⟨x, hxα⟩ : rootSpace H α)
      (by simpa using hx0)).1 (finrank_rootSpace_eq_one α hα) ⟨e, he⟩
    have hec : e ∈ c := by
      rw [show e = k • x from (congrArg Subtype.val hk).symm]
      exact c.smul_mem k hxc
    refine absurd (hle (mem_upper (q := -q) (neg_nonneg.2 hq.le) ?_ hf))
      (notMem_of_isSl2Triple (K := K) hc htr hec)
    rw [Pi.neg_apply, hαq, Rat.cast_neg]
  · exact mem_upper (t := t) hq.le hαq hxα

omit [FiniteDimensional K L] [H.IsCartanSubalgebra] [IsKilling K L] [IsTriangularizable K H L] in
/-- The sum contains no root vector of a root that is negative at `t`. -/
theorem eq_zero_of_mem_upper {t : H} {χ : H → K} {q : ℚ} (hq : q < 0) (h : χ t = q) {x : L}
    (hx : x ∈ upper t) (hx' : x ∈ rootSpace H χ) : x = 0 := by
  have hχ : χ ∉ {χ : H → K | ∃ q : ℚ, 0 ≤ q ∧ χ t = q} := by
    rintro ⟨p, hp, hp'⟩
    have h1 : p = q := Rat.cast_injective (hp'.symm.trans h)
    exact (h1 ▸ hp).not_gt hq
  exact (LieSubmodule.mem_bot x).1
    (((iSupIndep_genWeightSpace K H L).disjoint_biSup hχ).le_bot ⟨hx', hx⟩)

omit [IsKilling K L] in
/-- Two of the sums meet in `H` when no root is positive for both of them. -/
theorem upper_inf_upper {t t' : H} (ht : IsRegular t) (ht' : IsRegular t')
    (h : ∀ (α : Weight K H L) (p q : ℚ), α t = p → α t' = q → 0 < p → q ≤ 0) :
    upper t ⊓ upper t' = H := by
  refine le_antisymm ?_ (le_inf (le_upper t) (le_upper t'))
  refine le_of_forall_rootSpace (le_inf (le_upper t) (le_upper t')) fun α x hx hxα => ?_
  by_cases hα : α.IsZero
  · exact mem_of_apply_eq_zero ht (by simp [hα.eq]) hxα
  obtain ⟨p, hp, hαp⟩ := ht α hα
  obtain ⟨q, hq, hαq⟩ := ht' α hα
  suffices x = 0 from this ▸ zero_mem _
  rcases lt_or_gt_of_ne hp with hp | hp
  · exact eq_zero_of_mem_upper hp hαp hx.1 hxα
  · exact eq_zero_of_mem_upper ((h α p q hαp hαq hp).lt_of_ne hq) hαq hx.2 hxα

/-- **Opposite Borel subalgebras that contain the same Cartan subalgebra.** They are opposite exactly
when no root is positive for both of them. -/
theorem isOppositeBorelPair_upper_iff {t t' : H} (ht : IsRegular t) (ht' : IsRegular t') :
    IsOppositeBorelPair (upper t) (upper t') ↔ ∀ (α : Weight K H L) (p q : ℚ),
      α t = p → α t' = q → 0 < p → q ≤ 0 := by
  refine ⟨fun h α p q hp hq hpos => ?_, fun h => ⟨isBorelSubalgebra_upper ht,
    isBorelSubalgebra_upper ht', ?_⟩⟩
  · -- a root vector of a common positive root is an eigenvector of `t`, against nilpotency
    by_contra! hq0
    obtain ⟨e, he, he0⟩ := α.exists_ne_zero
    let C := upper t ⊓ upper t'
    let T : C := ⟨t, le_upper t t.2, le_upper t' t.2⟩
    let E : C := ⟨e, mem_upper hpos.le hp he, mem_upper hq0.le hq he⟩
    have hE : ∀ k, (ad K C T ^ k) E = (p : K) ^ k • E := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have h1 : ad K C T E = (p : K) • E := Subtype.ext (by
          rw [← hp]
          exact lie_eq_smul_of_mem_rootSpace he t)
        rw [pow_succ', Module.End.mul_apply, ih, map_smul, h1, smul_smul, pow_succ]
    obtain ⟨k, hk⟩ := (LieAlgebra.isNilpotent_iff_forall (R := K)).1 h.isCartanSubalgebra.nilpotent T
    have h2 := hE k
    rw [hk, LinearMap.zero_apply, eq_comm, smul_eq_zero] at h2
    rcases h2 with h2 | h2
    · exact hpos.ne' (Rat.cast_eq_zero.1 (eq_zero_of_pow_eq_zero h2))
    · exact he0 (congrArg Subtype.val h2)
  · rw [upper_inf_upper ht ht' h]
    infer_instance

/-- A Borel subalgebra is not opposite to itself, as soon as there is a root. -/
theorem not_isOppositeBorelPair_self {t : H} (ht : IsRegular t) {α : Weight K H L}
    (hα : α.IsNonZero) : ¬IsOppositeBorelPair (upper t) (upper t) := by
  intro h
  rw [isOppositeBorelPair_upper_iff ht ht] at h
  obtain ⟨q, hq, hαq⟩ := ht α hα
  rcases lt_or_gt_of_ne hq with hq | hq
  · have h1 : (-α : Weight K H L) t = ((-q : ℚ) : K) := by
      rw [Weight.coe_neg, Pi.neg_apply, hαq, Rat.cast_neg]
    exact (h (-α) (-q) (-q) h1 h1 (neg_pos.2 hq)).not_gt (neg_pos.2 hq)
  · exact (h α q q hαq hαq hq).not_gt hq

/-- There is an element of `H` at which the roots take rational values other than zero. -/
theorem exists_isRegular : ∃ t : H, IsRegular t := by
  classical
  let a (α β : Weight K H L) : ℤ := chainBotCoeff β α - chainTopCoeff β α
  have ha : ∀ α β : Weight K H L, α (coroot β) = a α β := fun α β => apply_coroot_eq_cast β α
  let f (α : Weight K H L) : (Weight K H L → ℚ) →ₗ[ℚ] ℚ := ∑ β, (a α β : ℚ) • LinearMap.proj β
  have hf : ∀ α c, f α c = ∑ β, a α β * c β := fun α c => by simp [f]
  obtain ⟨c, hc⟩ : ∃ c, ∀ α : Weight K H L, α.IsNonZero → f α c ≠ 0 := by
    by_contra! h
    have hcov : ⋃ p ∈ (Finset.univ.filter fun α : Weight K H L => α.IsNonZero).image
        fun α => LinearMap.ker (f α), (p : Set (Weight K H L → ℚ)) = Set.univ := by
      refine Set.eq_univ_of_forall fun c => ?_
      obtain ⟨α, hα, hαc⟩ := h c
      exact Set.mem_biUnion (Finset.mem_image_of_mem _ (by simpa using hα)) hαc
    obtain ⟨α, hα, hk⟩ := Finset.mem_image.1 (Subspace.top_mem_of_biUnion_eq_univ hcov)
    have hα' : α.IsNonZero := by simpa using hα
    have h1 : f α (Pi.single α 1) = 0 := LinearMap.congr_fun (LinearMap.ker_eq_top.1 hk) _
    have h2 : (a α α : K) = 2 := (ha α α).symm.trans (root_apply_coroot hα')
    rw [hf, Finset.sum_eq_single α (fun β _ hβ => by simp [hβ]) (by simp)] at h1
    have h3 : a α α = 2 := by exact_mod_cast h2
    simp [h3] at h1
  refine ⟨∑ β, (c β : K) • coroot β, fun α hα => ⟨f α c, hc α hα, ?_⟩⟩
  rw [hf, ← Weight.toLinear_apply, map_sum]
  push_cast
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [map_smul, Weight.toLinear_apply, ha, smul_eq_mul, mul_comm]

/-- The sum contains its orthogonal for the Killing form. -/
theorem orthogonal_upper_le {t : H} (ht : IsRegular t) :
    (killingForm K L).orthogonal (upper t).toSubmodule ≤ (upper t).toSubmodule := by
  let N : LieSubmodule K H L := { (killingForm K L).orthogonal (upper t).toSubmodule with
    lie_mem := fun {h x} hx y hy => by
      show killingForm K L y ⁅(h : L), x⁆ = 0
      rw [← LieModule.traceForm_apply_lie_apply]
      exact hx _ ((upper t).lie_mem hy (le_upper t h.2)) }
  have hN : N.toSubmodule ≤ (upper t).toSubmodule := by
    rw [LieModule.eq_iSup_inf_genWeightSpace K H L N, LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun α x hx => ?_
    obtain ⟨hxN, hxα⟩ := hx
    by_cases hα : α.IsZero
    · exact mem_upper (t := t) (q := 0) le_rfl (by simp [hα.eq]) hxα
    obtain ⟨q, hq, hαq⟩ := ht α hα
    rcases lt_or_gt_of_ne hq with hq | hq
    · have h1 := mem_ker_killingForm_of_mem_rootSpace_of_forall_rootSpace_neg K L H hxα
        fun y hy => by
          rw [LieModule.traceForm_comm]
          exact hxN y (mem_upper (q := -q) (neg_nonneg.2 hq.le) (by simp [hαq]) hy)
      rw [ker_killingForm_eq_bot, Submodule.mem_bot] at h1
      exact h1 ▸ zero_mem _
    · exact mem_upper (t := t) hq.le hαq hxα
  exact hN

/-- **Every semisimple Lie algebra has opposite Borel subalgebras.** For each splitting Cartan
subalgebra `H` there are two that meet in `H`; their sum is the whole Lie algebra, and each of them
contains its orthogonal for the Killing form. -/
theorem exists_isOppositeBorelPair (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
    [IsTriangularizable K H L] : ∃ b b' : LieSubalgebra K L, IsOppositeBorelPair b b' ∧ b ⊓ b' = H ∧
      b.toSubmodule ⊔ b'.toSubmodule = ⊤ ∧
      (killingForm K L).orthogonal b.toSubmodule ≤ b.toSubmodule ∧
      (killingForm K L).orthogonal b'.toSubmodule ≤ b'.toSubmodule := by
  obtain ⟨t, ht⟩ := exists_isRegular (K := K) (L := L) (H := H)
  have hneg : ∀ (α : Weight K H L) (q : ℚ), α t = q → α (-t) = ((-q : ℚ) : K) := fun α q h => by
    rw [← Weight.toLinear_apply, map_neg, Weight.toLinear_apply, h, Rat.cast_neg]
  have ht' : IsRegular (-t) := fun α hα => by
    obtain ⟨q, hq, h⟩ := ht α hα
    exact ⟨-q, neg_ne_zero.2 hq, hneg α q h⟩
  have hopp : ∀ (α : Weight K H L) (p q : ℚ), α t = p → α (-t) = q → 0 < p → q ≤ 0 := by
    intro α p q hp hq hpos
    have h1 : q = -p := Rat.cast_injective (hq.symm.trans (hneg α p hp))
    linarith
  refine ⟨upper t, upper (-t), (isOppositeBorelPair_upper_iff ht ht').2 hopp,
    upper_inf_upper ht ht' hopp, ?_, orthogonal_upper_le ht, orthogonal_upper_le ht'⟩
  rw [eq_top_iff, ← LieSubmodule.top_toSubmodule (R := K) (L := H) (M := L),
    ← LieModule.iSup_genWeightSpace_eq_top' K H L, LieSubmodule.iSup_toSubmodule]
  refine iSup_le fun α x hx => ?_
  by_cases hα : α.IsZero
  · exact Submodule.mem_sup_left (mem_upper (t := t) (q := 0) le_rfl (by simp [hα.eq]) hx)
  obtain ⟨q, hq, h⟩ := ht α hα
  rcases lt_or_gt_of_ne hq with hq | hq
  · exact Submodule.mem_sup_right (mem_upper (t := -t) (neg_nonneg.2 hq.le) (hneg α q h) hx)
  · exact Submodule.mem_sup_left (mem_upper (t := t) hq.le h hx)

end Published.Lie.OppositeBorelSanity
