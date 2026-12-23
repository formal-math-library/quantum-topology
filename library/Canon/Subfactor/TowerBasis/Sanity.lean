import Mathlib
import Canon.Subfactor.TowerBasis
import Canon.Subfactor.JonesTower.Sanity
import Canon.Subfactor.PimsnerPopa.Sanity
import Canon.Subfactor.Index.Sanity
import Canon.Subfactor.RenormalizedProjection
import Canon.Lemmas.Subfactor.TowerBasis
import Canon.Lemmas.Subfactor.MarkovConstant

/-!
# Tests for bases of a subfactor through the first Jones projection

The Jones tower of an inclusion `N ⊆ M` of factors of type II₁ of finite index exists on the
Hilbert space of `M`, its levels are factors of type II₁, and it is the iterated basic
construction: without its first level it is a tower of `M ⊆ L 2`.

A finite set is a basis of `M` over `N` exactly when the family of its elements is a
Pimsner–Popa basis, that is, when `x = ∑ b ∈ s, b * E (star b * x)` on `M` for the conditional
expectation `E` that preserves the trace; and the condition `∑ b ∈ s, b * e 1 * star b = 1` may
be tested in any tower on the Hilbert space. Every inclusion of finite index has a basis, with
`n + 1` elements for `n ≤ [M : N] < n + 1`; for the subfactor of index `2` of the affine group
of the rationals, the identity and the translation operator of `x ↦ -x` form one. The set `{1}`
is a basis only for `N = M`, the empty set never is, an inclusion of infinite index has no
basis, and a basis cannot be enlarged by a nonzero element.

For a basis `s` the formulas (4.1.3)–(4.1.5) of Jones hold: `∑ b ∈ s, b * star b = [M : N]`,
the two expansions of the elements of `M`, and the expectation
`x ↦ [M : N]⁻¹ • ∑ b ∈ s, b * x * star b` of the commutant of `N` onto the commutant of `M`;
a basis has at least `[M : N]` elements. Unitaries of `M` act on the bases from the left and
unitaries of `N` from the right. The sets `{b * E₁}` and `{b * E₁ * E₂}`, for the renormalised
Jones projections, are bases of the next two levels of the tower.
-/

namespace Subfactor

namespace TowerBasisSanity

open VonNeumannAlgebra

open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {L : ℕ → VonNeumannAlgebra H} {e : ℕ → H →L[ℂ] H}
  {tr : (H →L[ℂ] H) →ₗ[ℂ] ℂ} {s : Finset (H →L[ℂ] H)} {τ : (H →L[ℂ] H) → ℂ}
  {E : (H →L[ℂ] H) → (H →L[ℂ] H)}

/-! ### The Jones tower on the Hilbert space of the inclusion -/

/-- **The tower exists on the Hilbert space of the inclusion.** Every inclusion `N ⊆ M` of
factors of type II₁ of finite index on a Hilbert space `H` has a Jones tower of von Neumann
algebras on `H` that starts with `N` and `M`. -/
theorem exists_isJonesTowerOn (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M)
    (h : jonesIndex N M ≠ ⊤) :
    ∃ (L : ℕ → VonNeumannAlgebra H) (e : ℕ → H →L[ℂ] H) (tr : (H →L[ℂ] H) →ₗ[ℂ] ℂ),
      IsJonesTowerOn N M L e tr := by
  obtain ⟨L, e, tr, hT, h0, h1, -, htr⟩ :=
    exists_isJonesTower_toStarSubalgebra_of_jonesIndex_ne_top hN hM hNM h
  exact ⟨L, e, tr, hT, h0, h1, htr⟩

/-- A tower on the Hilbert space exists only for factors `N ⊆ M` of type II₁ of finite index,
and all its levels are factors of type II₁. -/
theorem isIIOneFactor_of_isJonesTowerOn (hL : IsJonesTowerOn N M L e tr) :
    N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ N ≤ M ∧ jonesIndex N M ≠ ⊤ ∧
      ∀ k, (L k).IsIIOneFactor :=
  ⟨hL.1.isIIOneFactor_fst, hL.1.isIIOneFactor_snd, hL.1.le, hL.1.index_ne_top,
    JonesTowerSanity.isIIOneFactor_level_of_isTrace hL.1 hL.2.2.2⟩

/-- **The tower is the iterated basic construction.** A tower of `N ⊆ M` on the Hilbert space,
with its first level and its first projection left out, is a tower of `M ⊆ L 2`, an inclusion
of the same index. -/
theorem isJonesTowerOn_succ (hL : IsJonesTowerOn N M L e tr) :
    IsJonesTowerOn M (L 2) (fun k => L (k + 1)) (fun k => if k = 0 then 0 else e (k + 1)) tr ∧
      jonesIndex M (L 2) = jonesIndex N M := by
  obtain ⟨hT, rfl, rfl, htr⟩ := hL
  obtain ⟨hidx, h1⟩ := JonesTowerSanity.isJonesTower_restart hT htr 1
  have h2 : (fun j => (L (1 + j)).toStarSubalgebra) = fun j => (L (j + 1)).toStarSubalgebra :=
    funext fun j => by rw [add_comm]
  have h3 : (fun j => if j = 0 then 0 else e (1 + j)) = fun j => if j = 0 then 0 else e (j + 1) :=
    funext fun j => by rw [add_comm]
  rw [h2, h3] at h1
  exact ⟨⟨h1, rfl, rfl, fun k => htr (k + 1)⟩, hidx⟩

/-! ### The choice of the tower, and the bases as families -/

/-- **A basis is a Pimsner–Popa basis.** For a faithful tracial state `τ` of `M` and the
conditional expectation `E` of `M` onto `N` that preserves it, a finite set `s` is a basis of `M`
over `N` exactly when the family of its elements is a Pimsner–Popa basis: `N ⊆ M` are factors of
type II₁ of finite index, and `x = ∑ b ∈ s, b * E (star b * x)` for every `x` in `M`. -/
theorem isJonesBasis_iff_isPimsnerPopaBasis (hE : IsConditionalExpectation N M τ E) :
    IsJonesBasis N M s ↔ IsPimsnerPopaBasis N M τ E (fun b : s => (b : H →L[ℂ] H)) := by
  constructor
  · rintro ⟨hs, L, e, tr, hL, hsum⟩
    obtain ⟨hN, hM, -, hfin, -⟩ := isIIOneFactor_of_isJonesTowerOn hL
    obtain ⟨hT, rfl, rfl, htr⟩ := hL
    have hτ := hE.isFaithfulTracialState.isTrace hM.1 (htr 1)
    refine IsQuasiBasis.isPimsnerPopaBasis
      ((hT.isAlgebraic.isQuasiBasis_iff_sum_mul_e_mul_star_of_isTrace 0 hM.1 (htr 1) hτ
        hE).2 ⟨fun b => hs b.2, ?_⟩) hN hM hfin hE
    rw [Finset.sum_coe_sort s fun b => b * e 1 * star b]
    exact hsum
  · intro hb
    have hM := hb.isIIOneFactor_right
    have hτ := hb.isTrace
    obtain ⟨L, e, tr, hT, rfl, rfl, -, htr⟩ :=
      exists_isJonesTower_toStarSubalgebra_of_jonesIndex_ne_top hb.isIIOneFactor_left hM hb.le
        hb.jonesIndex_ne_top
    have h2 := (hT.isAlgebraic.isQuasiBasis_iff_sum_mul_e_mul_star_of_isTrace 0 hM.1 (htr 1) hτ
      hE).1 hb.isQuasiBasis
    refine ⟨fun b hb' => h2.1 ⟨b, hb'⟩, L, e, tr, ⟨hT, rfl, rfl, htr⟩, ?_⟩
    rw [← Finset.sum_coe_sort s fun b => b * e 1 * star b]
    exact h2.2

/-- **The tower of the definition may be any tower.** For every Jones tower of `N ⊆ M` on the
Hilbert space, with first projection `e 1`, a finite set `s` is a basis of `M` over `N` exactly
when it lies in `M` and `∑ b ∈ s, b * e 1 * star b = 1`. -/
theorem isJonesBasis_iff_of_isJonesTowerOn (hL : IsJonesTowerOn N M L e tr) :
    IsJonesBasis N M s ↔
      (↑s : Set (H →L[ℂ] H)) ⊆ M ∧ ∑ b ∈ s, b * e 1 * star b = 1 := by
  refine ⟨fun hs => ⟨hs.1, ?_⟩, fun hs => ⟨hs.1, L, e, tr, hL, hs.2⟩⟩
  obtain ⟨hN, hM, hNM, hfin, -⟩ := isIIOneFactor_of_isJonesTowerOn hL
  obtain ⟨τ, hτ⟩ := hM.2.2
  have hE := ConditionalExpectationSanity.isConditionalExpectation_traceExpectation hτ hNM
  have hb := (isJonesBasis_iff_isPimsnerPopaBasis hE).1 hs
  obtain ⟨hT, rfl, rfl, htr⟩ := hL
  have h2 := (hT.isAlgebraic.isQuasiBasis_iff_sum_mul_e_mul_star_of_isTrace 0 hM.1 (htr 1) hτ
    hE).1 hb.isQuasiBasis
  rw [← Finset.sum_coe_sort s fun b => b * e 1 * star b]
  exact h2.2

/-! ### Existence and examples -/

/-- **A Pimsner–Popa basis without repetitions is a basis.** The members of an injective finite
family that is a Pimsner–Popa basis of `M` over `N` form a basis of `M` over `N`. -/
theorem isJonesBasis_map_of_isPimsnerPopaBasis {ι : Type*} [Fintype ι] {b : ι → H →L[ℂ] H}
    (hb : IsPimsnerPopaBasis N M τ E b) (hinj : Function.Injective b) :
    IsJonesBasis N M (Finset.univ.map ⟨b, hinj⟩) := by
  have hM := hb.isIIOneFactor_right
  have hτ := hb.isTrace
  obtain ⟨L, e, tr, hT, rfl, rfl, -, htr⟩ :=
    exists_isJonesTower_toStarSubalgebra_of_jonesIndex_ne_top hb.isIIOneFactor_left hM hb.le
      hb.jonesIndex_ne_top
  have h2 := (hT.isAlgebraic.isQuasiBasis_iff_sum_mul_e_mul_star_of_isTrace 0 hM.1 (htr 1) hτ
    hb.isConditionalExpectation).1 hb.isQuasiBasis
  refine ⟨fun x hx => ?_, L, e, tr, ⟨hT, rfl, rfl, htr⟩, ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hx)
    exact h2.1 i
  · rw [Finset.sum_map]
    exact h2.2

/-- **Every subfactor of finite index has a basis** (Pimsner and Popa): for factors `N ⊆ M` of
type II₁ and the integer `n` with `n ≤ [M : N] < n + 1` there is a basis of `M` over `N` with
`n + 1` elements. -/
theorem exists_isJonesBasis_card (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M)
    (hfin : jonesIndex N M ≠ ⊤) {n : ℕ} (hn : (n : ℝ≥0∞) ≤ jonesIndex N M)
    (hn' : jonesIndex N M < n + 1) : ∃ s, IsJonesBasis N M s ∧ s.card = n + 1 := by
  obtain ⟨τ, hτ⟩ := hM.2.2
  have hH : Nontrivial H := nontrivial_of_isTrace hτ
  obtain ⟨m, b, hb⟩ :=
    PimsnerPopaSanity.exists_isPimsnerPopaBasis_traceExpectation hN hM hNM hτ hfin
  obtain ⟨c, hc, horth, hone, -, -⟩ :=
    PimsnerPopaSanity.exists_isPimsnerPopaBasis_orthonormal hb hn hn'
  have key : ∀ i j : Fin (n + 1), i ≠ j → i ≠ Fin.last n → c i ≠ c j := by
    intro i j hij hi hcij
    obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.2 hi
    have h1 := horth _ _ hij
    rw [← hcij, hone i'] at h1
    exact one_ne_zero h1
  have hinj : Function.Injective c := by
    intro i j hcij
    by_contra hij
    rcases eq_or_ne i (Fin.last n) with hi | hi
    · exact key j i (Ne.symm hij) (fun hj => hij (hi.trans hj.symm)) hcij.symm
    · exact key i j hij hi hcij
  exact ⟨_, isJonesBasis_map_of_isPimsnerPopaBasis hc hinj, by
    rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]⟩

open GroupVonNeumann in
open Classical in
/-- **A basis of a subfactor of index two.** In the affine group of the rational line, the
identity and the translation operator of `x ↦ -x` form a basis of the von Neumann algebra of
the whole group over that of the orientation-preserving maps. -/
theorem isJonesBasis_posAffine :
    IsJonesBasis (groupVN posAffine) (groupVN (⊤ : Subgroup (ℚ ≃ᵃ[ℚ] ℚ)))
      {1, leftRegular (ℚ ≃ᵃ[ℚ] ℚ) (AffineEquiv.homothetyUnitsMulHom (0 : ℚ) (-1 : ℚˣ))} ∧
    (1 : GroupL2 (ℚ ≃ᵃ[ℚ] ℚ) →L[ℂ] GroupL2 (ℚ ≃ᵃ[ℚ] ℚ)) ≠
      leftRegular (ℚ ≃ᵃ[ℚ] ℚ) (AffineEquiv.homothetyUnitsMulHom (0 : ℚ) (-1 : ℚˣ)) := by
  obtain ⟨hN, hM, hidx, hb⟩ := PimsnerPopaSanity.isPimsnerPopaBasis_posAffine
  have hNM : groupVN posAffine ≤ groupVN (⊤ : Subgroup (ℚ ≃ᵃ[ℚ] ℚ)) := groupVN_mono le_top
  have hfin : jonesIndex (groupVN posAffine) (groupVN (⊤ : Subgroup (ℚ ≃ᵃ[ℚ] ℚ))) ≠ ⊤ := by
    rw [hidx]
    norm_num
  have hτ := isTrace_groupVN (⊤ : Subgroup (ℚ ≃ᵃ[ℚ] ℚ))
  have hσ : AffineEquiv.homothetyUnitsMulHom (0 : ℚ) (-1 : ℚˣ) ≠ 1 := fun h =>
    homothety_neg_one_notMem_posAffine (h ▸ posAffine.one_mem)
  have hne : (1 : GroupL2 (ℚ ≃ᵃ[ℚ] ℚ) →L[ℂ] GroupL2 (ℚ ≃ᵃ[ℚ] ℚ)) ≠
      leftRegular (ℚ ≃ᵃ[ℚ] ℚ) (AffineEquiv.homothetyUnitsMulHom (0 : ℚ) (-1 : ℚˣ)) := by
    intro h1
    have h2 := congrArg (fun T : GroupL2 (ℚ ≃ᵃ[ℚ] ℚ) →L[ℂ] GroupL2 (ℚ ≃ᵃ[ℚ] ℚ) =>
      T (delta 1) (AffineEquiv.homothetyUnitsMulHom (0 : ℚ) (-1 : ℚˣ))) h1
    simp only [one_apply_eq_self, leftRegular_delta, mul_one, delta_apply_self,
      delta_apply_ne hσ] at h2
    exact zero_ne_one h2
  refine ⟨?_, hne⟩
  obtain ⟨L, e, tr, hL⟩ := exists_isJonesTowerOn hN hM hNM hfin
  have hL' := hL
  obtain ⟨hT, h0, h1, htr⟩ := hL'
  rw [← h0, ← h1] at hb
  have h2 := (hT.isAlgebraic.isQuasiBasis_iff_sum_mul_e_mul_star_of_isTrace 0
    (h1 ▸ hM.1) (htr 1) (h1 ▸ hτ) hb.isConditionalExpectation).1 hb.isQuasiBasis
  refine (isJonesBasis_iff_of_isJonesTowerOn hL).2 ⟨fun x hx => ?_, ?_⟩
  · rcases Finset.mem_insert.1 (Finset.mem_coe.1 hx) with rfl | hx
    · exact one_mem _
    · rw [Finset.mem_singleton.1 hx, ← h1]
      exact h2.1 1
  · have h3 := h2.2
    rw [Fin.sum_univ_two] at h3
    rw [Finset.sum_pair hne]
    exact h3

/-- For factors `N ⊆ M` of type II₁ of finite index, the one-element set `{1}` is a basis of `M`
over `N` exactly when `N = M`. -/
theorem isJonesBasis_singleton_one_iff (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor)
    (hNM : N ≤ M) (hfin : jonesIndex N M ≠ ⊤) : IsJonesBasis N M {1} ↔ N = M := by
  obtain ⟨L, e, tr, hL⟩ := exists_isJonesTowerOn hN hM hNM hfin
  rw [isJonesBasis_iff_of_isJonesTowerOn hL, Finset.sum_singleton, one_mul, star_one, mul_one,
    JonesTowerSanity.e_one_eq_one_iff hL.1, IndexSanity.jonesIndex_eq_one_iff hN hM hNM,
    Finset.coe_singleton, Set.singleton_subset_iff]
  exact and_iff_right (one_mem M)

/-! ### No basis -/

/-- Only inclusions of factors of type II₁ of finite index have bases. -/
theorem isIIOneFactor_of_isJonesBasis (hs : IsJonesBasis N M s) :
    N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ N ≤ M ∧ jonesIndex N M ≠ ⊤ := by
  obtain ⟨-, L, e, tr, hL, -⟩ := hs
  obtain ⟨hN, hM, hNM, hfin, -⟩ := isIIOneFactor_of_isJonesTowerOn hL
  exact ⟨hN, hM, hNM, hfin⟩

/-- The empty set is never a basis. -/
theorem not_isJonesBasis_empty (N M : VonNeumannAlgebra H) : ¬ IsJonesBasis N M ∅ := by
  rintro ⟨-, L, e, tr, hL, hsum⟩
  rw [Finset.sum_empty] at hsum
  exact hL.1.isAlgebraic.one_ne_zero hsum.symm

/-- **An inclusion of infinite index has no basis.** No finite set is a basis of the von Neumann
algebra of the group of all permutations of an infinite set over that of the stabiliser of a
point. -/
theorem not_isJonesBasis_groupVN_stabilizer {α : Type*} [Infinite α] (a : α)
    (s : Finset (GroupVonNeumann.GroupL2 (Equiv.Perm α) →L[ℂ]
      GroupVonNeumann.GroupL2 (Equiv.Perm α))) :
    ¬ IsJonesBasis (GroupVonNeumann.groupVN (MulAction.stabilizer (Equiv.Perm α) a))
      (GroupVonNeumann.groupVN (⊤ : Subgroup (Equiv.Perm α))) s :=
  fun hs => (isIIOneFactor_of_isJonesBasis hs).2.2.2
    (GroupVonNeumann.jonesIndex_groupVN_stabilizer a).2.2.2

/-- **A basis cannot be enlarged.** If `s` is a basis of `M` over `N` and `b` is not in `s`,
then `s` together with `b` is a basis only for `b = 0`. -/
theorem isJonesBasis_cons_iff (hs : IsJonesBasis N M s) {b : H →L[ℂ] H} (hb : b ∉ s) :
    IsJonesBasis N M (Finset.cons b s hb) ↔ b = 0 := by
  obtain ⟨hsM, L, e, tr, hL, hsum⟩ := hs
  rw [isJonesBasis_iff_of_isJonesTowerOn hL, Finset.sum_cons, hsum]
  constructor
  · rintro ⟨hbM, h1⟩
    have hbM' : b ∈ M := hbM (Finset.mem_coe.2 (Finset.mem_cons_self b s))
    have h2 : b * e 1 * star b = 0 := by simpa using h1
    have h3 : b * e 1 * star (b * e 1) = 0 := by
      rw [star_mul, hL.1.isAlgebraic.star_e 0, ← mul_assoc, mul_assoc b,
        hL.1.isAlgebraic.e_mul_self 0]
      exact h2
    have h4 : b * e 1 = 0 := (CStarRing.mul_star_self_eq_zero_iff _).1 h3
    obtain ⟨hT, rfl, rfl, htr⟩ := hL
    exact hT.isAlgebraic.eq_zero_of_mul_e 0 hbM' h4
  · rintro rfl
    refine ⟨fun x hx => ?_, by simp⟩
    rcases Finset.mem_cons.1 (Finset.mem_coe.1 hx) with rfl | hx
    · exact zero_mem M
    · exact hsM hx

/-! ### The formulas of Jones for a basis -/

/-- **Jones (4.1.3)**: the sum `∑ b ∈ s, b * star b` over a basis of `M` over `N` is the index
`[M : N]`. -/
theorem sum_mul_star_of_isJonesBasis (hs : IsJonesBasis N M s) :
    ∑ b ∈ s, b * star b = (((jonesIndex N M).toReal : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
  obtain ⟨hsM, L, e, tr, ⟨hT, rfl, rfl, htr⟩, hsum⟩ := hs
  have ha := hT.isAlgebraic
  obtain ⟨F, hF, -⟩ := ha.exists_isConditionalExpectation 0
  have hq := (ha.isQuasiBasis_iff_sum_mul_e_mul_star 0 hF
    (b := fun b : s => (b : H →L[ℂ] H))).2 ⟨fun b => hsM b.2, by
      rw [Finset.sum_coe_sort s fun b => b * e 1 * star b]
      exact hsum⟩
  have h1 := ha.smul_sum_mul_star_eq_one 0 (u := fun b : s => (b : H →L[ℂ] H)) (F := F) hq.1
    (fun x hx => hF.isExpectation.map_mem hx)
    (fun x hx z hz => IsAlgebraicJonesTower.tr_map_mul_of_isConditionalExpectation hF hx hz) hq.2
  rw [Finset.sum_coe_sort s fun b => b * star b] at h1
  calc ∑ b ∈ s, b * star b
      = ((jonesIndex (L 0) (L 1)).toReal : ℂ) • tr (e 1) • ∑ b ∈ s, b * star b := by
        rw [smul_smul, hT.toReal_jonesIndex_mul_tr_e, one_smul]
    _ = ((jonesIndex (L 0) (L 1)).toReal : ℂ) • (1 : H →L[ℂ] H) := by rw [h1]

/-- **Jones (4.1.4)**: for a basis `s` of `M` over `N` and the conditional expectation `E` of
`M` onto `N` that preserves the trace, every `x` in `M` is `∑ b ∈ s, b * E (star b * x)` and
`∑ b ∈ s, E (x * b) * star b`. -/
theorem expansion_of_isJonesBasis (hs : IsJonesBasis N M s)
    (hE : IsConditionalExpectation N M τ E) {x : H →L[ℂ] H} (hx : x ∈ M) :
    ∑ b ∈ s, b * E (star b * x) = x ∧ ∑ b ∈ s, E (x * b) * star b = x := by
  have hb := (isJonesBasis_iff_isPimsnerPopaBasis hE).1 hs
  refine ⟨?_, ?_⟩
  · rw [← Finset.sum_coe_sort s fun b => b * E (star b * x)]
    exact hb.isQuasiBasis.expansion hx
  · rw [← Finset.sum_coe_sort s fun b => E (x * b) * star b]
    exact hb.isQuasiBasis.expansion_right hb.isExpectation hx

/-- **Jones (4.1.5), without traces**: for a basis `s` of `M` over `N`, the map
`x ↦ [M : N]⁻¹ • ∑ b ∈ s, b * x * star b` is a conditional expectation of the commutant of `N`
onto the commutant of `M`. -/
theorem isExpectation_commutant_of_isJonesBasis (hs : IsJonesBasis N M s) :
    IsExpectation M.commutant N.commutant
      (fun x => ((((jonesIndex N M).toReal)⁻¹ : ℝ) : ℂ) • ∑ b ∈ s, b * x * star b) := by
  obtain ⟨hN, hM, hNM, hfin⟩ := isIIOneFactor_of_isJonesBasis hs
  obtain ⟨τ, hτ⟩ := hM.2.2
  have hE := ConditionalExpectationSanity.isConditionalExpectation_traceExpectation hτ hNM
  have hb := (isJonesBasis_iff_isPimsnerPopaBasis hE).1 hs
  have hr : ∑ b : s, (b : H →L[ℂ] H) * star (b : H →L[ℂ] H) =
      (((jonesIndex N M).toReal : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
    rw [Finset.sum_coe_sort s fun b => b * star b]
    exact sum_mul_star_of_isJonesBasis hs
  have hr0 : 0 < (jonesIndex N M).toReal := by
    obtain ⟨-, L, e, tr, hL, -⟩ := hs
    exact hL.1.toReal_jonesIndex_pos
  have h := PimsnerPopaSanity.isExpectation_commutant_of_isPimsnerPopaBasis hb hr hr0
  have heq : (fun x => ((((jonesIndex N M).toReal)⁻¹ : ℝ) : ℂ) • ∑ b ∈ s, b * x * star b) =
      fun x => ((((jonesIndex N M).toReal)⁻¹ : ℝ) : ℂ) •
        ∑ b : s, (b : H →L[ℂ] H) * x * star (b : H →L[ℂ] H) :=
    funext fun x => by rw [Finset.sum_coe_sort s fun b => b * x * star b]
  rw [heq]
  exact h

/-- **A basis has at least `[M : N]` elements.** -/
theorem jonesIndex_le_card_of_isJonesBasis (hs : IsJonesBasis N M s) :
    jonesIndex N M ≤ s.card := by
  obtain ⟨hN, hM, hNM, hfin⟩ := isIIOneFactor_of_isJonesBasis hs
  obtain ⟨τ, hτ⟩ := hM.2.2
  have hE := ConditionalExpectationSanity.isConditionalExpectation_traceExpectation hτ hNM
  have hb := (isJonesBasis_iff_isPimsnerPopaBasis hE).1 hs
  exact PimsnerPopaSanity.jonesIndex_le_card_of_isPimsnerPopaBasis
    (b := (fun b : s => (b : H →L[ℂ] H)) ∘ s.equivFin.symm)
    ((hb.isQuasiBasis.reindex s.equivFin.symm).isPimsnerPopaBasis hN hM hfin hE)

open Classical in
/-- **Unitaries of `M` act on the bases from the left.** If `s` is a basis of `M` over `N` and
`u` is a unitary of `M`, then the set of the `u * b`, `b ∈ s`, is a basis of `M` over `N`. -/
theorem isJonesBasis_image_unitary_mul (hs : IsJonesBasis N M s) {u : H →L[ℂ] H} (hu : u ∈ M)
    (h1 : star u * u = 1) (h2 : u * star u = 1) :
    IsJonesBasis N M (s.image fun b => u * b) := by
  obtain ⟨hsM, L, e, tr, hL, hsum⟩ := hs
  refine ⟨fun x hx => ?_, L, e, tr, hL, ?_⟩
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    exact mul_mem hu (hsM hb)
  · have hinj : Set.InjOn (fun b => u * b) (s : Set (H →L[ℂ] H)) := fun a _ b _ hab => by
      have h3 := congrArg (fun x => star u * x) hab
      simpa only [← mul_assoc, h1, one_mul] using h3
    rw [Finset.sum_image hinj]
    calc ∑ b ∈ s, u * b * e 1 * star (u * b) = u * (∑ b ∈ s, b * e 1 * star b) * star u := by
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun b _ => by rw [star_mul]; simp only [mul_assoc]
      _ = 1 := by rw [hsum, mul_one, h2]

open Classical in
/-- **Unitaries of `N` act on the bases from the right.** If `s` is a basis of `M` over `N` and
`v` is an element of `N` with `v * star v = 1`, then the set of the `b * v`, `b ∈ s`, is a basis
of `M` over `N`. -/
theorem isJonesBasis_image_mul_unitary (hs : IsJonesBasis N M s) {v : H →L[ℂ] H} (hv : v ∈ N)
    (h2 : v * star v = 1) : IsJonesBasis N M (s.image fun b => b * v) := by
  obtain ⟨hsM, L, e, tr, hL, hsum⟩ := hs
  have hNM := hL.1.le
  refine ⟨fun x hx => ?_, L, e, tr, hL, ?_⟩
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    exact mul_mem (hsM hb) (hNM hv)
  · have hinj : Set.InjOn (fun b => b * v) (s : Set (H →L[ℂ] H)) := fun a _ b _ hab => by
      have h3 := congrArg (fun x => x * star v) hab
      simpa only [mul_assoc, h2, mul_one] using h3
    have hve : v * e 1 = e 1 * v := by
      obtain ⟨hT, rfl, rfl, htr⟩ := hL
      exact (hT.isAlgebraic.e_commute 0 hv).symm
    rw [Finset.sum_image hinj, ← hsum]
    refine Finset.sum_congr rfl fun b _ => ?_
    calc b * v * e 1 * star (b * v) = b * (v * e 1) * (star v * star b) := by
          rw [star_mul]; simp only [mul_assoc]
      _ = b * e 1 * ((v * star v) * star b) := by rw [hve]; simp only [mul_assoc]
      _ = b * e 1 * star b := by rw [h2, one_mul]

/-! ### The bases of the next levels -/

open Classical in
/-- **The basis of `M₁` over `M`** (Jones, after (4.1.8)). In a Jones tower of `N ⊆ M` on the
Hilbert space, let `E₁` be the first renormalised Jones projection. If `s` is a basis of `M`
over `N`, then the set of the `b * E₁`, `b ∈ s`, is a basis of the level `L 2` over `M`. -/
theorem isJonesBasis_image_mul_renormalizedProjection (hL : IsJonesTowerOn N M L e tr)
    (hs : IsJonesBasis N M s) :
    IsJonesBasis M (L 2) (s.image fun b => b * (renormalizedProjection hL.1 1 : H →L[ℂ] H)) := by
  have hL2 := (isJonesTowerOn_succ hL).1
  obtain ⟨hsM, hsum⟩ := (isJonesBasis_iff_of_isJonesTowerOn hL).1 hs
  have hE : (renormalizedProjection hL.1 1 : H →L[ℂ] H) = (jonesDelta N M : ℂ) • e 1 := rfl
  rw [hE]
  have hpos := hL.1.toReal_jonesIndex_pos
  have hd0 : (jonesDelta N M : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hpos).ne'
  have hd2 : (jonesDelta N M : ℂ) * (jonesDelta N M : ℂ) * tr (e 1) = 1 := by
    rw [← Complex.ofReal_mul, jonesDelta, Real.mul_self_sqrt hpos.le]
    exact hL.1.toReal_jonesIndex_mul_tr_e
  obtain ⟨hT, rfl, rfl, htr⟩ := hL
  have ha := hT.isAlgebraic
  refine (isJonesBasis_iff_of_isJonesTowerOn hL2).2 ⟨fun x hx => ?_, ?_⟩
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    exact mul_mem (ha.mono 1 (hsM hb)) ((L 2).toStarSubalgebra.smul_mem (ha.e_mem 0) _)
  · have hinj : Set.InjOn (fun b => b * (jonesDelta (L 0) (L 1) : ℂ) • e 1)
        (s : Set (H →L[ℂ] H)) := fun a ha' b hb' hab => by
      have h3 : (a - b) * e 1 = 0 := by
        have h4 : (jonesDelta (L 0) (L 1) : ℂ) • ((a - b) * e 1) = 0 := by
          rw [sub_mul, smul_sub, ← mul_smul_comm, ← mul_smul_comm]
          exact sub_eq_zero.2 hab
        exact (smul_eq_zero.1 h4).resolve_left hd0
      exact sub_eq_zero.1 (ha.eq_zero_of_mul_e 0 (sub_mem (hsM ha') (hsM hb')) h3)
    rw [Finset.sum_image hinj, ← hsum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [if_neg one_ne_zero, star_mul, star_smul, ha.star_e 0, Complex.star_def,
      Complex.conj_ofReal]
    calc b * (jonesDelta (L 0) (L 1) : ℂ) • e 1 * e (1 + 1) *
          ((jonesDelta (L 0) (L 1) : ℂ) • e 1 * star b)
        = ((jonesDelta (L 0) (L 1) : ℂ) * (jonesDelta (L 0) (L 1) : ℂ)) •
            (b * (e 1 * e 2 * e 1) * star b) := by
          simp only [smul_mul_assoc, mul_smul_comm, mul_assoc, smul_smul]
      _ = b * e 1 * star b := by
          rw [ha.e_mul_e_succ_mul_e 0, mul_smul_comm, smul_mul_assoc, smul_smul, hd2, one_smul]

open Classical in
/-- **The basis of `M₂` over `M₁`** (Jones, after (4.1.8)). In a Jones tower of `N ⊆ M` on the
Hilbert space, let `E₁` and `E₂` be the first two renormalised Jones projections. If `s` is a
basis of `M` over `N`, then the set of the `b * E₁ * E₂`, `b ∈ s`, is a basis of the level `L 3`
over the level `L 2`. -/
theorem isJonesBasis_image_mul_renormalizedProjection_mul (hL : IsJonesTowerOn N M L e tr)
    (hs : IsJonesBasis N M s) :
    IsJonesBasis (L 2) (L 3) (s.image fun b => b * (renormalizedProjection hL.1 1 : H →L[ℂ] H) *
      (renormalizedProjection hL.1 2 : H →L[ℂ] H)) := by
  obtain ⟨hL2, hidx⟩ := isJonesTowerOn_succ hL
  have h := isJonesBasis_image_mul_renormalizedProjection hL2
    (isJonesBasis_image_mul_renormalizedProjection hL hs)
  have hE : (renormalizedProjection hL2.1 1 : H →L[ℂ] H) =
      (renormalizedProjection hL.1 2 : H →L[ℂ] H) := by
    change (jonesDelta M (L 2) : ℂ) • (if 1 = 0 then 0 else e (1 + 1)) =
      (jonesDelta N M : ℂ) • e 2
    rw [if_neg one_ne_zero, jonesDelta, jonesDelta, hidx]
  rw [hE, Finset.image_image] at h
  exact h

/-! ### Instances -/

/-- **A basis with two elements at index `2`.** There is an inclusion `N ⊆ M` of factors of
type II₁ of index `2` with a basis of two elements. -/
theorem exists_isJonesBasis_jonesIndex_eq_two :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (s : Finset (H →L[ℂ] H)),
      IsJonesBasis N M s ∧ jonesIndex N M = 2 ∧ s.card = 2 := by
  classical
  obtain ⟨hs, hne⟩ := isJonesBasis_posAffine
  exact ⟨_, inferInstance, inferInstance, inferInstance, _, _, _, hs,
    PimsnerPopaSanity.isPimsnerPopaBasis_posAffine.2.2.1, Finset.card_pair hne⟩

/-- **The sum `∑ b * star b` at index `2`.** There is an inclusion of factors of type II₁ with
a basis `s` such that `∑ b ∈ s, b * star b = 2`. -/
theorem exists_isJonesBasis_sum_mul_star :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (s : Finset (H →L[ℂ] H)),
      IsJonesBasis N M s ∧ ∑ b ∈ s, b * star b = (2 : ℂ) • (1 : H →L[ℂ] H) := by
  classical
  obtain ⟨hs, -⟩ := isJonesBasis_posAffine
  refine ⟨_, inferInstance, inferInstance, inferInstance, _, _, _, hs, ?_⟩
  rw [sum_mul_star_of_isJonesBasis hs, PimsnerPopaSanity.isPimsnerPopaBasis_posAffine.2.2.1]
  norm_num

end TowerBasisSanity

end Subfactor
