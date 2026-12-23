import Canon.Subfactor.Witnesses.InfiniteIndex
import Canon.Subfactor.Witnesses.IndexTwoSubgroup
import Canon.Lemmas.Subfactor.TraceBasic
import Mathlib.GroupTheory.Index
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# The index of the von Neumann algebra of a subgroup

For a group `G` and a subgroup `Λ`, the group von Neumann algebras `L(Λ) ≤ L(G)` act on `ℓ²(G)`
(`GroupVonNeumann.groupVN`). The Jones index of this inclusion is the index of `Λ` in `G`.

The trace-preserving conditional expectation `E` of `L(G)` onto `L(Λ)` cuts the function `x δ_1`
down to `Λ` (`GroupVonNeumann.traceExpectation_apply_delta_one`). If `G` is the disjoint union of
the right cosets `Λ g₁, …, Λ gₙ`, the left translations by the `gᵢ` with the coordinate maps
`x ↦ E (x λ(gᵢ)⁻¹)` are a dual basis of `L(G)` over `L(Λ)`
(`GroupVonNeumann.isDualBasis_groupVN`), and every trace of `L(Λ)` gives it the rank `n`. Hence
`[L(G) : L(Λ)] = [G : Λ]` for a subgroup of finite index
(`GroupVonNeumann.jonesIndex_groupVN_eq_index`), whatever the conjugacy classes of `G` are. With
the infinite case of `Canon.Subfactor.Witnesses.InfiniteIndex` this gives the index for every
subgroup when `L(G)` is a factor (`GroupVonNeumann.jonesIndex_groupVN`).

Along left cosets `r₁ Λ, …, rₙ Λ` the same computation gives the Pimsner–Popa expansion
`x = ∑ i, λ(rᵢ) E (λ(rᵢ)⋆ x)` (`GroupVonNeumann.sum_leftRegular_mul_traceExpectation`), with
`∑ i, λ(rᵢ) λ(rᵢ)⋆ = n`.

Examples in the affine group of the rational line, where all the algebras are factors of type
II₁: the orientation-preserving maps, of index `2`
(`GroupVonNeumann.jonesIndex_groupVN_posAffine`), and for every `n ≥ 1` the maps whose ratio has
a `2`-adic valuation divisible by `n`, a normal subgroup with cyclic quotient of order `n`, of
index `n` (`GroupVonNeumann.jonesIndex_groupVN_valAffine`). So groups give subfactors of every
integer index.

The last section proves the commutation theorem relative to a subgroup: an operator lies in
`L(Λ)` exactly when it commutes with the right translations and sends `δ_1` to a function
supported in `Λ` (`GroupVonNeumann.mem_groupVN_iff_comm_rightRegular`). In particular `L(G)` is
the commutant of the right translations, and the fixed point algebra of
`Canon.Subfactor.Witnesses.IndexTwoSubgroup` is `L(Λ)` itself
(`GroupVonNeumann.fixedVN_eq_groupVN`).

The file only provides examples and lemmas; it defines no notion of the library.
-/

open scoped ENNReal ComplexConjugate InnerProductSpace

namespace GroupVonNeumann

section FiniteIndex

variable {G : Type*} [Group G]

/-- For an operator `w` commuting with the right translations, the coordinate of `w δ_1` at `k`
is the canonical trace of `w λ_{k⁻¹}`. -/
theorem groupTrace_mul_leftRegular_inv {w : GroupL2 G →L[ℂ] GroupL2 G}
    (hw : ∀ g, w * rightRegular G g = rightRegular G g * w) (k : G) :
    groupTrace (w * leftRegular G k⁻¹) = w (delta 1) k := by
  rw [groupTrace_eq]
  show w (leftRegular G k⁻¹ (delta 1)) 1 = w (delta 1) k
  rw [leftRegular_delta, mul_one, apply_delta_of_comm hw, inv_inv, one_mul]

/-- The trace-preserving conditional expectation of `L(G)` onto `L(Λ)` cuts the function
`x δ_1` down to `Λ`. -/
theorem traceExpectation_apply_delta_one (Λ : Subgroup G) {x : GroupL2 G →L[ℂ] GroupL2 G}
    (hx : x ∈ groupVN (⊤ : Subgroup G)) :
    VonNeumannAlgebra.traceExpectation (groupVN Λ) groupTrace x (delta 1)
      = restrictProj (Λ : Set G) (x (delta 1)) := by
  have hτ := isTrace_groupVN (⊤ : Subgroup G)
  have hNM : groupVN Λ ≤ groupVN (⊤ : Subgroup G) := groupVN_mono le_top
  have hE := hτ.traceExpectation_mem hNM hx
  ext k
  by_cases hk : k ∈ (Λ : Set G)
  · rw [restrictProj_apply_of_mem _ hk,
      ← groupTrace_mul_leftRegular_inv (mul_rightRegular_of_mem_groupVN hE),
      ← groupTrace_mul_leftRegular_inv (mul_rightRegular_of_mem_groupVN hx)]
    exact hτ.traceExpectation_mul hNM hx (leftRegular_mem_groupVN (Λ.inv_mem hk))
  · rw [restrictProj_apply_of_notMem _ hk]
    exact apply_delta_one_eq_zero_of_notMem hE hk

/-- The `g`-th term of the expansion of `x` along right cosets of `Λ` sends `δ_1` to the
function `x δ_1` cut down to the coset `Λ g`. -/
theorem traceExpectation_mul_leftRegular_apply_delta_one (Λ : Subgroup G)
    {x : GroupL2 G →L[ℂ] GroupL2 G} (hx : x ∈ groupVN (⊤ : Subgroup G)) (g : G) :
    (VonNeumannAlgebra.traceExpectation (groupVN Λ) groupTrace (x * leftRegular G g⁻¹) *
      leftRegular G g) (delta 1) = restrictProj {k | k * g⁻¹ ∈ Λ} (x (delta 1)) := by
  have hτ := isTrace_groupVN (⊤ : Subgroup G)
  have hNM : groupVN Λ ≤ groupVN (⊤ : Subgroup G) := groupVN_mono le_top
  have hxg : x * leftRegular G g⁻¹ ∈ groupVN (⊤ : Subgroup G) :=
    mul_mem hx (leftRegular_mem_groupVN (Subgroup.mem_top _))
  have hE := hτ.traceExpectation_mem hNM hxg
  ext k
  show VonNeumannAlgebra.traceExpectation (groupVN Λ) groupTrace (x * leftRegular G g⁻¹)
    (leftRegular G g (delta 1)) k = _
  rw [leftRegular_delta, mul_one, apply_delta_of_comm (mul_rightRegular_of_mem_groupVN hE),
    traceExpectation_apply_delta_one Λ hxg]
  by_cases hk : k * g⁻¹ ∈ Λ
  · rw [restrictProj_apply_of_mem _ (show k * g⁻¹ ∈ (Λ : Set G) from hk),
      restrictProj_apply_of_mem _ (show k ∈ {k | k * g⁻¹ ∈ Λ} from hk)]
    show x (leftRegular G g⁻¹ (delta 1)) (k * g⁻¹) = x (delta 1) k
    rw [leftRegular_delta, mul_one, apply_delta_of_comm (mul_rightRegular_of_mem_groupVN hx),
      inv_inv, inv_mul_cancel_right]
  · rw [restrictProj_apply_of_notMem _ (show k * g⁻¹ ∉ (Λ : Set G) from hk),
      restrictProj_apply_of_notMem _ (show k ∉ {k | k * g⁻¹ ∈ Λ} from hk)]

/-- **A dual basis from coset representatives.** If `G` is the disjoint union of the right
cosets `Λ (g i)`, then the left translations `λ_{g i}` with the coordinate maps
`x ↦ E (x λ_{g i}⁻¹)`, for the trace-preserving conditional expectation `E` onto `L(Λ)`, form a
dual basis of `L(G)` as a left module over `L(Λ)`. -/
theorem isDualBasis_groupVN (Λ : Subgroup G) {n : ℕ} (g : Fin n → G)
    (hg : ∀ k : G, ∃! i, k * (g i)⁻¹ ∈ Λ) :
    VonNeumannAlgebra.IsDualBasis (groupVN Λ) (groupVN (⊤ : Subgroup G))
      (fun i => leftRegular G (g i))
      (fun i x => VonNeumannAlgebra.traceExpectation (groupVN Λ) groupTrace
        (x * leftRegular G (g i)⁻¹)) := by
  have hτ := isTrace_groupVN (⊤ : Subgroup G)
  have hNM : groupVN Λ ≤ groupVN (⊤ : Subgroup G) := groupVN_mono le_top
  have hL : ∀ k : G, leftRegular G k ∈ groupVN (⊤ : Subgroup G) := fun k =>
    leftRegular_mem_groupVN (Subgroup.mem_top k)
  have hE : ∀ {y : GroupL2 G →L[ℂ] GroupL2 G}, y ∈ groupVN (⊤ : Subgroup G) →
      VonNeumannAlgebra.traceExpectation (groupVN Λ) groupTrace y ∈ groupVN Λ := fun hy =>
    hτ.traceExpectation_mem hNM hy
  refine ⟨fun i => hL _, fun i x hx => hE (mul_mem hx (hL _)), fun i x hx y hy => ?_,
    fun i a ha x hx => ?_, fun x hx => ?_⟩
  · have hx' := mul_mem hx (hL (g i)⁻¹)
    have hy' := mul_mem hy (hL (g i)⁻¹)
    show VonNeumannAlgebra.traceExpectation (groupVN Λ) groupTrace
      ((x + y) * leftRegular G (g i)⁻¹) = _
    rw [add_mul]
    refine hτ.traceExpectation_eq hNM (add_mem hx' hy') (add_mem (hE hx') (hE hy'))
      fun c hc => ?_
    rw [add_mul, add_mul, hτ.map_add (mul_mem (hNM (hE hx')) (hNM hc))
      (mul_mem (hNM (hE hy')) (hNM hc)), hτ.map_add (mul_mem hx' (hNM hc))
      (mul_mem hy' (hNM hc)), hτ.traceExpectation_mul hNM hx' hc,
      hτ.traceExpectation_mul hNM hy' hc]
  · have hx' := mul_mem hx (hL (g i)⁻¹)
    show VonNeumannAlgebra.traceExpectation (groupVN Λ) groupTrace
      (a * x * leftRegular G (g i)⁻¹) = _
    rw [mul_assoc]
    refine hτ.traceExpectation_eq hNM (mul_mem (hNM ha) hx') (mul_mem ha (hE hx'))
      fun c hc => ?_
    rw [mul_assoc a, hτ.mul_comm (hNM ha) (mul_mem (hNM (hE hx')) (hNM hc)), mul_assoc,
      hτ.traceExpectation_mul hNM hx' (mul_mem hc ha), mul_assoc a,
      hτ.mul_comm (hNM ha) (mul_mem hx' (hNM hc)), mul_assoc (x * leftRegular G (g i)⁻¹)]
  · have hsum : ∑ i, VonNeumannAlgebra.traceExpectation (groupVN Λ) groupTrace
        (x * leftRegular G (g i)⁻¹) * leftRegular G (g i) ∈ groupVN (⊤ : Subgroup G) :=
      sum_mem fun i _ => mul_mem (hNM (hE (mul_mem hx (hL _)))) (hL _)
    refine sub_eq_zero.mp (eq_zero_of_comm_of_apply_delta_one
      (mul_rightRegular_of_mem_groupVN (sub_mem hsum hx)) ?_)
    ext k
    obtain ⟨i₀, hi₀, huniq⟩ := hg k
    show ((∑ i, VonNeumannAlgebra.traceExpectation (groupVN Λ) groupTrace
        (x * leftRegular G (g i)⁻¹) * leftRegular G (g i)) (delta 1) - x (delta 1)) k = 0
    rw [sum_apply, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_sum, Finset.sum_apply,
      Finset.sum_eq_single i₀]
    · rw [traceExpectation_mul_leftRegular_apply_delta_one Λ hx,
        restrictProj_apply_of_mem _ (show k ∈ {k | k * (g i₀)⁻¹ ∈ Λ} from hi₀), sub_self]
    · intro i _ hi
      rw [traceExpectation_mul_leftRegular_apply_delta_one Λ hx]
      exact restrictProj_apply_of_notMem _
        (show k ∉ {k | k * (g i)⁻¹ ∈ Λ} from fun h => hi (huniq i h))
    · intro h
      exact absurd (Finset.mem_univ i₀) h

/-- **The index of the von Neumann algebra of a subgroup, from coset representatives.** If `G`
is the disjoint union of `n` right cosets `Λ (g i)`, then the Jones index of `L(Λ)` in `L(G)` is
`n`. No condition on conjugacy classes is needed. -/
theorem jonesIndex_groupVN_of_cosets (Λ : Subgroup G) {n : ℕ} (g : Fin n → G)
    (hg : ∀ k : G, ∃! i, k * (g i)⁻¹ ∈ Λ) :
    VonNeumannAlgebra.jonesIndex (groupVN Λ) (groupVN (⊤ : Subgroup G)) = n := by
  have hτ := isTrace_groupVN (⊤ : Subgroup G)
  have hNM : groupVN Λ ≤ groupVN (⊤ : Subgroup G) := groupVN_mono le_top
  have hE1 : VonNeumannAlgebra.traceExpectation (groupVN Λ) groupTrace
      (1 : GroupL2 G →L[ℂ] GroupL2 G) = 1 :=
    hτ.traceExpectation_eq hNM (one_mem _) (one_mem _) fun _ _ => rfl
  have h := VonNeumannAlgebra.jonesIndex_eq_of_isDualBasis hNM ⟨_, isTrace_groupVN Λ⟩
    (isDualBasis_groupVN Λ g hg) n fun τ hτ' => by
      have h1 : ∀ i, τ (VonNeumannAlgebra.traceExpectation (groupVN Λ) groupTrace
          (leftRegular G (g i) * leftRegular G (g i)⁻¹)) = 1 := fun i => by
        rw [← leftRegular_mul, mul_inv_cancel, leftRegular_one, hE1, hτ'.map_one]
      rw [Finset.sum_congr rfl fun i _ => h1 i]
      simp
  rw [h, ENNReal.ofReal_natCast]

/-- **The index of the von Neumann algebra of a subgroup of finite index** is the index of the
subgroup: `[L(G) : L(Λ)] = [G : Λ]`. -/
theorem jonesIndex_groupVN_eq_index (Λ : Subgroup G) [Λ.FiniteIndex] :
    VonNeumannAlgebra.jonesIndex (groupVN Λ) (groupVN (⊤ : Subgroup G)) = Λ.index := by
  have : Finite (G ⧸ Λ) := Subgroup.finite_quotient_of_finiteIndex
  let e : Fin Λ.index ≃ G ⧸ Λ := (Finite.equivFin (G ⧸ Λ)).symm
  refine jonesIndex_groupVN_of_cosets Λ (fun i => ((e i).out)⁻¹) fun k => ?_
  have key : ∀ i, k * (((e i).out)⁻¹)⁻¹ ∈ Λ ↔ e i = QuotientGroup.mk k⁻¹ := by
    intro i
    rw [inv_inv, ← QuotientGroup.out_eq' (e i), QuotientGroup.out_eq' (e i),
      ← QuotientGroup.out_eq' (e i), eq_comm, QuotientGroup.eq, inv_inv,
      QuotientGroup.out_eq' (e i)]
  refine ⟨e.symm (QuotientGroup.mk k⁻¹), (key _).mpr (e.apply_symm_apply _), fun i hi => ?_⟩
  rw [← (key i).mp hi, Equiv.symm_apply_apply]

/-- **The index of the von Neumann algebra of a subgroup.** When `L(G)` is a factor, the Jones
index of `L(Λ)` in `L(G)` is the index of `Λ` in `G`, and it is `∞` when that index is
infinite (Mathlib's `Subgroup.index` is then `0`). -/
theorem jonesIndex_groupVN (Λ : Subgroup G) (hG : (groupVN (⊤ : Subgroup G)).IsFactorB) :
    VonNeumannAlgebra.jonesIndex (groupVN Λ) (groupVN (⊤ : Subgroup G))
      = if Λ.index = 0 then ⊤ else (Λ.index : ℝ≥0∞) := by
  split_ifs with h
  · have : Infinite (G ⧸ Λ) := Subgroup.index_eq_zero_iff_infinite.mp h
    refine jonesIndex_groupVN_eq_top Λ hG fun m =>
      ⟨fun k => (Infinite.natEmbedding (G ⧸ Λ) k).out, fun k l hkl hmem => ?_⟩
    have h1 := QuotientGroup.eq.mpr hmem
    rw [QuotientGroup.out_eq', QuotientGroup.out_eq'] at h1
    exact hkl (Fin.ext ((Infinite.natEmbedding _).injective h1))
  · have : Λ.FiniteIndex := ⟨h⟩
    exact jonesIndex_groupVN_eq_index Λ

end FiniteIndex

section LeftCosets

variable {G : Type*} [Group G]

/-- **The Pimsner–Popa expansion along left cosets.** If `G` is the disjoint union of the left
cosets `(r i) Λ`, then every `x` in `L(G)` is the sum of the `λ_{r i} E (λ_{r i}⋆ x)`, for the
trace-preserving conditional expectation `E` onto `L(Λ)`. -/
theorem sum_leftRegular_mul_traceExpectation (Λ : Subgroup G) {n : ℕ} (r : Fin n → G)
    (hr : ∀ k : G, ∃! i, (r i)⁻¹ * k ∈ Λ) {x : GroupL2 G →L[ℂ] GroupL2 G}
    (hx : x ∈ groupVN (⊤ : Subgroup G)) :
    ∑ i, leftRegular G (r i) * VonNeumannAlgebra.traceExpectation (groupVN Λ) groupTrace
      (star (leftRegular G (r i)) * x) = x := by
  have hτ := isTrace_groupVN (⊤ : Subgroup G)
  have hNM : groupVN Λ ≤ groupVN (⊤ : Subgroup G) := groupVN_mono le_top
  have hL : ∀ k : G, leftRegular G k ∈ groupVN (⊤ : Subgroup G) := fun k =>
    leftRegular_mem_groupVN (Subgroup.mem_top k)
  have hmem : ∀ i, star (leftRegular G (r i)) * x ∈ groupVN (⊤ : Subgroup G) := fun i =>
    mul_mem (star_mem (hL _)) hx
  have hsum : ∑ i, leftRegular G (r i) * VonNeumannAlgebra.traceExpectation (groupVN Λ)
      groupTrace (star (leftRegular G (r i)) * x) ∈ groupVN (⊤ : Subgroup G) :=
    sum_mem fun i _ => mul_mem (hL _) (hNM (hτ.traceExpectation_mem hNM (hmem i)))
  refine sub_eq_zero.mp (eq_zero_of_comm_of_apply_delta_one
    (mul_rightRegular_of_mem_groupVN (sub_mem hsum hx)) ?_)
  ext k
  obtain ⟨i₀, hi₀, huniq⟩ := hr k
  have hterm : ∀ i, (leftRegular G (r i) * VonNeumannAlgebra.traceExpectation (groupVN Λ)
      groupTrace (star (leftRegular G (r i)) * x)) (delta 1) k
      = restrictProj (Λ : Set G) ((star (leftRegular G (r i)) * x) (delta 1)) ((r i)⁻¹ * k) := by
    intro i
    show leftRegular G (r i) (VonNeumannAlgebra.traceExpectation (groupVN Λ)
      groupTrace (star (leftRegular G (r i)) * x) (delta 1)) k = _
    rw [leftRegular_apply, traceExpectation_apply_delta_one Λ (hmem i)]
  show ((∑ i, leftRegular G (r i) * VonNeumannAlgebra.traceExpectation (groupVN Λ) groupTrace
      (star (leftRegular G (r i)) * x)) (delta 1) - x (delta 1)) k = 0
  rw [sum_apply, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_sum, Finset.sum_apply,
    Finset.sum_eq_single i₀]
  · rw [hterm, restrictProj_apply_of_mem _ (show (r i₀)⁻¹ * k ∈ (Λ : Set G) from hi₀),
      star_leftRegular]
    show leftRegular G (r i₀)⁻¹ (x (delta 1)) ((r i₀)⁻¹ * k) - x (delta 1) k = 0
    rw [leftRegular_apply, inv_inv, mul_inv_cancel_left, sub_self]
  · intro i _ hi
    rw [hterm]
    exact restrictProj_apply_of_notMem _
      (show (r i)⁻¹ * k ∉ (Λ : Set G) from fun h => hi (huniq i h))
  · intro h
    exact absurd (Finset.mem_univ i₀) h

/-- The translations by left coset representatives have `∑ i, λ_{r i} λ_{r i}⋆ = n`, the
scalar of the Pimsner–Popa expansion `sum_leftRegular_mul_traceExpectation`. -/
theorem sum_leftRegular_mul_star {n : ℕ} (r : Fin n → G) :
    ∑ i, leftRegular G (r i) * star (leftRegular G (r i))
      = ((n : ℝ) : ℂ) • (1 : GroupL2 G →L[ℂ] GroupL2 G) := by
  have h1 : ∀ i, leftRegular G (r i) * star (leftRegular G (r i)) = 1 := fun i => by
    rw [star_leftRegular, ← leftRegular_mul, mul_inv_cancel, leftRegular_one]
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, Complex.ofReal_natCast, Nat.cast_smul_eq_nsmul]

end LeftCosets

section AffineIndex

/-- **A subfactor of index two from a subgroup of index two.** In the affine group of the
rational line, the von Neumann algebras of the orientation-preserving maps and of the whole
group form an inclusion of factors of type II₁ of Jones index `2`. -/
theorem jonesIndex_groupVN_posAffine :
    (groupVN posAffine).IsIIOneFactor ∧ (groupVN (⊤ : Subgroup (ℚ ≃ᵃ[ℚ] ℚ))).IsIIOneFactor ∧
      groupVN posAffine ≤ groupVN (⊤ : Subgroup (ℚ ≃ᵃ[ℚ] ℚ)) ∧
      VonNeumannAlgebra.jonesIndex (groupVN posAffine) (groupVN (⊤ : Subgroup (ℚ ≃ᵃ[ℚ] ℚ)))
        = 2 := by
  refine ⟨isIIOneFactor_groupVN posAffine exists_mem_posAffine_ne_one
    fun g _ hg => infinite_conj_posAffine g hg, isIIOneFactor_groupVN_affine,
    groupVN_mono le_top, ?_⟩
  have hs := homothety_neg_one_notMem_posAffine
  have hs' : (AffineEquiv.homothetyUnitsMulHom (0 : ℚ) (-1 : ℚˣ))⁻¹ ∉ posAffine := fun h =>
    hs (by simpa using posAffine.inv_mem h)
  have h := jonesIndex_groupVN_of_cosets posAffine
    ![1, AffineEquiv.homothetyUnitsMulHom (0 : ℚ) (-1 : ℚˣ)] fun σ => by
      by_cases hσ : σ ∈ posAffine
      · refine ⟨0, by simpa using hσ, fun i hi => ?_⟩
        fin_cases i
        · rfl
        · exfalso
          have h1 : σ * (AffineEquiv.homothetyUnitsMulHom (0 : ℚ) (-1 : ℚˣ))⁻¹ ∈ posAffine := hi
          exact hs' (by simpa using posAffine.mul_mem (posAffine.inv_mem hσ) h1)
      · refine ⟨1, mul_mem_posAffine_of_notMem hσ hs', fun i hi => ?_⟩
        fin_cases i
        · exfalso
          have h1 : σ * (1 : ℚ ≃ᵃ[ℚ] ℚ)⁻¹ ∈ posAffine := hi
          exact hσ (by simpa using h1)
        · rfl
  rw [h]
  norm_num

end AffineIndex

section ValuationSubgroups

/-- In the affine group of the rational line, a subgroup that contains the translations and
infinitely many homotheties of centre `0` makes every nontrivial conjugacy class infinite:
every nontrivial affine map has infinitely many conjugates under the subgroup. -/
theorem infinite_conj_of_translations_of_homotheties (Λ : Subgroup (ℚ ≃ᵃ[ℚ] ℚ))
    (htr : ∀ d : ℚ, AffineEquiv.constVAdd ℚ ℚ d ∈ Λ) (c : ℕ → ℚˣ)
    (hc : Function.Injective c)
    (hcΛ : ∀ m, AffineEquiv.homothetyUnitsMulHom (0 : ℚ) (c m) ∈ Λ)
    (σ : ℚ ≃ᵃ[ℚ] ℚ) (hσ : σ ≠ 1) :
    {k : ℚ ≃ᵃ[ℚ] ℚ | ∃ h ∈ Λ, k = h * σ * h⁻¹}.Infinite := by
  by_cases ha : σ.linear 1 = 1
  · have hb : σ 0 ≠ 0 := by
      intro hb
      apply hσ
      ext x
      rw [affine_apply σ x, ha, hb, one_mul, add_zero]
      rfl
    have key : ∀ u : ℚˣ, (AffineEquiv.homothetyUnitsMulHom (0 : ℚ) u * σ *
        (AffineEquiv.homothetyUnitsMulHom (0 : ℚ) u)⁻¹) 0 = u * σ 0 := by
      intro u
      rw [AffineEquiv.coe_mul, AffineEquiv.coe_mul, Function.comp_apply, Function.comp_apply,
        ← map_inv, homothety_zero_apply, homothety_zero_apply, mul_zero]
    refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ =>
      AffineEquiv.homothetyUnitsMulHom (0 : ℚ) (c m) * σ *
        (AffineEquiv.homothetyUnitsMulHom (0 : ℚ) (c m))⁻¹) ?_ ?_
    · intro m m' h
      have h1 := congrArg (fun τ : ℚ ≃ᵃ[ℚ] ℚ => τ 0) h
      simp only [key] at h1
      exact hc (Units.ext (mul_right_cancel₀ hb h1))
    · intro m
      exact ⟨_, hcΛ m, rfl⟩
  · have key : ∀ d : ℚ, (AffineEquiv.constVAdd ℚ ℚ d * σ * (AffineEquiv.constVAdd ℚ ℚ d)⁻¹) 0 =
        (1 - σ.linear 1) * d + σ 0 := by
      intro d
      rw [AffineEquiv.coe_mul, AffineEquiv.coe_mul, Function.comp_apply, Function.comp_apply,
        AffineEquiv.inv_def, AffineEquiv.constVAdd_symm, AffineEquiv.constVAdd_apply,
        AffineEquiv.constVAdd_apply, affine_apply σ]
      simp only [vadd_eq_add, add_zero]
      ring
    refine Set.infinite_of_injective_forall_mem (f := fun d : ℚ =>
      AffineEquiv.constVAdd ℚ ℚ d * σ * (AffineEquiv.constVAdd ℚ ℚ d)⁻¹) ?_ ?_
    · intro d d' h
      have h1 := congrArg (fun τ : ℚ ≃ᵃ[ℚ] ℚ => τ 0) h
      simp only [key] at h1
      have h2 : (1 - σ.linear 1) * d = (1 - σ.linear 1) * d' := add_right_cancel h1
      exact mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm ha)) h2
    · intro d
      exact ⟨_, htr d, rfl⟩

/-- The linear part of the inverse of an affine map of the rational line. -/
theorem affine_linear_inv (σ : ℚ ≃ᵃ[ℚ] ℚ) : (σ⁻¹).linear 1 = (σ.linear 1)⁻¹ := by
  have h1 : (σ⁻¹).linear 1 * σ.linear 1 = 1 := by
    rw [← affine_linear_mul, inv_mul_cancel]
    rfl
  exact eq_inv_of_mul_eq_one_left h1

/-- The affine maps `x ↦ a x + b` of the rational line whose ratio `a` has a `2`-adic
valuation divisible by `n`: the kernel of the map onto the integers modulo `n` that sends an
affine map to the valuation of its ratio. -/
def valAffine (n : ℕ) : Subgroup (ℚ ≃ᵃ[ℚ] ℚ) where
  carrier := {σ | (n : ℤ) ∣ padicValRat 2 (σ.linear 1)}
  mul_mem' := by
    intro σ τ hσ hτ
    show (n : ℤ) ∣ padicValRat 2 ((σ * τ).linear 1)
    rw [affine_linear_mul, padicValRat.mul (affine_linear_ne_zero σ) (affine_linear_ne_zero τ)]
    exact dvd_add hσ hτ
  one_mem' := by
    show (n : ℤ) ∣ padicValRat 2 (1 : ℚ)
    rw [padicValRat.one]
    exact dvd_zero _
  inv_mem' := by
    intro σ hσ
    show (n : ℤ) ∣ padicValRat 2 ((σ⁻¹).linear 1)
    rw [affine_linear_inv, padicValRat.inv]
    exact (dvd_neg).mpr hσ

/-- Membership in `valAffine n`. -/
theorem mem_valAffine_iff {n : ℕ} {σ : ℚ ≃ᵃ[ℚ] ℚ} :
    σ ∈ valAffine n ↔ (n : ℤ) ∣ padicValRat 2 (σ.linear 1) :=
  Iff.rfl

/-- The translations are in `valAffine n`. -/
theorem constVAdd_mem_valAffine (n : ℕ) (d : ℚ) : AffineEquiv.constVAdd ℚ ℚ d ∈ valAffine n := by
  show (n : ℤ) ∣ padicValRat 2 (1 : ℚ)
  rw [padicValRat.one]
  exact dvd_zero _

/-- The homotheties of centre `0` whose ratio is a power of `3` are in `valAffine n`. -/
theorem homothety_three_pow_mem_valAffine (n m : ℕ) :
    AffineEquiv.homothetyUnitsMulHom (0 : ℚ) (Units.mk0 ((3 : ℚ) ^ m) (by positivity))
      ∈ valAffine n := by
  rw [mem_valAffine_iff, homothety_zero_linear, Units.val_mk0, padicValRat.pow]
  have h3 : padicValRat 2 (3 : ℚ) = 0 := by
    have h := padicValRat.of_nat (p := 2) (n := 3)
    rw [padicValNat.eq_zero_of_not_dvd (by norm_num)] at h
    exact_mod_cast h
  rw [h3, mul_zero]
  exact dvd_zero _

/-- Every nontrivial affine map of the rational line has infinitely many conjugates under
`valAffine n`. -/
theorem infinite_conj_valAffine (n : ℕ) (σ : ℚ ≃ᵃ[ℚ] ℚ) (hσ : σ ≠ 1) :
    {k : ℚ ≃ᵃ[ℚ] ℚ | ∃ h ∈ valAffine n, k = h * σ * h⁻¹}.Infinite := by
  refine infinite_conj_of_translations_of_homotheties (valAffine n) (constVAdd_mem_valAffine n)
    (fun m => Units.mk0 ((3 : ℚ) ^ m) (by positivity)) (fun m m' h => ?_)
    (homothety_three_pow_mem_valAffine n) σ hσ
  have h1 : (3 : ℚ) ^ m = 3 ^ m' := congrArg Units.val h
  exact pow_right_injective₀ (by norm_num) (by norm_num) h1

/-- The homotheties of ratio `1, 2, …, 2 ^ (n - 1)` represent the right cosets of `valAffine n`:
every affine map lies in exactly one coset. -/
theorem existsUnique_mul_inv_mem_valAffine {n : ℕ} (hn : n ≠ 0) (σ : ℚ ≃ᵃ[ℚ] ℚ) :
    ∃! i : Fin n, σ * (AffineEquiv.homothetyUnitsMulHom (0 : ℚ)
      (Units.mk0 ((2 : ℚ) ^ (i : ℕ)) (by positivity)))⁻¹ ∈ valAffine n := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have key : ∀ i : Fin n, σ * (AffineEquiv.homothetyUnitsMulHom (0 : ℚ)
      (Units.mk0 ((2 : ℚ) ^ (i : ℕ)) (by positivity)))⁻¹ ∈ valAffine n ↔
      ((i : ℕ) : ℤ) = padicValRat 2 (σ.linear 1) % n := by
    intro i
    have h2 : padicValRat 2 (2 : ℚ) = 1 := by
      have h := padicValRat.self (p := 2) (by norm_num)
      exact_mod_cast h
    rw [mem_valAffine_iff, affine_linear_mul, affine_linear_inv, homothety_zero_linear,
      Units.val_mk0, padicValRat.mul (affine_linear_ne_zero σ) (by positivity), padicValRat.inv,
      padicValRat.pow, h2, mul_one, ← sub_eq_add_neg]
    constructor
    · intro h
      have h3 : padicValRat 2 (σ.linear 1) % n = ((i : ℕ) : ℤ) % n :=
        Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h)
      rw [h3, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast i.2)]
    · intro h
      rw [h]
      exact Int.dvd_self_sub_emod
  have hlt : (padicValRat 2 (σ.linear 1) % n).toNat < n := by
    have h1 := Int.emod_lt_of_pos (padicValRat 2 (σ.linear 1)) hn'
    have h2 := Int.emod_nonneg (padicValRat 2 (σ.linear 1)) hn'.ne'
    omega
  refine ⟨⟨_, hlt⟩, (key _).mpr ?_, fun i hi => ?_⟩
  · exact Int.toNat_of_nonneg (Int.emod_nonneg _ hn'.ne')
  · apply Fin.ext
    have h := (key i).mp hi
    show (i : ℕ) = (padicValRat 2 (σ.linear 1) % n).toNat
    omega

/-- **Subfactors of every integer index from groups.** For `n ≥ 1`, the von Neumann algebras
of `valAffine n` and of the whole affine group of the rational line form an inclusion of
factors of type II₁ of Jones index `n`. -/
theorem jonesIndex_groupVN_valAffine {n : ℕ} (hn : n ≠ 0) :
    (groupVN (valAffine n)).IsIIOneFactor ∧
      (groupVN (⊤ : Subgroup (ℚ ≃ᵃ[ℚ] ℚ))).IsIIOneFactor ∧
      groupVN (valAffine n) ≤ groupVN (⊤ : Subgroup (ℚ ≃ᵃ[ℚ] ℚ)) ∧
      VonNeumannAlgebra.jonesIndex (groupVN (valAffine n))
        (groupVN (⊤ : Subgroup (ℚ ≃ᵃ[ℚ] ℚ))) = n := by
  refine ⟨isIIOneFactor_groupVN (valAffine n) ⟨AffineEquiv.constVAdd ℚ ℚ 1,
    constVAdd_mem_valAffine n 1, fun h => ?_⟩ fun g _ hg => infinite_conj_valAffine n g hg,
    isIIOneFactor_groupVN_affine, groupVN_mono le_top,
    jonesIndex_groupVN_of_cosets (valAffine n) _ (existsUnique_mul_inv_mem_valAffine hn)⟩
  have h1 := congrArg (fun τ : ℚ ≃ᵃ[ℚ] ℚ => τ 0) h
  simp at h1

end ValuationSubgroups

section Commutation

variable {G : Type*} [Group G]

/-- Coordinates of the image of a vector under a bounded operator of `ℓ²(ι)`, expanded along
the basis vectors. -/
theorem apply_eq_tsum {ι : Type*} (y : GroupL2 ι →L[ℂ] GroupL2 ι) (f : GroupL2 ι) (b : ι) :
    y f b = ∑' k, y (delta k) b * f k := by
  have h1 : y f b = ⟪(star y) (delta b), f⟫_ℂ := by
    rw [← inner_delta_left b (y f), ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left]
  rw [h1, lp.inner_eq_tsum]
  refine tsum_congr fun k => ?_
  have h2 : (star y) (delta b) k = conj (y (delta k) b) := by
    rw [← inner_delta_left k ((star y) (delta b)), ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, inner_delta_left]
  rw [RCLike.inner_apply, h2]
  simp [mul_comm]

/-- **The commutation theorem, relative to a subgroup.** An operator on `ℓ²(G)` lies in `L(Λ)`
exactly when it commutes with all right translations and sends `δ_1` to a function supported
in `Λ`. -/
theorem mem_groupVN_iff_comm_rightRegular {Λ : Subgroup G} {x : GroupL2 G →L[ℂ] GroupL2 G} :
    x ∈ groupVN Λ ↔ (∀ g, x * rightRegular G g = rightRegular G g * x) ∧
      ∀ g, g ∉ Λ → x (delta 1) g = 0 := by
  refine ⟨fun hx => ⟨mul_rightRegular_of_mem_groupVN hx,
    fun g hg => apply_delta_one_eq_zero_of_notMem hx hg⟩, fun ⟨hρ, hsupp⟩ => ?_⟩
  rw [mem_groupVN_iff]
  intro z hz
  refine ext_delta fun a => ?_
  ext b
  show z (x (delta a)) b = x (z (delta a)) b
  have hA : z (x (delta a)) b = ∑' h, z (delta (h * a)) b * x (delta a) (h * a) := by
    rw [apply_eq_tsum z (x (delta a)) b]
    exact ((Equiv.mulRight a).tsum_eq fun k => z (delta k) b * x (delta a) k).symm
  have hB : x (z (delta a)) b
      = ∑' h, x (delta (h⁻¹ * b)) b * z (delta a) (h⁻¹ * b) := by
    rw [apply_eq_tsum x (z (delta a)) b]
    exact (((Equiv.inv G).trans (Equiv.mulRight b)).tsum_eq
      fun k => x (delta k) b * z (delta a) k).symm
  rw [hA, hB]
  refine tsum_congr fun h => ?_
  rw [apply_delta_of_comm hρ a, apply_delta_of_comm hρ (h⁻¹ * b), mul_inv_cancel_right,
    mul_inv_rev, inv_inv, mul_inv_cancel_left]
  by_cases hh : h ∈ Λ
  · have h1 : leftRegular G h (z (delta a)) = z (delta (h * a)) := by
      have := congrArg (fun T : GroupL2 G →L[ℂ] GroupL2 G => T (delta a)) (hz h hh)
      simpa [leftRegular_delta] using this
    rw [← h1, leftRegular_apply, mul_comm]
  · rw [hsupp h hh, mul_zero, zero_mul]

/-- **The commutation theorem.** `L(G)` is the commutant of the right translations. -/
theorem mem_groupVN_top_iff {x : GroupL2 G →L[ℂ] GroupL2 G} :
    x ∈ groupVN (⊤ : Subgroup G) ↔ ∀ g, x * rightRegular G g = rightRegular G g * x := by
  rw [mem_groupVN_iff_comm_rightRegular]
  exact ⟨fun h => h.1, fun h => ⟨h, fun g hg => absurd (Subgroup.mem_top g) hg⟩⟩

/-- An operator of `L(G)` lies in `L(Λ)` exactly when it sends `δ_1` to a function supported
in `Λ`. -/
theorem mem_groupVN_iff_of_mem_top {Λ : Subgroup G} {x : GroupL2 G →L[ℂ] GroupL2 G}
    (hx : x ∈ groupVN (⊤ : Subgroup G)) :
    x ∈ groupVN Λ ↔ ∀ g, g ∉ Λ → x (delta 1) g = 0 := by
  rw [mem_groupVN_iff_comm_rightRegular]
  exact ⟨fun h => h.2, fun h => ⟨mem_groupVN_top_iff.mp hx, h⟩⟩

/-- The fixed points in `L(G)` of the conjugation by the sign operator of a subgroup `Λ` are
exactly `L(Λ)`. -/
theorem fixedVN_eq_groupVN (Λ : Subgroup G) : fixedVN Λ = groupVN Λ := by
  refine le_antisymm (fun x hx => ?_) (groupVN_le_fixedVN Λ)
  obtain ⟨hxG, hs⟩ := mem_fixedVN_iff.mp hx
  refine (mem_groupVN_iff_of_mem_top hxG).mpr fun g hg => ?_
  have h1 : signOp Λ (delta (1 : G)) = delta 1 := by
    ext k
    by_cases hk : k ∈ Λ
    · rw [signOp_apply_of_mem Λ _ hk]
    · rw [signOp_apply_of_notMem Λ _ hk,
        delta_apply_ne (fun h : k = 1 => hk (h ▸ Λ.one_mem)), neg_zero]
  have h2 : signOp Λ (x (delta 1)) = x (delta 1) := by
    have := congrArg (fun T : GroupL2 G →L[ℂ] GroupL2 G => T (delta 1)) hs
    simpa [h1] using this
  have h3 := congrArg (fun f : GroupL2 G => f g) h2
  simp only [signOp_apply_of_notMem Λ _ hg] at h3
  have h4 : (2 : ℂ) * x (delta 1) g = 0 := by linear_combination -h3
  simpa using h4

end Commutation

end GroupVonNeumann
