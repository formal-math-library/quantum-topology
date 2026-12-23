import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralDual.CartanExpansion
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootCoordinates
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootMaps
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.StandardData
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Independence of the `K γ` next to the PBW basis

The coordinate of `F^(m) K_m K_γ E^(n)` at the PBW monomial of the exponents `(m, l, n)` is
`ℏ ^ |l|` times `∏ (γ_i / 2) ^ l_i / l_i!`. So finitely many exponents are told apart by the
monomial functions of them, and the tensors of these elements are independent over the series in
`√ℏ`.

## Main results

* `Canon.FormalQuantumGroup.IsStandardData.exists_coordinate_mul_K_mul`: the coordinates.
* `Canon.FormalQuantumGroup.IsStandardData.linearIndependent_prod_mul_K_mul`: independence.
-/

open PowerSeries
open scoped IsMulCommutative

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [CharZero k] [Algebra ℚ k]
  {D : CartanDatum I} {d : I → kˣ} {w : List I}

/-- The coordinates of `F^(m) K_m K_γ E^(n)` in the PBW basis. -/
theorem IsStandardData.exists_coordinate_mul_K_mul (h : IsStandardData D d w)
    (J₀ : PBWIndex w) :
    ∃ χ : FormalQuantumGroup D.a d →ₗ[PowerSeries k] PowerSeries k,
      ∀ (m : Fin w.length → ℕ) (γ : I →₀ ℤ) (n : Fin w.length → ℕ),
        χ (pbwMonomial D d w m 0 0 * K D.a d γ * pbwMonomial D d w 0 0 n) =
          if m = J₀.1 ∧ n = J₀.2.2 then (X : PowerSeries k) ^ (∑ i, J₀.2.1 i) *
            C (∏ i, ((γ i : k) * algebraMap ℚ k (1 / 2)) ^ J₀.2.1 i / (J₀.2.1 i).factorial)
          else 0 := by
  classical
  obtain ⟨χ, hχ⟩ := h.isTopologicalBasis.exists_coordinate J₀
  refine ⟨χ, fun m γ n ↦ PowerSeries.ext fun M ↦ ?_⟩
  set f : I → k := fun i ↦ (γ i : k) * algebraMap ℚ k (1 / 2) with hf
  set z : I → Free I k := fun i ↦ (d i : k) • freeH i with hz
  have hzc : ∀ i j, Commute (constClass D.a d (z i)) (constClass D.a d (z j)) := fun i j ↦ by
    simp only [z, map_smul]
    exact ((commute_constClass_H (a := D.a) (d := d) i j).smul_left _).smul_right _
  obtain ⟨v, hv⟩ := exists_mk_expSeries_sub_sum (a := D.a) (d := d) z hzc f
    (M + 1 + (∑ i, J₀.2.1 i + 1))
  have hK : FormalQuantumGroup.mk D.a d (expSeries (k := k) (∑ i, f i • z i)) = K D.a d γ := by
    rw [K_eq_mk, cartanSymbol]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [f, z, smul_smul, half]
    congr 1
    ring
  rw [hK, sub_eq_iff_eq_add] at hv
  have hcart : ∀ l : I → ℕ, Finset.univ.noncommProd (fun i ↦ constClass D.a d (z i) ^ l i)
      (fun i _ j _ _ ↦ (hzc i j).pow_pow _ _) = cartanMonomial D.a d l := fun l ↦
    Finset.noncommProd_congr rfl (fun i _ ↦ by simp only [z, map_smul]; rfl) _
  have hpbw : ∀ (c : PowerSeries k) (l : I → ℕ),
      pbwMonomial D d w m 0 0 * (c • cartanMonomial D.a d l) * pbwMonomial D d w 0 0 n =
        c • pbwMonomial D d w m l n := fun c l ↦ by
    rw [mul_smul_comm, smul_mul_assoc]
    congr 1
    simp [pbwMonomial, mul_assoc]
  rw [hv, mul_add, add_mul, map_add, mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul,
    map_add, coeff_X_pow_mul', if_neg (by omega), zero_add]
  simp only [Finset.mul_sum, Finset.sum_mul, hcart, hpbw, map_sum, map_smul, smul_eq_mul,
    hχ ⟨m, _, n⟩]
  split_ifs with hmn
  · rw [Finset.sum_eq_single (∑ i, J₀.2.1 i), Finset.sum_eq_single J₀.2.1]
    · rw [if_pos (show ((m, J₀.2.1, n) : PBWIndex w) = J₀ from
        Prod.ext hmn.1 (Prod.ext rfl hmn.2)), mul_one]
    · intro l _ hl
      rw [if_neg (fun he ↦ hl (congrArg (fun J : PBWIndex w ↦ J.2.1) he)), mul_zero, map_zero]
    · exact fun hn ↦ absurd (Finset.mem_piAntidiag.2 ⟨rfl, by simp⟩) hn
    · intro p _ hp
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      rw [if_neg (fun he ↦ hp ?_), mul_zero, map_zero]
      rw [← (Finset.mem_piAntidiag.1 hl).1, ← show l = J₀.2.1 from
        congrArg (fun J : PBWIndex w ↦ J.2.1) he]
    · exact fun hn ↦ absurd (Finset.mem_range.2 (by omega)) hn
  · rw [map_zero]
    refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
    rw [if_neg (fun he ↦ hmn ⟨congrArg Prod.fst he, congrArg (fun J : PBWIndex w ↦ J.2.2) he⟩),
      mul_zero, map_zero]

/-- Tensors of the `F^(m) K_m K_γ E^(n)` are linearly independent in the completed powers. -/
theorem IsStandardData.linearIndependent_prod_mul_K_mul (h : IsStandardData D d w) (n : ℕ) :
    LinearIndependent (PowerSeries k)
      fun J : Fin n → (Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ) ↦
        (List.ofFn fun i ↦ rootLeg D.a d i
          (pbwMonomial D d w (J i).1 0 0 * K D.a d (J i).2.1 *
            pbwMonomial D d w 0 0 (J i).2.2)).prod := by
  classical
  rw [linearIndependent_iff']
  intro s g hg J₀ hJ₀
  set t := s.filter fun J ↦ ∀ i, (J i).1 = (J₀ i).1 ∧ (J i).2.2 = (J₀ i).2.2
  let φ : ↥t → Multiplicative (Fin n × I → ℕ) →* PowerSeries k := fun J ↦
    { toFun := fun L ↦ ∏ p, C (((J.1 p.1).2.1 p.2 : k) ^ Multiplicative.toAdd L p)
      map_one' := by simp
      map_mul' := fun L L' ↦ by simp [pow_add, Finset.prod_mul_distrib] }
  have hφ : Function.Injective φ := by
    intro J J' hJ
    have hmem : ∀ J : ↥t, ∀ i, (J.1 i).1 = (J₀ i).1 ∧ (J.1 i).2.2 = (J₀ i).2.2 :=
      fun J ↦ (Finset.mem_filter.1 J.2).2
    refine Subtype.ext (funext fun i ↦ Prod.ext ((hmem J i).1.trans (hmem J' i).1.symm)
      (Prod.ext (Finsupp.ext fun j ↦ ?_) ((hmem J i).2.trans (hmem J' i).2.symm)))
    have := DFunLike.congr_fun hJ (Multiplicative.ofAdd (Pi.single (i, j) 1))
    have hval : ∀ K : ↥t, φ K (Multiplicative.ofAdd (Pi.single (i, j) 1)) =
        C ((K.1 i).2.1 j : k) := fun K ↦ by
      simp [φ, Pi.single_apply, pow_ite]
    rw [hval, hval] at this
    exact Int.cast_injective (C_injective this)
  have key : ∀ L : Fin n × I → ℕ, ∑ J : ↥t, g J * φ J (Multiplicative.ofAdd L) = 0 := by
    intro L
    choose χ hχ using fun i ↦
      h.exists_coordinate_mul_K_mul ((J₀ i).1, (fun j ↦ L (i, j)), (J₀ i).2.2)
    obtain ⟨Φ, hΦ⟩ := exists_rootCoordinate χ
    set c : PowerSeries k := HAdic.squareParameter (k := k)
      (∏ i, ((X : PowerSeries k) ^ (∑ j, L (i, j)) *
        C (∏ j, algebraMap ℚ k (1 / 2) ^ L (i, j) / (L (i, j)).factorial)))
    have hc : c ≠ 0 := by
      refine (map_ne_zero_iff _ (Function.LeftInverse.injective
        (HAdic.evenPart_squareParameter (k := k)))).2
        (Finset.prod_ne_zero_iff.2 fun i _ ↦ mul_ne_zero (pow_ne_zero _ X_ne_zero)
          ((map_ne_zero_iff _ C_injective).2 (Finset.prod_ne_zero_iff.2 fun j _ ↦ ?_)))
      simp [Nat.factorial_ne_zero]
    refine (mul_eq_zero.1 ?_).resolve_left hc
    have h0 := congrArg Φ hg
    rw [map_sum, map_zero] at h0
    rw [← h0, Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not s
      (fun J ↦ ∀ i, (J i).1 = (J₀ i).1 ∧ (J i).2.2 = (J₀ i).2.2),
      ← Finset.sum_coe_sort (s.filter _), Finset.sum_eq_zero (s := s.filter fun J ↦ ¬ _), add_zero]
    · refine Finset.sum_congr rfl fun J _ ↦ ?_
      have hJ := (Finset.mem_filter.1 J.2).2
      rw [map_smul, smul_eq_mul, hΦ, List.prod_ofFn]
      simp only [hχ, hJ, and_self, if_true, mul_pow, mul_div_assoc, Finset.prod_mul_distrib,
        map_mul, map_prod, map_pow, φ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
        Fintype.prod_prod_type, c, HAdic.squareParameter_C]
      ring
    · intro J hJ
      obtain ⟨hJs, hJn⟩ := Finset.mem_filter.1 hJ
      push Not at hJn
      obtain ⟨i, hi⟩ := hJn
      rw [map_smul, smul_eq_mul, hΦ, List.prod_ofFn, Finset.prod_eq_zero (Finset.mem_univ i),
        map_zero, mul_zero]
      rw [hχ, if_neg]
      exact fun hh ↦ hi hh.1 hh.2
  have hind := (linearIndependent_monoidHom (Multiplicative (Fin n × I → ℕ))
    (PowerSeries k)).comp φ hφ
  exact Fintype.linearIndependent_iff.1 hind (fun J ↦ g J)
    (funext fun L ↦ by simpa using key (Multiplicative.toAdd L))
    ⟨J₀, Finset.mem_filter.2 ⟨hJ₀, fun i ↦ ⟨rfl, rfl⟩⟩⟩

end Canon.FormalQuantumGroup

end
