import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.KirbyColour
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Basic

/-!
# The choice of the Kirby colours

Two Kirby colours of one degree differ by shifts of their parameters by multiples of `2 r`. A
value that does not see such a shift in any loop is the same for all choices.

## Main results

* `Canon.SpaceRibbonGraph.valueWithLoops_eq_of_shift`
-/

noncomputable section

open Finset
open scoped Manifold ContDiff

namespace Canon

/-- An expansion along formal combinations, given by lists of terms that may repeat. -/
theorem sum_piFinset_support_mul_eq {n : ℕ} {M κ : Type*} [Fintype κ]
    (Ω : Fin n → M →₀ ℂ) (v : Fin n → κ → M) (w : Fin n → κ → ℂ)
    (hΩ : ∀ i, Ω i = ∑ k, Finsupp.single (v i k) (w i k)) (Φ : (Fin n → M) → ℂ) :
    ∑ c ∈ Fintype.piFinset (fun i => (Ω i).support), (∏ i, Ω i (c i)) * Φ c =
      ∑ k : Fin n → κ, (∏ i, w i (k i)) * Φ fun i => v i (k i) := by
  classical
  let T : Fin n → Finset M := fun i => univ.image (v i) ∪ (Ω i).support
  calc _ = ∑ c ∈ Fintype.piFinset T, (∏ i, Ω i (c i)) * Φ c := by
        refine sum_subset (Fintype.piFinset_subset _ _ fun i => subset_union_right) fun c _ hc => ?_
        simp only [Fintype.mem_piFinset, not_forall, Finsupp.notMem_support_iff] at hc
        obtain ⟨i, hi⟩ := hc
        rw [prod_eq_zero (mem_univ i) hi, zero_mul]
    _ = ∑ c ∈ Fintype.piFinset T, ∑ k : Fin n → κ,
          if c = (fun i => v i (k i)) then (∏ i, w i (k i)) * Φ c else 0 := by
        refine sum_congr rfl fun c _ => ?_
        have h : ∀ i, Ω i (c i) = ∑ k, if v i k = c i then w i k else 0 := fun i => by
          simp only [hΩ i, Finsupp.finsetSum_apply, Finsupp.single_apply]
        simp only [h, Fintype.prod_sum, sum_mul]
        refine sum_congr rfl fun k _ => ?_
        split_ifs with hc
        · subst hc; simp
        · obtain ⟨i, hi⟩ : ∃ i, v i (k i) ≠ c i := by
            by_contra hn
            push Not at hn
            exact hc (funext fun i => (hn i).symm)
          rw [prod_eq_zero (mem_univ i) (if_neg hi), zero_mul]
    _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun k _ => ?_
        rw [sum_ite_eq' , if_pos (Fintype.mem_piFinset.2 fun i =>
          mem_union_left _ (mem_image_of_mem _ (mem_univ _)))]

namespace UnrolledWeightModule

variable {r : ℕ} [r.AtLeastTwo]

/-- The modified dimension has period `2 r` off the integers. -/
lemma modifiedDim_add_two_r_mul {a : ℂ} (ha : ∀ n : ℤ, a ≠ n) (t : ℤ) :
    modifiedDim r (a + 2 * ((r * t : ℤ) : ℂ)) = modifiedDim r a := by
  have h := modifiedDim_add_two_mul (r := r) ha (r * t)
  have hq : qBracket r (a + 2 * ((r * t : ℤ) : ℂ)) = qBracket r a := by
    simp only [qBracket]
    rw [show a + 2 * ((r * t : ℤ) : ℂ) = a + 2 * r * (t : ℂ) by push_cast; ring,
      show -(a + 2 * r * (t : ℂ)) = -a + 2 * r * ((-t : ℤ) : ℂ) by push_cast; ring, qPow_add,
      qPow_add r (-a), (qPow_eq_one_iff (NeZero.ne r)).2 ⟨t, rfl⟩,
      (qPow_eq_one_iff (NeZero.ne r)).2 ⟨-t, rfl⟩, mul_one, mul_one]
  rw [hq] at h
  refine mul_right_cancel₀ ?_ h
  rw [ne_eq, qBracket_eq_zero_iff (NeZero.ne r)]
  rintro ⟨n, hn⟩
  exact ha (r * n) (by push_cast; exact hn)

/-- Two parameters of one degree list their Kirby colours alike up to shifts by `2 r`. -/
lemma exists_kirbyColour_shift {α β : ℂ} (h : (QuotientAddGroup.mk α :
      ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = QuotientAddGroup.mk β) :
    ∃ (σ : Fin r ≃ Fin r) (t : Fin r → ℤ), ∀ k : Fin r,
      β + r - 1 - 2 * (k : ℕ) = α + r - 1 - 2 * (σ k : ℕ) + 2 * ((r * t k : ℤ) : ℂ) := by
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 h)
  simp only [zsmul_eq_mul] at hm
  have hr0 : (r : ℤ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne r)
  have hpos : (0 : ℤ) < r := by exact_mod_cast NeZero.pos r
  let f : Fin r → Fin r := fun k => ⟨(((k : ℕ) - m : ℤ) % r).toNat, by
    have := Int.emod_lt_of_pos ((k : ℕ) - m : ℤ) hpos
    have := Int.emod_nonneg ((k : ℕ) - m : ℤ) hr0
    omega⟩
  have hf : ∀ k, ((f k : ℕ) : ℤ) = ((k : ℕ) - m : ℤ) % r := fun k =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ hr0)
  have hinj : Function.Injective f := fun a b hab => by
    have e : ((a : ℕ) - m : ℤ) % r = ((b : ℕ) - m : ℤ) % r := by rw [← hf, ← hf, hab]
    have e' : ((a : ℕ) : ℤ) % r = ((b : ℕ) : ℤ) % r := by
      have := congrArg (fun x : ℤ => (x + m) % r) e
      simpa only [Int.emod_add_emod, sub_add_cancel] using this
    rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast a.isLt),
      Int.emod_eq_of_lt (by omega) (by exact_mod_cast b.isLt)] at e'
    exact Fin.ext (by exact_mod_cast e')
  refine ⟨Equiv.ofBijective f ⟨hinj, Finite.surjective_of_injective hinj⟩,
    fun k => -(((k : ℕ) - m : ℤ) / r), fun k => ?_⟩
  have e := Int.mul_ediv_add_emod ((k : ℕ) - m : ℤ) r
  rw [← hf] at e
  have e' : (r : ℂ) * ((((k : ℕ) - m : ℤ) / r : ℤ) : ℂ) + ((f k : ℕ) : ℂ) =
      ((k : ℕ) : ℂ) - m := by exact_mod_cast e
  show β + r - 1 - 2 * (k : ℕ) = α + r - 1 - 2 * (f k : ℕ) + _
  push_cast
  linear_combination -hm + 2 * e'

end UnrolledWeightModule

namespace SpaceRibbonGraph

open UnrolledWeightModule

variable {r : ℕ} [r.AtLeastTwo]

/-- If no loop sees a shift of its parameter by a multiple of `2 r`, the value does not depend on
the Kirby colours chosen in the given degrees. -/
theorem valueWithLoops_eq_of_shift (G : SpaceRibbonGraph r)
    (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (g : Fin L.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hshift : ∀ (hd : Disjoint L.image G.1.image) (a : Fin L.numComponents → ℂ)
      (i : Fin L.numComponents) (t : ℤ), (∀ j (n : ℤ), a j ≠ n) →
      (∀ j, QuotientAddGroup.mk (a j + r - 1) = g j) →
      (G.withLoops L (fun j => highestWeightModule r
          (Function.update a i (a i + 2 * ((r * t : ℤ) : ℂ)) j)) hd).value =
        (G.withLoops L (fun j => highestWeightModule r (a j)) hd).value)
    {Ω Ω' : Fin L.numComponents → UnrolledWeightModule r →₀ ℂ}
    (hΩ : ∀ i, IsKirbyColour r (g i) (Ω i)) (hΩ' : ∀ i, IsKirbyColour r (g i) (Ω' i)) :
    G.valueWithLoops L Ω = G.valueWithLoops L Ω' := by
  classical
  rw [valueWithLoops, valueWithLoops]
  split_ifs with hd
  swap; · rfl
  choose α hα hg hΩα using hΩ
  choose β hβ hg' hΩβ using hΩ'
  have hexp : ∀ γ : ℂ, kirbyColour r γ = ∑ k : Fin r,
      Finsupp.single (highestWeightModule r (γ + r - 1 - 2 * (k : ℕ)))
        (modifiedDim r (γ + r - 1 - 2 * (k : ℕ))) := fun γ =>
    (Fin.sum_univ_eq_sum_range (fun k => Finsupp.single
      (highestWeightModule r (γ + r - 1 - 2 * k)) (modifiedDim r (γ + r - 1 - 2 * k))) r).symm
  let Φ : (Fin L.numComponents → UnrolledWeightModule r) → ℂ := fun c =>
    (G.withLoops L c hd).value
  show ∑ c ∈ Fintype.piFinset _, _ * Φ c = ∑ c ∈ Fintype.piFinset _, _ * Φ c
  rw [sum_piFinset_support_mul_eq Ω _ _ (fun i => (hΩα i).trans (hexp _)) Φ,
    sum_piFinset_support_mul_eq Ω' _ _ (fun i => (hΩβ i).trans (hexp _)) Φ]
  choose σ t ht using fun i => exists_kirbyColour_shift (r := r) ((hg i).trans (hg' i).symm)
  let a : (Fin L.numComponents → Fin r) → Fin L.numComponents → ℂ :=
    fun k i => α i + r - 1 - 2 * (σ i (k i) : ℕ)
  have ha : ∀ k i (n : ℤ), a k i ≠ n := fun k i n h =>
    hα i (n - r + 1 + 2 * (σ i (k i) : ℕ)) (by simp only [a] at h; push_cast; linear_combination h)
  have hdeg : ∀ k i, QuotientAddGroup.mk (a k i + r - 1) = g i := fun k i => by
    rw [← hg i]
    refine QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2
      ⟨(σ i (k i) : ℤ) - r + 1, ?_⟩)
    simp only [a, zsmul_eq_mul]; push_cast; ring
  rw [← (Equiv.piCongrRight σ).sum_comp]
  refine sum_congr rfl fun k _ => ?_
  let b : ℂ → ℤ → ℂ := fun x s => x + 2 * ((r * s : ℤ) : ℂ)
  have hstep : ∀ S : Finset (Fin L.numComponents),
      Φ (fun i => highestWeightModule r (S.piecewise (fun i => b (a k i) (t i (k i))) (a k) i)) =
        Φ fun i => highestWeightModule r (a k i) := by
    intro S
    induction S using Finset.induction with
    | empty => simp
    | @insert i S hi ih =>
      rw [← ih, piecewise_insert]
      set x := S.piecewise (fun i => b (a k i) (t i (k i))) (a k) with hx
      have hxi : x i = a k i := piecewise_eq_of_notMem _ _ _ hi
      rw [← hxi]
      refine hshift hd x i (t i (k i)) (fun j n h => ?_) fun j => ?_
      · simp only [hx, Finset.piecewise] at h
        split_ifs at h
        · exact ha k j (n - 2 * (r * t j (k j))) (by simp only [b] at h; push_cast at h ⊢; linear_combination h)
        · exact ha k j n h
      · simp only [hx, Finset.piecewise]
        split_ifs
        · rw [← hdeg k j]
          refine QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2
            ⟨-(r * t j (k j)), ?_⟩)
          simp only [b, zsmul_eq_mul]; push_cast; ring
        · exact hdeg k j
  have h := hstep univ
  simp only [piecewise_univ, b] at h
  simp only [Equiv.piCongrRight_apply, Pi.map_apply]
  rw [show (fun i => highestWeightModule r (β i + r - 1 - 2 * (k i : ℕ))) =
      fun i => highestWeightModule r (a k i + 2 * ((r * t i (k i) : ℤ) : ℂ)) from
    funext fun i => by rw [ht i (k i)], h]
  refine congrArg (· * _) (prod_congr rfl fun i _ => ?_)
  rw [ht i (k i)]
  exact (modifiedDim_add_two_r_mul (ha k i) _).symm

end SpaceRibbonGraph

end Canon
