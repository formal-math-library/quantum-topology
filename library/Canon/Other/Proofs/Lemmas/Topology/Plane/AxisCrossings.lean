import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SmoothLoop
import Canon.Other.Proofs.Lemmas.Topology.Plane.AxisPunctures

/-!
# The word of a loop from its crossings with the axis

A closed curve in the plane without the first points of the axis is cut by times into stretches
that run alternately in the closed lower and the closed upper half plane. It represents the product
of the loops between the gaps that it passes at the ends of the upper stretches, the first stretch
to the right.

## Main results

* `Canon.AxisPunctures.loopRepresents_of_alternating`
-/

noncomputable section

open Set Function
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient (mk)

namespace Canon.AxisPunctures

variable {n : ℕ}

/-- A point with exactly the punctures before `j` to its left is joined to the gap `j` along the
axis inside both slit planes. -/
theorem joinedIn_gap_of_left {z : complement n} {j : ℕ} (him : z.1.im = 0)
    (hj : ∀ k : Fin n, ((k : ℕ) < j → ((k : ℕ) : ℝ) < z.1.re) ∧
      (j ≤ (k : ℕ) → z.1.re < (k : ℕ))) :
    JoinedIn (slit n 1 ∩ slit n (-1)) (gap n j) z := by
  have key : ∀ u ∈ Icc (0 : ℝ) 1, ∀ k : Fin n, (1 - u) * (gap n j).1.re + u * z.1.re ≠ (k : ℕ) := by
    intro u hu k
    rw [gap_re]
    rcases lt_or_ge (k : ℕ) j with h | h
    · have h' : ((k : ℕ) : ℝ) + 1 ≤ j := by exact_mod_cast h
      exact (convex_Ioi ((k : ℕ) : ℝ) (Set.mem_Ioi.2 (show ((k : ℕ) : ℝ) < (j : ℝ) - 1 / 2 by
        linarith)) ((hj k).1 h) (by linarith [hu.2]) hu.1 (by ring)).ne'
    · have h' : (j : ℝ) ≤ (k : ℕ) := by exact_mod_cast h
      exact (convex_Iio ((k : ℕ) : ℝ) (Set.mem_Iio.2 (show (j : ℝ) - 1 / 2 < ((k : ℕ) : ℝ) by
        linarith)) ((hj k).2 h) (by linarith [hu.2]) hu.1 (by ring)).ne
  let p : Path (gap n j) z :=
    { toFun := fun u => ⟨((1 - u : ℝ) * (gap n j).1.re + u * z.1.re : ℝ), fun k hk =>
        key u u.2 k (by simpa using congrArg Complex.re hk)⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        fun_prop
      source' := Subtype.ext (by simp [gap])
      target' := Subtype.ext (Complex.ext (by simp) (by simp [him])) }
  refine ⟨p, fun u => ?_⟩
  constructor <;> exact mem_slit_of_re fun k h => key u u.2 k (by simpa [p] using h)

/-- A closed curve whose stretches between the times `τ i` lie alternately in the closed lower and
the closed upper half plane, and that has at `τ i` the punctures before `j i` on its left,
represents the product of the loops between the gaps at the ends of its upper stretches. -/
theorem loopRepresents_of_alternating {K : ℕ} (γ : C(ℝ, complement n)) (hp : Periodic γ 1)
    (τ : ℕ → ℝ) (hτ : τ (2 * K) = τ 0 + 1) (j : ℕ → ℕ) (hj₀ : j (2 * K) = j 0)
    (him : ∀ i ≤ 2 * K, (γ (τ i)).1.im = 0)
    (hgap : ∀ i ≤ 2 * K, ∀ k : Fin n, ((k : ℕ) < j i → ((k : ℕ) : ℝ) < (γ (τ i)).1.re) ∧
      (j i ≤ (k : ℕ) → (γ (τ i)).1.re < (k : ℕ)))
    (hlow : ∀ i < K, ∀ t ∈ uIcc (τ (2 * i)) (τ (2 * i + 1)), (γ t).1.im ≤ 0)
    (hupp : ∀ i < K, ∀ t ∈ uIcc (τ (2 * i + 1)) (τ (2 * i + 2)), 0 ≤ (γ t).1.im) :
    LoopRepresents γ
      ((List.ofFn fun i : Fin K => span n (j (2 * i + 1)) (j (2 * i + 2))).reverse.prod) := by
  choose s hs using fun i (h : i ≤ 2 * K) => joinedIn_gap_of_left (him i h) (hgap i h)
  let S : ∀ a b : ℝ, Quotient (γ a) (γ b) := fun a b => mk ((Path.segment a b).map γ.continuous)
  have hS : ∀ a b c, (S a b).trans (S b c) = S a c := fun a b c => by
    simp only [S, ← Path.Homotopic.Quotient.mk_trans, ← Path.map_trans]
    exact Path.Homotopic.Quotient.eq.2 ((SimplyConnectedSpace.paths_homotopic _ _).map γ)
  have hseg : ∀ {a b : ℝ} {P : Set (complement n)}, (∀ t ∈ uIcc a b, γ t ∈ P) →
      ∀ u, (Path.segment a b).map γ.continuous u ∈ P := fun {a b P} h u => by
    refine h _ ?_
    rw [← segment_eq_uIcc, ← Path.range_segment]
    exact mem_range_self u
  have hmem : ∀ {ε : ℝ}, ε = 1 ∨ ε = -1 → ∀ i (hi : i ≤ 2 * K), ∀ u, s i hi u ∈ slit n ε :=
    fun {ε} hε i hi u => hε.elim (fun e => e ▸ (hs i hi u).1) fun e => e ▸ (hs i hi u).2
  -- the connection of the base point with the point at the time `τ i`
  let c : ∀ i ≤ 2 * K, Quotient (base n) (γ (τ i)) := fun i hi =>
    (below n (j i)).trans (mk (s i hi))
  have low : ∀ i (hi : i < K), (c (2 * i) (by omega)).trans (S (τ (2 * i)) (τ (2 * i + 1))) =
      c (2 * i + 1) (by omega) := by
    intro i hi
    simp only [c, below, S, ← Path.Homotopic.Quotient.mk_trans]
    refine mk_eq_mk (.inr rfl) _ _ (fun u => ?_) fun u => ?_
    · have hmid := hseg (P := slit n (-1)) fun t ht =>
        mem_slit_of_im (ε := -1) (by norm_num) (by linarith [hlow i hi t ht])
      simp only [Path.trans_apply]
      split_ifs
      exacts [(joinedIn_base _).somePath_mem _, hmem (.inr rfl) _ (by omega) _, hmid _]
    · simp only [Path.trans_apply]
      split_ifs
      exacts [(joinedIn_base _).somePath_mem _, hmem (.inr rfl) _ (by omega) _]
  have upp : ∀ i (hi : i < K),
      FundamentalGroup.fromPath (((c (2 * i + 1) (by omega)).trans
        (S (τ (2 * i + 1)) (τ (2 * i + 2)))).trans (c (2 * i + 2) (by omega)).symm) =
        span n (j (2 * i + 1)) (j (2 * i + 2)) := by
    intro i hi
    have hmid : ((mk (s (2 * i + 1) (by omega))).trans
        (S (τ (2 * i + 1)) (τ (2 * i + 2)))).trans (mk (s (2 * i + 2) (by omega))).symm =
        above n (j (2 * i + 1)) (j (2 * i + 2)) := by
      simp only [S, ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans]
      refine mk_eq_above _ fun u => ?_
      have hm := hseg (P := slit n 1) fun t ht =>
        mem_slit_of_im one_ne_zero (by linarith [hupp i hi t ht])
      simp only [Path.trans_apply, Path.symm_apply]
      split_ifs
      exacts [hmem (.inl rfl) _ (by omega) _, hm _, hmem (.inl rfl) _ (by omega) _]
    rw [span, ← hmid]
    congr 1
    simp only [c, Path.Homotopic.Quotient.trans_assoc]
    congr 3
    simp only [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans, below,
      Path.trans_symm]
  have key : ∀ m (hm : m ≤ K), FundamentalGroup.fromPath
      (((c 0 (by omega)).trans (S (τ 0) (τ (2 * m)))).trans (c (2 * m) (by omega)).symm) =
        (List.ofFn fun i : Fin m => span n (j (2 * i + 1)) (j (2 * i + 2))).reverse.prod := by
    intro m hm
    induction m with
    | zero =>
      rw [List.ofFn_zero, List.reverse_nil, List.prod_nil,
        show S (τ 0) (τ (2 * 0)) = Quotient.refl _ by
          simp only [S, ← Path.Homotopic.Quotient.mk_refl]
          exact congrArg mk (Path.ext (funext fun u => by simp)),
        Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.trans_symm]
      rfl
    | succ m ih =>
      rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.prod_cons]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [← ih (by omega), ← upp m (by omega), ← low m (by omega), FundamentalGroup.mul_def]
      simp only [FundamentalGroup.fromPath, FundamentalGroup.fromArrow]
      show ((c 0 _).trans (S (τ 0) (τ (2 * m + 2)))).trans (c (2 * m + 2) (by omega)).symm = _
      rw [← hS (τ 0) (τ (2 * m)) (τ (2 * m + 2)), ← hS (τ (2 * m)) (τ (2 * m + 1)) (τ (2 * m + 2))]
      simp only [Path.Homotopic.Quotient.trans_assoc]
      rw [← Path.Homotopic.Quotient.trans_assoc (c (2 * m) (by omega)).symm (c (2 * m) (by omega)),
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
  -- the curve started at the first time
  let γ' : ℝ → complement n := fun t => γ (t + τ 0)
  have h0 : γ' 0 = γ (τ 0) := congrArg γ (zero_add _)
  let ℓ : Path (γ' 0) (γ' 0) := ((Path.segment (τ 0) (τ (2 * K))).map γ.continuous).cast h0
    (h0.trans (by rw [hτ, hp]))
  obtain ⟨p, hpc⟩ := Path.Homotopic.Quotient.mk_surjective (c 0 (Nat.zero_le _))
  have h' : LoopRepresents γ'
      ((List.ofFn fun i : Fin K => span n (j (2 * i + 1)) (j (2 * i + 2))).reverse.prod) := by
    refine ⟨ℓ, p.cast rfl h0, fun u => ?_, ?_⟩
    · simp [ℓ, γ', hτ, AffineMap.lineMap_apply_module]
      congr 1
      ring
    · rw [← key K le_rfl]
      congr 1
      have e : γ (τ (2 * K)) = γ (τ 0) := by rw [hτ, hp]
      have hc : ∀ (i i' : ℕ) (hi : i ≤ 2 * K) (hi' : i' ≤ 2 * K) (e : γ (τ i) = γ (τ i')),
          j i = j i' → c i hi = (c i' hi').cast rfl e := fun i i' hi hi' e hjj => by
        simp only [c, below]
        rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans,
          ← Path.Homotopic.Quotient.mk_cast]
        refine mk_eq_mk (.inr rfl) _ _ (fun u => ?_) fun u => ?_ <;>
          simp only [Path.cast_coe, Path.trans_apply] <;> split_ifs
        exacts [(joinedIn_base _).somePath_mem _, hmem (.inr rfl) _ hi _,
          (joinedIn_base _).somePath_mem _, hmem (.inr rfl) _ hi' _]
      rw [hc _ 0 le_rfl (Nat.zero_le _) e hj₀, ← hpc]
      simp only [S, ℓ, ← Path.Homotopic.Quotient.mk_cast, ← Path.Homotopic.Quotient.mk_symm,
        ← Path.Homotopic.Quotient.mk_trans]
      refine congrArg mk (Path.ext (funext fun u => ?_))
      simp only [Path.trans_apply, Path.symm_apply, Path.cast_coe, comp_apply]
  let H : C(ℝ × ℝ, complement n) := γ.comp ⟨fun x => x.2 + (1 - x.1) * τ 0, by fun_prop⟩
  have e₁ : (fun t => H (1, t)) = γ := funext fun t => by simp [H]
  rw [← e₁]
  refine LoopRepresents.of_homotopy (H := H) (fun u t => ?_) ?_
  · simp only [H, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    rw [add_right_comm, hp]
  · simpa [H, γ'] using h'

end Canon.AxisPunctures

end
