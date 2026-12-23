/-
Tests for systems of curves in standard position.
-/
import Canon.Lemmas.Links3.Surface.TorusLines
import Canon.Published3.Surface.StandardPair

/-!
# Tests for systems of curves in standard position

* Laws: the position is symmetric, the number of common curves is determined by the two systems and
  is at most that of the curves, and other numberings of the curves do not matter.
* Examples: a system together with itself, in which all curves are common; the closed geodesics of
  slopes `0` and `∞` on the torus, which cross once.
* Non-examples on the torus: curves that cross twice, curves that touch, parallel curves, and two
  pairs of parallel curves that all cross each other once.
-/

namespace Published3.StandardPairSanity

section

open Set TorusLines Trisection
open scoped Manifold ContDiff Real

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {g k : ℕ}
  {α β : Fin g → Circle → S}

/-- Law. Standard position is symmetric in the two systems. -/
theorem symm (h : IsStandardPair k α β) : IsStandardPair k β α := by
  obtain ⟨ha, hb, e, hk, hc, hd⟩ := h
  refine ⟨hb, ha, e.symm, ?_, fun j hj => ?_, fun j i hij => ?_⟩
  · rw [← hk, ← ncard_image_of_injective {i | range (α i) = range (β (e i))} e.injective]
    congr 1
    refine Subset.antisymm (fun j (hj : range (β j) = _) => ⟨e.symm j, ?_, e.apply_symm_apply j⟩) ?_
    · exact hj.symm.trans (by rw [e.apply_symm_apply])
    · rintro _ ⟨i, hi : range (α i) = _, rfl⟩
      exact hi.symm.trans (by rw [e.symm_apply_apply])
  · obtain ⟨s, t, he, hr, hl⟩ := hc (e.symm j) (by rw [e.apply_symm_apply]; exact hj.symm)
    rw [e.apply_symm_apply] at he hr hl
    refine ⟨t, s, he.symm, by rw [inter_comm, hr, he], ?_⟩
    exact (LinearIndependent.pair_symm_iff).1 hl
  · exact (hd i j fun h => hij (by rw [h, e.symm_apply_apply])).symm

/-- Value. The number `k` counts the curves of one system that are also in the other one. -/
theorem ncard_common (h : IsStandardPair k α β) :
    {i | ∃ j, range (α i) = range (β j)}.ncard = k := by
  obtain ⟨-, -, e, hk, -, hd⟩ := h
  rw [← hk]
  congr 1
  refine Subset.antisymm (fun i ⟨j, hj⟩ => ?_) fun i hi => ⟨e i, hi⟩
  by_contra hi
  have hd' := hd i j fun h => hi (hj.trans (by rw [h]))
  rw [← hj, disjoint_self] at hd'
  exact (range_nonempty (α i)).ne_empty hd'

/-- Value. There are at most as many common curves as curves. -/
theorem le (h : IsStandardPair k α β) : k ≤ g := by
  rw [← ncard_common h]
  exact (ncard_le_card _).trans_eq (Nat.card_fin g)

/-- Law. The numberings of the curves do not matter. -/
theorem renumber (h : IsStandardPair k α β) (σ τ : Equiv.Perm (Fin g)) :
    IsStandardPair k (α ∘ σ) (β ∘ τ) := by
  obtain ⟨ha, hb, e, hk, hc, hd⟩ := h
  refine ⟨⟨fun i => ha.1 _, fun i j hij => ha.2 (σ.injective.ne hij)⟩,
    ⟨fun i => hb.1 _, fun i j hij => hb.2 (τ.injective.ne hij)⟩,
    (σ.trans e).trans τ.symm, ?_, fun i hi => ?_, fun i j hij => hd _ _ fun h => hij ?_⟩
  · rw [← hk, eq_comm, ← ncard_preimage_of_injective_subset_range σ.injective fun i _ =>
      σ.surjective i]
    congr 1
    ext i
    simp
  · simp only [Function.comp_apply, Equiv.trans_apply, Equiv.apply_symm_apply] at hi ⊢
    exact hc _ hi
  · simp [← h]

/-- Example. A system is in standard position with itself, all its curves being common. -/
theorem self (h : IsMulticurve ∞ (𝓡 2) α) : IsStandardPair g α α :=
  ⟨h, h, Equiv.refl _, by simp, fun i hi => absurd rfl hi, fun _ _ hij => h.2 hij.symm⟩

/-- Two single curves in standard position are equal or cross once. -/
theorem single {a b : Circle → S} (h : IsStandardPair k (fun _ : Fin 1 => a) fun _ => b) :
    range a = range b ∨ CrossOnce a b := by
  obtain ⟨-, -, e, -, hc, -⟩ := h
  exact or_iff_not_imp_left.2 (hc 0)

/-- Example. The closed geodesics of the slopes `0` and `∞` on the torus are in standard position
without a common curve. -/
theorem torus : IsStandardPair 0 (fun _ : Fin 1 => line 0 1 0) fun _ => line 0 0 1 := by
  have he : line 0 1 0 (Circle.exp 0) = line 0 0 1 (Circle.exp 0) :=
    line_exp_eq_iff.2 ⟨⟨0, by simp⟩, 0, by simp⟩
  refine ⟨⟨fun _ => isSmoothEmbedding_line isCoprime_one_left, fun i j hij =>
    absurd (Subsingleton.elim i j) hij⟩, ⟨fun _ => isSmoothEmbedding_line isCoprime_one_right,
    fun i j hij => absurd (Subsingleton.elim i j) hij⟩, Equiv.refl _, ?_, fun _ _ => ?_,
    fun i j hij => absurd (Subsingleton.elim j i) hij⟩
  · rw [ncard_eq_zero]
    exact eq_empty_of_forall_notMem fun _ h => range_ne_range h
  · refine ⟨0, 0, he, ?_, ?_⟩
    · rw [range_inter_range]
      have := horizontal_exp (p := 0) 0
      simp at this
      simp [this]
    · rw [velocity_line, velocity_line]
      refine TorusCurves.linearIndependent_pair ?_
      simp [Real.pi_ne_zero]

/-- Non-example. A curve that runs twice around a circle is not allowed in either system. -/
theorem not_double : ¬ IsStandardPair k (fun _ : Fin 1 => fun u => line 0 1 0 (u ^ 2))
      (fun _ => line 0 1 0) ∧
    ¬ IsStandardPair k (fun _ : Fin 1 => line 0 1 0) fun _ => fun u => line 0 1 0 (u ^ 2) := by
  have h : ¬ IsMulticurve ∞ (𝓡 2) fun _ : Fin 1 => fun u => line 0 1 0 (u ^ 2) := fun h => by
    have h1 := (h.1 0).isEmbedding.injective (a₁ := Circle.exp π) (a₂ := Circle.exp 0)
      (congrArg (line 0 1 0) (by
        rw [pow_two, ← Circle.exp_add, ← two_mul, Circle.exp_two_pi, Circle.exp_zero, one_pow]))
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
    exact not_turn (m := m) (by linarith)
  exact ⟨fun h' => h h'.1, fun h' => h h'.2⟩

/-- Non-example. Curves that cross twice are not in standard position: the closed geodesics of the
slopes `0` and `2` on the torus. -/
theorem not_twice : ¬ IsStandardPair k (fun _ : Fin 1 => line 0 1 0) fun _ => line 0 1 2 := by
  have hpi := Real.pi_ne_zero
  intro h
  rcases single h with h | ⟨s, t, -, hr, -⟩
  · exact range_ne_range_two h
  · have h0 : line 0 1 0 (Circle.exp 0) ∈ range (line 0 1 0) ∩ range (line 0 1 2) :=
      ⟨⟨_, rfl⟩, Circle.exp 0, line_exp_eq_iff.2 ⟨⟨0, by simp⟩, 0, by simp⟩⟩
    have h1 : line 0 1 0 (Circle.exp π) ∈ range (line 0 1 0) ∩ range (line 0 1 2) :=
      ⟨⟨_, rfl⟩, Circle.exp π, line_exp_eq_iff.2 ⟨⟨0, by simp⟩, 1, by simp; field_simp⟩⟩
    rw [hr, mem_singleton_iff] at h0 h1
    obtain ⟨m, hm⟩ := exists_int_of_line_eq isCoprime_one_left (h1.trans h0.symm)
    exact not_turn hm

/-- Non-example. Parallel curves are not in standard position. -/
theorem not_parallel :
    ¬ IsStandardPair k (fun _ : Fin 1 => line 0 1 0) fun _ => line !₂[0, 1 / 2] 1 0 := by
  intro h
  have hd : Disjoint (range (line 0 1 0)) (range (line !₂[0, 1 / 2] 1 0)) :=
    disjoint_horizontal fun n hn => by
      have : (1 : ℤ) + 2 * n = 0 := by
        have : (1 : ℝ) + 2 * n = 0 := by simp at hn; linarith
        exact_mod_cast this
      omega
  rcases single h with h | ⟨s, t, he, -, -⟩
  · rw [← h, disjoint_self] at hd
    exact (range_nonempty _).ne_empty hd
  · exact disjoint_left.1 hd ⟨_, rfl⟩ ⟨_, he.symm⟩

/-- Non-example. Two pairs of parallel curves that all cross each other once are not in standard
position. -/
theorem not_grid : ¬ IsStandardPair k ![line 0 1 0, line !₂[0, 1 / 2] 1 0]
    ![line 0 0 1, line !₂[1 / 2, 0] 0 1] := by
  rintro ⟨-, -, e, -, -, hd⟩
  have h : ∀ i j, ¬ Disjoint (range (![line 0 1 0, line !₂[0, 1 / 2] 1 0] i))
      (range (![line 0 0 1, line !₂[1 / 2, 0] 0 1] j)) := fun i j => by
    rw [not_disjoint_iff_nonempty_inter]
    fin_cases i <;> fin_cases j <;> exact range_inter_range ▸ singleton_nonempty _
  obtain ⟨j, hj⟩ := exists_ne (e 0)
  exact h 0 j (hd 0 j hj)

/-- Non-example. Curves that touch are not in standard position, although they have exactly one
common point. -/
theorem not_tangent : ¬ IsStandardPair k (TorusCurves.curves TorusCurves.tangent π 0)
    (TorusCurves.curves TorusCurves.tangent π 1) := by
  have hpi := Real.pi_ne_zero
  have he := TorusCurves.curves_eq_iff TorusCurves.tangent π 0 0
  rintro ⟨-, -, e, -, hc, -⟩
  obtain ⟨s, t, hst, -, hl⟩ := hc 0 fun h => by
    have h1 : TorusCurves.curves TorusCurves.tangent π 0 0 (Circle.exp π) ∈
        range (TorusCurves.curves TorusCurves.tangent π 1 (e 0)) := h ▸ ⟨_, rfl⟩
    obtain ⟨v, hv⟩ := h1
    rw [Subsingleton.elim (e 0) 0] at hv
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (((he _ _).1.1 hv.symm).1.trans Circle.exp_zero.symm)
    exact not_turn (m := m) (by linarith)
  rw [Subsingleton.elim (e 0) 0] at hst hl
  obtain ⟨hs, ht⟩ := (he _ _).1.1 hst
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (ht.trans Circle.exp_zero.symm)
  rw [show velocity (TorusCurves.curves TorusCurves.tangent π 1 0) t =
    velocity (TorusCurves.curves TorusCurves.tangent π 0 0) s from ?_] at hl
  · exact absurd (hl.injective (a₁ := 0) (a₂ := 1) rfl) (by decide)
  · refine (TorusCurves.mfderiv_curves _ _ 1 0 t).trans
      (Eq.trans ?_ (TorusCurves.mfderiv_curves _ _ 0 0 s).symm)
    simp [TorusCurves.vel, TorusCurves.dir, TorusCurves.angles, TorusCurves.tangent,
      Real.deriv_sin, hm]
    rfl

end

end Published3.StandardPairSanity
