import Canon.Skein.Stated.Bigon.Sanity

namespace BigonFurtherChecks

open Set ArcMarkedSurface

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- The hole centres of `D(n)` on `y = 0` are symmetric about the origin: the `k`-th and the
`(n - 1 - k)`-th are opposite.
See more: none; a fact of the library's model `diskWithHoles`, serving Bₙ.
Catalogue: qt-def-punctured-bigon. -/
theorem holeCentre_rev (n : ℕ) (k : Fin n) :
    (((Fin.rev k : ℕ) : ℝ) + 1) / (n + 1) - 1 / 2 = -((((k : ℕ) : ℝ) + 1) / (n + 1) - 1 / 2) := by
  have hk : (k : ℕ) + 1 ≤ n := k.2
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hr : ((Fin.rev k : ℕ) : ℝ) = n - 1 - k := by
    rw [Fin.val_rev, Nat.cast_sub hk]
    push_cast
    ring
  rw [hr]
  field_simp
  ring

/-- The 180° rotation `p ↦ -p` maps `D(n)` into itself.
See more: none; a fact of the library's model `diskWithHoles`, serving Bₙ.
Catalogue: qt-def-punctured-bigon. -/
theorem neg_mem_diskWithHoles {n : ℕ} {p : ℝ × ℝ} (hp : p ∈ diskWithHoles n) :
    -p ∈ diskWithHoles n := by
  refine ⟨?_, ?_⟩
  · rw [mem_closedBall_zero_iff, norm_neg, ← mem_closedBall_zero_iff]
    exact hp.1
  · rw [mem_iUnion, not_exists]
    intro k hk
    refine hp.2 (mem_iUnion.2 ⟨Fin.rev k, ?_⟩)
    rw [Metric.mem_ball] at hk ⊢
    rw [holeCentre_rev]
    generalize (((k : ℕ) : ℝ) + 1) / (n + 1) - 1 / 2 = c at hk ⊢
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hk ⊢
    rw [Prod.fst_neg, Prod.snd_neg] at hk
    have e1 : |p.1 - -c| = |-p.1 - c| := by
      rw [← abs_neg]
      congr 1
      ring
    have e2 : |p.2 - 0| = |-p.2 - 0| := by
      rw [← abs_neg]
      congr 1
      ring
    rw [e1, e2]
    exact hk

/-- The 180° rotation of `D(n)`: an involutive self-homeomorphism `p ↦ -p`.
See more: none; a fact of the library's model `diskWithHoles`, serving Bₙ.
Catalogue: qt-def-punctured-bigon. -/
theorem exists_rotation_diskWithHoles (n : ℕ) :
    ∃ r : diskWithHoles n ≃ₜ diskWithHoles n, Function.Involutive r ∧
      ∀ p, (r p : ℝ × ℝ) = -(p : ℝ × ℝ) :=
  ⟨{ toFun := fun p => ⟨-(p : ℝ × ℝ), neg_mem_diskWithHoles p.2⟩
     invFun := fun p => ⟨-(p : ℝ × ℝ), neg_mem_diskWithHoles p.2⟩
     left_inv := fun p => Subtype.ext (neg_neg (p : ℝ × ℝ))
     right_inv := fun p => Subtype.ext (neg_neg (p : ℝ × ℝ))
     continuous_toFun := continuous_subtype_val.neg.subtype_mk _
     continuous_invFun := continuous_subtype_val.neg.subtype_mk _ },
    fun p => Subtype.ext (neg_neg (p : ℝ × ℝ)), fun _ => rfl⟩

/-- Turning a chart of `Bₙ` by 180°: for any chart `h : F ≃ₜ D(n)` with every edge on the outer
circle, `x ↦ -h x` is again such a chart.
See more: none; a fact of the library's model `diskWithHoles`, serving Bₙ.
Catalogue: qt-def-punctured-bigon. -/
theorem exists_rotated_chart (S : ArcMarkedSurface 𝓝 F) {n : ℕ} (h : F ≃ₜ diskWithHoles n)
    (hh : ∀ a t, ‖(h (S.edge a t) : ℝ × ℝ)‖ = 1) :
    ∃ h' : F ≃ₜ diskWithHoles n, (∀ a t, ‖(h' (S.edge a t) : ℝ × ℝ)‖ = 1) ∧
      ∀ x, (h' x : ℝ × ℝ) = -(h x : ℝ × ℝ) := by
  obtain ⟨r, -, hr⟩ := exists_rotation_diskWithHoles n
  refine ⟨h.trans r, fun a t => ?_, fun x => hr (h x)⟩
  rw [Homeomorph.trans_apply, hr, norm_neg]
  exact hh a t

/-- The standard model at `n = 0`: the square `[-1,1]²` with its lower side as `e_l` and its upper
side as `e_r` is `B₀` with those labels.
See more: costantino-le-stated-skein, Example 4.21 (definition of Bₙ).
Catalogue: qt-def-punctured-bigon. -/
theorem squareBigon_isPuncturedPolygonTwo_zero :
    GluedBigons.bigon.IsPuncturedPolygon 2 0 ∧ false ≠ true :=
  ⟨GluedBigons.isBigon_bigon, Bool.false_ne_true⟩

end BigonFurtherChecks
