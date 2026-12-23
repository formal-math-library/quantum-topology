import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.HigherCat.ExtendedSingular
import Canon.TangleGeneral.Generation.Proofs.Pair.AlignedMember
import Canon.TangleGeneral.Generation.Proofs.SmoothParameters

/-!
# Every turn is joined to an aligned one

A horizontal unit vector is joined inside the horizontal sphere to a unit vector along the second
last coordinate, in whichever direction is within a right angle of it.  Run backwards before a turn,
this path joins the turn to one that starts aligned.  So every component of turns with signs and
smooth starting directions has a vertex with an aligned turn.

## Main results

* `TangleGeneral.Generation.exists_joined_isAligned`: a path to an aligned turn.
* `TangleGeneral.Generation.exists_isAligned_vertex`, `exists_isAligned_turn_vertex`: aligned
  vertices in every component, with or without signs.
-/

open CategoryTheory Simplicial Opposite Metric HigherBord HigherCat
open scoped unitInterval RealInnerProductSpace

noncomputable section

namespace TangleGeneral.Generation

variable {r k m : ℕ}

/-- A path of horizontal unit vectors from the start of a turn moves the turn to one starting at
its end: the path is run backwards before the turn. -/
theorem exists_joined_start_eq (γ : Turn r k) (p : ℝ → EuclideanSpace ℝ (Fin r ⊕ Fin (k + 1)))
    (hp : Continuous p) (hunit : ∀ x, ‖p x‖ = 1) (hlast : ∀ x, p x (Sum.inr (Fin.last k)) = 0)
    (h₀ : p 0 = startVector γ) :
    ∃ δ : Turn r k, startVector δ = p 1 ∧ Joined γ δ := by
  classical
  let S := sphere (0 : EuclideanSpace ℝ (Fin r ⊕ Fin (k + 1))) 1
  let f : ℝ × I → S := fun q =>
    if (q.2 : ℝ) * (1 + q.1) ≤ q.1 then
      ⟨p (q.1 - q.2 * (1 + q.1)), mem_sphere_zero_iff_norm.2 (hunit _)⟩
    else γ.1 (Set.projIcc 0 1 zero_le_one ((q.2 : ℝ) * (1 + q.1) - q.1))
  have hτ : Continuous fun q : ℝ × I => (q.2 : ℝ) * (1 + q.1) :=
    (continuous_subtype_val.comp continuous_snd).mul (continuous_const.add continuous_fst)
  have hf : Continuous f := by
    refine continuous_if_le hτ continuous_fst
      ((hp.comp (continuous_fst.sub hτ)).subtype_mk fun q => _).continuousOn
      (γ.1.continuous.comp (continuous_projIcc.comp (hτ.sub continuous_fst))).continuousOn
      fun q hq => Subtype.ext ?_
    simp [hq, h₀, startVector, Turn.start]
  have hlast' : ∀ s : ℝ, 0 ≤ s →
      (f (s, 0) : EuclideanSpace ℝ (Fin r ⊕ Fin (k + 1))) (Sum.inr (Fin.last k)) = 0 :=
    fun s hs => by simp [f, hs, hlast]
  have hend : ∀ s : ℝ, f (s, 1) = upward r k := fun s => by
    simp [f, γ.2.2]
  let L : C(I, C(I, S)) :=
    (⟨fun q => f (q.1, q.2), hf.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩ : C(I × I, S)).curry
  let P : C(I, Turn r k) :=
    ⟨fun t => ⟨L t, hlast' t t.2.1, hend t⟩, L.continuous.subtype_mk _⟩
  have hP₀ : P 0 = γ := Subtype.ext (ContinuousMap.ext fun τ => by
    change f (((0 : I) : ℝ), τ) = γ.1 τ
    rcases eq_or_lt_of_le τ.2.1 with h | h
    · obtain rfl : τ = 0 := Subtype.ext h.symm
      exact Subtype.ext (by simp [f, h₀, startVector, Turn.start])
    · simp [f, h.not_ge])
  exact ⟨P 1, by simp [P, L, f, startVector, Turn.start], ⟨⟨P, hP₀, rfl⟩⟩⟩

/-- **Every turn is joined to one starting along the second last coordinate.** -/
theorem exists_joined_isAligned (γ : Turn 0 (m + 1)) :
    ∃ δ : Turn 0 (m + 1), IsAligned δ ∧ Joined γ δ := by
  classical
  let u := startVector γ
  have hu : ‖u‖ = 1 := norm_eq_of_mem_sphere (γ.1 0)
  let e : EuclideanSpace ℝ (Fin 0 ⊕ Fin (m + 2)) :=
    EuclideanSpace.single (Sum.inr (Fin.last m).castSucc)
      (if 0 ≤ u (Sum.inr (Fin.last m).castSucc) then 1 else -1)
  have he : ‖e‖ = 1 := by
    simp only [e]
    split_ifs <;> simp
  have hue : 0 ≤ ⟪u, e⟫ := by
    simp only [e, EuclideanSpace.inner_single_right]
    split_ifs with h
    · simpa using h
    · simpa using (not_le.1 h).le
  let v : ℝ → EuclideanSpace ℝ (Fin 0 ⊕ Fin (m + 2)) := fun x =>
    (1 - (Set.projIcc 0 1 zero_le_one x : ℝ)) • u + (Set.projIcc 0 1 zero_le_one x : ℝ) • e
  have hv : ∀ x, v x ≠ 0 := fun x h => by
    obtain ⟨h0, h1⟩ := (Set.projIcc (0 : ℝ) 1 zero_le_one x).2
    have hsq := congrArg (fun w => ⟪w, w⟫) h
    simp only [v, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, hu, he, norm_zero, real_inner_comm u e] at hsq
    norm_num at hsq
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 h1) h0) hue,
      sq_nonneg (2 * (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ) - 1)]
  have hc : Continuous v := by fun_prop
  obtain ⟨δ, hδ, hj⟩ := exists_joined_start_eq γ (fun x => ‖v x‖⁻¹ • v x)
    ((hc.norm.inv₀ fun x => norm_ne_zero_iff.2 (hv x)).smul hc)
    (fun x => norm_smul_inv_norm (hv x))
    (fun x => by
      have h : u (Sum.inr (Fin.last (m + 1))) = 0 := γ.2.1
      simp [v, e, h, Fin.ext_iff])
    (by simp [v, hu, u])
  have hδ' : startVector δ = e := by simpa [v, he] using hδ
  refine ⟨δ, ⟨?_, fun i hi => ?_⟩, hj⟩
  · change startVector δ _ = 1 ∨ startVector δ _ = -1
    rw [hδ']
    simp only [e]
    split_ifs <;> simp
  · change startVector δ _ = 0
    rw [hδ']
    simp [e, hi]

/-- **Every component of signed turns with smooth starts has an aligned vertex.** -/
theorem exists_isAligned_vertex (a : (smoothSignedTurnSet 0 (m + 1) : SSet.{0}) _⦋0⦌) :
    ∃ b : (smoothSignedTurnSet 0 (m + 1) : SSet.{0}) _⦋0⦌,
      SSet.π₀.mk a = SSet.π₀.mk b ∧
        IsAligned ((show C(ExtSimplex 0, Turn 0 (m + 1) × Bool) from b.1)
          (ExtSimplex.vertex 0)).1 := by
  let x : Turn 0 (m + 1) × Bool :=
    (show C(ExtSimplex 0, Turn 0 (m + 1) × Bool) from a.1) (ExtSimplex.vertex 0)
  obtain ⟨δ, hδ, hj⟩ := exists_joined_isAligned x.1
  obtain ⟨w, hw₀, hw₁⟩ :=
    (extSing.exists_edge_iff_joined x (δ, x.2)).2 (hj.elim fun P => ⟨P.prod (Path.refl x.2)⟩)
  let b : (smoothSignedTurnSet 0 (m + 1) : SSet.{0}) _⦋0⦌ :=
    ⟨ContinuousMap.const _ (δ, x.2), ExtSimplex.isSmooth_const (startVector δ)⟩
  refine ⟨b, ((HigherCat.Bridge.isWeakEquivalence_iff _).1
    (isWeakEquivalence_smoothSignedTurnSet_ι 0 (m + 1))).bijective_mapπ₀.1 ?_, hδ⟩
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  refine SSet.π₀.sound (SSet.Edge.mk w ?_ ?_)
  · refine (extSing_δ_one_edge w).trans (ContinuousMap.ext fun s => ?_)
    rw [ExtSimplex.eq_vertex_zero s]
    exact hw₀
  · exact (extSing_δ_zero_edge w).trans (congrArg _ hw₁)

/-- **Every component of turns with smooth starts has an aligned vertex.** -/
theorem exists_isAligned_turn_vertex (a : (smoothTurnSet 0 (m + 1) : SSet.{0}) _⦋0⦌) :
    ∃ b : (smoothTurnSet 0 (m + 1) : SSet.{0}) _⦋0⦌, SSet.π₀.mk a = SSet.π₀.mk b ∧
      IsAligned ((show C(ExtSimplex 0, Turn 0 (m + 1)) from b.1) (ExtSimplex.vertex 0)) := by
  obtain ⟨δ, hδ, hj⟩ := exists_joined_isAligned
    ((show C(ExtSimplex 0, Turn 0 (m + 1)) from a.1) (ExtSimplex.vertex 0))
  obtain ⟨w, hw₀, hw₁⟩ := (extSing.exists_edge_iff_joined _ _).2 hj
  let b : (smoothTurnSet 0 (m + 1) : SSet.{0}) _⦋0⦌ :=
    ⟨ContinuousMap.const _ δ, ExtSimplex.isSmooth_const (startVector δ)⟩
  refine ⟨b, ((HigherCat.Bridge.isWeakEquivalence_iff _).1
    (isWeakEquivalence_smoothTurnSet_ι 0 (m + 1))).bijective_mapπ₀.1 ?_, hδ⟩
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  refine SSet.π₀.sound (SSet.Edge.mk w ?_ ?_)
  · refine (extSing_δ_one_edge w).trans (ContinuousMap.ext fun s => ?_)
    rw [ExtSimplex.eq_vertex_zero s]
    exact hw₀
  · exact (extSing_δ_zero_edge w).trans (congrArg _ hw₁)

end TangleGeneral.Generation

end
