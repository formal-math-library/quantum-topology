import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Incidence
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.OfPieces
import Canon.Other.Proofs.Lemmas.Skein.SkeinDiagram.Collar
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The ends of the arcs of a ribbon diagram

An end of an arc of a ribbon diagram lies on a face exactly when it is free, and there the arc
leaves the face into the slab.

## Main results

* `Canon.SkeinDiagram.end_free_or_attached`: free ends are on the faces, attached ones between.
* `Canon.SkeinDiagram.derivWithin_height_pos`: the height moves away from the face at a free end.
-/

noncomputable section

open CategoryTheory Set Filter
open scoped Manifold ContDiff Topology
open Canon.Skein

namespace Canon.SkeinDiagram

universe u v w

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type w} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S]
  {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {X Y : SkeinObject V I S} (T : SkeinDiagram X Y)

omit [FiniteDimensional ℝ E] in
/-- An end of an arc is free and on a face, or attached and strictly between the faces. -/
lemma end_free_or_attached (i : Fin T.graph.numEdges) (b : Fin 2) :
    ((∃ e, T.graph.endpoint (i, b) = Sum.inr e) ∧
        ((T.graph.edge i ((b : ℕ) : ℝ)).proj.2 = 0 ∨ (T.graph.edge i ((b : ℕ) : ℝ)).proj.2 = 1)) ∨
      ((∃ x, T.graph.endpoint (i, b) = Sum.inl x) ∧
        (T.graph.edge i ((b : ℕ) : ℝ)).proj.2 ∈ Ioo (0 : ℝ) 1) := by
  rcases hx : T.graph.endpoint (i, b) with ⟨c, p⟩ | e
  · refine .inr ⟨⟨_, rfl⟩, ?_⟩
    obtain ⟨η, hη⟩ := T.collar
    rw [(T.graph.attached i b c p hx).2.2.1]
    have := IsCollarWidth.coupon_mem (T := T) hη c ((T.graph.label c).portPoint_mem p)
    exact ⟨hη.1.trans this.1, by linarith [this.2, hη.1]⟩
  · exact .inl ⟨⟨e, rfl⟩, T.free_end i b e hx⟩

omit [FiniteDimensional ℝ E] in
/-- A point of a strand on a face is a free end of an arc. -/
lemma exists_free_of_height_eq {e : T.graph.Strand} {t : ℝ} (ht : t ∈ T.graph.domain e)
    (h : (T.graph.curve e t).2 = 0 ∨ (T.graph.curve e t).2 = 1) :
    ∃ (i : Fin T.graph.numEdges) (b : Fin 2), e = Sum.inr i ∧ t = ((b : ℕ) : ℝ) ∧
      ∃ k, T.graph.endpoint (i, b) = Sum.inr k := by
  obtain ⟨η, hη⟩ := T.collar
  have hne : ∀ y ∈ Ioo (0 : ℝ) 1, ¬(y = 0 ∨ y = 1) := fun y hy hy' => by
    rcases hy' with rfl | rfl
    exacts [lt_irrefl _ hy.1, lt_irrefl _ hy.2]
  rcases e with i | i
  · have := IsCollarWidth.loop_mem (T := T) hη i t
    exact absurd h (hne (T.graph.loop i t).proj.2 ⟨hη.1.trans this.1, by linarith [this.2, hη.1]⟩)
  obtain ⟨b, rfl⟩ : ∃ b : Fin 2, t = ((b : ℕ) : ℝ) := by
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · exact ⟨0, by simp [h0]⟩
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · exact ⟨1, by simp [h1]⟩
    exact absurd h (hne _ (IsCollarWidth.edge_mem (T := T) hη i ⟨h0, h1⟩))
  rcases T.end_free_or_attached i b with ⟨hk, -⟩ | ⟨-, hm⟩
  exacts [⟨i, b, rfl, rfl, hk⟩, absurd h (hne _ hm)]

omit [FiniteDimensional ℝ E] in
/-- At an end on a face the arc is vertical over one of the points there. -/
lemma exists_vertical_of_height_eq {e : T.graph.Strand} {t : ℝ} (ht : t ∈ T.graph.domain e) :
    ((T.graph.curve e t).2 = 0 → ∃ j, T.IsOverPoint X j e t) ∧
      ((T.graph.curve e t).2 = 1 → ∃ j, T.IsOverPoint Y j e t) := by
  obtain ⟨η, hη⟩ := T.collar
  obtain ⟨h0, h1, -⟩ := id hη
  refine ⟨fun h => ?_, fun h => ?_⟩ <;>
    rcases IsCollarWidth.exists_isOverPoint (T := T) hη e ht
      (fun hm => by rw [h] at hm; linarith [hm.1, hm.2]) with ⟨hm, hj⟩ | ⟨hm, hj⟩
  · exact hj
  · rw [h] at hm; linarith [hm.1]
  · rw [h] at hm; linarith [hm.2]
  · exact hj

omit [FiniteDimensional ℝ E] in
/-- At an end on the face of height `h₀` the distance of the height from it grows at a positive
rate along the arc away from the end. -/
lemma derivWithin_height_pos (i : Fin T.graph.numEdges) (b : Fin 2) {h₀ : ℝ}
    (h : (T.graph.edge i ((b : ℕ) : ℝ)).proj.2 = h₀) (hh : h₀ = 0 ∨ h₀ = 1) :
    0 < (1 - 2 * ((b : ℕ) : ℝ)) * (1 - 2 * h₀) *
      derivWithin (fun u => (T.graph.edge i u).proj.2) (Icc 0 1) ((b : ℕ) : ℝ) := by
  obtain ⟨η, hη⟩ := T.collar
  set f : ℝ → ℝ := fun u => (T.graph.edge i u).proj.2
  have hb := arcEnd_mem_Icc b
  have hne : derivWithin f (Icc 0 1) ((b : ℕ) : ℝ) ≠ 0 := by
    have hv : (T.graph.velocity (Sum.inr i) ((b : ℕ) : ℝ) : E × ℝ).2 ≠ 0 := by
      rcases hh with rfl | rfl
      · obtain ⟨j, hj⟩ := (T.exists_vertical_of_height_eq (e := Sum.inr i) hb).1 h
        exact hj.velocity_snd_ne_zero
      · obtain ⟨j, hj⟩ := (T.exists_vertical_of_height_eq (e := Sum.inr i) hb).2 h
        exact hj.velocity_snd_ne_zero
    rwa [velocity_snd (Sum.inr i) hb] at hv
  have hd : HasDerivWithinAt f (derivWithin f (Icc 0 1) ((b : ℕ) : ℝ)) (Icc 0 1) ((b : ℕ) : ℝ) := by
    refine DifferentiableWithinAt.hasDerivWithinAt ?_
    have hc : ContMDiffWithinAt 𝓘(ℝ) 𝓘(ℝ) ∞ f (Icc 0 1) ((b : ℕ) : ℝ) :=
      ((contMDiff_snd (I := I) (J := 𝓘(ℝ)) (M := S) (N := ℝ)).comp_contMDiffOn
        (T.graph.contMDiffOn_curve (Sum.inr i))) _ hb
    exact hc.contDiffWithinAt.differentiableWithinAt (by simp)
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ (1 - 2 * h₀) * (f u - h₀) := fun u hu => by
    have : f u ∈ Icc (0 : ℝ) 1 := IsCollarWidth.height_mem (T := T) hη (Sum.inr i) hu
    rcases hh with rfl | rfl <;> nlinarith [this.1, this.2]
  have hg := (hd.sub_const h₀).const_mul (1 - 2 * h₀)
  rw [hasDerivWithinAt_iff_tendsto_slope] at hg
  have hneb : (𝓝[Icc (0 : ℝ) 1 \ {((b : ℕ) : ℝ)}] ((b : ℕ) : ℝ)).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    fin_cases b <;> simp [Icc_sdiff_left, Icc_sdiff_right, closure_Ioc, closure_Ico]
  have hnn : 0 ≤ (1 - 2 * ((b : ℕ) : ℝ)) *
      ((1 - 2 * h₀) * derivWithin f (Icc 0 1) ((b : ℕ) : ℝ)) := by
    refine ge_of_tendsto (hg.const_mul _) (eventually_nhdsWithin_of_forall fun u hu => ?_)
    have hfb : f ((b : ℕ) : ℝ) = h₀ := h
    rw [slope_def_field, hfb, sub_self, mul_zero, sub_zero, ← mul_div_assoc]
    have := hmem u hu.1
    have hu' := hu.1
    fin_cases b <;> simp
    · exact div_nonneg this hu'.1
    · exact div_nonneg_of_nonpos (by linarith) (sub_nonpos.2 hu'.2)
  rw [mul_assoc]
  refine lt_of_le_of_ne hnn (Ne.symm (mul_ne_zero ?_ (mul_ne_zero ?_ hne)))
  · fin_cases b <;> norm_num
  · rcases hh with rfl | rfl <;> norm_num

end Canon.SkeinDiagram

end
