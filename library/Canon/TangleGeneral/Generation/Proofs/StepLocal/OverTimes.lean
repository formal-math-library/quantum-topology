import Canon.Lemmas.Bordism.Higher.BoxImage
import Canon.Lemmas.Tangle.Higher.PointBoundary

/-!
# Tangles are compact over the times

A tangle stays off the intervals of the directions of space, so it lies compactly over every
compact set of times and parameters inside the box.

## Main definitions

* `TangleGeneral.Generation.timeBox`: the times and parameters inside the box.

## Main results

* `TangleGeneral.Generation.isCompact_over`: compactness over the times.
-/

open Set Metric Filter HigherBord HigherTangle
open scoped Topology

noncomputable section

namespace TangleGeneral.Generation

variable {r e n l : ℕ} {K : Fin (e + n) → ℕ}

/-- The times of a point of a box. -/
abbrev timeCoords (u : Fin (e + n) → ℝ) : Fin n → ℝ :=
  fun j ↦ u (Fin.natAdd e j)

/-- The times and the parameter of a point. -/
abbrev timePoint (x : Total r (e + n) l) : (Fin n → ℝ) × ExtSimplex l :=
  (timeCoords x.2.1, x.2.2)

/-- The times and parameters strictly inside the box of a family of intervals. -/
def timeBox (I : ∀ i, IntSimplex (K i) l) : Set ((Fin n → ℝ) × ExtSimplex l) :=
  {q | ∀ j, (I (Fin.natAdd e j)).a 0 q.2 < q.1 j ∧
    q.1 j < (I (Fin.natAdd e j)).b (Fin.last _) q.2}

variable (σ : TangSimplex r e n K l)

/-- Points of a tangle lie strictly above the first interval of a direction of space. -/
theorem b_zero_lt {x : Total r (e + n) l} (hx : x ∈ σ.M) (i : Fin e) :
    (σ.I (Fin.castAdd n i)).b 0 x.2.2 < x.2.1 (Fin.castAdd n i) :=
  lt_of_not_ge fun h ↦ σ.not_mem_interval _ i.2 0 hx
    ⟨(σ.subset_box x hx (Fin.castAdd n i)).1.le, h⟩

/-- Points of a tangle lie strictly below the last interval of a direction of space. -/
theorem lt_a_last {x : Total r (e + n) l} (hx : x ∈ σ.M) (i : Fin e) :
    x.2.1 (Fin.castAdd n i) < (σ.I (Fin.castAdd n i)).a (Fin.last _) x.2.2 :=
  lt_of_not_ge fun h ↦ σ.not_mem_interval _ i.2 (Fin.last _) hx
    ⟨h, (σ.subset_box x hx (Fin.castAdd n i)).2.le⟩

/-- **Compactness over the times.** Over a compact set of times and parameters inside the box a
tangle is compact. -/
theorem isCompact_over {C : Set ((Fin n → ℝ) × ExtSimplex l)} (hC : IsCompact C)
    (hsub : C ⊆ timeBox σ.I) : IsCompact (σ.M ∩ timePoint ⁻¹' C) := by
  -- the clamped points of space over `C`
  let Φ : ((Fin n → ℝ) × ExtSimplex l) × (Fin e → ℝ) → (Fin (e + n) → ℝ) × ExtSimplex l := fun z ↦
    (Fin.addCases (fun i ↦ (σ.I (Fin.castAdd n i)).b 0 z.1.2 + z.2 i *
      ((σ.I (Fin.castAdd n i)).a (Fin.last _) z.1.2 - (σ.I (Fin.castAdd n i)).b 0 z.1.2))
      z.1.1, z.1.2)
  have hΦ : Continuous Φ := by
    refine (continuous_pi fun i ↦ ?_).prodMk (continuous_snd.comp continuous_fst)
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) i
    · have ha := ((σ.I (Fin.castAdd n i)).continuous_a (Fin.last _)).comp
        (continuous_snd.comp (continuous_fst (X := (Fin n → ℝ) × ExtSimplex l)
          (Y := Fin e → ℝ)))
      have hb := ((σ.I (Fin.castAdd n i)).continuous_b 0).comp
        (continuous_snd.comp (continuous_fst (X := (Fin n → ℝ) × ExtSimplex l)
          (Y := Fin e → ℝ)))
      simp only [Fin.addCases_left]
      exact hb.add (((continuous_apply i).comp continuous_snd).mul (ha.sub hb))
    · simp only [Fin.addCases_right]
      fun_prop
  let Q : Set ((Fin (e + n) → ℝ) × ExtSimplex l) :=
    Φ '' {z | z.1 ∈ C ∧ z.2 ∈ Icc 0 1 ∧
      ∀ i, (σ.I (Fin.castAdd n i)).b 0 z.1.2 ≤ (σ.I (Fin.castAdd n i)).a (Fin.last _) z.1.2}
  have hQ : IsCompact Q := by
    refine IsCompact.image
      ((hC.prod (isCompact_Icc (a := (0 : Fin e → ℝ)) (b := 1))).of_isClosed_subset
      ?_ fun z hz ↦ ⟨hz.1, hz.2.1⟩) hΦ
    refine (hC.isClosed.preimage continuous_fst).inter
      ((isClosed_Icc.preimage continuous_snd).inter ?_)
    have h : IsClosed (⋂ i : Fin e, {z : ((Fin n → ℝ) × ExtSimplex l) × (Fin e → ℝ) |
        (σ.I (Fin.castAdd n i)).b 0 z.1.2 ≤ (σ.I (Fin.castAdd n i)).a (Fin.last _) z.1.2}) :=
      isClosed_iInter fun i ↦ isClosed_le
        (((σ.I (Fin.castAdd n i)).continuous_b 0).comp (continuous_snd.comp continuous_fst))
        (((σ.I (Fin.castAdd n i)).continuous_a _).comp (continuous_snd.comp continuous_fst))
    rwa [← ofPred_forall] at h
  have hQbox : Q ⊆ boxFamily σ.I := by
    rintro _ ⟨⟨q, w⟩, ⟨hq, hw, hle⟩, rfl⟩ i
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) i
    · have h0 := (σ.I (Fin.castAdd n i)).lt 0 q.2
      have h1 := (σ.I (Fin.castAdd n i)).lt (Fin.last _) q.2
      have hd : 0 ≤ (σ.I (Fin.castAdd n i)).a (Fin.last _) q.2 -
          (σ.I (Fin.castAdd n i)).b 0 q.2 := sub_nonneg.2 (hle i)
      have := mul_nonneg (hw.1 i) hd
      have := mul_le_of_le_one_left hd (hw.2 i)
      simp only [Φ, Fin.addCases_left]
      constructor <;> linarith
    · simpa only [Φ, Fin.addCases_right] using hsub hq j
  refine (σ.proper Q hQbox hQ).of_isClosed_subset ?_ fun x hx ↦ ⟨hx.1, ?_⟩
  · have hcl : σ.M ∩ timePoint ⁻¹' C = closure σ.M ∩ timePoint ⁻¹' C ∩
        {x | ∀ i, (σ.I (Fin.castAdd n i)).b 0 x.2.2 ≤ x.2.1 (Fin.castAdd n i) ∧
          x.2.1 (Fin.castAdd n i) ≤ (σ.I (Fin.castAdd n i)).a (Fin.last _) x.2.2} := by
      refine Subset.antisymm (fun x hx ↦ ⟨⟨subset_closure hx.1, hx.2⟩, fun i ↦
        ⟨(b_zero_lt σ hx.1 i).le, (lt_a_last σ hx.1 i).le⟩⟩) fun x hx ↦ ⟨?_, hx.1.2⟩
      refine σ.isClosed x hx.1.1 fun i ↦ ?_
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ hsub hx.1.2 j) i
      exact ⟨((σ.I _).lt 0 _).trans_le (hx.2 i).1,
        (hx.2 i).2.trans_lt ((σ.I _).lt (Fin.last _) _)⟩
    rw [hcl]
    refine (isClosed_closure.inter (hC.isClosed.preimage (by fun_prop))).inter ?_
    simp only [ofPred_forall]
    exact isClosed_iInter fun i ↦ (isClosed_le
        (((σ.I (Fin.castAdd n i)).continuous_b 0).comp (continuous_snd.comp continuous_snd))
        ((continuous_apply _).comp (continuous_fst.comp continuous_snd))).inter
      (isClosed_le ((continuous_apply _).comp (continuous_fst.comp continuous_snd))
        (((σ.I (Fin.castAdd n i)).continuous_a _).comp (continuous_snd.comp continuous_snd)))
  · have hlt : ∀ i, (σ.I (Fin.castAdd n i)).b 0 x.2.2 <
        (σ.I (Fin.castAdd n i)).a (Fin.last _) x.2.2 :=
      fun i ↦ (b_zero_lt σ hx.1 i).trans (lt_a_last σ hx.1 i)
    refine ⟨(timePoint x, fun i ↦ (x.2.1 (Fin.castAdd n i) - (σ.I (Fin.castAdd n i)).b 0 x.2.2) /
      ((σ.I (Fin.castAdd n i)).a (Fin.last _) x.2.2 - (σ.I (Fin.castAdd n i)).b 0 x.2.2)),
      ⟨hx.2, ⟨fun i ↦ ?_, fun i ↦ ?_⟩, fun i ↦ (hlt i).le⟩, ?_⟩
    · exact div_nonneg (sub_nonneg.2 (b_zero_lt σ hx.1 i).le) (sub_nonneg.2 (hlt i).le)
    · exact (div_le_one (sub_pos.2 (hlt i))).2 (by linarith [lt_a_last σ hx.1 i])
    · refine Prod.ext (funext fun i ↦ ?_) rfl
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) i
      · simp only [Φ, Fin.addCases_left]
        rw [div_mul_cancel₀ _ (sub_pos.2 (hlt i)).ne']
        ring
      · simp [Φ]

end TangleGeneral.Generation
