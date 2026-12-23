import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabFlatFace
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.CapPiece
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.ChartFront
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.CutValue
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.EdgeGap
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.ModelRelations

/-!
# Two new ends at the top face

When a column at an edge over the top face has two new ends, near the face the other ends are
graphs over the level that leave free the interval of the new ones, and an arc of the column near
the face lies in this interval.

## Main results

* `Canon.QuantumTrace.exists_gapGraphs_top`
-/

noncomputable section

open scoped Topology Manifold
open Set Filter Function Sum

namespace Canon.QuantumTrace

open Skein StripModel PlanarMatching

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {ψ : EuclideanHalfSpace 2 → (surface false).punctured} {c r : ℝ}
  {K : Set (FramedPoint (surface false).punctured)}
  {α β : StatedTangle (surface false).punctured} {n m : ℕ} {i : Fin (m + 1)}

/-- The level of an edge, from a numbered end on it. -/
lemma edgeLevel_zero_of_top (hψ : IsPositiveHalfPlaneChart (surface false).puncturedOrientation ψ)
    {k : ℕ} {e : Fin α.numArcs × Fin 2 ≃ Fin n ⊕ Fin k} (he : IsTangleNumbering α.toTangle e)
    {q : E} (hq : q 0 = 0) {j : Fin k}
    (hpos : endCoord α.toTangle (e.symm (inr j)) =
      coordAt false (column (ψ ∘ halfPlanePoint) c r q)) :
    edgeLevel true (edgeCoord ψ 0) = 0 := by
  have h := he.isRight_eq (e.symm (inr j))
  rw [(slabKey_eq_ite _ _).1, Equiv.apply_symm_apply, isRight_inr, eq_comm, decide_eq_true_eq,
    hpos, coordAt_edgeColumn] at h
  refine edgeLevel_center hψ (v := Skein.planePoint q) (by simpa [Skein.planePoint] using hq) ?_
  simp only [edgeLevel, if_true]
  linarith

/-- **The graphs next to two new ends on the top.** Near the top the framed points of a band with
horizontal fields there are graphs that leave free the interval of the two new ends, at their
position in the numbering. -/
theorem exists_gapGraphs_top (hψ : IsPositiveHalfPlaneChart (surface false).puncturedOrientation ψ)
    (hcol : IsColumn (ψ ∘ halfPlanePoint) halfBox c r K)
    (hgap : IsHeightGap (ψ (halfPlanePoint 0)) c r K) (hK : K ⊆ β.support)
    (hsub : β.statedEnds ⊆ α.statedEnds) {e : Fin β.numArcs × Fin 2 ≃ Fin n ⊕ Fin m}
    {e' : Fin α.numArcs × Fin 2 ≃ Fin n ⊕ Fin (m + 2)} (he : IsTangleNumbering β.toTangle e)
    (he' : IsTangleNumbering α.toTangle e') (h0 : edgeLevel true (edgeCoord ψ 0) = 0)
    {P : Fin 2 → E} (hP : ∀ k, P k 0 = 0 ∧ |P k 2| ≤ 1 / 4)
    (hpos : ∀ k, endCoord α.toTangle (e'.symm (inr (skipEquiv i (inl k)))) =
      coordAt false (column (ψ ∘ halfPlanePoint) c r (P k)))
    {γ W : Fin β.numArcs ⊕ Fin β.numLoops → ℝ → E} (hγ : γ = (tangleSlab β.toTangle).1)
    (hb : IsSlabBand e γ W)
    (hflat : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ slabFramedPoints γ W, 1 - δ ≤ x.1 2 → x.2 2 = 0)
    (hone : ∀ x ∈ slabFramedPoints γ W, x.1 2 = 1 → ∃ f ∈ K, (slabFramed f).1 = x.1) :
    ∃ q V : Fin m → ℝ → E, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      IsGapGraphs i q V ((c + slabShift (edgeCoord ψ 0) - r / 2) / 2)
        ((c + slabShift (edgeCoord ψ 0) + r / 2) / 2) (Icc (1 - δ) 1) ∧
      (∀ j, V j (1 - δ) 2 = 0 ∧ V j 1 2 = 0) ∧
      slabFramedPoints γ W ∩ {x | 1 - δ ≤ x.1 2} =
        ⋃ j, (fun z => (q j z, V j z)) '' Icc (1 - δ) 1 := by
  subst hγ
  obtain ⟨η, hη, q, V, hq, hV, hq2, hend, hpts⟩ := hb.exists_fieldGraph_top
  set M := c + slabShift (edgeCoord ψ 0) with hM
  set G : Fin m → ℝ := fun j => slabKey (bandOf β.toTangle) (e.symm (inr j))
  set H : Fin (m + 2) → ℝ := fun j => slabKey (bandOf α.toTangle) (e'.symm (inr j))
  have hG : ∀ j, q j 1 0 = G j := fun j => by rw [(hend j).1]; rfl
  have hmem : ∀ j, ∀ z ∈ Icc (1 - η) 1,
      (q j z, V j z) ∈ slabFramedPoints (tangleSlab β.toTangle).1 W ∩ {x | 1 - η ≤ x.1 2} :=
    fun j z hz => by rw [hpts]; exact mem_iUnion.2 ⟨j, z, hz, rfl⟩
  -- the ends of the band are outside the gap
  have hout : ∀ j, r ≤ |2 * G j - M| := fun j => by
    obtain ⟨f, hf, hfx⟩ := hone _ (hmem j 1 ⟨by linarith, le_rfl⟩).1 (hq2 j 1)
    have := le_abs_keyGap (top := true) hcol hgap h0 hf
      (Ioo_subset_Icc_self (β.height_mem_of_mem_support (hK hf)))
      (by rw [hfx]; simp [faceLevel, edgeLevel, hq2])
    rw [hfx, hG] at this
    exact this
  -- the two new ends are inside
  have hin : ∀ k, |2 * H (skipEquiv i (inl k)) - M| ≤ r / 4 := fun k => by
    have hv : Skein.planePoint (P k) = Canon.planePoint 0 (P k 1) :=
      plane_ext (by simp [Skein.planePoint, (hP k).1]) (by simp [Skein.planePoint])
    have : H (skipEquiv i (inl k)) = edgeSlab ψ c r (P k) 0 := by
      show slabPoint (bandOf α.toTangle (.inr _) _).1 0 = _
      rw [bandOf_inr_fst, hpos]
      rfl
    rw [this, edgeSlab_eq, hv, slabShift_edge hψ h0]
    simp only [hM, Matrix.cons_val_zero]
    rw [show 2 * ((c + r * P k 2 + slabShift (edgeCoord ψ 0)) / 2) -
      (c + slabShift (edgeCoord ψ 0)) = r * P k 2 by ring, abs_mul, abs_of_pos hcol.1]
    nlinarith [(hP k).2, hcol.1]
  set a := H (skipEquiv i (inl 0)) with ha
  set b := H (skipEquiv i (inl 1)) with hb1
  have hne : ∀ j, G j ∉ ({a, b} : Set ℝ) := fun j h => by
    have := hout j
    rcases h with h | h <;> rw [h] at this <;> linarith [hin 0, hin 1, hcol.1]
  have hrange : range H = range G ∪ {a, b} := by
    have hfin : (range G ∪ {a, b}).Finite := (finite_range G).union (toFinite _)
    refine (eq_of_subset_of_ncard_le ?_ ?_ (finite_range H)).symm
    · refine union_subset ?_ (pair_subset (mem_range_self _) (mem_range_self _))
      rintro _ ⟨j, rfl⟩
      obtain ⟨p, hp⟩ := hsub
        (mem_range_self ((e.symm (inr j)).1, finTwoEquiv (e.symm (inr j)).2))
      have hco : endCoord α.toTangle (p.1, finTwoEquiv.symm p.2) =
          endCoord β.toTangle (e.symm (inr j)) := by
        simp only [endCoord, Equiv.apply_symm_apply, Prod.mk.eta]
        exact congrArg (fun z => coordAt false z) (congrArg Prod.fst hp)
      obtain ⟨ht, hk, -⟩ := slabTop_slabKey_slabFlag_congr hco
      obtain ⟨j', hj'⟩ : ∃ j', e' (p.1, finTwoEquiv.symm p.2) = inr j' := by
        refine Sum.isRight_iff.1 ?_
        rw [he'.isRight_eq, ht, ← he.isRight_eq]
        simp
      exact ⟨j', by simp only [H, ← hj', Equiv.symm_apply_apply]; exact hk⟩
    · have hHi : Injective H := he'.top_strictMono.injective
      have hGi : Injective G := he.top_strictMono.injective
      have hab : a ≠ b := fun h => by simpa using hHi h
      rw [ncard_range_of_injective hHi, ncard_union_eq (disjoint_left.2 fun x hx => by
        obtain ⟨j, rfl⟩ := hx
        exact hne j) (finite_range G) (toFinite _), ncard_range_of_injective hGi, ncard_pair hab]
      simp
  obtain ⟨hlo, hhi⟩ := lt_gap_of_range_eq he'.top_strictMono he.top_strictMono ha.symm hb1.symm
    hrange hne
  have h01 := fun k => abs_le.1 (hin k)
  have hl : ∀ j : Fin m, (j : ℕ) < i → q j 1 0 < (M - r / 2) / 2 := fun j hj => by
    rw [hG]
    have : G j < a := hlo j hj
    rcases le_abs.1 (hout j) with h | h <;> linarith [(h01 0).1, (h01 0).2, hcol.1]
  have hr : ∀ j : Fin m, ¬ (j : ℕ) < i → (M + r / 2) / 2 < q j 1 0 := fun j hj => by
    rw [hG]
    have : b < G j := hhi j hj
    rcases le_abs.1 (hout j) with h | h <;> linarith [(h01 1).1, (h01 1).2, hcol.1]
  refine ⟨q, V, ?_⟩
  filter_upwards [eventually_isGapGraphs (i := i) (c := 1) hq hV hq2
    (fun j k hjk => by simpa [hG] using he.top_strictMono hjk) hl hr
    (fun j => by rw [(hend j).2]; exact hb.end_field _ _), hflat, Ioo_mem_nhdsGT hη]
    with δ hgr hδ0 hδ
  refine ⟨hgr.mono (Icc_subset_Icc_right (by linarith [hδ.1])), fun j => ?_, ?_⟩
  · refine ⟨hδ0 _ (hmem j (1 - δ) ⟨by linarith [hδ.2], by linarith [hδ.1]⟩).1 (by simp [hq2]), ?_⟩
    rw [(hend j).2]
    exact (hb.end_field _ _).1
  ext x
  constructor
  · rintro ⟨hx, hxδ⟩
    have hx' : x ∈ slabFramedPoints (tangleSlab β.toTangle).1 W ∩ {x | 1 - η ≤ x.1 2} :=
      ⟨hx, show 1 - η ≤ x.1 2 by have : 1 - δ ≤ x.1 2 := hxδ; linarith [hδ.2]⟩
    rw [hpts] at hx'
    obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.1 hx'
    exact mem_iUnion.2 ⟨j, z, ⟨by simpa [hq2] using hxδ, hz.2⟩, rfl⟩
  · intro hx
    obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.1 hx
    exact ⟨(hmem j z ⟨by linarith [hz.1, hδ.2], hz.2⟩).1, by simpa [hq2] using hz.1⟩

/-- Sets that agree between two levels have one piece there. -/
lemma slabPiece_congr {p q : ℝ} {S T : Set (E × E)}
    (h : S ∩ {x | x.1 2 ∈ Icc p q} = T ∩ {x | x.1 2 ∈ Icc p q}) :
    slabPiece p q S = slabPiece p q T := by
  rw [slabPiece, slabPiece, h]

/-- An arc near the top lies in the gap, at levels near the top. -/
lemma IsFrontArc.top_bounds {κ : ℝ → E} {δ : ℝ}
    (hκ : IsFrontArc true r (c + slabShift (edgeCoord ψ 0)) δ κ) :
    (∀ t ∈ Icc (0 : ℝ) 1, κ t 0 ∈ Icc ((c + slabShift (edgeCoord ψ 0) - r / 2) / 2)
      ((c + slabShift (edgeCoord ψ 0) + r / 2) / 2)) ∧
    (∀ t ∈ Ioo (0 : ℝ) 1, κ t 2 ∈ Ioo (1 - δ) 1) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, derivWithin κ (Icc 0 1) t 2 = 0 →
      0 < (1 - 2 * ((1 : ℤ) : ℝ)) *
        (derivWithin κ (Icc 0 1) t 0 * derivWithin κ (Icc 0 1) t 1) := by
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht h => ?_⟩
  · obtain ⟨h1, h2⟩ := abs_lt.1 (hκ.near_mid t ht)
    constructor <;> linarith
  · have := hκ.level_mem t ht
    simp [edgeLevel] at this
    exact ⟨by linarith [this.2], this.1⟩
  · have := hκ.level_dir t ht h
    norm_num at this ⊢
    exact this

/-- Between two levels in the slab only the lower matters near the top and the upper below. -/
lemma inter_levels {l : ℕ} {a n m : ℕ} {e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m}
    {γ W : Fin a ⊕ Fin l → ℝ → E} (h : IsSlabBand e γ W) (z : ℝ) :
    slabFramedPoints γ W ∩ {x | x.1 2 ∈ Icc 0 z} = slabFramedPoints γ W ∩ {x | x.1 2 ≤ z} ∧
      slabFramedPoints γ W ∩ {x | x.1 2 ∈ Icc z 1} =
        slabFramedPoints γ W ∩ {x | z ≤ x.1 2} := by
  have hI : ∀ x ∈ slabFramedPoints γ W, x.1 2 ∈ Icc (0 : ℝ) 1 := fun x hx => by
    obtain ⟨c, t, ht, rfl⟩ := mem_slabFramedPoints.1 hx
    exact h.apply_two_mem_Icc c ht
  exact ⟨Set.ext fun x => ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, (hI x h.1).1, h.2⟩⟩,
    Set.ext fun x => ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, (hI x h.1).2⟩⟩⟩

end Canon.QuantumTrace

end
