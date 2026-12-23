import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Model.Crossing
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Model.Sides
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.ModelTransfer

/-!
# A decorated surface with a bounding pair of genus one as the model

A connected decorated surface with a bounding pair of genus one is carried to the model with the
pair across the second hole, if the points lie in the subsurface, or else across the last hole but
one: the bands go to the bands across that hole, the points with their vectors to crossings of
the model graph and the base point to an end of the rim.

## Main results

* `Canon.JohnsonModel.exists_layout_transfer`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.JohnsonModel

open HandlebodyProfile (Surface)
open StandardSurface (holeSide holeAbscissa)

variable {g k : ℕ}

/-- A crossing lies before every hole. -/
lemma incl_crossPoint_zero (l : Layout) (j : Fin l.points) :
    RegularFunction.incl (crossPoint l j) 0 = 3 / 10 := by
  have h := congrArg (fun q : StandardSurface.Space => q 1) (turn_incl_crossPoint l j)
  simpa [turn_apply, crossPlace] using h

/-- A crossing is on the first side of every hole. -/
lemma crossPoint_mem_holeSide_iff (l : Layout) (j : Fin l.points) (τ : Bool) :
    crossPoint l j ∈ holeSide l.genus k τ ↔ τ = false := by
  show 0 ≤ StandardSurface.sign τ * (RegularFunction.incl (crossPoint l j) 0 - _) ↔ _
  rw [incl_crossPoint_zero, holeAbscissa]
  have : (0 : ℝ) ≤ k := k.cast_nonneg
  cases τ <;> simp [StandardSurface.sign] <;> linarith

/-- A crossing is on no band across a hole. -/
lemma crossPoint_notMem_range (l : Layout) (j : Fin l.points) (hk : k < l.genus) (s : Bool) :
    crossPoint l j ∉ range (discBand l.genus k s) := by
  rintro ⟨q, hq⟩
  have h := (StandardSurface.arcBand_coord hk s (-q.1, -StandardSurface.sign s * q.2)).1
  rw [show StandardSurface.arcBand l.genus k s (-q.1, -StandardSurface.sign s * q.2) =
    crossPoint l j from hq, incl_crossPoint_zero] at h
  have h' := (abs_lt.1 (StandardSurface.abs_arcAbscissa (k := k)
    (-StandardSurface.sign s * q.2))).1
  rw [← h, holeAbscissa] at h'
  linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]

variable {r : ℕ} [r.AtLeastTwo] {S : DecoratedSurface r}

/-- A connected decorated surface with a bounding pair of genus one is carried to the model: the
bands to the bands across the hole of the pair, the points with their vectors to the first
crossings with the vectors along the row, the base point to an end of the rim. -/
theorem exists_layout_transfer (hS : IsSurfaceOfType g 0 S.surface.carrier) (hg : 2 ≤ g)
    {n : ℕ} (hn : S.numPoints ≤ n)
    {a b : ℝ × ℝ → S.surface.carrier}
    (hab : IsBoundingPair S.surface.orientation S.points 1 a b)
    (ha : Disjoint (range a) (range S.basePoint)) (hb : Disjoint (range b) (range S.basePoint)) :
    ∃ (p : ℕ) (hp : p < g) (τ : Bool) (W : Set S.surface.carrier)
      (φ : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Surface g),
      (if τ then g - 1 - p else p) = 1 ∧ IsPairSide 1 a b W ∧ φ '' W = holeSide g p τ ∧
      IsOrientationPreserving S.surface.orientation (surface g).orientation φ ∧
      (∀ x, ∀ s ∈ Icc (-(1 / 2) : ℝ) (1 / 2),
        φ (a (x, s)) = discBand g p (!τ) (x, s) ∧ φ (b (x, s)) = discBand g p τ (x, s)) ∧
      (∀ i, φ (S.point i).proj = crossPoint ⟨g, p, n, hp⟩ (i.castLE hn) ∧
        differential (𝓡 2) (𝓡 2) φ (S.point i).proj (S.point i).2 =
          crossVec ⟨g, p, n, hp⟩ (i.castLE hn)) ∧
      ∀ j, ∃ β, φ (S.basePoint j) = sideSpot g β := by
  have := hS.connectedSpace
  obtain ⟨W, hW, inside, hin⟩ := hab.exists_isPairSide_mem_iff
  -- the points, if in the subsurface, need the hole of the pair after it
  obtain ⟨p, hp, τ, hgen, hτ⟩ : ∃ p, p < g ∧ ∃ τ : Bool,
      (if τ then g - 1 - p else p) = 1 ∧ (τ = false ↔ inside = true) := by
    cases inside
    · exact ⟨g - 2, by omega, true, by simp; omega, by simp⟩
    · exact ⟨1, by omega, false, rfl, by simp⟩
  let l : Layout := ⟨g, p, n, hp⟩
  have hm := isBoundingPair_discBand (g := g) hp τ
  have hWm := isPairSide_discBand (g := g) hp τ
  rw [hgen] at hm hWm
  have hs : ∀ (s β : Bool), sideSpot g β ∉ range (discBand g p s) := fun s β =>
    sideSpot_notMem_range hp β s
  obtain ⟨φ, hφ, hφW, hbands, hpts, hbase⟩ := exists_transfer hS hab ha hb hW hm hWm
    (fun i => ⟨crossPoint l (i.castLE hn),
      (if S.sign i then (1 : ℝ) else -1) • crossVec l (i.castLE hn)⟩)
    (fun i => smul_ne_zero (by split_ifs <;> norm_num) (crossVec_ne_zero l _))
    (fun i j h => Fin.castLE_injective hn (crossPoint_injective l h))
    (fun i => fun h =>
      h.elim (crossPoint_notMem_range l _ hp _) (crossPoint_notMem_range l _ hp _))
    (fun i => (hin _ ⟨i, rfl⟩).trans (((crossPoint_mem_holeSide_iff l _ τ).trans hτ).symm))
    (fun β => sideSpot g (β == τ))
    (fun β => (sideSpot_mem_iff hp τ _).trans (by cases β <;> cases τ <;> simp))
    (fun β h => h.elim (hs _ _) (hs _ _))
    (fun β i h => by
      have h' := congrArg (fun x => RegularFunction.incl x 0) h
      simp only [incl_sideSpot, incl_crossPoint_zero] at h'
      cases hσ : (β == τ) <;> simp [hσ, StandardSurface.sign] at h' <;>
        linarith [(g.cast_nonneg : (0 : ℝ) ≤ g)])
  refine ⟨p, hp, τ, W, φ, hgen, hW, hφW, hφ, hbands, fun i => ⟨(hpts i).1, ?_⟩,
    fun j => (hbase j).imp' (fun β => β == τ) fun _ h => h⟩
  have h := (hpts i).2
  cases hσ : S.sign i <;> simp [hσ] at h
  exacts [neg_injective ((map_neg _ _).symm.trans h), h]

end Canon.JohnsonModel

end
