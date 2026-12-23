import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabFlatFace
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabShave
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.CapPiece
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.ChartFront
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.CutValue
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.EdgeGap
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.ModelRelations

/-!
# A small arc at the bottom of the slab

When a small arc is added at the edge over the bottom face, the slab band of the new tangle is
that of the old one with a maximum below it: the arc is pushed below a level under which the
other strands are graphs with horizontal fields, and the band is cut there.

## Main results

* `Canon.QuantumTrace.slabValue_capExtension_bottom`
-/

noncomputable section

open Set Filter Sum
open scoped Manifold Topology

namespace Canon.QuantumTrace

open Skein StripModel PlanarMatching

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {R : Type*} [CommRing R] {ω : Rˣ}

/-- The slab point of a point on the edge of a column. -/
lemma edgeSlab_edge {ψ : EuclideanHalfSpace 2 → (surface false).punctured} {top : Bool}
    (hψ : IsPositiveHalfPlaneChart (surface false).puncturedOrientation ψ) (c r : ℝ)
    (h0 : edgeLevel top (edgeCoord ψ 0) = 0) {q : E} (hq : q 0 = 0) :
    faceLevel top (edgeSlab ψ c r q) = 0 ∧
      2 * edgeSlab ψ c r q 0 = c + r * q 2 + slabShift (edgeCoord ψ 0) := by
  have hv : Skein.planePoint q 0 = 0 := by simpa [Skein.planePoint] using hq
  refine ⟨?_, ?_⟩
  · rw [faceLevel_edgeSlab]
    exact edgeLevel_edgeCoord_zero hψ h0 hv
  · rw [edgeSlab_eq, show Skein.planePoint q = Canon.planePoint 0 (q 1) from
      plane_ext (by simp [Skein.planePoint, hq]) (by simp [Skein.planePoint]),
      slabShift_edge hψ h0]
    simp
    ring

/-- The key of an end is the first coordinate of its point in the slab. -/
lemma slabKey_eq_slabPoint (T : Skein.Tangle (surface false).punctured)
    (p : Fin T.numArcs × Fin 2) : slabKey (bandOf T) p = slabPoint (endCoord T p) 0 := by
  simp only [slabKey, slabCurve, ← bandOf_inr_fst]
  rfl

/-- An end at the bottom is at level zero. -/
lemma endCoord_fst_eq_zero {α : StatedTangle (surface false).punctured} {n m : ℕ}
    {e : Fin α.numArcs × Fin 2 ≃ Fin n ⊕ Fin m} (he : IsTangleNumbering α.toTangle e)
    {p : Fin α.numArcs × Fin 2} {j : Fin n} (hp : e p = inl j) :
    (endCoord α.toTangle p).1 = 0 := by
  refine (endCoord_level α p).resolve_right fun h1 => ?_
  have := (he.isRight_eq p).symm.trans (by rw [hp]; rfl : (e p).isRight = false)
  simp [(slabKey_eq_ite α.toTangle p).1, h1] at this

variable {α β : StatedTangle (surface false).punctured} {ε ε' : ℤˣ}
  {ψ : EuclideanHalfSpace 2 → (surface false).punctured} {c r : ℝ}

/-- **A small arc at the bottom is a maximum below the rest.** -/
theorem slabValue_capExtension_bottom
    (hψ : IsPositiveHalfPlaneChart (surface false).puncturedOrientation ψ)
    (hcol : IsColumn (ψ ∘ halfPlanePoint) halfBox c r β.support)
    (hgap : IsHeightGap (ψ (halfPlanePoint 0)) c r β.support)
    (hag : AgreesInColumn (ψ ∘ halfPlanePoint) halfBox c r β.support β.statedEnds capModel
      {(capHighEnd, ε), (capLowEnd, ε')} α)
    (n m : ℕ) (i : Fin (n + 1)) (e : Fin β.numArcs × Fin 2 ≃ Fin n ⊕ Fin m)
    (e' : Fin α.numArcs × Fin 2 ≃ Fin (n + 2) ⊕ Fin m)
    (he : IsTangleNumbering β.toTangle e) (he' : IsTangleNumbering α.toTangle e')
    (hpos : ∀ k, endCoord α.toTangle (e'.symm (inl (skipEquiv i (inl k)))) =
      coordAt false (capPoint ψ c r k)) :
    slabValue ω e' (tangleSlab α.toTangle) =
      weightMatrix (cupWeight ω) (capWeight ω) (capAt i) *
        slabValue ω e (tangleSlab β.toTangle) := by
  obtain ⟨hr, hc0, hc1, hdisj⟩ := hcol
  set mid := c + slabShift (edgeCoord ψ 0) with hmid
  -- the edge is at the bottom
  have h0 : edgeLevel false (edgeCoord ψ 0) = 0 := by
    have h := endCoord_fst_eq_zero he' (e'.apply_symm_apply (inl (skipEquiv i (inl 0))))
    rw [hpos 0] at h
    refine edgeLevel_center hψ (v := Skein.planePoint (capLowEnd : E))
      (by simp [Skein.planePoint, capLowEnd]) ?_
    simpa [coordAt_edgeColumn, edgeLevel] using h
  -- the keys of the ends
  have hα : α.statedEnds = β.statedEnds ∪ range fun k => (capPoint ψ c r k, ![ε', ε] k) := by
    rw [hag.2, columnEnds_pair]
  have hbox : ∀ k, ![capLowEnd, capHighEnd] k ∈ halfBox := fun k => by
    fin_cases k <;>
      refine ⟨by simp [capLowEnd, capHighEnd], fun i => ?_⟩ <;> fin_cases i <;>
      simp [capLowEnd, capHighEnd] <;> norm_num
  have hnew : ∀ k (p : β.End), (β.endPoint p).proj ≠ capPoint ψ c r k := fun k p he =>
    disjoint_left.1 hdisj ⟨_, β.toTangle.endPoint_mem_support p, he⟩
      (mem_image_of_mem _ (hbox k))
  have hkey : ∀ k, slabKey (bandOf α.toTangle) (e'.symm (inl (skipEquiv i (inl k)))) =
      (mid + ![-(r / 4), r / 4] k) / 2 := fun k => by
    rw [slabKey_eq_slabPoint, hpos k]
    have := (edgeSlab_edge hψ c r h0 (q := ![capLowEnd, capHighEnd] k)
      (by fin_cases k <;> simp [capLowEnd, capHighEnd])).2
    change edgeSlab ψ c r (![capLowEnd, capHighEnd] k) 0 = _
    fin_cases k <;> simp [capLowEnd, capHighEnd, hmid] at this ⊢ <;> linarith
  obtain ⟨f, hfr, hfl⟩ := exists_endEquiv_insert hα
    (fun h => by
      have := congrArg Prod.snd h
      simp [column, capLowEnd, capHighEnd] at this
      rcases this with h | h <;> linarith) hnew
  have hfc := fun p => slabTop_slabKey_slabFlag_congr (hfr p).1
  set F : Fin (n + 2) → ℝ := fun x => slabKey (bandOf α.toTangle) (e'.symm (inl x))
  set G : Fin n → ℝ := fun j => slabKey (bandOf β.toTangle) (e.symm (inl j))
  have hG : ∀ j, r ≤ |2 * G j - mid| := fun j => by
    have hlev := endCoord_fst_eq_zero he (e.apply_symm_apply (inl j))
    set p := e.symm (inl j)
    have hsup := β.toTangle.endPoint_mem_support (p.1, finTwoEquiv p.2)
    refine le_of_le_of_eq (le_abs_keyGap ⟨hr, hc0, hc1, hdisj⟩ hgap h0 hsup
      (Ioo_subset_Icc_self (β.height_mem_of_mem_support hsup)) ?_) ?_
    · simpa [faceLevel, edgeLevel, slabFramed, frameCoord, slabPoint, endCoord] using hlev
    · simp only [G, slabKey_eq_slabPoint, hmid]
      rfl
  have hins : ∀ j, ∃ x, F x = G j := fun j => by
    obtain ⟨h1, h2, -⟩ := hfc (e.symm (inl j))
    have hR : (e' (f (inr (e.symm (inl j))))).isRight = false := by
      rw [he'.isRight_eq, h1, ← he.isRight_eq, e.apply_symm_apply]
      rfl
    obtain ⟨x, hx⟩ : ∃ x, e' (f (inr (e.symm (inl j)))) = inl x := by
      rcases hh : e' (f (inr (e.symm (inl j)))) with x | x
      · exact ⟨x, rfl⟩
      · simp [hh] at hR
    exact ⟨x, by simp only [F, G, ← hx, e'.symm_apply_apply, h2]⟩
  have hrange : range F = range G ∪ {(mid + -(r / 4)) / 2, (mid + r / 4) / 2} := by
    refine Subset.antisymm ?_ (union_subset ?_ ?_)
    · rintro _ ⟨x, rfl⟩
      obtain ⟨k | p, hp⟩ := f.surjective (e'.symm (inl x))
      · have : endCoord α.toTangle (e'.symm (inl x)) =
            endCoord α.toTangle (e'.symm (inl (skipEquiv i (inl k)))) := by
          rw [← hp, (hfl k).1, hpos k]
        have hx : F x = F (skipEquiv i (inl k)) := by
          simp only [F, slabKey_eq_slabPoint, this]
        rw [hx]
        refine .inr ?_
        fin_cases k <;> simp [F, hkey]
      · obtain ⟨h1, h2, -⟩ := hfc p
        have hL : (e p).isRight = false := by
          rw [he.isRight_eq, ← h1, ← he'.isRight_eq, hp, e'.apply_symm_apply]
          rfl
        obtain ⟨j, hj⟩ : ∃ j, e p = inl j := by
          rcases hh : e p with j | j
          · exact ⟨j, rfl⟩
          · simp [hh] at hL
        exact .inl ⟨j, by simp only [F, G, ← hp, h2, ← hj, e.symm_apply_apply]⟩
    · rintro _ ⟨j, rfl⟩
      obtain ⟨x, hx⟩ := hins j
      exact ⟨x, hx⟩
    · rintro _ (rfl | rfl)
      exacts [⟨_, hkey 0⟩, ⟨_, hkey 1⟩]
  obtain ⟨hlo, hhi⟩ := lt_gap_of_range_eq he'.bottom_strictMono he.bottom_strictMono
    (hkey 0) (hkey 1) hrange fun j => by
      have := hG j
      simp only [G, le_abs] at this
      rintro (h | h) <;> simp at h <;> rcases this with h' | h' <;> linarith
  -- the graphs near the bottom
  obtain ⟨w, hw, q, V, Φ, hΦ, hq, hV, hq2, hqend, hVh, hV2, hpts⟩ :=
    he.isSlabBand.exists_flatFace_bottom
  obtain ⟨Wβ, hβ, homβ, hptsβ⟩ := hΦ.2.2 he.isSlabBand fun x hx => .inr hx
  have hq0 : ∀ j, q j 0 0 = G j := fun j => by rw [hqend j]; rfl
  have hgraphs := eventually_isGapGraphs (i := i) (c := 0) (u := (mid - r / 2) / 2)
    (w := (mid + r / 2) / 2) hq hV hq2 (fun a b hab => by
      simpa only [hq0] using he.bottom_strictMono hab)
    (fun j hj => by
      have h1 := hlo j hj
      simp at h1
      simp only [hq0]
      rcases le_abs.1 (hG j) with h | h <;> simp only [G] at h ⊢ <;> linarith)
    (fun j hj => by
      have h1 := hhi j hj
      simp at h1
      simp only [hq0]
      rcases le_abs.1 (hG j) with h | h <;> simp only [G] at h ⊢ <;> linarith)
    fun j => ⟨hV2 j 0 ⟨le_rfl, hw.le⟩, hVh j⟩
  obtain ⟨δ, ⟨⟨⟨hG', hfront⟩, hshave⟩, hδw⟩, hδ⟩ := ((((hgraphs.and
    (eventually_exists_capFront hψ ⟨hr, hc0, hc1, hdisj⟩ hag he' h0)).and
    hβ.eventually_slabPiece_bottom).and (Ioo_mem_nhdsGT (lt_min hw one_pos))).and
    eventually_mem_nhdsWithin).exists
  obtain ⟨hδw, hδ1⟩ := lt_min_iff.1 hδw.2
  obtain ⟨γ, W, κ, hA, homA, hptsA, hκ, hκ0, hκ1⟩ := hfront
  -- the flattened band
  have hpts' : slabFramedPoints γ W = slabFramedPoints (tangleSlab β.toTangle).1
      (tangleSlab β.toTangle).2 ∪ (fun t => (κ t, columnField r)) '' Icc 0 1 := by
    rw [hptsA, slabFramedPoints_tangleSlab]
  obtain ⟨WA, hA', homA', hptsA'⟩ := hΦ.2.2 hA fun x hx => by
    rcases hpts' ▸ hx with h | ⟨t, -, rfl⟩
    · exact .inr h
    · exact .inl (by simp [columnField])
  rw [hpts', image_union, ← hptsβ, image_image,
    show (fun t => Φ (κ t, columnField r)) = fun t => (κ t, columnField r) from
      funext fun t => hΦ.2.1 _ (by simp [columnField])] at hptsA'
  -- the arc
  have hκlev : ∀ t ∈ Ioo (0 : ℝ) 1, κ t 2 ∈ Ioo 0 δ := fun t ht => by
    simpa [edgeLevel] using hκ.level_mem t ht
  have hκend : ∀ b : Fin 2, κ ((b : ℕ) : ℝ) 2 = 0 := fun b => by
    have h1 := (edgeSlab_edge hψ c r h0 (q := capLowEnd) (by simp [capLowEnd])).1
    have h2 := (edgeSlab_edge hψ c r h0 (q := capHighEnd) (by simp [capHighEnd])).1
    fin_cases b <;> simp [hκ0, hκ1]
    exacts [by simpa [faceLevel, edgeLevel] using h1, by simpa [faceLevel, edgeLevel] using h2]
  have hκI : ∀ t ∈ Icc (0 : ℝ) 1, κ t 2 ∈ Ico 0 δ := fun t ht => by
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht'
    · have := hκend 0; simp at this; simp [this, hδ.out]
    · have := hκend 1; simp at this; simp [this, hδ.out]
    · exact Ioo_subset_Ico_self (hκlev t ht')
  -- the part above
  obtain ⟨γX, WX, hX, homX⟩ := hshave fun d t ht hz => by
    have hmem : ((tangleSlab β.toTangle).1 d t, Wβ d t) ∈
        ⋃ j, (fun z => (q j z, V j z)) '' Icc 0 δ := by
      rw [← hpts δ hδw.le, ← hptsβ]
      exact ⟨mem_slabFramedPoints.2 ⟨d, t, ht, rfl⟩, by simp [hz, hδ.out.le]⟩
    obtain ⟨j, z, hz', he⟩ := mem_iUnion.1 hmem
    rw [← show V j z = Wβ d t from congrArg Prod.snd he]
    exact hV2 j z ⟨hz'.1, hz'.2.trans hδw.le⟩
  have hX' : IsSlabPiece δ 1 (slabFramedPoints γ WA) e γX WX := ⟨hX.band, by
    rw [hX.framedPoints_eq, slabPiece, slabPiece, hptsA', union_inter_distrib_right,
      show (fun t => (κ t, columnField r)) '' Icc 0 1 ∩ {x | x.1 2 ∈ Icc δ 1} = ∅ from
        subset_empty_iff.1 fun _ ⟨⟨t, ht, e⟩, hx⟩ => (hκI t ht).2.not_ge (e ▸ hx).1, union_empty]⟩
  -- the layer
  obtain ⟨eT, γT, WT, hT, hvalT⟩ := exists_capPiece ω hδ.out
    (hG'.mono (Icc_subset_Icc (by linarith [hδ.out]) (by linarith)))
    (fun j => hV2 j 0 ⟨le_rfl, hw.le⟩) (fun j => hV2 j δ ⟨hδ.out.le, hδw.le⟩) hκ.smooth
    hκ.front_injOn hκ.front_immersed (fun t ht => by
      have := abs_lt.1 (hκ.near_mid t ht)
      constructor <;> linarith)
    hκlev hκend hκ.transverse (half_pos hr) (.inl rfl)
    fun t ht h => by simpa using hκ.level_dir t ht h
  have hT' : IsSlabPiece 0 δ (slabFramedPoints γ WA) eT γT WT := ⟨hT.band, by
    rw [hT.framedPoints_eq, slabPiece, slabPiece, hptsA', ← hpts δ hδw.le, ← hptsβ,
      union_inter_distrib_right, union_inter_distrib_right]
    congr 2
    simp [inter_assoc]⟩
  rw [slabValue_eq_of_homotopic ω homA, slabValue_eq_of_homotopic ω homA',
    slabValue_eq_mul_of_pieces ω ⟨hδ.out, hδ1⟩ hA' hT' hX', hvalT, zpow_zero, Units.val_one,
    one_smul, ← slabValue_eq_of_homotopic ω homX, ← slabValue_eq_of_homotopic ω homβ]

end Canon.QuantumTrace
