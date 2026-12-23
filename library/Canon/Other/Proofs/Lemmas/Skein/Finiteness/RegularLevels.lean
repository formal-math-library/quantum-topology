import Canon.Other.Proofs.Lemmas.Analysis.RegularLevelCount
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.MiddleThickening
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.SlabLevels
import Canon.Other.Proofs.Lemmas.Skein.GenericProjection.Existence
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.Product

/-!
# Regular levels in the middle of the bands

A link in the thickened middle surface of a graph model is isotopic to one with a regular shadow
that crosses, in the middle of every band, some level transversally, away from the double points,
and about as often at most as a coordinate along the band varies on it.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein.GraphModel

open BandModel (Plane)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} (Γ : GraphModel o)

/-- The slice of the middle surface across a band at a level. -/
def middleSlice (e : Γ.Edge) (t : ℝ) : Set Γ.middleSurface := Subtype.val ⁻¹' Γ.levelSlice e t

/-- The slices of the middle surface are closed. -/
theorem isClosed_middleSlice [T2Space M] (e : Γ.Edge) (t : ℝ) :
    IsClosed (Γ.middleSlice e t) := by
  refine IsClosed.preimage continuous_subtype_val (IsCompact.isClosed ?_)
  refine IsCompact.image (Metric.isCompact_of_isClosed_isBounded ?_ ?_)
    (Γ.isPositiveEmbedding_tube e).1.continuous
  · simp only [closedSlab, ofPred_and]
    exact ((isClosed_le (by fun_prop) continuous_const).inter
      ((isClosed_le (by fun_prop) continuous_const).inter
        (isClosed_le (by fun_prop) continuous_const))).inter
      (isClosed_eq (by fun_prop) continuous_const)
  · refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 3))) (r := 3)).subset
      fun p hp => ?_
    obtain ⟨⟨h0, h1, h2⟩, -⟩ := hp
    have h : ‖p‖ ^ 2 ≤ 3 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs]
      nlinarith [abs_nonneg (p 0), abs_nonneg (p 1), abs_nonneg (p 2)]
    simpa using (abs_le_of_sq_le_sq' h (by norm_num)).2

/-- A point of a slice near the middle of a band is the point of its rectangle at that level. -/
theorem exists_pieceIncl_of_mem_middleSlice {e : Γ.Edge} {t : ℝ} (ht : |t| < 1 / 2)
    {x : Γ.middleSurface} (hx : x ∈ Γ.middleSlice e t) :
    ∃ q : Γ.middleDomain (.inr e), x = Γ.pieceIncl (.inr e) q ∧ (q : Plane) 0 = t := by
  obtain ⟨r, ⟨hr, hrt⟩, hxr⟩ := hx
  obtain ⟨i, ⟨q, hq⟩, rfl⟩ : ∃ i q, Γ.pieceIncl i q = x := by
    obtain ⟨i, hi⟩ := Γ.exists_mem_middleChart_source x
    rw [middleChart_source] at hi
    exact ⟨i, hi⟩
  change Γ.tube e r = Γ.pieceMap i q 0 at hxr
  rcases i with v | e'
  · obtain ⟨s, hs, -⟩ := Γ.eq_portMap_of_ball_eq_tube v e _
      (Γ.liftPlane_mem_closedBall hq (h := 0) (by simp)) r hr hxr.symm
    rw [hrt] at hs
    have := abs_lt.1 ht
    cases s <;> simp [endSign] at hs <;> linarith
  · obtain rfl : e = e' := by
      by_contra hne
      exact Set.disjoint_left.1 (Γ.disjoint_tube e e' hne) ⟨r, hr, rfl⟩
        ⟨_, Γ.liftPlane_mem_closedSlab hq (h := 0) (by simp), hxr.symm⟩
    refine ⟨⟨q, hq⟩, rfl, ?_⟩
    have := (Γ.isPositiveEmbedding_tube e).1.injective hxr
    rw [← hrt, this, (liftPlane_apply _ _).1]

/-- Functions which are the first coordinate on the middle part of a band agree near its slices
there. -/
theorem eventuallyEq_of_mem_middleSlice {e : Γ.Edge}
    {f g : Γ.middleSurface × openUnitInterval → ℝ}
    (hf : ∀ (q : Γ.middleDomain (.inr e)) h, |(q : Plane) 0| ≤ 1 / 4 →
      f (Γ.pieceIncl (.inr e) q, h) = (q : Plane) 0)
    (hg : ∀ (q : Γ.middleDomain (.inr e)) h, |(q : Plane) 0| ≤ 1 / 4 →
      g (Γ.pieceIncl (.inr e) q, h) = (q : Plane) 0)
    {t : ℝ} (ht : |t| < 1 / 4) {z : Γ.middleSurface × openUnitInterval}
    (hz : z.1 ∈ Γ.middleSlice e t) : f =ᶠ[𝓝 z] g := by
  obtain ⟨q, hq, hqt⟩ := Γ.exists_pieceIncl_of_mem_middleSlice (by linarith) hz
  set O := Γ.pieceIncl (.inr e) '' {q' | |(q' : Plane) 0| < 1 / 4}
  have hO : IsOpen O := (Γ.isOpenEmbedding_pieceIncl _).isOpenMap _
    (isOpen_lt (by fun_prop) continuous_const)
  filter_upwards [(hO.preimage continuous_fst).mem_nhds
    (show z.1 ∈ O from ⟨q, by simpa [hqt] using ht, hq.symm⟩)] with y hy
  obtain ⟨q', hq', hy'⟩ := hy
  obtain ⟨y₁, y₂⟩ := y
  subst hy'
  rw [hf q' y₂ hq'.le, hg q' y₂ hq'.le]

/-- A function on the manifold which is the first coordinate on the middle part of a slab is the
first coordinate on the middle part of the band. -/
theorem apply_thickMap_pieceIncl {e : Γ.Edge} {φ : M → ℝ}
    (hφ : ∀ p ∈ closedSlab, |p 0| ≤ 1 / 4 → φ (Γ.tube e p) = p 0)
    (q : Γ.middleDomain (.inr e)) (h : openUnitInterval) (hq : |(q : Plane) 0| ≤ 1 / 4) :
    φ (Γ.thickMap (Γ.pieceIncl (.inr e) q, h)) = (q : Plane) 0 := by
  rw [Γ.thickMap_eq (i := .inr e) (by rw [middleChart_source]; exact mem_range_self _),
    middleChart_pieceIncl]
  exact (hφ _ (Γ.liftPlane_mem_closedSlab q.2 (abs_height_le h)) (by simpa using hq)).trans
    (by simp)

/-- A link in the thickened middle surface is isotopic to one with a regular shadow for which
each band has a level in its middle that misses the double points, is crossed transversally and
at most `2 (N + 1)` times, if a function which is the coordinate in the middle varies at most `N`
along the link. -/
theorem exists_regular_levels [T2Space M]
    (L : FramedLink ((𝓡 2).prod 𝓘(ℝ)) (Γ.middleSurface × openUnitInterval))
    {g : Γ.Edge → Γ.middleSurface × openUnitInterval → ℝ}
    (hgs : ∀ e, ContMDiff ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (g e))
    (hg : ∀ e (q : Γ.middleDomain (.inr e)) h, |(q : Plane) 0| ≤ 1 / 4 →
      g e (Γ.pieceIncl (.inr e) q, h) = (q : Plane) 0)
    {N : ℝ} (hN : ∀ e, L.variation (g e) ≤ N) :
    ∃ (L' : FramedLink ((𝓡 2).prod 𝓘(ℝ)) (Γ.middleSurface × openUnitInterval))
      (t : Γ.Edge → ℝ), L.IsIsotopic L' ∧ L'.IsRegularShadow (𝓡 2) Prod.fst ∧
      (∀ e, |t e| < 1 / 4) ∧
      (∀ e, Disjoint (Γ.middleSlice e (t e)) (L'.shadowCrossings Prod.fst)) ∧
      (∀ e, (Prod.fst '' L'.image ∩ Γ.middleSlice e (t e)).Finite ∧
        ((Prod.fst '' L'.image ∩ Γ.middleSlice e (t e)).ncard : ℝ) ≤ 2 * (N + 1)) ∧
      ∀ e i x, (L'.curve i x).1 ∈ Γ.middleSlice e (t e) →
        deriv (fun s => g e (L'.curve i s)) x ≠ 0 := by
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  obtain ⟨L', hiso, hreg, -, hvar⟩ :=
    L.exists_isIsotopic_isRegularShadow_variation_lt (I := 𝓡 2) hE contMDiff_fst
      (fun z _ => by rw [mfderiv_fst]; exact Prod.fst_surjective)
      (fun z _ => BoundarylessManifold.isInteriorPoint)
      (fun i t => BoundarylessManifold.isInteriorPoint) hgs one_pos
  have hfin := FramedLink.finite_shadowCrossings contMDiff_fst hE hreg
  have key : ∀ e, ∃ t, |t| < 1 / 4 ∧
      Disjoint (Γ.middleSlice e t) (L'.shadowCrossings Prod.fst) ∧
      ((Prod.fst '' L'.image ∩ Γ.middleSlice e t).Finite ∧
        ((Prod.fst '' L'.image ∩ Γ.middleSlice e t).ncard : ℝ) ≤ 2 * (N + 1)) ∧
      ∀ i x, (L'.curve i x).1 ∈ Γ.middleSlice e t → deriv (fun s => g e (L'.curve i s)) x ≠ 0 := by
    intro e
    have hsm : ∀ i, ContDiff ℝ 1 fun s => g e (L'.curve i s) := fun i =>
      (contMDiff_iff_contDiff.1 ((hgs e).comp (L'.contMDiff_curve i))).of_le (by simp)
    obtain ⟨t, ht, htZ, hfin', hder, hle⟩ := exists_regular_level_ncard_le_notMem hsm
      (show (-1 / 4 : ℝ) < 1 / 4 by norm_num)
      (Z₀ := (fun q : Γ.middleDomain (.inr e) => (q : Plane) 0) ''
        (Γ.pieceIncl (.inr e) ⁻¹' L'.shadowCrossings Prod.fst))
      (Finite.measure_zero ((hfin.preimage
        (Γ.isOpenEmbedding_pieceIncl _).injective.injOn).image _) _)
    have ht' : |t| < 1 / 4 := abs_lt.2 ⟨by linarith [ht.1], ht.2⟩
    have hval : ∀ {x : Γ.middleSurface}, x ∈ Γ.middleSlice e t → ∀ h, g e (x, h) = t := by
      intro x hx h
      obtain ⟨q, rfl, hq⟩ := Γ.exists_pieceIncl_of_mem_middleSlice (by linarith) hx
      rw [hg e q h (by rw [hq]; exact ht'.le), hq]
    -- every time reduces to the unit interval
    have hper : ∀ i, Periodic (fun s => g e (L'.curve i s)) 1 := fun i s => by
      simp only [L'.periodic_curve i s]
    have hfract : ∀ i x, L'.curve i (Int.fract x) = L'.curve i x := fun i x => by
      have := Periodic.int_mul (L'.periodic_curve i) ⌊x⌋ (Int.fract x)
      rwa [mul_one, Int.fract_add_floor, eq_comm] at this
    refine ⟨t, ht', disjoint_left.2 fun x hx hx' => ?_, ?_, fun i x hx => ?_⟩
    · obtain ⟨q, rfl, hq⟩ := Γ.exists_pieceIncl_of_mem_middleSlice (by linarith) hx
      exact htZ ⟨q, hx', hq⟩
    · have hsub : Prod.fst '' L'.image ∩ Γ.middleSlice e t ⊆
          ⋃ i, (fun s => (L'.curve i s).1) '' {s ∈ Icc (0 : ℝ) 1 | g e (L'.curve i s) = t} := by
        rintro _ ⟨⟨y, hy, rfl⟩, hyt⟩
        obtain ⟨i, s, rfl⟩ := FramedLink.mem_image_iff.1 hy
        refine mem_iUnion.2 ⟨i, Int.fract s,
          ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, ?_⟩, by simp only [hfract]⟩
        rw [hfract]
        exact hval hyt (L'.curve i s).2
      have hF : (⋃ i, (fun s => (L'.curve i s).1) ''
          {s ∈ Icc (0 : ℝ) 1 | g e (L'.curve i s) = t}).Finite :=
        finite_iUnion fun i => (hfin' i).image _
      refine ⟨hF.subset hsub, ?_⟩
      have h1 : (Prod.fst '' L'.image ∩ Γ.middleSlice e t).ncard ≤
          ∑ i, {s ∈ Icc (0 : ℝ) 1 | g e (L'.curve i s) = t}.ncard := by
        refine (ncard_le_ncard hsub hF).trans ((ncard_iUnion_le_of_fintype _).trans
          (Finset.sum_le_sum fun i _ => ncard_image_le (hfin' i)))
      have h2 : L'.variation (g e) < N + 1 := (hvar e).trans_le (by linarith [hN e])
      have h3 : (∑ i, ∫ s in (0 : ℝ)..1, |deriv (fun u => g e (L'.curve i u)) s|) =
          L'.variation (g e) := rfl
      have h4 := (Nat.cast_le (α := ℝ)).2 h1
      push_cast at h4
      nlinarith [hle, h2, h3, h4]
    · have hf : deriv (fun s => g e (L'.curve i s)) (Int.fract x) ≠ 0 :=
        hder i _ ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
          (by rw [hfract]; exact hval hx (L'.curve i x).2)
      have hshift := deriv_comp_add_const (f := fun s => g e (L'.curve i s)) (a := (⌊x⌋ : ℝ))
        (x := Int.fract x)
      rw [Int.fract_add_floor] at hshift
      rw [← hshift]
      rw [show (fun s => g e (L'.curve i (s + ⌊x⌋))) = fun s => g e (L'.curve i s) from
        funext fun s => by simpa using (hper i).int_mul ⌊x⌋ s]
      exact hf
  choose t h using key
  exact ⟨L', t, hiso, hreg, fun e => (h e).1, fun e => (h e).2.1, fun e => (h e).2.2.1,
    fun e => (h e).2.2.2⟩

end Canon.Skein.GraphModel

end
