import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.EdgeGap

/-!
# The two strands of a boundary triple near the face

In the slab the two strands of a boundary triple reach the face of their edge at half the radius
around the middle of their column, on either side, and the other ends at this face keep away by
the radius. Near the face the framed points off the column are therefore those of the other
graphs over the level.

## Main results

* `Canon.QuantumTrace.strand_gap`: the ends at the face on the two sides of the strands.
* `Canon.QuantumTrace.eventually_rest_graphs`: the framed points off the column near the face.
-/

noncomputable section

open Set Filter Function Sum
open scoped Manifold Topology

namespace Canon.QuantumTrace

open Skein StripModel

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {ψ : EuclideanHalfSpace 2 → (surface false).punctured} {c r : ℝ} {top : Bool}
  {α : StatedTangle (surface false).punctured} {K : Set (FramedPoint (surface false).punctured)}
  {Ends : Set (((surface false).punctured × ℝ) × ℤˣ)} {M : Set (E × ℤˣ)}
  {n : ℕ} {i : Fin (n + 1)}

/-- A point of the strands is at one of the two heights. -/
lemma strandsModel_height {q : E} (hq : q ∈ strandsModel) :
    q 1 = -q 2 ∧ (q 2 = -(1 / 4) ∨ q 2 = 1 / 4) := by
  obtain ⟨h1, h2⟩ := hq
  refine ⟨by linarith, ?_⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h1.trans (by norm_num : (1 : ℝ) / 16 = (1 / 4) ^ 2))
    with h | h
  · exact .inl (by linarith)
  · exact .inr (by linarith)

/-- The first coordinate of a point of a column in the slab, doubled. -/
lemma two_mul_edgeSlab (q : E) : 2 * edgeSlab ψ c r q 0 =
    c + r * q 2 + slabShift (edgeCoord ψ (Skein.planePoint q)) := by
  simp [edgeSlab_eq]
  ring

/-- What holds near the face holds at all small levels. -/
lemma eventually_faceLevels {P : ℝ → Prop}
    (h : ∀ᶠ z in 𝓝 (if top then (1 : ℝ) else 0), P z) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ z, edgeLevel top (z, 0) ∈ Icc 0 δ → P z := by
  obtain ⟨ρ, hρ, hsub⟩ := Metric.eventually_nhds_iff.1 h
  filter_upwards [Ioo_mem_nhdsGT hρ] with δ hδ z hz
  refine hsub ?_
  rw [Real.dist_eq, abs_lt]
  cases top <;> simp [edgeLevel] at hz ⊢ <;> constructor <;> linarith [hδ.2]

/-- A framed point with the place of a point of a column in the slab is over the column. -/
lemma proj_eq_column {f : FramedPoint (surface false).punctured} {q : E}
    (h : (slabFramed f).1 = edgeSlab ψ c r q) : f.proj = column (ψ ∘ halfPlanePoint) c r q :=
  coordAt_injective false (slabPoint_injective h)

section Chart

variable (hψ : IsPositiveHalfPlaneChart (surface false).puncturedOrientation ψ)
  (h0 : edgeLevel top (edgeCoord ψ 0) = 0)
include hψ h0

/-- The strands reach the face at half the radius on either side of the middle. -/
theorem strands_level_zero {q : E} (hq : q ∈ strandsModel ∩ halfBox)
    (hl : faceLevel top (edgeSlab ψ c r q) = 0) :
    2 * edgeSlab ψ c r q 0 = c + slabShift (edgeCoord ψ 0) + r * q 2 := by
  rw [faceLevel_edgeSlab] at hl
  have hv : q 0 = 0 := by
    by_contra hne
    exact (edgeLevel_pos hψ top (v := Skein.planePoint q)
      (show 0 < Skein.planePoint q 0 by
        simpa [Skein.planePoint] using lt_of_le_of_ne hq.2.1 (Ne.symm hne))).ne' hl
  have e : Skein.planePoint q = Canon.planePoint 0 (q 1) :=
    plane_ext (by simp [Skein.planePoint, hv]) (by simp [Skein.planePoint])
  rw [two_mul_edgeSlab, e, slabShift_edge hψ h0]
  ring

/-- Near the face the strands stay near their ends. -/
theorem eventually_strands_near (hr : 0 < r) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ q ∈ strandsModel ∩ halfBox, faceLevel top (edgeSlab ψ c r q) ≤ δ →
      |2 * edgeSlab ψ c r q 0 - (c + slabShift (edgeCoord ψ 0) + r * q 2)| < r / 8 := by
  obtain ⟨ε, hnear, hε⟩ := ((eventually_slabShift_near hψ h0
    (show 0 < r / 8 by positivity)).and eventually_mem_nhdsWithin).exists
  obtain ⟨μ, hμ0, hμ⟩ := exists_pos_le_edgeLevel hψ (top := top) hε
  filter_upwards [Ioo_mem_nhdsGT hμ0] with δ hδ q hq hl
  rw [faceLevel_edgeSlab] at hl
  set v := Skein.planePoint q
  have h1 : |v 1| ≤ 1 := by simpa [v, Skein.planePoint] using (hq.2.2 1).le
  have h0' : v 0 ≤ 1 := by
    simpa [v, Skein.planePoint] using (le_abs_self _).trans (hq.2.2 0).le
  have hv : v ∈ edgeStrip ε := by
    refine ⟨⟨by simpa [v, Skein.planePoint] using hq.2.1, ?_⟩, h1⟩
    by_contra hne
    push Not at hne
    linarith [hμ v hne.le h0' h1, hδ.2]
  rw [two_mul_edgeSlab]
  refine lt_of_eq_of_lt ?_ (hnear v hv)
  congr 1
  ring

/-- Both strands pass each small level. -/
theorem eventually_exists_strand :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ z ∈ Icc (0 : ℝ) δ, ∀ s ∈ ({-(1 / 4), 1 / 4} : Set ℝ),
      ∃ q ∈ strandsModel ∩ halfBox, faceLevel top (edgeSlab ψ c r q) = z ∧ q 2 = s := by
  set f : ℝ → ℝ → ℝ := fun s x => edgeLevel top (edgeCoord ψ (Canon.planePoint x (-s)))
  have hpos : ∀ s, 0 < f s (1 / 2) := fun s => edgeLevel_pos hψ top (by simp)
  filter_upwards [Ioo_mem_nhdsGT (lt_min (hpos (-(1 / 4))) (hpos (1 / 4)))] with δ hδ z hz s hs
  have hc : ContinuousOn (f s) (Icc 0 (1 / 2)) :=
    (contDiffOn_edgeLevel hψ top).continuousOn.comp
      (continuous_planePoint continuous_id continuous_const).continuousOn
      fun x hx => by simpa [halfPlane] using hx.1
  have hz' : z ∈ Icc (f s 0) (f s (1 / 2)) := by
    refine ⟨(edgeLevel_edgeCoord_zero hψ h0 (by simp)).trans_le hz.1, hz.2.trans ?_⟩
    rcases hs with rfl | rfl
    · exact hδ.2.le.trans (min_le_left _ _)
    · exact hδ.2.le.trans (min_le_right _ _)
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc (by norm_num) hc hz'
  have hs4 : |s| = 1 / 4 := by rcases hs with rfl | rfl <;> norm_num
  refine ⟨!₂[x, -s, s], ⟨⟨?_, by simp⟩, by simpa using hx.1, fun j => ?_⟩, ?_, by simp⟩
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, neg_sq]
    rw [← sq_abs, hs4]
    norm_num
  · fin_cases j <;> simp [hs4] <;> norm_num
    rw [abs_of_nonneg hx.1]
    linarith [hx.2]
  · rw [faceLevel_edgeSlab, ← hfx]
    exact congrArg (fun v => edgeLevel top (edgeCoord ψ v))
      (plane_ext (by simp [Skein.planePoint]) (by simp [Skein.planePoint]))

/-- **The ends beside the strands.** Increasing first coordinates of points of the tangle on the
face, with the strands at `i` and `i + 1`: the others keep away from the middle by the radius, on
the side of their index. -/
theorem strand_gap (hcol : IsColumn (ψ ∘ halfPlanePoint) halfBox c r K)
    (hgap : IsHeightGap (ψ (halfPlanePoint 0)) c r K)
    (hag : AgreesInColumn (ψ ∘ halfPlanePoint) halfBox c r K Ends strandsModel M α)
    {X : Fin (n + 2) → ℝ} (hX : StrictMono X)
    (hend : ∀ j, ∃ f ∈ α.support, f.height ∈ Icc (0 : ℝ) 1 ∧
      faceLevel top (slabFramed f).1 = 0 ∧ (slabFramed f).1 0 = X j)
    (hk : ∀ k, 2 * X (PlanarMatching.skipEquiv i (inl k)) =
      c + slabShift (edgeCoord ψ 0) + r * ![-(1 / 4), 1 / 4] k) (j : Fin n) :
    ((j : ℕ) < i → 2 * X (PlanarMatching.skipEquiv i (inr j)) ≤
      c + slabShift (edgeCoord ψ 0) - r) ∧
    (¬ (j : ℕ) < i → c + slabShift (edgeCoord ψ 0) + r ≤
      2 * X (PlanarMatching.skipEquiv i (inr j))) := by
  obtain ⟨f, hf, hh, hl, hx⟩ := hend (PlanarMatching.skipEquiv i (inr j))
  rw [hag.1] at hf
  rcases hf with hf | hf
  · have h := le_abs_keyGap hcol hgap h0 hf hh hl
    rw [hx] at h
    have hr := hcol.1
    refine ⟨fun hji => ?_, fun hji => ?_⟩
    · have hlt : X (PlanarMatching.skipEquiv i (inr j)) < X (PlanarMatching.skipEquiv i (inl 0)) :=
        hX (Fin.lt_def.2 (by simp [hji]))
      have := hk 0
      rcases le_abs.1 h with h | h <;> simp at this <;> linarith
    · have hlt : X (PlanarMatching.skipEquiv i (inl 1)) < X (PlanarMatching.skipEquiv i (inr j)) :=
        hX (Fin.lt_def.2 (by simp [hji]; omega))
      have := hk 1
      rcases le_abs.1 h with h | h <;> simp at this <;> linarith
  · exfalso
    obtain ⟨q', hq', hq'e⟩ : slabFramed f ∈ (fun q => (edgeSlab ψ c r q, columnField r)) ''
        (strandsModel ∩ halfBox) := slabFramed_image_edgePiece (strandsModel ∩ halfBox) ▸
      mem_image_of_mem _ hf
    rw [← congrArg Prod.fst hq'e] at hl hx
    have e := strands_level_zero hψ h0 hq' hl
    rw [hx] at e
    rcases (strandsModel_height hq'.1).2 with h | h
    · have h' : X (PlanarMatching.skipEquiv i (inr j)) =
          X (PlanarMatching.skipEquiv i (inl 0)) := by
        have := hk 0
        simp at this
        rw [h] at e
        linarith
      exact absurd (hX.injective h') (by simp)
    · have h' : X (PlanarMatching.skipEquiv i (inr j)) =
          X (PlanarMatching.skipEquiv i (inl 1)) := by
        have := hk 1
        simp at this
        rw [h] at e
        linarith
      exact absurd (hX.injective h') (by simp)

/-- **Off the column near the face.** When near the face the points of the tangle with two
strands, their fields changed, are graphs over the level, of which the two of the strands start at
half the radius around the middle and the others at least the radius away, those off the column
are the others. -/
theorem eventually_rest_graphs (hcol : IsColumn (ψ ∘ halfPlanePoint) halfBox c r K)
    (hag : AgreesInColumn (ψ ∘ halfPlanePoint) halfBox c r K Ends strandsModel M α)
    {Φ : E × E → E × E} (hΦ : ∀ x, (Φ x).1 = x.1)
    {Q V : Fin (n + 2) → ℝ → E} (hQ : ∀ j, Continuous (Q j)) (hQ2 : ∀ j z, Q j z 2 = z)
    {η : ℝ} (hη : 0 < η)
    (hA : Φ '' (slabFramed '' α.support) ∩ {x | faceLevel top x.1 ∈ Icc 0 η} =
      ⋃ j, (fun z => (Q j z, V j z)) '' {z | edgeLevel top (z, 0) ∈ Icc 0 η})
    (hk : ∀ k, 2 * Q (PlanarMatching.skipEquiv i (inl k)) (if top then 1 else 0) 0 =
      c + slabShift (edgeCoord ψ 0) + r * ![-(1 / 4), 1 / 4] k)
    (hj : ∀ j, r ≤ |2 * Q (PlanarMatching.skipEquiv i (inr j)) (if top then 1 else 0) 0 -
      (c + slabShift (edgeCoord ψ 0))|) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), Φ '' (slabFramed '' K) ∩ {x | faceLevel top x.1 ∈ Icc 0 δ} =
      ⋃ j : Fin n, (fun z => (Q (PlanarMatching.skipEquiv i (inr j)) z,
        V (PlanarMatching.skipEquiv i (inr j)) z)) '' {z | edgeLevel top (z, 0) ∈ Icc 0 δ} := by
  have hr := hcol.1
  set m := c + slabShift (edgeCoord ψ 0) with hm
  have hcont : ∀ j, Continuous fun z => 2 * Q j z 0 := fun j =>
    continuous_const.mul ((PiLp.continuous_apply 2 _ 0).comp (hQ j))
  have hnear : ∀ᶠ z in 𝓝 (if top then (1 : ℝ) else 0), (∀ k : Fin 2,
      |2 * Q (PlanarMatching.skipEquiv i (inl k)) z 0 - (m + r * ![-(1 / 4), 1 / 4] k)| < r / 8) ∧
      ∀ j : Fin n, r / 2 < |2 * Q (PlanarMatching.skipEquiv i (inr j)) z 0 - m| :=
    (eventually_all.2 fun k => ((hcont _).sub continuous_const).abs.continuousAt.eventually_lt
      continuousAt_const (by simp [hk k]; positivity)).and
    (eventually_all.2 fun j => continuousAt_const.eventually_lt
      ((hcont _).sub continuous_const).abs.continuousAt (by linarith [hj j]))
  filter_upwards [eventually_faceLevels hnear, eventually_strands_near hψ h0 hr (c := c),
    eventually_exists_strand hψ h0 (c := c) (r := r), Ioo_mem_nhdsGT hη] with δ hg hp hex hδ
  have hlev : ∀ j z, faceLevel top (Q j z) = edgeLevel top (z, 0) := fun j z => by
    simp [faceLevel, edgeLevel, hQ2]
  have hS : slabFramed '' α.support = slabFramed '' K ∪
      (fun q => (edgeSlab ψ c r q, columnField r)) '' (strandsModel ∩ halfBox) := by
    rw [hag.1, image_union, slabFramed_image_edgePiece]
  ext x
  simp only [mem_inter_iff, mem_ofPred_eq, mem_iUnion]
  constructor
  · rintro ⟨⟨_, ⟨f, hf, rfl⟩, rfl⟩, hl⟩
    have hmem : Φ (slabFramed f) ∈
        Φ '' (slabFramed '' α.support) ∩ {x | faceLevel top x.1 ∈ Icc 0 η} :=
      ⟨mem_image_of_mem _ (hS ▸ Or.inl (mem_image_of_mem _ hf)), hl.1, hl.2.trans hδ.2.le⟩
    rw [hA, mem_iUnion] at hmem
    obtain ⟨j, z, hz, he⟩ := hmem
    simp only at he
    have hzδ : edgeLevel top (z, 0) ∈ Icc 0 δ :=
      ⟨hz.1, (hlev j z).symm.trans_le
        ((congrArg (fun x : E × E => faceLevel top x.1) he).trans_le hl.2)⟩
    obtain ⟨k | j', rfl⟩ := (PlanarMatching.skipEquiv i).surjective j
    · exfalso
      obtain ⟨q, hq, hql, hq2⟩ := hex _ hzδ (![-(1 / 4), 1 / 4] k) (by fin_cases k <;> simp)
      have hq' : Φ (edgeSlab ψ c r q, columnField r) ∈
          Φ '' (slabFramed '' α.support) ∩ {x | faceLevel top x.1 ∈ Icc 0 η} :=
        ⟨mem_image_of_mem _ (hS ▸ Or.inr (mem_image_of_mem _ hq)),
          by simp only [mem_ofPred_eq, hΦ, hql]; exact hz⟩
      rw [hA, mem_iUnion] at hq'
      obtain ⟨j', z', hz', he'⟩ := hq'
      have hQq : Q j' z' = edgeSlab ψ c r q := (congrArg Prod.fst he').trans (hΦ _)
      have hzz : z' = z := by
        have h1 : faceLevel top (Q j' z') = edgeLevel top (z, 0) := by rw [hQq, hql]
        rw [hlev] at h1
        cases top <;> simpa [edgeLevel] using h1
      subst hzz
      have hx := hp q hq (by rw [hql]; exact hzδ.2)
      rw [hq2, ← hQq] at hx
      obtain ⟨g1, g2⟩ := hg z' hzδ
      obtain ⟨k' | j'', rfl⟩ := (PlanarMatching.skipEquiv i).surjective j'
      · have hkk : k' = k := by
          have h1 := abs_lt.1 (g1 k')
          have h2 := abs_lt.1 hx
          fin_cases k <;> fin_cases k' <;> first | rfl | (simp at h1 h2; linarith)
        subst hkk
        refine disjoint_left.1 hcol.2.2.2 ⟨f, hf, rfl⟩ ⟨q, hq.2, (proj_eq_column ?_).symm⟩
        exact ((congrArg Prod.fst he).trans (hΦ _)).symm.trans hQq
      · have h1 := g2 j''
        have h2 := abs_lt.1 hx
        rcases lt_abs.1 h1 with h1 | h1 <;> fin_cases k <;> simp at h2 <;> linarith
    · exact ⟨j', z, hzδ, he⟩
  · rintro ⟨j, z, hz, rfl⟩
    have hmem : (Q (PlanarMatching.skipEquiv i (inr j)) z,
        V (PlanarMatching.skipEquiv i (inr j)) z) ∈
        Φ '' (slabFramed '' α.support) ∩ {x | faceLevel top x.1 ∈ Icc 0 η} := by
      rw [hA]
      exact mem_iUnion_of_mem _ ⟨z, ⟨hz.1, hz.2.trans hδ.2.le⟩, rfl⟩
    refine ⟨?_, by rw [hlev]; exact hz⟩
    rw [hS] at hmem
    obtain ⟨y, hy | ⟨q, hq, rfl⟩, he⟩ := hmem.1
    · exact ⟨y, hy, he⟩
    exfalso
    have hQe : edgeSlab ψ c r q = Q (PlanarMatching.skipEquiv i (inr j)) z :=
      (hΦ (edgeSlab ψ c r q, columnField r)).symm.trans (congrArg Prod.fst he)
    have h1 := abs_lt.1 (hp q hq (by rw [hQe, hlev]; exact hz.2))
    rw [hQe] at h1
    rcases lt_abs.1 ((hg z hz).2 j) with h2 | h2 <;>
      rcases (strandsModel_height hq.1).2 with h | h <;> rw [h] at h1 <;> linarith

end Chart

end Canon.QuantumTrace

end
