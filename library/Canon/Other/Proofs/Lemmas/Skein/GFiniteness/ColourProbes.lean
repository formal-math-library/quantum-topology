import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.GraphModels
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.ProbeChartsExist

/-!
# Probes in a thickened graph

Graphs among low points that are told apart by colourings of a shape among high points can be
squeezed into any neighbourhood of the spine without meeting that shape, which does not change the
classes of the unions.

## Main statements

* `Canon.Skein.hasShapeProbes_of_squeeze`: probes from graphs among low points.
* `Canon.Skein.GraphModel.hasColourProbes_of_probeCharts`: a graph model has probes if charts for
  probes always carry them.
-/

noncomputable section

open Set Function TensorProduct
open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory

namespace Canon.Skein

universe w v u

open RibbonSkeinModule (classOver)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M}
  {R : Type w} [CommRing R] (K : Type*) [Field K] [Algebra R K]
  {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  [BraidedCategory V] [RibbonCategory V] [Preadditive V] [Linear R V]

omit [FiniteDimensional ℝ E] [BraidedCategory V] [RibbonCategory V] [Preadditive V] in
/-- Moving one graph off another does not change the isotopy class of their union. -/
lemma isIsotopic_union_map {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    (T C : ClosedEmbeddedRibbonGraph V (CouponColour V) I N) {k : ℝ → N → N}
    (hk : ContMDiff (𝓘(ℝ).prod I) I ∞ fun p : ℝ × N => k p.1 p.2) (hinj : ∀ s, Injective (k s))
    (himm : ∀ s x, Injective (mfderiv I I (k s) x)) (hk0 : k 0 = id)
    (hd : ∀ s, Disjoint (k s '' T.1.image) C.1.image) (h₀ : Disjoint C.1.image T.1.image)
    (h₁ : Disjoint C.1.image
      (T.map (hk.comp (contMDiff_const.prodMk contMDiff_id)) (hinj 1) (himm 1)).1.image) :
    ClosedEmbeddedRibbonGraph.IsIsotopic (C.union T h₀)
      (C.union (T.map (hk.comp (contMDiff_const.prodMk contMDiff_id)) (hinj 1) (himm 1)) h₁) := by
  have hsm : ∀ s, ContMDiff I I ∞ (k s) := fun s =>
    hk.comp (contMDiff_const.prodMk contMDiff_id)
  have e : ∀ s, Disjoint (T.map (hsm s) (hinj s) (himm s)).1.image C.1.image := fun s => by
    rw [ClosedEmbeddedRibbonGraph.map, EmbeddedRibbonGraph.image_map]
    exact hd s
  refine .trans _ _ _ (.rel _ _ (ClosedEmbeddedRibbonGraph.IsotopyStep.of_hasPieces
    (T := C.union T h₀) (T' := (T.map (hsm 0) (hinj 0) (himm 0)).union C (e 0)) ?_)) (.trans _ _ _
    (.rel _ _ (T.isotopyStep_map_family_union C hk hinj himm hd rfl rfl (e 0) (e 1)))
    (.rel _ _ (ClosedEmbeddedRibbonGraph.IsotopyStep.of_hasPieces
      (EmbeddedRibbonGraph.hasPieces_union_comm _ _ h₁.symm))))
  exact (EmbeddedRibbonGraph.hasPieces_union_comm C.1 T.1 h₀).trans
    ((EmbeddedRibbonGraph.hasPieces_map_id T.1 hk0 (hsm 0) (hinj 0) (himm 0)).union
      (EmbeddedRibbonGraph.hasPieces_self C.1) (e 0) h₀.symm)

variable {K}

/-- Graphs among low points told apart by colourings of a shape among high points give probes, if
the low points can be squeezed into any neighbourhood of `G` without meeting a shape that they
miss. -/
theorem hasShapeProbes_of_squeeze {U : TopologicalSpace.Opens M} {G : Set M} (A : Set U)
    (lvl : V → ℕ) {n : ℕ}
    (Y : ClosedEmbeddedRibbonGraph (Fin n) (fun _ _ => PUnit.{1}) I U)
    (hY : Disjoint Y.1.image A)
    (hsq : ∀ W : Set M, IsOpen W → G ⊆ W → ∃ k : ℝ → U → U,
      ContMDiff (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × U => k p.1 p.2) ∧ (∀ s, Injective (k s)) ∧
      (∀ s x, Injective (mfderiv I I (k s) x)) ∧ k 0 = id ∧
      ∀ x ∈ A, (∀ s, k s x ∉ Y.1.image) ∧ (k 1 x : M) ∈ W)
    {D : ℕ → ℕ}
    (hprobe : ∃ c : ℕ, ∀ N, ∃ (b : Fin (D N) → ClosedEmbeddedRibbonGraph V (CouponColour V) I U)
      (hb : ∀ t, (b t).1.image ⊆ A),
      ∀ s, ∃ (m : ℕ) (l : Fin m → ClosedEmbeddedRibbonGraph V (CouponColour V) I U)
        (hl : ∀ i, Y.IsColouring lvl (c * (N + 1)) (l i)) (a : Fin m → K), ∀ t,
          ∑ i, a i • classOver (o.restrict U) R K
              ((l i).union (b t) ((hl i).image_eq ▸ hY.mono_right (hb t))) =
            if s = t then classOver (o.restrict U) R K
              (ClosedEmbeddedRibbonGraph.empty V (CouponColour V) I U) else 0) :
    HasShapeProbes o R K U G lvl Y D := by
  obtain ⟨c, hc⟩ := hprobe
  refine ⟨c, fun N W hW hGW => ?_⟩
  obtain ⟨k, hk, hinj, himm, hk0, hkA⟩ := hsq W hW hGW
  obtain ⟨b, hb, hid⟩ := hc N
  have hd : ∀ t s, Disjoint (k s '' (b t).1.image) Y.1.image := fun t s => by
    rw [disjoint_left]
    rintro _ ⟨x, hx, rfl⟩
    exact (hkA x (hb t hx)).1 s
  refine ⟨fun t => (b t).map (hk.comp (contMDiff_const.prodMk contMDiff_id)) (hinj 1) (himm 1),
    fun t => ?_, fun t => ?_, fun s => ?_⟩
  · simp only [ClosedEmbeddedRibbonGraph.map, EmbeddedRibbonGraph.image_map]
    exact (hd t 1).symm
  · simp only [pieceGraph, ClosedEmbeddedRibbonGraph.map, EmbeddedRibbonGraph.image_map]
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact (hkA x (hb t hx)).2
  obtain ⟨m, l, hl, a, ha⟩ := hid s
  refine ⟨m, l, hl, a, fun t => (Finset.sum_congr rfl fun i _ => ?_).trans (ha t)⟩
  refine congrArg (a i • ·) (RibbonSkeinModule.classOver_eq_of_isIsotopic ?_).symm
  exact isIsotopic_union_map (b t) (l i) hk hinj himm hk0
    (fun s => (hl i).image_eq ▸ hd t s) _ _

namespace GraphModel

variable (Γ : GraphModel o)

/-- The spine is in every low flat set. -/
lemma spine_subset_lowFlatSet {c η : ℝ} (hc : 0 ≤ c) (hη : 0 ≤ η) :
    Γ.spine ⊆ Γ.lowFlatSet c η := by
  rintro x ((hx | hx) | hx)
  · obtain ⟨v, hx⟩ := mem_iUnion.1 hx
    rw [mem_singleton_iff] at hx
    exact .inl (mem_iUnion.2 ⟨v, 0, ⟨by simpa using hη, by simp, by simp, .inl (by simp)⟩, hx.symm⟩)
  · obtain ⟨a, r, ⟨hr0, hr⟩, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨hA, hL⟩ : axialCoord (Γ.angle a) (r • radialVector (Γ.angle a)) = r ∧
        lateralCoord (Γ.angle a) (r • radialVector (Γ.angle a)) = 0 := by
      simp only [axialCoord_apply, lateralCoord_apply, radialVector, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨by linear_combination r * Real.sin_sq_add_cos_sq (Γ.angle a), by ring⟩
    refine .inl (mem_iUnion.2 ⟨_, _, ⟨by simpa [radialVector] using hη, by simp [radialVector],
      ?_, .inr ⟨a, rfl, by rw [hL, abs_zero]; exact hc, by rw [hA]; exact hr0⟩⟩, rfl⟩)
    have h := norm_sq_eq_coord (Γ.angle a) (r • radialVector (Γ.angle a))
    rw [hA, hL, show (r • radialVector (Γ.angle a)) 2 = 0 by simp [radialVector]] at h
    nlinarith [norm_nonneg (r • radialVector (Γ.angle a))]
  · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 hx
    exact .inr (mem_iUnion.2 ⟨e, _, ⟨by simpa using hη, by simp,
      by simpa using (abs_le.2 ht).trans one_le_two, by
        simpa using div_nonneg hc Γ.width_pos.le⟩, rfl⟩)

variable [T2Space M] (K) (C : SkeinColours V R)

/-- A graph model has probes if for all charts for probes on it some shape among their high points
tells apart as many graphs among their low points as there are states. -/
theorem hasColourProbes_of_probeCharts
    (hprobes : ∀ (A : Set Γ.regionOpens)
        (P : ProbeCharts (o.restrict Γ.regionOpens) Γ.endPoint A),
      ∃ (n : ℕ) (Y : ClosedEmbeddedRibbonGraph (Fin n) (fun _ _ => PUnit.{1}) I Γ.regionOpens)
        (hY : Disjoint Y.1.image A) (c : ℕ), ∀ N,
        ∃ (b : Fin (graphStateCount R C.proj C.colours P.ends N) →
            ClosedEmbeddedRibbonGraph V (CouponColour V) I Γ.regionOpens)
          (hb : ∀ t, (b t).1.image ⊆ A),
        ∀ s, ∃ (m : ℕ)
          (l : Fin m → ClosedEmbeddedRibbonGraph V (CouponColour V) I Γ.regionOpens)
          (hl : ∀ i, Y.IsColouring C.lvl (c * (N + 1)) (l i)) (a : Fin m → K), ∀ t,
            ∑ i, a i • classOver (o.restrict Γ.regionOpens) R K
                ((l i).union (b t) ((hl i).image_eq ▸ hY.mono_right (hb t))) =
              if s = t then classOver (o.restrict Γ.regionOpens) R K
                (ClosedEmbeddedRibbonGraph.empty V (CouponColour V) I Γ.regionOpens) else 0) :
    Γ.HasColourProbes K C := by
  obtain ⟨c, η, hc, hη, hη', ⟨P⟩⟩ := Γ.exists_probeCharts
  obtain ⟨n, Y, hY, c', hp⟩ := hprobes _ P
  have hYA : Disjoint (pieceGraph Y).1.image (Γ.lowFlatSet c η) := by
    simp only [pieceGraph, ClosedEmbeddedRibbonGraph.map, EmbeddedRibbonGraph.image_map]
    rw [disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hA
    exact hY.notMem_of_mem_left hx hA
  refine ⟨P.ends, P.ends_spec, n, Y,
    hYA.mono_right (Γ.spine_subset_lowFlatSet hc.pos.le hη.le),
    hasShapeProbes_of_squeeze _ C.lvl Y hY (fun W hW hsW => ?_) ⟨c', hp⟩⟩
  obtain ⟨k, hk, hinj, himm, hk0, hkA⟩ := exists_squeeze_low hc hη hη'
    (EmbeddedRibbonGraph.isCompact_image (pieceGraph Y).1) hYA hW hsW
  refine ⟨k, hk, hinj, himm, hk0, fun x hx => ⟨fun s hs => (hkA x hx).1 s ?_, (hkA x hx).2⟩⟩
  simp only [pieceGraph, ClosedEmbeddedRibbonGraph.map, EmbeddedRibbonGraph.image_map]
  exact mem_image_of_mem _ hs

end GraphModel

end Canon.Skein

end
