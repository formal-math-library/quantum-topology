/-
Coordinates of the compact manifold near its boundary tori, lifted to hyperbolic space.
-/
import Canon.ThreeDIndex.Invariance.Proofs.CoreUniqueness.Manifold
import Canon.Bridge.Proofs.Hyperbolic.Truncation
import Canon.Lemmas.Hyperbolic.CuspRegion

/-!
# The cusps of a compact manifold with hyperbolic interior

Near each boundary torus of a compact manifold whose interior carries an oriented complete
structure of finite volume there are coordinates in a torus times an interval, and over the
interior a point with given plane coordinates has a lift to hyperbolic space that moves by the
translations of the cusp under the shifts of the lattice and tends to the centre of the cusp at
the boundary.

## Main definitions

* `SpineCalculus.CuspCover`: these coordinates and lifts.

## Main results

* `SpineCalculus.nonempty_cuspCover`: they exist.
-/

noncomputable section

open Set Function Topology
open scoped MatrixGroups Manifold

namespace SpineCalculus

open Canon.UpperHalfSpace3 (Gaussian.torusExp)
open Canon.IsHoroballTruncationBy (openCore)
open Hyperbolic

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- Coordinates at the boundary tori with lifts to hyperbolic space: a band about each torus with
coordinates in the torus times an interval, the torus at the top, and for given plane coordinates
of an interior point of a band a lift, which moves with the lattice by translations of the cusp and
rises in the coordinate of the cusp above every height at the top. -/
structure CuspCover (S : CompleteStructure ↥((𝓡∂ 3).interior M)) {k : ℕ}
    (g : Fin k → SL(2, ℂ)) where
  /-- The lattice coordinates of the planes. -/
  vec : Fin k → (ℝ × ℝ) ≃L[ℝ] ℂ
  /-- The lower ends of the intervals. -/
  low : Fin k → ℝ
  /-- The upper ends, at the boundary. -/
  top : Fin k → ℝ
  /-- The boundary tori. -/
  torus : Fin k → Circle × Circle → M
  /-- The bands about the tori. -/
  band : Fin k → Set M
  /-- The coordinates on the bands. -/
  coord : ∀ i, C(band i, (Circle × Circle) × ℝ)
  /-- The lift with given plane coordinates and height. -/
  lift : Fin k → (ℝ × ℝ) × ℝ → UpperHalfSpace
  isEmbedding_torus : ∀ i, IsEmbedding (torus i)
  disjoint_torus : Pairwise (Function.onFun Disjoint fun i => range (torus i))
  iUnion_torus : ⋃ i, range (torus i) = (𝓡∂ 3).boundary M
  isOpen_band : ∀ i, IsOpen (band i)
  disjoint_band : Pairwise (Function.onFun Disjoint band)
  range_torus_subset : ∀ i, range (torus i) ⊆ band i
  coord_mem : ∀ i (y : band i), low i < (coord i y).2 ∧ (coord i y).2 ≤ top i
  torus_coord : ∀ i (y : band i), (coord i y).2 = top i → (y : M) = torus i (coord i y).1
  coord_lt : ∀ i (y : band i), (y : M) ∈ (𝓡∂ 3).interior M → (coord i y).2 < top i
  continuousOn_lift : ∀ i, ContinuousOn (lift i) {x | low i < x.2 ∧ x.2 < top i}
  proj_lift : ∀ i (y : band i) (v : ℝ × ℝ), (coord i y).2 < top i →
    Gaussian.torusExp v = (coord i y).1 → (S.proj (lift i (v, (coord i y).2)) : M) = y
  lift_add : ∀ i (n₁ n₂ : ℤ), ∃ γ : S.Γ,
    (∀ x, γ • (g i • x) = g i • UpperHalfSpace.shift (vec i ((n₁ : ℝ), (n₂ : ℝ))) x) ∧
      ∀ v t, low i < t → t < top i →
        lift i (v + ((n₁ : ℝ), (n₂ : ℝ)), t) = γ • lift i (v, t)
  eventually_high : ∀ i (R : ℝ), ∃ δ < top i, ∀ v t, low i < t → δ < t → t < top i →
    R < ((g i)⁻¹ • lift i (v, t)).t

/-- Coordinates at the boundary tori exist, in all coordinates of the cusps. -/
theorem nonempty_cuspCover [T2Space M] [CompactSpace M] {r : ℕ}
    (Tb : Manifold3.BoundaryTori M r) (S : CompleteStructure ↥((𝓡∂ 3).interior M)) {k : ℕ}
    {m l : Fin k → S.Γ} {g : Fin k → SL(2, ℂ)} {α β : Fin k → ℂ}
    (hc : S.IsCuspCoordinates m l g α β) : Nonempty (CuspCover S g) := by
  classical
  obtain ⟨M₀, e, H, -, -, -⟩ := hc.exists_isHoroballTruncationBy (fun _ => 3) fun _ => by norm_num
  obtain ⟨η, E, hE⟩ := H.exists_cuspEnds
  obtain ⟨Φ, σ, G, -, htor, hproj, -, hequiv, hGh⟩ :=
    exists_coreHomeomorph Tb S H hE (c := fun i => (η i + 3) / 2)
      (fun i => by linarith [hE.eta_lt i]) (fun i => by linarith [hE.eta_lt i])
  have hinj := hE.isOpenEmbedding.injective
  have hemb : ∀ i, IsEmbedding fun x : {x : Canon.Torus × ℝ // η i < x.2} => E i x.1 := fun i =>
    (hE.isOpenEmbedding.comp (IsOpenEmbedding.sigmaMk (i := i))).isEmbedding
  -- the bands in the truncation
  let B : Fin k → Set M₀ := fun i => Subtype.val ⁻¹' (E i '' {p | η i < p.2})
  have hB : ∀ i, IsOpen (B i) := fun i => by
    refine IsOpen.preimage continuous_subtype_val ?_
    have : E i '' {p | η i < p.2} =
        (fun x : Canon.EndDomain Canon.Torus η => E x.1 x.2.1) '' range (Sigma.mk i) := by
      ext q
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨⟨i, p, hp⟩, ⟨_, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
        exact ⟨p.1, p.2, rfl⟩
    rw [this]
    exact hE.isOpenEmbedding.isOpenMap _ isOpenMap_sigmaMk.isOpen_range
  let band : Fin k → Set M := fun i => Φ '' B i
  have hex : ∀ i (y : band i), ∃ x : {x : Canon.Torus × ℝ // η i < x.2},
      E i x.1 = (Φ.symm y).1 := fun i y => by
    obtain ⟨x, ⟨p, hp, hpx⟩, hy⟩ := y.2
    exact ⟨⟨p, hp⟩, by rw [← hy, Φ.symm_apply_apply]; exact hpx⟩
  choose co hco using hex
  have hcoc : ∀ i, Continuous fun y : band i => (co i y).1 := fun i =>
    continuous_subtype_val.comp ((hemb i).continuous_iff.2
      (by simpa only [Function.comp_def, hco] using
        continuous_subtype_val.comp (Φ.symm.continuous.comp continuous_subtype_val)))
  have hle : ∀ i (y : band i), (co i y).1.2 ≤ 3 := fun i y => not_lt.1 fun hlt => by
    have := (Φ.symm y).2
    exact hE.range_eq.le (mem_range_self (Φ.symm y)) (mem_iUnion.2 ⟨i, _, hlt, hco i y⟩)
  have htop : ∀ i (y : band i), (co i y).1.2 = 3 → (y : M) = Φ (e i (co i y).1.1) :=
      fun i y h3 => by
    rw [← Φ.apply_symm_apply (y : M)]
    refine congrArg Φ (Subtype.ext ?_)
    rw [← hco i y, hE.apply_torus]
    exact congrArg (E i) (Prod.ext rfl h3)
  have hbd : ∀ i z, Φ (e i z) ∈ (𝓡∂ 3).boundary M := fun i z => by
    obtain ⟨l, rfl⟩ := σ.surjective i
    rw [← Tb.iUnion_range]
    exact mem_iUnion.2 ⟨l, htor l z⟩
  let pt : Fin k → (ℝ × ℝ) × ℝ → UpperHalfSpace := fun i x =>
    if ht : 0 < x.2 then g i • UpperHalfSpace.mk (H.coordinates i x.1) x.2 ht else
        UpperHalfSpace.mk 0 1 one_pos
  have hptE : ∀ i (v : ℝ × ℝ) t, η i < t → S.otherHomeomorph (S.proj (pt i (v, t))) =
      E i (Gaussian.torusExp v, t) := fun i v t ht => by
    have h0 : 0 < t := (hE.eta_pos i).trans ht
    rw [show pt i (v, t) = _ from dif_pos h0, CompleteStructure.otherHomeomorph_proj,
      UpperHalfSpace.toOther_smul]
    exact (hE.apply_eq i v.1 v.2 _ ht (H.coordinates_apply i v)).symm
  have hcore : ∀ i (v : ℝ × ℝ) t, η i < t → t < 3 →
      S.otherHomeomorph (S.proj (pt i (v, t))) ∈ openCore (fun _ => (3 : ℝ)) E :=
        fun i v t ht ht' => by
    rw [hptE i v t ht]
    exact (Canon.IsHoroballTruncationBy.cuspEnd_mem_openCore_iff hE
      (p := (Gaussian.torusExp v, t)) ht).2 ht'
  let lift : Fin k → (ℝ × ℝ) × ℝ → UpperHalfSpace := fun i x =>
    if ht : η i < x.2 ∧ x.2 < 3 then G ⟨pt i x, hcore i x.1 x.2 ht.1 ht.2⟩ else UpperHalfSpace.mk 0
        1 one_pos
  refine ⟨{
    vec := H.coordinates
    low := η
    top := fun _ => 3
    torus := fun i z => Φ (e i z)
    band := band
    coord := fun i => ⟨fun y => (co i y).1, hcoc i⟩
    lift := lift
    isEmbedding_torus := fun i =>
      Φ.isEmbedding.comp (H.isEmbedding_torus.comp IsEmbedding.sigmaMk)
    disjoint_torus := fun i i' hii' => Set.disjoint_left.2 fun _ ⟨z, hz⟩ ⟨w, hw⟩ => hii' <|
      congrArg Sigma.fst (H.isEmbedding_torus.injective (a₁ := ⟨i, z⟩) (a₂ := ⟨i', w⟩)
        (Φ.injective (hz.trans hw.symm)))
    iUnion_torus := ?_
    isOpen_band := fun i => Φ.isOpenMap _ (hB i)
    disjoint_band := fun i i' hii' => Set.disjoint_left.2 fun _ ⟨x, ⟨p, hp, hx⟩, hy⟩
        ⟨x', ⟨p', hp', hx'⟩, hy'⟩ => hii' <| congrArg Sigma.fst (hinj (a₁ := ⟨i, p, hp⟩)
          (a₂ := ⟨i', p', hp'⟩) (hx.trans ((congrArg Subtype.val
            (Φ.injective (hy.trans hy'.symm))).trans hx'.symm)))
    range_torus_subset := fun i => range_subset_iff.2 fun z =>
      ⟨e i z, ⟨(z, 3), hE.eta_lt i, (hE.apply_torus i z).symm⟩, rfl⟩
    coord_mem := fun i y => ⟨(co i y).2, hle i y⟩
    torus_coord := htop
    coord_lt := fun i y hy => (hle i y).lt_of_ne fun h3 => ?_
    continuousOn_lift := fun i => ?_
    proj_lift := fun i y v ht hv => ?_
    lift_add := fun i n₁ n₂ => ?_
    eventually_high := fun i R => ?_ }⟩
  · refine Subset.antisymm (iUnion_subset fun i => range_subset_iff.2 (hbd i)) fun y hy => ?_
    obtain ⟨x, rfl⟩ := Φ.surjective y
    by_cases hx : x.1 ∈ openCore (fun _ => (3 : ℝ)) E
    · obtain ⟨q, hq : S.otherHomeomorph (S.proj q) = x.1⟩ :=
        (S.otherHomeomorph.surjective.comp S.proj_surj) x.1
      have := (S.proj (G ⟨q, by exact hq.symm ▸ hx⟩)).2
      rw [← hproj ⟨q, hq.symm ▸ hx⟩ x hq.symm] at this
      exact absurd hy (by rw [← ModelWithCorners.compl_interior]; exact fun h => h this)
    · have hx' : x.1 ∈ range (Subtype.val : M₀ → _) := ⟨x, rfl⟩
      rw [hE.range_eq] at hx'
      obtain ⟨i, p, hp, hpx⟩ : ∃ i p, 3 ≤ p.2 ∧ E i p = x.1 := by
        simpa [openCore] using hx
      have hp3 : p.2 = 3 :=
        le_antisymm (not_lt.1 fun hlt => hx' (mem_iUnion.2 ⟨i, p, hlt, hpx⟩)) hp
      refine mem_iUnion.2 ⟨i, p.1, congrArg Φ (Subtype.ext ?_)⟩
      rw [hE.apply_torus, ← hpx]
      exact congrArg (E i) (Prod.ext rfl hp3.symm)
  · have := htop i y h3
    rw [this] at hy
    have hb := hbd i (co i y).1.1
    rw [← ModelWithCorners.compl_interior] at hb
    exact hb hy
  · rw [continuousOn_iff_continuous_domRestrict]
    have hpt : Continuous fun x : {x : (ℝ × ℝ) × ℝ | η i < x.2 ∧ x.2 < 3} => pt i x := by
      have : (fun x : {x : (ℝ × ℝ) × ℝ | η i < x.2 ∧ x.2 < 3} => pt i x) =
          fun x => g i • UpperHalfSpace.mk (H.coordinates i x.1.1) x.1.2
            ((hE.eta_pos i).trans x.2.1) := funext fun x => dif_pos _
      rw [this]
      exact (continuous_const_smul (g i)).comp (Continuous.subtype_mk (by fun_prop) _)
    refine (G.continuous.comp (hpt.subtype_mk fun x => hcore i x.1.1 x.1.2 x.2.1 x.2.2)).congr
      fun x => ?_
    show G ⟨pt i x.1, _⟩ = lift i x.1
    rw [show lift i x.1 = _ from dif_pos (show η i < x.1.2 ∧ x.1.2 < 3 from x.2)]
  · have ht' : η i < (co i y).1.2 ∧ (co i y).1.2 < 3 := ⟨(co i y).2, ht⟩
    show ((S.proj (lift i (v, (co i y).1.2)) : ↥((𝓡∂ 3).interior M)) : M) = y
    rw [show lift i (v, (co i y).1.2) = _ from dif_pos ht']
    refine ((hproj _ (Φ.symm y) ?_).symm).trans (Φ.apply_symm_apply _)
    rw [← hco i y]
    refine Eq.trans ?_ (hptE i v _ ht'.1).symm
    exact congrArg (E i) (Prod.ext hv.symm rfl)
  · obtain ⟨γ, hγ⟩ := (otherGroupEquiv S.Γ).surjective (H.translation i n₁ n₂)
    have hact : ∀ x, γ • (g i • x) =
        g i • UpperHalfSpace.shift (H.coordinates i ((n₁ : ℝ), (n₂ : ℝ))) x := fun x => by
      refine UpperHalfSpace.toOther.injective ?_
      rw [show γ • (g i • x) = γ.1 (g i • x) from rfl, ← otherGroupEquiv_smul, hγ,
        H.translation_smul, UpperHalfSpace.toOther_smul, inv_smul_smul,
        UpperHalfSpace.toOther_smul, UpperHalfSpace.toOther_shift, H.coordinates_apply]
      push_cast
      rfl
    refine ⟨γ, hact, fun v t ht ht' => ?_⟩
    rw [show lift i (v + _, t) = _ from dif_pos ⟨ht, ht'⟩,
      show lift i (v, t) = _ from dif_pos ⟨ht, ht'⟩]
    refine hequiv γ.1 γ.2 _ _ ?_
    have h0 : 0 < t := (hE.eta_pos i).trans ht
    show pt i (v + _, t) = γ • pt i (v, t)
    rw [show pt i (v + _, t) = _ from dif_pos h0, show pt i (v, t) = _ from dif_pos h0, hact]
    refine congrArg (g i • ·) (UpperHalfSpace.ext ?_ rfl)
    show _ = H.coordinates i v + _
    rw [← map_add]
    rfl
  · obtain ⟨δ, hδ, hR⟩ := (hGh i).2 R
    refine ⟨δ, hδ, fun v t hlo hδt ht => ?_⟩
    rw [show lift i (v, t) = _ from dif_pos ⟨hlo, ht⟩]
    refine hR _ ?_
    show δ < ((g i)⁻¹ • pt i (v, t)).t
    rw [show pt i (v, t) = _ from dif_pos ((hE.eta_pos i).trans hlo), inv_smul_smul]
    exact hδt

end SpineCalculus

end
