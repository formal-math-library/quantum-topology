import Canon.Other.Proofs.Lemmas.Manifold.CylinderTwist
import Canon.Other.Proofs.Lemmas.Manifold.RangeDiffeomorph
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.SplitData
import Canon.Other.Proofs.Manifold.Surface.BoundingPair

/-!
# The twists along a pair of discs of a split state

Two disjoint copies of space in a split triple, each meeting the state in a solid cylinder round
which a band of the surface runs and the graph only in the axis, give a diffeomorphism of the state
that is on the surface a power of the twist along the first band times the inverse power of the
twist along the second.

## Main definitions

* `Canon.ColouredTriple.IsTwistDisc`

## Main results

* `Canon.ColouredTriple.IsSplitState.exists_pairTwist`
* `Canon.IsBoundingPair.map_pow_apply`
-/

noncomputable section

open Set Function Real
open scoped Manifold ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

section BoundingPair

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {P : Set M} {k : ℕ} {a b : ℝ × ℝ → M}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M] in
/-- Twists along disjoint bands commute. -/
lemma Band.twist_comm_of_disjoint (ha : IsAnnularBand I a) (hb : IsAnnularBand I b)
    (hd : Disjoint (range a) (range b)) (m n : ℤ) (x : M) :
    Band.twist a m (Band.twist b n x) = Band.twist b n (Band.twist a m x) := by
  have hmem : ∀ {c : ℝ × ℝ → M}, IsAnnularBand I c → ∀ (l : ℤ), ∀ y ∈ range c,
      Band.twist c l y ∈ range c := fun {c} hc l y hy ↦ by
    obtain ⟨q, rfl⟩ := hy
    exact ⟨_, (Band.twist_apply hc l q).symm⟩
  by_cases hx : x ∈ range a
  · rw [Band.twist_of_notMem (disjoint_left.1 hd hx) n,
      Band.twist_of_notMem (disjoint_left.1 hd (hmem ha m x hx)) n]
  by_cases hx' : x ∈ range b
  · rw [Band.twist_of_notMem hx m, Band.twist_of_notMem (disjoint_right.1 hd (hmem hb n x hx')) m]
  · rw [Band.twist_of_notMem hx' n, Band.twist_of_notMem hx m, Band.twist_of_notMem hx' n]

/-- A power of the bounding pair map is that power of the first twist times the inverse power of
the second. -/
theorem IsBoundingPair.map_pow_apply (hab : IsBoundingPair o P k a b) (n : ℕ) (x : M) :
    ((hab.map ^ n).1 : M ≃ₜ M) x =
      Band.twist a n (Band.twist b (-n) x) := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero, Nat.cast_zero, neg_zero, Band.twist_zero hab.isBand_right,
      Band.twist_zero hab.isBand_left]
    rfl
  | succ n ih =>
    rw [pow_succ]
    show ((hab.map ^ n).1 : M ≃ₜ M)
      (Band.twist a 1 (Band.twist b (-1) x)) = _
    rw [ih, ← Band.twist_comm_of_disjoint hab.isBand_left hab.isBand_right hab.disjoint 1,
      ← Band.twist_add hab.isBand_left, ← Band.twist_add hab.isBand_right]
    congr 2 <;> push_cast <;> ring

end BoundingPair

variable {r : ℕ} [r.AtLeastTwo]

namespace ColouredTriple

variable (X : ColouredTriple r) {S : DecoratedSurface r} (f : X.manifold.carrier → ℝ)
  (e : S.surface.carrier → X.manifold.carrier)

/-- The copy `φ` of space meets the sublevel of `f` in the solid cylinder of radius `ρ`, round
which the band `a` of the level runs, and the graph only in the axis. -/
structure IsTwistDisc (a : ℝ × ℝ → S.surface.carrier) (φ : E3 → X.manifold.carrier) (ρ : ℝ) :
    Prop where
  isBand : IsAnnularBand (𝓡 2) a
  isLocalDiffeomorphAt : ∀ p, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ p
  injective : Injective φ
  isOrientationPreserving :
    IsOrientationPreserving (standardOrientation 3) X.manifold.orientation φ
  radius_mem : ρ ∈ Ioo (0 : ℝ) 1
  nonpos_iff : ∀ p ∈ twistCylinder, f (φ p) ≤ 0 ↔ p 0 ^ 2 + p 1 ^ 2 ≤ ρ ^ 2
  radius_eq : ∀ p ∈ twistCylinder, φ p ∈ range e → p 0 ^ 2 + p 1 ^ 2 = ρ ^ 2
  band_eq : ∀ x, ∀ s ∈ Icc (-(1 / 2) : ℝ) (1 / 2),
    e (a (x, s)) = φ !₂[ρ * cos (2 * π * x), ρ * sin (2 * π * x), 2 * s]
  eq_zero_of_mem_image : ∀ p ∈ twistCylinder, φ p ∈ X.graph.image → p 0 = 0 ∧ p 1 = 0

variable {X f e} {a b : ℝ × ℝ → S.surface.carrier} {φa φb : E3 → X.manifold.carrier} {ρa ρb : ℝ}

namespace IsTwistDisc

theorem continuous (h : X.IsTwistDisc f e a φa ρa) : Continuous φa :=
  continuous_iff_continuousAt.2 fun p ↦ (h.isLocalDiffeomorphAt p).contMDiffAt.continuousAt

/-- The twist of a twist disc keeps the sublevel. -/
theorem nonpos_cylinderTwist_iff (h : X.IsTwistDisc f e a φa ρa) (n : ℤ)
    (x : X.manifold.carrier) : f (cylinderTwist φa n x) ≤ 0 ↔ f x ≤ 0 :=
  cylinderTwist_mem_iff h.injective n (W := {x | f x ≤ 0}) h.nonpos_iff x

/-- The sublevel misses the wall of a twist disc. -/
theorem notMem_twistWall (h : X.IsTwistDisc f e a φa ρa) {x : X.manifold.carrier}
    (hx : f x ≤ 0) : x ∉ φa '' twistWall :=
  disjoint_left.1 (disjoint_twistWall_image h.radius_mem (W := {x | f x ≤ 0}) h.nonpos_iff) hx

/-- The graph misses the wall of a twist disc. -/
theorem disjoint_image_twistWall (h : X.IsTwistDisc f e a φa ρa) :
    Disjoint X.graph.image (φa '' twistWall) := by
  refine disjoint_right.2 ?_
  rintro _ ⟨p, hp, rfl⟩ hmem
  obtain ⟨h0, h1⟩ := h.eq_zero_of_mem_image p ⟨hp.1.le, hp.2⟩ hmem
  simpa [h0, h1] using hp.1

/-- The twist of a twist disc fixes the graph. -/
theorem cylinderTwist_of_mem_image (h : X.IsTwistDisc f e a φa ρa) (n : ℤ)
    {x : X.manifold.carrier} (hx : x ∈ X.graph.image) : cylinderTwist φa n x = x := by
  by_cases hc : x ∈ φa '' twistCylinder
  · obtain ⟨p, hp, rfl⟩ := hc
    obtain ⟨h0, h1⟩ := h.eq_zero_of_mem_image p hp hx
    rw [cylinderTwist_apply h.injective, fullTwist_of_axis n h0 h1]
  · exact cylinderTwist_of_notMem h.injective n hc

end IsTwistDisc

/-- Two twists of discs keep the sublevel, where they are local diffeomorphisms that preserve
orientation. -/
theorem pairTwist_spec (ha : X.IsTwistDisc f e a φa ρa) (hb : X.IsTwistDisc f e b φb ρb)
    (m n : ℤ) {x : X.manifold.carrier} (hx : f x ≤ 0) :
    f (cylinderTwist φa m (cylinderTwist φb n x)) ≤ 0 ∧
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (cylinderTwist φa m ∘ cylinderTwist φb n) x ∧
      PreservesOrientationAt X.manifold.orientation X.manifold.orientation
        (cylinderTwist φa m ∘ cylinderTwist φb n) x := by
  have hy : f (cylinderTwist φb n x) ≤ 0 := (hb.nonpos_cylinderTwist_iff n x).2 hx
  have hlb := isLocalDiffeomorphAt_cylinderTwist hb.isLocalDiffeomorphAt hb.injective n
    (hb.notMem_twistWall hx)
  have hla := isLocalDiffeomorphAt_cylinderTwist ha.isLocalDiffeomorphAt ha.injective m
    (ha.notMem_twistWall hy)
  exact ⟨(ha.nonpos_cylinderTwist_iff m _).2 hy,
    hlb.comp (K := 𝓡 3) (P := X.manifold.carrier) hla,
    (preservesOrientationAt_cylinderTwist ha.isLocalDiffeomorphAt ha.injective
      ha.isOrientationPreserving m (ha.notMem_twistWall hy)).comp
      (preservesOrientationAt_cylinderTwist hb.isLocalDiffeomorphAt hb.injective
        hb.isOrientationPreserving n (hb.notMem_twistWall hx))
      (hla.mdifferentiableAt (by simp)) (hlb.mdifferentiableAt (by simp))⟩

/-- The twists along a pair of discs read in the state: a diffeomorphism that restricts on the
surface to the twists along the two bands, is the identity off the two cylinders, fixes the graph
pointwise and carries it to a graph. -/
theorem IsSplitState.exists_pairTwist {c : X.LevelClass S e}
    {W : DecoratedCobordism (DecoratedSurface.empty r) S} {j : W.Carrier → X.manifold.carrier}
    (hW : X.IsSplitState S f e c W j) (hs : X.IsSplit S f e)
    (ha : X.IsTwistDisc f e a φa ρa) (hb : X.IsTwistDisc f e b φb ρb) (m n : ℤ) :
    ∃ Φ : W.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ W.Carrier,
      IsOrientationPreserving W.bordism.orientation W.bordism.orientation Φ ∧
      (∀ p, j (Φ p) = cylinderTwist φa m (cylinderTwist φb n (j p))) ∧
      (∀ y, Φ (W.bordism.outFace y) = W.bordism.outFace (Band.twist a m (Band.twist b n y))) ∧
      (∀ p, j p ∉ φa '' twistCylinder ∪ φb '' twistCylinder → Φ p = p) ∧
      (∀ p ∈ W.graph.image, Φ p = p) ∧
      ∃ G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
          (collarModel 2) W.Carrier,
        G.numEnds = W.graph.numEnds ∧ G.image = W.graph.image ∧
          EmbeddedRibbonGraph.IsCarriedBy Φ W.graph G := by
  set t : X.manifold.carrier → X.manifold.carrier := cylinderTwist φa m ∘ cylinderTwist φb n
  have hle : ∀ p, f (j p) ≤ 0 := fun p ↦ hW.range_eq.subset ⟨p, rfl⟩
  have hjb : ∀ p, Bijective (mfderiv (collarModel 2) (𝓡 3) j p) := fun p ↦
    (hW.isOrientationPreserving p).bijective
  have ht : ∀ p, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ t (j p) := fun p ↦
    (pairTwist_spec ha hb m n (hle p)).2.1
  have hinj : Injective t :=
    (bijective_cylinderTwist ha.injective m).injective.comp
      (bijective_cylinderTwist hb.injective n).injective
  have hrange : range (t ∘ j) = range j := by
    rw [range_comp, hW.range_eq]
    refine Subset.antisymm (image_subset_iff.2 fun x hx ↦ (pairTwist_spec ha hb m n hx).1) ?_
    intro y hy
    obtain ⟨z, rfl⟩ := (bijective_cylinderTwist ha.injective m).surjective y
    obtain ⟨x, rfl⟩ := (bijective_cylinderTwist hb.injective n).surjective z
    exact ⟨x, (hb.nonpos_cylinderTwist_iff n x).1 ((ha.nonpos_cylinderTwist_iff m _).1 hy), rfl⟩
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_of_range_eq_of_bijective_mfderiv (I := collarModel 2)
    (I' := collarModel 2) (j := t ∘ j) (k := j)
    (fun p ↦ (ht p).contMDiffAt.comp p (hW.contMDiff p)) (hinj.comp hW.injective)
    (fun p ↦ by
      rw [mfderiv_comp p ((ht p).mdifferentiableAt (by simp))
        (hW.contMDiff.mdifferentiable (by simp) p)]
      exact (bijective_differential (ht p) (by simp)).comp (hjb p))
    hW.contMDiff hW.injective hjb hrange
  have hfix : ∀ p ∈ W.graph.image, Φ p = p := fun p hp ↦ by
    have hx : j p ∈ X.graph.image := (hW.image_graph.subset ⟨p, hp, rfl⟩).1
    refine hW.injective ((hΦ p).trans ?_)
    show cylinderTwist φa m (cylinderTwist φb n (j p)) = j p
    rw [hb.cylinderTwist_of_mem_image n hx, ha.cylinderTwist_of_mem_image m hx]
  refine ⟨Φ, fun p ↦ ?_, hΦ, fun y ↦ hW.injective ?_, fun p hp ↦ hW.injective ?_, hfix,
    W.graph.map Φ.contMDiff Φ.injective
      (fun p ↦ (Φ.mfderivToContinuousLinearEquiv (by simp) p).injective), rfl, ?_, ?_⟩
  · refine PreservesOrientationAt.of_comp_left (g := j) (hW.isOrientationPreserving _) ?_
      (hW.contMDiff.mdifferentiable (by simp) _) (Φ.mdifferentiable (by simp) p)
    rw [show j ∘ Φ = t ∘ j from funext hΦ]
    exact ((pairTwist_spec ha hb m n (hle p)).2.2).comp (hW.isOrientationPreserving p)
      ((ht p).mdifferentiableAt (by simp)) (hW.contMDiff.mdifferentiable (by simp) p)
  · rw [hΦ]
    show cylinderTwist φa m (cylinderTwist φb n (j (W.bordism.outFace y))) = _
    rw [hW.apply_outFace, hW.apply_outFace,
      cylinderTwist_band hb.injective hb.isBand hs.injective_param hb.radius_mem hb.band_eq
        hb.radius_eq,
      cylinderTwist_band ha.injective ha.isBand hs.injective_param ha.radius_mem ha.band_eq
        ha.radius_eq]
  · rw [hΦ]
    show cylinderTwist φa m (cylinderTwist φb n (j p)) = j p
    rw [cylinderTwist_of_notMem hb.injective n fun h ↦ hp (.inr h),
      cylinderTwist_of_notMem ha.injective m fun h ↦ hp (.inl h)]
  · exact (W.graph.image_map (hf := Φ.contMDiff) (hinj := Φ.injective)
      (himm := fun p ↦ (Φ.mfderivToContinuousLinearEquiv (by simp) p).injective)).trans
      ((image_congr hfix).trans (image_id' _))
  · exact EmbeddedRibbonGraph.IsCarriedBy.of_tangentMap_eq (Equiv.refl _) (Equiv.refl _)
      (Equiv.refl _) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun _ _ _ ↦ rfl) fun _ _ _ ↦ rfl

end ColouredTriple

end Canon

end
