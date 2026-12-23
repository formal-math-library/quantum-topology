import Canon.Bridge.Proofs.StateSum.FourManifold.Existence.Smooth.Step
import Canon.Topology.ThreeManifold.Moise.Proofs.Boundary.Domain.Chart
import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Smooth complexes cut along a domain, growing along an exhaustion

A smooth complex cut along a domain and along the closure of its complement is extended over a
chart adapted to the domain without losing this property, and over a compact set off the chart
the change is piecewise affine both ways. So along an exhaustion by compact sets there is a
sequence of such complexes, each covering the next compact set, whose changes are piecewise
affine over the compact sets reached earlier.

## Main definitions

* `Canon.CutComplex`: a finite smooth complex cut along a set and the closure of its complement.
* `Canon.CutComplex.IsPLChangeOn`

## Main results

* `Canon.IsHalfSpaceDomain.exists_stages`
-/

open Set Filter Geometry Metric Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]

/-- A finite smooth complex in a coordinate space, cut along a set and along the closure of its
complement. -/
structure CutComplex (D : Set X) where
  /-- The dimension of the coordinate space. -/
  dim : ℕ
  /-- The complex. -/
  complex : SimplicialComplex ℝ (Fin dim → ℝ)
  /-- Its map into the manifold. -/
  map : (Fin dim → ℝ) → X
  /-- The map is that of a smooth complex. -/
  isSmooth : IsSmoothComplex complex map
  /-- The preimage of the set is made of faces. -/
  cut : IsCutAlong complex map D
  /-- The preimage of the closure of the complement is made of faces. -/
  cut_compl : IsCutAlong complex map (closure Dᶜ)

namespace CutComplex

variable {D : Set X}

/-- The image of the complex. -/
def image (S : CutComplex D) : Set X := S.map '' S.complex.space

/-- Over the set the changes between the two complexes are piecewise affine both ways. -/
def IsPLChangeOn (S T : CutComplex D) (Z : Set X) : Prop :=
  IsPiecewiseAffineOn (invFunOn T.map T.complex.space ∘ S.map)
      (S.complex.space ∩ S.map ⁻¹' Z) ∧
    IsPiecewiseAffineOn (invFunOn S.map S.complex.space ∘ T.map)
      (T.complex.space ∩ T.map ⁻¹' Z)

/-- The change from a complex to itself is piecewise affine. -/
theorem isPLChangeOn_refl (S : CutComplex D) (Z : Set X) : S.IsPLChangeOn S Z := by
  have h : IsPiecewiseAffineOn (invFunOn S.map S.complex.space ∘ S.map)
      (S.complex.space ∩ S.map ⁻¹' Z) :=
    (isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ _) _).congr fun x hx =>
      S.isSmooth.injOn.leftInvOn_invFunOn hx.1
  exact ⟨h, h⟩

/-- Changes which are piecewise affine compose. -/
theorem IsPLChangeOn.trans {S T U : CutComplex D} {Z : Set X} (hST : S.IsPLChangeOn T Z)
    (hTU : T.IsPLChangeOn U Z) (hZ : Z ⊆ T.image) : S.IsPLChangeOn U Z := by
  refine ⟨(hTU.1.comp hST.1 fun x hx => ?_).congr fun x hx => ?_,
    (hST.2.comp hTU.2 fun x hx => ?_).congr fun x hx => ?_⟩
  all_goals obtain ⟨y, hy, hyx⟩ := hZ hx.2
  all_goals simp only [comp_apply, ← hyx, T.isSmooth.injOn.leftInvOn_invFunOn hy]
  all_goals exact ⟨hy, show T.map y ∈ Z from hyx.symm ▸ hx.2⟩

/-- The complex with no face. -/
noncomputable def empty [Nonempty X] (D : Set X) : CutComplex D where
  dim := 0
  complex := ⊥
  map := fun _ => Classical.arbitrary X
  isSmooth := ⟨by simp [SimplicialComplex.faces_bot], by simp [SimplicialComplex.space_bot],
    fun s hs => by simp [SimplicialComplex.faces_bot] at hs⟩
  cut := fun x hx => by simp [SimplicialComplex.space_bot] at hx
  cut_compl := fun x hx => by simp [SimplicialComplex.space_bot] at hx

end CutComplex

variable [T2Space X] [IsManifold (𝓡 3) ∞ X] {D : Set X}

/-- A cut complex is extended over the cube of an adapted chart; over a compact set covered before
and off the chart the change is piecewise affine. -/
theorem IsHalfSpaceDomain.exists_extend (hD : IsHalfSpaceDomain D) (S : CutComplex D)
    {C : Set X} (hC : IsCompact C) (hCS : C ⊆ interior S.image)
    {φ : OpenPartialHomeomorph X (Fin 3 → ℝ)}
    (hφ : ContMDiffOn (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ φ φ.source)
    (hφ' : ContMDiffOn 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) ∞ φ.symm φ.target)
    (hball : closedBall 0 3 ⊆ φ.target)
    (hcase : φ.source ⊆ interior D ∨ Disjoint φ.source D ∨
      ∀ q ∈ φ.source, (q ∈ D ↔ 0 ≤ φ q 0) ∧ (q ∈ closure Dᶜ ↔ φ q 0 ≤ 0)) :
    ∃ T : CutComplex D, C ∪ φ.symm '' closedBall 0 (1 / 2) ⊆ interior T.image ∧
      ∀ Z ⊆ C, Disjoint Z φ.source → S.IsPLChangeOn T Z := by
  classical
  let π : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let F : Finset ((Fin 3 → ℝ) →ᴬ[ℝ] ℝ) := {π.toContinuousAffineMap, (-π).toContinuousAffineMap}
  obtain ⟨B, hB, hBs, hBc⟩ := exists_isSmoothComplexIn_cube (I := 𝓡 3) hφ hφ'
    ((closedBall_subset_closedBall (by norm_num)).trans hball) F
  obtain ⟨m', K', h', Ψ, hh', hcov, hΨid, hΨ, hcut, hchange⟩ :=
    (isSmoothComplexIn_iff_isSmoothComplex.2 S.isSmooth).exists_extend hC hCS hφ hφ' hball hB hBs
  have hBt : B.space ⊆ φ.target :=
    hBs.trans_subset ((closedBall_subset_closedBall (by norm_num)).trans hball)
  -- on the chart each of the two sets is everything, nothing, or a half-space
  have hhalf : ∀ A, A = D ∨ A = closure Dᶜ → Disjoint φ.source A ∨
      ∃ ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ, (∀ q ∈ φ.source, q ∈ A ↔ 0 ≤ ℓ (φ q)) ∧
        (ℓ = 0 ∨ ℓ.toContinuousAffineMap ∈ F) := by
    rintro A (rfl | rfl) <;> rcases hcase with h | h | h
    · exact .inr ⟨0, fun q hq => iff_of_true (interior_subset (h hq)) (by simp), .inl rfl⟩
    · exact .inl h
    · exact .inr ⟨π, fun q hq => (h q hq).1, .inr (by simp [F])⟩
    · exact .inl (by rw [closure_compl]; exact disjoint_compl_right.mono_left h)
    · exact .inr ⟨0, fun q hq => iff_of_true (subset_closure (disjoint_left.1 h hq)) (by simp),
        .inl rfl⟩
    · exact .inr ⟨-π, fun q hq => (h q hq).2.trans (by simp [π]), .inr (by simp [F])⟩
  have hkeep : ∀ A, A = D ∨ A = closure Dᶜ → IsCutAlong S.complex S.map A → MapsTo Ψ A A := by
    intro A hA hAc
    rcases hhalf A hA with h | ⟨ℓ, hℓ, -⟩
    · exact fun p hp => (hΨid p fun hps => disjoint_left.1 h hps hp).symm ▸ hp
    · exact hΨ A {ℓ} (by simpa using hℓ) hAc
  have hcube : ∀ A, A = D ∨ A = closure Dᶜ → IsCutAlong B φ.symm A := by
    intro A hA x hx hxA
    rcases hhalf A hA with h | ⟨ℓ, hℓ, hℓF⟩
    · exact absurd hxA (disjoint_left.1 h (φ.map_target (hBt hx)))
    have hxℓ : 0 ≤ ℓ x := by
      have := (hℓ _ (φ.map_target (hBt hx))).1 hxA
      rwa [φ.right_inv (hBt hx)] at this
    obtain ⟨t, ht, hxt, htℓ⟩ : ∃ t ∈ B.faces, x ∈ convexHull ℝ (t : Set (Fin 3 → ℝ)) ∧
        ∀ z ∈ convexHull ℝ (t : Set (Fin 3 → ℝ)), 0 ≤ ℓ z := by
      rcases hℓF with rfl | hℓF
      · obtain ⟨t, ht, hxt⟩ := SimplicialComplex.mem_space_iff.1 hx
        exact ⟨t, ht, hxt, fun z _ => by simp⟩
      · exact hBc _ hℓF x hx hxℓ
    refine ⟨t, ht, hxt, fun z hz => (hℓ _ (φ.map_target ?_)).2 ?_⟩
    · exact hBt (B.convexHull_subset_space ht hz)
    · rw [φ.right_inv (hBt (B.convexHull_subset_space ht hz))]
      exact htℓ z hz
  have hΨD : MapsTo Ψ D D := hkeep D (.inl rfl) S.cut
  have hΨE : MapsTo Ψ (closure Dᶜ) (closure Dᶜ) := hkeep _ (.inr rfl) S.cut_compl
  -- the homeomorphism carries both open sides into themselves
  have hΨint : MapsTo Ψ (interior D) (interior D) := fun p hp =>
    interior_maximal (image_subset_iff.2 fun q hq => hΨD (interior_subset hq))
      (Ψ.isOpenMap _ isOpen_interior) (mem_image_of_mem Ψ hp)
  have hΨc : MapsTo Ψ Dᶜ Dᶜ := fun p hp => hD.interior_closure_compl.subset
    (interior_maximal (show Ψ '' Dᶜ ⊆ closure Dᶜ by
        rintro _ ⟨q, hq, rfl⟩
        exact hΨE (subset_closure hq))
      (Ψ.isOpenMap _ hD.1.isOpen_compl) (mem_image_of_mem Ψ hp))
  exact ⟨⟨m', K', h', isSmoothComplexIn_iff_isSmoothComplex.1 hh',
      hcut D (S.cut.comp hΨD fun p hp => by_contra fun h => hΨc h hp) (hcube D (.inl rfl)),
      hcut _ (S.cut_compl.comp hΨE fun p hp => by
        rw [closure_compl] at hp ⊢
        exact fun h => hp (hΨint h)) (hcube _ (.inr rfl))⟩, hcov, hchange⟩

/-- A cut complex covering a compact set is extended to one covering another compact set as well,
with piecewise affine change over a compact set which the second set avoids. -/
theorem IsHalfSpaceDomain.exists_extend_compact (hD : IsHalfSpaceDomain D) (S : CutComplex D)
    {C Z C' : Set X} (hC : IsCompact C) (hCS : C ⊆ interior S.image) (hZC : Z ⊆ C)
    (hZ : IsClosed Z) (hC' : IsCompact C') (hdisj : Disjoint Z C') :
    ∃ T : CutComplex D, C ∪ C' ⊆ interior T.image ∧ S.IsPLChangeOn T Z := by
  classical
  choose φ hφ hφ' hball hmem hzero hsub hcase using fun p : C' =>
    hD.exists_chart hZ.isOpen_compl (disjoint_right.1 hdisj p.2 : (p : X) ∈ Zᶜ)
  have hball' : ∀ p, closedBall 0 (1 / 2) ⊆ (φ p).target := fun p =>
    (closedBall_subset_closedBall (by norm_num)).trans (hball p)
  obtain ⟨t, ht⟩ := hC'.elim_finite_subcover (fun p => (φ p).symm '' ball 0 (1 / 2))
    (fun p => (φ p).symm.isOpen_image_of_subset_source isOpen_ball
      (ball_subset_closedBall.trans (hball' p)))
    fun p hp => mem_iUnion.2 ⟨⟨p, hp⟩, 0, mem_ball_self (by norm_num), by
      rw [← hzero ⟨p, hp⟩, (φ ⟨p, hp⟩).left_inv (hmem ⟨p, hp⟩)]⟩
  suffices H : ∀ s : Finset C', ∃ T : CutComplex D,
      C ∪ (⋃ p ∈ s, (φ p).symm '' closedBall 0 (1 / 2)) ⊆ interior T.image ∧
        S.IsPLChangeOn T Z by
    obtain ⟨T, hT, hch⟩ := H t
    exact ⟨T, (union_subset_union_right C (ht.trans (iUnion₂_mono fun p _ =>
      image_mono ball_subset_closedBall))).trans hT, hch⟩
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨S, by simpa using hCS, S.isPLChangeOn_refl Z⟩
  | insert a s _ ih =>
    obtain ⟨T, hT, hch⟩ := ih
    obtain ⟨U, hU, hch'⟩ := hD.exists_extend T (hC.union (s.isCompact_biUnion fun p _ =>
      (isCompact_closedBall _ _).image_of_continuousOn ((φ p).continuousOn_symm.mono (hball' p))))
      hT (hφ a) (hφ' a) (hball a) (hcase a)
    refine ⟨U, ?_, hch.trans (hch' Z (hZC.trans subset_union_left) ?_) ?_⟩
    · rw [Finset.set_biUnion_insert, union_left_comm, union_comm]
      exact hU
    · exact disjoint_left.2 fun p hp hps => hsub a hps hp
    · exact (hZC.trans (subset_union_left.trans hT)).trans interior_subset

/-- Along an exhaustion there are cut complexes, the `n`th covering the `n`th compact set, such
that two of them change piecewise affinely over each compact set both have reached two steps
earlier. -/
theorem IsHalfSpaceDomain.exists_stages [Nonempty X] (hD : IsHalfSpaceDomain D)
    (L : CompactExhaustion X) :
    ∃ S : ℕ → CutComplex D, (∀ n, L n ⊆ interior (S n).image) ∧
      ∀ k n, k + 1 ≤ n → (S (k + 1)).IsPLChangeOn (S n) (L k) := by
  classical
  obtain ⟨S₀, hS₀, -⟩ := hD.exists_extend_compact (CutComplex.empty D) isCompact_empty
    (empty_subset _) subset_rfl isClosed_empty (L.isCompact 0) (empty_disjoint _)
  have step : ∀ n (S : CutComplex D), L (n + 1) ⊆ interior S.image →
      ∃ T : CutComplex D, L (n + 2) ⊆ interior T.image ∧ S.IsPLChangeOn T (L n) := by
    intro n S hS
    obtain ⟨T, hT, hch⟩ := hD.exists_extend_compact S (L.isCompact (n + 1)) hS
      (L.subset (Nat.le_succ n)) (L.isCompact n).isClosed
      ((L.isCompact (n + 2)).diff (isOpen_interior (s := L (n + 1))))
      (disjoint_left.2 fun p hp hp' => hp'.2 (L.subset_interior_succ n hp))
    refine ⟨T, fun p hp => hT ?_, hch⟩
    by_cases h : p ∈ interior (L (n + 1))
    · exact .inl (interior_subset h)
    · exact .inr ⟨hp, h⟩
  obtain ⟨S₁, hS₁, -⟩ := hD.exists_extend_compact S₀ (L.isCompact 0)
    (subset_union_right.trans hS₀) (empty_subset _)
    isClosed_empty (L.isCompact 1) (empty_disjoint _)
  choose next hnext₁ hnext₂ using step
  let A : ∀ n, {S : CutComplex D // L (n + 1) ⊆ interior S.image} := fun n =>
    Nat.rec ⟨S₁, subset_union_right.trans hS₁⟩ (fun n S => ⟨next n S.1 S.2, hnext₁ n S.1 S.2⟩) n
  let S : ℕ → CutComplex D := fun n => Nat.casesOn n S₀ fun n => (A n).1
  have hcov : ∀ n, L n ⊆ interior (S n).image
    | 0 => subset_union_right.trans hS₀
    | n + 1 => (A n).2
  refine ⟨S, hcov, fun k n hkn => ?_⟩
  induction n, hkn using Nat.le_induction with
  | base => exact CutComplex.isPLChangeOn_refl _ _
  | succ n hkn ih =>
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    refine ih.trans ?_
      ((L.subset (show k ≤ j + 1 by omega)).trans ((hcov _).trans interior_subset))
    exact ⟨(hnext₂ j (A j).1 (A j).2).1.mono fun x hx =>
        ⟨hx.1, L.subset (show k ≤ j by omega) hx.2⟩,
      (hnext₂ j (A j).1 (A j).2).2.mono fun x hx => ⟨hx.1, L.subset (show k ≤ j by omega) hx.2⟩⟩

end Canon
