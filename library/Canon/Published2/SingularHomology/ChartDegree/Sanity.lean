import Canon.Lemmas.DefectTQFT.Orbifold.DiscreteChains
import Canon.Lemmas.Duality.OrientationGenerator
import Canon.Lemmas.Duality.OrientationOfManifold
import Canon.Lemmas.Duality.OrientationPush
import Canon.Lemmas.Links2.SingularHomology.ChartDegree
import Canon.Lemmas.Links2.SingularHomology.LocalDegree
import Canon.Lemmas.Manifold.FundamentalCycleClosed
import Canon.Lemmas.Manifold.Orientation.SimplexClass
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.CycleChains
import Canon.Lemmas.TopManifold.OrientationTransport
import Canon.Published2.SingularHomology.ChartDegree

/-!
# Tests for the local degree read in a chart

* A chain has a local degree at a point, and only one, exactly when its boundary misses the point.
* The degree is additive, locally constant, and vanishes exactly on the relative boundaries.
* In the standard chart of `ℝⁿ` it is the local degree of `Published2.SingularHomology.localDegree`.
* Charts with a coordinate change of positive Jacobian give the same degree, those with a negative
  one the opposite degree.
* For an oriented atlas the degree is that of any of its charts, and on a closed oriented manifold
  the multiples of a fundamental cycle have their factor as degree everywhere.
-/

noncomputable section

universe u

namespace Published2.SingularHomology.ChartDegreeSanity

open CategoryTheory Simplicial Opposite AlgebraicTopology Module
open scoped Topology

section Algebra

variable {X : Type u} [TopologicalSpace X] {n : ℕ}
  {φ ψ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n))} {y : X} {z z' : singularChain X n}
  {k k' : ℤ}

/-- The local degree is additive. -/
theorem hasChartDegree_add (h : HasChartDegree φ y z k) (h' : HasChartDegree φ y z' k') :
    HasChartDegree φ y (z + z') (k + k') := by
  obtain ⟨τ, hτ⟩ := exists_isPositiveSimplex h.mem_source
  rw [hasChartDegree_iff hτ] at h h' ⊢
  rw [Finsupp.single_add]
  exact h.add h'

/-- The local degree of a multiple. -/
theorem hasChartDegree_zsmul (h : HasChartDegree φ y z k) (m : ℤ) :
    HasChartDegree φ y (m • z) (m * k) := by
  obtain ⟨τ, hτ⟩ := exists_isPositiveSimplex h.mem_source
  rw [hasChartDegree_iff hτ] at h ⊢
  simpa using h.zsmul m

/-- A positively oriented affine simplex around a point has local degree one there. -/
theorem hasChartDegree_single {τ : C(stdSimplex ℝ (Fin (n + 1)), X)}
    (hτ : IsPositiveSimplex φ y τ) :
    HasChartDegree φ y (Finsupp.single
      ((TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋n⦌)).symm τ) (1 : ℤ)) 1 :=
  (hasChartDegree_iff hτ).2 (HomologousRel.refl _ _)

/-- The chains of local degree zero are the relative boundaries. -/
theorem hasChartDegree_zero_iff (hy : y ∈ φ.source) :
    HasChartDegree φ y z 0 ↔ z ∈ relativeBoundaries ℤ {y}ᶜ n := by
  obtain ⟨τ, hτ⟩ := exists_isPositiveSimplex hy
  rw [hasChartDegree_iff hτ, Finsupp.single_zero, mem_relativeBoundaries_int]

/-- A chain which misses the point has local degree zero there. -/
theorem hasChartDegree_zero_of_mem (hy : y ∈ φ.source) (hz : z ∈ subspaceChains ℤ {y}ᶜ n) :
    HasChartDegree φ y z 0 :=
  (hasChartDegree_zero_iff hy).2 (mem_relativeBoundaries_int.2 (HomologousRel.of_mem hz))

/-- Charts whose coordinate change has a positive Jacobian at the point give the same degree. -/
theorem hasChartDegree_iff_of_det_pos (hφ : y ∈ φ.source) (hψ : y ∈ ψ.source)
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hL : HasFDerivAt (ψ ∘ φ.symm) L (φ y)) (hdet : 0 < L.det) :
    HasChartDegree φ y z k ↔ HasChartDegree ψ y z k := by
  refine hasChartDegree_iff_of_isOrientationPreservingAt hφ hψ
    (isOrientationPreservingAt_of_hasFDerivAt hL ?_ hdet)
  have hy : φ y ∈ (φ.symm.trans ψ).source := by
    refine ⟨φ.map_source hφ, ?_⟩
    show φ.symm (φ y) ∈ ψ.source
    rwa [φ.left_inv hφ]
  filter_upwards [(φ.symm.trans ψ).open_source.mem_nhds hy] with v hv
  exact (φ.symm.trans ψ).continuousAt hv

/-- The boundary of a chain with a local degree at a point misses the point. -/
theorem mem_relativeCycles_of_hasChartDegree (h : HasChartDegree φ y z k) :
    z ∈ relativeCycles ℤ {y}ᶜ n := by
  obtain ⟨τ, hτ, h⟩ := h
  obtain ⟨a, ha, t, b, hy, ht, hyt, hb, -, e⟩ := hτ.exists_affineSimplexOn
  refine mem_relativeCycles_int.2 (StableMappingClass.Moduli.boundary_mem_of_homologousRel ?_
    (sub_mem_relativeBoundaries_int.1 h).symm)
  change singularChainBoundary X n (Finsupp.single (SingularSimplex.ofMap τ) k) ∈ _
  rw [e]
  refine singularChainBoundary_single_affineSimplexOn_mem _ a ha k fun s ⟨i, hi⟩ hs => ?_
  have h1 : SingularSimplex.affine a s = SingularSimplex.affine a t := by
    rw [hyt, ← φ.right_inv (ha s)]
    exact congrArg φ hs
  rw [affine_injective_of_basis a b hb h1] at hi
  exact (ht i).ne' hi

end Algebra

section Unique

variable {X : Type} [TopologicalSpace X] {n : ℕ}
  {φ ψ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n))} {y : X} {z : singularChain X n}
  {k : ℤ}

/-- In dimension zero a point with a chart is isolated. -/
theorem isClopen_singleton [T1Space X] {φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 0))}
    (hy : y ∈ φ.source) : IsClopen ({y} : Set X) := by
  refine ⟨isClosed_singleton, ?_⟩
  have h : ({y} : Set X) = φ.source :=
    Set.Subset.antisymm (Set.singleton_subset_iff.2 hy)
      fun x hx => φ.injOn hx hy (Subsingleton.elim _ _)
  exact h ▸ φ.open_source

/-- In dimension zero the multiple of the point is determined. -/
theorem eq_zero_of_homologousRel_dimension_zero [T1Space X]
    {φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 0))} (hy : y ∈ φ.source)
    {τ : C(stdSimplex ℝ (Fin 1), X)} (hτ : ∀ t, τ t = y)
    (h : HomologousRel {y}ᶜ (Finsupp.single (SingularSimplex.ofMap τ) k) 0) : k = 0 := by
  let χ : C(X, Bool) := ⟨Set.boolIndicator {y},
    (continuous_boolIndicator_iff_isClopen _).2 (isClopen_singleton hy)⟩
  have h1 := h.transport (f := χ) (T := {true}ᶜ) fun x hx => by
    have h2 := (Set.notMem_iff_boolIndicator {y} x).1 hx
    simp [χ, h2]
  rw [map_zero, singularChainTransport, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single] at h1
  refine DefectTQFT.eq_zero_of_homologousRel_zero_of_discrete (x := true)
    (p := Classical.arbitrary _) ?_ h1
  rw [SingularSimplex.toMap_ofMap, SingularSimplex.toMap_ofMap]
  exact (congrArg (Set.boolIndicator {y}) (hτ _)).trans ((Set.mem_iff_boolIndicator {y} y).1 rfl)

/-- In dimension zero every chain is a multiple of the point, up to a chain which misses it. -/
theorem exists_homologousRel_dimension_zero {τ : C(stdSimplex ℝ (Fin 1), X)} (hτ : ∀ t, τ t = y)
    (z : singularChain X 0) :
    ∃ k, HomologousRel {y}ᶜ z (Finsupp.single (SingularSimplex.ofMap τ) k) := by
  refine ⟨z (SingularSimplex.ofMap τ), (HomologousRel.of_sub (HomologousRel.of_mem
    ((mem_singularChainsIn_iff _).2 fun σ hσ t => ?_))).symm⟩
  refine fun ht => Finsupp.mem_support_iff.1 hσ ?_
  have h : σ = SingularSimplex.ofMap τ := SingularSimplex.ext_toMap fun s => by
    rw [SingularSimplex.toMap_ofMap, hτ, Subsingleton.elim s t]
    exact ht
  rw [h, Finsupp.sub_apply, Finsupp.single_eq_same, sub_self]

/-- **Existence and uniqueness.** At a point of the domain of a chart of a Hausdorff space, a chain
has a local degree, and only one, exactly when its boundary misses the point. -/
theorem mem_relativeCycles_iff_existsUnique [T2Space X] (hy : y ∈ φ.source) :
    z ∈ relativeCycles ℤ {y}ᶜ n ↔ ∃! k, HasChartDegree φ y z k := by
  refine ⟨fun hz => ?_, fun ⟨k, hk, _⟩ => mem_relativeCycles_of_hasChartDegree hk⟩
  obtain ⟨τ, hτ⟩ := exists_isPositiveSimplex hy
  rcases eq_or_ne n 0 with rfl | hn
  · have hy' : ∀ t, τ t = y := fun t => by
      obtain ⟨a, -, h, -⟩ := hτ
      rw [(h t).2, Subsingleton.elim (∑ i, t i • a i) (φ y), φ.left_inv hy]
    obtain ⟨k, hk⟩ := exists_homologousRel_dimension_zero hy' z
    refine ⟨k, (hasChartDegree_iff hτ).2 hk, fun k' hk' => sub_eq_zero.1
      (eq_zero_of_homologousRel_dimension_zero hy hy' ?_)⟩
    rw [Finsupp.single_sub]
    exact (hk.symm.trans ((hasChartDegree_iff hτ).1 hk')).sub_zero
  · simp only [hasChartDegree_iff_homologousRel hy hτ.isOrientationCycleAt]
    exact existsUnique_homologousRel_zsmul hn hτ.isOrientationCycleAt (mem_relativeCycles_int.1 hz)

/-- The local degree is locally constant. -/
theorem eventually_hasChartDegree [T2Space X] (h : HasChartDegree φ y z k) :
    ∀ᶠ x in 𝓝 y, HasChartDegree φ x z k := by
  obtain ⟨N, hN, -, σ, -, hσ⟩ :=
    exists_nhds_isOrientationCycleAt_of_eqOn (π := φ) h.mem_source fun _ _ => rfl
  have h1 := (hasChartDegree_iff_homologousRel h.mem_source (hσ y (mem_of_mem_nhds hN)).1).1 h
  filter_upwards [hN, φ.open_source.mem_nhds h.mem_source,
    (isOpen_setOf_homologousRel_compl_singleton _ _).mem_nhds h1] with x hx hxφ hxz
  exact (hasChartDegree_iff_homologousRel hxφ (hσ x hx).1).2 hxz

/-- In the standard chart of `ℝⁿ` the local degree is that of
`Published2.SingularHomology.localDegree`. -/
theorem hasChartDegree_refl_iff {a : EuclideanSpace ℝ (Fin n)}
    (z : relativeCycles ℤ ({a}ᶜ : Set (EuclideanSpace ℝ (Fin n))) n) :
    HasChartDegree (OpenPartialHomeomorph.refl _) a z.1 k ↔ localDegree a z = k := by
  obtain ⟨τ, hτ⟩ := exists_isPositiveSimplex (φ := OpenPartialHomeomorph.refl _)
    (Set.mem_univ a)
  have hσ : IsOrientationCycleAt id (Finsupp.single (SingularSimplex.ofMap τ) 1) a :=
    hτ.isOrientationCycleAt
  rw [localDegree_eq_iff_homologousRel hσ]
  exact hasChartDegree_iff_homologousRel (Set.mem_univ a) hτ.isOrientationCycleAt

/-- Charts whose coordinate change has a negative Jacobian at the point give opposite degrees. -/
theorem hasChartDegree_iff_of_det_neg (hφ : y ∈ φ.source) (hψ : y ∈ ψ.source)
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hL : HasFDerivAt (ψ ∘ φ.symm) L (φ y)) (hdet : L.det < 0) :
    HasChartDegree φ y z k ↔ HasChartDegree ψ y z (-k) := by
  have hn : n ≠ 0 := by
    rintro rfl
    exact (zero_lt_one.trans_eq (LinearMap.det_eq_one_of_subsingleton _).symm).not_gt hdet
  obtain ⟨R, hRR, hR⟩ := exists_linearIsometryEquiv_det_neg hn
  have hφR : y ∈ (φ.transHomeomorph R.toHomeomorph).source := hφ
  obtain ⟨τ, hτ⟩ := exists_isPositiveSimplex hφR
  have h1 := hasChartDegree_iff_homologousRel (z := z) (k := -k) hφR hτ.isOrientationCycleAt
  have h2 := hasChartDegree_iff_homologousRel (z := z) (k := k) hφ
    ((isOrientationCycleAt_transHomeomorph_iff_neg hRR hR hφ _).1 hτ.isOrientationCycleAt)
  rw [h2, smul_neg, ← neg_smul, ← h1]
  refine hasChartDegree_iff_of_det_pos hφR hψ
    (L := L.comp (R.symm.toContinuousLinearEquiv : _ →L[ℝ] EuclideanSpace ℝ (Fin n))) ?_ ?_
  · have h3 : HasFDerivAt (ψ ∘ φ.symm) L (R.symm (R (φ y))) := by rwa [R.symm_apply_apply]
    exact h3.comp (R (φ y)) R.symm.toContinuousLinearEquiv.hasFDerivAt
  · have h3 := LinearEquiv.det_mul_det_symm R.toLinearEquiv
    have h4 : (L.comp (R.symm.toContinuousLinearEquiv : _ →L[ℝ] EuclideanSpace ℝ (Fin n))).det =
      L.det * LinearMap.det R.toLinearEquiv.symm.toLinearMap := LinearMap.det_comp _ _
    rw [h4]
    nlinarith

/-- For an oriented atlas the degree is that of any of its charts around the point. -/
theorem atlasDegree_eq [T2Space X] {A : Set (OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)))}
    (hA : ∀ φ ∈ A, ∀ ψ ∈ A, y ∈ φ.source → y ∈ ψ.source →
      ∃ L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
        HasFDerivAt (ψ ∘ φ.symm) L (φ y) ∧ 0 < L.det)
    (hφ : φ ∈ A) (h : HasChartDegree φ y z k) : atlasDegree A y z = k := by
  refine atlasDegree_eq_of_forall hφ h fun ψ hψ m hm => ?_
  obtain ⟨L, hL, hdet⟩ := hA φ hφ ψ hψ h.mem_source hm.mem_source
  exact ((mem_relativeCycles_iff_existsUnique h.mem_source).1
    (mem_relativeCycles_of_hasChartDegree h)).unique
      ((hasChartDegree_iff_of_det_pos h.mem_source hm.mem_source hL hdet).2 hm) h

/-- For the standard atlas of `ℝⁿ` the local degree is that of
`Published2.SingularHomology.localDegree`. -/
theorem atlasDegree_refl {a : EuclideanSpace ℝ (Fin n)}
    (z : relativeCycles ℤ ({a}ᶜ : Set (EuclideanSpace ℝ (Fin n))) n) :
    atlasDegree {OpenPartialHomeomorph.refl _} a z.1 = localDegree a z :=
  atlasDegree_eq_of_forall rfl ((hasChartDegree_refl_iff z).2 rfl) fun _ hψ _ hm =>
    ((hasChartDegree_refl_iff z).1 (hψ ▸ hm)).symm

/-- The degree for an atlas is zero when the boundary of the chain meets the point, and when the
atlas has no chart around the point. -/
theorem atlasDegree_eq_zero {A : Set (OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)))}
    (h : ∀ φ ∈ A, y ∈ φ.source → z ∉ relativeCycles ℤ {y}ᶜ n) : atlasDegree A y z = 0 :=
  dif_neg fun ⟨_, ⟨φ, hφ, hk⟩, _⟩ => h φ hφ hk.mem_source (mem_relativeCycles_of_hasChartDegree hk)

/-- The degree is zero for an atlas which has two charts around the point with a coordinate change
of negative Jacobian. -/
theorem atlasDegree_eq_zero_of_det_neg [T2Space X]
    {A : Set (OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)))} (hφA : φ ∈ A) (hψA : ψ ∈ A)
    (hφ : y ∈ φ.source) (hψ : y ∈ ψ.source)
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hL : HasFDerivAt (ψ ∘ φ.symm) L (φ y)) (hdet : L.det < 0) : atlasDegree A y z = 0 := by
  rw [atlasDegree]
  split_ifs with h
  · obtain ⟨χ, -, hχ⟩ := h.choose_spec.1
    obtain ⟨k, hk, -⟩ := (mem_relativeCycles_iff_existsUnique hφ).1
      (mem_relativeCycles_of_hasChartDegree hχ)
    have h1 := h.choose_spec.2 k ⟨φ, hφA, hk⟩
    have h2 := h.choose_spec.2 (-k) ⟨ψ, hψA, (hasChartDegree_iff_of_det_neg hφ hψ hL hdet).1 hk⟩
    change h.choose = 0
    omega
  · rfl

end Unique

section Manifold

open Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- An oriented manifold without boundary has an atlas for which the multiples of a fundamental
cycle have their factor as degree at every point. -/
theorem exists_atlasDegree_fundamentalCycle [T2Space M] [BoundarylessManifold I M]
    (o : Orientation I M) {n : ℕ} (hn : finrank ℝ E = n) (h0 : n ≠ 0) :
    ∃ A : Set (OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))),
      (∀ x, ∃ φ ∈ A, x ∈ φ.source) ∧
        ∀ z, IsFundamentalCycle o z → ∀ x (m : ℤ), atlasDegree A x (m • z) = m := by
  have hO := isOrientation_isLocalCycleAt o hn h0 fun x => BoundarylessManifold.isInteriorPoint
  refine ⟨{φ | ∀ x ∈ φ.source, ∀ z, IsLocalCycleAt o z x ↔ IsOrientationCycleAt φ z x},
    fun x => ?_, fun z hz x m => ?_⟩
  · obtain ⟨φ, hx, hφ⟩ := hO x
    exact ⟨φ, hφ, hx⟩
  · have key : ∀ φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)),
        (∀ x ∈ φ.source, ∀ z, IsLocalCycleAt o z x ↔ IsOrientationCycleAt φ z x) →
          x ∈ φ.source → HasChartDegree φ x (m • z) m := fun φ hφ hx =>
      (hasChartDegree_iff_homologousRel hx ((hφ x hx z).1
        (hz.2.2 x BoundarylessManifold.isInteriorPoint))).2 (HomologousRel.refl _ _)
    obtain ⟨φ, hx, hφ⟩ := hO x
    exact atlasDegree_eq_of_forall hφ (key φ hφ hx) fun ψ hψ k hk =>
      ((mem_relativeCycles_iff_existsUnique hk.mem_source).1
        (mem_relativeCycles_of_hasChartDegree hk)).unique hk (key ψ hψ hk.mem_source)

end Manifold

end Published2.SingularHomology.ChartDegreeSanity

end
