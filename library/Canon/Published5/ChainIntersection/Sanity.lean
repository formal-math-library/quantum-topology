/-
Tests for the intersection number of a 1-chain and a 2-chain over the 3-sphere.
-/
import Canon.AlgebraicTopology.SingularChainComplex
import Canon.Lemmas.Knot.Blanchfield.IndexCount
import Canon.Lemmas.Links5.ChainIntersection
import Canon.Lemmas.Manifold.TorusCubeCycle
import Canon.Lemmas.Published5.ChainIntersection.CrossEdge
import Canon.Lemmas.Published5.ChainIntersection.SphereLinking
import Canon.Published5.ChainIntersection

/-!
# Tests for `Published5.IsChainIntersection`

* The theorem behind the notion: over a local homeomorphism the intersection number exists exactly
  if each chain misses the boundary of the other, and it is unique.  The chains and boundaries are
  those of Mathlib's singular chain complex.
* Its laws: it is additive in both chains, and zero for a boundary.
* The examples: an edge of the 3-sphere that crosses a triangle; two components of a link, for which
  it is the linking number; the translates in the infinite cyclic covering of a knot complement, for
  which it is a coefficient of the intersection polynomial.
* What fails: an edge that ends on a triangle has no intersection number with it.
-/

namespace Published5.ChainIntersectionSanity

open ChainIntersection CategoryTheory Simplicial Opposite AlgebraicTopology Metric LaurentPolynomial
open scoped Manifold

variable {E : Type} [TopologicalSpace E] {p : E → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {c c' : singularChain E 1} {d d' : singularChain E 2} {m m' : ℤ}

/-- **Existence.**  The intersection number exists exactly if each chain misses the boundary of the
other. -/
theorem exists_isChainIntersection_iff [T2Space E] (hp : IsLocalHomeomorph p) :
    (∃ m, IsChainIntersection p c d m) ↔ AreDisjoint (singularChainBoundary E 1 c) d ∧
      AreDisjoint c (singularChainBoundary E 2 d) :=
  ⟨fun ⟨_, h⟩ => h.2.1, fun h => Links5.exists_isChainIntersection hp h.1 h.2⟩

/-- **Mathlib's singular chain complex.**  The two chains may be taken from it and read through
their coefficients; the boundaries that decide on existence are then its boundaries. -/
theorem exists_isChainIntersection_singularChainComplex_iff [T2Space E] (hp : IsLocalHomeomorph p)
    (a : (singularChainComplexB ℤ E).X 1) (b : (singularChainComplexB ℤ E).X 2) :
    (∃ m, IsChainIntersection p (singularChainLinearEquivFinsupp ℤ E 1 a)
      (singularChainLinearEquivFinsupp ℤ E 2 b) m) ↔
      AreDisjoint (singularChainLinearEquivFinsupp ℤ E 0 ((singularChainComplexB ℤ E).d 1 0 a))
        (singularChainLinearEquivFinsupp ℤ E 2 b) ∧
      AreDisjoint (singularChainLinearEquivFinsupp ℤ E 1 a)
        (singularChainLinearEquivFinsupp ℤ E 1 ((singularChainComplexB ℤ E).d 2 1 b)) := by
  rw [exists_isChainIntersection_iff hp]
  have h (n : ℕ) := singularChainBoundary_comp_singularChainLinearEquivFinsupp (X := E) n
  exact iff_of_eq (congrArg₂ _ (congrArg (AreDisjoint · _) (LinearMap.congr_fun (h 0) a))
    (congrArg (AreDisjoint _) (LinearMap.congr_fun (h 1) b)))

/-- **Uniqueness.**  The intersection number depends on the two chains only. -/
theorem isChainIntersection_unique (h : IsChainIntersection p c d m)
    (h' : IsChainIntersection p c d m') : m = m' := by
  obtain ⟨_, hp⟩ := h.1
  have key := fun m =>
    Links5.isChainIntersection_iff ⟨p, hp.continuous⟩ hp (c := c) (d := d) (m := m)
  exact ((key m).1 h).2.2.trans ((key m').1 h').2.2.symm

/-- In general position the intersection number is the number of common points. -/
theorem isChainIntersection_signedCount [T2Space E] (hp : IsLocalHomeomorph p)
    (h : InGeneralPosition (fun x => p x) c d) :
    IsChainIntersection p c d (signedCount (fun x => p x) c d) := by
  obtain ⟨k, k₁, k₂⟩ := Links5.ChainIntersection.signedCount_eq_crossingIndex ⟨p, hp.continuous⟩
    hp.isLocallyInjective h
  exact (Links5.isChainIntersection_iff ⟨p, hp.continuous⟩ hp).2 ⟨k₁, k₂, k⟩

/-- The intersection number is additive in the 1-chain. -/
theorem isChainIntersection_add_left (h : IsChainIntersection p c d m)
    (h' : IsChainIntersection p c' d m') : IsChainIntersection p (c + c') d (m + m') := by
  obtain ⟨_, hp⟩ := h.1
  have key := fun c m =>
    Links5.isChainIntersection_iff ⟨p, hp.continuous⟩ hp (c := c) (d := d) (m := m)
  obtain ⟨h₁, h₂, rfl⟩ := (key c m).1 h
  obtain ⟨h₁', h₂', rfl⟩ := (key c' m').1 h'
  exact (key _ _).2 ⟨by rw [map_add]; exact h₁.add_left h₁', h₂.add_left h₂',
    (Knot.crossingIndex_add_left _ _ h₁ h₂ h₁' h₂').symm⟩

/-- The intersection number is additive in the 2-chain. -/
theorem isChainIntersection_add_right (h : IsChainIntersection p c d m)
    (h' : IsChainIntersection p c d' m') : IsChainIntersection p c (d + d') (m + m') := by
  obtain ⟨_, hp⟩ := h.1
  have key := fun d m =>
    Links5.isChainIntersection_iff ⟨p, hp.continuous⟩ hp (c := c) (d := d) (m := m)
  obtain ⟨h₁, h₂, rfl⟩ := (key d m).1 h
  obtain ⟨h₁', h₂', rfl⟩ := (key d' m').1 h'
  exact (key _ _).2 ⟨h₁.add_right h₁', by rw [map_add]; exact h₂.add_right h₂',
    (Knot.crossingIndex_add_right _ _ h₁ h₂ h₁' h₂').symm⟩

/-- **Boundaries.**  The boundary of a 2-chain that misses the boundary of `d` has intersection
number zero with `d`. -/
theorem isChainIntersection_boundary [T2Space E] (hp : IsLocalHomeomorph p) {u : singularChain E 2}
    (h : AreDisjoint u (singularChainBoundary E 2 d)) :
    IsChainIntersection p (singularChainBoundary E 2 u) d 0 := by
  have h' : ChainsDisjoint u (singularChainBoundary E 2 d) := h
  refine (Links5.isChainIntersection_iff ⟨p, hp.continuous⟩ hp).2 ⟨?_, h'.boundary_left,
    (Knot.crossingIndex_boundary_left _ _ h').symm⟩
  rw [Manifold.singularChainBoundary_boundary_eq_zero]
  exact ChainsDisjoint.zero_left

/-- **An edge that crosses a triangle.**  Let `σ` be the edge of the sphere in the directions of the
segment from `(1, 1, 1, -s)` to `(1, 1, 1, s)`, and `τ` the triangle in the directions of that on
the first three unit vectors.  Their intersection number is the sign of `s`, times the
multiplicities, and no other integer. -/
theorem exists_edge_triangle {s : ℝ} (hs : s ≠ 0) :
    ∃ (σ : (TopCat.toSSet.obj (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) _⦋1⦌)
      (τ : (TopCat.toSSet.obj (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) _⦋2⦌),
      (∀ x, SameRay ℝ (TopCat.toSSetObjEquiv (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (op ⦋1⦌) σ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1).1
          !₂[1, 1, 1, (x.1 1 - x.1 0) * s]) ∧
      (∀ y, SameRay ℝ (TopCat.toSSetObjEquiv (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (op ⦋2⦌) τ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1).1 !₂[y.1 0, y.1 1, y.1 2, 0]) ∧
      ∀ m n k : ℤ, IsChainIntersection id (Finsupp.single σ m) (Finsupp.single τ n) k ↔
        k = m * n * SignType.sign s := by
  have hval : ∀ m n : ℤ, IsChainIntersection id (Finsupp.single (crossEdge s) m)
      (Finsupp.single crossTriangle n) (m * n * SignType.sign s) := fun m n => by
    refine (congrArg _ ?_).mp (isChainIntersection_signedCount
      (Homeomorph.refl _).isLocalHomeomorph (generalPosition_cross hs m n))
    rw [signedCount, Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    exact congrArg (m * n * ·) (finsum_sign_cross hs)
  refine ⟨crossEdge s, crossTriangle, (sameRay_cross s).1, (sameRay_cross s).2, fun m n k =>
    ⟨fun h => isChainIntersection_unique h (hval m n), ?_⟩⟩
  rintro rfl
  exact hval m n

/-- **An edge that ends on a triangle** has no intersection number with it. -/
theorem exists_forall_not_isChainIntersection :
    ∃ (σ : (TopCat.toSSet.obj (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) _⦋1⦌)
      (τ : (TopCat.toSSet.obj (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) _⦋2⦌),
      (∀ x, SameRay ℝ (TopCat.toSSetObjEquiv (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (op ⦋1⦌) σ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1).1 !₂[1, 1, 1, x.1 0]) ∧
      (∀ y, SameRay ℝ (TopCat.toSSetObjEquiv (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (op ⦋2⦌) τ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1).1 !₂[y.1 0, y.1 1, y.1 2, 0]) ∧
      ∀ m, ¬ IsChainIntersection id (Finsupp.single σ 1) (Finsupp.single τ 1) m := by
  let u : Fin 2 → EuclideanSpace ℝ (Fin 4) := ![!₂[1, 1, 1, 1], !₂[1, 1, 1, 0]]
  have hu : ∀ x : stdSimplex ℝ (Fin 2), ∑ i, x.1 i • u i = !₂[1, 1, 1, x.1 0] := fun x => by
    have h := x.2.2
    rw [Fin.sum_univ_two] at h ⊢
    ext j
    fin_cases j <;> simp [u, h]
  have hu0 : ∀ x : stdSimplex ℝ (Fin 2), ∑ i, x.1 i • u i ≠ 0 := fun x h => by
    rw [hu] at h
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h
  have hσ := fun x =>
    (radialSimplex_apply u hu0 x).trans (congrArg RadialStraightening.radial (hu x))
  refine ⟨radialSimplex u hu0, crossTriangle, fun x => ?_, (sameRay_cross 1).2, fun m hm => ?_⟩
  · rw [hσ]
    exact SameRay.sameRay_nonneg_smul_left _ (by positivity)
  have h : ChainsDisjoint (p := 0) _ _ := hm.2.1.1
  rw [(singularChainBoundary_single_one_two _ crossTriangle).1, Fin.sum_univ_two] at h
  let S := TopCat.toSSet.obj (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
  have hpt : ∀ i : Fin 2, (SingularSimplex.toMap (S.δ i (radialSimplex u hu0))
      stdSimplex.barycenter).1 = RadialStraightening.radial !₂[1, 1, 1, (i : ℝ)] := fun i => by
    refine congrArg RadialStraightening.radial ((SingularSimplex.affine_map u i.succAbove
      stdSimplex.barycenter).trans ?_)
    change ∑ j : Fin 1, (stdSimplex.barycenter : stdSimplex ℝ (Fin 1)).1 j • u (i.succAbove j) = _
    fin_cases i <;> simp [u]
  have hne : S.δ 0 (radialSimplex u hu0) ≠ S.δ 1 (radialSimplex u hu0) := fun he => by
    have h1 := (hpt 0).symm.trans ((congrArg (fun ρ => (SingularSimplex.toMap ρ
      stdSimplex.barycenter).1) he).trans (hpt 1))
    obtain ⟨κ, hκ, he⟩ := RadialStraightening.exists_pos_smul_eq (fun h => by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h) h1
    have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) he
    simp at h3
    exact hκ.ne h3
  refine Set.disjoint_left.1 (h (S.δ 0 (radialSimplex u hu0)) ?_ crossTriangle (by simp))
    ⟨stdSimplex.barycenter, rfl⟩ ⟨stdSimplex.barycenter, Subtype.ext ?_⟩
  · simp [hne, S]
  · rw [hpt]
    have h2 := (crossEdge_eq_crossTriangle_iff one_ne_zero stdSimplex.barycenter
      stdSimplex.barycenter).2 ⟨rfl, rfl⟩
    refine (congrArg Subtype.val h2).symm.trans ((crossEdge_apply 1 _).trans ?_)
    simp

/-- **Linking numbers.**  In the 3-sphere the intersection number of a component of a link with a
2-chain that bounds another component is their linking number. -/
theorem isChainIntersection_sphereLinkingNumber
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    {σ τ : (TopCat.toSSet.obj (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) _⦋1⦌}
    (hσ : ∀ x, TopCat.toSSetObjEquiv (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (op ⦋1⦌) σ x = L 0 (2 * Real.pi * x.1 1))
    (hτ : ∀ x, TopCat.toSSetObjEquiv (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (op ⦋1⦌) τ x = L 1 (2 * Real.pi * x.1 1))
    {d : singularChain (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2}
    (hd : singularChainBoundary _ 2 d = Finsupp.single τ 1) :
    IsChainIntersection id (Finsupp.single σ 1) d (L.sphereLinkingNumber 0 1) := by
  have key : ∀ (i : Fin 2)
      {ρ : (TopCat.toSSet.obj (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) _⦋1⦌},
      (∀ x, TopCat.toSSetObjEquiv (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (op ⦋1⦌) ρ x = L i (2 * Real.pi * x.1 1)) → Finsupp.single ρ 1 =
          loopChain (Knot.curveLoop (L i) (L.contMDiff i).continuous (L.periodic i)) := by
    intro i ρ hρ
    refine congrArg (Finsupp.single · 1) (SingularSimplex.ext_toMap fun x => (hρ x).trans ?_)
    exact (Knot.curveLoop_exp (L i) (L.contMDiff i).continuous (L.periodic i) _).symm
  have hid := (Homeomorph.refl (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).isLocalHomeomorph
  have hdis : AreDisjoint (Finsupp.single σ (1 : ℤ)) (Finsupp.single τ (1 : ℤ)) := by
    intro σ' hσ' τ' hτ'
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hσ'),
      Finset.mem_singleton.1 (Finsupp.support_single_subset hτ')]
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    exact absurd (L.injective ((hσ x).symm.trans (hy.symm.trans (hτ y)))).1 (by decide)
  refine (Links5.isChainIntersection_iff (ContinuousMap.id _) hid).2 ⟨?_, ?_, ?_⟩
  · rw [key 0 hσ, singularChainBoundary_loopChain]
    exact ChainsDisjoint.zero_left
  · rw [hd]
    exact hdis
  · rw [key 0 hσ]
    exact (Knot.crossingIndex_eq_sphereLinkingNumber L _ (Knot.curveLoop_exp _ _ _)
      (Knot.curveLoop_exp _ _ _) (hd.trans (key 1 hτ))).symm

/-- **Translates in a covering.**  In the infinite cyclic covering of a knot complement, the
intersection numbers of `c` with the translates of `d` are the coefficients of the intersection
polynomial. -/
theorem isChainIntersection_coeff_intersectionPolynomial
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {q : E → K.complement}
    {t : E ≃ₜ E} (hq : IsInfiniteCyclicCovering q t)
    (h : Knot.InGeneralPosition (fun e => ((q e : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4))) t c d) (k : ℤ) :
    IsChainIntersection (fun e => q e) c (Knot.polynomialTranslate t (T k) d)
      ((Knot.intersectionPolynomial (fun e => ((q e : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4))) t c d).coeff k) := by
  have := hq.1.t2Space
  obtain ⟨had, hpol⟩ := Knot.intersectionPolynomial_eq_equivariantIndex hq c d h
  have hT : Knot.polynomialTranslate t (T k) d = Knot.translate t k d := by
    simpa using Knot.polynomialTranslate_monomial (t := t) 1 k d
  rw [hpol, hT]
  exact (Links5.isChainIntersection_iff (Knot.sphereProjection hq)
    (K.complement.2.isOpenEmbedding_subtypeVal.isLocalHomeomorph.comp hq.1.isLocalHomeomorph)).2
      ⟨had.disjoint₁ k, had.disjoint₂ k, rfl⟩

end Published5.ChainIntersectionSanity
