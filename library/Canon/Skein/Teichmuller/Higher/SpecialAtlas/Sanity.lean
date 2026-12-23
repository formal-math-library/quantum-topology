/-
Tests for the special atlas and for total positivity.
-/
import Canon.Lemmas.ComplementaryLemmas.SpecialAtlas.Disc
import Canon.Lemmas.ComplementaryLemmas.SpecialAtlas.Flip
import Canon.Lemmas.ComplementaryLemmas.SpecialAtlas.Laurent
import Canon.Lemmas.ComplementaryLemmas.SpecialAtlas.Reverse
import Canon.Lemmas.FurtherNotions.CrossRatioFlip.Atlas
import Canon.Skein.Teichmuller.FockGoncharov.TotalPositivity
import Canon.Skein.Teichmuller.Higher.SpecialAtlas
import Mathlib.Tactic

/-!
# Tests for the special atlas

The charts are embeddings of tori.  The first example is the disc with three marked points for `m =
3`, whose only coordinate is the triple ratio or its inverse.  The second one is the sphere with
four punctures for `m = 2`, where a coordinate of one chart is no Laurent polynomial with natural
coefficients in another.
-/

namespace ComplementaryLemmas.SpecialAtlasSanity

open HigherTeichmuller HigherTeichmuller.MarkedGraphData FockGoncharov FockGoncharov.TriangleDisc
open GarsideBaxter.DonaldsonThomas ComplementaryLemmas.SpecialAtlas

universe u v

variable {M : Type u} [TopologicalSpace M] {P : Finset M} {K : Type v} [Field K] {m : ℕ}

section Chart

variable [CompactSpace M] [T2Space M]

/-- Every point with non-zero coordinates is in the chart. -/
theorem exists_isSpecialChartValue (hm : 0 < m) (Γ : MarkedGraphData P)
    {X : Cluster.InnerVertex Γ.triangulation.side m → K} (hX : ∀ v, X v ≠ 0) :
    ∃ L : FramedLocalSystem K m P, Γ.IsSpecialChartValue X L :=
  exists_hasInnerCoordinates _ hm hX

/-- A chart is an embedding of the torus. -/
theorem isIsomorphic_iff (hm : 0 < m) (Γ : MarkedGraphData P)
    {X X' : Cluster.InnerVertex Γ.triangulation.side m → K} {L L' : FramedLocalSystem K m P}
    (h : Γ.IsSpecialChartValue X L) (h' : Γ.IsSpecialChartValue X' L') :
    L.IsIsomorphic L' ↔ X' = X :=
  isIsomorphic_iff_eq_of_hasInnerCoordinates hm h h'

variable [CharZero K]

/-- The constants which are Laurent polynomials with natural coefficients are the natural
numbers. -/
theorem isSpecialGoodPositive_const_iff (hm : 0 < m) (hP : Nonempty (MarkedGraphData P)) (c : K) :
    IsSpecialGoodPositive (fun _ : FramedLocalSystem K m P => c) ↔ ∃ n : ℕ, c = n := by
  constructor
  · intro h
    obtain ⟨Γ⟩ := hP
    obtain ⟨p, hp⟩ := h Γ
    obtain ⟨L, hL⟩ := exists_isSpecialChartValue hm Γ (X := fun _ => (1 : K)) fun _ => one_ne_zero
    exact ⟨_, (hp _ L hL).trans (sum_one p)⟩
  · rintro ⟨n, rfl⟩ Γ
    exact ⟨Finsupp.single 0 n, fun X L _ => by simp⟩

end Chart

section Laurent

variable {Γ : MarkedGraphData P} {f g : FramedLocalSystem K m P → K}
  {p q : (Cluster.InnerVertex Γ.triangulation.side m →₀ ℤ) →₀ ℕ}

/-- The constant `1` in a chart. -/
theorem hasLaurentForm_one :
    HasLaurentForm Γ (1 : FramedLocalSystem K m P → K) (Finsupp.single 0 1) :=
  fun _ _ _ => by simp

/-- Sums in a chart. -/
theorem hasLaurentForm_add (hf : HasLaurentForm Γ f p) (hg : HasLaurentForm Γ g q) :
    HasLaurentForm Γ (f + g) (p + q) := fun X L h => by
  rw [Pi.add_apply, hf X L h, hg X L h, Finsupp.sum_add_index' (by simp)
    fun d a b => by push_cast; ring]

end Laurent

section Disc

/-- In every chart of the disc the triple ratio is a coordinate or the inverse of one. -/
theorem exists_hasLaurentForm_tripleRatio (Γ : MarkedGraphData marks) :
    ∃ d : Cluster.InnerVertex Γ.triangulation.side 3 →₀ ℤ,
      HasLaurentForm Γ (tripleRatio (K := K)) (Finsupp.single d 1) := by
  obtain ⟨v, -⟩ := exists_middle Γ.triangulation
  obtain ⟨e, -, h⟩ := exists_tripleRatio_eq.{v} Γ.triangulation
  exact ⟨Finsupp.single v e, fun X L hL => by simp [h K L X hL v]⟩

/-- The minors of a matrix of size two are `1`, the entries and the determinant. -/
theorem forall_minor {Q : ∀ r, (Fin r ↪o Fin 2) → (Fin r ↪o Fin 2) → Prop} (h0 : ∀ a b, Q 0 a b)
    (h1 : ∀ a b, Q 1 a b) (h2 : Q 2 (RelEmbedding.refl _) (RelEmbedding.refl _)) (r : ℕ)
    (a b : Fin r ↪o Fin 2) : Q r a b := by
  have hr : r ≤ 2 := by simpa using Fintype.card_le_of_embedding a.toEmbedding
  have key : ∀ c : Fin 2 ↪o Fin 2, c = RelEmbedding.refl _ := fun c => by
    have hc := c.strictMono (show (0 : Fin 2) < 1 by decide)
    rw [Fin.lt_def] at hc
    ext i
    fin_cases i
    · show (c 0 : ℕ) = 0
      omega
    · show (c 1 : ℕ) = 1
      omega
  interval_cases r
  · exact h0 a b
  · exact h1 a b
  · rw [key a, key b]
    exact h2

/-- A real example: the minors of this matrix are `1`, `1 + X` and `X`, for the triple ratio `X`. -/
theorem isSpecialGoodTotallyPositive_disc :
    IsSpecialGoodTotallyPositive (!![1, 1; 1, 1 + tripleRatio] :
      Matrix (Fin 2) (Fin 2) (FramedLocalSystem ℚ 3 marks → ℚ)) := by
  refine forall_minor (fun a b Γ => ?_) (fun a b Γ => ?_) fun Γ => ?_
  · exact ⟨.single 0 1, by simp, by simpa using hasLaurentForm_one⟩
  · obtain ⟨d, hd⟩ := exists_hasLaurentForm_tripleRatio (K := ℚ) Γ
    have h1 := hasLaurentForm_one (Γ := Γ) (K := ℚ) (m := 3)
    rw [Matrix.det_fin_one, Matrix.submatrix_apply]
    generalize a 0 = i, b 0 = j
    fin_cases i <;> fin_cases j
    · exact ⟨_, by simp, h1⟩
    · exact ⟨_, by simp, h1⟩
    · exact ⟨_, by simp, h1⟩
    · exact ⟨_, fun h => by simpa using DFunLike.congr_fun h 0, hasLaurentForm_add h1 hd⟩
  · obtain ⟨d, hd⟩ := exists_hasLaurentForm_tripleRatio (K := ℚ) Γ
    exact ⟨.single d 1, by simp, by simpa [Matrix.det_fin_two] using hd⟩

/-- A real example: the entries above the diagonal and on it are positive, and the other one is
zero. -/
theorem isSpecialGoodTotallyPositiveUpperTriangular_disc :
    IsSpecialGoodTotallyPositiveUpperTriangular (!![1, tripleRatio; 0, 1] :
      Matrix (Fin 2) (Fin 2) (FramedLocalSystem ℚ 3 marks → ℚ)) := by
  refine forall_minor (fun a b Γ => ?_) (fun a b Γ => ?_) fun Γ => ?_
  · refine ⟨.single 0 1, by simpa using hasLaurentForm_one, by simp, fun h => ?_⟩
    simpa using h 1 Matrix.blockTriangular_one
  · obtain ⟨d, hd⟩ := exists_hasLaurentForm_tripleRatio (K := ℚ) Γ
    have h1 := hasLaurentForm_one (Γ := Γ) (K := ℚ) (m := 3)
    have hB : (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ).IsUpperTriangular := fun i j h => by
      fin_cases i <;> fin_cases j <;> simp_all
    simp only [Matrix.det_fin_one, Matrix.submatrix_apply]
    generalize a 0 = i, b 0 = j
    fin_cases i <;> fin_cases j
    · exact ⟨_, h1, by simp, fun h => by simpa using h _ hB⟩
    · exact ⟨_, hd, by simp, fun h => by simpa using h _ hB⟩
    · exact ⟨0, fun _ _ _ => by simp, fun _ B hB => hB (by decide), fun _ => rfl⟩
    · exact ⟨_, h1, by simp, fun h => by simpa using h _ hB⟩
  · refine ⟨.single 0 1, by simpa [Matrix.det_fin_two] using hasLaurentForm_one, by simp,
      fun h => ?_⟩
    simpa using h 1 Matrix.blockTriangular_one

/-- A real example: the transpose. -/
theorem isSpecialGoodTotallyPositiveLowerTriangular_disc :
    IsSpecialGoodTotallyPositiveLowerTriangular (!![1, 0; tripleRatio, 1] :
      Matrix (Fin 2) (Fin 2) (FramedLocalSystem ℚ 3 marks → ℚ)) := by
  have h := isSpecialGoodTotallyPositiveUpperTriangular_disc
  rwa [show (!![1, tripleRatio; 0, 1] : Matrix (Fin 2) (Fin 2) (FramedLocalSystem ℚ 3 marks → ℚ)) =
    (!![1, 0; tripleRatio, 1]).transpose by
      ext i j; fin_cases i <;> fin_cases j <;> rfl] at h

/-- The marked trivalent graph of the disc with one trivalent vertex. -/
noncomputable def tripod : MarkedGraphData marks :=
  ⟨Unit, Fin 3, triangulation⟩

/-- With the flags `Φ` at the three marked points the coordinate for this graph is their triple
ratio. -/
theorem isSpecialChartValue_tripod {Φ : Fin 3 → Flag K 3} (hΦ : IsGenericTriple Φ) :
    tripod.IsSpecialChartValue (fun _ => vertexCoordinate Φ ![1, 1, 1]) (discSystem Φ) := by
  refine ⟨fun f => ⟨Φ, fun i => (isCornerFlag_constantSystem_iff _ _ f i _ _).2 ?_, hΦ,
    fun v p hp _ => ?_⟩, fun f g k l hs hne =>
      absurd (Prod.ext rfl hs : (f, k) = (g, l)) hne⟩
  · exact congrArg Φ ((markIndex_mark i).symm.trans
      (congrArg markIndex (eq_cornerPoint (p := ⟨_, mark_mem i⟩) (tendsto_corner i))))
  · rw [eq_middle (T := triangulation) (fun _ => rfl) (fun _ _ h => h) v hp]

/-- The identification of the moduli space with the torus is not free: a framed local system has one
coordinate for this graph. -/
theorem isSpecialChartValue_unique (L : FramedLocalSystem ℚ 3 marks)
    (X X' : Cluster.InnerVertex tripod.triangulation.side 3 → ℚ)
    (h : tripod.IsSpecialChartValue X L) (h' : tripod.IsSpecialChartValue X' L) : X = X' :=
  eq_of_hasInnerCoordinates h h'

/-- A Laurent polynomial that vanishes on a chart is zero. -/
theorem eq_zero_of_hasLaurentForm_zero [CompactSpace M] [T2Space M] [CharZero K] (hm : 0 < m)
    {Γ : MarkedGraphData P} {p : (Cluster.InnerVertex Γ.triangulation.side m →₀ ℤ) →₀ ℕ}
    (h : HasLaurentForm Γ (0 : FramedLocalSystem K m P → K) p) : p = 0 := by
  by_contra hp
  obtain ⟨L, hL⟩ := exists_isSpecialChartValue hm Γ (X := fun _ => (1 : K)) fun _ => one_ne_zero
  exact sum_one_ne_zero hp (h _ L hL).symm

/-- The choice of one index. -/
def single (i : Fin 2) : Fin 1 ↪o Fin 2 :=
  OrderEmbedding.ofStrictMono (fun _ => i) (Subsingleton.strictMono _)

/-- The minors of a totally positive matrix are not zero: the identity matrix is not totally
positive, and the zero matrix is not. -/
theorem not_isSpecialGoodTotallyPositive :
    ¬ IsSpecialGoodTotallyPositive
        (1 : Matrix (Fin 2) (Fin 2) (FramedLocalSystem ℚ 3 marks → ℚ)) ∧
      ¬ IsSpecialGoodTotallyPositive
        (0 : Matrix (Fin 2) (Fin 2) (FramedLocalSystem ℚ 3 marks → ℚ)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> obtain ⟨p, hp, h⟩ := h 1 (single 0) (single 1) tripod <;>
    refine hp (eq_zero_of_hasLaurentForm_zero (K := ℚ) (by decide) ?_)
  · simpa [Matrix.det_fin_one, single] using h
  · simpa [Matrix.det_fin_one] using h

/-- The minors that are not zero for the triangular shape do not vanish: the identity matrix is not
a totally positive upper triangular matrix, and the zero matrix is not. -/
theorem not_isSpecialGoodTotallyPositiveUpperTriangular :
    ¬ IsSpecialGoodTotallyPositiveUpperTriangular
        (1 : Matrix (Fin 2) (Fin 2) (FramedLocalSystem ℚ 3 marks → ℚ)) ∧
      ¬ IsSpecialGoodTotallyPositiveUpperTriangular
        (0 : Matrix (Fin 2) (Fin 2) (FramedLocalSystem ℚ 3 marks → ℚ)) := by
  have hB : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ).IsUpperTriangular := fun i j h => by
    fin_cases i <;> fin_cases j <;> simp_all
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> obtain ⟨p, h, hp⟩ := h 1 (single 0) (single 1) tripod <;>
    refine absurd (hp.1 (eq_zero_of_hasLaurentForm_zero (K := ℚ) (by decide) ?_) _ hB)
      (by simp [single])
  · simpa [Matrix.det_fin_one, single] using h
  · simpa [Matrix.det_fin_one] using h

/-- The same below the diagonal. -/
theorem not_isSpecialGoodTotallyPositiveLowerTriangular :
    ¬ IsSpecialGoodTotallyPositiveLowerTriangular
        (1 : Matrix (Fin 2) (Fin 2) (FramedLocalSystem ℚ 3 marks → ℚ)) ∧
      ¬ IsSpecialGoodTotallyPositiveLowerTriangular
        (0 : Matrix (Fin 2) (Fin 2) (FramedLocalSystem ℚ 3 marks → ℚ)) := by
  simpa only [IsSpecialGoodTotallyPositiveLowerTriangular, Matrix.transpose_one,
    Matrix.transpose_zero] using not_isSpecialGoodTotallyPositiveUpperTriangular

end Disc

section Sphere

/-- The marked trivalent graph dual to the tetrahedral triangulation of the sphere with four
punctures. -/
noncomputable def tetrahedron : MarkedGraphData Surface.TetrahedralSphere.corners :=
  ⟨Fin 4, Fin 6, Surface.TetrahedralSphere.triangulation⟩

/-- This function is a coordinate in one chart. -/
theorem exists_hasLaurentForm_flippedValue :
    ∃ (Γ : MarkedGraphData Surface.TetrahedralSphere.corners) (d : _ →₀ ℤ),
      HasLaurentForm Γ (flippedValue (K := ℚ)) (.single d 1) := by
  obtain ⟨l, hl⟩ := exists_equiv_hasCrossRatios ℚ flipped exists_isMate_flipped
  refine ⟨⟨Fin 4, Fin 6, flipped⟩, .single (l.symm 3) 1, fun X L h => ?_⟩
  rw [flippedValue_eq ((hl L X).1 h), Finsupp.sum_single_index (by simp),
    Finsupp.prod_single_index (by simp)]
  simp

/-- Every chart counts: the same function is not good positive, since its value is `1 / 2` where the
coordinates for the tetrahedral triangulation are `1`. -/
theorem not_isSpecialGoodPositive_flippedValue :
    ¬ IsSpecialGoodPositive (flippedValue (K := ℚ)) := fun h => by
  obtain ⟨p, hp⟩ := h tetrahedron
  obtain ⟨l, hl⟩ := exists_equiv_hasCrossRatios ℚ Surface.TetrahedralSphere.triangulation
    exists_isMate
  obtain ⟨L, hL⟩ := exists_isSpecialChartValue two_pos tetrahedron (X := fun _ => (1 : ℚ))
    fun _ => one_ne_zero
  have h2 := (hp _ L hL).trans (sum_one p)
  rw [flippedValue_eq_half (by simpa using (hl L _).1 hL), div_eq_iff two_ne_zero] at h2
  norm_cast at h2
  omega

end Sphere

section GoodPositive

variable [CompactSpace M] [T2Space M]

/-- For `m = 2` there is a framed local system over the field of rational functions in the
coordinates at which the special good positive functions have values that are good positive Laurent
polynomials for the atlas of the mutations. -/
theorem exists_forall_mem_goodPositive {F E : Type} [DecidableEq F] [DecidableEq E]
    {T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E} {Γ : TrivalentRibbonGraph E}
    {δ : E × Bool ≃ F × Fin 3} (hΓ : FurtherNotions.CrossRatioFlip.IsDual Γ T δ) :
    ∃ L : FramedLocalSystem (FractionRing (MvPolynomial E ℤ)) 2 P,
      FurtherNotions.CrossRatioFlip.HasCrossRatios T L coord ∧
        ∀ f, IsSpecialGoodPositive f → f L ∈ goodPositive (xAtlas Γ) := by
  obtain ⟨L, hL, hw⟩ := FurtherNotions.CrossRatioFlip.exists_hasCrossRatios_xAtlas hΓ
  refine ⟨L, hL, fun f hf => ?_⟩
  rw [goodPositive]
  split_ifs
  · refine Subsemiring.mem_iInf.2 fun w => ?_
    obtain ⟨T', δ', -, hδ', hx⟩ := hw w
    obtain ⟨l, hl⟩ := exists_equiv_hasCrossRatios (FractionRing (MvPolynomial E ℤ)) T' fun q =>
      ⟨_, by simpa only [Equiv.apply_symm_apply] using hδ'.isMate (δ'.symm q)⟩
    obtain ⟨p, hp⟩ := hf ⟨F, E, T'⟩
    rw [hp (fun v => (xAtlas Γ w (l v))⁻¹) L ((hl _ _).2 (by simpa using hx))]
    refine Subsemiring.closure_mono ?_ (sum_mem_closure _ p)
    rintro - (⟨v, rfl⟩ | ⟨v, rfl⟩)
    · exact Or.inr ⟨l v, rfl⟩
    · exact Or.inl ⟨l v, (inv_inv _).symm⟩
  · trivial

end GoodPositive

section Orientation

/-- The same graph for the opposite orientation of the surface. -/
noncomputable def opposite (Γ : MarkedGraphData P) : MarkedGraphData P :=
  ⟨Γ.Vertex, Γ.Edge, Γ.triangulation.mirrored⟩

/-- The inner vertices for the two orientations. -/
noncomputable def oppositeVertex (Γ : MarkedGraphData P) :
    Cluster.InnerVertex (opposite Γ).triangulation.side m ≃
      Cluster.InnerVertex Γ.triangulation.side m :=
  mirrorVertex Γ.triangulation.mirrored_side

/-- The opposite orientation gives the inverse coordinates. -/
theorem isSpecialChartValue_opposite_iff {Γ : MarkedGraphData P}
    {X : Cluster.InnerVertex Γ.triangulation.side m → K} {L : FramedLocalSystem K m P} :
    (opposite Γ).IsSpecialChartValue (fun v => (X (oppositeVertex Γ v))⁻¹) L ↔
      Γ.IsSpecialChartValue X L :=
  hasInnerCoordinates_mirrored_iff

/-- The two orientations have the same Laurent polynomials with natural coefficients, so that both
may be among the charts. -/
theorem exists_hasLaurentForm_opposite_iff {Γ : MarkedGraphData P}
    {f : FramedLocalSystem K m P → K} :
    (∃ p, HasLaurentForm (opposite Γ) f p) ↔ ∃ p, HasLaurentForm Γ f p := by
  refine ⟨fun ⟨p, hp⟩ => ?_, fun ⟨p, hp⟩ => ?_⟩
  · obtain ⟨q, hq⟩ := exists_sum_inv (K := K) (oppositeVertex Γ) p
    exact ⟨q, fun X L h => (hp _ L (isSpecialChartValue_opposite_iff.2 h)).trans (hq X)⟩
  · obtain ⟨q, hq⟩ := exists_sum_inv (K := K) (oppositeVertex Γ).symm p
    refine ⟨q, fun X L h => (hp _ L (isSpecialChartValue_opposite_iff.1 ?_)).trans (hq X)⟩
    simpa using h

end Orientation

section Real

variable {k : ℕ} {A : Matrix (Fin k) (Fin k) (FramedLocalSystem ℝ m P → ℝ)} {Γ : MarkedGraphData P}
  {X : Cluster.InnerVertex Γ.triangulation.side m → ℝ} {L : FramedLocalSystem ℝ m P}

/-- The value of a minor is the minor of the values. -/
theorem det_submatrix_apply {r : ℕ} (a b : Fin r → Fin k) :
    (A.submatrix a b).det L = ((Matrix.of fun i j => A i j L).submatrix a b).det :=
  RingHom.map_det (Pi.evalRingHom (fun _ => ℝ) L) (A.submatrix a b)

/-- At a framed local system with positive coordinates the values of a totally positive matrix of
functions form a totally positive matrix. -/
theorem isTotallyPositive_apply (hA : IsSpecialGoodTotallyPositive A) (hX : ∀ v, 0 < X v)
    (h : Γ.IsSpecialChartValue X L) : (Matrix.of fun i j => A i j L).IsTotallyPositive :=
  fun r a b ha hb => by
    obtain ⟨p, hp, hval⟩ := hA r (.ofStrictMono a ha) (.ofStrictMono b hb) Γ
    rw [← det_submatrix_apply]
    exact (sum_pos hp hX).trans_eq (hval X L h).symm

/-- The same for upper triangular matrices. -/
theorem isTotallyPositiveUpperTriangular_apply (hA : IsSpecialGoodTotallyPositiveUpperTriangular A)
    (hX : ∀ v, 0 < X v) (h : Γ.IsSpecialChartValue X L) :
    (Matrix.of fun i j => A i j L).IsTotallyPositiveUpperTriangular := by
  refine ⟨fun i j hij => ?_, fun r a b ha hb ⟨B, hB, hdet⟩ => ?_⟩
  · obtain ⟨p, hval, hp⟩ := hA 1 (.ofStrictMono (fun _ => i) (Subsingleton.strictMono _))
      (.ofStrictMono (fun _ => j) (Subsingleton.strictMono _)) Γ
    have h0 := hp.2 fun B hB => by simpa [Matrix.det_fin_one] using hB hij
    have := hval X L h
    rw [h0, Matrix.det_fin_one] at this
    simpa using this
  · obtain ⟨p, hval, hp⟩ := hA r (.ofStrictMono a ha) (.ofStrictMono b hb) Γ
    rw [← det_submatrix_apply]
    exact (sum_pos (fun h0 => hdet (hp.1 h0 B hB)) hX).trans_eq (hval X L h).symm

end Real

end ComplementaryLemmas.SpecialAtlasSanity
