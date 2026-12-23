/-
Tests for the configuration space integrals of Jacobi diagrams on a link.
-/
import Canon.Jacobi.KnotSeries
import Canon.Knot.LinkingNumber
import Canon.Lemmas.Jacobi.Compactification.KnotForm
import Canon.Lemmas.Jacobi.Convergence.Form
import Canon.Lemmas.Jacobi.KnotSeriesLowDegree
import Canon.Lemmas.Jacobi.TreeIso
import Canon.Lemmas.Knot.GaussFormula
import Canon.Lemmas.Knot.LinkingIntegral
import Canon.Published2.LinkIntegral.Integral

/-!
# Tests for `Canon.Published2.LinkIntegral.Integral`

The form of Gauss is the pull-back of the area form of the sphere.  The product over the edges is
an alternating form, the propagator itself for one edge.  The integral of one chord between two
components of a link is their linking number, `-1` for the Hopf link; for diagrams on one circle
the integral is the configuration space integral of a graph on a knot; and it does not depend on
the names of the vertices and the directions of the edges.
-/

namespace Published2.LinkIntegral.IntegralSanity

open Jacobi Jacobi.Diagram MeasureTheory
open scoped Manifold

/-! ### The form of Gauss -/

/-- Example: the value on two tangent vectors is the solid angle form at the difference of the
points on the differences of the vectors. -/
theorem gaussForm_apply (x y a b a' b' : EuclideanSpace ℝ (Fin 3)) :
    gaussForm (x, y) ![(a, b), (a', b')] =
      Manifold.solidAngleForm (y - x) ![b - a, b' - a'] := by
  show Manifold.solidAngleForm (y - x) _ = _
  congr 1
  ext i
  fin_cases i <;> rfl

/-- Property: the form is the pull-back, by the direction from the first point to the second, of
the area form of the unit sphere divided by `4π`. -/
theorem gaussForm_eq_pullback (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
    (hp : p.1 ≠ p.2) (u v : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    gaussForm p ![u, v] = (4 * Real.pi)⁻¹ * Manifold.spaceVolume
      ![NormedSpace.normalize (p.2 - p.1),
        fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
          NormedSpace.normalize (q.2 - q.1)) p u,
        fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
          NormedSpace.normalize (q.2 - q.1)) p v] := by
  have h0 : p.2 - p.1 ≠ 0 := sub_ne_zero.2 hp.symm
  have h := Compactification.solidAngleForm_normalize
    (P := fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) => q.2 - q.1)
    ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) -
      ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3))).hasFDerivAt (x := p)) h0 u v
  rw [Convergence.solidAngleForm_apply, NormedSpace.norm_normalize h0] at h
  rw [one_pow, mul_one] at h
  rw [h]
  show Manifold.solidAngleForm (p.2 - p.1) _ = _
  congr 1
  ext i
  fin_cases i <;> rfl

/-- Property: the form changes sign under the exchange of the two points. -/
theorem gaussForm_swap (x y a b a' b' : EuclideanSpace ℝ (Fin 3)) :
    gaussForm (y, x) ![(b, a), (b', a')] = -gaussForm (x, y) ![(a, b), (a', b')] := by
  rw [gaussForm_apply, gaussForm_apply, solidAngleForm_det, solidAngleForm_det, norm_sub_rev]
  simp only [PiLp.sub_apply]
  ring

/-- Value: at the origin and the first unit vector, on the motions of the second point along the
second and the third axis, the form is `1 / 4π`. -/
theorem gaussForm_single :
    gaussForm (0, EuclideanSpace.single 0 1)
      ![(0, EuclideanSpace.single 1 1), (0, EuclideanSpace.single 2 1)] = (4 * Real.pi)⁻¹ := by
  rw [gaussForm_apply, solidAngleForm_det]
  simp

/-! ### The product over the edges -/

section Product

variable {V L V' L' : Type*} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]
  [Fintype V'] [DecidableEq V'] [Fintype L'] [DecidableEq L']
  {η : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →
    (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ}

/-- Two tangent vectors exchanged in a two-form change its sign. -/
theorem apply_pair_swap {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (ω : E [⋀^Fin 2]→L[ℝ] ℝ) (u v : E) : ω ![v, u] = -ω ![u, v] := by
  refine (congrArg ω ?_).trans (ω.toAlternatingMap.map_swap ![u, v] (i := 0) (j := 1) (by decide))
  ext i
  fin_cases i <;> rfl

/-- Value: for a graph with one edge the product is the propagator at the two ends of the edge, on
the two tangent vectors. -/
theorem edgeProduct_singleChord
    (η : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →
      (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ)
    (p : Fin 0 ⊕ Fin 2 → EuclideanSpace ℝ (Fin 3))
    (w : HalfEdge (Fin 0) (Fin 2) → Fin 0 ⊕ Fin 2 → EuclideanSpace ℝ (Fin 3)) :
    edgeProduct η singleChord {Sum.inr 0} p w =
      η (p (Sum.inr 0), p (Sum.inr 1))
        ![(w (Sum.inr 0) (Sum.inr 0), w (Sum.inr 0) (Sum.inr 1)),
          (w (Sum.inr 1) (Sum.inr 0), w (Sum.inr 1) (Sum.inr 1))] := by
  have hu : (Finset.univ : Finset (Equiv.Perm (HalfEdge (Fin 0) (Fin 2)))) =
      {1, Equiv.swap (Sum.inr 0) (Sum.inr 1)} := by decide
  have hne : (1 : Equiv.Perm (HalfEdge (Fin 0) (Fin 2))) ≠ Equiv.swap (Sum.inr 0) (Sum.inr 1) := by
    decide
  rw [edgeProduct, hu, Finset.sum_pair hne]
  simp only [Finset.card_singleton, pow_one, Equiv.Perm.sign_one, Units.val_one, Int.cast_one,
    one_mul, Finset.prod_singleton, Equiv.Perm.one_apply, singleChord, Equiv.swap_apply_left,
    Equiv.swap_apply_right, vertexOf, Equiv.Perm.sign_swap (show
      (Sum.inr 0 : HalfEdge (Fin 0) (Fin 2)) ≠ Sum.inr 1 by decide), Units.val_neg, Int.cast_neg]
  rw [apply_pair_swap]
  ring

/-- Property: for the form of Gauss the product is that of the direction forms of the edges. -/
theorem edgeProduct_gaussForm {t s : ℕ} (D : Diagram (Fin t) (Fin s))
    (T : Finset (HalfEdge (Fin t) (Fin s))) (p : Fin t ⊕ Fin s → EuclideanSpace ℝ (Fin 3))
    (w : HalfEdge (Fin t) (Fin s) → Fin t ⊕ Fin s → EuclideanSpace ℝ (Fin 3)) :
    edgeProduct gaussForm D T p w = D.directionFormValue T p w := by
  simp only [edgeProduct, directionFormValue, gaussForm_apply]

/-- Property: the product of the propagators changes by the sign under a permutation of the
vectors. -/
theorem edgeProduct_perm (D : Diagram V L) (T : Finset (HalfEdge V L))
    (p : V ⊕ L → EuclideanSpace ℝ (Fin 3))
    (w : HalfEdge V L → V ⊕ L → EuclideanSpace ℝ (Fin 3)) (g : Equiv.Perm (HalfEdge V L)) :
    edgeProduct η D T p (w ∘ g) = ((Equiv.Perm.sign g : ℤ) : ℝ) * edgeProduct η D T p w := by
  rw [edgeProduct, edgeProduct, mul_left_comm, Finset.mul_sum (a := ((Equiv.Perm.sign g : ℤ) : ℝ))]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun σ => ?_
  have hs : ((Equiv.Perm.sign g : ℤ) : ℝ) * ((Equiv.Perm.sign g : ℤ) : ℝ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  rw [Equiv.coe_mulLeft, Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul, ← mul_assoc,
    ← mul_assoc, hs, one_mul]
  rfl

/-- Property: for a propagator that changes sign under the exchange of the two points, the product
of the propagators does not depend on the directions of the edges. -/
theorem edgeProduct_tails
    (hη : ∀ x y a b a' b', η (y, x) ![(b, a), (b', a')] = -η (x, y) ![(a, b), (a', b')])
    (D : Diagram V L) {T T' : Finset (HalfEdge V L)} (hT : D.IsEdgeDirection T)
    (hT' : D.IsEdgeDirection T') (p : V ⊕ L → EuclideanSpace ℝ (Fin 3))
    (w : HalfEdge V L → V ⊕ L → EuclideanSpace ℝ (Fin 3)) :
    edgeProduct η D T p w = edgeProduct η D T' p w := by
  have key : ∀ f : HalfEdge V L → ℝ, (∀ h, f (D.pair h) = f h) →
      ∏ h ∈ T, f h = ∏ h ∈ T', f h := by
    intro f hf
    refine Finset.prod_nbij' (fun h => if h ∈ T' then h else D.pair h)
      (fun h => if h ∈ T then h else D.pair h) ?_ ?_ ?_ ?_ ?_
    · intro h _
      split_ifs with h'
      · exact h'
      · exact (hT' _).2 (by rwa [D.pair_pair])
    · intro h _
      split_ifs with h'
      · exact h'
      · exact (hT _).2 (by rwa [D.pair_pair])
    · intro h hh
      by_cases h' : h ∈ T'
      · simp [h', hh]
      · simp [h', (hT h).1 hh]
    · intro h hh
      by_cases h' : h ∈ T
      · simp [h', hh]
      · simp [h', (hT' h).1 hh]
    · intro h _
      split_ifs
      · rfl
      · exact (hf h).symm
  have hc : (2 : ℝ) ^ T.card = 2 ^ T'.card := by
    simpa only [Finset.prod_const] using key (fun _ => 2) fun _ => rfl
  rw [edgeProduct, edgeProduct, hc]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  refine key _ fun h => ?_
  rw [D.pair_pair, hη, apply_pair_swap, neg_neg]

/-- Property: a bijection of the half-edges over a map of the vertices renames the positions and the
vectors in the product of the propagators. -/
theorem edgeProduct_map {e : HalfEdge V L ≃ HalfEdge V' L'} {φ : V ⊕ L → V' ⊕ L'}
    (hφ : ∀ h, vertexOf (e h) = φ (vertexOf h)) (D : Diagram V L) (T : Finset (HalfEdge V L))
    (p : V' ⊕ L' → EuclideanSpace ℝ (Fin 3))
    (w : HalfEdge V' L' → V' ⊕ L' → EuclideanSpace ℝ (Fin 3)) :
    edgeProduct η (D.map e) (T.map e.toEmbedding) p w =
      edgeProduct η D T (p ∘ φ) fun h => w (e h) ∘ φ := by
  simp only [edgeProduct, Finset.card_map]
  congr 1
  refine Fintype.sum_equiv e.symm.permCongr _ _ fun σ => ?_
  rw [Finset.prod_map]
  refine congrArg₂ (· * ·) (by simp [Equiv.Perm.sign_permCongr])
    (Finset.prod_congr rfl fun h _ => ?_)
  simp [hφ, Equiv.permCongr_def]

end Product

/-! ### Knots -/

/-- Property: for a diagram on one circle the configurations are those of its graph on the knot. -/
theorem configurationSpace_knot {t s : ℕ} (G : Diagram (Fin t) (Fin s)) (h : G.IsLegLinked)
    (γ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    configurationSpace (G.toTangleDiagram h) (fun _ => γ) = G.knotConfigurationDomain γ := by
  ext x
  exact and_congr_right fun _ => and_congr_left fun _ => ⟨fun H => H (), fun H _ => H⟩

/-- Property: for a diagram on one circle and the form of Gauss the form on the configurations is
that of its graph on the knot. -/
theorem configurationForm_knot {t s : ℕ} (G : Diagram (Fin t) (Fin s)) (h : G.IsLegLinked)
    (T : Finset (HalfEdge (Fin t) (Fin s))) (γ : ℝ → EuclideanSpace ℝ (Fin 3))
    (x : (Fin s → ℝ) × (Fin t → EuclideanSpace ℝ (Fin 3))) :
    configurationForm gaussForm (G.toTangleDiagram h) T (fun _ => γ) x =
      G.knotConfigurationDensity T γ x :=
  edgeProduct_gaussForm G _ _ _

/-- Property: for a diagram on one circle and the form of Gauss the integral is the configuration
space integral of its graph on the knot. -/
theorem integral_knot {t s : ℕ} (G : Diagram (Fin t) (Fin s)) (h : G.IsLegLinked)
    (γ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    integral gaussForm (G.toTangleDiagram h) G.edgeTails (fun _ => γ) =
      G.knotConfigurationIntegral γ := by
  show ∫ x in configurationSpace (G.toTangleDiagram h) fun _ => γ, _ = _
  rw [configurationSpace_knot]
  exact integral_congr_ae (Filter.Eventually.of_forall (configurationForm_knot G h _ γ))

/-! ### One chord between two components -/

/-- The diagram with one chord, from the circle `i` to the circle `j`. -/
abbrev chordBetween {m : ℕ} (i j : Fin m) : TangleDiagram (Fin m) where
  V := Fin 0
  L := Fin 2
  graph := singleChord
  legs s := (if s = i then [0] else []) ++ if s = j then [1] else []
  legs_nodup s := by split_ifs <;> simp
  legs_disjoint s t h := by
    rw [List.disjoint_left]
    intro a ha ha'
    have hs : a = 0 ∧ s = i ∨ a = 1 ∧ s = j := by split_ifs at ha <;> simp_all
    have ht : a = 0 ∧ t = i ∨ a = 1 ∧ t = j := by split_ifs at ha' <;> simp_all
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ht with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
      simp_all
  legs_cover l := by
    fin_cases l
    · exact ⟨i, by simp⟩
    · exact ⟨j, by simp⟩
  linked_leg v := v.elim0

theorem site_chordBetween {m : ℕ} (i j : Fin m) :
    (chordBetween i j).site 0 = i ∧ (chordBetween i j).site 1 = j :=
  ⟨(chordBetween i j).site_eq_of_mem (show (0 : Fin 2) ∈ _ ++ _ by simp),
    (chordBetween i j).site_eq_of_mem (show (1 : Fin 2) ∈ _ ++ _ by simp)⟩

theorem configurationSpace_chordBetween {m : ℕ} {i j : Fin m} (hij : i ≠ j)
    {γ : Fin m → ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ∀ u v, γ i u ≠ γ j v) :
    configurationSpace (chordBetween i j) γ =
      {x | ∀ l, x.1 l ∈ Set.Ico 0 (2 * Real.pi)} := by
  obtain ⟨h0, h1⟩ := site_chordBetween i j
  ext x
  refine ⟨fun h => h.1, fun h => ⟨h, fun s => ⟨_, List.IsRotated.refl _, ?_⟩, ?_⟩⟩
  · show List.Pairwise _ ((if s = i then [0] else []) ++ if s = j then [1] else [])
    split_ifs with hi hj
    · exact absurd (hi.symm.trans hj) hij
    all_goals simp
  · rintro (v | a) (w | b) e
    · exact v.elim0
    · exact v.elim0
    · exact w.elim0
    · change γ ((chordBetween i j).site a) (x.1 a) = γ ((chordBetween i j).site b) (x.1 b) at e
      change Fin 2 at a b
      fin_cases a <;> fin_cases b
      · rfl
      · simp only [Fin.zero_eta, Fin.mk_one, h0, h1] at e
        exact absurd e (hγ _ _)
      · simp only [Fin.zero_eta, Fin.mk_one, h0, h1] at e
        exact absurd e.symm (hγ _ _)
      · rfl

/-- Value: for one chord the form on the configurations is the propagator at the two points, on the
velocities of the two curves. -/
theorem configurationForm_chordBetween {m : ℕ} (i j : Fin m)
    (η : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →
      (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ)
    (γ : Fin m → ℝ → EuclideanSpace ℝ (Fin 3))
    (x : (Fin 2 → ℝ) × (Fin 0 → EuclideanSpace ℝ (Fin 3))) :
    configurationForm η (chordBetween i j) {Sum.inr 0} γ x =
      η (γ i (x.1 0), γ j (x.1 1)) ![(deriv (γ i) (x.1 0), 0), (0, deriv (γ j) (x.1 1))] := by
  obtain ⟨h0, h1⟩ := site_chordBetween i j
  refine (edgeProduct_singleChord η _ _).trans ?_
  simp only [vertexPoint, Sum.elim_inr, h0, h1, Pi.single_eq_same]
  rw [Pi.single_eq_of_ne (by decide), Pi.single_eq_of_ne (by decide)]

/-- Value: the integral of one chord between two disjoint curves is the double integral of the
propagator over the two curves. -/
theorem integral_chordBetween {m : ℕ} {i j : Fin m} (hij : i ≠ j)
    (η : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →
      (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ)
    {γ : Fin m → ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ∀ u v, γ i u ≠ γ j v) :
    integral η (chordBetween i j) {Sum.inr 0} γ =
      ∫ z in Set.Ico 0 (2 * Real.pi) ×ˢ Set.Ico 0 (2 * Real.pi),
        η (γ i z.1, γ j z.2) ![(deriv (γ i) z.1, 0), (0, deriv (γ j) z.2)] := by
  let π₂ : (Fin 2 → ℝ) × (Fin 0 → EuclideanSpace ℝ (Fin 3)) → ℝ × ℝ := fun c => (c.1 0, c.1 1)
  have hpt : IsProbabilityMeasure (volume : Measure (Fin 0 → EuclideanSpace ℝ (Fin 3))) :=
    ⟨by simp [volume_pi]⟩
  have hπ : MeasurePreserving π₂ volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp
      (measurePreserving_fst (μ := (volume : Measure (Fin 2 → ℝ)))
        (ν := (volume : Measure (Fin 0 → EuclideanSpace ℝ (Fin 3)))))
  have hemb : MeasurableEmbedding π₂ :=
    ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl (Fin 2 → ℝ))
        (MeasurableEquiv.ofUniqueOfUnique (Fin 0 → EuclideanSpace ℝ (Fin 3)) PUnit.{1})).trans
      (MeasurableEquiv.prodPUnit.trans MeasurableEquiv.finTwoArrow)).measurableEmbedding
  have hS : {x : (Fin 2 → ℝ) × (Fin 0 → EuclideanSpace ℝ (Fin 3)) |
      ∀ l, x.1 l ∈ Set.Ico 0 (2 * Real.pi)} =
      π₂ ⁻¹' (Set.Ico 0 (2 * Real.pi) ×ˢ Set.Ico 0 (2 * Real.pi)) := by
    ext x
    exact Fin.forall_fin_two
  rw [← hπ.setIntegral_preimage_emb hemb, ← hS]
  show ∫ x in configurationSpace (chordBetween i j) γ, _ = _
  rw [configurationSpace_chordBetween hij hγ]
  exact integral_congr_ae (Filter.Eventually.of_forall (configurationForm_chordBetween i j η γ))

/-- Property: the integral of one chord between two components of a link is their linking
number. -/
theorem integral_chordBetween_eq_linkingNumber {m : ℕ}
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) {i j : Fin m} (hij : i ≠ j) :
    integral gaussForm (chordBetween i j) {Sum.inr 0} L = L.linkingNumber i j := by
  have hne : ∀ u v, L i u ≠ L j v := fun u v e => hij (L.injective e).1
  have hi : ContDiff ℝ 1 (L i) := (L.contDiff i).of_le ENat.LEInfty.out
  have hj : ContDiff ℝ 1 (L j) := (L.contDiff j).of_le ENat.LEInfty.out
  set F : ℝ × ℝ → ℝ := fun z =>
    gaussForm (L i z.1, L j z.2) ![(deriv (L i) z.1, 0), (0, deriv (L j) z.2)] with hF
  have hFdet : ∀ z, F z = (4 * Real.pi)⁻¹ *
      (Matrix.det (Matrix.of ![⇑(L i z.1 - L j z.2), ⇑(deriv (L i) z.1), ⇑(deriv (L j) z.2)]) /
        ‖L i z.1 - L j z.2‖ ^ 3) := by
    intro z
    show gaussForm (L i z.1, L j z.2) ![(deriv (L i) z.1, 0), (0, deriv (L j) z.2)] = _
    rw [gaussForm_apply, solidAngleForm_det, norm_sub_rev, Matrix.det_fin_three]
    simp
    ring
  have hcont : Continuous F := by
    have h1 : Continuous (L i) := hi.continuous
    have h2 : Continuous (L j) := hj.continuous
    have h3 : Continuous (deriv (L i)) := hi.continuous_deriv le_rfl
    have h4 : Continuous (deriv (L j)) := hj.continuous_deriv le_rfl
    rw [funext hFdet]
    refine continuous_const.mul (Continuous.div₀ ?_ (by fun_prop) fun z =>
      pow_ne_zero 3 (norm_ne_zero_iff.2 (sub_ne_zero.2 (hne _ _))))
    simp only [Matrix.det_fin_three]
    simp
    fun_prop
  have hint : IntegrableOn F (Set.Ico 0 (2 * Real.pi) ×ˢ Set.Ico 0 (2 * Real.pi))
      (volume.prod volume) :=
    (hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self)
  obtain ⟨k, hk⟩ := L.exists_int_linkingIntegral hij
  rw [integral_chordBetween hij _ hne, Measure.volume_eq_prod, setIntegral_prod _ hint]
  have h2 : ∫ u in Set.Ico 0 (2 * Real.pi), ∫ v in Set.Ico 0 (2 * Real.pi), F (u, v) =
      (4 * Real.pi)⁻¹ * Knot.linkingIntegral (L i) (L j) := by
    simp only [hFdet, integral_const_mul, ← Knot.integral_det_eq_linkingIntegral]
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
    simp only [intervalIntegral.integral_of_le Real.two_pi_pos.le, integral_Ico_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
  rw [h2, Knot.Link.linkingNumber, if_neg hij, Knot.curveLinkingNumber, hk]
  have h4 : (4 * Real.pi) ≠ 0 := by positivity
  rw [mul_div_cancel_left₀ _ h4, round_intCast, inv_mul_cancel_left₀ h4]

/-- Value: the integral of one chord between the components of the Hopf link is `-1`. -/
theorem integral_hopfLink :
    integral gaussForm (chordBetween 0 1) {Sum.inr 0} Knot.hopfLink = -1 := by
  rw [integral_chordBetween_eq_linkingNumber Knot.hopfLink (by decide), Knot.Link.linkingNumber,
    if_neg (by decide), Knot.curveLinkingNumber, Knot.linkingIntegral_hopfLink (by decide),
    neg_div, div_self (by positivity)]
  norm_num

/-! ### General diagrams -/

variable {S : Type}

/-- Property: a leg is at the point of its parameter on the curve of its circle. -/
theorem vertexPoint_leg (D : TangleDiagram S) (γ : S → ℝ → EuclideanSpace ℝ (Fin 3))
    (x : (D.L → ℝ) × (D.V → EuclideanSpace ℝ (Fin 3))) {s : S} {l : D.L} (h : l ∈ D.legs s) :
    vertexPoint D γ x (Sum.inr l) = γ s (x.1 l) := by
  rw [vertexPoint, Sum.elim_inr, D.site_eq_of_mem h]

/-- Property: the parameters of the legs lie in one period. -/
theorem lt_of_mem_configurationSpace {D : TangleDiagram S}
    {γ : S → ℝ → EuclideanSpace ℝ (Fin 3)} {x : (D.L → ℝ) × (D.V → EuclideanSpace ℝ (Fin 3))}
    (h : x ∈ configurationSpace D γ) (l : D.L) : x.1 l < 2 * Real.pi :=
  (h.1 l).2

/-- Not an example: three legs that follow each other on a circle cannot be placed in the opposite
cyclic order. -/
theorem notMem_configurationSpace_of_legs {D : TangleDiagram S} {s : S} {a b c : D.L}
    (h : D.legs s = [a, b, c]) (γ : S → ℝ → EuclideanSpace ℝ (Fin 3))
    {x : (D.L → ℝ) × (D.V → EuclideanSpace ℝ (Fin 3))} (hac : x.1 a < x.1 c)
    (hcb : x.1 c < x.1 b) : x ∉ configurationSpace D γ := by
  rintro ⟨-, H, -⟩
  obtain ⟨r, hr, hp⟩ := H s
  rw [h, ← List.mem_cyclicPermutations_iff] at hr
  have hr' : r = [a, b, c] ∨ r = [b, c, a] ∨ r = [c, a, b] := by
    simpa [List.cyclicPermutations] using hr
  rcases hr' with rfl | rfl | rfl <;> simp only [List.pairwise_cons, List.mem_cons] at hp
  · exact lt_asymm hcb (hp.2.1 c (Or.inl rfl))
  · exact lt_asymm hcb (hp.1 c (Or.inl rfl))
  · exact lt_asymm hac (hp.1 a (Or.inl rfl))

/-- Not an example: two vertices cannot have the same point. -/
theorem notMem_configurationSpace_of_eq {D : TangleDiagram S}
    (γ : S → ℝ → EuclideanSpace ℝ (Fin 3)) {x : (D.L → ℝ) × (D.V → EuclideanSpace ℝ (Fin 3))}
    {v w : D.V} (hvw : v ≠ w) (h : x.2 v = x.2 w) : x ∉ configurationSpace D γ :=
  fun H => hvw (Sum.inl_injective (H.2.2 (a₁ := Sum.inl v) (a₂ := Sum.inl w) h))

/-- Value: the integral of the empty diagram is one. -/
theorem integral_empty (η : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →
      (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ)
    (D : TangleDiagram S) [IsEmpty D.V] [IsEmpty D.L] (γ : S → ℝ → EuclideanSpace ℝ (Fin 3)) :
    integral η D ∅ γ = 1 := by
  have h1 : IsProbabilityMeasure (volume : Measure (D.L → ℝ)) := ⟨by simp [volume_pi]⟩
  have h2 : IsProbabilityMeasure (volume : Measure (D.V → EuclideanSpace ℝ (Fin 3))) :=
    ⟨by simp [volume_pi]⟩
  have hdom : configurationSpace D γ = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ⟨isEmptyElim, fun s => ⟨[], ?_, List.Pairwise.nil⟩,
      fun a => ?_⟩
    · rw [show D.legs s = [] from List.eq_nil_iff_forall_not_mem.2 fun l _ => isEmptyElim l]
    · rcases a with v | l
      · exact isEmptyElim v
      · exact isEmptyElim l
  have hform : ∀ x, configurationForm η D ∅ γ x = 1 := fun x => by
    simp [configurationForm, edgeProduct, HalfEdge]
  show ∫ x in configurationSpace D γ, _ = _
  rw [hdom, Measure.restrict_univ]
  simp only [hform]
  simp [Measure.volume_eq_prod]

/-- A bijection of the half-edges carries directions of edges to directions of edges. -/
theorem isEdgeDirection_map {V L V' L' : Type*} (e : HalfEdge V L ≃ HalfEdge V' L') {D : Diagram V L}
    {T : Finset (HalfEdge V L)} (hT : D.IsEdgeDirection T) :
    (D.map e).IsEdgeDirection (T.map e.toEmbedding) := by
  intro h
  obtain ⟨h, rfl⟩ := e.surjective h
  simpa [map_pair_apply] using hT h

variable {η : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →
    (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ}

/-- Property: for a propagator that changes sign under the exchange of the two points, the
configuration space integral does not depend on the directions of the edges. -/
theorem integral_tails
    (hη : ∀ x y a b a' b', η (y, x) ![(b, a), (b', a')] = -η (x, y) ![(a, b), (a', b')])
    (D : TangleDiagram S) {T T' : Finset (HalfEdge D.V D.L)} (hT : D.graph.IsEdgeDirection T)
    (hT' : D.graph.IsEdgeDirection T') (γ : S → ℝ → EuclideanSpace ℝ (Fin 3)) :
    integral η D T γ = integral η D T' γ :=
  integral_congr_ae (Filter.Eventually.of_forall fun _ => edgeProduct_tails hη _ hT hT' _ _)

/-- Property: a reversed vertex changes the sign of the configuration space integral. -/
theorem integral_swapSlots
    (hη : ∀ x y a b a' b', η (y, x) ![(b, a), (b', a')] = -η (x, y) ![(a, b), (a', b')])
    (D : TangleDiagram S) (v : D.V) {i j : Fin 3} (hij : i ≠ j) {T : Finset (HalfEdge D.V D.L)}
    (hT : D.graph.IsEdgeDirection T) {T' : Finset (HalfEdge D.V D.L)}
    (hT' : (D.swapSlots v i j).graph.IsEdgeDirection T')
    (γ : S → ℝ → EuclideanSpace ℝ (Fin 3)) :
    integral η (D.swapSlots v i j) T' γ = -integral η D T γ := by
  set g : Equiv.Perm (HalfEdge D.V D.L) := Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)) with hg
  have hv : ∀ h, vertexOf (g h) = vertexOf h := by
    intro h
    rw [hg, Equiv.swap_apply_def]
    split_ifs with h1 h2
    · rw [h1]; rfl
    · rw [h2]; rfl
    · rfl
  refine (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)).trans (integral_neg _)
  refine (edgeProduct_tails hη _ hT' (isEdgeDirection_map g hT) _ _).trans ?_
  refine (edgeProduct_map (φ := id) (e := g) hv D.graph T _ _).trans ?_
  refine (edgeProduct_perm D.graph T _ _ g).trans ?_
  rw [hg, Equiv.Perm.sign_swap (by simpa using hij)]
  simp
  rfl

/-- Property: identified diagrams have equal configuration space integrals. -/
theorem integral_iso
    (hη : ∀ x y a b a' b', η (y, x) ![(b, a), (b', a')] = -η (x, y) ![(a, b), (a', b')])
    {D E : TangleDiagram S} (h : TangleDiagram.Iso (fun _ => SiteKind.circle) D E)
    {T : Finset (HalfEdge D.V D.L)} (hT : D.graph.IsEdgeDirection T)
    {T' : Finset (HalfEdge E.V E.L)} (hT' : E.graph.IsEdgeDirection T')
    (γ : S → ℝ → EuclideanSpace ℝ (Fin 3)) :
    integral η E T' γ = integral η D T γ := by
  obtain ⟨f, g, hG, hl⟩ := h
  have hsite := TangleDiagram.site_of_iso g hl
  set e := Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g with he
  have hv : ∀ h, vertexOf (e h) = Sum.map f g (vertexOf h) := by
    rintro (⟨v, i⟩ | l) <;> rfl
  let R : (E.L → ℝ) × (E.V → EuclideanSpace ℝ (Fin 3)) ≃ᵐ
      (D.L → ℝ) × (D.V → EuclideanSpace ℝ (Fin 3)) :=
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) g.symm).prodCongr
      (MeasurableEquiv.piCongrLeft (fun _ => EuclideanSpace ℝ (Fin 3)) f.symm)
  have hR : MeasurePreserving R :=
    (volume_measurePreserving_piCongrLeft (fun _ => ℝ) g.symm).prod
      (volume_measurePreserving_piCongrLeft (fun _ => EuclideanSpace ℝ (Fin 3)) f.symm)
  have h1 : ∀ c l, (R c).1 l = c.1 (g l) := fun c l => by
    show (MeasurableEquiv.piCongrLeft (fun _ => ℝ) g.symm) c.1 l = _
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  have h2 : ∀ c v, (R c).2 v = c.2 (f v) := fun c v => by
    show (MeasurableEquiv.piCongrLeft (fun _ => EuclideanSpace ℝ (Fin 3)) f.symm) c.2 v = _
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  have hp : ∀ c, vertexPoint E γ c ∘ Sum.map f g = vertexPoint D γ (R c) := fun c => by
    funext a
    rcases a with v | l
    · exact (h2 c v).symm
    · show γ (E.site (g l)) (c.1 (g l)) = γ (D.site l) ((R c).1 l)
      rw [hsite, h1]
  have hdom : configurationSpace E γ = R ⁻¹' configurationSpace D γ := by
    ext c
    refine and_congr ?_ (and_congr (forall_congr' fun s => ?_) ?_)
    · exact ⟨fun H l => by rw [h1]; exact H _, fun H l => by
        have := H (g.symm l)
        rwa [h1, g.apply_symm_apply] at this⟩
    · have hs : (E.legs s).IsRotated ((D.legs s).map g) := hl s
      constructor
      · rintro ⟨r, hr, hp⟩
        refine ⟨r.map g.symm, ?_, ?_⟩
        · have := (hr.trans hs).map g.symm
          simpa [List.map_map] using this
        · exact List.pairwise_map.2 (hp.imp fun h => by simpa [h1] using h)
      · rintro ⟨r, hr, hp⟩
        exact ⟨r.map g, (hr.map g).trans hs.symm,
          List.pairwise_map.2 (hp.imp fun h => by simpa [h1] using h)⟩
    · rw [← hp]
      exact ((Equiv.sumCongr f g).injective_comp _).symm
  refine (integral_tails hη E hT' (T' := T.map e.toEmbedding)
    (by rw [hG]; exact isEdgeDirection_map e hT) γ).trans ?_
  show ∫ c in configurationSpace E γ, _ = ∫ x in configurationSpace D γ, _
  rw [hdom, ← hR.setIntegral_preimage_emb R.measurableEmbedding]
  refine integral_congr_ae (Filter.Eventually.of_forall fun c => ?_)
  show edgeProduct η E.graph _ _ _ = edgeProduct η D.graph T _ _
  rw [hG, edgeProduct_map hv, hp]
  congr 1
  funext a b
  rcases a with ⟨v, i⟩ | l <;> rcases b with w | m <;>
    simp [he, Pi.single_apply, hsite, h1]

end Published2.LinkIntegral.IntegralSanity
