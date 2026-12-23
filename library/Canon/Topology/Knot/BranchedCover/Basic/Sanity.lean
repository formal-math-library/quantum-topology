import Canon.Lemmas.Bordism.Covering.Charts
import Canon.Lemmas.BranchedCover.GreatCircleCover
import Canon.Lemmas.BranchedCover.HopfLink
import Canon.Lemmas.BranchedCover.SmoothLink
import Canon.Lemmas.Supplements.BranchedCover.AddedCircles
import Canon.Lemmas.Supplements.BranchedCover.TrefoilCover
import Canon.Lemmas.Knot.BorromeanRings
import Canon.Lemmas.Knot.CarrierComponents
import Canon.Lemmas.Knot.WildKnot
import Canon.Lemmas.FurtherNotions.BranchedCover.DegenerateCover
import Canon.Lemmas.FurtherNotions.BranchedCover.MeetingCircles
import Canon.Lemmas.SpineCalculus.QHExamples.Circles
import Canon.Lemmas.Topology.FiniteUnionComponents
import Canon.QuantumHyperbolic.DTriangulation
import Canon.Topology.BranchedCover.Basic.Sanity
import Canon.Topology.Knot.BranchedCover.Basic
import Canon.Knot.Tame.Sanity
import Canon.Lemmas.BranchedCover.TameLink
import Canon.Lemmas.BranchedCover.ThreeFold.CubicModel
import Canon.Lemmas.BranchedCover.ThreeFold.FinishMonodromy
import Canon.Lemmas.BranchedCover.ThreeFold.SmoothCurves
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Knot.TorusKnotCurve
import Canon.Lemmas.Links3.Covering.FoxCompletion
import Canon.Lemmas.FurtherNotions.BranchedCover.ClosedManifold
import Canon.Lemmas.FurtherNotions.BranchedCover.Compactification
import Canon.Models.FurtherNotions.BranchedCover.TrefoilCover

/-!
# Tests for links of the 3-sphere and branched coverings over them

**Links.**  The components of a link are knots, that is smoothly embedded circles, and there are
finitely many of them; every set with such components is a link.  Links are tame.  The Hopf link,
the Borromean rings and the trefoil are links.  A wild knot, a square, two great circles that meet,
and a point are none.

**Branched coverings.**  Each covering of the complement of a link with finitely many sheets has one
compactification that is a branched covering over the link.  It is a closed 3-manifold, and the
added points form circles that cover the link.  Conversely, each closed 3-manifold that arises from
the covering in this way is the branched covering.  The examples are the double covering of the
3-sphere over the unknot and an irregular covering with three sheets over the trefoil.  Each of the
other maps lacks one property of a branched covering.
-/

namespace Supplements.LinkCoverTests

open Set Topology Metric FurtherNotions FurtherNotions.DegenerateCover Sphere3
open scoped Manifold ContDiff

/-- The 3-sphere, the unit sphere of `ℝ⁴ = ℂ²`. -/
abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The first complex coordinate of a point of the 3-sphere. -/
def fst (x : S3) : ℂ := ⟨x.1 0, x.1 1⟩

/-- The second complex coordinate of a point of the 3-sphere. -/
def snd (x : S3) : ℂ := ⟨x.1 2, x.1 3⟩

/-- The **unknot**, a great circle. -/
def unknot : Set S3 := {x | snd x = 0}

/-- The **trefoil**, the curve of the points `(z², z³) / √2` with `|z| = 1`. -/
def trefoil : Set S3 := {x | ∃ z : Circle, fst x = z ^ 2 / √2 ∧ snd x = z ^ 3 / √2}

/-- The **Borromean rings**.  Each of the three curves lies in one of the spheres `x i = 0`, and its
height `x 3` goes up and down twice around the axis. -/
def borromeanRings : Set S3 := {x | ∃ (i : Fin 3) (r θ : ℝ), 0 < r ∧ x.1 i.castSucc = 0 ∧
  x.1 (i + 1).castSucc = r * Real.cos θ ∧ x.1 (i + 2).castSucc = r * Real.sin θ ∧
    x.1 3 = -Real.cos (2 * θ) / 3}

/-- A point of the 3-sphere is determined by its complex coordinates. -/
theorem ext_of_coord {x y : S3} (h : fst x = fst y) (h' : snd x = snd y) : x = y :=
  ext_coord (congrArg Complex.re h) (congrArg Complex.im h) (congrArg Complex.re h')
    (congrArg Complex.im h')

theorem unknot_eq : unknot = greatCircle := by
  ext x
  exact Complex.ext_iff

theorem trefoil_eq : trefoil = range Knot.SphereTrefoil.curve :=
  Knot.SphereTrefoil.range_curve_eq_setOf.symm

theorem borromeanRings_eq : borromeanRings = Knot.borromeanRings.carrier := by
  ext x
  rw [Knot.mem_carrier_borromeanRings_iff]
  have hx := sum_sq_eq_one x
  constructor
  · rintro ⟨i, r, θ, hr, h0, h1, h2, h3⟩
    have hθ : ∀ {a b c : ℝ}, a ^ 2 + b ^ 2 + c ^ 2 + x.1 3 ^ 2 = 1 → a = 0 → b = r * Real.cos θ →
        c = r * Real.sin θ → r = Knot.borromeanRadius θ := by
      rintro _ _ _ h rfl rfl rfl
      have hd := Knot.borromeanRadius_sq_add θ
      rw [show Knot.borromeanHeight θ = x.1 3 from h3.symm] at hd
      refine (sq_eq_sq₀ hr.le (Knot.borromeanRadius_pos θ).le).1 ?_
      linear_combination h - hd - r ^ 2 * Real.sin_sq_add_cos_sq θ
    refine ⟨i, θ, ?_⟩
    fin_cases i
    · obtain rfl := hθ hx h0 h1 h2
      ext j
      fin_cases j
      exacts [h0, h1, h2, h3]
    · obtain rfl := hθ (a := x.1 1) (b := x.1 2) (c := x.1 0) (by linarith) h0 h1 h2
      ext j
      fin_cases j
      exacts [h2, h0, h1, h3]
    · obtain rfl := hθ (a := x.1 2) (b := x.1 0) (c := x.1 1) (by linarith) h0 h1 h2
      ext j
      fin_cases j
      exacts [h1, h2, h0, h3]
  · rintro ⟨i, θ, h⟩
    refine ⟨i, Knot.borromeanRadius θ, θ, Knot.borromeanRadius_pos θ, ?_⟩
    rw [h]
    fin_cases i <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-! ### Links -/

section Link

variable {L : Set S3}

/-- **The links are the unions of finitely many disjoint knots**, the smoothly embedded circles. -/
theorem isClassicalLink_iff_iUnion : IsClassicalLink L ↔
    ∃ (n : ℕ) (K : Fin n → Knot.Link (𝓡 3) S3 1),
      (Pairwise fun i j => Disjoint (K i).carrier (K j).carrier) ∧ ⋃ i, (K i).carrier = L := by
  constructor
  · rintro ⟨n, K, rfl⟩
    have h : ∀ i, (K.component i).carrier = range (K i) := fun i =>
      (iUnion_const _ : ⋃ _ : Fin 1, range (K i) = _)
    exact ⟨n, K.component, fun i j hij => by simpa only [h] using K.pairwise_disjoint_range hij,
      iUnion_congr h⟩
  · rintro ⟨n, K, hd, rfl⟩
    exact ⟨n, .ofKnots K hd, Knot.Link.carrier_ofKnots K hd⟩

/-- **Links are tame**: they are the unions of finitely many disjoint tame knots. -/
theorem exists_isTame (hL : IsClassicalLink L) :
    ∃ (n : ℕ) (K : Fin n → Set S3), (Pairwise fun i j => Disjoint (K i) (K j)) ∧
      (∀ i, Knot.IsTame (K i)) ∧ ⋃ i, K i = L := by
  obtain ⟨n, K, rfl⟩ := hL
  exact ⟨n, fun i => range (K i), K.pairwise_disjoint_range, K.isTame_range, rfl⟩

/-- Links are tame links in the sense of `QuantumHyperbolic.IsTameLink`. -/
theorem isTameLink (hL : IsClassicalLink L) : QuantumHyperbolic.IsTameLink L := by
  obtain ⟨n, K, hd, ht, hU⟩ := exists_isTame hL
  exact ⟨n, K, hd, hU, ht⟩

/-- **The components of a link** are knots, and there are finitely many of them. -/
theorem isClassicalLink_iff_components : IsClassicalLink L ↔
    Finite (ConnectedComponents L) ∧
      ∀ x ∈ L, ∃ K : Knot.Link (𝓡 3) S3 1, K.carrier = connectedComponentIn L x := by
  constructor
  · rintro ⟨n, K, rfl⟩
    have hcl := fun i => (K.isCompact_range i).isClosed
    obtain ⟨e⟩ := FinitePieces.nonempty_connectedComponents_equiv K.isConnected_range hcl
      K.pairwise_disjoint_range
    refine ⟨.of_equiv _ e.symm, fun x hx => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact ⟨K.component i, (iUnion_const _).trans (connectedComponentIn_iUnion_eq_of_pairwise_disjoint
      K.isConnected_range hcl K.pairwise_disjoint_range hi).symm⟩
  · rintro ⟨hf, hK⟩
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (ConnectedComponents L)
    choose g hg using ConnectedComponents.surjective_coe (α := L)
    choose K hK using hK
    refine isClassicalLink_iff_iUnion.2 ⟨n, fun i => K _ (g (e.symm i)).2, fun i j hij => ?_, ?_⟩
    · simp only [hK]
      rw [connectedComponentIn_eq_image (g _).2, connectedComponentIn_eq_image (g _).2,
        disjoint_image_iff Subtype.val_injective]
      refine connectedComponent_disjoint fun h => hij (e.symm.injective ?_)
      rw [← hg (e.symm i), ← hg (e.symm j)]
      exact ConnectedComponents.coe_eq_coe.2 h
    · simp only [hK]
      refine (iUnion_subset fun i => connectedComponentIn_subset _ _).antisymm fun x hx =>
        mem_iUnion.2 ⟨e (⟨x, hx⟩ : L), ?_⟩
      rw [e.symm_apply_apply, connectedComponentIn_eq_image (g _).2]
      refine ⟨⟨x, hx⟩, ?_, rfl⟩
      rw [ConnectedComponents.coe_eq_coe.1 (hg (⟨x, hx⟩ : L))]
      exact mem_connectedComponent

/-- The empty set is the link without components. -/
theorem isClassicalLink_empty : IsClassicalLink (∅ : Set S3) :=
  BranchedCover.isClassicalLink_empty

/-- The **Hopf link**, two great circles, is a link. -/
theorem isClassicalLink_hopf : IsClassicalLink {x : S3 | fst x = 0 ∨ snd x = 0} := by
  convert FurtherNotions.isClassicalLink_hopf using 1
  ext x
  exact or_congr Complex.ext_iff Complex.ext_iff

/-- The Borromean rings are a link with three components. -/
theorem isClassicalLink_borromeanRings : IsClassicalLink borromeanRings ∧
    Nat.card (ConnectedComponents borromeanRings) = 3 := by
  rw [borromeanRings_eq]
  exact ⟨Knot.borromeanRings.isClassicalLink_carrier,
    Knot.borromeanRings.card_connectedComponents_carrier⟩

/-- The trefoil is a link.  It is knotted: no homeomorphism of the 3-sphere carries it to the
unknot. -/
theorem isClassicalLink_trefoil : IsClassicalLink trefoil ∧
    ¬ ∃ h : S3 ≃ₜ S3, h '' trefoil = unknot := by
  rw [trefoil_eq, unknot_eq]
  exact ⟨⟨1, _, TrefoilCover.range_curve_eq_carrier.symm⟩,
    Knot.SphereTrefoil.not_exists_homeomorph_image_range_curve⟩

/-- A link is closed. -/
theorem isClosed (hL : IsClassicalLink L) : IsClosed L := by
  obtain ⟨n, K, -, ht, rfl⟩ := exists_isTame hL
  exact TameLink.isClosed_iUnion ht

/-- The complement of a link is connected and dense. -/
theorem isConnected_compl (hL : IsClassicalLink L) : IsConnected Lᶜ ∧ Dense Lᶜ := by
  obtain ⟨n, K, hd, ht, rfl⟩ := exists_isTame hL
  exact ⟨TameLink.isConnected_compl hd ht, TameLink.dense_compl hd ht⟩

/-- A link that is connected is a knot. -/
theorem isClassicalLink_iff_of_isConnected (hc : IsConnected L) :
    IsClassicalLink L ↔ ∃ K : Knot.Link (𝓡 3) S3 1, K.carrier = L := by
  refine ⟨fun hL => ?_, fun ⟨K, hK⟩ => ⟨1, K, hK⟩⟩
  obtain ⟨x, hx⟩ := hc.nonempty
  have h := (isClassicalLink_iff_components.1 hL).2 x hx
  rwa [hc.isPreconnected.connectedComponentIn hx] at h

/-- A link that is connected is a tame knot. -/
theorem isTame_of_isConnected (hc : IsConnected L) (hL : IsClassicalLink L) : Knot.IsTame L := by
  obtain ⟨K, rfl⟩ := (isClassicalLink_iff_of_isConnected hc).1 hL
  exact (congrArg Knot.IsTame (iSup_unique (f := fun i => range (K i)))).mpr (K.isTame_range 0)

/-- **A wild knot**, a chain of trefoils that shrink to a point, is an embedded circle and no
link. -/
theorem exists_wildKnot : ∃ γ : Circle → S3, IsEmbedding γ ∧ ¬ IsClassicalLink (range γ) :=
  ⟨_, Knot.WildKnot.isEmbedding_curve, fun h => Knot.WildKnot.not_isTame_range_curve
    (isTame_of_isConnected (isConnected_range Knot.WildKnot.isEmbedding_curve.continuous) h)⟩

/-- **A square**, a closed curve of four arcs of great circles, is a tame knot and no link: the
curves of a link are smooth and have no corners. -/
theorem isTame_and_not_isClassicalLink_square :
    Knot.IsTame {x : S3 | x.1 2 = 0 ∧ 0 < x.1 3 ∧ max |x.1 0| |x.1 1| = x.1 3 / 4} ∧
      ¬ IsClassicalLink {x : S3 | x.1 2 = 0 ∧ 0 < x.1 3 ∧ max |x.1 0| |x.1 1| = x.1 3 / 4} := by
  refine ⟨Knot.isTame_sphereSquare, ?_⟩
  rintro ⟨n, K, hK⟩
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  -- the corner `(a, a, 0, 4 a)`
  obtain ⟨a, ha, ha2⟩ : ∃ a : ℝ, 0 < a ∧ a ^ 2 = 1 / 18 :=
    ⟨√(1 / 18), by positivity, Real.sq_sqrt (by positivity)⟩
  have hc : (⟨!₂[a, a, 0, 4 * a], by
      rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
      simp only [Matrix.cons_val]
      linear_combination 18 * ha2⟩ : S3) ∈ K.carrier := by
    rw [hK]
    exact ⟨rfl, by simpa using ha, by simp [ha.le]⟩
  obtain ⟨i, t, ht⟩ := mem_iUnion.1 hc
  let γ : ℝ → EuclideanSpace ℝ (Fin 4) := fun s => K i s
  have hm : ∀ s, γ s 2 = 0 ∧ 0 < γ s 3 ∧ max |γ s 0| |γ s 1| = γ s 3 / 4 := fun s =>
    hK.subset (mem_iUnion.2 ⟨i, s, rfl⟩)
  have hγ : γ t = !₂[a, a, 0, 4 * a] := congrArg Subtype.val ht
  have hd : ∀ j, HasDerivAt (fun s => γ s j) (deriv γ t j) t := fun j =>
    (EuclideanSpace.proj j : _ →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
      ((K.contDiff_coe_sphere i).differentiable (by simp) t).hasDerivAt
  -- the velocity vanishes at the corner
  have h2 : deriv γ t 2 = 0 := (hd 2).unique (by simpa [hm] using hasDerivAt_const t (0 : ℝ))
  have h3 : ∀ j, (∀ s, γ s j ≤ γ s 3 / 4) → γ t j = γ t 3 / 4 → deriv γ t 3 / 4 - deriv γ t j = 0 :=
    fun j h h' => IsLocalMin.hasDerivAt_eq_zero (f := fun s => γ s 3 / 4 - γ s j)
      (.of_forall fun s => by simpa [h'] using h s) (((hd 3).div_const 4).sub (hd j))
  have h0 := h3 0 (fun s => (le_abs_self _).trans ((le_max_left _ _).trans (hm s).2.2.le))
    (by simp [hγ])
  have h1 := h3 1 (fun s => (le_abs_self _).trans ((le_max_right _ _).trans (hm s).2.2.le))
    (by simp [hγ])
  have hn : HasDerivAt (fun s => γ s 0 ^ 2 + γ s 1 ^ 2 + γ s 2 ^ 2 + γ s 3 ^ 2) _ t :=
    ((((hd 0).pow 2).add ((hd 1).pow 2)).add ((hd 2).pow 2)).add ((hd 3).pow 2)
  have hn1 : ∀ s, γ s 0 ^ 2 + γ s 1 ^ 2 + γ s 2 ^ 2 + γ s 3 ^ 2 = 1 := fun s => by
    have h := mem_sphere_zero_iff_norm.1 (K i s).2
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_four] at h
    exact h
  have h4 := hn.unique (by simpa only [hn1] using hasDerivAt_const t (1 : ℝ))
  simp [hγ, h2] at h4
  refine Manifold.deriv_coe_ne_zero_of_mfderiv_sphere_ne_zero
    (((K.contMDiff i).mdifferentiable (by simp)) t) (K.mfderiv_ne_zero i t) ?_
  have h5 : deriv γ t 3 = 0 := (mul_eq_zero.1 (show a * deriv γ t 3 = 0 by
    linear_combination (h4 + 2 * a * h0 + 2 * a * h1) / 9)).resolve_left ha.ne'
  rw [h5, zero_div, zero_sub, neg_eq_zero] at h0 h1
  ext j
  fin_cases j
  exacts [h0, h1, h2, h5]

/-- The sets of `IsClassicalKnot` are the subsets of the 3-sphere that are homeomorphic to the
circle. -/
theorem isClassicalKnot_iff : IsClassicalKnot L ↔ Nonempty (Circle ≃ₜ L) := by
  refine ⟨fun ⟨γ, hγ, h⟩ => h ▸ ⟨hγ.toHomeomorph⟩, fun ⟨e⟩ =>
    ⟨Subtype.val ∘ e, IsEmbedding.subtypeVal.comp e.isEmbedding, ?_⟩⟩
  rw [range_comp, e.surjective.range_eq, image_univ, Subtype.range_coe]

/-- The tame knots satisfy `IsClassicalKnot`, and so does a wild knot. -/
theorem isClassicalKnot_of_isTame : (∀ K : Set S3, Knot.IsTame K → IsClassicalKnot K) ∧
    ∃ K : Set S3, IsClassicalKnot K ∧ ¬ Knot.IsTame K :=
  ⟨fun _ => MeetingCircles.exists_isEmbedding, _, ⟨_, Knot.WildKnot.isEmbedding_curve, rfl⟩,
    Knot.WildKnot.not_isTame_range_curve⟩

/-- **The components are disjoint**: two great circles that meet are no link. -/
theorem not_isClassicalLink_meeting :
    ¬ IsClassicalLink {x : S3 | x.1 3 = 0 ∧ (x.1 1 = 0 ∨ x.1 2 = 0)} := fun h =>
  MeetingCircles.not_isTame_meeting (isTame_of_isConnected MeetingCircles.isConnected_meeting h)

/-- A point is no link. -/
theorem not_isClassicalLink_singleton (x : S3) : ¬ IsClassicalLink {x} := fun h => by
  obtain ⟨γ, hγ, hx⟩ := MeetingCircles.exists_isEmbedding
    (isTame_of_isConnected isConnected_singleton h)
  have h1 : ∀ z, γ z = x := fun z => hx.subset (mem_range_self z)
  have h2 := congrArg Subtype.val (hγ.injective ((h1 1).trans (h1 (-1)).symm))
  norm_num at h2

end Link

/-! ### Branched coverings -/

section Cover

variable {L : Set S3} {M : Type*} [TopologicalSpace M] {p : M → S3}

/-- **The branched coverings over a link** are the closed 3-manifolds that arise from a covering of
the complement of the link when circles that cover the link are added. -/
theorem iff_closedManifold : IsBranchedCoveringOverLink L p ↔
    IsClassicalLink L ∧ CompactSpace M ∧ T2Space M ∧
      Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 3)) M) ∧ Continuous p ∧
        IsCoveringMapOn p Lᶜ ∧ IsCoveringMap (L.restrictPreimage p) := by
  refine ⟨fun h => ⟨h.isClassicalLink, ?_⟩, fun ⟨hL, h⟩ => ?_⟩
  · obtain ⟨n, K, hd, ht, rfl⟩ := exists_isTame h.isClassicalLink
    exact (AddedCircles.isBranchedCoveringOverLink_iff hd ht h.isClassicalLink).1 h
  · obtain ⟨n, K, hd, ht, rfl⟩ := exists_isTame hL
    exact (AddedCircles.isBranchedCoveringOverLink_iff hd ht hL).2 h

/-- The branched coverings over a link are the branched coverings in the sense of Fox that are
compact Hausdorff spaces. -/
theorem iff_isBranchedCovering [Nonempty M] : IsBranchedCoveringOverLink L p ↔
    IsClassicalLink L ∧ CompactSpace M ∧ T2Space M ∧ IsBranchedCovering p L := by
  refine ⟨fun h => ⟨h.isClassicalLink, ?_⟩, fun ⟨hL, h⟩ => ?_⟩
  · obtain ⟨n, K, hd, ht, rfl⟩ := exists_isTame h.isClassicalLink
    exact (BranchedCoveringSanity.overLink_iff hd ht h.isClassicalLink).1 h
  · obtain ⟨n, K, hd, ht, rfl⟩ := exists_isTame hL
    exact (BranchedCoveringSanity.overLink_iff hd ht hL).2 h

universe u

/-- **The compactification exists**: every covering of the complement of a link with finitely many
sheets is the part off the link of a branched covering over the link. -/
theorem exists_compactification (hL : IsClassicalLink L) {X : Type u} [TopologicalSpace X]
    {q : X → ↥Lᶜ} (hq : IsCoveringMap q) (hs : Function.Surjective q)
    (hfin : ∀ y, (q ⁻¹' {y}).Finite) :
    ∃ (M : Type u) (_ : TopologicalSpace M) (p : M → S3), IsBranchedCoveringOverLink L p ∧
      ∃ e : X ≃ₜ p ⁻¹' Lᶜ, ∀ x, p (e x) = q x := by
  obtain ⟨n, K, hd, ht, rfl⟩ := exists_isTame hL
  exact exists_isBranchedCoveringOverLink hd ht hL hq hs hfin

open Published3.FoxCompletion in
/-- A branched covering over a link is the completion, after Fox, of its part off the link. -/
theorem exists_homeomorph_foxCompletion {X : Type*} [TopologicalSpace X] {q : X → S3}
    (h : IsBranchedCoveringOverLink L p) (e : X ≃ₜ p ⁻¹' Lᶜ) (he : ∀ x, p (e x) = q x) :
    ∃ f : M ≃ₜ Published3.FoxCompletion q, (∀ y, proj q (f y) = p y) ∧ ∀ x, f (e x) = of q x := by
  obtain rfl : (fun x => p (e x)) = q := funext he
  have := h.compactSpace
  have := h.t2Space
  let i : X → M := fun x => e x
  have hi : IsEmbedding i := IsEmbedding.subtypeVal.comp e.isEmbedding
  have hr : range i = p ⁻¹' Lᶜ := by
    rw [show i = Subtype.val ∘ e from rfl, range_comp, e.surjective.range_eq, image_univ,
      Subtype.range_coe]
  have h1 : ∀ V : Set M, IsConnected (i ⁻¹' V) ↔ IsConnected (V ∩ p ⁻¹' Lᶜ) := fun V => by
    rw [← hr, ← image_preimage_eq_inter_range]
    exact and_congr image_nonempty.symm hi.isInducing.isPreconnected_image.symm
  refine exists_homeomorph (i := i) h.continuous.isProperMap h.spread hi.continuous
    (by rw [DenseRange, hr]; exact h.dense_preimage_compl) fun y => ?_
  simp only [h1]
  by_cases hy : p y ∈ L
  · exact h.hasBasis_nhds y hy
  · refine ⟨fun N => ⟨fun hN => ?_, fun ⟨V, ⟨hV, hyV, _⟩, hVN⟩ =>
      Filter.mem_of_superset (hV.mem_nhds hyV) hVN⟩⟩
    obtain ⟨U, ⟨hU, hyU⟩, hUN⟩ := (h.spread y).mem_iff.1 (Filter.inter_mem hN
      (((isClosed h.isClassicalLink).isOpen_compl.preimage h.continuous).mem_nhds hy))
    refine ⟨_, ⟨isOpen_connectedComponentIn h.spread y hU, mem_connectedComponentIn hyU, ?_⟩,
      hUN.trans inter_subset_left⟩
    rw [inter_eq_left.2 (hUN.trans inter_subset_right)]
    exact ⟨⟨y, mem_connectedComponentIn hyU⟩, isPreconnected_connectedComponentIn⟩

/-- **The compactification is canonical**: a homeomorphism between the parts off the link of two
branched coverings that lies over the identity extends to the points over the link. -/
theorem exists_homeomorph {M' : Type*} [TopologicalSpace M'] {p' : M' → S3}
    (h : IsBranchedCoveringOverLink L p) (h' : IsBranchedCoveringOverLink L p')
    (φ : p ⁻¹' Lᶜ ≃ₜ p' ⁻¹' Lᶜ) (hφ : ∀ z, p' (φ z) = p z) :
    ∃ Φ : M ≃ₜ M', p' ∘ Φ = p ∧ ∀ z : p ⁻¹' Lᶜ, Φ z = φ z := by
  obtain ⟨f, hf, hfe⟩ := exists_homeomorph_foxCompletion (q := fun x : p ⁻¹' Lᶜ => p x) h (.refl _)
    fun _ => rfl
  obtain ⟨f', hf', hfe'⟩ := exists_homeomorph_foxCompletion h' φ hφ
  refine ⟨f.trans f'.symm, funext fun x => ?_, fun x => ?_⟩
  · rw [Function.comp_apply, ← hf', ← hf, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
  · exact f'.symm_apply_eq.2 ((hfe x).trans (hfe' x).symm)

/-- A branched covering is regular exactly when it is a normal covering off the link. -/
theorem isRegularBranchedCoveringOverLink_iff : IsRegularBranchedCoveringOverLink L p ↔
    IsBranchedCoveringOverLink L p ∧ IsNormalCovering (Lᶜ.restrictPreimage p) := by
  refine ⟨fun h => ⟨h.1, h.isCoveringMapOn.isCoveringMap_restrictPreimage, fun x y hxy => ?_⟩,
    fun ⟨h, hn⟩ => ⟨h, fun x y hx hxy => ?_⟩⟩
  · obtain ⟨f, hf, hfx⟩ := h.exists_deck x y x.2 (congrArg Subtype.val hxy)
    exact ⟨f.subtype fun z => by rw [mem_preimage, mem_preimage, ← congrFun hf z]; rfl,
      funext fun z => Subtype.ext (congrFun hf z), Subtype.ext hfx⟩
  · obtain ⟨f, hf, hfx⟩ := hn.exists_deck ⟨x, hx⟩ ⟨y, (hxy ▸ hx : p y ∉ L)⟩ (Subtype.ext hxy)
    obtain ⟨g, hg, hgf⟩ := exists_homeomorph h h f fun z => congrArg Subtype.val (congrFun hf z)
    exact ⟨g, hg, (hgf ⟨x, hx⟩).trans (congrArg Subtype.val hfx)⟩

/-- The covering off the link has finitely many sheets. -/
theorem finite_preimage (h : IsBranchedCoveringOverLink L p) {y : S3} (hy : y ∉ L) :
    (p ⁻¹' {y}).Finite :=
  have := h.compactSpace
  AddedCircles.finite_preimage h.continuous (h.isCoveringMapOn y hy).discreteTopology_fiber

/-- **The points over the link form circles.** -/
theorem exists_circles (h : IsBranchedCoveringOverLink L p) :
    ∃ m : ℕ, Nonempty (Fin m × Circle ≃ₜ p ⁻¹' L) := by
  obtain ⟨n, K, hd, ht, rfl⟩ := exists_isTame h.isClassicalLink
  exact exists_homeomorph_preimage_of_isTame hd ht h

/-- **The map is a local diffeomorphism off the link**, for the smooth structure of the covering. -/
theorem exists_isLocalDiffeomorph (h : IsBranchedCoveringOverLink L p) :
    ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) ↥(p ⁻¹' Lᶜ),
      IsManifold (𝓡 3) ∞ ↥(p ⁻¹' Lᶜ) ∧
        IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ fun x : ↥(p ⁻¹' Lᶜ) => p x := by
  have hp : IsLocalHomeomorph fun x : ↥(p ⁻¹' Lᶜ) => p x :=
    isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.2 (h.isCoveringMapOn.isLocalHomeomorphOn.comp
      ((isClosed h.isClassicalLink).isOpen_compl.preimage
        h.continuous).isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn
          fun x _ => x.2)
  exact ⟨hp.pullbackChartedSpace, hp.isManifold_pullbackChartedSpace (𝓡 3) ∞,
    hp.isLocalDiffeomorph_pullbackChartedSpace (𝓡 3) ∞⟩

/-! #### Examples -/

/-- **The double covering over the unknot**, `(z, w) ↦ (z, w² / |w|)` in complex coordinates, is a
branched covering, and it is regular. -/
theorem exists_double_cover : ∃ p : S3 → S3,
    (∀ x, fst (p x) = fst x ∧ snd (p x) = snd x ^ 2 / ‖snd x‖) ∧
      IsRegularBranchedCoveringOverLink unknot p := by
  rw [unknot_eq]
  exact ⟨polarCover, fun x => ⟨rfl, BranchedCover.polarDouble_eq_div _⟩,
    isBranchedCoveringOverLink_polarCover, fun x y _ hxy =>
      ((polarCover_eq_iff x y).1 hxy).elim (fun h => ⟨.refl _, rfl, h.symm⟩) fun h =>
        ⟨⟨⟨halfTurn, halfTurn, halfTurn_halfTurn, halfTurn_halfTurn⟩, continuous_halfTurn,
          continuous_halfTurn⟩, funext fun _ => ((polarCover_eq_iff _ _).2 (.inr rfl)).symm,
            h.symm⟩⟩

/-- **An irregular covering over the trefoil.**  The 3-sphere is a covering of itself with three
sheets that is branched over the trefoil.  Two of the sheets are joined over each point of the
trefoil, and the covering is not regular. -/
theorem exists_trefoil_cover : ∃ p : S3 → S3, IsBranchedCoveringOverLink trefoil p ∧
    ¬ IsRegularBranchedCoveringOverLink trefoil p ∧
      (∀ y ∉ trefoil, (p ⁻¹' {y}).ncard = 3) ∧ ∀ y ∈ trefoil, (p ⁻¹' {y}).ncard = 2 := by
  rw [trefoil_eq, TrefoilCover.range_curve_eq_carrier]
  exact TrefoilCover.exists_sphere_cover

/-- The identity of the 3-sphere is a branched covering over each link, without branching. -/
theorem id_iff : (IsBranchedCoveringOverLink L fun x : S3 => x) ↔ IsClassicalLink L := by
  refine ⟨fun h => h.isClassicalLink, fun hL => ?_⟩
  obtain ⟨n, K, hd, ht, rfl⟩ := exists_isTame hL
  exact TameLink.isBranchedCoveringOverLink_id hd ht hL

/-! #### Maps that lack one property -/

/-- The identity is no branched covering over a point: the branch set has to be a link. -/
theorem not_id_singleton (x : S3) : ¬ IsBranchedCoveringOverLink {x} fun y : S3 => y := fun h =>
  not_isClassicalLink_singleton x h.isClassicalLink

/-- The double covering over the unknot is branched: it is no covering off the empty link. -/
theorem not_double_cover_empty {p : S3 → S3}
    (hp : ∀ x, fst (p x) = fst x ∧ snd (p x) = snd x ^ 2 / ‖snd x‖) :
    ¬ IsBranchedCoveringOverLink ∅ p := fun h => by
  obtain rfl : p = polarCover := funext fun x => ext_of_coord (hp x).1
    ((hp x).2.trans (BranchedCover.polarDouble_eq_div _).symm)
  obtain ⟨e, he, hp⟩ := h.isCoveringMapOn.isLocalHomeomorphOn pole (notMem_empty _)
  have hN := e.open_source.mem_nhds he
  obtain ⟨x, hx, hxL⟩ := mem_closure_iff_nhds.1 (dense_compl_greatCircle pole) _
    (Filter.inter_mem hN (continuous_halfTurn.continuousAt.preimage_mem_nhds
      (by rwa [(halfTurn_eq_self_iff pole).2 pole_mem])))
  exact hxL ((halfTurn_eq_self_iff x).1 (e.injOn hx.2 hx.1
    (hp ▸ ((polarCover_eq_iff _ _).2 (.inr rfl)).symm)))

/-- **Two copies of the 3-sphere glued along the unknot** are no branched covering over it.  The
neighbourhoods of the glued points fall apart. -/
theorem not_glued : ¬ IsBranchedCoveringOverLink unknot
    fun q : {q : S3 × ℝ // |q.2| = √(q.1.1 2 ^ 2 + q.1.1 3 ^ 2)} => q.1.1 := fun h => by
  rw [unknot_eq] at h
  obtain ⟨q, hq⟩ := Glued.surjective_proj pole
  have hqc : Glued.proj q ∈ greatCircle := hq ▸ pole_mem
  obtain ⟨V, hV, hqV, hVc⟩ := (h.hasBasis_nhds q hqc).ex_mem
  exact Glued.not_isConnected hqc (hV.mem_nhds hqV) hVc

/-- **A solid torus** that is collapsed to the 3-sphere by `(z, u) ↦ (z, √(1 - |z|²) u)` is no
branched covering: a torus lies over the unknot. -/
theorem not_solidTorus {p : closedBall (0 : ℂ) 1 × Circle → S3}
    (hp : ∀ z u, fst (p (z, u)) = z ∧ snd (p (z, u)) = √(1 - ‖(z : ℂ)‖ ^ 2) * u) :
    ¬ IsBranchedCoveringOverLink unknot p := fun h => by
  obtain rfl : p = blownProj := funext fun q => ext_of_coord (hp q.1 q.2).1
    ((hp q.1 q.2).2.trans (Complex.ext (Complex.re_ofReal_mul _ _) (Complex.im_ofReal_mul _ _)))
  rw [unknot_eq] at h
  obtain ⟨q, hq⟩ := surjective_blownProj pole
  exact not_hasBasis_blownProj (hq ▸ pole_mem) (h.spread q)

/-- **No point is doubled**: if the open sets of `M` are the preimages of the open sets of the
3-sphere, then the branched covering is one-to-one. -/
theorem injective_of_isInducing {M : Type} [TopologicalSpace M] {p : M → S3}
    (h : IsBranchedCoveringOverLink L p) (hp : IsInducing p) : Function.Injective p :=
  have := h.t2Space
  hp.injective

/-- **Infinitely many copies** of the 3-sphere are no branched covering. -/
theorem not_infinite : ¬ IsBranchedCoveringOverLink unknot fun q : S3 × ℕ => q.1 := fun h => by
  have := h.compactSpace
  have := (Prod.snd_surjective (α := S3) (h := ⟨pole⟩) (β := ℕ)).compactSpace continuous_snd
  have : Finite ℕ := finite_of_compact_of_discrete
  exact not_finite ℕ

end Cover

end Supplements.LinkCoverTests
