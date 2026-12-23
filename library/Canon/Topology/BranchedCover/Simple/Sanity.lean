import Canon.Topology.BranchedCover.Simple
import Canon.Lemmas.BranchedCover.DoubledCover
import Canon.Lemmas.BranchedCover.QuadrupleCover
import Canon.Lemmas.BranchedCover.SmoothLink
import Canon.Lemmas.BranchedCover.ThreeFold.Connect
import Canon.Lemmas.BranchedCover.ThreeFold.CubicModel
import Canon.Lemmas.BranchedCover.ThreeFold.FinishMonodromy
import Canon.Lemmas.BranchedCover.ThreeFold.Samples
import Canon.Lemmas.BranchedCover.ThreeFold.SmoothCurves
import Canon.Lemmas.BranchedCover.TrefoilCubic
import Canon.Lemmas.Knot.GreatCircleGroup
import Canon.Lemmas.Knot.TubeTransfer
import Canon.Lemmas.Topology.BranchedCover.GreatCircleMeridian
import Canon.Lemmas.Topology.BranchedCover.Simple
import Canon.Lemmas.Topology.BranchedCover.TubeMeridian
import Canon.Lemmas.BranchedCover.FlatChartShrink
import Canon.Lemmas.BranchedCover.TameLink

/-!
# Tests for meridians and simple branched coverings

* The loop `s ↦ (exp (2 π i s), 0)` is a meridian of the axis of `ℂ × ℝ`; meridians are stable
  under inversion, conjugation and change of base point.
* In a tubular neighbourhood of a link of the 3-sphere, the boundary circles of the discs are
  meridians of the link.
* The meridians of the great circle are exactly the two generators of its group.
* The trivial class and the square of a meridian are not meridians of the axis or of the great
  circle, and the empty set has no meridian with a point on it.
* The covering `(z, w) ↦ (z, w² / |w|)` of the 3-sphere is simple over the great circle; the
  identity, the two disjoint copies and the cyclic covering with four sheets, branched coverings
  over it, are not.
* The double covering of the complement of the great circle, with nothing over the circle, is not.
* The identity is simple over the empty link, and so are any number of copies of the 3-sphere.  A
  simple branched covering is branched over each point of its link, so over all components.
* The covering `(z, θ) ↦ (z³ - 3 z, θ)` of the 3-sphere, with three sheets over two circles, is
  simple and irregular; so is a covering over a knot that is not trivial, made from it by a twist
  that joins the two circles.
* The roots of a family of cubics form a simple covering with three sheets over the trefoil.
-/

namespace SimpleBranchedCoverSanity

open Set Topology Manifold3
open scoped Manifold

noncomputable section

variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X] {p : M → X} {B : Set X}
  {x : ↥Bᶜ} {g : FundamentalGroup ↥Bᶜ x}

/-- The axis of `ℂ × ℝ`. -/
abbrev axis : Set (ℂ × ℝ) := {q | q.1 = 0}

/-- The circle around the axis is a meridian of it. -/
theorem axisCircle_isMeridian (y : ↥axisᶜ) (m : Path y y)
    (hm : ∀ s : unitInterval,
      (m s : ℂ × ℝ) = (Complex.exp (2 * Real.pi * (s : ℝ) * Complex.I), 0)) :
    IsMeridianAt axis (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk m)) :=
  ⟨OpenPartialHomeomorph.refl _, y, m, Path.refl _, rfl, fun _ _ => Iff.rfl, hm,
    FundamentalGroup.fundamentalGroupMulEquivOfPath_refl _⟩

/-- The axis has a meridian. -/
theorem axis_exists_isMeridian :
    ∃ (x : ↥axisᶜ) (g : FundamentalGroup ↥axisᶜ x), IsMeridianAt axis g :=
  IsMeridianAt.exists_of_chart (OpenPartialHomeomorph.refl _) rfl fun _ _ => Iff.rfl

/-- The inverse of a meridian is a meridian. -/
theorem isMeridian_inv (h : IsMeridianAt B g) : IsMeridianAt B g⁻¹ :=
  h.inv

/-- Conjugates of meridians are meridians. -/
theorem isMeridian_conj (h : IsMeridianAt B g) (a : FundamentalGroup ↥Bᶜ x) :
    IsMeridianAt B (a * g * a⁻¹) :=
  h.conj a

/-- Meridians are carried to meridians by changes of base point. -/
theorem isMeridian_path (h : IsMeridianAt B g) {z : ↥Bᶜ} (δ : Path x z) :
    IsMeridianAt B (FundamentalGroup.fundamentalGroupMulEquivOfPath δ g) :=
  h.map_path δ

/-- When `B` is the branch set of a double covering, neither the trivial class nor the square of
a meridian is a meridian. -/
theorem not_isMeridian_one_sq (hp : IsDoubleBranchedCover p B) :
    ¬ IsMeridianAt B (1 : FundamentalGroup ↥Bᶜ x) ∧
      (IsMeridianAt B g → ¬ IsMeridianAt B (g * g)) := by
  classical
  have hq := BranchedCover.isCoveringMap_restrictPreimage hp
  have key : ∀ h : FundamentalGroup ↥Bᶜ x, hq.monodromyPerm x h = 1 → ¬ IsMeridianAt B h := by
    intro h h1 hh
    obtain ⟨a, b, hab, hs⟩ := hp.isSwap_monodromy hq hh
    rw [h1] at hs
    exact hab (by simpa using congrArg (fun σ : Equiv.Perm _ => σ a) hs)
  refine ⟨key 1 (map_one _), fun hg => key _ ?_⟩
  obtain ⟨a, b, -, hs⟩ := hp.isSwap_monodromy hq hg
  rw [map_mul, hs, Equiv.swap_mul_self]

/-- The trivial class is not a meridian of the axis. -/
theorem axis_not_isMeridian_one (x : ↥axisᶜ) :
    ¬ IsMeridianAt axis (1 : FundamentalGroup ↥axisᶜ x) := by
  have hp : IsDoubleBranchedCover angleDoubling axis :=
    ⟨fun _ hx => BranchedCover.isEvenlyCovered_polarModel hx, fun b _ =>
      ⟨OpenPartialHomeomorph.refl _, OpenPartialHomeomorph.refl _, by simp, by simp, by simp,
        fun _ _ => rfl, fun _ _ => Iff.rfl⟩⟩
  exact (not_isMeridian_one_sq (g := 1) hp).1

/-- The trivial class is not a meridian of the great circle. -/
theorem greatCircle_not_isMeridian_one (x : ↥Sphere3.greatCircleᶜ) :
    ¬ IsMeridianAt Sphere3.greatCircle (1 : FundamentalGroup ↥Sphere3.greatCircleᶜ x) :=
  (not_isMeridian_one_sq (g := 1) BranchedCover.isDoubleBranchedCover_polarCover).1

/-- Every link of the 3-sphere has a tubular neighbourhood, and in each such neighbourhood the
boundary circle of the disc over a point of a component is a meridian of the link. -/
theorem tube_isMeridian {n : ℕ}
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    Nonempty (Knot.Tube L) ∧ ∀ (T : Knot.Tube L) (i : Fin n) (t : ℝ),
      ∃ (y : ↥L.carrierᶜ) (m : Path y y),
        (∀ s : unitInterval,
          (m s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
            T i (t, Complex.exp (2 * Real.pi * (s : ℝ) * Complex.I))) ∧
        IsMeridianAt L.carrier (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk m)) :=
  ⟨Knot.Tube.nonempty_sphere L, fun T i t => T.exists_isMeridianAt i t⟩

/-- The meridians of the great circle are the two generators of the group of the unknot: they go
once around the circle, in one sense or the other. -/
theorem greatCircle_isMeridian_iff {x : ↥Knot.SphereTube.greatCircle.carrierᶜ}
    (g : FundamentalGroup ↥Knot.SphereTube.greatCircle.carrierᶜ x) :
    IsMeridianAt Knot.SphereTube.greatCircle.carrier g ↔
      Knot.SphereTube.groupEquiv x g = Multiplicative.ofAdd 1 ∨
        Knot.SphereTube.groupEquiv x g = Multiplicative.ofAdd (-1) :=
  Knot.SphereTube.isMeridianAt_greatCircle_iff g

/-- The empty set has no meridian: a meridian goes around a point of the set. -/
theorem empty_not_isMeridian (x : ↥((∅ : Set X)ᶜ)) (g : FundamentalGroup ↥((∅ : Set X)ᶜ) x) :
    ¬ IsMeridianAt (∅ : Set X) g := by
  rintro ⟨e, y, m, γ, ht, hB, -, -⟩
  have h0 : e.symm ((0 : ℂ), (0 : ℝ)) ∈ e.source := e.map_target (ht ▸ mem_univ _)
  have h1 : (e (e.symm ((0 : ℂ), (0 : ℝ)))).1 = 0 := by
    rw [e.right_inv (ht ▸ mem_univ _)]
  exact (hB _ h0).2 h1

/-- The empty subset of `ℂ × ℝ` has no meridian. -/
theorem empty_plane_not_isMeridian (x : ↥((∅ : Set (ℂ × ℝ))ᶜ))
    (g : FundamentalGroup ↥((∅ : Set (ℂ × ℝ))ᶜ) x) : ¬ IsMeridianAt (∅ : Set (ℂ × ℝ)) g :=
  empty_not_isMeridian x g

/-- The great circle, as the image of a smooth knot. -/
abbrev circle : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  Knot.SphereTube.greatCircle.carrier

theorem circle_eq : circle = Sphere3.greatCircle :=
  Knot.SphereTube.carrier_greatCircle

theorem isDoubleBranchedCover_circle : IsDoubleBranchedCover Sphere3.polarCover circle :=
  circle_eq.symm ▸ BranchedCover.isDoubleBranchedCover_polarCover

/-- The great circle has a flat chart at each of its points. -/
theorem greatCircle_chart (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hy : y ∈ circle) :
    ∃ e : OpenPartialHomeomorph (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (ℂ × ℝ),
      y ∈ e.source ∧ e.target = univ ∧
        ∀ z ∈ e.source, z ∈ circle ↔ (e z).1 = 0 := by
  obtain ⟨x, rfl⟩ := Sphere3.polarCover_surjective y
  obtain ⟨e, e', hb, hs, -, hf, hB⟩ :=
    (BranchedCover.exists_charts_sq_iff_polarDouble Sphere3.polarCover circle _).2
      (isDoubleBranchedCover_circle.2 _ hy)
  exact e'.exists_univ_of_straighten hB hb hy

/-- The covering `(z, w) ↦ (z, w² / |w|)` of the 3-sphere is simple over the great circle. -/
theorem polarCover_isSimple :
    IsSimpleBranchedCovering Knot.SphereTube.greatCircle Sphere3.polarCover :=
  ⟨by rw [Knot.SphereTube.carrier_greatCircle]; exact Sphere3.isBranchedCoveringOverLink_polarCover,
    fun _ _ hg => isDoubleBranchedCover_circle.isSwap_monodromy _ hg⟩

theorem northPole_mem_greatCircle :
    (⟨!₂[1, 0, 0, 0], Sphere3.mem_sphere_of_sum_sq (by simp)⟩ :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ circle := by
  rw [circle_eq]
  simp [Sphere3.greatCircle]

/-- A branched covering over the great circle with one point over each point off it is not
simple. -/
theorem id_not_isSimple :
    IsBranchedCoveringOverLink circle
        (id : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → _) ∧
      ¬ IsSimpleBranchedCovering Knot.SphereTube.greatCircle
        (id : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → _) := by
  classical
  refine ⟨by rw [circle_eq]; exact Sphere3.isBranchedCoveringOverLink_id,
    fun h => ?_⟩
  obtain ⟨c, -, hct, hcB⟩ := greatCircle_chart _ northPole_mem_greatCircle
  obtain ⟨y, g, hg⟩ := IsMeridianAt.exists_of_chart c hct hcB
  obtain ⟨a, b, hab, -⟩ := h.isSwap y g hg
  refine hab (Subtype.ext (Subtype.ext ?_))
  exact (congrArg Subtype.val a.2).trans (congrArg Subtype.val b.2).symm

/-- The double covering of the complement of the great circle alone, with no point over the circle,
is not simple: its source is not compact. -/
theorem punctured_not_isSimple :
    ¬ IsSimpleBranchedCovering Knot.SphereTube.greatCircle
      (fun q : ↥(Sphere3.polarCover ⁻¹' circle)ᶜ => Sphere3.polarCover q) := by
  intro h
  have : PreconnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isPreconnected_iff_preconnectedSpace.1
      (isPreconnected_sphere (by simp [← Module.finrank_eq_rank]) 0 1)
  have ho : IsOpen (Sphere3.polarCover ⁻¹' circle)ᶜ :=
    ((BranchedCover.isClosed_of_isDoubleBranchedCover isDoubleBranchedCover_circle).preimage
      Sphere3.continuous_polarCover).isOpen_compl
  rcases isClopen_iff.1 ⟨(isCompact_iff_compactSpace.2 h.compactSpace).isClosed, ho⟩ with h0 | h1
  · obtain ⟨x, hx⟩ := Sphere3.isConnected_compl_greatCircle.nonempty
    obtain ⟨q, rfl⟩ := Sphere3.polarCover_surjective x
    exact (h0.subset (show q ∈ (Sphere3.polarCover ⁻¹' circle)ᶜ from circle_eq ▸ hx)).elim
  · obtain ⟨q, hq⟩ := Sphere3.polarCover_surjective _
    exact h1.superset (mem_univ q) (by rw [mem_preimage, hq]; exact northPole_mem_greatCircle)

/-- The identity of the 3-sphere is a simple branched covering over the empty link, which has no
meridians. -/
theorem id_isSimple_empty
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) :
    IsSimpleBranchedCovering L (id : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → _) where
  toIsBranchedCoveringOverLink :=
    TameLink.isBranchedCoveringOverLink_id (fun i => i.elim0) (fun i => i.elim0) ⟨0, L, rfl⟩
  isSwap x g hg := by
    have key : ∀ B : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), B = ∅ →
        ∀ (x : ↥Bᶜ) (g : FundamentalGroup ↥Bᶜ x), ¬ IsMeridianAt B g := by
      rintro _ rfl
      exact empty_not_isMeridian
    exact absurd hg (key _ (iUnion_of_empty _) x g)

/-- Any number of copies of the 3-sphere form a simple branched covering over the empty link: the
number of sheets is not bounded, and the covering space may be disconnected. -/
theorem copies_isSimple_empty
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) (k : ℕ) :
    IsSimpleBranchedCovering L
      (Prod.fst : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × Fin (k + 1) → _) where
  toIsBranchedCoveringOverLink := by
    have h := (id_isSimple_empty L).toIsBranchedCoveringOverLink
    have := Sphere3.locallyConnectedSpace_sphere
    refine BranchedCover.isBranchedCoveringOverLink_of_finite h.isClassicalLink continuous_fst
      Prod.fst_surjective (fun y => ?_) (fun y hy =>
        ((h.isCoveringMapOn y hy).comp_fst (J := Fin (k + 1))).to_isEvenlyCovered_preimage)
      fun x hx => ?_
    · exact ((finite_singleton y).prod finite_univ).subset fun q hq => ⟨hq, mem_univ _⟩
    · simp [Knot.Link.carrier] at hx
  isSwap x g hg := by
    obtain ⟨a, b, hab, -⟩ := (id_isSimple_empty L).isSwap x g hg
    exact absurd (Subtype.ext (a.2.trans b.2.symm)) hab

/-- A simple branched covering is branched over the whole link: it is not a covering over any point
of the link. -/
theorem not_isEvenlyCovered_of_isSimple {n : ℕ}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {p : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (h : IsSimpleBranchedCovering L p)
    {y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hy : y ∈ L.carrier) (I : Type*)
    [TopologicalSpace I] : ¬ IsEvenlyCovered p y I := by
  classical
  rintro ⟨-, U, hyU, hU, -, H, hH⟩
  obtain ⟨i, t, rfl⟩ : ∃ i t, L i t = y := by simpa [Knot.Link.carrier] using hy
  obtain ⟨T⟩ := Knot.Tube.nonempty_sphere L
  obtain ⟨φ, hφt, hφ, h0⟩ := T.exists_chart i t
  have hyφ : L i t ∈ φ.source := by
    rw [← T.core, ← h0]
    exact φ.map_target (hφt ▸ mem_univ _)
  obtain ⟨e, hsub, -, ht, hB⟩ := (φ.restrOpen U hU).exists_source_subset_of_straighten
    (fun z hz => hφ z hz.1) ⟨hyφ, hyU⟩ hy
  set c := e.toFlatChart ht hB
  have hc : ∀ s, (c.meridian s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ U := fun s => by
    rw [e.coe_toFlatChart_meridian ht hB]
    exact (hsub (e.map_target (ht ▸ mem_univ _))).2
  obtain ⟨a, b, hab, hs⟩ := h.isSwap _ _ ⟨e, c.base, c.meridian, Path.refl _, ht, hB,
    fun s => e.coe_toFlatChart_meridian ht hB s,
    FundamentalGroup.fundamentalGroupMulEquivOfPath_refl _⟩
  have hq := h.isCoveringMapOn.isCoveringMap_restrictPreimage
  have hpa : p a.1.1 = c.base := congrArg Subtype.val a.2
  have ha : p a.1.1 ∈ U := by
    rw [hpa, ← c.meridian.source]
    exact hc 0
  -- the lift in the sheet of `a` is closed
  let f : unitInterval → p ⁻¹' U := fun s => H.symm (⟨c.meridian s, hc s⟩, (H ⟨a.1.1, ha⟩).2)
  have hf : ∀ s, p (f s) = c.meridian s := fun s => by
    rw [← hH, H.apply_symm_apply]
  have hfa : ∀ s, c.meridian s = c.base → (f s : M) = a.1.1 := fun s hs => by
    have : f s = ⟨a.1.1, ha⟩ := by
      rw [Homeomorph.symm_apply_eq]
      exact Prod.ext (Subtype.ext
        (((congrArg Subtype.val hs).trans hpa.symm).trans (hH ⟨a.1.1, ha⟩).symm)) rfl
    rw [this]
  let γ : Path a.1 a.1 :=
    { toFun := fun s => ⟨f s, show p (f s) ∈ L.carrierᶜ from hf s ▸ (c.meridian s).2⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_subtype_val.comp (H.symm.continuous.comp ?_)) _
        exact ((continuous_subtype_val.comp c.meridian.continuous).subtype_mk _).prodMk
          continuous_const
      source' := Subtype.ext (hfa 0 c.meridian.source)
      target' := Subtype.ext (hfa 1 c.meridian.target) }
  have hfix : hq.monodromy (Path.Homotopic.Quotient.mk c.meridian) a = a := by
    refine hq.monodromy_eq_of_map_eq (Path.Homotopic.Quotient.mk γ) ?_
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun s => Subtype.ext (hf s)))
  have h1 := DFunLike.congr_fun hs a
  rw [Equiv.swap_apply_left] at h1
  exact hab (hfix.symm.trans h1)

/-- Two disjoint copies of that covering form a branched covering over the great circle which is
not simple: a meridian exchanges the four sheets in two pairs. -/
theorem doubled_not_isSimple :
    IsBranchedCoveringOverLink circle
        (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × Bool => Sphere3.polarCover q.1) ∧
      ¬ IsSimpleBranchedCovering Knot.SphereTube.greatCircle
        (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × Bool =>
          Sphere3.polarCover q.1) := by
  classical
  refine ⟨by rw [circle_eq]; exact
    BranchedCover.isBranchedCoveringOverLink_polarCover_bool, fun h => ?_⟩
  obtain ⟨e, -, ht, hB⟩ := greatCircle_chart _ northPole_mem_greatCircle
  set c := e.toFlatChart ht hB
  have hg : IsMeridianAt circle
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c.meridian)) :=
    ⟨e, c.base, c.meridian, Path.refl _, ht, hB, fun s => e.coe_toFlatChart_meridian ht hB s,
      FundamentalGroup.fundamentalGroupMulEquivOfPath_refl _⟩
  obtain ⟨a, b, -, hs⟩ := h.isSwap _ _ hg
  have hp := isDoubleBranchedCover_circle
  have hq := h.isCoveringMapOn.isCoveringMap_restrictPreimage
  -- the meridian moves every point, and keeps the copy
  have hmove : ∀ z,
      (hq.monodromyPerm c.base
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c.meridian)) z).1.1.2 = z.1.1.2 ∧
      hq.monodromyPerm c.base
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c.meridian)) z ≠ z := fun z => by
    set z₁ : circleᶜ.restrictPreimage Sphere3.polarCover ⁻¹' {c.base} :=
      ⟨⟨z.1.1.1, z.1.2⟩, Subtype.ext (congrArg Subtype.val z.2 :)⟩
    have h1 := BranchedCover.monodromy_comp_fst
      (BranchedCover.isCoveringMap_restrictPreimage hp) hq c.meridian z z₁ rfl
    refine ⟨(congrArg Prod.snd h1 :), fun h2 => ?_⟩
    refine BranchedCover.FlatChart.monodromy_meridian_ne hp c z₁ (Subtype.ext (Subtype.ext ?_))
    exact (congrArg Prod.fst h1).symm.trans (congrArg (fun w => w.1.1.1) h2)
  -- a third point: the point `a` in the other copy
  set z : circleᶜ.restrictPreimage
      (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × Bool => Sphere3.polarCover q.1) ⁻¹'
        {c.base} := ⟨⟨(a.1.1.1, !a.1.1.2), a.1.2⟩, Subtype.ext (congrArg Subtype.val a.2 :)⟩
  have hza : z ≠ a := fun h2 => by
    simpa [z] using congrArg (fun w => w.1.1.2) h2
  have hzb : z ≠ b := fun h2 => by
    have h3 := (hmove a).1
    rw [hs, @Equiv.swap_apply_left _ (_) a b, ← h2] at h3
    simp [z] at h3
  exact (hmove z).2 (by rw [hs]; exact @Equiv.swap_apply_of_ne_of_ne _ (_) a b z hza hzb)

/-- The cyclic covering with four sheets, `(z, w) ↦ (z, w⁴ / |w|³)`, is a branched covering over
the great circle which is not simple: a meridian fixes no sheet. -/
theorem quadruple_not_isSimple :
    IsBranchedCoveringOverLink circle (Sphere3.polarCover ∘ Sphere3.polarCover) ∧
      ¬ IsSimpleBranchedCovering Knot.SphereTube.greatCircle
        (Sphere3.polarCover ∘ Sphere3.polarCover) := by
  classical
  refine ⟨by rw [circle_eq]; exact Sphere3.isBranchedCoveringOverLink_polarCover_comp,
    fun h => ?_⟩
  obtain ⟨e, -, ht, hB⟩ := greatCircle_chart _ northPole_mem_greatCircle
  set c := e.toFlatChart ht hB
  have hg : IsMeridianAt circle
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c.meridian)) :=
    ⟨e, c.base, c.meridian, Path.refl _, ht, hB, fun s => e.coe_toFlatChart_meridian ht hB s,
      FundamentalGroup.fundamentalGroupMulEquivOfPath_refl _⟩
  obtain ⟨a, b, -, hs⟩ := h.isSwap _ _ hg
  have hq := h.isCoveringMapOn.isCoveringMap_restrictPreimage
  -- the meridian moves every point, as it does in the outer covering
  have hmove : ∀ z, hq.monodromyPerm c.base
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c.meridian)) z ≠ z :=
    BranchedCover.monodromyPerm_comp_ne Sphere3.continuous_polarCover
      (BranchedCover.isCoveringMap_restrictPreimage isDoubleBranchedCover_circle) hq c.meridian
      (BranchedCover.FlatChart.monodromy_meridian_ne isDoubleBranchedCover_circle c)
  -- two further points of the fibre, one of which is not `b`
  set u := Sphere3.polarCover a.1.1
  have hu : Sphere3.polarCover u = c.base := congrArg Subtype.val a.2
  have hoff : Sphere3.polarCover u ∉ Sphere3.greatCircle := by
    rw [hu, ← circle_eq]
    exact c.base.2
  have hne : Sphere3.halfTurn u ≠ u := fun hh => hoff
    ((Sphere3.polarCover_mem_greatCircle_iff u).2 ((Sphere3.halfTurn_eq_self_iff u).1 hh))
  have hna : Sphere3.halfTurn a.1.1 ≠ a.1.1 := fun hh => hoff
    ((Sphere3.polarCover_polarCover_mem_greatCircle_iff a.1.1).2
      ((Sphere3.halfTurn_eq_self_iff _).1 hh))
  obtain ⟨v, hv⟩ := Sphere3.polarCover_surjective (Sphere3.halfTurn u)
  have hturn : Sphere3.polarCover (Sphere3.halfTurn a.1.1) = u :=
    ((Sphere3.polarCover_eq_iff _ _).2 (Or.inr rfl)).symm
  have key : ∀ w, Sphere3.polarCover (Sphere3.polarCover w) = c.base →
      w ≠ a.1.1 → w ≠ b.1.1 → False := fun w hw hwa hwb => by
    set z : circleᶜ.restrictPreimage (Sphere3.polarCover ∘ Sphere3.polarCover) ⁻¹' {c.base} :=
      ⟨⟨w, show Sphere3.polarCover (Sphere3.polarCover w) ∈ circleᶜ from hw ▸ c.base.2⟩,
        Subtype.ext hw⟩
    refine hmove z ?_
    rw [hs]
    exact @Equiv.swap_apply_of_ne_of_ne _ (_) a b z (fun h3 => hwa (congrArg (·.1.1) h3))
      (fun h3 => hwb (congrArg (·.1.1) h3))
  by_cases hb : Sphere3.halfTurn a.1.1 = b.1.1
  · refine key v ?_ (fun hh => hne ?_) (fun hh => hne ?_)
    · rw [hv, ← (Sphere3.polarCover_eq_iff u _).2 (Or.inr rfl)]
      exact hu
    · rw [← hv, hh]
    · rw [← hv, hh, ← hb, hturn]
  · exact key _ (by rw [hturn]; exact hu) hna hb

/-- A covering of the 3-sphere by itself with three sheets, folded along one strand over each point
of a link, is simple and irregular: every permutation of the sheets is a monodromy. -/
theorem isSimple_of_isThreeFoldModel {n : ℕ}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hm : BranchedCover.IsThreeFoldModel p L.carrier) (hL : L.carrier.Nonempty) :
    ∃ h : IsSimpleBranchedCovering L p, IsConnected (p ⁻¹' L.carrierᶜ) ∧
      ∀ b : ↥L.carrierᶜ, Nat.card (L.carrierᶜ.restrictPreimage p ⁻¹' {b}) = 3 ∧
        Function.Surjective
          (h.isCoveringMapOn.isCoveringMap_restrictPreimage.monodromyPerm b) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3))
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3))
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    connectedSpace_iff_univ.2 Sphere3.isConnected_univ_sphere
  have hK : IsClosed L.carrier := L.isCompact_carrier.isClosed
  have hconn := hm.isConnected_preimage_compl hK
  let h : IsSimpleBranchedCovering L p :=
    { toIsBranchedCoveringOverLink := hm.isBranchedCoveringOverLink L.isClassicalLink_carrier
      isSwap := fun _ _ hg => hm.isSwap_monodromy _ hg }
  have hpc := ((hK.isOpen_compl.preimage hm.continuous).isConnected_iff_isPathConnected).1 hconn
  exact ⟨h, hconn, fun b => ⟨hm.card_fiber_restrictPreimage b,
    ((hm.monodromy_surjective_and_not_normal hL hpc
      h.isCoveringMapOn.isCoveringMap_restrictPreimage).1 b).1⟩⟩

/-- The covering `(z, θ) ↦ (z³ - 3 z, θ)` of the 3-sphere is simple over its two branch circles
and irregular: it has three sheets and every permutation of them is a monodromy. -/
theorem cubicCover_isSimple :
    ∃ (n : ℕ) (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
      (h : IsSimpleBranchedCovering L BranchedCover.cubicCover),
      L.carrier = BranchedCover.cubicBranch ∧
      IsConnected (BranchedCover.cubicCover ⁻¹' L.carrierᶜ) ∧
      ∀ b : ↥L.carrierᶜ,
        Nat.card (L.carrierᶜ.restrictPreimage BranchedCover.cubicCover ⁻¹' {b}) = 3 ∧
        Function.Surjective
          (h.isCoveringMapOn.isCoveringMap_restrictPreimage.monodromyPerm b) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨n, L, hL⟩ := BranchedCover.isSmoothCurves_cubicBranch.exists_link
  obtain ⟨h, hc, hb⟩ := isSimple_of_isThreeFoldModel
    (hL.symm ▸ BranchedCover.isThreeFoldModel_cubicCover)
    (hL.symm ▸ BranchedCover.cubicBranch_nonempty)
  exact ⟨n, L, h, hL, hc, hb⟩

/-- The 3-sphere is a simple and irregular branched covering of itself, with three sheets, over a
knot that is not trivial: its group is not commutative.  The two branch circles of the covering
above are joined by a twist. -/
theorem exists_isSimple_knot :
    ∃ (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsSimpleBranchedCovering K p ∧ IsConnected (p ⁻¹' K.carrierᶜ) ∧
      ∀ b : ↥K.carrierᶜ, Nat.card (K.carrierᶜ.restrictPreimage p ⁻¹' {b}) = 3 ∧
        ∃ g h : FundamentalGroup ↥K.carrierᶜ b, g * h ≠ h * g := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hcircle : ∀ w : ℂ, IsPreconnected (range fun θ : ℝ => BranchedCover.axisPoint (w, θ)) :=
    fun w => isPreconnected_range (BranchedCover.continuous_axisPoint.comp (by fun_prop))
  -- the segment at the angle `0` joins the two branch circles
  have hconn : IsConnected (BranchedCover.cubicBranch ∪
      ⋃ s ∈ ({((0 : ℝ), (1 : ℝ))} : Finset (ℝ × ℝ)), BranchedCover.sliceSegment s.1) := by
    refine ⟨BranchedCover.cubicBranch_nonempty.inl, ?_⟩
    rw [Finset.set_biUnion_singleton, BranchedCover.cubicBranch, union_assoc]
    refine (hcircle 2).union (BranchedCover.axisPoint (2, 0)) ⟨0, rfl⟩
      (.inr (BranchedCover.axisPoint_sideValue_mem_sliceSegment true 0)) ?_
    exact (hcircle (-2)).union (BranchedCover.axisPoint (-2, 0)) ⟨0, rfl⟩
      (BranchedCover.axisPoint_sideValue_mem_sliceSegment false 0)
      (BranchedCover.isPreconnected_sliceSegment 0)
  obtain ⟨p, B, hp, hB, hBc⟩ := BranchedCover.exists_isConnected_branchSet {(0, 1)}
    BranchedCover.isThreeFoldModel_cubicCover BranchedCover.isSmoothCurves_cubicBranch
    (fun s hs => by
      obtain rfl := Finset.mem_singleton.1 hs
      exact BranchedCover.isStandardSlice_cubicCover one_pos (by linarith [Real.pi_gt_three]))
    (by simp) hconn
  obtain ⟨K, rfl⟩ := hB.exists_knot hBc
  obtain ⟨h, hc, hb⟩ := isSimple_of_isThreeFoldModel hp hBc.nonempty
  refine ⟨K, p, h, hc, fun b => ⟨(hb b).1, ?_⟩⟩
  have : Finite (K.carrierᶜ.restrictPreimage p ⁻¹' {b}) :=
    Nat.finite_of_card_ne_zero (by rw [(hb b).1]; norm_num)
  let e := Finite.equivFinOfCardEq (hb b).1
  obtain ⟨g, hg⟩ := (hb b).2 (e.symm.permCongr (Equiv.swap 0 1))
  obtain ⟨k, hk⟩ := (hb b).2 (e.symm.permCongr (Equiv.swap 1 2))
  refine ⟨g, k, fun hgk => ?_⟩
  have h1 := congrArg (h.isCoveringMapOn.isCoveringMap_restrictPreimage.monodromyPerm b) hgk
  rw [map_mul, map_mul, hg, hk, ← Equiv.permCongr_mul, ← Equiv.permCongr_mul] at h1
  exact absurd (e.symm.permCongr.injective h1) (by decide)

/-- The cubic `x³ - 3 √2 z x + 2 √2 w` of the point `(z, w)` of the 3-sphere. -/
def cuspCubic (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (x : ℂ) : ℂ :=
  x ^ 3 - 3 * (√2 * (y.1 0 + y.1 1 * Complex.I)) * x + 2 * (√2 * (y.1 2 + y.1 3 * Complex.I))

/-- **The trefoil.**  The pairs of a point of the 3-sphere and a root of its cubic form a connected
simple branched covering over the trefoil with three sheets. -/
theorem trefoil_isSimple (h : Int.gcd 3 2 = 1) :
    let K := Knot.torusKnot 3 2 h
    let M := {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℂ // cuspCubic q.1 q.2 = 0}
    let p := fun q : M => q.1.1
    IsSimpleBranchedCovering K p ∧ ConnectedSpace M ∧ ∀ y ∉ K.carrier, (p ⁻¹' {y}).ncard = 3 := by
  have h3 := BranchedCover.TrefoilCubic.isThreeFoldModel_proj
  rw [BranchedCover.TrefoilCubic.trefoil_eq h] at h3
  have := BranchedCover.TrefoilCubic.compactSpace_roots
  exact ⟨⟨BranchedCover.TrefoilCubic.isBranchedCoveringOverLink_proj h,
    fun _ _ hg => h3.isSwap_monodromy _ hg⟩, BranchedCover.TrefoilCubic.connectedSpace_roots,
    h3.card_fiber⟩

end

end SimpleBranchedCoverSanity
