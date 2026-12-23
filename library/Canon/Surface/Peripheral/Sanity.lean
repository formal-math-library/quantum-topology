/-
Tests for peripheral loops.
-/
import Canon.Surface.Peripheral
import Canon.Surface.Curve
import Canon.Surface.Multicurve
import Canon.Surface.SmoothMulticurve
import Canon.Lemmas.Manifold.OverVectorSpace
import Canon.Lemmas.FurtherNotions.PeripheralLoop.SmoothDisc
import Canon.Lemmas.Skein.FiniteGeneration.ModelTransfer
import Canon.Lemmas.Surface.ClosedType
import Canon.Lemmas.Surface.CurveSchoenflies
import Canon.Lemmas.Surface.PuncturedDisc
import Canon.Lemmas.Surface.PuncturedPlane
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.Complex.Circle

/-!
# Tests for `Surface.IsPeripheralLoop`

The unit circle of the punctured plane is peripheral; compact spaces have no peripheral loops;
peripheral loops are simple closed curves and are carried to peripheral loops by
homeomorphisms.  For a compact Hausdorff space with a finite set `V` of points removed, a
subset is a peripheral loop exactly when it is the boundary circle of an embedded closed disc
of the compact space meeting `V` in one point, which is interior to the disc.

In the plane with finitely many points removed, a round circle is a peripheral loop exactly
when one removed point lies inside it, or all of them do.  Hence a circle that bounds a disc
without puncture and a circle around two of the punctures of a sphere with four punctures are
not peripheral, while a circle around both removed points of the plane without two points is.

The definition uses discs that are embedded topologically.  On a smooth closed surface with finitely
many points removed, a smooth simple closed curve is peripheral exactly when it bounds a smooth disc
containing one of these points, and every peripheral loop is isotopic to such a curve.
-/

namespace Surface.PeripheralSanity

open Topology Set Metric

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A compact space has no peripheral loops: in particular a closed surface has none. -/
theorem not_isPeripheralLoop_of_compactSpace [CompactSpace X] (C : Set X) :
    ¬ IsPeripheralLoop C := by
  rintro ⟨f, hf, -⟩
  exact PuncturedDisc.not_compactSpace hf.compactSpace

/-- On the torus `Circle × Circle` no curve is peripheral, for instance the meridian. -/
theorem not_isPeripheralLoop_torus_meridian :
    ¬ IsPeripheralLoop {p : Circle × Circle | p.2 = 1} :=
  not_isPeripheralLoop_of_compactSpace _

/-- In the closed unit disc, a compact surface with boundary, the boundary circle is not a
peripheral loop. -/
theorem not_isPeripheralLoop_closedBall_boundary :
    ¬ IsPeripheralLoop {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} :=
  not_isPeripheralLoop_of_compactSpace _

/-- The unit circle is a peripheral loop of the punctured plane. -/
theorem isPeripheralLoop_unit_circle_puncturedPlane :
    IsPeripheralLoop {z : {z : ℂ // z ≠ 0} | ‖(z : ℂ)‖ = 1} := by
  refine ⟨fun z => ⟨z, by simpa using z.2.2⟩, ⟨?_, ?_⟩, ?_⟩
  · exact IsEmbedding.of_comp (by fun_prop) continuous_subtype_val IsEmbedding.subtypeVal
  · have : range (fun z : ↥(closedBall (0 : ℂ) 1 \ {0}) =>
        (⟨z, by simpa using z.2.2⟩ : {z : ℂ // z ≠ 0})) =
        {x : {z : ℂ // z ≠ 0} | ‖(x : ℂ)‖ ≤ 1} := by
      ext x
      constructor
      · rintro ⟨z, rfl⟩
        simpa using z.2.1
      · intro hx
        exact ⟨⟨x, by simpa using hx, by simpa using x.2⟩, rfl⟩
    rw [this]
    exact isClosed_le (continuous_norm.comp continuous_subtype_val) continuous_const
  · ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz
    · intro hx
      have hx1 : ‖(x : ℂ)‖ = 1 := hx
      exact ⟨⟨x, by simp [hx1], by simpa using x.2⟩, hx1, rfl⟩

/-- A peripheral loop is a simple closed curve. -/
theorem isSimpleClosedCurve_of_isPeripheralLoop {C : Set X} (h : IsPeripheralLoop C) :
    IsSimpleClosedCurve C := by
  obtain ⟨f, hf, rfl⟩ := h
  have hmem : ∀ z : Circle, (z : ℂ) ∈ closedBall (0 : ℂ) 1 \ {0} := by
    intro z
    refine ⟨by simp [Circle.norm_coe], ?_⟩
    simp only [mem_singleton_iff]
    exact Circle.coe_ne_zero z
  refine ⟨fun z => f ⟨z, hmem z⟩, hf.isEmbedding.comp ?_, ?_⟩
  · exact IsEmbedding.of_comp (by fun_prop) continuous_subtype_val IsEmbedding.subtypeVal
  · ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨⟨z, hmem z⟩, Circle.norm_coe z, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, rfl⟩

/-- A peripheral loop is not empty. -/
theorem nonempty_of_isPeripheralLoop {C : Set X} (h : IsPeripheralLoop C) : C.Nonempty := by
  obtain ⟨f, -, rfl⟩ := h
  exact ⟨f ⟨1, by simp⟩, ⟨1, by simp⟩, by simp, rfl⟩

/-- The empty set is not a peripheral loop. -/
theorem not_isPeripheralLoop_empty : ¬ IsPeripheralLoop (∅ : Set X) := fun h =>
  (nonempty_of_isPeripheralLoop h).ne_empty rfl

/-- A homeomorphism carries peripheral loops to peripheral loops. -/
theorem isPeripheralLoop_image_homeomorph (e : X ≃ₜ Y) {C : Set X} (h : IsPeripheralLoop C) :
    IsPeripheralLoop (e '' C) := by
  obtain ⟨f, hf, rfl⟩ := h
  exact ⟨e ∘ f, e.isClosedEmbedding.comp hf, by rw [image_comp]⟩

/-- The wording of the source gives a peripheral loop.  Let `V` be a set of points of a
Hausdorff space `S`, and let `f` embed the closed unit disc in `S` so that exactly one point of
the disc, an interior one, is mapped into `V`.  Then the boundary circle of the disc is a
peripheral loop of the complement of `V`. -/
theorem isPeripheralLoop_of_disc {S : Type*} [TopologicalSpace S] [T2Space S] (V : Set S)
    (f : closedBall (0 : ℂ) 1 → S) (hf : IsEmbedding f) (z₀ : closedBall (0 : ℂ) 1)
    (hz₀ : ‖(z₀ : ℂ)‖ < 1) (hV : f ⁻¹' V = {z₀}) :
    IsPeripheralLoop (X := ↥Vᶜ) (Subtype.val ⁻¹' (f '' {z | ‖(z : ℂ)‖ = 1})) := by
  have hle : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ ≤ 1 := fun z =>
    mem_closedBall_zero_iff.1 z.2
  have hmw : ∀ z : closedBall (0 : ℂ) 1,
      PuncturedDisc.moebius z₀ z ∈ closedBall (0 : ℂ) 1 := fun z =>
    mem_closedBall_zero_iff.2 (PuncturedDisc.norm_moebius_le_one hz₀ (hle z))
  let m : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := fun z => ⟨_, hmw z⟩
  have hm_cont : Continuous m :=
    Continuous.subtype_mk
      (continuousOn_iff_continuous_domRestrict.1 (PuncturedDisc.continuousOn_moebius hz₀)) _
  have hm_inj : Function.Injective m := by
    intro a b hab
    have h1 : PuncturedDisc.moebius z₀ a = PuncturedDisc.moebius z₀ b := congrArg Subtype.val hab
    apply Subtype.ext
    rw [← PuncturedDisc.moebius_neg_moebius hz₀ (hle a), h1,
      PuncturedDisc.moebius_neg_moebius hz₀ (hle b)]
  have hm_emb : IsEmbedding m := (hm_cont.isClosedEmbedding hm_inj).isEmbedding
  have hm0 : ∀ z : closedBall (0 : ℂ) 1, m z = z₀ ↔ (z : ℂ) = 0 := by
    intro z
    rw [← PuncturedDisc.moebius_eq_iff hz₀ (hle z)]
    exact Subtype.ext_iff
  have hfV : ∀ z : closedBall (0 : ℂ) 1, f (m z) ∈ V ↔ (z : ℂ) = 0 := by
    intro z
    rw [← hm0]
    have : f (m z) ∈ V ↔ m z ∈ f ⁻¹' V := Iff.rfl
    rw [this, hV, mem_singleton_iff]
  let incl : ↥(closedBall (0 : ℂ) 1 \ {0}) → closedBall (0 : ℂ) 1 := fun z => ⟨z, z.2.1⟩
  have hincl : IsEmbedding incl :=
    IsEmbedding.of_comp (by fun_prop) continuous_subtype_val IsEmbedding.subtypeVal
  have hgV : ∀ z : ↥(closedBall (0 : ℂ) 1 \ {0}), f (m (incl z)) ∈ Vᶜ := by
    intro z hz
    exact z.2.2 ((hfV (incl z)).1 hz)
  refine ⟨fun z => ⟨f (m (incl z)), hgV z⟩, ⟨?_, ?_⟩, ?_⟩
  · refine IsEmbedding.of_comp ?_ continuous_subtype_val (hf.comp (hm_emb.comp hincl))
    exact Continuous.subtype_mk (hf.continuous.comp (hm_cont.comp hincl.continuous)) _
  · have hr : range (fun z : ↥(closedBall (0 : ℂ) 1 \ {0}) =>
        (⟨f (m (incl z)), hgV z⟩ : ↥Vᶜ)) = Subtype.val ⁻¹' range (f ∘ m) := by
      ext x
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨incl z, rfl⟩
      · rintro ⟨z, hz⟩
        have hz0 : (z : ℂ) ≠ 0 := by
          intro h0
          exact x.2 (hz ▸ (hfV z).2 h0)
        exact ⟨⟨z, z.2, hz0⟩, Subtype.ext hz⟩
    rw [hr]
    exact (isCompact_range (hf.continuous.comp hm_cont)).isClosed.preimage continuous_subtype_val
  · ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨m (incl z), ?_, rfl⟩
      exact (PuncturedDisc.norm_moebius_eq_one_iff hz₀ (hle (incl z))).2 hz
    · rintro ⟨u, hu, hux⟩
      have hu1 : ‖(u : ℂ)‖ = 1 := hu
      have hneg : ‖-(z₀ : ℂ)‖ < 1 := by rwa [norm_neg]
      have hz1 : ‖PuncturedDisc.moebius (-(z₀ : ℂ)) u‖ = 1 :=
        (PuncturedDisc.norm_moebius_eq_one_iff hneg (hle u)).2 hu1
      have hzu : PuncturedDisc.moebius z₀ (PuncturedDisc.moebius (-(z₀ : ℂ)) u) = u := by
        have := PuncturedDisc.moebius_neg_moebius hneg (hle u)
        rwa [neg_neg] at this
      have hzmem : PuncturedDisc.moebius (-(z₀ : ℂ)) u ∈ closedBall (0 : ℂ) 1 \ {0} := by
        refine ⟨by simp [hz1], ?_⟩
        simp only [mem_singleton_iff]
        intro h0
        rw [h0, norm_zero] at hz1
        exact zero_ne_one hz1
      refine ⟨⟨_, hzmem⟩, hz1, ?_⟩
      apply Subtype.ext
      show f (m (incl ⟨_, hzmem⟩)) = x
      rw [← hux]
      congr 1
      exact Subtype.ext hzu

/-- A peripheral loop gives back the wording of the source.  Let `S` be a compact Hausdorff
space and `V` a finite set of its points.  Every peripheral loop `C` of the complement of `V`
is the boundary circle of an embedded closed disc of `S` which meets `V` exactly in the image
of its centre. -/
theorem exists_disc_of_isPeripheralLoop {S : Type*} [TopologicalSpace S] [T2Space S]
    [CompactSpace S] {V : Set S} (hV : V.Finite) {C : Set ↥Vᶜ} (h : IsPeripheralLoop C) :
    ∃ f : closedBall (0 : ℂ) 1 → S, IsEmbedding f ∧
      f '' {z | ‖(z : ℂ)‖ = 1} = Subtype.val '' C ∧
      f ⁻¹' V = {⟨0, mem_closedBall_self zero_le_one⟩} := by
  obtain ⟨g, hg, rfl⟩ := h
  let G : ↥(closedBall (0 : ℂ) 1 \ {0}) → S := fun z => (g z : S)
  have hG : IsEmbedding G := IsEmbedding.subtypeVal.comp hg.isEmbedding
  have hGV : ∀ z, G z ∉ V := fun z => (g z).2
  let B : ℕ → Set ↥(closedBall (0 : ℂ) 1 \ {0}) := fun n => {z | ‖(z : ℂ)‖ ≤ 1 / ((n : ℝ) + 1)}
  let K : ℕ → Set S := fun n => closure (G '' B n)
  have hBcl : ∀ n, IsClosed (B n) := fun n =>
    isClosed_le (continuous_norm.comp continuous_subtype_val) continuous_const
  have hBanti : Antitone B := by
    intro m n hmn z hz
    have hz' : ‖(z : ℂ)‖ ≤ 1 / ((n : ℝ) + 1) := hz
    have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast Nat.succ_le_succ hmn
    exact le_trans hz' h1
  have hKanti : Antitone K := fun m n hmn => closure_mono (image_mono (hBanti hmn))
  have hBne : ∀ n, (B n).Nonempty := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hle1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    refine ⟨⟨((1 / ((n : ℝ) + 1) : ℝ) : ℂ), ?_, ?_⟩, ?_⟩
    · rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg hpos.le]
      exact hle1
    · simp only [mem_singleton_iff, Complex.ofReal_eq_zero]
      exact hpos.ne'
    · show ‖(((1 / ((n : ℝ) + 1) : ℝ) : ℂ))‖ ≤ 1 / ((n : ℝ) + 1)
      rw [Complex.norm_real, Real.norm_of_nonneg hpos.le]
  have hKne : ∀ n, (K n).Nonempty := fun n => ((hBne n).image G).closure
  have hKcl : ∀ n, IsClosed (K n) := fun n => isClosed_closure
  have hKc : ∀ n, IsCompact (K n) := fun n => (hKcl n).isCompact
  have hLne : (⋂ n, K n).Nonempty :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
      (fun n => hKanti (Nat.le_succ n)) hKne (hKc 0) hKcl
  have hLV : ⋂ n, K n ⊆ V := by
    intro x hx
    by_contra hxV
    have hmem : (⟨x, hxV⟩ : ↥Vᶜ) ∈ closure (range g) := by
      rw [IsEmbedding.subtypeVal.isInducing.closure_eq_preimage_closure_image]
      show x ∈ closure (Subtype.val '' range g)
      refine closure_mono ?_ (mem_iInter.1 hx 0)
      rintro _ ⟨z, -, rfl⟩
      exact ⟨g z, mem_range_self z, rfl⟩
    rw [hg.isClosed_range.closure_eq] at hmem
    obtain ⟨w₀, hw₀⟩ := hmem
    have hx' : G w₀ = x := congrArg Subtype.val hw₀
    have hw0 : 0 < ‖(w₀ : ℂ)‖ := norm_pos_iff.2 (by simpa using w₀.2.2)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hw0
    have hxn : G w₀ ∈ closure (G '' B n) := hx' ▸ mem_iInter.1 hx n
    have hw : w₀ ∈ closure (B n) := by
      rw [hG.isInducing.closure_eq_preimage_closure_image]
      exact hxn
    rw [(hBcl n).closure_eq] at hw
    exact absurd hw (not_le.2 hn)
  obtain ⟨U, hU, hUd⟩ := hV.t2_separation
  have hW : ∀ x ∈ ⋂ n, K n, (⋃ v ∈ V, U v) ∈ 𝓝 x := fun x hx =>
    (isOpen_biUnion fun v _ => (hU v).2).mem_nhds (mem_biUnion (hLV hx) (hU x).1)
  obtain ⟨n, hn⟩ := exists_subset_nhds_of_isCompact' hKanti.directed_ge hKc hKcl hW
  have hBn : IsPreconnected (G '' B n) := by
    refine IsPreconnected.image ?_ _ hG.continuous.continuousOn
    rw [← IsEmbedding.subtypeVal.isInducing.isPreconnected_image]
    have hval : Subtype.val '' B n = {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ ≤ 1 / ((n : ℝ) + 1)} := by
      ext z
      constructor
      · rintro ⟨z', hz', rfl⟩
        exact ⟨norm_pos_iff.2 (by simpa using z'.2.2), hz'⟩
      · rintro ⟨h0, h1⟩
        have hle1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith [Nat.cast_nonneg (α := ℝ) n]
        refine ⟨⟨z, mem_closedBall_zero_iff.2 (h1.trans hle1), ?_⟩, h1, rfl⟩
        simp only [mem_singleton_iff]
        exact norm_pos_iff.1 h0
    rw [hval]
    exact PuncturedDisc.isPreconnected_punctured_closedBall _
  obtain ⟨x₀, hx₀⟩ : (G '' B n).Nonempty := (hBne n).image G
  obtain ⟨v₀, hv₀V, hx₀v₀⟩ := mem_iUnion₂.1 (hn (subset_closure hx₀))
  have hsub : G '' B n ⊆ U v₀ := by
    refine IsPreconnected.subset_left_of_subset_union (hU v₀).2
      (isOpen_biUnion fun v (_ : v ∈ V \ {v₀}) => (hU v).2) ?_ ?_ ⟨x₀, hx₀, hx₀v₀⟩ hBn
    · rw [disjoint_iUnion₂_right]
      intro v hv
      exact hUd hv₀V hv.1 (Ne.symm hv.2)
    · intro x hx
      obtain ⟨v, hvV, hxv⟩ := mem_iUnion₂.1 (hn (subset_closure hx))
      by_cases hvv : v = v₀
      · left
        rwa [hvv] at hxv
      · right
        exact mem_biUnion (⟨hvV, hvv⟩ : v ∈ V \ {v₀}) hxv
  have hL1 : ⋂ n, K n ⊆ {v₀} := by
    intro x hx
    by_contra hne
    have hxK : x ∈ closure (U v₀) := closure_mono hsub (mem_iInter.1 hx n)
    have hd : Disjoint (closure (U v₀)) (U x) :=
      (hUd hv₀V (hLV hx) (Ne.symm hne)).closure_left (hU x).2
    exact Set.disjoint_left.1 hd hxK (hU x).1
  have hL : ⋂ n, K n = {v₀} := by
    refine Subset.antisymm hL1 ?_
    rintro x rfl
    obtain ⟨y, hy⟩ := hLne
    have := hL1 hy
    rw [mem_singleton_iff] at this
    rwa [this] at hy
  classical
  let F : closedBall (0 : ℂ) 1 → S := fun z =>
    if hz : (z : ℂ) = 0 then v₀ else G ⟨z, z.2, hz⟩
  have hF0 : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = 0 → F z = v₀ := fun z hz => dif_pos hz
  have hF1 : ∀ (z : closedBall (0 : ℂ) 1) (hz : (z : ℂ) ≠ 0), F z = G ⟨z, z.2, hz⟩ :=
    fun z hz => dif_neg hz
  have hFcont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : (z : ℂ) = 0
    · -- continuity at the centre
      intro N hN
      rw [hF0 z hz] at hN
      have hN' : ∀ x ∈ ⋂ n, K n, N ∈ 𝓝 x := by
        intro x hx
        rw [hL, mem_singleton_iff] at hx
        rwa [hx]
      obtain ⟨k, hk⟩ := exists_subset_nhds_of_isCompact' hKanti.directed_ge hKc hKcl hN'
      have hopen : IsOpen {y : closedBall (0 : ℂ) 1 | ‖(y : ℂ)‖ < 1 / ((k : ℝ) + 1)} :=
        isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const
      have hzmem : z ∈ {y : closedBall (0 : ℂ) 1 | ‖(y : ℂ)‖ < 1 / ((k : ℝ) + 1)} := by
        show ‖(z : ℂ)‖ < 1 / ((k : ℝ) + 1)
        rw [hz, norm_zero]
        positivity
      refine Filter.mem_map.2 (Filter.mem_of_superset (hopen.mem_nhds hzmem) ?_)
      intro y hy
      have hy' : ‖(y : ℂ)‖ < 1 / ((k : ℝ) + 1) := hy
      show F y ∈ N
      by_cases hy0 : (y : ℂ) = 0
      · rw [hF0 y hy0]
        exact mem_of_mem_nhds hN
      · rw [hF1 y hy0]
        exact hk (subset_closure ⟨⟨y, y.2, hy0⟩, hy'.le, rfl⟩)
    · -- continuity away from the centre
      have hopen : IsOpen {y : closedBall (0 : ℂ) 1 | (y : ℂ) ≠ 0} :=
        (isClosed_eq continuous_subtype_val continuous_const).isOpen_compl
      have hon : ContinuousOn F {y : closedBall (0 : ℂ) 1 | (y : ℂ) ≠ 0} := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hres : ({y : closedBall (0 : ℂ) 1 | (y : ℂ) ≠ 0}.domRestrict F) =
            G ∘ fun y : {y : closedBall (0 : ℂ) 1 | (y : ℂ) ≠ 0} =>
              (⟨(y : closedBall (0 : ℂ) 1), (y : closedBall (0 : ℂ) 1).2, y.2⟩ :
                ↥(closedBall (0 : ℂ) 1 \ {0})) := by
          funext y
          exact hF1 y.1 y.2
        rw [hres]
        exact hG.continuous.comp (by fun_prop)
      exact hon.continuousAt (hopen.mem_nhds hz)
  have hFinj : Function.Injective F := by
    intro a b hab
    by_cases ha : (a : ℂ) = 0
    · by_cases hb : (b : ℂ) = 0
      · exact Subtype.ext (ha.trans hb.symm)
      · rw [hF0 a ha, hF1 b hb] at hab
        exact absurd (hab ▸ hv₀V) (hGV _)
    · by_cases hb : (b : ℂ) = 0
      · rw [hF1 a ha, hF0 b hb] at hab
        exact absurd (hab.symm ▸ hv₀V) (hGV _)
      · rw [hF1 a ha, hF1 b hb] at hab
        have := hG.injective hab
        exact Subtype.ext (congrArg (fun w : ↥(closedBall (0 : ℂ) 1 \ {0}) => (w : ℂ)) this)
  refine ⟨F, (hFcont.isClosedEmbedding hFinj).isEmbedding, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz1 : ‖(z : ℂ)‖ = 1 := hz
      have hz0 : (z : ℂ) ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hz1
        exact zero_ne_one hz1
      rw [hF1 z hz0]
      exact ⟨g ⟨z, z.2, hz0⟩, ⟨⟨z, z.2, hz0⟩, hz1, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      have hz1 : ‖(z : ℂ)‖ = 1 := hz
      refine ⟨⟨z, z.2.1⟩, hz1, ?_⟩
      have hz0 : ((⟨z, z.2.1⟩ : closedBall (0 : ℂ) 1) : ℂ) ≠ 0 := by simpa using z.2.2
      rw [hF1 _ hz0]
  · ext z
    rw [mem_preimage, mem_singleton_iff]
    constructor
    · intro hz
      by_contra hne
      have hz0 : (z : ℂ) ≠ 0 := fun h0 => hne (Subtype.ext h0)
      rw [hF1 z hz0] at hz
      exact hGV _ hz
    · rintro rfl
      rw [hF0 _ rfl]
      exact hv₀V

/-- The definition agrees with the wording of the source.  Let `S` be a compact Hausdorff space
and `V` a finite set of its points.  A subset `C` of the complement of `V` is a peripheral loop
of that complement if and only if it is the boundary circle of an embedded closed disc of `S`
containing exactly one point of `V`. -/
theorem isPeripheralLoop_iff_bounds_disc_with_one_puncture {S : Type*} [TopologicalSpace S]
    [T2Space S] [CompactSpace S] {V : Set S} (hV : V.Finite) (C : Set ↥Vᶜ) :
    IsPeripheralLoop C ↔
      ∃ (f : closedBall (0 : ℂ) 1 → S) (z₀ : closedBall (0 : ℂ) 1), IsEmbedding f ∧
        f '' {z | ‖(z : ℂ)‖ = 1} = Subtype.val '' C ∧ f ⁻¹' V = {z₀} := by
  constructor
  · intro h
    obtain ⟨f, hf, hC, hfV⟩ := exists_disc_of_isPeripheralLoop hV h
    exact ⟨f, _, hf, hC, hfV⟩
  · rintro ⟨f, z₀, hf, hC, hfV⟩
    have hz₀ : ‖(z₀ : ℂ)‖ < 1 := by
      have hle : ‖(z₀ : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z₀.2
      refine lt_of_le_of_ne hle fun h1 => ?_
      have hmem : f z₀ ∈ f '' {z | ‖(z : ℂ)‖ = 1} := ⟨z₀, h1, rfl⟩
      rw [hC] at hmem
      obtain ⟨c, -, hc⟩ := hmem
      have hzV : z₀ ∈ f ⁻¹' V := by rw [hfV]; exact mem_singleton z₀
      exact c.2 (hc ▸ hzV)
    have h := isPeripheralLoop_of_disc V f hf z₀ hz₀ hfV
    rwa [hC, preimage_image_eq _ Subtype.val_injective] at h

/-- In the sphere with three punctures, realised as the plane without `0` and `1`, the circle
of radius `1 / 2` about `0` is a peripheral loop. -/
theorem isPeripheralLoop_thrice_punctured_sphere :
    IsPeripheralLoop {z : {z : ℂ // z ≠ 0 ∧ z ≠ 1} | ‖(z : ℂ)‖ = 1 / 2} := by
  have hne : ∀ z : ↥(closedBall (0 : ℂ) 1 \ {0}), (z : ℂ) / 2 ≠ 0 ∧ (z : ℂ) / 2 ≠ 1 := by
    intro z
    have h0 : (z : ℂ) ≠ 0 := by simpa using z.2.2
    have h1 : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2.1
    refine ⟨by simpa using h0, fun h => ?_⟩
    have h2 : ‖(z : ℂ) / 2‖ = 1 := by rw [h]; simp
    rw [norm_div] at h2
    norm_num at h2
    linarith
  refine ⟨fun z => ⟨(z : ℂ) / 2, hne z⟩, ⟨?_, ?_⟩, ?_⟩
  · refine IsEmbedding.of_comp (by fun_prop) continuous_subtype_val ?_
    have h2 : IsEmbedding fun w : ℂ => w / 2 :=
      (Homeomorph.mulRight₀ (2 : ℂ)⁻¹ (by norm_num)).isEmbedding
    exact h2.comp IsEmbedding.subtypeVal
  · have hr : range (fun z : ↥(closedBall (0 : ℂ) 1 \ {0}) =>
        (⟨(z : ℂ) / 2, hne z⟩ : {z : ℂ // z ≠ 0 ∧ z ≠ 1})) =
        {x : {z : ℂ // z ≠ 0 ∧ z ≠ 1} | ‖(x : ℂ)‖ ≤ 1 / 2} := by
      ext x
      constructor
      · rintro ⟨z, rfl⟩
        have h1 : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2.1
        show ‖(z : ℂ) / 2‖ ≤ 1 / 2
        rw [norm_div]
        norm_num
        linarith
      · intro hx
        have hx1 : ‖(x : ℂ)‖ ≤ 1 / 2 := hx
        refine ⟨⟨2 * (x : ℂ), ?_, ?_⟩, ?_⟩
        · rw [mem_closedBall_zero_iff, norm_mul]
          norm_num
          linarith
        · simp only [mem_singleton_iff, mul_eq_zero, OfNat.ofNat_ne_zero, false_or]
          exact x.2.1
        · apply Subtype.ext
          show 2 * (x : ℂ) / 2 = x
          ring
    rw [hr]
    exact isClosed_le (continuous_norm.comp continuous_subtype_val) continuous_const
  · ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz1 : ‖(z : ℂ)‖ = 1 := hz
      show ‖(z : ℂ) / 2‖ = 1 / 2
      rw [norm_div, hz1]
      norm_num
    · intro hx
      have hx1 : ‖(x : ℂ)‖ = 1 / 2 := hx
      have h2 : ‖2 * (x : ℂ)‖ = 1 := by
        rw [norm_mul, hx1]
        norm_num
      refine ⟨⟨2 * (x : ℂ), ?_, ?_⟩, h2, ?_⟩
      · rw [mem_closedBall_zero_iff, h2]
      · simp only [mem_singleton_iff, mul_eq_zero, OfNat.ofNat_ne_zero, false_or]
        exact x.2.1
      · apply Subtype.ext
        show 2 * (x : ℂ) / 2 = x
        ring

/-- Round circles in a finitely punctured plane.  Let `U` be the plane with finitely many points
removed and let a round circle lie in `U`.  The circle is a peripheral loop of `U` if and only
if exactly one of the removed points lies inside it, or all of them do; in the second case it
goes around the puncture at infinity. -/
theorem isPeripheralLoop_round_circle_iff {U : Set ℂ} (hU : Uᶜ.Finite) {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hS : sphere c r ⊆ U) :
    IsPeripheralLoop {x : ↥U | (x : ℂ) ∈ sphere c r} ↔
      (∃ v, Uᶜ ∩ ball c r = {v}) ∨ Uᶜ ⊆ ball c r :=
  PuncturedPlane.exists_isClosedEmbedding_iff hU hr hS

/-- A trivial loop is not peripheral: in the punctured plane, the circle of radius `1` about `3`
bounds a disc without puncture, and it is not a peripheral loop. -/
theorem not_isPeripheralLoop_trivial_circle_puncturedPlane :
    ¬ IsPeripheralLoop {z : {z : ℂ // z ≠ 0} | dist (z : ℂ) 3 = 1} := by
  intro h
  have hU : (({0} : Set ℂ)ᶜ)ᶜ.Finite := by
    rw [compl_compl]
    exact finite_singleton 0
  have hS : sphere (3 : ℂ) 1 ⊆ ({0} : Set ℂ)ᶜ := by
    rintro z hz (rfl : z = 0)
    rw [mem_sphere, dist_zero_left] at hz
    norm_num at hz
  have h0 : (0 : ℂ) ∉ ball (3 : ℂ) 1 := by
    rw [mem_ball, dist_zero_left]
    norm_num
  rcases (isPeripheralLoop_round_circle_iff hU one_pos hS).1 h with ⟨v, hv⟩ | h'
  · have hvm : v ∈ (({0} : Set ℂ)ᶜ)ᶜ ∩ ball (3 : ℂ) 1 := by
      rw [hv]
      exact mem_singleton v
    rw [compl_compl] at hvm
    have hv0 : v = 0 := hvm.1
    exact h0 (hv0 ▸ hvm.2)
  · exact h0 (h' (by rw [compl_compl]; exact mem_singleton 0))

/-- A loop around two punctures is not peripheral: in the sphere with four punctures, realised
as the plane without `0`, `1` and `3`, the circle of radius `2` about `0` separates the
punctures `0`, `1` from `3` and the point at infinity, and it is not a peripheral loop. -/
theorem not_isPeripheralLoop_four_punctured_sphere :
    ¬ IsPeripheralLoop {z : {z : ℂ // z ≠ 0 ∧ z ≠ 1 ∧ z ≠ 3} | ‖(z : ℂ)‖ = 2} := by
  intro h
  have hU : ({z : ℂ | z ≠ 0 ∧ z ≠ 1 ∧ z ≠ 3}ᶜ).Finite := by
    refine ((finite_singleton (3 : ℂ)).insert 1 |>.insert 0).subset ?_
    intro z hz
    by_contra hz'
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hz'
    exact hz hz'
  have hS : sphere (0 : ℂ) 2 ⊆ {z : ℂ | z ≠ 0 ∧ z ≠ 1 ∧ z ≠ 3} := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> norm_num at hz
  have hset : {z : {z : ℂ // z ≠ 0 ∧ z ≠ 1 ∧ z ≠ 3} | ‖(z : ℂ)‖ = 2} =
      {x : ↥{z : ℂ | z ≠ 0 ∧ z ≠ 1 ∧ z ≠ 3} | (x : ℂ) ∈ sphere (0 : ℂ) 2} := by
    ext x
    exact mem_sphere_zero_iff_norm.symm
  rw [hset] at h
  have h0 : (0 : ℂ) ∈ {z : ℂ | z ≠ 0 ∧ z ≠ 1 ∧ z ≠ 3}ᶜ ∩ ball (0 : ℂ) 2 :=
    ⟨fun h => h.1 rfl, by rw [mem_ball, dist_self]; norm_num⟩
  have h1 : (1 : ℂ) ∈ {z : ℂ | z ≠ 0 ∧ z ≠ 1 ∧ z ≠ 3}ᶜ ∩ ball (0 : ℂ) 2 :=
    ⟨fun h => h.2.1 rfl, by rw [mem_ball, dist_zero_right]; norm_num⟩
  have h3 : (3 : ℂ) ∈ {z : ℂ | z ≠ 0 ∧ z ≠ 1 ∧ z ≠ 3}ᶜ := fun h => h.2.2 rfl
  rcases (isPeripheralLoop_round_circle_iff hU two_pos hS).1 h with ⟨v, hv⟩ | h'
  · rw [hv] at h0 h1
    have h01 : (0 : ℂ) = 1 := (mem_singleton_iff.1 h0).trans (mem_singleton_iff.1 h1).symm
    exact zero_ne_one h01
  · have hb := h' h3
    rw [mem_ball, dist_zero_right] at hb
    norm_num at hb

/-- The notion does not see which end of the surface is the point at infinity: in the sphere
with three punctures, realised as the plane without `0` and `1`, the circle of radius `2` about
`0` has both removed points inside, and it is a peripheral loop, around the third puncture. -/
theorem isPeripheralLoop_thrice_punctured_sphere_infinity :
    IsPeripheralLoop {z : {z : ℂ // z ≠ 0 ∧ z ≠ 1} | ‖(z : ℂ)‖ = 2} := by
  have hU : ({z : ℂ | z ≠ 0 ∧ z ≠ 1}ᶜ).Finite := by
    refine ((finite_singleton (1 : ℂ)).insert 0).subset ?_
    intro z hz
    by_contra hz'
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hz'
    exact hz hz'
  have hS : sphere (0 : ℂ) 2 ⊆ {z : ℂ | z ≠ 0 ∧ z ≠ 1} := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    refine ⟨?_, ?_⟩ <;> rintro rfl <;> norm_num at hz
  have hset : {z : {z : ℂ // z ≠ 0 ∧ z ≠ 1} | ‖(z : ℂ)‖ = 2} =
      {x : ↥{z : ℂ | z ≠ 0 ∧ z ≠ 1} | (x : ℂ) ∈ sphere (0 : ℂ) 2} := by
    ext x
    exact mem_sphere_zero_iff_norm.symm
  rw [hset]
  refine (isPeripheralLoop_round_circle_iff hU two_pos hS).2 (Or.inr ?_)
  intro z hz
  have hz' : z = 0 ∨ z = 1 := by
    by_contra hne
    rw [not_or] at hne
    exact hz hne
  rcases hz' with rfl | rfl
  · rw [mem_ball, dist_self]
    norm_num
  · rw [mem_ball, dist_zero_right]
    norm_num

section Smooth

open scoped Manifold ContDiff

/-- A continuous family of embedded circles is an isotopy from the first of them to the last. -/
private theorem isotopicB_range_circle [T2Space X]
    {H : unitInterval × Circle → X} (hH : Continuous H)
    (hi : ∀ t, Function.Injective fun z => H (t, z)) :
    IsotopicB (range fun z => H (0, z)) (range fun z => H (1, z)) := by
  have he : ∀ t, IsEmbedding fun z => H (t, z) := fun t =>
    ((hH.comp (by fun_prop : Continuous fun z => (t, z))).isClosedEmbedding (hi t)).isEmbedding
  let e := (he 0).toHomeomorph
  exact ⟨fun p => H (p.1, e.symm p.2), by fun_prop, fun t => (he t).comp e.symm.isEmbedding,
    fun x => congrArg Subtype.val (e.apply_symm_apply x),
    e.symm.surjective.range_comp fun z => H (1, z)⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {V : Set S}

/-- The smooth form of the notion, for the complement of a set `V` of points of a smooth surface
`S`: the subset `C` is the boundary circle of a smooth disc of `S`, the closed unit disc of some
smooth plane coordinates, which contains exactly one point of `V`. -/
def IsSmoothPeripheralLoop (V : Set S) (C : Set ↥Vᶜ) : Prop :=
  ∃ e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)),
    ContMDiffOn (𝓡∂ 2) (𝓡 2) ∞ e e.source ∧ ContMDiffOn (𝓡 2) (𝓡∂ 2) ∞ e.symm e.target ∧
    closedBall 0 1 ⊆ e.target ∧ e.symm '' sphere 0 1 = Subtype.val '' C ∧
    ∃ v, e.symm '' closedBall 0 1 ∩ V = {v}

variable [IsManifold (𝓡∂ 2) ∞ S]

/-- Every interior point has smooth plane coordinates inside a given neighbourhood. -/
private theorem exists_plane {U : Set S} (hU : IsOpen U) {v : S} (hv : v ∈ U)
    (hvi : (𝓡∂ 2).IsInteriorPoint v) :
    ∃ e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)),
      ContMDiffOn (𝓡∂ 2) (𝓡 2) ∞ e e.source ∧ ContMDiffOn (𝓡 2) (𝓡∂ 2) ∞ e.symm e.target ∧
      e.target = univ ∧ (∀ w, e.symm w ∈ U) ∧ e.symm 0 = v := by
  let c := (chartAt (EuclideanHalfSpace 2) v).trans (Manifold.interiorModel (𝓡∂ 2))
  have hvc : v ∈ c.source := ⟨mem_chart_source _ v, hvi⟩
  obtain ⟨R, hR, hRc⟩ : ∃ R > 0, ball (c v) R ⊆ c.target ∩ c.symm ⁻¹' U :=
    Metric.isOpen_iff.1 (c.isOpen_inter_preimage_symm hU) (c v)
      ⟨c.map_source hvc, by rwa [mem_preimage, c.left_inv hvc]⟩
  let u := OpenPartialHomeomorph.univBall (c v) R
  have hu : ∀ z, u z ∈ ball (c v) R := fun z => by
    have := u.map_source (x := z) (by simp [u])
    rwa [OpenPartialHomeomorph.univBall_target _ hR] at this
  have hc : ContMDiffOn (𝓡∂ 2) (𝓡 2) ∞ c c.source :=
    (Manifold.contMDiffOn_interiorModel (𝓡∂ 2) ∞).comp
      ((contMDiffOn_chart (x := v)).mono fun x hx => hx.1) fun x hx => hx.2
  have hc' : ContMDiffOn (𝓡 2) (𝓡∂ 2) ∞ c.symm c.target :=
    (contMDiffOn_chart_symm (x := v)).comp
      ((Manifold.contMDiffOn_interiorModel_symm (𝓡∂ 2) ∞).mono fun y hy => hy.1) fun y hy => hy.2
  have hut : u.target = ball (c v) R := OpenPartialHomeomorph.univBall_target _ hR
  refine ⟨c.trans u.symm, ?_, ?_, ?_, fun w => (hRc (hu w)).2, ?_⟩
  · exact (OpenPartialHomeomorph.contDiffOn_univBall_symm.contMDiffOn).comp
      (hc.mono fun x hx => hx.1) fun x hx => hut ▸ hx.2
  · exact hc'.comp OpenPartialHomeomorph.contDiff_univBall.contMDiff.contMDiffOn
      fun w _ => (hRc (hu w)).1
  · exact eq_univ_of_forall fun w => ⟨by simp [u], (hRc (hu w)).1⟩
  · show c.symm (u 0) = v
    rw [OpenPartialHomeomorph.univBall_apply_zero, c.left_inv hvc]

variable [T2Space S] {g : ℕ}

/-- **Smooth curves.**  Let `S` be a smooth closed surface and `V` a finite set of its points.  A
smooth simple closed curve in the complement of `V` is a peripheral loop if and only if it bounds a
smooth disc of `S` that contains exactly one point of `V`. -/
theorem isPeripheralLoop_iff_isSmoothPeripheralLoop (hS : IsOfType S g 0 0) (hV : V.Finite)
    {C : Set ↥Vᶜ} (hC : IsSmoothSimpleClosedCurve (Subtype.val '' C)) :
    IsPeripheralLoop C ↔ IsSmoothPeripheralLoop V C := by
  have h := FurtherNotions.isPeripheralLoop_iff_exists_smoothDisc hS hV hC
    (disjoint_left.2 fun _ ⟨x, _, hx⟩ => hx ▸ x.2)
  rwa [preimage_image_eq _ Subtype.val_injective] at h

/-- **Every peripheral loop can be made smooth.**  Let `S` be a smooth closed surface and `V` a
finite set of its points.  Every peripheral loop of the complement of `V` is isotopic there to the
boundary circle of a smooth disc of `S` that contains exactly one point of `V`. -/
theorem exists_isSmoothPeripheralLoop_isotopicB (hS : IsOfType S g 0 0) (hV : V.Finite)
    {C : Set ↥Vᶜ} (h : IsPeripheralLoop C) :
    ∃ D : Set ↥Vᶜ, IsSmoothPeripheralLoop V D ∧ IsotopicB C D := by
  have := hS.compactSpace
  obtain ⟨f, hf, hfC, hfV⟩ := exists_disc_of_isPeripheralLoop hV h
  have hfV' : ∀ z, f z ∈ V ↔ (z : ℂ) = 0 := fun z => by
    rw [← mem_preimage, hfV, mem_singleton_iff, Subtype.ext_iff]
  -- smooth plane coordinates about the puncture
  obtain ⟨e, he, he', het, heV, he0⟩ := exists_plane (U := (V \ {f ⟨0, by simp⟩})ᶜ)
    (v := f ⟨0, by simp⟩) hV.sdiff.isClosed.isOpen_compl (by simp) (hS.isInteriorPoint _ _)
  have hei : ∀ w w', e.symm w = e.symm w' → w = w' := fun w w' h =>
    e.symm.injOn (by simp [het]) (by simp [het]) h
  have heV' : ∀ w, e.symm w ∈ V ↔ w = 0 := fun w => by
    constructor
    · intro hw
      by_contra h0
      exact heV w ⟨hw, fun h1 => h0 (hei _ _ (h1.trans he0.symm))⟩
    · rintro rfl
      exact he0 ▸ (hfV' _).2 rfl
  let L : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  -- a smaller concentric disc lies in them
  obtain ⟨r, hr0, hr1, hr⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ ≤ r →
      f z ∈ e.source := by
    have h0 : f ⁻¹' e.source ∈ 𝓝 (⟨0, by simp⟩ : closedBall (0 : ℂ) 1) :=
      hf.continuous.continuousAt.preimage_mem_nhds
        (e.open_source.mem_nhds (he0 ▸ e.map_target (by simp [het])))
    obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhds_iff.1 h0
    refine ⟨min (δ / 2) 1, by positivity, min_le_right _ _, fun z hz => hδs ?_⟩
    rw [mem_ball, Subtype.dist_eq, dist_zero_right]
    linarith [min_le_left (δ / 2) 1]
  have hmem : ∀ {s : ℝ} {z : ℂ}, 0 ≤ s → s ≤ 1 → ‖z‖ ≤ 1 → (s : ℂ) * z ∈ closedBall (0 : ℂ) 1 :=
    fun hs hs1 hz => by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs]
      exact mul_le_one₀ hs1 (norm_nonneg _) hz
  have hrz : ∀ {z : ℂ}, ‖z‖ ≤ 1 → ‖(r : ℂ) * z‖ ≤ r := fun hz => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    exact mul_le_of_le_one_right hr0.le hz
  -- the disc in the coordinates
  let G : ℂ → ℂ := fun z =>
    if hz : ‖z‖ ≤ 1 then L.symm (e (f ⟨r * z, hmem hr0.le hr1 hz⟩)) else 0
  have hG' : ∀ z (hz : ‖z‖ ≤ 1), e.symm (L (G z)) = f ⟨r * z, hmem hr0.le hr1 hz⟩ :=
    fun z hz => by
      simp only [G, hz, dif_pos, LinearIsometryEquiv.apply_symm_apply]
      exact e.left_inv (hr _ (hrz hz))
  have hG : ContinuousOn G (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h1 : Continuous fun z : closedBall (0 : ℂ) 1 => L.symm (e
        (f ⟨r * z, hmem hr0.le hr1 (mem_closedBall_zero_iff.1 z.2)⟩)) :=
      L.symm.continuous.comp (e.continuousOn.comp_continuous (hf.continuous.comp (by fun_prop))
        fun z => hr _ (hrz (mem_closedBall_zero_iff.1 z.2)))
    exact h1.congr fun z => by simp [G, mem_closedBall_zero_iff.1 z.2]
  have hGi : InjOn G (closedBall 0 1) := fun z hz w hw h => by
    have hz' := mem_closedBall_zero_iff.1 hz
    have hw' := mem_closedBall_zero_iff.1 hw
    have e1 := congrArg Subtype.val (hf.injective ((hG' z hz').symm.trans (h ▸ hG' w hw')))
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr0.ne') e1
  have hG0 : G 0 = 0 := L.injective (hei _ _ (by
    rw [hG' 0 (by simp), map_zero, he0]
    exact congrArg f (by simp)))
  have hζ : ∀ ζ : Circle, (ζ : ℂ) ∈ closedBall (0 : ℂ) 1 := fun ζ => by simp [Circle.norm_coe]
  -- its boundary circle is moved onto a round circle
  have hJ : Jordan.IsJordanCurve (range fun ζ : Circle => G ζ) :=
    ⟨_, hG.comp_continuous continuous_subtype_val hζ,
      fun ζ ζ' h => Circle.ext (hGi (hζ ζ) (hζ ζ') h), rfl⟩
  have h0 : (0 : ℂ) ∈ Jordan.inside (range fun ζ : Circle => G ζ) := by
    have h1 : (range fun ζ : Circle => G ζ) = G '' sphere 0 1 := by
      rw [← Jordan.range_coe_circle, ← range_comp]
      rfl
    rw [h1, Jordan.inside_image_sphere hG hGi]
    exact ⟨0, by simp, hG0⟩
  obtain ⟨a, ha, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hJ.isOpen_inside.mem_nhds h0)
  obtain ⟨b, hb⟩ := hJ.isCompact.isBounded.subset_ball 0
  obtain ⟨K, hK, hK0, hK1, hKa, -⟩ := exists_isotopy_sphere_of_isJordanCurve hJ ha hball hb
  have hρ : 0 < 17 * a / 18 := by positivity
  generalize 17 * a / 18 = ρ at hK1 hρ
  refine ⟨{x | (x : S) ∈ e.symm '' sphere 0 ρ}, ?_, ?_⟩
  · let m : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
      Homeomorph.smulOfNeZero ρ hρ.ne'
    have hm : ∀ w, (e.trans m.symm.toOpenPartialHomeomorph).symm w = e.symm (ρ • w) :=
      fun w => rfl
    refine ⟨e.trans m.symm.toOpenPartialHomeomorph, ?_, ?_, by simp [het], ?_, e.symm 0, ?_⟩
    · exact (contDiff_const_smul ρ⁻¹).contMDiff.comp_contMDiffOn (he.mono fun x hx => hx.1)
    · exact he'.comp (contDiff_const_smul ρ).contMDiff.contMDiffOn fun w _ => by simp [het]
    · ext x
      constructor
      · rintro ⟨w, hw, rfl⟩
        rw [mem_sphere_zero_iff_norm] at hw
        refine ⟨⟨e.symm (ρ • w), fun hwV => ?_⟩, ⟨ρ • w, ?_, rfl⟩, rfl⟩
        · have h1 := (smul_eq_zero.1 ((heV' _).1 hwV)).resolve_left hρ.ne'
          simp [h1] at hw
        · simp [norm_smul, hw, abs_of_pos hρ]
      · rintro ⟨_, ⟨w, hw, hwx⟩, rfl⟩
        rw [mem_sphere_zero_iff_norm] at hw
        refine ⟨ρ⁻¹ • w, ?_, by rw [hm, smul_inv_smul₀ hρ.ne', hwx]⟩
        simp [norm_smul, hw, abs_of_pos hρ, hρ.ne']
    · ext x
      constructor
      · rintro ⟨⟨w, -, rfl⟩, hw⟩
        exact congrArg e.symm ((heV' _).1 hw)
      · rintro rfl
        exact ⟨⟨0, by simp, by rw [hm, smul_zero]⟩, (heV' 0).2 rfl⟩
  · -- the isotopy, first towards the puncture and then in the coordinates
    have hσ : ∀ t : unitInterval, 0 < 1 - t * (1 - r) ∧ 1 - t * (1 - r) ≤ 1 := fun t =>
      ⟨by nlinarith [t.2.1, t.2.2], by nlinarith [t.2.1]⟩
    have hne : ∀ (t : unitInterval) (ζ : Circle), K t (G ζ) ≠ 0 := fun t ζ h => by
      have h1 := (K t).injective (h.trans (hKa t 0 (by simpa using ha)).symm)
      exact Circle.coe_ne_zero ζ (hGi (hζ ζ) (by simp) (h1.trans hG0.symm))
    let H₁ : unitInterval × Circle → ↥Vᶜ := fun p =>
      ⟨f ⟨((1 - p.1 * (1 - r) : ℝ) : ℂ) * p.2, hmem (hσ p.1).1.le (hσ p.1).2
        (Circle.norm_coe p.2).le⟩,
        fun h => mul_ne_zero (Complex.ofReal_ne_zero.2 (hσ p.1).1.ne') (Circle.coe_ne_zero p.2)
          ((hfV' _).1 h)⟩
    let H₂ : unitInterval × Circle → ↥Vᶜ := fun p => ⟨e.symm (L (K p.1 (G p.2))), fun h =>
      hne p.1 p.2 (L.injective (((heV' _).1 h).trans (map_zero L).symm))⟩
    have h1 := isotopicB_range_circle (H := H₁)
      ((hf.continuous.comp (by fun_prop)).subtype_mk _) fun t ζ ζ' h => by
        have e1 := congrArg Subtype.val (hf.injective (congrArg Subtype.val h))
        exact Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (hσ t).1.ne') e1)
    have h2 := isotopicB_range_circle (H := H₂) (Continuous.subtype_mk
      (e.continuousOn_symm.comp_continuous (L.continuous.comp (hK.comp (continuous_fst.prodMk
        (hG.comp_continuous (continuous_subtype_val.comp continuous_snd) fun p => hζ p.2))))
        (by simp [het])) _) fun t ζ ζ' h => Circle.ext (hGi (hζ ζ) (hζ ζ')
          ((K t).injective (L.injective (hei _ _ (congrArg Subtype.val h)))))
    have e1 : (range fun ζ => H₁ (0, ζ)) = C := by
      refine Subtype.val_injective.image_injective ?_
      rw [← hfC, ← range_comp]
      ext x
      constructor
      · rintro ⟨ζ, rfl⟩
        exact ⟨_, by simp [Circle.norm_coe], rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, congrArg f (by simp)⟩
    have e2 : (fun ζ => H₁ (1, ζ)) = fun ζ => H₂ (0, ζ) := by
      refine funext fun ζ => Subtype.ext ?_
      show _ = e.symm (L (K 0 (G ζ)))
      rw [hK0]
      exact (congrArg f (by simp)).trans (hG' _ (Circle.norm_coe ζ).le).symm
    have e3 : (range fun ζ => H₂ (1, ζ)) = {x : ↥Vᶜ | (x : S) ∈ e.symm '' sphere 0 ρ} := by
      have h3 : (sphere 0 ρ : Set (EuclideanSpace ℝ (Fin 2))) = L '' sphere 0 ρ := by
        rw [L.image_sphere, map_zero]
      rw [h3, ← hK1]
      ext x
      constructor
      · rintro ⟨ζ, rfl⟩
        exact ⟨_, ⟨_, ⟨_, ⟨ζ, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨_, ⟨_, ⟨ζ, rfl⟩, rfl⟩, rfl⟩, hx⟩
        exact ⟨ζ, Subtype.ext hx⟩
    rw [e1, e2] at h1
    rw [e3] at h2
    exact h1.trans h2

end Smooth

end Surface.PeripheralSanity
