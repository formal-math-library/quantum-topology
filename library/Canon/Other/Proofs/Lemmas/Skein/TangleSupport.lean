import Canon.Other.Proofs.Lemmas.Skein.FramedLinkSupport
import Canon.Other.Proofs.Lemmas.Manifold.Curve.Reparam
import Canon.Other.Proofs.Lemmas.Skein.Stated.EndTime
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Order.IntermediateValue

/-!
# A tangle is determined up to isotopy by its framed points

On a Hausdorff surface two tangles with the same framed points differ by a renumbering of the
components and smooth changes of parameter, so they are isotopic; with equal signs at equal ends
the stated tangles are isotopic.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon

namespace Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

namespace Tangle

variable (T : Tangle F) {T' : Tangle F}

/-- The curve underlying an arc. -/
def arcCurve (i : Fin T.numArcs) (t : ℝ) : F × ℝ := (T.arc i t).proj

lemma exists_endTime_eq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    t ∈ Ioo (0 : ℝ) 1 ∨ ∃ b, endTime b = t := by
  rcases eq_or_lt_of_le ht.1 with h | h
  · exact .inr ⟨false, h⟩
  rcases eq_or_lt_of_le ht.2 with h' | h'
  · exact .inr ⟨true, h'.symm⟩
  exact .inl ⟨h, h'⟩

lemma contMDiffOn_arcCurve (i : Fin T.numArcs) :
    ContMDiffOn 𝓘(ℝ) thickeningModel ∞ (T.arcCurve i) (Icc 0 1) :=
  (Bundle.contMDiff_proj (IB := thickeningModel)
    (TangentSpace thickeningModel : F × ℝ → Type _)).comp_contMDiffOn (T.isTangleBand.smooth i)

lemma injOn_arcCurve (i : Fin T.numArcs) : InjOn (T.arcCurve i) (Icc 0 1) :=
  fun s hs t ht e => (T.isTangleBand.injective i i s hs t ht e).2

lemma mem_endTimes_of_boundary (i : Fin T.numArcs) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : (𝓡∂ 2).IsBoundaryPoint (T.arcCurve i t).1) : ∃ b, endTime b = t :=
  (exists_endTime_eq ht).resolve_left fun ht' =>
    ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (T.isTangleBand.arc_interior i t ht') h

/-- Framed points of the tangle over the boundary are its ends. -/
lemma exists_endPoint_of_mem_support {x : FramedPoint F} (hx : x ∈ T.support)
    (h : (𝓡∂ 2).IsBoundaryPoint x.proj.1) : ∃ p, T.endPoint p = x := by
  rcases hx with hx | hx
  · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    exact absurd h (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
      (T.isTangleBand.loop_interior i t))
  · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨b, rfl⟩ := T.mem_endTimes_of_boundary i ht h
    exact ⟨(i, b), rfl⟩

lemma endPoint_mem_support (p : T.End) : T.endPoint p ∈ T.support :=
  .inr (mem_iUnion.2 ⟨p.1, mem_image_of_mem _ (endTime_mem p.2)⟩)

lemma endPoint_injective {p q : T.End} (h : (T.endPoint p).proj = (T.endPoint q).proj) :
    p = q := by
  obtain ⟨h₁, h₂⟩ := T.isTangleBand.injective p.1 q.1 _ (endTime_mem p.2) _
    (endTime_mem q.2) h
  obtain ⟨i, b⟩ := p
  obtain ⟨j, c⟩ := q
  cases b <;> cases c <;> simp_all [endTime]

/-- The framed point of a tangle over a given point is unique. -/
lemma eq_of_mem_support {x y : FramedPoint F} (hx : x ∈ T.support) (hy : y ∈ T.support)
    (h : x.proj = y.proj) : x = y := by
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hy
    obtain ⟨rfl, k, rfl⟩ := T.isTangleBand.loops.injective i j s t h
    simpa using ((T.isTangleBand.loops.periodic i).int_mul k s).symm
  · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hy
    exact absurd h (T.isTangleBand.disjoint i j s t ht)
  · obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hy
    exact absurd h.symm (T.isTangleBand.disjoint j i t s hs)
  · obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hy
    obtain ⟨rfl, rfl⟩ := T.isTangleBand.injective i j s hs t ht h
    rfl

/-- The point set of a component: a loop or an arc. -/
def componentImage : Fin T.numLoops ⊕ Fin T.numArcs → Set (F × ℝ) :=
  Sum.elim (fun i => range (T.closedPart.curve i)) fun i => T.arcCurve i '' Icc 0 1

lemma componentImage_unique {x : F × ℝ} {k l : Fin T.numLoops ⊕ Fin T.numArcs}
    (hk : x ∈ T.componentImage k) (hl : x ∈ T.componentImage l) : k = l := by
  rcases k with i | i <;> rcases l with j | j
  · obtain ⟨s, rfl⟩ := hk
    obtain ⟨t, ht⟩ := hl
    exact congrArg _ (T.isTangleBand.loops.injective i j s t ht.symm).1
  · obtain ⟨s, rfl⟩ := hk
    obtain ⟨t, ht, e⟩ := hl
    exact absurd e.symm (T.isTangleBand.disjoint i j s t ht)
  · obtain ⟨s, hs, rfl⟩ := hk
    obtain ⟨t, e⟩ := hl
    exact absurd e (T.isTangleBand.disjoint j i t s hs)
  · obtain ⟨s, hs, rfl⟩ := hk
    obtain ⟨t, ht, e⟩ := hl
    exact congrArg _ (T.isTangleBand.injective i j s hs t ht e.symm).1

variable [T2Space F]

lemma isClosed_componentImage (k : Fin T.numLoops ⊕ Fin T.numArcs) :
    IsClosed (T.componentImage k) := by
  rcases k with i | i
  · exact T.closedPart.isClosed_range_curve i
  · exact (isCompact_Icc.image_of_continuousOn (T.contMDiffOn_arcCurve i).continuousOn).isClosed

/-- A connected piece of curve in the points of a tangle lies in one component. -/
lemma exists_componentImage_of_preconnected {s : Set ℝ} (hs : IsPreconnected s) {γ : ℝ → F × ℝ}
    (hγ : ContinuousOn γ s) (hmem : ∀ t ∈ s, ∃ k, γ t ∈ T.componentImage k) {t₀ : ℝ}
    (ht₀ : t₀ ∈ s) {k : Fin T.numLoops ⊕ Fin T.numArcs} (hk : γ t₀ ∈ T.componentImage k) :
    ∀ t ∈ s, γ t ∈ T.componentImage k := by
  intro t ht
  by_contra hne
  obtain ⟨k', hk'⟩ := hmem t ht
  have hclosed : IsClosed (⋃ l ∈ ({k}ᶜ : Set _), T.componentImage l) :=
    (toFinite _).isClosed_biUnion fun l _ => T.isClosed_componentImage l
  have hsub : γ '' s ⊆ T.componentImage k ∪ ⋃ l ∈ ({k}ᶜ : Set _), T.componentImage l := by
    refine image_subset_iff.2 fun r hr => ?_
    obtain ⟨l, hl⟩ := hmem r hr
    by_cases e : l = k
    · exact .inl (e ▸ hl)
    · exact .inr (mem_iUnion₂.2 ⟨l, e, hl⟩)
  obtain ⟨u, -, hu, hu'⟩ := isPreconnected_closed_iff.1 (hs.image γ hγ) _ _
    (isClosed_componentImage T k) hclosed hsub ⟨_, mem_image_of_mem γ ht₀, hk⟩
    ⟨_, mem_image_of_mem γ ht, mem_iUnion₂.2 ⟨k', fun e => hne (e ▸ hk'), hk'⟩⟩
  obtain ⟨l, hl, hlu⟩ := mem_iUnion₂.1 hu'
  exact hl (T.componentImage_unique hlu hu)

variable {T}

/-- The inverse of an arc's parametrisation along a continuous curve in its points. -/
lemma exists_continuous_parameter {X : Type*} [TopologicalSpace X] (j : Fin T'.numArcs)
    {γ : X → F × ℝ} (hγ : Continuous γ) (hmem : ∀ x, γ x ∈ T'.arcCurve j '' Icc 0 1) :
    ∃ g : X → ℝ, Continuous g ∧ ∀ x, g x ∈ Icc (0 : ℝ) 1 ∧ T'.arcCurve j (g x) = γ x := by
  set G : Icc (0 : ℝ) 1 → F × ℝ := fun w => T'.arcCurve j w with hG
  have hGc : Continuous G := (T'.contMDiffOn_arcCurve j).continuousOn.domRestrict
  have hemb := (hGc.isClosedEmbedding fun v w e =>
    Subtype.ext (T'.injOn_arcCurve j v.2 w.2 e)).isEmbedding
  choose g hg hgγ using hmem
  refine ⟨g, continuous_subtype_val.comp
    (hemb.continuous_iff.2 ?_ : Continuous fun x => (⟨g x, hg x⟩ : Icc (0 : ℝ) 1)),
    fun x => ⟨hg x, hgγ x⟩⟩
  rw [show G ∘ (fun x => (⟨g x, hg x⟩ : Icc (0 : ℝ) 1)) = γ from funext hgγ]
  exact hγ

omit [T2Space F] in
lemma exists_componentImage_of_mem_support {x : FramedPoint F} (hx : x ∈ T'.support) :
    ∃ k, x.proj ∈ T'.componentImage k := by
  rcases hx with hx | hx
  · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    exact ⟨.inl i, mem_range_self t⟩
  · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hx
    exact ⟨.inr i, mem_image_of_mem _ ht⟩

/-- A loop cannot run in the points of an arc. -/
lemma closedPart_support_subset (h : T.support ⊆ T'.support) :
    T.closedPart.support ⊆ T'.closedPart.support := by
  intro x hx
  obtain ⟨i, t₀, rfl⟩ := mem_iUnion.1 hx
  have hmem : ∀ t, T.loop i t ∈ T'.support := fun t =>
    h (.inl (mem_iUnion.2 ⟨i, mem_range_self t⟩))
  rcases hmem t₀ with hl | ha
  · exact hl
  exfalso
  obtain ⟨j, w, hw, e⟩ := mem_iUnion.1 ha
  have hc : ∀ t, T.closedPart.curve i t ∈ T'.componentImage (.inr j) := fun t =>
    T'.exists_componentImage_of_preconnected isPreconnected_univ
      (T.closedPart.contMDiff_curve i).continuous.continuousOn
      (fun t _ => exists_componentImage_of_mem_support (hmem t)) (mem_univ t₀)
      (k := .inr j) ⟨w, hw, congrArg (·.proj) e⟩ t (mem_univ t)
  obtain ⟨g, hgc, hg⟩ :=
    exists_continuous_parameter j (T.closedPart.contMDiff_curve i).continuous hc
  have hinj : ∀ a ∈ Ico (0 : ℝ) 1, ∀ b ∈ Ico (0 : ℝ) 1, g a = g b → a = b := by
    intro a ha b hb hab
    obtain ⟨-, k, hk⟩ := T.isTangleBand.loops.injective i i a b
      ((hg a).2.symm.trans ((congrArg _ hab).trans (hg b).2))
    have h1 : (k : ℝ) < 1 := by linarith [ha.1, hb.2]
    have h2 : (-1 : ℝ) < k := by linarith [ha.2, hb.1]
    have : k = 0 := by
      have h1' : k < 1 := by exact_mod_cast h1
      have h2' : -1 < k := by exact_mod_cast h2
      omega
    simp [hk, this]
  have h01 : g 1 = g 0 := T'.injOn_arcCurve j (hg 1).1 (hg 0).1 ((hg 1).2.trans
    (((congrArg (fun t => T.closedPart.curve i t) (zero_add (1 : ℝ)).symm).trans
      (T.closedPart.periodic_curve i 0)).trans (hg 0).2.symm))
  have hne : g 0 ≠ g (1 / 2) := fun e => by
    have := hinj 0 (by norm_num) (1 / 2) (by norm_num) e
    norm_num at this
  set m := (g 0 + g (1 / 2)) / 2 with hm
  have hm₁ : m ∈ uIcc (g 0) (g (1 / 2)) := by
    rcases le_total (g 0) (g (1 / 2)) with h | h
    · rw [uIcc_of_le h]; constructor <;> simp only [hm] <;> linarith
    · rw [uIcc_of_ge h]; constructor <;> simp only [hm] <;> linarith
  obtain ⟨a, ha, ham⟩ := intermediate_value_uIcc hgc.continuousOn hm₁
  obtain ⟨b, hb, hbm⟩ := intermediate_value_uIcc (a := (1 : ℝ)) (b := 1 / 2) hgc.continuousOn
    (h01.symm ▸ hm₁)
  rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ha
  rw [uIcc_of_ge (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hb
  have hb1 : b < 1 := lt_of_le_of_ne hb.2 fun e => hne (by
    rw [e, h01] at hbm; linarith)
  have := hinj a ⟨ha.1, by linarith [ha.2]⟩ b ⟨by linarith [hb.1], hb1⟩ (ham.trans hbm.symm)
  exact hne (by
    rw [show a = 1 / 2 by linarith [ha.2, hb.1]] at ham; linarith)

omit [T2Space F] in
/-- An arc has non-zero velocity. -/
lemma arcVelocity_ne_zero (i : Fin T.numArcs) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    arcVelocity (T.arcCurve i) t ≠ 0 :=
  (T.isTangleBand.independent i t ht).ne_zero 0

/-- An arc of a tangle runs through one arc of any tangle with more framed points, by a smooth
change of parameter. -/
lemma exists_arc_reparam (h : T.support ⊆ T'.support) (i : Fin T.numArcs) :
    ∃ (j : Fin T'.numArcs) (u : ℝ → ℝ), ContDiffOn ℝ ∞ u (Icc 0 1) ∧
      MapsTo u (Icc 0 1) (Icc 0 1) ∧ InjOn u (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, T'.arc j (u t) = T.arc i t) ∧
      (∀ b, ∃ c, u (endTime b) = endTime c) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, derivWithin u (Icc 0 1) t ≠ 0 := by
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, T.arc i t ∈ T'.support := fun t ht =>
    h (.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ ht⟩))
  obtain ⟨⟨j, c⟩, hjc⟩ := T'.exists_endPoint_of_mem_support (hmem _ (endTime_mem false))
    (T.isTangleBand.end_boundary i false)
  have hcomp : ∀ t ∈ Icc (0 : ℝ) 1, T.arcCurve i t ∈ T'.componentImage (.inr j) :=
    T'.exists_componentImage_of_preconnected isPreconnected_Icc
      (T.contMDiffOn_arcCurve i).continuousOn
      (fun t ht => exists_componentImage_of_mem_support (hmem t ht)) (endTime_mem false)
      ⟨endTime c, endTime_mem c, congrArg (·.proj) hjc⟩
  obtain ⟨g, hgc, hg⟩ := exists_continuous_parameter (T' := T') j
    (X := Icc (0 : ℝ) 1) (γ := fun t => T.arcCurve i t)
    (T.contMDiffOn_arcCurve i).continuousOn.domRestrict fun t => hcomp t t.2
  let u : ℝ → ℝ := fun t => g (projIcc 0 1 zero_le_one t)
  have huc : Continuous u := hgc.comp continuous_projIcc
  have hu : ∀ t ∈ Icc (0 : ℝ) 1, u t ∈ Icc (0 : ℝ) 1 ∧ T'.arcCurve j (u t) = T.arcCurve i t :=
    fun t ht => by
      have := hg ⟨t, ht⟩
      simpa [u, projIcc_of_mem zero_le_one ht] using this
  have harc : ∀ t ∈ Icc (0 : ℝ) 1, T'.arc j (u t) = T.arc i t := fun t ht =>
    T'.eq_of_mem_support (.inr (mem_iUnion.2 ⟨j, mem_image_of_mem _ (hu t ht).1⟩)) (hmem t ht)
      (hu t ht).2
  have hinj : InjOn u (Icc 0 1) := fun s hs t ht e =>
    T.injOn_arcCurve i hs ht ((hu s hs).2.symm.trans ((congrArg _ e).trans (hu t ht).2))
  have hsmooth : ContDiffOn ℝ ∞ u (Icc 0 1) :=
    contDiffOn_of_curve_reparam (T'.contMDiffOn_arcCurve j)
      (fun w hw => T'.arcVelocity_ne_zero j hw) (T.contMDiffOn_arcCurve i) huc.continuousOn
      (fun t ht => (hu t ht).1) fun t ht => (hu t ht).2
  refine ⟨j, u, hsmooth, fun t ht => (hu t ht).1, hinj, harc, fun b => ?_, fun t ht h0 => ?_⟩
  · obtain ⟨c, hc⟩ := T'.mem_endTimes_of_boundary j (hu _ (endTime_mem b)).1
      ((hu _ (endTime_mem b)).2.symm ▸ T.isTangleBand.end_boundary i b)
    exact ⟨c, hc.symm⟩
  · refine T.arcVelocity_ne_zero i ht ?_
    have hc := mfderivWithin_comp t
      ((T'.contMDiffOn_arcCurve j (u t) (hu t ht).1).mdifferentiableWithinAt (by simp))
      (hsmooth.differentiableOn (by simp) t ht).mdifferentiableWithinAt
      (fun s hs => (hu s hs).1) (uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt
    have e : mfderivWithin 𝓘(ℝ) thickeningModel (T'.arcCurve j ∘ u) (Icc 0 1) t =
        mfderivWithin 𝓘(ℝ) thickeningModel (T.arcCurve i) (Icc 0 1) t :=
      mfderivWithin_congr (fun s hs => (hu s hs).2) (hu t ht).2
    have hu0 : (fderivWithin ℝ u (Icc 0 1) t : ℝ →L[ℝ] ℝ) = 0 :=
      ContinuousLinearMap.ext_ring (fderivWithin_derivWithin.trans h0)
    rw [arcVelocity, ← e, hc, mfderivWithin_eq_fderivWithin, hu0]
    exact map_zero (mfderivWithin 𝓘(ℝ) thickeningModel (T'.arcCurve j) (Icc 0 1) (u t))

omit [T2Space F] in
/-- Renumbering the arcs and changing their parameters by smooth bijections of the interval, and
exchanging the loops for others in the same points, keeps a tangle. -/
lemma isTangleBand_reparam (T : Tangle F) {n m : ℕ} {loop : Fin n → ℝ → FramedPoint F}
    (hloop : IsFramedLinkBand loop) (hsub : ∀ i t, loop i t ∈ T.closedPart.support)
    {σ : Fin m → Fin T.numArcs} (hσ : Function.Injective σ) {v : Fin m → ℝ → ℝ}
    (hv : ∀ i, ContDiffOn ℝ ∞ (v i) (Icc 0 1)) (hm : ∀ i, MapsTo (v i) (Icc 0 1) (Icc 0 1))
    (hinj : ∀ i, InjOn (v i) (Icc 0 1)) {r : Fin m → Bool}
    (hend : ∀ i b, v i (endTime b) = endTime (xor (r i) b))
    (hd : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, derivWithin (v i) (Icc 0 1) t ≠ 0) :
    IsTangleBand loop fun i t => T.arc (σ i) (v i t) := by
  have hvel : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, arcVelocity (fun t => T.arcCurve (σ i) (v i t)) t =
      derivWithin (v i) (Icc 0 1) t • arcVelocity (T.arcCurve (σ i)) (v i t) := by
    intro i t ht
    have hu0 : (fderivWithin ℝ (v i) (Icc 0 1) t : ℝ →L[ℝ] ℝ) 1 =
        derivWithin (v i) (Icc 0 1) t • (1 : ℝ) :=
      fderivWithin_derivWithin.trans (mul_one _).symm
    rw [arcVelocity, show (fun t => T.arcCurve (σ i) (v i t)) = T.arcCurve (σ i) ∘ v i from rfl,
      mfderivWithin_comp t
        ((T.contMDiffOn_arcCurve (σ i) _ (hm i ht)).mdifferentiableWithinAt (by simp))
        ((hv i).differentiableOn (by simp) t ht).mdifferentiableWithinAt
        (fun s hs => hm i hs) (uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt,
      mfderivWithin_eq_fderivWithin]
    exact (congrArg _ hu0).trans (map_smul
      (mfderivWithin 𝓘(ℝ) thickeningModel (T.arcCurve (σ i)) (Icc 0 1) (v i t)) _ _)
  have hioo : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, v i t ∈ Ioo (0 : ℝ) 1 := fun i t ht => by
    refine (exists_endTime_eq (hm i (Ioo_subset_Icc_self ht))).resolve_right ?_
    rintro ⟨b, hb⟩
    have := hinj i (endTime_mem (xor (r i) b)) (Ioo_subset_Icc_self ht)
      (by rw [hend, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor, hb])
    cases hc : xor (r i) b <;> simp [hc, endTime] at this <;> linarith [ht.1, ht.2]
  refine ⟨hloop, fun i => (T.isTangleBand.smooth (σ i)).comp (hv i).contMDiffOn (hm i),
    fun i j s hs t ht e => ?_, fun i j s t ht e => ?_, fun i t => ?_,
    fun i t ht => T.isTangleBand.arc_height _ _ (hm i ht), fun i t => ?_,
    fun i t ht => T.isTangleBand.arc_interior _ _ (hioo i t ht),
    fun i b => ?_, fun i b => ?_, fun i t ht => ?_, fun i b => ?_, fun p q hpq hb => ?_⟩
  · obtain ⟨e₁, e₂⟩ := T.isTangleBand.injective _ _ _ (hm i hs) _ (hm j ht) e
    obtain rfl := hσ e₁
    exact ⟨rfl, hinj i hs ht e₂⟩
  · obtain ⟨k, w, hw⟩ := mem_iUnion.1 (hsub i s)
    exact T.isTangleBand.disjoint k (σ j) w _ (hm j ht) ((congrArg (·.proj) hw).trans e)
  · obtain ⟨k, w, hw⟩ := mem_iUnion.1 (hsub i t)
    exact hw ▸ T.isTangleBand.loop_height k w
  · obtain ⟨k, w, hw⟩ := mem_iUnion.1 (hsub i t)
    exact hw ▸ T.isTangleBand.loop_interior k w
  · rw [hend]; exact T.isTangleBand.end_boundary _ _
  · show (arcVelocity (fun t => T.arcCurve (σ i) (v i t)) (endTime b)).1 0 ≠ 0
    rw [hvel i _ (endTime_mem b), hend]
    exact mul_ne_zero (hd i _ (endTime_mem b)) (T.isTangleBand.transverse _ _)
  · show LinearIndependent ℝ ![arcVelocity (fun t => T.arcCurve (σ i) (v i t)) t, _]
    rw [hvel i t ht]
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    rw [smul_smul] at hab
    obtain ⟨h₁, h₂⟩ := LinearIndependent.pair_iff.1
      (T.isTangleBand.independent (σ i) (v i t) (hm i ht)) _ _ hab
    exact ⟨(mul_eq_zero.1 h₁).resolve_right (hd i t ht), h₂⟩
  · rw [hend]; exact T.isTangleBand.vertical _ _
  · simp only [hend] at hb ⊢
    refine T.isTangleBand.heights_ne (σ p.1, xor (r p.1) p.2) (σ q.1, xor (r q.1) q.2)
        (fun e => ?_) hb
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    obtain ⟨i, b⟩ := p
    obtain ⟨i', b'⟩ := q
    obtain rfl : i = i' := hσ e₁
    cases hri : r i <;> cases b <;> cases b' <;> simp_all

end Tangle

namespace StatedTangle

variable [T2Space F] {α β : StatedTangle F}

open Tangle

/-- Stated tangles with the same framed points and the same signs there are isotopic. -/
theorem isIsotopic_of_support_eq (h : α.support = β.support)
    (hs : ∀ p q, (α.endPoint p).proj = (β.endPoint q).proj → β.state q = α.state p) :
    α.IsIsotopic β := by
  obtain ⟨e', r', Φ, hΦ, hband, hΦ0, hΦ1, hΦsub⟩ := FramedLink.exists_family_of_support_eq
    (L := α.closedPart) (L' := β.closedPart)
    ((closedPart_support_subset h.subset).antisymm (closedPart_support_subset h.symm.subset))
  choose σ u hu hm hinj harc hend hd using
    fun i => exists_arc_reparam (T := α.toTangle) (T' := β.toTangle) h.subset i
  choose τ w _ hwm _ hwarc _ _ using
    fun j => exists_arc_reparam (T := β.toTangle) (T' := α.toTangle) h.symm.subset j
  have hστ : ∀ i, τ (σ i) = i := fun i =>
    (α.isTangleBand.injective _ i _ (hwm _ (hm i (endTime_mem false))) _
      (endTime_mem false)
      (congrArg (·.proj) ((hwarc _ _ (hm i (endTime_mem false))).trans
        (harc i _ (endTime_mem false))))).1
  have hτσ : ∀ j, σ (τ j) = j := fun j =>
    (β.isTangleBand.injective _ j _ (hm _ (hwm j (endTime_mem false))) _
      (endTime_mem false)
      (congrArg (·.proj) ((harc _ _ (hwm j (endTime_mem false))).trans
        (hwarc j _ (endTime_mem false))))).1
  let e : Fin α.numArcs ≃ Fin β.numArcs := ⟨σ, τ, hστ, hτσ⟩
  have hr : ∀ i, ∃ r : Bool, ∀ b, u i (endTime b) = endTime (xor r b) := fun i => by
    obtain ⟨c₀, h₀⟩ := hend i false
    obtain ⟨c₁, h₁⟩ := hend i true
    have hne : c₀ ≠ c₁ := fun e => by
      have := hinj i (endTime_mem false) (endTime_mem true)
        (h₀.trans ((congrArg _ e).trans h₁.symm))
      simp [endTime] at this
    refine ⟨c₀, fun b => ?_⟩
    cases b
    · simpa using h₀
    · rw [h₁]; cases c₀ <;> cases c₁ <;> simp_all
  choose r hr using hr
  let L : Fin α.numArcs → ℝ → ℝ := fun i t => if r i then 1 - t else t
  let c : ℝ → ℝ := Real.smoothTransition
  let v : Fin α.numArcs → ℝ → ℝ → ℝ := fun i s t => (1 - c s) * u i t + c s * L i t
  have hc : ∀ s, c s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hL : ∀ i, ContDiff ℝ ∞ (L i) := fun i => by
    cases hri : r i <;> simp only [L, hri, if_true, Bool.false_eq_true, if_false] <;> fun_prop
  have hLm : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, L i t ∈ Icc (0 : ℝ) 1 := fun i t ht => by
    cases hri : r i <;> simp only [L, hri, if_true, Bool.false_eq_true, if_false]
    exacts [ht, ⟨by linarith [ht.2], by linarith [ht.1]⟩]
  have hvm : ∀ i s, MapsTo (v i s) (Icc 0 1) (Icc 0 1) := fun i s t ht =>
    convex_Icc (0 : ℝ) 1 (hm i ht) (hLm i t ht) (sub_nonneg.2 (hc s).2) (hc s).1
      (sub_add_cancel 1 (c s))
  have hvs : ∀ i s, ContDiffOn ℝ ∞ (v i s) (Icc 0 1) := fun i s =>
    (contDiffOn_const.mul (hu i)).add (contDiffOn_const.mul (hL i).contDiffOn)
  have hvend : ∀ i s b, v i s (endTime b) = endTime (xor (r i) b) := fun i s b => by
    have : L i (endTime b) = endTime (xor (r i) b) := by
      cases hri : r i <;> cases b <;> simp [L, hri, endTime]
    simp only [v, hr, this]; ring
  -- both parts change monotonically in the same sense
  have hsign : ∀ i, ∃ d : ℝ, ∀ s, StrictMonoOn (fun t => d * v i s t) (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, derivWithin (v i s) (Icc 0 1) t ≠ 0 := fun i => by
    refine ⟨if r i then -1 else 1, fun s => ?_⟩
    set d : ℝ := if r i then -1 else 1 with hd'
    have hd0 : d ≠ 0 := by cases hri : r i <;> simp [hd', hri]
    have hmono : StrictMonoOn (fun t => d * u i t) (Icc 0 1) := by
      refine ContinuousOn.strictMonoOn_of_injOn_Icc zero_le_one ?_
        (continuousOn_const.mul (hu i).continuousOn)
        fun a ha b hb e => hinj i ha hb (mul_left_cancel₀ hd0 e)
      have h₀ := hr i false
      have h₁ := hr i true
      simp only [endTime, cond_false, cond_true] at h₀ h₁
      cases hri : r i <;> simp only [hri, Bool.xor_false, Bool.xor_true, Bool.not_false,
        Bool.not_true, cond_false, cond_true] at h₀ h₁ <;> simp [hd', hri, h₀, h₁]
    have hLd : ∀ t, HasDerivAt (fun t => d * L i t) 1 t := fun t => by
      cases hri : r i <;> simp [hd', L, hri] <;> exact hasDerivAt_id' t
    have hdu : ∀ t ∈ Icc (0 : ℝ) 1, 0 < d * derivWithin (u i) (Icc 0 1) t := fun t ht => by
      refine lt_of_le_of_ne ?_ (mul_ne_zero hd0 (hd i t ht)).symm
      have := hmono.monotoneOn.derivWithin_nonneg (x := t)
      rwa [derivWithin_const_mul _ ((hu i).differentiableOn (by simp) t ht)] at this
    have hdv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t => d * v i s t)
        ((1 - c s) * (d * derivWithin (u i) (Icc 0 1) t) + c s) (Icc 0 1) t := fun t ht => by
      have h := ((((hu i).differentiableOn (by simp) t ht).hasDerivWithinAt.const_mul d).const_mul
        (1 - c s)).add (((hLd t).hasDerivWithinAt (s := Icc 0 1)).const_mul (c s))
      refine (h.congr_deriv (by ring)).congr (fun x _ => ?_) ?_ <;> simp only [v, Pi.add_apply] <;>
        ring
    have hpos : ∀ t ∈ Icc (0 : ℝ) 1,
        0 < (1 - c s) * (d * derivWithin (u i) (Icc 0 1) t) + c s := fun t ht => by
      rcases eq_or_lt_of_le (hc s).1 with h0 | h0
      · rw [← h0]; simpa using hdu t ht
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 (hc s).2) (hdu t ht).le) h0
    refine ⟨fun a ha b hb hab => ?_, fun t ht h0 => ?_⟩
    · refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 1)
        (continuousOn_const.mul (hvs i s).continuousOn)
        (fun t ht => (hdv t (interior_subset ht)).mono interior_subset)
        (fun t ht => hpos t (interior_subset ht)) ha hb hab
    · have := ((hdv t ht).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)).symm
      rw [derivWithin_const_mul _ ((hvs i s).differentiableOn (by simp) t ht), h0, mul_zero]
        at this
      exact (hpos t ht).ne' this
  choose d hd' using hsign
  refine .rel _ _ ⟨e, r, ⟨e', r', Φ, fun i p => β.arc (σ i) (v i p.1 p.2), hΦ, fun i => ?_,
    fun s => ?_, hΦ0, fun i t ht => ?_, hΦ1, fun i t ht => ?_⟩, fun i b => ?_⟩
  · have hfst : ContDiff ℝ ∞ fun p : ℝ × ℝ => c p.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    exact (β.isTangleBand.smooth (σ i)).comp
      (((contDiff_const.sub hfst).contDiffOn.mul ((hu i).comp contDiffOn_snd fun p hp => hp.2)).add
        (hfst.contDiffOn.mul ((hL i).comp contDiff_snd).contDiffOn)).contMDiffOn
      fun p hp => hvm i p.1 hp.2
  · exact β.toTangle.isTangleBand_reparam (hband s) (fun i t => hΦsub i (s, t)) e.injective
      (fun i => hvs i s) (fun i => hvm i s)
      (fun i a ha b hb e => ((hd' i s).1.injOn ha hb (congrArg (d i * ·) e)))
      (fun i b => hvend i s b) fun i => (hd' i s).2
  · simpa [v, c, Real.smoothTransition.zero] using harc i t ht
  · simp [v, c, L, e, Real.smoothTransition.one]
  · refine hs (i, b) (e i, xor (r i) b) ?_
    show _ = (β.arc (σ i) (endTime (xor (r i) b))).proj
    rw [← hr i b]
    exact congrArg (·.proj) (harc i _ (endTime_mem b)).symm

/-- Stated tangles with the same framed points and the same signed ends are isotopic. -/
theorem isIsotopic_of_statedEnds_eq (h : α.support = β.support)
    (hs : α.statedEnds = β.statedEnds) : α.IsIsotopic β := by
  refine isIsotopic_of_support_eq h fun p q e => ?_
  obtain ⟨q', hq'⟩ : ((α.endPoint p).proj, α.state p) ∈ β.statedEnds := hs ▸ ⟨p, rfl⟩
  obtain rfl : q' = q := β.endPoint_injective ((congrArg Prod.fst hq').trans e)
  exact congrArg Prod.snd hq'

end StatedTangle

end Skein

end Canon

end
