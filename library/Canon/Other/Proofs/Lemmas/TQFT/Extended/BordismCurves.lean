import Canon.Other.Proofs.Lemmas.Manifold.UnitSpeedCurve
import Canon.Other.Proofs.Lemmas.TQFT.Extended.SideShift
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# A bordism consists of arcs and circles

Each component of the prolonged curve of a Moore bordism is run through at unit speed, either
periodically, staying strictly between the two ends, or injectively, running at either side along
the line over an end point. So a bordism between finite sets of points consists of finitely many
circles and of arcs that pair the end points.

## Main definitions

* `MooreBordism.IsCurve M γ`: `γ` runs through the prolonged curve of `M` at unit speed.
* `MooreBordism.EndsAtSource γ x`, `MooreBordism.EndsAtTarget γ y`: for large times `γ` runs out
  along the line over `x`, respectively `y`.

## Main results

* `MooreBordism.exists_isCurve`: every point is on a curve, which is a circle or an arc.
* `MooreBordism.exists_endsAtSource`, `MooreBordism.exists_endsAtTarget`: an arc at each end point.
* `MooreBordism.finite_components`: there are finitely many components.
-/

open Set Filter Topology Function
open scoped ContDiff

noncomputable section

namespace Canon

/-- The product of the line and `ℓ²` with the inner product of a Hilbert sum. -/
def timeSpaceEquiv : (ℝ × BordismAmbient) ≃L[ℝ] WithLp 2 (ℝ × BordismAmbient) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ BordismAmbient).symm

/-- A horizontal vector has its length in the Hilbert sum. -/
theorem norm_timeSpaceEquiv_horizontal (a : ℝ) :
    ‖timeSpaceEquiv (a, 0)‖ = |a| := by
  rw [WithLp.prod_norm_eq_of_L2]
  simp [timeSpaceEquiv, Real.sqrt_sq_eq_abs]

/-- The image of a submanifold under a continuous linear equivalence is a submanifold. -/
theorem IsSubmanifold.image_equiv {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {d : ℕ} {S : Set V} (hS : IsSubmanifold d S)
    (e : V ≃L[ℝ] W) : IsSubmanifold d (e '' S) := by
  let G : SignedSubmanifold.Retractable V W :=
    { toFun := e
      invFun := e.symm
      source := univ
      target := univ
      isOpen_source := isOpen_univ
      isOpen_target := isOpen_univ
      contDiffOn_toFun := e.contDiff.contDiffOn
      contDiffOn_invFun := e.symm.contDiff.contDiffOn
      map_source := fun _ _ ↦ trivial
      left_inv := fun x _ ↦ e.symm_apply_apply x }
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨c, hc⟩ := hS p hp
  exact ⟨G.chart (subset_univ S) c, trivial, by simpa [G] using hc⟩

variable {ε : Type*} [InvolutiveNeg ε] {X Y : BordismPoints ε}

namespace MooreBordism

variable (M : MooreBordism X Y)

/-- The prolonged curve of a bordism is closed. -/
theorem isClosed_carrier : IsClosed M.toSubmanifold.carrier := by
  have h : M.toSubmanifold.carrier = Iic (0 : ℝ) ×ˢ X.toSubmanifold.carrier ∪
      (M.toSubmanifold.carrier ∩ Icc 0 M.length ×ˢ univ ∪
        Ici M.length ×ˢ Y.toSubmanifold.carrier) := by
    ext q
    constructor
    · intro hq
      rcases le_total q.1 0 with h | h
      · exact Or.inl ⟨h, ((M.mem_iff_of_neg h).1.1 hq).2⟩
      rcases le_total q.1 M.length with h' | h'
      · exact Or.inr (Or.inl ⟨hq, ⟨h, h'⟩, trivial⟩)
      · exact Or.inr (Or.inr ⟨h', ((M.mem_iff_of_length_le h').1.1 hq).2⟩)
    · rintro (⟨h, hq⟩ | ⟨hq, -⟩ | ⟨h, hq⟩)
      exacts [(M.mem_iff_of_neg h).1.2 ⟨trivial, hq⟩, hq,
        (M.mem_iff_of_length_le h).1.2 ⟨trivial, hq⟩]
  rw [h]
  exact (isClosed_Iic.prod X.isCompact.isClosed).union
    (M.isCompact_slab.isClosed.union (isClosed_Ici.prod Y.isCompact.isClosed))

/-- `γ` runs through the prolonged curve of `M` at unit speed. -/
def IsCurve (γ : ℝ → ℝ × BordismAmbient) : Prop :=
  IsUnitCurve (timeSpaceEquiv '' M.toSubmanifold.carrier) (timeSpaceEquiv ∘ γ) univ

/-- For large times `γ` runs backwards in time along the line over `x`. -/
def EndsAtSource (γ : ℝ → ℝ × BordismAmbient) (x : BordismAmbient) : Prop :=
  ∃ c : ℝ, ∀ᶠ t in atTop, γ t = (c - t, x)

/-- For large times `γ` runs forwards in time along the line over `y`. -/
def EndsAtTarget (γ : ℝ → ℝ × BordismAmbient) (y : BordismAmbient) : Prop :=
  ∃ c : ℝ, ∀ᶠ t in atTop, γ t = (t + c, y)

variable {M} {γ : ℝ → ℝ × BordismAmbient}

theorem IsCurve.contDiff (h : M.IsCurve γ) : ContDiff ℝ ∞ γ := by
  have := timeSpaceEquiv.symm.contDiff.comp (contDiffOn_univ.1 h.contDiffOn)
  simpa [Function.comp_def] using this

theorem IsCurve.mem (h : M.IsCurve γ) (t : ℝ) : γ t ∈ M.toSubmanifold.carrier :=
  timeSpaceEquiv.injective.mem_set_image.1 (h.mapsTo (mem_univ t))

theorem IsCurve.range_eq_connectedComponentIn (h : M.IsCurve γ) (t : ℝ) :
    range γ = connectedComponentIn M.toSubmanifold.carrier (γ t) := by
  have he : IsUnitCurve (timeSpaceEquiv '' M.toSubmanifold.carrier) (timeSpaceEquiv ∘ γ) univ := h
  refine timeSpaceEquiv.injective.image_injective ?_
  rw [← range_comp, he.range_eq_connectedComponentIn
      (M.toSubmanifold.isSubmanifold.image_equiv _) t]
  exact (timeSpaceEquiv.toHomeomorph.image_connectedComponentIn (h.mem t)).symm

/-- The reversed curve. -/
theorem IsCurve.comp_neg (h : M.IsCurve γ) : M.IsCurve (fun t ↦ γ (-t)) := by
  have := IsUnitCurve.comp_neg h isOpen_univ
  rwa [preimage_univ] at this

/-- An injective curve leaves every compact set. -/
theorem IsCurve.tendsto_cocompact (h : M.IsCurve γ) (hi : Injective γ) :
    Tendsto γ (cocompact ℝ) (cocompact (ℝ × BordismAmbient)) := by
  have h1 := IsUnitCurve.tendsto_cocompact (M.toSubmanifold.isSubmanifold.image_equiv _) h
    (timeSpaceEquiv.toHomeomorph.isClosed_image.2 M.isClosed_carrier)
    (timeSpaceEquiv.injective.comp hi)
  simpa [Function.comp_def] using
    (timeSpaceEquiv.symm.toHomeomorph.isClosedEmbedding.tendsto_cocompact).comp h1

/-- Over a set of points a curve runs along one line at unit speed. -/
theorem IsCurve.exists_eq_on_ray (h : M.IsCurve γ) (Z : BordismPoints ε) {T : ℝ}
    (hZ : ∀ t ∈ Ioi T, (γ t).2 ∈ Z.toSubmanifold.carrier) :
    ∃ z ∈ Z.toSubmanifold.carrier, ∃ c : ℝ,
      (∀ t, T < t → γ t = (t + c, z)) ∨ ∀ t, T < t → γ t = (c - t, z) := by
  have hγ : ContDiff ℝ ∞ γ := h.contDiff
  have hT : T + 1 ∈ Ioi T := by simp
  have hz : ∀ t ∈ Ioi T, (γ t).2 = (γ (T + 1)).2 := fun t ht ↦
    (isPreconnected_Ioi (a := T)).constant_of_mapsTo Z.finite_carrier.isDiscrete
        hγ.continuous.snd.continuousOn hZ ht hT
  set a : ℝ → ℝ := fun t ↦ (γ t).1
  have ha : ContDiff ℝ ∞ a := hγ.fst
  have habs : ∀ t ∈ Ioi T, deriv a t = 1 ∨ deriv a t = -1 := fun t ht ↦ by
    have hd : HasDerivAt γ (deriv a t, 0) t := by
      refine (((ha.differentiable (by simp) t).hasDerivAt).prodMk
        (hasDerivAt_const t (γ (T + 1)).2)).congr_of_eventuallyEq ?_
      exact eventuallyEq_of_mem (Ioi_mem_nhds ht) fun u hu ↦ Prod.ext rfl (hz u hu)
    have hn := IsUnitCurve.norm_deriv h t (mem_univ t)
    have he : HasDerivAt (⇑timeSpaceEquiv ∘ γ) (timeSpaceEquiv (deriv a t, 0)) t :=
      timeSpaceEquiv.hasFDerivAt.comp_hasDerivAt t hd
    rw [he.deriv, norm_timeSpaceEquiv_horizontal] at hn
    exact (abs_eq zero_le_one).1 hn
  have hconst : ∀ t ∈ Ioi T, deriv a t = deriv a (T + 1) := fun t ht ↦ by
    by_contra hne
    have hd : Continuous (deriv a) := ha.continuous_deriv (by simp)
    obtain ⟨u, hu, hu0⟩ : ∃ u ∈ Ioi T, deriv a u = 0 := by
      rcases habs t ht with h₁ | h₁ <;> rcases habs _ hT with h₂ | h₂
      · exact absurd (h₁.trans h₂.symm) hne
      · exact isPreconnected_Ioi.intermediate_value hT ht hd.continuousOn (by simp [h₁, h₂])
      · exact isPreconnected_Ioi.intermediate_value ht hT hd.continuousOn (by simp [h₁, h₂])
      · exact absurd (h₁.trans h₂.symm) hne
    rcases habs u hu with h₁ | h₁ <;> simp [h₁] at hu0
  have hlin : EqOn a (fun t ↦ deriv a (T + 1) * (t - (T + 1)) + a (T + 1)) (Ioi T) :=
    isOpen_Ioi.eqOn_of_deriv_eq isPreconnected_Ioi (ha.differentiable (by simp)).differentiableOn
      (((differentiable_id.sub_const _).const_mul _).add_const _).differentiableOn
      (fun t ht ↦ by simpa using hconst t ht) hT (by simp)
  refine ⟨(γ (T + 1)).2, hZ _ hT, ?_⟩
  rcases habs _ hT with h₁ | h₁
  · exact ⟨a (T + 1) - (T + 1), Or.inl fun t ht ↦ Prod.ext
      ((hlin ht).trans (by simp only [h₁]; ring)) (hz t ht)⟩
  · exact ⟨a (T + 1) + (T + 1), Or.inr fun t ht ↦ Prod.ext
      ((hlin ht).trans (by simp only [h₁]; ring)) (hz t ht)⟩

/-- The line outwards over an end point lies in the component of each of its points. -/
theorem ray_subset_component (M : MooreBordism X Y) {q : ℝ × BordismAmbient}
    (hq : q ∈ M.toSubmanifold.carrier) :
    (q.1 ≤ 0 → Iic q.1 ×ˢ {q.2} ⊆ connectedComponentIn M.toSubmanifold.carrier q) ∧
      (M.length ≤ q.1 → Ici q.1 ×ˢ {q.2} ⊆ connectedComponentIn M.toSubmanifold.carrier q) := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · refine (isPreconnected_Iic.prod isPreconnected_singleton).subset_connectedComponentIn
      ⟨mem_Iic.2 le_rfl, rfl⟩ ?_
    rintro ⟨a, b⟩ ⟨ha : a ≤ q.1, rfl : b = q.2⟩
    exact (M.mem_iff_of_neg (show a ≤ 0 from ha.trans h0)).1.2
      ⟨trivial, ((M.mem_iff_of_neg h0).1.1 hq).2⟩
  · refine (isPreconnected_Ici.prod isPreconnected_singleton).subset_connectedComponentIn
      ⟨mem_Ici.2 le_rfl, rfl⟩ ?_
    rintro ⟨a, b⟩ ⟨ha : q.1 ≤ a, rfl : b = q.2⟩
    exact (M.mem_iff_of_length_le (show M.length ≤ a from h0.trans ha)).1.2
      ⟨trivial, ((M.mem_iff_of_length_le h0).1.1 hq).2⟩

/-- A periodic curve stays strictly between the two ends. -/
theorem IsCurve.fst_mem_Ioo_of_periodic (h : M.IsCurve γ) {T : ℝ} (hT : 0 < T)
    (hper : Periodic γ T) (t : ℝ) : (γ t).1 ∈ Ioo 0 M.length := by
  have hb : IsCompact (range γ) := by
    rw [← hper.image_Icc hT 0]
    exact isCompact_Icc.image h.contDiff.continuous
  obtain ⟨⟨l, hl⟩, u, hu⟩ := (hb.image continuous_fst).isBounded.bddBelow,
    (hb.image continuous_fst).isBounded.bddAbove
  rw [← range_comp] at hl hu
  by_contra hout
  simp only [mem_Ioo, not_and_or, not_lt] at hout
  rcases hout with h0 | h0
  · have := (M.ray_subset_component (h.mem t)).1 h0
      (show (min (γ t).1 l - 1, (γ t).2) ∈ Iic (γ t).1 ×ˢ {(γ t).2} from
        ⟨by simp only [mem_Iic]; linarith [min_le_left (γ t).1 l], rfl⟩)
    rw [← h.range_eq_connectedComponentIn t] at this
    obtain ⟨s, hs⟩ := this
    have hs' := hl ⟨s, rfl⟩
    simp only [Function.comp_apply, hs] at hs'
    linarith [min_le_right (γ t).1 l]
  · have := (M.ray_subset_component (h.mem t)).2 h0
      (show (max (γ t).1 u + 1, (γ t).2) ∈ Ici (γ t).1 ×ˢ {(γ t).2} from
        ⟨by simp only [mem_Ici]; linarith [le_max_left (γ t).1 u], rfl⟩)
    rw [← h.range_eq_connectedComponentIn t] at this
    obtain ⟨s, hs⟩ := this
    have hs' := hu ⟨s, rfl⟩
    simp only [Function.comp_apply, hs] at hs'
    linarith [le_max_right (γ t).1 u]

/-- An injective curve ends at a source or at a target point. -/
theorem IsCurve.endsAt (h : M.IsCurve γ) (hi : Injective γ) :
    (∃ x ∈ X.toSubmanifold.carrier, EndsAtSource γ x) ∨
      ∃ y ∈ Y.toSubmanifold.carrier, EndsAtTarget γ y := by
  obtain ⟨T, hT⟩ := eventually_atTop.1
    ((h.tendsto_cocompact hi).mono_left atTop_le_cocompact M.isCompact_slab.compl_mem_cocompact)
  have hγ : ContDiff ℝ ∞ γ := h.contDiff
  have hout : ∀ t ∈ Ioi T, (γ t).1 < 0 ∨ M.length < (γ t).1 := fun t ht ↦ by
    by_contra hc
    push Not at hc
    exact hT t (mem_Ioi.1 ht).le ⟨h.mem t, ⟨hc.1, hc.2⟩, trivial⟩
  have hgap : ∀ t ∈ Ioi T, (γ t).1 ≠ 0 := fun t ht e ↦ by
    rcases hout t ht with h' | h' <;> linarith [M.length_nonneg]
  have hside : (∀ t ∈ Ioi T, (γ t).1 < 0) ∨ ∀ t ∈ Ioi T, M.length < (γ t).1 := by
    by_contra hc
    push Not at hc
    obtain ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩ := hc
    have hb'' : (γ b).1 < 0 := (hout b hb).resolve_right (not_lt.2 hb')
    obtain ⟨t, ht, ht0⟩ := isPreconnected_Ioi.intermediate_value hb ha
      (hγ.continuous.fst.continuousOn) ⟨hb''.le, ha'⟩
    exact hgap t ht ht0
  rcases hside with hs | hs
  · obtain ⟨x, hx, c, hc⟩ := h.exists_eq_on_ray X (T := T) fun t ht ↦
      ((M.mem_iff_of_neg (hs t ht).le).1.1 (h.mem t)).2
    rcases hc with hc | hc
    · refine absurd (hs (max (T + 1) (1 - c)) ?_) ?_
      · simp
      · rw [hc _ (by simp)]; simp only; linarith [le_max_right (T + 1) (1 - c)]
    · exact Or.inl ⟨x, hx, c, eventually_gt_atTop T |>.mono hc⟩
  · obtain ⟨y, hy, c, hc⟩ := h.exists_eq_on_ray Y (T := T) fun t ht ↦
      ((M.mem_iff_of_length_le (hs t ht).le).1.1 (h.mem t)).2
    rcases hc with hc | hc
    · exact Or.inr ⟨y, hy, c, eventually_gt_atTop T |>.mono hc⟩
    · refine absurd (hs (max (T + 1) c) ?_) ?_
      · simp
      · rw [hc _ (by simp)]; simp only; linarith [le_max_right (T + 1) c, M.length_nonneg]

/-- An arc does not end twice at the same end. -/
theorem endsAt_injective (hi : Injective γ) {z : BordismAmbient} :
    ¬ (EndsAtSource γ z ∧ EndsAtSource (fun t ↦ γ (-t)) z) ∧
      ¬ (EndsAtTarget γ z ∧ EndsAtTarget (fun t ↦ γ (-t)) z) := by
  constructor <;> rintro ⟨⟨c, hc⟩, c', hc'⟩
  all_goals
    obtain ⟨T, hT⟩ := eventually_atTop.1 (hc.and hc')
    set u := max T 0 + |c - c'| + 1
    have hu : T ≤ u ∧ T ≤ u + c' - c ∧ T ≤ u + c - c' ∧ 0 < u + c' - c ∧ 0 < u + c - c'
        ∧ 0 < u := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith [le_max_left T 0, le_max_right T 0,
        neg_abs_le (c - c'), le_abs_self (c - c')]
  · have := hi ((hT u hu.1).1.trans (show (c - u, z) = γ (-(u + c' - c)) by
      rw [show γ (-(u + c' - c)) = _ from (hT (u + c' - c) hu.2.1).2]
      congr 1; ring))
    linarith [hu.2.2.2.1, hu.2.2.2.2.2]
  · have := hi ((hT u hu.1).1.trans (show (u + c, z) = γ (-(u + c - c')) by
      rw [show γ (-(u + c - c')) = _ from (hT (u + c - c') hu.2.2.1).2]
      congr 1; ring))
    linarith [hu.2.2.2.2.1, hu.2.2.2.2.2]

/-- Every point is on a curve, which is a circle strictly between the ends or an arc with an end
at either side. -/
theorem exists_isCurve {p : ℝ × BordismAmbient} (hp : p ∈ M.toSubmanifold.carrier) :
    ∃ γ, M.IsCurve γ ∧ γ 0 = p ∧ range γ = connectedComponentIn M.toSubmanifold.carrier p ∧
      ((∃ T > 0, Periodic γ T ∧ InjOn γ (Ico 0 T) ∧ ∀ t, (γ t).1 ∈ Ioo 0 M.length) ∨
        Injective γ ∧ ∀ γ' ∈ ({γ, fun t ↦ γ (-t)} : Set (ℝ → ℝ × BordismAmbient)),
          (∃ x ∈ X.toSubmanifold.carrier, EndsAtSource γ' x) ∨
            ∃ y ∈ Y.toSubmanifold.carrier, EndsAtTarget γ' y) := by
  obtain ⟨δ, hδ, h0⟩ := (M.toSubmanifold.isSubmanifold.image_equiv
      timeSpaceEquiv).exists_isUnitCurve
    (timeSpaceEquiv.toHomeomorph.isClosed_image.2 M.isClosed_carrier) (mem_image_of_mem _ hp)
  have hγ : M.IsCurve (timeSpaceEquiv.symm ∘ δ) := by
    simpa [IsCurve, ← Function.comp_assoc] using hδ
  have hγ0 : (timeSpaceEquiv.symm ∘ δ) 0 = p := by simp [h0]
  refine ⟨_, hγ, hγ0, hγ0 ▸ hγ.range_eq_connectedComponentIn 0, ?_⟩
  rcases IsUnitCurve.periodic_or_injective (M.toSubmanifold.isSubmanifold.image_equiv _) hδ with
    hi | ⟨T, hT, hper, hinj⟩
  · refine Or.inr ⟨timeSpaceEquiv.symm.injective.comp hi, ?_⟩
    rintro γ' (rfl | rfl)
    · exact hγ.endsAt (timeSpaceEquiv.symm.injective.comp hi)
    · exact hγ.comp_neg.endsAt ((timeSpaceEquiv.symm.injective.comp hi).comp neg_injective)
  · have hperγ : Periodic (timeSpaceEquiv.symm ∘ δ) T := hper.comp _
    refine Or.inl ⟨T, hT, hperγ,
      timeSpaceEquiv.symm.injective.comp_injOn hinj, fun t ↦ ?_⟩
    exact hγ.fst_mem_Ioo_of_periodic hT hperγ t

/-- A curve through a point of a line over an end point, far enough out, is an arc which ends
there in one of its directions. -/
theorem IsCurve.injective_of_fst_notMem_Ioo (h : M.IsCurve γ) {t : ℝ}
    (ht : (γ t).1 ∉ Ioo 0 M.length) : Injective γ := by
  rcases IsUnitCurve.periodic_or_injective (M.toSubmanifold.isSubmanifold.image_equiv _) h with
    hi | ⟨T, hT, hper, -⟩
  · exact Injective.of_comp hi
  · have hperγ : Periodic γ T := fun s ↦ timeSpaceEquiv.injective (hper s)
    exact absurd (h.fst_mem_Ioo_of_periodic hT hperγ t) ht

/-- A curve with points arbitrarily far out over a point has them for large times in one of its
directions. -/
theorem IsCurve.exists_frequently (h : M.IsCurve γ) {x : BordismAmbient} {P : ℝ → Prop}
    (hray : ∀ R, ∃ a, R < |a| ∧ P a ∧ (a, x) ∈ range γ) :
    ∃ γ', (γ' = γ ∨ γ' = fun t ↦ γ (-t)) ∧ ∃ᶠ t in atTop, (γ' t).2 = x ∧ P (γ' t).1 := by
  by_contra! hne
  obtain ⟨T₁, h₁⟩ := eventually_atTop.1 (hne γ (Or.inl rfl))
  obtain ⟨T₂, h₂⟩ := eventually_atTop.1 (hne (fun t ↦ γ (-t)) (Or.inr rfl))
  obtain ⟨R, hR⟩ := ((isCompact_Icc (a := -T₂) (b := T₁)).image
    (continuous_abs.comp h.contDiff.continuous.fst)).bddAbove
  obtain ⟨a, ha, hP, s, hs⟩ := hray R
  rcases le_or_gt T₁ s with hs' | hs'
  · exact h₁ s hs' (by rw [hs]) (by rw [hs]; exact hP)
  rcases le_or_gt s (-T₂) with hs'' | hs''
  · exact h₂ (-s) (by linarith) (by simp [hs]) (by simp [hs, hP])
  · exact ha.not_ge (hR ⟨s, ⟨hs''.le, hs'.le⟩, by simp [hs]⟩)

/-- A curve through the line over a source point ends there in one of its directions. -/
theorem IsCurve.endsAtSource_or (hγ : M.IsCurve γ) {x : BordismAmbient}
    (hmem : ((0, x) : ℝ × BordismAmbient) ∈ range γ) :
    EndsAtSource γ x ∨ EndsAtSource (fun t ↦ γ (-t)) x := by
  obtain ⟨t₀, ht₀⟩ := hmem
  have hi : Injective γ := hγ.injective_of_fst_notMem_Ioo (t := t₀) (by simp [ht₀])
  have hr := ht₀ ▸ hγ.range_eq_connectedComponentIn t₀
  obtain ⟨γ', hγ', hf⟩ := hγ.exists_frequently (x := x) (P := (· < 0)) fun R ↦
    ⟨-(|R| + 1), by rw [abs_neg, abs_of_pos (by positivity)]; linarith [le_abs_self R],
      by linarith [abs_nonneg R], hr ▸ (M.ray_subset_component (ht₀ ▸ hγ.mem t₀)).1 le_rfl
        ⟨by simp only [mem_Iic]; linarith [abs_nonneg R], rfl⟩⟩
  suffices EndsAtSource γ' x by rcases hγ' with rfl | rfl; exacts [Or.inl this, Or.inr this]
  have hc : M.IsCurve γ' ∧ Injective γ' := by
    rcases hγ' with rfl | rfl; exacts [⟨hγ, hi⟩, ⟨hγ.comp_neg, hi.comp neg_injective⟩]
  rcases hc.1.endsAt hc.2 with ⟨z, -, c, hev⟩ | ⟨z, -, c, hev⟩
  · obtain ⟨t, ⟨hz, -⟩, ht⟩ := (hf.and_eventually hev).exists
    rw [ht] at hz
    exact ⟨c, hz ▸ hev⟩
  · obtain ⟨t, ⟨⟨-, hlt⟩, ht⟩, hT⟩ :=
      ((hf.and_eventually hev).and_eventually (eventually_ge_atTop (-c))).exists
    simp only [ht] at hlt
    linarith

/-- A curve through the line over a target point ends there in one of its directions. -/
theorem IsCurve.endsAtTarget_or (hγ : M.IsCurve γ) {y : BordismAmbient}
    (hmem : ((M.length, y) : ℝ × BordismAmbient) ∈ range γ) :
    EndsAtTarget γ y ∨ EndsAtTarget (fun t ↦ γ (-t)) y := by
  obtain ⟨t₀, ht₀⟩ := hmem
  have hi : Injective γ := hγ.injective_of_fst_notMem_Ioo (t := t₀) (by simp [ht₀])
  have hr := ht₀ ▸ hγ.range_eq_connectedComponentIn t₀
  obtain ⟨γ', hγ', hf⟩ := hγ.exists_frequently (x := y) (P := (M.length < ·)) fun R ↦
    ⟨M.length + |R| + 1, by
        rw [abs_of_pos (by linarith [abs_nonneg R, M.length_nonneg])]
        linarith [le_abs_self R, M.length_nonneg],
      by linarith [abs_nonneg R], hr ▸ (M.ray_subset_component (ht₀ ▸ hγ.mem t₀)).2 le_rfl
        ⟨by simp only [mem_Ici]; linarith [abs_nonneg R], rfl⟩⟩
  suffices EndsAtTarget γ' y by rcases hγ' with rfl | rfl; exacts [Or.inl this, Or.inr this]
  have hc : M.IsCurve γ' ∧ Injective γ' := by
    rcases hγ' with rfl | rfl; exacts [⟨hγ, hi⟩, ⟨hγ.comp_neg, hi.comp neg_injective⟩]
  rcases hc.1.endsAt hc.2 with ⟨z, -, c, hev⟩ | ⟨z, -, c, hev⟩
  · obtain ⟨t, ⟨⟨-, hlt⟩, ht⟩, hT⟩ :=
      ((hf.and_eventually hev).and_eventually (eventually_ge_atTop (c - M.length))).exists
    simp only [ht] at hlt
    linarith
  · obtain ⟨t, ⟨hz, -⟩, ht⟩ := (hf.and_eventually hev).exists
    rw [ht] at hz
    exact ⟨c, hz ▸ hev⟩

/-- An arc ends at each source point. -/
theorem exists_endsAtSource (M : MooreBordism X Y) {x : BordismAmbient}
    (hx : x ∈ X.toSubmanifold.carrier) :
    ∃ γ, M.IsCurve γ ∧ Injective γ ∧ EndsAtSource γ x := by
  obtain ⟨γ, hγ, hγ0, -, -⟩ := exists_isCurve (p := (0, x))
      ((M.mem_iff_of_neg le_rfl).1.2 ⟨trivial, hx⟩)
  have hi : Injective γ := hγ.injective_of_fst_notMem_Ioo (t := 0) (by simp [hγ0])
  rcases hγ.endsAtSource_or ⟨0, hγ0⟩ with h | h
  exacts [⟨γ, hγ, hi, h⟩, ⟨_, hγ.comp_neg, hi.comp neg_injective, h⟩]

/-- An arc ends at each target point. -/
theorem exists_endsAtTarget (M : MooreBordism X Y) {y : BordismAmbient}
    (hy : y ∈ Y.toSubmanifold.carrier) :
    ∃ γ, M.IsCurve γ ∧ Injective γ ∧ EndsAtTarget γ y := by
  obtain ⟨γ, hγ, hγ0, -, -⟩ := exists_isCurve (p := (M.length, y))
    ((M.mem_iff_of_length_le le_rfl).1.2 ⟨trivial, hy⟩)
  have hi : Injective γ := hγ.injective_of_fst_notMem_Ioo (t := 0) (by simp [hγ0])
  rcases hγ.endsAtTarget_or ⟨0, hγ0⟩ with h | h
  exacts [⟨γ, hγ, hi, h⟩, ⟨_, hγ.comp_neg, hi.comp neg_injective, h⟩]

/-- There are finitely many components. -/
theorem finite_components (M : MooreBordism X Y) :
    (connectedComponentIn M.toSubmanifold.carrier '' M.toSubmanifold.carrier).Finite := by
  have hS := M.toSubmanifold.isSubmanifold.image_equiv timeSpaceEquiv
  have hU : ∀ q ∈ M.toSubmanifold.carrier, ∃ U, IsOpen U ∧ q ∈ U ∧
      M.toSubmanifold.carrier ∩ U ⊆ connectedComponentIn M.toSubmanifold.carrier q := by
    intro q hq
    obtain ⟨γ, hγ, hγ0, hr, -⟩ := exists_isCurve hq
    obtain ⟨U, hUo, hqU, hsub⟩ := IsUnitCurve.exists_isOpen_inter_subset hS hγ 0 one_pos
    refine ⟨timeSpaceEquiv ⁻¹' U, hUo.preimage timeSpaceEquiv.continuous,
      by simpa [hγ0] using hqU, fun r hr' ↦ ?_⟩
    obtain ⟨t, -, ht⟩ := hsub ⟨mem_image_of_mem _ hr'.1, hr'.2⟩
    exact hr ▸ ⟨t, timeSpaceEquiv.injective ht⟩
  choose U hUo hqU hUs using hU
  obtain ⟨F, hF⟩ := M.isCompact_slab.elim_finite_subcover
    (fun q : M.toSubmanifold.carrier ↦ U q q.2) (fun q ↦ hUo q q.2)
    fun q hq ↦ mem_iUnion.2 ⟨⟨q, hq.1⟩, hqU q hq.1⟩
  refine (F.finite_toSet.image fun q : M.toSubmanifold.carrier ↦
    connectedComponentIn M.toSubmanifold.carrier (q : ℝ × BordismAmbient)).subset ?_
  rintro _ ⟨p, hp, rfl⟩
  suffices ∃ q ∈ connectedComponentIn M.toSubmanifold.carrier p,
      q ∈ M.toSubmanifold.carrier ∩ Icc 0 M.length ×ˢ univ by
    obtain ⟨q, hqp, hq⟩ := this
    obtain ⟨q₀, hq₀, hqU'⟩ := mem_iUnion₂.1 (hF hq)
    refine ⟨q₀, hq₀, ?_⟩
    rw [connectedComponentIn_eq hqp]
    exact (connectedComponentIn_eq (hUs q₀ q₀.2 ⟨hq.1, hqU'⟩))
  by_contra hne
  push Not at hne
  have hI : ∀ r ∈ connectedComponentIn M.toSubmanifold.carrier p,
      r.1 < 0 ∨ M.length < r.1 := fun r hr ↦ by
    by_contra hc
    push Not at hc
    exact hne r hr ⟨connectedComponentIn_subset _ _ hr, hc, trivial⟩
  rcases hI p (mem_connectedComponentIn hp) with h | h
  · have hb : ((0, p.2) : ℝ × BordismAmbient) ∈ M.toSubmanifold.carrier :=
      (M.mem_iff_of_neg le_rfl).1.2 ⟨trivial, ((M.mem_iff_of_neg h.le).1.1 hp).2⟩
    have hm := (M.ray_subset_component hb).1 le_rfl (show p ∈ _ from ⟨h.le, rfl⟩)
    have := hI (0, p.2) (connectedComponentIn_eq hm ▸ mem_connectedComponentIn hb)
    rcases this with h1 | h1 <;> simp only at h1 <;> linarith [M.length_nonneg]
  · have hb : ((M.length, p.2) : ℝ × BordismAmbient) ∈ M.toSubmanifold.carrier :=
      (M.mem_iff_of_length_le le_rfl).1.2 ⟨trivial, ((M.mem_iff_of_length_le h.le).1.1 hp).2⟩
    have hm := (M.ray_subset_component hb).2 le_rfl (show p ∈ _ from ⟨h.le, rfl⟩)
    have := hI (M.length, p.2) (connectedComponentIn_eq hm ▸ mem_connectedComponentIn hb)
    rcases this with h1 | h1 <;> simp only at h1 <;> linarith [M.length_nonneg]

end MooreBordism

end Canon
