import Canon.TangleGeneral.Excision.Proofs.Margins.Tower
import Canon.TangleGeneral.Generation.Proofs.StepLocal.BentHeight
import Canon.TangleGeneral.Generation.Proofs.StepLocal.BentMember
import Canon.TangleGeneral.Generation.Proofs.StepLocal.StableExtrema
import Canon.TangleGeneral.Labels.Proofs.LabelMargin
import Canon.TangleGeneral.Smoothing.Proofs.GoodPoint

/-!
# The margin property of bent members and of members with only extrema

Near a parameter at which a compact part of a family is bent it stays bent for the same horizontal
covector, and it keeps at most one inflection, at most one level point of each sign and an
injective height beside a level inflection; where its points are extrema they stay extrema.  So
bent members and members with only extrema have box margins in every model of marked members, and
the families all of one of these profiles give a base with the margin property for windows and a
last stage with margins.

## Main results

* `TangleGeneral.Generation.eventually_subsingleton_fibre`: at most one point persists.
* `TangleGeneral.Generation.eventually_injOn_height`: an injective height persists.
* `TangleGeneral.Generation.eventually_hasBentProfile`, `hasBoxMargin_hasBentProfile`: the
  profiles persist, and have box margins.
* `TangleGeneral.Generation.hasWindowMargin_smallBase_bentOrExtremaSub`,
  `hasMargin_stageTower_bentOrExtremaSub`.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon.Bordism HigherBord
open TangleGeneral.Continuous
open TangleGeneral.Excision (CutModel regridMember timesInside isOpen_timesInside)
open TangleGeneral.Labels (regridLabels label_regridLabels_of_mem label_regridLabels_of_notMem)
open scoped Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Generation

/-- **At most one point persists.** Let over a parameter at most one point of a compact set have
a property, which fails nearby where it fails and which near such a point each parameter has at
most once.  Then this holds over nearby parameters. -/
theorem eventually_subsingleton_fibre {Y P : Type*} [TopologicalSpace Y] [TopologicalSpace P]
    [T2Space P] {C : Set (Y × P)} (hC : IsCompact C) {Q : Y → P → Prop} {x : P}
    (hone : {y | (y, x) ∈ C ∧ Q y x}.Subsingleton)
    (hnot : ∀ y, (y, x) ∈ C → ¬ Q y x → ∀ᶠ p in 𝓝 (y, x), p ∈ C → ¬ Q p.1 p.2)
    (hnear : ∀ y, (y, x) ∈ C → Q y x → ∃ V ∈ 𝓝 (y, x), ∀ p ∈ V, ∀ p' ∈ V, p ∈ C → p' ∈ C →
      p.2 = p'.2 → Q p.1 p.2 → Q p'.1 p'.2 → p = p') :
    ∀ᶠ s in 𝓝 x, {y | (y, s) ∈ C ∧ Q y s}.Subsingleton := by
  by_cases hex : ∃ y₀, (y₀, x) ∈ C ∧ Q y₀ x
  · obtain ⟨y₀, hy₀, hQ₀⟩ := hex
    obtain ⟨V, hV, hone'⟩ := hnear y₀ hy₀ hQ₀
    have hin : ∀ᶠ s in 𝓝 x, ∀ z ∈ C, z.2 = s → Q z.1 z.2 → z ∈ V :=
      CobordismLow.Tower.eventually_forall_fibre continuous_snd hC fun z hz hzx ↦ by
        obtain ⟨y, q⟩ := z
        obtain rfl : q = x := hzx
        by_cases hQ : Q y q
        · obtain rfl : y = y₀ := hone ⟨hz, hQ⟩ ⟨hy₀, hQ₀⟩
          exact (eventually_mem_set.2 hV).mono fun w hw _ _ ↦ hw
        · exact (hnot y hz hQ).mono fun w hw hwC hwQ ↦ absurd hwQ (hw hwC)
    exact hin.mono fun s hs y hy y' hy' ↦ congrArg Prod.fst (hone' (y, s)
      (hs _ hy.1 rfl hy.2) (y', s) (hs _ hy'.1 rfl hy'.2) hy.1 hy'.1 rfl hy.2 hy'.2)
  · push Not at hex
    have hno : ∀ᶠ s in 𝓝 x, ∀ z ∈ C, z.2 = s → ¬ Q z.1 z.2 :=
      CobordismLow.Tower.eventually_forall_fibre continuous_snd hC fun z hz hzx ↦ by
        obtain ⟨y, q⟩ := z
        obtain rfl : q = x := hzx
        exact hnot y hz (hex y hz)
    exact hno.mono fun s hs y hy ↦ absurd hy.2 (hs _ hy.1 rfl)

variable {k : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k 1)}
  {K : Fin (k + 1) → ℕ} {P : Type} [TopologicalSpace P]

/-- The covectors of the labels of a family depend continuously on times and parameters. -/
theorem exists_continuous_covector {v : P → TangMember (markProj π (Fin (k + 1) → ℝ)) K}
    (hv : IsTangFamily v) :
    ∃ w : memberTimes (fun s ↦ (v s).base) → Fin (k + 1) → ℝ, Continuous w ∧
      ∀ p, ∃ z, (v p.1.2).label (0, p.1.1) = some z ∧ z.1.1.2 = w p := by
  obtain ⟨w, hw, hwv⟩ := hv.exists_label
  have hu : ∀ p : memberTimes (fun s ↦ (v s).base),
      ((0 : ℕ → ℝ), p.1.1) ∈ (v p.1.2).base.union := fun p ↦ mem_iUnion.2 ⟨0, p.2⟩
  refine ⟨fun p ↦ (w ⟨((0, p.1.1), p.1.2), hu p⟩).1.1.2, ?_, fun p ↦
    ⟨_, (hwv ⟨((0, p.1.1), p.1.2), hu p⟩).1, rfl⟩⟩
  exact continuous_snd.comp (continuous_fst.comp (continuous_subtype_val.comp (hw.comp
    (((continuous_const.prodMk (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _))))

/-- Inside a box a point of a member has the same label in the member and in the box. -/
theorem eq_label_regridLabels {K' : Fin (k + 1) → ℕ} {lo hi : ∀ i, Fin (K' i + 1) → ℝ}
    {μ : TangMember (markProj π (Fin (k + 1) → ℝ)) K} {e : Canon.Bordism.Ambient (k + 1)}
    (he : e ∈ timesInside lo hi) {z z' : Labels.PathSpace (markProj π (Fin (k + 1) → ℝ))}
    (hz : (regridLabels lo hi μ).label e = some z) (hz' : μ.label e = some z') : z = z' :=
  Option.some_injective _ (hz.symm.trans ((label_regridLabels_of_mem μ he).trans hz'))

/-- **An injective height persists.** Let over a parameter a compact part of a family of curves be
bent, with at most one inflection and at most one level point of each sign, and the height
injective on it when a point of it is a level inflection.  Then the last holds over nearby
parameters. -/
theorem eventually_injOn_height [T2Space P] {S : Set ((Fin (k + 1) → ℝ) × P)}
    (hS : IsFibrewiseSubmanifold 1 S) {w : S → Fin (k + 1) → ℝ} (hw : Continuous w)
    {ξ : Fin k → ℝ} {C : Set ((Fin (k + 1) → ℝ) × P)} (hC : IsCompact C) (hCS : C ⊆ S) {x : P}
    (hb : ∀ y (hy : (y, x) ∈ C), IsBentAt (fibreSet S x) y (w ⟨(y, x), hCS hy⟩) ξ)
    (hinf : {y | (y, x) ∈ C ∧ IsInflectionAt (fibreSet S x) y}.Subsingleton)
    (hlev : ∀ ε : ℝ, ε ≠ 0 → {y | (y, x) ∈ C ∧ IsLevelAt ε (fibreSet S x) y}.Subsingleton)
    (hinj : ∀ y, (y, x) ∈ C → IsInflectionAt (fibreSet S x) y →
      IsLevelAt 1 (fibreSet S x) y →
        InjOn (fun z : Fin (k + 1) → ℝ ↦ z (Fin.last k)) {z | (z, x) ∈ C}) :
    ∀ᶠ s in 𝓝 x, ∀ y, (y, s) ∈ C → IsInflectionAt (fibreSet S s) y →
      IsLevelAt 1 (fibreSet S s) y →
        InjOn (fun z : Fin (k + 1) → ℝ ↦ z (Fin.last k)) {z | (z, s) ∈ C} := by
  by_cases hex : ∃ y₀, (y₀, x) ∈ C ∧ IsInflectionAt (fibreSet S x) y₀ ∧
      IsLevelAt 1 (fibreSet S x) y₀
  swap
  · push Not at hex
    refine (CobordismLow.Tower.eventually_forall_fibre continuous_snd hC
      (Q := fun z ↦ IsInflectionAt (fibreSet S z.2) z.1 → ¬ IsLevelAt 1 (fibreSet S z.2) z.1)
      fun z hz hzx ↦ ?_).mono fun s hs y hy hi hl ↦ absurd hl (hs (y, s) hy rfl hi)
    obtain ⟨y, q⟩ := z
    obtain rfl : q = x := hzx
    obtain ⟨V, -, -, hi, hl, -⟩ := exists_bentWindow hS hw (p₀ := ⟨(y, q), hCS hz⟩) (hb y hz)
    by_cases hiy : IsInflectionAt (fibreSet S q) y
    · exact (hl 1 (hex y hz hiy)).mono fun p hp hpC _ ↦ hp (hCS hpC)
    · exact (hi hiy).mono fun p hp hpC hpi ↦ absurd hpi (hp (hCS hpC))
  obtain ⟨y₀, hy₀, hi₀, hl₀⟩ := hex
  obtain ⟨V, hV, -, -, -, -, -, hVinj⟩ :=
    exists_bentWindow hS hw (p₀ := ⟨(y₀, x), hCS hy₀⟩) (hb y₀ hy₀)
  -- nearby the level inflections are in the window
  have hbirth : ∀ᶠ s in 𝓝 x, ∀ z ∈ C, z.2 = s → IsInflectionAt (fibreSet S z.2) z.1 → z ∈ V :=
    CobordismLow.Tower.eventually_forall_fibre continuous_snd hC fun z hz hzx ↦ by
      obtain ⟨y, q⟩ := z
      obtain rfl : q = x := hzx
      obtain ⟨V', -, -, hi, -⟩ := exists_bentWindow hS hw (p₀ := ⟨(y, q), hCS hz⟩) (hb y hz)
      by_cases hiy : IsInflectionAt (fibreSet S q) y
      · obtain rfl : y = y₀ := hinf ⟨hz, hiy⟩ ⟨hy₀, hi₀⟩
        exact (eventually_mem_set.2 hV).mono fun p hp _ _ ↦ hp
      · exact (hi hiy).mono fun p hp hpC hpi ↦ absurd hpi (hp (hCS hpC))
  -- nearby two points of equal height are equal or in the window
  have hcl : IsClosed
      ({u | u.1.2 = u.2.2} : Set (((Fin (k + 1) → ℝ) × P) × ((Fin (k + 1) → ℝ) × P))) :=
    isClosed_eq (continuous_snd.comp continuous_fst) (continuous_snd.comp continuous_snd)
  have hpair : ∀ᶠ s in 𝓝 x, ∀ u ∈ (C ×ˢ C) ∩ {u | u.1.2 = u.2.2}, u.1.2 = s →
      u.1.1 (Fin.last k) = u.2.1 (Fin.last k) → u.1 = u.2 ∨ (u.1 ∈ V ∧ u.2 ∈ V) := by
    refine CobordismLow.Tower.eventually_forall_fibre (continuous_snd.comp continuous_fst)
      ((hC.prod hC).inter_right hcl) fun u hu hux ↦ ?_
    obtain ⟨⟨y₁, q₁⟩, ⟨y₂, q₂⟩⟩ := u
    obtain rfl : q₁ = x := hux
    obtain rfl : q₁ = q₂ := hu.2
    have hheight : Continuous fun z : (Fin (k + 1) → ℝ) × P ↦ z.1 (Fin.last k) :=
      (continuous_apply (Fin.last k)).comp continuous_fst
    by_cases he : y₁ (Fin.last k) = y₂ (Fin.last k)
    swap
    · have hd : ContinuousAt (fun u : ((Fin (k + 1) → ℝ) × P) × ((Fin (k + 1) → ℝ) × P) ↦
          u.1.1 (Fin.last k) - u.2.1 (Fin.last k)) ((y₁, q₁), (y₂, q₁)) :=
        ((hheight.comp continuous_fst).sub (hheight.comp continuous_snd)).continuousAt
      exact (hd.eventually_ne (show y₁ (Fin.last k) - y₂ (Fin.last k) ≠ 0 from
        sub_ne_zero.2 he)).mono fun u hu' _ hu'' ↦ absurd (sub_eq_zero.2 hu'') hu'
    obtain rfl : y₁ = y₂ := hinj y₀ hy₀ hi₀ hl₀ hu.1.1 hu.1.2 he
    by_cases h0 : y₁ = y₀
    · subst h0
      exact ((continuous_fst.continuousAt.eventually (eventually_mem_set.2 hV)).and
        (continuous_snd.continuousAt.eventually (eventually_mem_set.2 hV))).mono
          fun u hu' _ _ ↦ Or.inr hu'
    -- another point of the member is not horizontal
    have hn : ¬ IsLevelAt 0 (fibreSet S q₁) y₁ := fun h ↦ h0 <| by
      rcases isLevelAt_one_or_neg_one hS (hCS hu.1.1) (hb y₁ hu.1.1) h with h | h
      · exact hlev 1 one_ne_zero ⟨hu.1.1, h⟩ ⟨hy₀, hl₀⟩
      · exact hlev (-1) (by norm_num) ⟨hu.1.1, h⟩ ⟨hy₀, fun c hc hc0 hd hA ↦
          ⟨(hl₀ c hc hc0 hd hA).1, by rw [hi₀ c hc hc0 hd hA, mul_zero]⟩⟩
    obtain ⟨W, hW, hWinj⟩ := exists_injOn_height hS (hCS hu.1.1) hn
    exact ((continuous_fst.continuousAt.eventually (eventually_mem_set.2 hW)).and
      (continuous_snd.continuousAt.eventually (eventually_mem_set.2 hW))).mono
        fun u hu' huC he ↦ Or.inl
          (hWinj _ hu'.1 _ hu'.2 (hCS huC.1.1) (hCS huC.1.2) huC.2 he)
  filter_upwards [hbirth, hpair] with s hs hp b hb hi hl z hz z' hz' he
  rcases hp ((z, s), (z', s)) ⟨⟨hz, hz'⟩, rfl⟩ rfl he with h | ⟨h, h'⟩
  · exact congrArg Prod.fst h
  · exact hVinj (b, s) (hs _ hb rfl hi) (hCS hb) hi hl ⟨h, hCS hz⟩ ⟨h', hCS hz'⟩ he

variable {v : P → TangMember (markProj π (Fin (k + 1) → ℝ)) K} {K' : Fin (k + 1) → ℕ}
  {C : Set (Canon.Bordism.Ambient (k + 1) × P)} {lo hi : ∀ i, Fin (K' i + 1) → ℝ}

/-- **A bent member stays bent.** When a member of a family is bent in a box which contains a
compact part of the family over the parameter, near this parameter the members are bent in all
boxes whose points lie in the compact part. -/
theorem eventually_isBentMember [T2Space P] (hv : IsTangFamily v) {x : P} (hC : IsCompact C)
    (hCv : ∀ p ∈ C, p.1 ∈ (v p.2).base.part 0) (hone : IsBentMember (regridLabels lo hi (v x)))
    (hCin : ∀ p ∈ C, p.2 = x → p.1 ∈ timesInside lo hi) :
    ∀ᶠ s in 𝓝 x, ∀ {K'' : Fin (k + 1) → ℕ} (lo' hi' : ∀ i, Fin (K'' i + 1) → ℝ),
      (∀ e ∈ (v s).base.part 0, e ∈ timesInside lo' hi' → (e, s) ∈ C) →
        IsBentMember (regridLabels lo' hi' (v s)) := by
  obtain ⟨ξ, hbent, hinf, hlev, hinj⟩ := hone
  have h0 : ∀ s, ∀ e ∈ (v s).base.part 0, e.1 = 0 := fun s e he ↦
    hv.fst_eq_zero s e (mem_iUnion.2 ⟨0, he⟩)
  set S := memberTimes fun s ↦ (v s).base
  have hS : IsFibrewiseSubmanifold 1 S := isFibrewiseSubmanifold_memberTimes hv.isMemberFamily h0
  obtain ⟨w, hw, hwl⟩ := exists_continuous_covector hv
  -- the compact part in times
  let C' : Set ((Fin (k + 1) → ℝ) × P) :=
    (fun p ↦ (p.1.2, p.2)) '' C
  have hC' : IsCompact C' :=
    hC.image ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  have hback : ∀ q ∈ C', (((0 : ℕ → ℝ), q.1), q.2) ∈ C := by
    rintro - ⟨⟨e, s⟩, hp, rfl⟩
    exact (show (((0 : ℕ → ℝ), e.2), s) = (e, s) from
      Prod.ext (Prod.ext (h0 s e (hCv (e, s) hp)).symm rfl) rfl).symm ▸ hp
  have hCS : ∀ q ∈ C', q ∈ S := fun q hq ↦ hCv _ (hback q hq)
  have hin : ∀ {y}, (y, x) ∈ C' → ((0 : ℕ → ℝ), y) ∈ timesInside lo hi :=
    fun hy ↦ hCin _ (hback _ hy) rfl
  -- over the parameter the points of the compact part are bent
  have hbx : ∀ y (hy : (y, x) ∈ C'),
      IsBentAt (fibreSet S x) y (w ⟨(y, x), hCS _ hy⟩) ξ := fun y hy ↦ by
    obtain ⟨z, hz, hzb⟩ := hbent y ⟨hCS _ hy, hin hy⟩
    obtain ⟨z', hz', hzw⟩ := hwl ⟨(y, x), hCS _ hy⟩
    rw [← hzw, ← eq_label_regridLabels (hin hy) hz hz']
    exact hzb.congr_nhds (eventually_mem_memberSlice_regrid (μ := (v x).base) (hin hy))
  have hbs : ∀ᶠ s in 𝓝 x, ∀ z ∈ C', z.2 = s →
      ∀ h : z ∈ S, IsBentAt (fibreSet S z.2) z.1 (w ⟨z, h⟩) ξ :=
    CobordismLow.Tower.eventually_forall_fibre continuous_snd hC' fun z hz hzx ↦ by
      obtain ⟨y, q⟩ := z
      obtain rfl : q = x := hzx
      obtain ⟨V, hV, hVb, -⟩ := exists_bentWindow hS hw (p₀ := ⟨(y, q), hCS _ hz⟩) (hbx y hz)
      exact (eventually_mem_set.2 hV).mono fun p hp _ hpS ↦ hVb ⟨p, hpS⟩ hp
  -- and have few inflections and level points
  have hred : ∀ {y}, (y, x) ∈ C' →
      y ∈ memberSlice (regridMember lo hi (v x).base) := fun hy ↦ ⟨hCS _ hy, hin hy⟩
  have hsub : ∀ z, z ∈ memberSlice (regridMember lo hi (v x).base) → z ∈ fibreSet S x :=
    fun _ hz ↦ hz.1
  have hinf' : ∀ᶠ s in 𝓝 x,
      {y | (y, s) ∈ C' ∧ IsInflectionAt (fibreSet S s) y}.Subsingleton := by
    refine eventually_subsingleton_fibre (Q := fun y s ↦ IsInflectionAt (fibreSet S s) y) hC'
      (fun y hy y' hy' ↦ hinf ⟨hred hy.1, hy.2.congr_nhds (Eventually.of_forall hsub)⟩
        ⟨hred hy'.1, hy'.2.congr_nhds (Eventually.of_forall hsub)⟩)
      (fun y hy hn ↦ ?_) fun y hy _ ↦ ?_
    · obtain ⟨V, -, -, hV, -⟩ := exists_bentWindow hS hw (p₀ := ⟨(y, x), hCS _ hy⟩) (hbx y hy)
      exact (hV hn).mono fun p hp hpC ↦ hp (hCS p hpC)
    · obtain ⟨V, hV, -, -, -, hu, -, -⟩ :=
        exists_bentWindow hS hw (p₀ := ⟨(y, x), hCS _ hy⟩) (hbx y hy)
      exact ⟨V, hV, fun p hp p' hp' hpC hpC' ↦ hu p hp p' hp' (hCS _ hpC) (hCS _ hpC')⟩
  have hlev' : ∀ ε : ℝ, ε ≠ 0 → ∀ᶠ s in 𝓝 x,
      {y | (y, s) ∈ C' ∧ IsLevelAt ε (fibreSet S s) y}.Subsingleton := fun ε hε ↦ by
    refine eventually_subsingleton_fibre (Q := fun y s ↦ IsLevelAt ε (fibreSet S s) y) hC'
      (fun y hy y' hy' ↦ hlev ε hε ⟨hred hy.1, hy.2.congr_nhds (Eventually.of_forall hsub)⟩
        ⟨hred hy'.1, hy'.2.congr_nhds (Eventually.of_forall hsub)⟩)
      (fun y hy hn ↦ ?_) fun y hy _ ↦ ?_
    · obtain ⟨V, -, -, -, hV, -⟩ :=
        exists_bentWindow hS hw (p₀ := ⟨(y, x), hCS _ hy⟩) (hbx y hy)
      exact (hV ε hn).mono fun p hp hpC ↦ hp (hCS p hpC)
    · obtain ⟨V, hV, -, -, -, -, hu, -⟩ :=
        exists_bentWindow hS hw (p₀ := ⟨(y, x), hCS _ hy⟩) (hbx y hy)
      exact ⟨V, hV, fun p hp p' hp' hpC hpC' ↦ hu ε hε p hp p' hp' (hCS _ hpC) (hCS _ hpC')⟩
  have hC'S : C' ⊆ S := hCS
  have hinj' : ∀ᶠ s in 𝓝 x, ∀ y, (y, s) ∈ C' → IsInflectionAt (fibreSet S s) y →
      IsLevelAt 1 (fibreSet S s) y →
        InjOn (fun z : Fin (k + 1) → ℝ ↦ z (Fin.last k)) {z | (z, s) ∈ C'} :=
    eventually_injOn_height hS hw hC' hC'S hbx
      (fun y hy y' hy' ↦ hinf ⟨hred hy.1, hy.2.congr_nhds (Eventually.of_forall hsub)⟩
        ⟨hred hy'.1, hy'.2.congr_nhds (Eventually.of_forall hsub)⟩)
      (fun ε hε y hy y' hy' ↦ hlev ε hε ⟨hred hy.1, hy.2.congr_nhds (Eventually.of_forall hsub)⟩
        ⟨hred hy'.1, hy'.2.congr_nhds (Eventually.of_forall hsub)⟩)
      fun y hy hi hl ↦ (hinj y (hred hy) (hi.congr_nhds (Eventually.of_forall hsub))
        (hl.congr_nhds (Eventually.of_forall hsub))).mono fun z hz ↦ hred hz
  -- only the two signs matter for level points
  filter_upwards [hbs, hinf', hlev' 1 one_ne_zero, hlev' (-1) (by norm_num), hinj']
    with s hs hsi hs₁ hs₂ hsj K'' lo' hi' hsubC
  have hC'' : ∀ {y}, y ∈ memberSlice (regridMember lo' hi' (v s).base) → (y, s) ∈ C' :=
    fun {y} hy ↦ ⟨((0, y), s), hsubC _ hy.1 hy.2, rfl⟩
  refine ⟨ξ, fun y hy ↦ ?_, fun y hy y' hy' ↦ ?_, fun ε hε y hy y' hy' ↦ ?_,
    fun y hy hi hl ↦ ?_⟩
  · obtain ⟨z, hz, hzw⟩ := hwl ⟨(y, s), hCS _ (hC'' hy)⟩
    refine ⟨z, (label_regridLabels_of_mem _ hy.2).trans hz, ?_⟩
    rw [hzw]
    exact (hs _ (hC'' hy) rfl (hCS _ (hC'' hy))).congr_nhds
      (Eventually.of_forall fun _ h ↦ h.1)
  · exact hsi ⟨hC'' hy.1, hy.2.congr_nhds (eventually_mem_memberSlice_regrid
        (μ := (v s).base) hy.1.2)⟩
      ⟨hC'' hy'.1, hy'.2.congr_nhds (eventually_mem_memberSlice_regrid
        (μ := (v s).base) hy'.1.2)⟩
  · have hsgn : ∀ {A : Set (Fin (k + 1) → ℝ)} {z : Fin (k + 1) → ℝ},
        IsLevelAt ε A z → IsLevelAt (ε / |ε|) A z := fun h c hc hc0 hd hA ↦ by
      obtain ⟨h₁, h₂⟩ := h c hc hc0 hd hA
      refine ⟨h₁, ?_⟩
      rw [div_mul_eq_mul_div]
      exact div_nonneg h₂ (abs_nonneg ε)
    have hy₁ := hsgn (hy.2.congr_nhds
      (eventually_mem_memberSlice_regrid (μ := (v s).base) hy.1.2))
    have hy₂ := hsgn (hy'.2.congr_nhds
      (eventually_mem_memberSlice_regrid (μ := (v s).base) hy'.1.2))
    rcases hε.lt_or_gt with he | he
    · rw [abs_of_neg he, div_neg, div_self hε] at hy₁ hy₂
      exact hs₂ ⟨hC'' hy.1, hy₁⟩ ⟨hC'' hy'.1, hy₂⟩
    · rw [abs_of_pos he, div_self hε] at hy₁ hy₂
      exact hs₁ ⟨hC'' hy.1, hy₁⟩ ⟨hC'' hy'.1, hy₂⟩
  · exact (hsj y (hC'' hy)
      (hi.congr_nhds (eventually_mem_memberSlice_regrid (μ := (v s).base) hy.2))
      (hl.congr_nhds (eventually_mem_memberSlice_regrid (μ := (v s).base) hy.2))).mono
        fun z hz ↦ hC'' hz

/-- Over points without height the condition of the extrema is read on the times. -/
theorem extremaCondition_good_iff {μ : FamilyMember (k + 1) 1 K} {y w : Fin (k + 1) → ℝ} :
    (extremaCondition k).Good μ.union (0, y) w ↔
      IsFramedAt (memberSlice μ) y w ∧ IsFramedAt (memberSlice μ) y (-w) := by
  have h : {z | ((0 : ℕ → ℝ), z) ∈ μ.union} = memberSlice μ := by
    rw [Labels.union_eq_part]
    rfl
  change IsFramedAt {z | ((0 : ℕ → ℝ), z) ∈ μ.union} y w ∧
    IsFramedAt {z | ((0 : ℕ → ℝ), z) ∈ μ.union} y (-w) ↔ _
  rw [h]

/-- **A member with only extrema keeps only extrema**, likewise. -/
theorem eventually_isMarkedAt_extremaCondition [T2Space P] (hv : IsTangFamily v) {x : P}
    (hC : IsCompact C) (hCv : ∀ p ∈ C, p.1 ∈ (v p.2).base.part 0)
    (hone : IsMarkedAt (extremaCondition k) (regridLabels lo hi (v x)))
    (hCin : ∀ p ∈ C, p.2 = x → p.1 ∈ timesInside lo hi) :
    ∀ᶠ s in 𝓝 x, ∀ {K'' : Fin (k + 1) → ℕ} (lo' hi' : ∀ i, Fin (K'' i + 1) → ℝ),
      (∀ e ∈ (v s).base.part 0, e ∈ timesInside lo' hi' → (e, s) ∈ C) →
        IsMarkedAt (extremaCondition k) (regridLabels lo' hi' (v s)) := by
  have h0 : ∀ s, ∀ e ∈ (v s).base.part 0, e.1 = 0 := fun s e he ↦
    hv.fst_eq_zero s e (mem_iUnion.2 ⟨0, he⟩)
  set S := memberTimes fun s ↦ (v s).base
  have hS : IsFibrewiseSubmanifold 1 S := isFibrewiseSubmanifold_memberTimes hv.isMemberFamily h0
  obtain ⟨w, hw, hwl⟩ := exists_continuous_covector hv
  have hopen : IsOpen ({q | IsFramedAt (fibreSet S q.1.2) q.1.1 (w q) ∧
      IsFramedAt (fibreSet S q.1.2) q.1.1 (-w q)} : Set S) :=
    (isOpen_setOf_isFramedAt hS hw).inter (isOpen_setOf_isFramedAt hS hw.neg)
  obtain ⟨V, hV, hVeq⟩ := isOpen_induced_iff.1 hopen
  have hgood : ∀ᶠ s in 𝓝 x, ∀ p ∈ C, p.2 = s → (p.1.2, p.2) ∈ V :=
    CobordismLow.Tower.eventually_forall_fibre continuous_snd hC fun p hp hpx ↦ by
      obtain ⟨⟨f, y⟩, q⟩ := p
      obtain rfl : q = x := hpx
      obtain rfl : f = 0 := h0 q _ (hCv _ hp)
      have hyS : (y, q) ∈ S := hCv _ hp
      obtain ⟨z, hz, hzw⟩ := hwl ⟨(y, q), hyS⟩
      have hg := hone _ z ((label_regridLabels_of_mem _ (hCin _ hp rfl)).trans hz)
      change (extremaCondition k).Good (regridMember lo hi (v q).base).union _ _ at hg
      rw [Labels.union_regridMember] at hg
      have hg' := (extremaCondition k).good_congr (U' := (v q).base.union) (by
        filter_upwards [(isOpen_timesInside lo hi).mem_nhds (hCin _ hp rfl)] with u hu
        exact ⟨And.left, fun h ↦ ⟨h, hu⟩⟩) hg
      rw [extremaCondition_good_iff, hzw] at hg'
      have hyV : (y, q) ∈ V := by
        have : (⟨(y, q), hyS⟩ : S) ∈ Subtype.val ⁻¹' V := hVeq ▸ hg'
        exact this
      have hcont : Continuous fun u : Canon.Bordism.Ambient (k + 1) × P ↦
          ((u.1.2, u.2) : (Fin (k + 1) → ℝ) × P) :=
        (continuous_snd.comp continuous_fst).prodMk continuous_snd
      exact (hcont.continuousAt.eventually (hV.mem_nhds hyV)).mono fun u hu _ ↦ hu
  filter_upwards [hgood] with s hs K'' lo' hi' hsubC e z hz
  by_cases he : e ∈ timesInside lo' hi'
  swap
  · exact absurd ((label_regridLabels_of_notMem _ he).symm.trans hz) (Option.some_ne_none z).symm
  rw [label_regridLabels_of_mem _ he] at hz
  have hep : e ∈ (v s).base.part 0 := Labels.union_eq_part (v s).base ▸ hv.mem_union hz
  obtain ⟨f, y⟩ := e
  obtain rfl : f = 0 := h0 s _ hep
  have hyS : (y, s) ∈ S := hep
  obtain ⟨z', hz', hzw⟩ := hwl ⟨(y, s), hyS⟩
  obtain rfl : z = z' := Option.some_injective _ (hz.symm.trans hz')
  have hmem : (⟨(y, s), hyS⟩ : S) ∈ Subtype.val ⁻¹' V := hs _ (hsubC _ hep he) rfl
  rw [hVeq] at hmem
  change (extremaCondition k).Good (regridMember lo' hi' (v s).base).union _ _
  rw [Labels.union_regridMember]
  refine (extremaCondition k).good_congr (U := (v s).base.union) ?_ ?_
  · filter_upwards [(isOpen_timesInside lo' hi').mem_nhds he] with u hu
    exact ⟨fun h ↦ ⟨h, hu⟩, And.left⟩
  · rw [extremaCondition_good_iff, hzw]
    exact hmem

/-- **Either profile persists**, likewise. -/
theorem eventually_hasBentProfile [T2Space P] (hv : IsTangFamily v) {x : P} {a : Bool}
    (hC : IsCompact C) (hCv : ∀ p ∈ C, p.1 ∈ (v p.2).base.part 0)
    (hone : HasBentProfile π a (regridLabels lo hi (v x)))
    (hCin : ∀ p ∈ C, p.2 = x → p.1 ∈ timesInside lo hi) :
    ∀ᶠ s in 𝓝 x, ∀ {K'' : Fin (k + 1) → ℕ} (lo' hi' : ∀ i, Fin (K'' i + 1) → ℝ),
      (∀ e ∈ (v s).base.part 0, e ∈ timesInside lo' hi' → (e, s) ∈ C) →
        HasBentProfile π a (regridLabels lo' hi' (v s)) := by
  cases a
  · exact eventually_isMarkedAt_extremaCondition hv hC hCv hone hCin
  · exact eventually_isBentMember hv hC hCv hone hCin

variable {G : MarkCondition k 1 (Fin (k + 1) → ℝ)}

/-- **Either profile has box margins** in every model of marked members. -/
theorem hasBoxMargin_hasBentProfile (a : Bool) :
    (markedCutModel G π : CutModel 1 (k + 1)).HasBoxMargin (HasBentProfile π a) :=
  fun v _ _ hC hCv _ _ hone hCin ↦ eventually_hasBentProfile v.2.1 hC hCv hone hCin

variable (π G)

/-- **Margins of bent or extremal families.** -/
theorem hasWindowMargin_smallBase_bentOrExtremaSub :
    CutModel.HasWindowMargin (CutModel.smallBase (bentOrExtremaSub π G)) 0 :=
  CutModel.hasWindowMargin_smallBase_of_hasBoxMargin
    (M := (markedCutModel G π : CutModel 1 (k + 1))) (Y := bentOrExtremaSub π G)
    (fun a {_} μ ↦ HasBentProfile π a μ)
    (fun a ↦ hasBoxMargin_hasBentProfile a) (fun h ↦ h) fun a h ↦ ⟨a, h⟩

/-- The last stage over the bent or extremal families has margins. -/
theorem hasMargin_stageTower_bentOrExtremaSub :
    (CutModel.trimming (markedCutModel G π : CutModel 1 (k + 1))).HasMargin
      (CutModel.stageTower (CutModel.smallBase (bentOrExtremaSub π G)) (k + 1)) :=
  CutModel.hasMargin_stageTower (hasWindowMargin_smallBase_bentOrExtremaSub π G)

end TangleGeneral.Generation
