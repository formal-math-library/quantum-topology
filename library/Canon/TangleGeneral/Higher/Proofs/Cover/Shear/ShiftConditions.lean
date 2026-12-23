import Canon.TangleGeneral.Higher.Proofs.Cover.Shear.Allowed
import Canon.TangleGeneral.Higher.Proofs.Cover.Shear.LocalShift

/-!
# Shifts which shear a family of members into slope classes

At a parameter of a marked tangle over an extended simplex a function of position and parameter is
allowed when it is a shift there whose differentials bring the points into given slope classes.
Combinations of allowed functions are allowed, allowed functions pass to selections of intervals
and to restrictions, stay allowed nearby and are kept by extensions from faces, and
where the members meet a class which is brought into the slope classes by multiples of one
coordinate, some function is allowed at every parameter.

## Main results

* `TangleGeneral.Higher.IsShearAllowed.combination`, `eventually`, `of_isFaceExtension`: closure.
* `TangleGeneral.Higher.exists_isShearAllowed`: **existence.**
-/

open Set Filter Canon.Bordism HigherBord
open CobordismLow (totalSet)
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Continuous
open scoped ContDiff Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n j l m : ℕ} {K : Fin (k + (n + 1)) → ℕ} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {g : ℕ → Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {v : Finset ℕ}
  {c : Fin (k + n)}

namespace IsShearAllowed

variable {σ : LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n))) K l}
  {u u' : (Fin (k + (n + 1)) → ℝ) × ExtSimplex l → ℝ} {s : ExtSimplex l}

/-- The condition only sees the function near the slice. -/
theorem congr (hu : IsShearAllowed g j v c σ s u) (h : ∀ᶠ t in 𝓝 s, ∀ y, u (y, t) = u' (y, t)) :
    IsShearAllowed g j v c σ s u' := by
  have hs : (fun y ↦ u' (y, s)) = fun y ↦ u (y, s) := funext fun y ↦ (h.self_of_nhds y).symm
  refine ⟨fun y ↦ hs ▸ hu.slope y, fun i b y h₁ h₂ ↦ ?_, ?_, fun e z hz i hi ↦ ?_⟩
  · filter_upwards [hu.near_wall i b y h₁ h₂, continuous_snd.continuousAt.eventually h]
      with q hq hq'
    exact (hq' q.1).symm.trans hq
  · obtain ⟨R, hR⟩ := hu.bounded
    exact ⟨R, (hR.and h).mono fun t ht y hy ↦ (ht.2 y).symm.trans (ht.1 y hy)⟩
  · rw [show shiftCovector u' s e.2 = shiftCovector u s e.2 from
      funext fun b ↦ congrArg (fun f ↦ fderiv ℝ f e.2 (Pi.single b 1)) hs]
    exact hu.good e z hz i hi

/-- The condition pulls back along maps of parameters. -/
theorem comp_map (f : Fin (m + 1) → Fin (l + 1)) {s : ExtSimplex m}
    (hu : IsShearAllowed g j v c σ (ExtSimplex.map f s) u) :
    IsShearAllowed g j v c (σ.spatial f) s fun q ↦ u (q.1, ExtSimplex.map f q.2) := by
  refine ⟨hu.slope, fun i b y h₁ h₂ ↦ ?_, ?_, fun e z hz ↦ ?_⟩
  · exact ((continuous_fst.prodMk ((ExtSimplex.continuous_map f).comp continuous_snd)).tendsto'
      (y, s) (y, ExtSimplex.map f s) rfl).eventually (hu.near_wall i b y h₁ h₂)
  · obtain ⟨R, hR⟩ := hu.bounded
    exact ⟨R, (ExtSimplex.continuous_map f).continuousAt.eventually hR⟩
  · rw [congrFun (simplexMembers_spatial f σ) s] at hz ⊢
    exact hu.good e z hz

/-- The condition passes to selections of intervals. -/
theorem reindex {K' : Fin (k + (n + 1)) → ℕ} (a : ∀ i, Fin (K' i + 1) →o Fin (K i + 1))
    (hu : IsShearAllowed g j v c σ s u) : IsShearAllowed g j v c (σ.reindex a) s u := by
  refine ⟨hu.slope, fun i b y h₁ h₂ ↦ hu.near_wall i (a i b) y h₁ h₂, hu.bounded,
    fun e z hz i hi f hf ↦ ?_⟩
  rw [congrFun (simplexMembers_reindex a σ) s] at hz ⊢
  set μ := simplexMembers σ s
  have ht : e ∈ selectedTimes a μ.base := by
    by_contra h
    rw [TangMember.label_restrict_of_notMem a μ h] at hz
    exact Option.some_ne_none z hz.symm
  rw [TangMember.label_restrict_of_mem a μ ht] at hz
  refine hasDataAt_congr_nhds ?_ (hu.good e z hz i hi f hf)
  exact mem_of_superset (selectedTimes_mem_nhds a ht) fun y hy ↦
    ⟨fun h ↦ mem_union_selectMember.2 ⟨h, hy⟩, fun h ↦ (mem_union_selectMember.1 h).1⟩

/-- Combinations with coefficients depending on the parameter are allowed. -/
theorem combination {a : ExtSimplex l → ℝ} (hd : ContDiff ℝ ∞ fun y ↦ u (y, s))
    (hd' : ContDiff ℝ ∞ fun y ↦ u' (y, s)) (ha₀ : 0 ≤ a s) (ha₁ : a s ≤ 1)
    (hu : IsShearAllowed g j v c σ s u) (hu' : IsShearAllowed g j v c σ s u') :
    IsShearAllowed g j v c σ s fun q ↦ a q.2 • u q + (1 - a q.2) • u' q := by
  have hf : ∀ y w, fderiv ℝ (fun y ↦ a s • u (y, s) + (1 - a s) • u' (y, s)) y w =
      a s * fderiv ℝ (fun y ↦ u (y, s)) y w + (1 - a s) * fderiv ℝ (fun y ↦ u' (y, s)) y w :=
    fun y w ↦ by
      rw [fderiv_fun_add ((hd.differentiable (by simp) y).fun_const_smul (a s))
        ((hd'.differentiable (by simp) y).fun_const_smul (1 - a s)),
        fderiv_fun_const_smul (hd.differentiable (by simp) y),
        fderiv_fun_const_smul (hd'.differentiable (by simp) y)]
      rfl
  refine ⟨fun y ↦ ?_, fun i b y h₁ h₂ ↦ ?_, ?_, fun e z hz i hi ↦ ?_⟩
  · rw [hf]
    exact convex_Ioi (-1 : ℝ) (mem_Ioi.2 (hu.slope y)) (mem_Ioi.2 (hu'.slope y)) ha₀
      (sub_nonneg.2 ha₁) (by ring)
  · filter_upwards [hu.near_wall i b y h₁ h₂, hu'.near_wall i b y h₁ h₂] with q hq hq'
    simp [hq, hq']
  · obtain ⟨R, hR⟩ := hu.bounded
    obtain ⟨R', hR'⟩ := hu'.bounded
    exact ⟨max R R', (hR.and hR').mono fun t ht y hy ↦ by
      simp [ht.1 y ((le_max_left _ _).trans_lt hy), ht.2 y ((le_max_right _ _).trans_lt hy)]⟩
  · have h := convex_isShearGood (hu.good e z hz i hi) (hu'.good e z hz i hi) ha₀
      (sub_nonneg.2 ha₁) (by ring)
    rw [show shiftCovector (fun q ↦ a q.2 • u q + (1 - a q.2) • u' q) s e.2 =
      a s • shiftCovector u s e.2 + (1 - a s) • shiftCovector u' s e.2 from funext fun b ↦ hf e.2 _]
    exact h

/-- The derivatives of the slices of a smooth function are continuous. -/
theorem continuous_fderiv_slice (hu : IsSmoothOver u) (w : Fin (k + (n + 1)) → ℝ) :
    Continuous fun q : (Fin (k + (n + 1)) → ℝ) × ExtSimplex l ↦
      fderiv ℝ (fun y ↦ u (y, q.2)) q.1 w := by
  let û : (Fin (k + (n + 1)) → ℝ) × (Fin l → ℝ) → ℝ :=
    fun q ↦ u (q.1, (ExtSimplex.chart l).symm q.2)
  have hû : ContDiff ℝ ∞ û := hu
  have he : ∀ q : (Fin (k + (n + 1)) → ℝ) × ExtSimplex l, fderiv ℝ (fun y ↦ u (y, q.2)) q.1 w =
      fderiv ℝ û (q.1, ExtSimplex.chart l q.2) (w, 0) := fun q ↦ by
    have h := HasFDerivAt.comp (g := û) q.1
      (hû.differentiable (by simp) (q.1, ExtSimplex.chart l q.2)).hasFDerivAt
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) q.1 (ExtSimplex.chart l q.2))
    simp only [û, Function.comp_def, Homeomorph.symm_apply_apply] at h
    rw [h.fderiv]
    simp [û]
  simp only [he]
  exact ((hû.continuous_fderiv (by simp)).comp
    (continuous_fst.prodMk ((ExtSimplex.chart l).continuous.comp continuous_snd))).clm_apply
      continuous_const

variable {G : MarkCondition k (n + 1) (Mark k n)} {i₀ : ℕ}

/-- **Allowed smooth functions are allowed nearby.** -/
theorem eventually
    (hG : v.Nonempty → ∀ {U : Set (Canon.Bordism.Ambient (k + (n + 1)))} {e w},
      G.Good U e w → (filtrationCondition k n i₀).Good U e w)
    (hμ : IsMarkedFamily G (simplexMembers σ)) (hsm : IsSmoothOver u)
    (hu : IsShearAllowed g j v c σ s u) :
    ∀ᶠ t in 𝓝 s, IsShearAllowed g j v c σ t u := by
  obtain ⟨R, hR⟩ := hu.bounded
  let μ := simplexMembers σ
  obtain ⟨F, hF⟩ := hμ.isTangFamily.isMemberFamily
  have hlo : ∀ t i b, (μ t).base.lo i b = F.grid.lo i b t := fun t i b ↦
    congrFun (congrFun (congrArg FamilyMember.lo (congrFun hF t).symm) i) b
  have hhi : ∀ t i b, (μ t).base.hi i b = F.grid.hi i b t := fun t i b ↦
    congrFun (congrFun (congrArg FamilyMember.hi (congrFun hF t).symm) i) b
  have hslope : ∀ᶠ t in 𝓝 s, ∀ y ∈ Metric.closedBall (0 : Fin (k + (n + 1)) → ℝ) R,
      -1 < fderiv ℝ (fun y ↦ u (y, t)) y (Pi.single c.castSucc 1) :=
    (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun y _ ↦
      (((continuous_fderiv_slice hsm (Pi.single c.castSucc 1)).comp continuous_swap).tendsto
        (s, y)).eventually (lt_mem_nhds (hu.slope y))
  have hwall : ∀ i b, ∀ᶠ t in 𝓝 s, ∀ y ∈ Metric.closedBall (0 : Fin (k + (n + 1)) → ℝ) R,
      y i ∈ Icc ((μ t).base.lo i b) ((μ t).base.hi i b) → u =ᶠ[𝓝 (y, t)] 0 := fun i b ↦ by
    refine (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun y _ ↦ ?_
    by_cases hy : y i ∈ Icc ((μ s).base.lo i b) ((μ s).base.hi i b)
    · exact ((continuous_swap.tendsto (s, y)).eventually
        (hu.near_wall i b y hy.1 hy.2).eventually_nhds).mono fun q hq _ ↦ hq
    · have hopen : IsOpen {q : ExtSimplex l × (Fin (k + (n + 1)) → ℝ) |
          q.2 i ∉ Icc ((μ q.1).base.lo i b) ((μ q.1).base.hi i b)} := by
        simp only [hlo, hhi]
        exact ((isClosed_le ((F.grid.lo i b).continuous.comp continuous_fst)
          ((continuous_apply i).comp continuous_snd)).inter
          (isClosed_le ((continuous_apply i).comp continuous_snd)
            ((F.grid.hi i b).continuous.comp continuous_fst))).isOpen_compl
      exact (hopen.eventually_mem (x := (s, y)) hy).mono fun q hq h ↦ absurd h hq
  have hgood : ∀ᶠ t in 𝓝 s, ∀ e, IsNewPointIn (filtrationCondition k n j) (μ t) e →
      ∀ z, (μ t).label e = some z → ∀ i ∈ v,
        IsShearGood (g i) j c (shiftCovector u t e.2) (μ t).base.union e z.1.1.2 := by
    rcases v.eq_empty_or_nonempty with rfl | hv₀
    · exact Eventually.of_forall fun t e _ z _ i hi ↦ absurd hi (Finset.notMem_empty i)
    refine eventually_forall_isNewPointIn (hG hv₀) hμ j s
      (Φ := fun p ↦ ∀ z, (μ p.2).label p.1 = some z → ∀ i ∈ v,
        IsShearGood (g i) j c (shiftCovector u p.2 p.1.2) (μ p.2).base.union p.1 z.1.1.2)
      fun e he ↦ ?_
    obtain ⟨w, hw, hwv⟩ := hμ.isTangFamily.exists_label
    obtain ⟨S, hS, hSv⟩ := exists_fibrewiseSubmanifold hμ.isTangFamily
    let ι : S → totalSet (fun t ↦ (μ t).base) := fun q ↦
      ⟨(inclLinear (k + (n + 1)) 0 q.1.1, q.1.2), (hSv q.1.2).le ⟨_, q.2, rfl⟩⟩
    have hι : Continuous ι := (((inclLinear (k + (n + 1)) 0).continuous.comp
      (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val)).subtype_mk _
    have hproj : ∀ p : totalSet (fun t ↦ (μ t).base),
        (projLinear (k + (n + 1)) 0 p.1.1, p.1.2) ∈ S ∧
          inclLinear (k + (n + 1)) 0 (projLinear (k + (n + 1)) 0 p.1.1) = p.1.1 := fun p ↦ by
      obtain ⟨x, hx, hxe⟩ := (hSv p.1.2).ge p.2
      rw [← hxe, projLinear_inclLinear]
      exact ⟨hx, rfl⟩
    let π' : totalSet (fun t ↦ (μ t).base) → S := fun p ↦ ⟨_, (hproj p).1⟩
    have hπ' : Continuous π' := (((projLinear (k + (n + 1)) 0).continuous.comp
      (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val)).subtype_mk _
    have hv : Continuous fun q : S ↦ shiftCovector u q.1.2 (ι q).1.1.2 :=
      continuous_pi fun b ↦ (continuous_fderiv_slice hsm (Pi.single b 1)).comp
        (((continuous_subtype_val.comp hι).fst.snd).prodMk
          (continuous_snd.comp continuous_subtype_val))
    have hopen : IsOpen {p : totalSet (fun t ↦ (μ t).base) | ∀ i ∈ v,
        IsShearGood (g i) j c (shiftCovector u p.1.2 p.1.1.2) (μ p.1.2).base.union p.1.1
          (w p).1.1.2} := by
      simp only [Set.ofPred_forall]
      refine v.finite_toSet.isOpen_biInter fun i _ ↦ ?_
      convert (isOpen_setOf_isShearGood (g := g i) (j := j) (c := c) hS
        (u := fun q ↦ (w (ι q)).1.1.2) (continuous_snd.comp (continuous_fst.comp
          (continuous_subtype_val.comp (hw.comp hι)))) hv).preimage hπ' using 1
      ext p
      have hp : ι (π' p) = p := Subtype.ext (Prod.ext (hproj p).2 rfl)
      show _ ↔ IsShearGood (g i) j c (shiftCovector u (π' p).1.2 (ι (π' p)).1.1.2) _ _
        (w (ι (π' p))).1.1.2
      rw [hp, show (π' p).1.2 = p.1.2 from rfl, hSv,
        show (π' p).1.1 = projLinear (k + (n + 1)) 0 p.1.1 from rfl, (hproj p).2]
      exact Iff.rfl
    obtain ⟨z, hz, -⟩ := he
    have hmem := hμ.isTangFamily.mem_union hz
    let p₀ : totalSet (fun t ↦ (μ t).base) := ⟨(e, s), hmem⟩
    obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1 hopen
    have hp₀ : p₀.1 ∈ O := (Set.ext_iff.1 hOe p₀).2 fun i hi ↦
      hu.good e _ (hwv p₀).1 i hi
    filter_upwards [hO.mem_nhds hp₀] with p hp hpu z' hz' i hi
    have h := (Set.ext_iff.1 hOe ⟨p, hpu⟩).1 hp i hi
    rwa [Option.some_injective _ ((hwv ⟨p, hpu⟩).1.symm.trans hz')] at h
  filter_upwards [hslope, eventually_all.2 fun i ↦ eventually_all.2 fun b ↦ hwall i b, hgood,
    hR.eventually_nhds, hR] with t hts htw htg htR htR'
  refine ⟨fun y ↦ ?_, fun i b y h₁ h₂ ↦ ?_, ⟨R, htR⟩, fun e z hz i hi ↦ ?_⟩
  · rcases le_or_gt ‖y‖ R with h | h
    · exact hts y (mem_closedBall_zero_iff.2 h)
    · have h0 : fderiv ℝ (fun y ↦ u (y, t)) y = 0 := by
        rw [Filter.EventuallyEq.fderiv_eq (f := 0)]
        · exact fderiv_const_apply 0
        · exact Filter.mem_of_superset ((isOpen_lt continuous_const continuous_norm).mem_nhds h)
            fun y hy ↦ htR' y hy
      simp [h0]
  · rcases le_or_gt ‖y‖ R with h | h
    · exact htw i b y (mem_closedBall_zero_iff.2 h) ⟨h₁, h₂⟩
    · filter_upwards [(continuous_snd.tendsto (y, t)).eventually htR,
        ((isOpen_lt continuous_const continuous_norm).preimage continuous_fst).mem_nhds
          (show (y, t) ∈ Prod.fst ⁻¹' {y | R < ‖y‖} from h)] with q hq hq'
      exact hq q.1 hq'
  · by_cases hnew : IsNewPointIn (filtrationCondition k n j) (μ t) e
    · exact htg e hnew z hz i hi
    · exact isShearGood_of_filtrationCondition (not_not.1 fun h ↦ hnew ⟨z, hz, h⟩)

/-- **Extensions from faces of allowed functions are allowed.** -/
theorem of_isFaceExtension
    {σ : LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n))) K (l + 1)}
    {b : Fin (l + 2) → (Fin (k + (n + 1)) → ℝ) × ExtSimplex l → ℝ} {s : ExtSimplex (l + 1)}
    {f : (Fin (k + (n + 1)) → ℝ) × ExtSimplex (l + 1) → ℝ} (hf : IsFaceExtension b s f)
    (hs : ∃ i, s.1 i = 0) (hb : ∀ i, s.1 i = 0 →
      IsShearAllowed g j v c (σ.spatial i.succAbove) (ExtSimplex.faceProj i s) (b i)) :
    IsShearAllowed g j v c σ s f := by
  obtain ⟨i₀, hi₀⟩ := hs
  have hμ₀ : ∀ i, s.1 i = 0 →
      simplexMembers (σ.spatial i.succAbove) (ExtSimplex.faceProj i s) = simplexMembers σ s :=
    fun i hi ↦ (congrFun (simplexMembers_spatial i.succAbove σ) _).trans
      (congrArg (simplexMembers σ) (ExtSimplex.map_faceProj i s hi))
  have hslice : (fun y ↦ f (y, s)) = fun y ↦ b i₀ (y, ExtSimplex.faceProj i₀ s) :=
    funext fun y ↦ hf.eq_face.self_of_nhds i₀ hi₀ y
  refine ⟨fun y ↦ hslice ▸ (hb i₀ hi₀).slope y, fun i d y h₁ h₂ ↦ ?_, ?_, fun e z hz i hi ↦ ?_⟩
  · have hU : ∀ e, s.1 e = 0 → ∀ᶠ q in 𝓝 (y, ExtSimplex.faceProj e s), b e q = 0 := fun e he ↦
      (hb e he).near_wall i d y
        (by show (σ.I i).a d (ExtSimplex.map _ _) ≤ y i; rwa [ExtSimplex.map_faceProj e s he])
        (by show y i ≤ (σ.I i).b d (ExtSimplex.map _ _); rwa [ExtSimplex.map_faceProj e s he])
    have hU' : ∀ᶠ y' in 𝓝 y, ∀ e, s.1 e = 0 →
        ∀ᶠ t in 𝓝 (ExtSimplex.faceProj e s), b e (y', t) = 0 := eventually_all.2 fun e ↦ by
      by_cases he : s.1 e = 0
      · have h := hU e he
        rw [nhds_prod_eq] at h
        exact h.curry.mono fun y' hy' _ ↦ hy'
      · exact Eventually.of_forall fun _ h ↦ absurd h he
    have hrect : ∀ e, ∃ U ∈ 𝓝 y, s.1 e = 0 →
        ∀ᶠ t in 𝓝 (ExtSimplex.faceProj e s), ∀ y' ∈ U, b e (y', t) = 0 := fun e ↦ by
      by_cases he : s.1 e = 0
      · obtain ⟨U, hU, V, hV, h⟩ := mem_nhds_prod_iff.1 (hU e he)
        exact ⟨U, hU, fun _ ↦ mem_of_superset hV fun t ht y' hy' ↦ h ⟨hy', ht⟩⟩
      · exact ⟨univ, univ_mem, fun h ↦ absurd h he⟩
    choose U hUn hUz using hrect
    have hUy : (⋂ e, U e) ∈ 𝓝 y := iInter_mem.2 hUn
    have h := hf.eq_zero (⋂ e, U e) fun e he ↦
      (hUz e he).mono fun t ht y' hy' ↦ ht y' (mem_iInter.1 hy' e)
    rw [EventuallyEq, nhds_prod_eq]
    exact eventually_prod_iff.2 ⟨_, hUy, _, h, fun {y'} hy' {t} ht ↦ ht y' hy'⟩
  · have hb' : ∀ e, ∃ R, s.1 e = 0 → ∀ᶠ t in 𝓝 (ExtSimplex.faceProj e s),
        ∀ y, R < ‖y‖ → b e (y, t) = 0 := fun e ↦ by
      by_cases he : s.1 e = 0
      · exact (hb e he).bounded.imp fun R h _ ↦ h
      · exact ⟨0, fun h ↦ absurd h he⟩
    choose R hR using hb'
    obtain ⟨M, hM⟩ := (Set.finite_range R).bddAbove
    exact ⟨M, hf.eq_zero {y | M < ‖y‖} fun e he ↦ (hR e he).mono fun t ht y hy ↦
      ht y ((hM ⟨e, rfl⟩).trans_lt hy)⟩
  · have h := (hb i₀ hi₀).good e z (by rw [hμ₀ i₀ hi₀]; exact hz) i hi
    rw [hμ₀ i₀ hi₀] at h
    rw [show shiftCovector f s e.2 = shiftCovector (b i₀) (ExtSimplex.faceProj i₀ s) e.2 from
      funext fun d ↦ congrArg (fun f ↦ fderiv ℝ f e.2 (Pi.single d 1)) hslice]
    exact h

/-- **Some function is allowed at every parameter**, where the class of the members is brought
into the slope classes by multiples of the covector of one other coordinate. -/
theorem _root_.TangleGeneral.Higher.exists_isShearAllowed
    (hG : v.Nonempty → ∀ {U : Set (Canon.Bordism.Ambient (k + (n + 1)))} {e w},
      G.Good U e w → (filtrationCondition k n i₀).Good U e w)
    {d : Fin (k + n)} (hcd : c ≠ d) {γ : Mark k n → ℝ}
    (hγ : ∀ {U : Set (Canon.Bordism.Ambient (k + (n + 1)))} {e w}, G.Good U e w → ∀ i ∈ v,
      IsShearGood (g i) j c (Pi.single d.castSucc (γ w)) U e w)
    (hμ : IsMarkedFamily G (simplexMembers σ)) (s : ExtSimplex l) :
    ∃ u, IsSmoothOver u ∧ IsShearAllowed g j v c σ s u := by
  classical
  rcases v.eq_empty_or_nonempty with rfl | hv₀
  · exact ⟨0, contDiff_const, fun y ↦ by simp, fun _ _ _ _ _ ↦ EventuallyEq.rfl,
      ⟨0, Eventually.of_forall fun _ _ _ ↦ rfl⟩,
      fun _ _ _ i hi ↦ absurd hi (Finset.notMem_empty i)⟩
  let μ := simplexMembers σ
  let γ' : Canon.Bordism.Ambient (k + (n + 1)) → ℝ := fun e ↦
    ((μ s).label e).elim 0 fun z ↦ γ z.1.1.2
  obtain ⟨W, hW, hWc, hWa, hWw, hWd⟩ := exists_shift_at (hG hv₀) hμ j s
    (fun h ↦ hcd (Fin.castSucc_injective _ h) : c.castSucc ≠ d.castSucc) γ'
  refine ⟨fun q ↦ W q.1, hW.comp contDiff_fst, hWa, fun i b y h₁ h₂ ↦ ?_, ?_, fun e z hz i hi ↦ ?_⟩
  · have hy' : y ∉ tsupport W := fun h ↦ hWw.self_of_nhds y h i b ⟨h₁, h₂⟩
    exact (continuous_fst.tendsto (y, s)).eventually
      ((isClosed_tsupport W).isOpen_compl.eventually_mem hy') |>.mono fun q hq ↦
        image_eq_zero_of_notMem_tsupport hq
  · obtain ⟨R, hR⟩ := hWc.isCompact.isBounded.exists_norm_le
    exact ⟨R, Eventually.of_forall fun t y hy ↦
      image_eq_zero_of_notMem_tsupport fun h ↦ (hR y h).not_gt hy⟩
  · by_cases hnew : IsNewPointIn (filtrationCondition k n j) (μ s) e
    · have hs : shiftCovector (fun q : (Fin (k + (n + 1)) → ℝ) × ExtSimplex l ↦ W q.1) s e.2 =
          Pi.single d.castSucc (γ z.1.1.2) := funext fun b ↦ by
        show fderiv ℝ W e.2 (Pi.single b 1) = _
        rw [(hWd e hnew).2]
        simp [γ', μ, hz, Pi.single_apply, eq_comm]
      rw [hs]
      exact hγ (hμ.good s e z hz) i hi
    · exact isShearGood_of_filtrationCondition (not_not.1 fun h ↦ hnew ⟨z, hz, h⟩)

end IsShearAllowed

end TangleGeneral.Higher
