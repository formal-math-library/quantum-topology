import Canon.Published5.RibbonIsotopy
import Canon.Lemmas.FurtherTheory.VectorBundleCharts
import Canon.Lemmas.Manifold.TangentBundleModelSpaceMk
import Canon.Lemmas.FurtherNotions.CouponTurn.SystemValue
import Canon.Lemmas.FurtherNotions.RibbonIsotopy.Stages
import Canon.Lemmas.FurtherNotions.SurfaceDeformation.Invariance
import Canon.Lemmas.RibbonGraph.Diagrams
import Canon.Lemmas.RibbonGraph.DumbbellSlide
import Canon.Lemmas.RibbonGraph.TurnedAnnulus

/-!
# Tests for isotopies of ribbon graphs in a thickened surface

* To be joined by an isotopy is an equivalence relation. An isotopy keeps the graph and the colours,
  it does not jump, and it does not leave a component of the surface.
* Diagrams with the same figure are isotopic: the numbers and the parameters of the ribbons and
  coupons do not count. The colours of the coupons do.
* Over the open unit square of the plane, isotopic diagrams are those that can be deformed into each
  other through ribbon diagrams, `RibbonGraphB.Diagram.IsDeformableTo`.
* A coupon may move, and a ribbon may slide along the bases of the coupons that it joins. An annulus
  cannot lose a full turn around its core.
* Isotopic diagrams give the same morphism of the skein category of the surface.
-/

namespace Published5.RibbonIsotopySanity

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace RibbonGraphB
open FurtherNotions FurtherNotions.CouponTurn FurtherNotions.RibbonGraphB.SurfaceDiagram
open scoped ContDiff Topology Manifold

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {U : Opens M} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-! ### General laws -/

/-- An isotopy is a family of diagrams whose curves, framings and squares form a smooth family. -/
theorem isRibbonIsotopy_iff {D : unitInterval → SurfaceDiagram U A B} :
    IsRibbonIsotopy D ↔ ∃ (Γ : RibbonGraphB) (x : Γ.Colouring C)
      (γ : Fin Γ.ribbons → ℝ × ℝ → M × ℝ) (ν : Fin Γ.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ)
      (κ : Fin Γ.coupons → ℝ × ℝ × ℝ → M × ℝ), IsSmoothFamily (Icc 0 1) γ ν κ ∧
        ∀ t : unitInterval, (D t).data = dataAt x γ ν κ t := by
  refine exists_congr fun Γ => exists_congr fun x => exists_congr fun γ => exists_congr fun ν =>
    exists_congr fun κ => ⟨fun ⟨h, h', hD⟩ => ⟨⟨fun r => ?_, fun r => (h r).2, fun c => ?_⟩, hD⟩,
      fun ⟨h, hD⟩ => ⟨fun r => ⟨?_, h.framing r⟩, fun c => ?_, hD⟩⟩
  · exact ⟨((contMDiffOn_prod_iff _).1 (h r).1).1,
      contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_prod_iff _).1 (h r).1).2⟩
  · exact ⟨((contMDiffOn_prod_iff _).1 (h' c)).1,
      contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_prod_iff _).1 (h' c)).2⟩
  · exact (h.strand r).1.prodMk (h.strand r).2.contMDiffOn
  · exact (h.plaque c).1.prodMk (h.plaque c).2.contMDiffOn

/-- A diagram that does not move is an isotopy. -/
theorem isRibbonIsotopy_const (S : SurfaceDiagram U A B) : IsRibbonIsotopy fun _ => S :=
  isRibbonIsotopy_iff.2 ⟨S.graph, S.colouring, fun r p => S.strand r p.2,
    fun r p => S.framing r p.2, fun c p => S.plaque c p.2,
    ⟨fun r => ⟨((S.strand_contMDiff r).1.comp contDiff_snd.contMDiff).contMDiffOn,
      ((S.strand_contMDiff r).2.comp contDiff_snd).contDiffOn⟩,
    fun r => ⟨((S.framing_contMDiff r).1.comp contDiff_snd.contMDiff).contMDiffOn,
      ((S.framing_contMDiff r).2.comp contDiff_snd).contDiffOn⟩,
    fun c => ⟨((S.plaque_contMDiff c).1.comp contDiff_snd.contMDiff).contMDiffOn,
      ((S.plaque_contMDiff c).2.comp contDiff_snd).contDiffOn⟩⟩, fun _ => rfl⟩

/-- An isotopy that is run through with another clock is an isotopy: the clock is a smooth function
`f` that carries `[0, 1]` into `[0, 1]`. -/
theorem isRibbonIsotopy_comp {D : unitInterval → SurfaceDiagram U A B} (h : IsRibbonIsotopy D)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Icc 0 1)) (hm : MapsTo f (Icc 0 1) (Icc 0 1)) :
    IsRibbonIsotopy fun t => D ⟨f t, hm t.2⟩ := by
  obtain ⟨Γ, x, γ, ν, κ, hs, h⟩ := isRibbonIsotopy_iff.1 h
  have hc : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (f p.1, p.2)) (Icc 0 1 ×ˢ univ) :=
    (hf.comp contDiffOn_fst fun _ hp => hp.1).prodMk contDiffOn_snd
  have hc' : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => (f p.1, p.2)) (Icc 0 1 ×ˢ univ) :=
    (hf.comp contDiffOn_fst fun _ hp => hp.1).prodMk contDiffOn_snd
  have hm' : MapsTo (fun p : ℝ × ℝ => (f p.1, p.2)) (Icc 0 1 ×ˢ univ) (Icc 0 1 ×ˢ univ) :=
    fun _ hp => ⟨hm hp.1, mem_univ _⟩
  have hm'' : MapsTo (fun p : ℝ × ℝ × ℝ => (f p.1, p.2)) (Icc 0 1 ×ˢ univ)
      (Icc 0 1 ×ˢ univ) := fun _ hp => ⟨hm hp.1, mem_univ _⟩
  exact isRibbonIsotopy_iff.2 ⟨Γ, x, fun r p => γ r (f p.1, p.2), fun r p => ν r (f p.1, p.2),
    fun c p => κ c (f p.1, p.2),
    ⟨fun r => ⟨(hs.strand r).1.comp hc.contMDiffOn hm', (hs.strand r).2.comp hc hm'⟩,
      fun r => ⟨(hs.framing r).1.comp hc.contMDiffOn hm', (hs.framing r).2.comp hc hm'⟩,
      fun c => ⟨(hs.plaque c).1.comp hc'.contMDiffOn hm'', (hs.plaque c).2.comp hc' hm''⟩⟩,
    fun t => h _⟩

/-- A map of a time and a parameter is smooth if it is one smooth map before the time `2 / 3` and
one smooth map after the time `1 / 3`. -/
theorem contMDiff_of_eq_of_eq {F H E' N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H] {I : ModelWithCorners ℝ E' H}
    [TopologicalSpace N] [ChartedSpace H N] {f g k : ℝ × F → N} (hf : ContMDiff 𝓘(ℝ, ℝ × F) I ∞ f)
    (hg : ContMDiff 𝓘(ℝ, ℝ × F) I ∞ g) (h : ∀ p, p.1 < 2 / 3 → k p = f p)
    (h' : ∀ p, 1 / 3 < p.1 → k p = g p) : ContMDiff 𝓘(ℝ, ℝ × F) I ∞ k := by
  intro p
  rcases lt_or_ge p.1 (2 / 3) with hp | hp
  · exact (hf p).congr_of_eventuallyEq
      ((continuous_fst.tendsto p).eventually_lt_const hp |>.mono fun q hq => h q hq)
  · exact (hg p).congr_of_eventuallyEq
      ((continuous_fst.tendsto p).eventually_const_lt (by linarith) |>.mono fun q hq => h' q hq)

/-- Two maps of a time and a parameter run through one after the other, with a rest between them. -/
noncomputable def inTurn {F N : Type*} (f g : ℝ × F → N) (p : ℝ × F) : N :=
  if p.1 ≤ 1 / 2 then f (Real.smoothTransition (3 * p.1), p.2)
  else g (Real.smoothTransition (3 * p.1 - 2), p.2)

/-- Until the rest is over, this is the first map. -/
theorem inTurn_of_lt {F N : Type*} {f g : ℝ × F → N} (h : ∀ q, g (0, q) = f (1, q)) {p : ℝ × F}
    (hp : p.1 < 2 / 3) : inTurn f g p = f (Real.smoothTransition (3 * p.1), p.2) := by
  rw [inTurn]
  split_ifs with h'
  · rfl
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith), h]

/-- After the rest has begun, this is the second map. -/
theorem inTurn_of_gt {F N : Type*} {f g : ℝ × F → N} (h : ∀ q, g (0, q) = f (1, q)) {p : ℝ × F}
    (hp : 1 / 3 < p.1) : inTurn f g p = g (Real.smoothTransition (3 * p.1 - 2), p.2) := by
  rw [inTurn]
  split_ifs with h'
  · rw [Real.smoothTransition.one_of_one_le (show 1 ≤ 3 * p.1 by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), h]
  · rfl

/-- **To be joined by an isotopy is an equivalence relation.** -/
theorem equivalence_ribbonIsotopyStep :
    Equivalence (RibbonIsotopyStep (U := U) (A := A) (B := B)) where
  refl S := ⟨fun _ => S, isRibbonIsotopy_const S, rfl, rfl⟩
  symm := by
    rintro S S' ⟨D, hD, rfl, rfl⟩
    refine ⟨_, isRibbonIsotopy_comp hD (f := fun t => 1 - t) (by fun_prop)
      fun t ht => ⟨sub_nonneg.2 ht.2, sub_le_self 1 ht.1⟩, ?_, ?_⟩ <;>
    exact congrArg D (Subtype.ext (by simp))
  trans := by
    rintro S S' S'' ⟨D, hD, rfl, rfl⟩ ⟨D', hD', h, rfl⟩
    obtain ⟨Γ, x, γ, ν, κ, hs, hD⟩ := isRibbonIsotopy_iff.1 hD
    obtain ⟨Γ', x', γ', ν', κ', hs', hD'⟩ := isRibbonIsotopy_iff.1 hD'
    have e : dataAt x' γ' ν' κ' 0 = dataAt x γ ν κ 1 :=
      (hD' 0).symm.trans ((congrArg _ h).trans (hD 1))
    obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 e
    simp only [heq_eq_eq, Prod.mk.injEq] at e
    obtain ⟨rfl, hγ, hν, hκ⟩ := e
    have hσ (t : ℝ) : Real.smoothTransition t ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
    have h1 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (a : ℝ) : ContDiff ℝ ∞
        fun p : ℝ × F => (Real.smoothTransition (3 * p.1 - a), p.2) :=
      (Real.smoothTransition.contDiff.comp (by fun_prop)).prodMk contDiff_snd
    have h0 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] : ContDiff ℝ ∞
        fun p : ℝ × F => (Real.smoothTransition (3 * p.1), p.2) :=
      (Real.smoothTransition.contDiff.comp (by fun_prop)).prodMk contDiff_snd
    have hγ' (r q) : γ' r (0, q) = γ r (1, q) := congrFun (congrFun hγ r) q
    have hν' (r q) : ν' r (0, q) = ν r (1, q) := congrFun (congrFun hν r) q
    have hκ' (c q) : κ' c (0, q) = κ c (1, q) := congrFun (congrFun hκ c) q
    refine ⟨fun t => if (t : ℝ) ≤ 1 / 2 then D ⟨_, hσ (3 * t)⟩ else D' ⟨_, hσ (3 * t - 2)⟩,
      isRibbonIsotopy_iff.2 ⟨_, x', fun r => inTurn (γ r) (γ' r), fun r => inTurn (ν r) (ν' r),
        fun c => inTurn (κ c) (κ' c), ⟨fun r => ⟨?_, ?_⟩, fun r => ⟨?_, ?_⟩, fun c => ⟨?_, ?_⟩⟩,
        fun t => ?_⟩, ?_, ?_⟩
    · exact (contMDiff_of_eq_of_eq
        ((hs.strand r).1.comp_contMDiff h0.contMDiff fun p => ⟨hσ _, mem_univ _⟩)
        ((hs'.strand r).1.comp_contMDiff (h1 2).contMDiff fun p => ⟨hσ _, mem_univ _⟩)
        (fun p hp => congrArg Prod.fst (inTurn_of_lt (hγ' r) hp))
        fun p hp => congrArg Prod.fst (inTurn_of_gt (hγ' r) hp)).contMDiffOn
    · exact (contMDiff_iff_contDiff.1 (contMDiff_of_eq_of_eq
        ((hs.strand r).2.comp_contDiff h0 fun p => ⟨hσ _, mem_univ _⟩).contMDiff
        ((hs'.strand r).2.comp_contDiff (h1 2) fun p => ⟨hσ _, mem_univ _⟩).contMDiff
        (fun p hp => congrArg Prod.snd (inTurn_of_lt (hγ' r) hp))
        fun p hp => congrArg Prod.snd (inTurn_of_gt (hγ' r) hp))).contDiffOn
    · let ξ (a : M × ℝ) (b : ℝ × ℝ × ℝ) : TangentBundle 𝓘(ℝ, ℝ × ℝ) M := ⟨a.1, (b.1, b.2.1)⟩
      exact (contMDiff_of_eq_of_eq
        ((hs.framing r).1.comp_contMDiff h0.contMDiff fun p => ⟨hσ _, mem_univ _⟩)
        ((hs'.framing r).1.comp_contMDiff (h1 2).contMDiff fun p => ⟨hσ _, mem_univ _⟩)
        (fun p hp => congrArg₂ ξ (inTurn_of_lt (hγ' r) hp) (inTurn_of_lt (hν' r) hp))
        fun p hp => congrArg₂ ξ (inTurn_of_gt (hγ' r) hp) (inTurn_of_gt (hν' r) hp)).contMDiffOn
    · exact (contMDiff_iff_contDiff.1 (contMDiff_of_eq_of_eq
        ((hs.framing r).2.comp_contDiff h0 fun p => ⟨hσ _, mem_univ _⟩).contMDiff
        ((hs'.framing r).2.comp_contDiff (h1 2) fun p => ⟨hσ _, mem_univ _⟩).contMDiff
        (fun p hp => congrArg (fun w => w.2.2) (inTurn_of_lt (hν' r) hp))
        fun p hp => congrArg (fun w => w.2.2) (inTurn_of_gt (hν' r) hp))).contDiffOn
    · exact (contMDiff_of_eq_of_eq
        ((hs.plaque c).1.comp_contMDiff h0.contMDiff fun p => ⟨hσ _, mem_univ _⟩)
        ((hs'.plaque c).1.comp_contMDiff (h1 2).contMDiff fun p => ⟨hσ _, mem_univ _⟩)
        (fun p hp => congrArg Prod.fst (inTurn_of_lt (hκ' c) hp))
        fun p hp => congrArg Prod.fst (inTurn_of_gt (hκ' c) hp)).contMDiffOn
    · exact (contMDiff_iff_contDiff.1 (contMDiff_of_eq_of_eq
        ((hs.plaque c).2.comp_contDiff h0 fun p => ⟨hσ _, mem_univ _⟩).contMDiff
        ((hs'.plaque c).2.comp_contDiff (h1 2) fun p => ⟨hσ _, mem_univ _⟩).contMDiff
        (fun p hp => congrArg Prod.snd (inTurn_of_lt (hκ' c) hp))
        fun p hp => congrArg Prod.snd (inTurn_of_gt (hκ' c) hp))).contDiffOn
    · by_cases ht : (t : ℝ) ≤ 1 / 2
      · simp only [ht, if_true, hD, dataAt, inTurn]
      · simp only [ht, if_false, hD', dataAt, inTurn]
    · have e0 : ((0 : unitInterval) : ℝ) ≤ 1 / 2 := by norm_num
      exact (if_pos e0).trans (congrArg D (Subtype.ext (by simp)))
    · have e1 : ¬ ((1 : unitInterval) : ℝ) ≤ 1 / 2 := by norm_num
      refine (if_neg e1).trans (congrArg D' (Subtype.ext ?_))
      exact Real.smoothTransition.one_of_one_le (by norm_num)

/-- The diagrams that an isotopy joins are those that a smooth deformation through ribbon diagrams
joins. -/
theorem ribbonIsotopyStep_iff_isDeformationStep {S S' : SurfaceDiagram U A B} :
    RibbonIsotopyStep S S' ↔ IsDeformationStep S S' := by
  constructor
  · rintro ⟨D, hD, rfl, rfl⟩
    obtain ⟨Γ, x, γ, ν, κ, hs, hD⟩ := isRibbonIsotopy_iff.1 hD
    obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (hD 0)
    simp only [heq_eq_eq, Prod.mk.injEq] at e
    obtain ⟨rfl, -⟩ := e
    exact ⟨γ, ν, κ, hs, fun t ht => ⟨D ⟨t, ht⟩, hD ⟨t, ht⟩⟩, hD 0, hD 1⟩
  · rintro ⟨γ, ν, κ, hs, hS, h0, h1⟩
    choose D hD using fun t : unitInterval => hS t t.2
    exact ⟨D, isRibbonIsotopy_iff.2 ⟨_, _, γ, ν, κ, hs, hD⟩, data_injective ((hD 0).trans h0.symm),
      data_injective ((hD 1).trans h1.symm)⟩

/-- The graph, with its colours, does not change in an isotopy. -/
theorem graph_colouring_eq {D : unitInterval → SurfaceDiagram U A B} (h : IsRibbonIsotopy D)
    (t t' : unitInterval) : (⟨(D t).graph, (D t).colouring⟩ : Σ Γ : RibbonGraphB, Γ.Colouring C) =
      ⟨(D t').graph, (D t').colouring⟩ := by
  obtain ⟨Γ, x, γ, ν, κ, -, h⟩ := isRibbonIsotopy_iff.1 h
  have key (t) := congrArg (fun d : Data C M => (⟨d.1, d.2.1⟩ : Σ Γ : RibbonGraphB, Γ.Colouring C))
    (h t)
  exact (key t).trans (key t').symm

/-- What is continuous in a time and does not change after the time `0` has not changed at all. -/
theorem eq_of_continuousOn {X : Type*} [TopologicalSpace X] [T2Space X] {f : ℝ → X}
    (hf : ContinuousOn f (Icc 0 1)) (h : ∀ t ∈ Ioc (0 : ℝ) 1, f t = f 1) : f 0 = f 1 := by
  have : (𝓝[Ioc (0 : ℝ) 1] 0).NeBot := left_nhdsWithin_Ioc_neBot zero_lt_one
  exact tendsto_nhds_unique ((hf 0 (left_mem_Icc.2 zero_le_one)).mono_left
    (nhdsWithin_mono _ Ioc_subset_Icc_self)) (tendsto_const_nhds.congr'
      (eventually_nhdsWithin_of_forall fun t ht => (h t ht).symm))

/-- An isotopy does not jump: if a diagram stands still in an isotopy after the time `0`, then it is
the one at the time `0`. -/
theorem eq_of_isRibbonIsotopy_jump [T2Space M] {S S' : SurfaceDiagram U A B}
    (h : IsRibbonIsotopy fun t => if t = 0 then S else S') : S = S' := by
  obtain ⟨Γ, x, γ, ν, κ, hs, hD⟩ := isRibbonIsotopy_iff.1 h
  have h0 : S.data = dataAt x γ ν κ 0 := by simpa using hD 0
  have h1 (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) : S'.data = dataAt x γ ν κ t := by
    have h := hD ⟨t, ht.1.le, ht.2⟩
    beta_reduce at h
    rwa [if_neg fun h => ht.1.ne' (congrArg Subtype.val h)] at h
  have h2 (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) := Prod.mk.inj (eq_of_heq (Sigma.mk.inj
    ((h1 t ht).symm.trans (h1 1 (right_mem_Ioc.2 zero_lt_one)))).2)
  have h3 (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) := Prod.mk.inj (h2 t ht).2
  have h4 (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) := Prod.mk.inj (h3 t ht).2
  have hγ (r s) (t) (ht : t ∈ Ioc (0 : ℝ) 1) : γ r (t, s) = γ r (1, s) :=
    congrFun (congrFun (h3 t ht).1 r) s
  have hν (r s) (t) (ht : t ∈ Ioc (0 : ℝ) 1) : ν r (t, s) = ν r (1, s) :=
    congrFun (congrFun (h4 t ht).1 r) s
  have hκ (c q) (t) (ht : t ∈ Ioc (0 : ℝ) 1) : κ c (t, q) = κ c (1, q) :=
    congrFun (congrFun (h4 t ht).2 c) q
  have hc (s : ℝ) : ContinuousOn (fun t : ℝ => (t, s)) (Icc 0 1) := by fun_prop
  have hc' (q : ℝ × ℝ) : ContinuousOn (fun t : ℝ => (t, q)) (Icc 0 1) := by fun_prop
  have hm {F : Type} (s : F) : MapsTo (fun t : ℝ => (t, s)) (Icc 0 1) (Icc 0 1 ×ˢ univ) :=
    fun _ ht => ⟨ht, mem_univ _⟩
  have : T2Space (TangentBundle 𝓘(ℝ, ℝ × ℝ) M) :=
    FurtherTheory.VectorBundleCharts.t2Space_totalSpace (ℝ × ℝ) _
  let ξ (a : M × ℝ) (b : ℝ × ℝ × ℝ) : TangentBundle 𝓘(ℝ, ℝ × ℝ) M := ⟨a.1, (b.1, b.2.1)⟩
  have eγ (r s) : γ r (0, s) = γ r (1, s) := Prod.ext
    (eq_of_continuousOn ((hs.strand r).1.continuousOn.comp (hc s) (hm s))
      fun t ht => congrArg Prod.fst (hγ r s t ht))
    (eq_of_continuousOn ((hs.strand r).2.continuousOn.comp (hc s) (hm s))
      fun t ht => congrArg Prod.snd (hγ r s t ht))
  have eν (r s) : ν r (0, s) = ν r (1, s) := by
    have h5 : ((ν r (0, s)).1, (ν r (0, s)).2.1) = ((ν r (1, s)).1, (ν r (1, s)).2.1) :=
      congrArg (fun ξ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M => (ξ.snd : ℝ × ℝ)) (eq_of_continuousOn
        ((hs.framing r).1.continuousOn.comp (hc s) (hm s))
          fun t ht => congrArg₂ ξ (hγ r s t ht) (hν r s t ht))
    exact Prod.ext (Prod.mk.inj h5).1 (Prod.ext (Prod.mk.inj h5).2
      (eq_of_continuousOn ((hs.framing r).2.continuousOn.comp (hc s) (hm s))
        fun t ht => congrArg (fun w => w.2.2) (hν r s t ht)))
  have eκ (c q) : κ c (0, q) = κ c (1, q) := Prod.ext
    (eq_of_continuousOn ((hs.plaque c).1.continuousOn.comp (hc' q) (hm q))
      fun t ht => congrArg Prod.fst (hκ c q t ht))
    (eq_of_continuousOn ((hs.plaque c).2.continuousOn.comp (hc' q) (hm q))
      fun t ht => congrArg Prod.snd (hκ c q t ht))
  refine data_injective (h0.trans (Eq.trans ?_ (h1 1 (right_mem_Ioc.2 zero_lt_one)).symm))
  simp only [dataAt, eγ, eν, eκ]

/-- The numbers and the parameters of the ribbons and coupons do not matter: diagrams with the same
figure are isotopic. -/
theorem ribbonIsotopic_of_figure_eq {S S' : SurfaceDiagram U A B} (h : S.figure = S'.figure) :
    RibbonIsotopic S S' :=
  .rel _ _ (.inl (congrArg forgetParameters h))

/-- The ends of an isotopy are isotopic. -/
theorem ribbonIsotopic_of_step {S S' : SurfaceDiagram U A B} (h : RibbonIsotopyStep S S') :
    RibbonIsotopic S S' :=
  .rel _ _ (.inr h)

/-- Isotopic diagrams have coupons of the same colours. -/
theorem couponColours_eq_of_ribbonIsotopic {S S' : SurfaceDiagram U A B} (h : RibbonIsotopic S S') :
    range (fun c => Arrow.mk (S.colouring.coupon c)) =
      range fun c => Arrow.mk (S'.colouring.coupon c) := by
  have key (S : SurfaceDiagram U A B) : range (fun c => Arrow.mk (S.colouring.coupon c)) =
      Prod.snd '' (forgetParameters S.figure).2 := by
    ext f
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨(unitSquare.domRestrict (S.plaque c), Arrow.mk (S.colouring.coupon c)),
        ⟨Homeomorph.refl _, ⟨fun _ _ => Iff.rfl, fun _ _ _ _ _ h => h⟩, c, rfl⟩, rfl⟩
    · rintro ⟨w, ⟨ρ, -, c, hc⟩, rfl⟩
      exact ⟨c, congrArg Prod.snd hc⟩
  induction h with
  | rel S S' h =>
    rcases h with h | ⟨D, hD, rfl, rfl⟩
    · rw [key, key, h]
    · exact congrArg (fun d : Σ Γ : RibbonGraphB, Γ.Colouring C =>
        range fun c => Arrow.mk (d.2.coupon c)) (graph_colouring_eq hD 0 1)
  | refl _ => rfl
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h h' => exact h.trans h'

/-- **An isotopy does not carry a part of a graph to another component of the surface.** If the
surface falls into the disjoint open parts `V` and `W`, then of two isotopic diagrams both have
points over `V` or neither has. -/
theorem nonempty_inter_iff_of_ribbonIsotopic {S S' : SurfaceDiagram U A B} (h : RibbonIsotopic S S')
    {V W : Set M} (hV : IsOpen V) (hW : IsOpen W) (hVW : Disjoint V W)
    (hU : (U : Set M) ⊆ V ∪ W) : (S.support ∩ Prod.fst ⁻¹' V).Nonempty ↔
      (S'.support ∩ Prod.fst ⁻¹' V).Nonempty := by
  have key {D : unitInterval → SurfaceDiagram U A B} (hD : IsRibbonIsotopy D) (a b : unitInterval)
      (h : ((D a).support ∩ Prod.fst ⁻¹' V).Nonempty) :
      ((D b).support ∩ Prod.fst ⁻¹' V).Nonempty := by
    obtain ⟨Γ, x, γ, ν, κ, hs, hD⟩ := isRibbonIsotopy_iff.1 hD
    have hS (t : unitInterval) : (D t).support =
        (⋃ r, (fun s => γ r (t, s)) '' Icc 0 1) ∪ ⋃ c, (fun q => κ c (t, q)) '' unitSquare :=
      congrArg (fun d : Data C M =>
        (⋃ r, d.2.2.1 r '' Icc 0 1) ∪ ⋃ c, d.2.2.2.2 c '' unitSquare) (hD t)
    have hc {f : ℝ → M} (hf : ContinuousOn f (Icc 0 1)) (hfU : ∀ t : unitInterval, f t ∈ U)
        (h : f a ∈ V) : f b ∈ V :=
      (isPreconnected_Icc.image f hf).subset_left_of_subset_union hV hW hVW
        (by rintro _ ⟨t, ht, rfl⟩; exact hU (hfU ⟨t, ht⟩)) ⟨f a, mem_image_of_mem f a.2, h⟩
        (mem_image_of_mem f b.2)
    obtain ⟨z, hz, hzV⟩ := h
    rw [hS] at hz
    rcases hz with hz | hz
    · obtain ⟨r, s, hs', rfl⟩ := mem_iUnion.1 hz
      have hm (t : unitInterval) : γ r (t, s) ∈ (D t).support :=
        hS t ▸ .inl (mem_iUnion.2 ⟨r, mem_image_of_mem _ hs'⟩)
      exact ⟨γ r (b, s), hm b, hc (f := fun t => (γ r (t, s)).1)
        ((hs.strand r).1.continuousOn.comp (by fun_prop) fun t ht => ⟨ht, mem_univ _⟩)
        (fun t => (D t).fst_mem_of_mem_support (hm t)) hzV⟩
    · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hz
      have hm (t : unitInterval) : κ c (t, q) ∈ (D t).support :=
        hS t ▸ .inr (mem_iUnion.2 ⟨c, mem_image_of_mem _ hq⟩)
      exact ⟨κ c (b, q), hm b, hc (f := fun t => (κ c (t, q)).1)
        ((hs.plaque c).1.continuousOn.comp (by fun_prop) fun t ht => ⟨ht, mem_univ _⟩)
        (fun t => (D t).fst_mem_of_mem_support (hm t)) hzV⟩
  induction h with
  | rel S S' h =>
    rcases h with h | ⟨D, hD, rfl, rfl⟩
    · rw [FurtherNotions.SurfaceDeformation.support_eq_of_forgetParameters_eq h]
    · exact ⟨key hD 0 1, key hD 1 0⟩
  | refl _ => rfl
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h h' => exact h.trans h'

/-! ### The square -/

/-- Over the open unit square of the plane the isotopies are the smooth families of ribbon diagrams
over the square. -/
theorem isRibbonIsotopy_toSurface_iff {A B : Boundary C} {D : unitInterval → Diagram A B} :
    IsRibbonIsotopy (fun t => (D t).toSurface) ↔
      ∃ F : Diagram.Family A B (Icc (0 : ℝ) 1), ∀ t : unitInterval, D t = F.diagram t t.2 := by
  rw [isRibbonIsotopy_iff]
  constructor
  · rintro ⟨Γ, x, γ, ν, κ, hs, hD⟩
    have hshape (t : unitInterval) := congrArg (fun d : Data C (ℝ × ℝ) => Shape.mk d.1 d.2.1
      (fun r s => ((d.2.2.1 r s).1.1, (d.2.2.1 r s).1.2, (d.2.2.1 r s).2)) d.2.2.2.1
      fun c q => ((d.2.2.2.2 c q).1.1, (d.2.2.2.2 c q).1.2, (d.2.2.2.2 c q).2)) (hD t)
    have hν (r) := contMDiffOn_iff_contDiffOn.1
      (Manifold.contMDiffOn_tangentBundle_modelSpace_mk_iff.1 (hs.framing r).1).2
    exact ⟨
      { graph := Γ
        colouring := x
        strand := fun r p => ((γ r p).1.1, (γ r p).1.2, (γ r p).2)
        framing := ν
        plaque := fun c p => ((κ c p).1.1, (κ c p).1.2, (κ c p).2)
        strand_contDiffOn := fun r => (contMDiffOn_iff_contDiffOn.1 (hs.strand r).1).fst.prodMk
          ((contMDiffOn_iff_contDiffOn.1 (hs.strand r).1).snd.prodMk (hs.strand r).2)
        framing_contDiffOn := fun r => (hν r).fst.prodMk ((hν r).snd.prodMk (hs.framing r).2)
        plaque_contDiffOn := fun c => (contMDiffOn_iff_contDiffOn.1 (hs.plaque c).1).fst.prodMk
          ((contMDiffOn_iff_contDiffOn.1 (hs.plaque c).1).snd.prodMk (hs.plaque c).2)
        exists_diagram := fun t ht => ⟨D ⟨t, ht⟩, hshape ⟨t, ht⟩⟩ },
      fun t => Diagram.Family.eq_diagram _ t.2 (hshape t)⟩
  · rintro ⟨F, hF⟩
    obtain rfl : D = fun t : unitInterval => F.diagram t t.2 := funext hF
    exact ⟨F.graph, F.colouring,
      fun r p => (((F.strand r p).1, (F.strand r p).2.1), (F.strand r p).2.2), F.framing,
      fun c p => (((F.plaque c p).1, (F.plaque c p).2.1), (F.plaque c p).2.2),
      ⟨fun r => ⟨((F.strand_contDiffOn r).fst.prodMk (F.strand_contDiffOn r).snd.fst).contMDiffOn,
          (F.strand_contDiffOn r).snd.snd⟩,
        fun r => ⟨Manifold.contMDiffOn_tangentBundle_modelSpace_mk_iff.2
          ⟨((F.strand_contDiffOn r).fst.prodMk (F.strand_contDiffOn r).snd.fst).contMDiffOn,
            ((F.framing_contDiffOn r).fst.prodMk (F.framing_contDiffOn r).snd.fst).contMDiffOn⟩,
          (F.framing_contDiffOn r).snd.snd⟩,
        fun c => ⟨((F.plaque_contDiffOn c).fst.prodMk (F.plaque_contDiffOn c).snd.fst).contMDiffOn,
          (F.plaque_contDiffOn c).snd.snd⟩⟩, fun _ => rfl⟩

/-- Over the open unit square of the plane the diagrams joined by an isotopy are the ends of the
smooth families of ribbon diagrams over the square. -/
theorem ribbonIsotopyStep_toSurface_iff {A B : Boundary C} {D D' : Diagram A B} :
    RibbonIsotopyStep D.toSurface D'.toSurface ↔ D.IsDeformationStep D' := by
  rw [Diagram.isDeformationStep_iff_exists_family]
  constructor
  · rintro ⟨T, hT, h0, h1⟩
    obtain ⟨E, rfl⟩ : ∃ E : unitInterval → Diagram A B, T = fun t => (E t).toSurface :=
      ⟨fun t => Diagram.surfaceEquiv.symm (T t),
        funext fun t => (Diagram.surfaceEquiv.apply_symm_apply (T t)).symm⟩
    obtain ⟨F, hF⟩ := isRibbonIsotopy_toSurface_iff.1 hT
    obtain rfl : E 0 = D := Diagram.surfaceEquiv.injective h0
    obtain rfl : E 1 = D' := Diagram.surfaceEquiv.injective h1
    exact ⟨F, congrArg Diagram.shape (hF 0), congrArg Diagram.shape (hF 1)⟩
  · rintro ⟨F, h0, h1⟩
    exact ⟨_, isRibbonIsotopy_toSurface_iff.2 ⟨F, fun _ => rfl⟩,
      congrArg Diagram.toSurface (F.eq_diagram (left_mem_Icc.2 zero_le_one) h0).symm,
      congrArg Diagram.toSurface (F.eq_diagram (right_mem_Icc.2 zero_le_one) h1).symm⟩

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- Two figures that are the same without the parameters of their coupons, when they are read in the
plane times the line, are so in space. -/
theorem forgetParameters_eq_of_toSurface {S T : Figure C}
    (h : forgetParameters S.toSurface = forgetParameters T.toSurface) :
    forgetParameters S = forgetParameters T := by
  have h1 : Function.Injective fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C =>
      (((z.1.1, z.1.2.1), z.1.2.2), z.2) := fun z z' h =>
    Prod.ext (surfacePt_injective (congrArg Prod.fst h)) (congrArg (fun w => w.2) h)
  have h2 : Function.Injective fun w : (unitSquare → ℝ × ℝ × ℝ) × Arrow C =>
      ((fun q => (((w.1 q).1, (w.1 q).2.1), (w.1 q).2.2)), w.2) := fun w w' h =>
    Prod.ext (funext fun q => surfacePt_injective (congrFun (congrArg Prod.fst h) q))
      (congrArg (fun w => w.2) h)
  have key (R : Figure C) (w) : w ∈ (forgetParameters R).2 ↔
      ((fun q => (((w.1 q).1, (w.1 q).2.1), (w.1 q).2.2)), w.2) ∈
        (forgetParameters R.toSurface).2 :=
    exists_congr fun ρ => and_congr_right fun _ =>
      (h2.mem_set_image (s := R.2) (a := (w.1 ∘ ρ, w.2))).symm
  exact Prod.ext (h1.image_injective (congrArg Prod.fst h))
    (Set.ext fun w => (key S w).trans (h ▸ (key T w).symm))

/-- **Over the open unit square of the plane two diagrams are isotopic exactly when they can be
deformed into each other through ribbon diagrams over the square.** -/
theorem ribbonIsotopic_toSurface_iff {A B : Boundary C} {D D' : Diagram A B} :
    RibbonIsotopic D.toSurface D'.toSurface ↔ D.IsDeformableTo D' := by
  constructor
  · intro h
    have key : ∀ S S' : SurfaceDiagram openSquareOpens A.toSurface B.toSurface,
        RibbonIsotopic S S' →
          (Diagram.surfaceEquiv.symm S).IsDeformableTo (Diagram.surfaceEquiv.symm S') := by
      intro S S' h
      induction h with
      | rel S S' h =>
        obtain ⟨D, rfl⟩ := Diagram.surfaceEquiv.surjective S
        obtain ⟨D', rfl⟩ := Diagram.surfaceEquiv.surjective S'
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        rcases h with h | h
        · refine FurtherNotions.RibbonIsotopy.isDeformableTo_of_isIsotopy
            (Diagram.isIsotopy_id_of_forgetParameters_eq (forgetParameters_eq_of_toSurface ?_))
          rw [← Diagram.figure_toSurface, ← Diagram.figure_toSurface]
          exact h.symm
        · exact .rel _ _ (.inr (ribbonIsotopyStep_toSurface_iff.1 h))
      | refl S => exact .refl _
      | symm _ _ _ h => exact h.symm
      | trans _ _ _ _ _ h h' => exact h.trans h'
    exact key _ _ h
  · intro h
    induction h with
    | rel D D' h =>
      refine .rel _ _ (h.imp (fun h => ?_) ribbonIsotopyStep_toSurface_iff.2)
      rw [Diagram.figure_toSurface, Diagram.figure_toSurface, h]
    | refl _ => exact .refl _
    | symm _ _ _ h => exact .symm _ _ h
    | trans _ _ _ _ _ h h' => exact .trans _ _ _ h h'

/-! ### Examples -/

/-- A flat coupon without ribbons, moved in space without being turned, makes an isotopy exactly
when its lower left corner `o t` moves smoothly. -/
theorem isRibbonIsotopy_floatingAt_iff {A B : Boundary C} (hA : A.pts = ∅) (hB : B.pts = ∅)
    (f : 𝟙_ C ⟶ 𝟙_ C) {o : ℝ → ℝ × ℝ × ℝ} (ho : ∀ t : unitInterval, o t ∈ openCube)
    (ho' : ∀ t : unitInterval, ((o t).1, (o t).2.1 + 1 / 2, (o t).2.2 + 1 / 3) ∈ openCube) :
    IsRibbonIsotopy (fun t : unitInterval =>
      (Diagram.floatingAt hA hB (o t) (ho t) (ho' t) f).toSurface) ↔
        ContDiffOn ℝ ∞ o (Icc 0 1) := by
  rw [isRibbonIsotopy_toSurface_iff]
  constructor
  · rintro ⟨F, hF⟩
    have h1 : 0 < F.graph.coupons := by
      have h := congrArg (fun D : Diagram A B => D.graph.coupons) (hF 0)
      exact one_pos.trans_eq h
    have h2 (t : unitInterval) : ∀ c, F.plaque c (t, 0, 0) = o t := by
      have h3 : ∀ c, (Diagram.floatingAt hA hB (o t) (ho t) (ho' t) f).plaque c (0, 0) = o t :=
        fun c => by simp [Diagram.floatingAt, flatPlaque]
      rw [hF t] at h3
      exact h3
    exact ((F.plaque_contDiffOn ⟨0, h1⟩).comp (g := F.plaque ⟨0, h1⟩)
      (f := fun t : ℝ => (t, 0, 0)) (by fun_prop) fun t ht => ⟨ht, mem_univ _⟩).congr
        fun t ht => (h2 ⟨t, ht⟩ _).symm
  · intro h
    have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => o p.1) (Icc 0 1 ×ˢ univ) :=
      h.comp contDiffOn_fst fun p hp => hp.1
    have h2 (t : unitInterval) : (Diagram.floatingAt hA hB (o t) (ho t) (ho' t) f).shape =
        Shape.mk couponGraph ⟨fun r => r.elim0, fun _ => f⟩ (fun r _ => r.elim0)
          (fun r _ => r.elim0) fun _ => flatPlaque (o t) (1 / 2) (1 / 3) :=
      congrArg₂ (fun a b => Shape.mk couponGraph ⟨fun r => r.elim0, fun _ => f⟩ a b fun _ =>
        flatPlaque (o t) (1 / 2) (1 / 3)) (funext fun r => r.elim0) (funext fun r => r.elim0)
    exact ⟨
      { graph := couponGraph
        colouring := ⟨fun r => r.elim0, fun _ => f⟩
        strand := fun r _ => r.elim0
        framing := fun r _ => r.elim0
        plaque := fun _ p => flatPlaque (o p.1) (1 / 2) (1 / 3) p.2
        strand_contDiffOn := fun r => r.elim0
        framing_contDiffOn := fun r => r.elim0
        plaque_contDiffOn := fun _ => h1.fst.prodMk ((h1.snd.fst.add (by fun_prop)).prodMk
          (h1.snd.snd.add (by fun_prop)))
        exists_diagram := fun t ht => ⟨_, h2 ⟨t, ht⟩⟩ },
      fun t => Diagram.Family.eq_diagram _ t.2 (h2 t)⟩

/-- A flat coupon without ribbons can be moved to every other place of the square. -/
theorem ribbonIsotopic_floatingAt {A B : Boundary C} (hA : A.pts = ∅) (hB : B.pts = ∅)
    (f : 𝟙_ C ⟶ 𝟙_ C) {o o' : ℝ × ℝ × ℝ} (h : o ∈ openCube)
    (h1 : (o.1, o.2.1 + 1 / 2, o.2.2 + 1 / 3) ∈ openCube) (h' : o' ∈ openCube)
    (h1' : (o'.1, o'.2.1 + 1 / 2, o'.2.2 + 1 / 3) ∈ openCube) :
    RibbonIsotopic (Diagram.floatingAt hA hB o h h1 f).toSurface
      (Diagram.floatingAt hA hB o' h' h1' f).toSurface := by
  have hc : Convex ℝ openCube := by
    have e : openCube = Ioo 0 1 ×ˢ (Ioo 0 1 ×ˢ Ioo 0 1) := by
      ext p
      simp only [openCube, openSquare, mem_ofPred_eq, mem_prod, and_assoc]
    rw [e]
    exact (convex_Ioo 0 1).prod ((convex_Ioo 0 1).prod (convex_Ioo 0 1))
  have ho (t : unitInterval) : o + (t : ℝ) • (o' - o) ∈ openCube :=
    hc.add_smul_sub_mem h h' t.2
  have ho' (t : unitInterval) : ((o + (t : ℝ) • (o' - o)).1, (o + (t : ℝ) • (o' - o)).2.1 + 1 / 2,
      (o + (t : ℝ) • (o' - o)).2.2 + 1 / 3) ∈ openCube := by
    convert hc.add_smul_sub_mem h1 h1' t.2 using 1
    refine Prod.ext (by simp) (Prod.ext ?_ ?_) <;> simp <;> ring
  refine ribbonIsotopic_of_step ⟨_, (isRibbonIsotopy_floatingAt_iff hA hB f
    (o := fun t => o + t • (o' - o)) ho ho').2 (by fun_prop), ?_, ?_⟩
  · simp
  · simp

/-- A ribbon may slide along the bases of the coupons that it joins: the dumbbell is isotopic to the
dumbbell whose coupons are moved sideways and bent. A deformation of the surrounding space does not
lead from the one to the other, because it keeps the order of contact. -/
theorem ribbonIsotopic_dumbbellSlide {A B : Boundary C} (hA : A.pts = ∅) (hB : B.pts = ∅) (ε : Bool)
    (x : (dumbbellGraph ε).Colouring C) :
    RibbonIsotopic (Diagram.dumbbell hA hB ε x).toSurface
        (Diagram.dumbbellSlide hA hB ε x (1 / 6) (by norm_num)).toSurface ∧
      ¬ Relation.EqvGen (fun F G => ∃ H, F.IsIsotopy H G) (Diagram.dumbbell hA hB ε x)
        (Diagram.dumbbellSlide hA hB ε x (1 / 6) (by norm_num)) :=
  ⟨ribbonIsotopic_toSurface_iff.2 (Diagram.isDeformableTo_dumbbellSlide hA hB ε x),
    Diagram.not_eqvGen_isIsotopy_dumbbellSlide hA hB ε x⟩

/-- An isotopy keeps the framing: an annulus that makes one full turn around its core is not
isotopic to the flat annulus with the same core. -/
theorem not_ribbonIsotopic_turnedAnnulus (X : C) :
    ¬ RibbonIsotopic (Diagram.roundAnnulus X true).toSurface (Diagram.turnedAnnulus X).toSurface :=
  fun h => Diagram.not_isDeformableTo_turnedAnnulus X (ribbonIsotopic_toSurface_iff.1 h)

/-- Isomorphic diagrams over the square are isotopic. -/
theorem ribbonIsotopic_of_isomorphic {A B : Boundary C} {D D' : Diagram A B}
    (h : D.Isomorphic D') : RibbonIsotopic D.toSurface D'.toSurface :=
  ribbonIsotopic_toSurface_iff.2 (FurtherNotions.RibbonIsotopy.isDeformableTo_of_isomorphic h)

/-! ### The skein category -/

/-- Isotopic diagrams over a surface give the same morphism of its skein category. -/
theorem homMk_eq_of_ribbonIsotopic [T2Space M] (k : Type w) [CommRing k] [BraidedCategory C]
    [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : TensorCat.IsRibbon θ) {S S' : SurfaceDiagram U A B} (h : RibbonIsotopic S S') :
    SkeinCat.homMk k θ S = SkeinCat.homMk k θ S' := by
  induction h with
  | rel S S' h =>
    exact h.elim (SkeinCat.homMk_eq_of_forgetParameters_eq k θ) fun h =>
      FurtherNotions.SurfaceDeformation.homMk_eq_of_isDeformationStep k hθ
        (ribbonIsotopyStep_iff_isDeformationStep.1 h)
  | refl _ => rfl
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h h' => exact h.trans h'

end Published5.RibbonIsotopySanity
