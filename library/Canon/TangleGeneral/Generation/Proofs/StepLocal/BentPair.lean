import Canon.TangleGeneral.Generation.Proofs.Pair.BentCurve
import Canon.TangleGeneral.Generation.Proofs.Pair.BirthPiece
import Canon.TangleGeneral.Generation.Proofs.StepLocal.BentHeight
import Canon.TangleGeneral.Generation.Proofs.StepLocal.BirthPieces
import Canon.TangleGeneral.Generation.Proofs.StepLocal.MemberMiddle
import Canon.TangleGeneral.Generation.Proofs.StepLocal.PairUpTo

/-!
# Bent members with a point which is not an extremum are pair members

A member with framed height which does not have only extrema has a birth.  When it is bent with
at most one level point of each sign and injective height at a birth, the birth is its only level
point and its height is a bijection onto the levels between the outer ones.  So it is connected,
and by horizontal length from the birth it is a pair member.

## Main results

* `TangleGeneral.Generation.isPairMember_of_bent_of_not_extrema`,
  `TangleGeneral.Generation.IsBentMember.isPairMember`: the pair member.
-/

open Set Filter Canon.Bordism HigherBord
open TangleGeneral.Continuous
open scoped ContDiff Topology Matrix

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Generation

variable {k : ℕ} {K : Fin (k + 1) → ℕ} {P : Type} [TopologicalSpace P]

/-- A point of a member of a family of curves lies off the intervals in the directions before the
height, as a curve submerses onto the height alone. -/
theorem notMem_lateral {v : P → FamilyMember (k + 1) 1 K} (hv : IsMemberFamily 1 v)
    (h0 : ∀ s, ∀ e ∈ (v s).part 0, e.1 = 0) {s : P} {e : Canon.Bordism.Ambient (k + 1)}
    (he : e ∈ (v s).part 0) (i : Fin k) (j : Fin (K i.castSucc + 1)) :
    e.2 i.castSucc ∉ Icc ((v s).lo i.castSucc j) ((v s).hi i.castSucc j) := fun hi ↦ by
  let ι := ContinuousLinearMap.inr ℝ (ℕ → ℝ) (Fin (k + 1) → ℝ)
  set T := Submodule.span ℝ (tangentConeAt ℝ {y | (y, s) ∈ memberTimes v} e.2) with hT
  have hpart : (v s).part 0 = ι '' {y | (y, s) ∈ memberTimes v} := by
    ext z
    refine ⟨fun hz ↦ ?_, fun ⟨y, hy, hyz⟩ ↦ hyz ▸ hy⟩
    have hz' : z = ((0 : ℕ → ℝ), z.2) := Prod.ext (h0 s z hz) rfl
    exact ⟨z.2, show ((0 : ℕ → ℝ), z.2) ∈ (v s).part 0 from hz' ▸ hz, hz'.symm⟩
  have he' : e = ι e.2 := Prod.ext (h0 s e he) rfl
  have hfin : Module.finrank ℝ T = 1 :=
    (isFibrewiseSubmanifold_memberTimes hv h0).finrank_span_tangentConeAt
      (p := (e.2, s)) (show ((0 : ℕ → ℝ), e.2) ∈ (v s).part 0 from he' ▸ he)
  obtain ⟨F, rfl⟩ := hv
  obtain ⟨N, hN⟩ := F.isFamily 0
  have hsur : SurjectsOntoTimesFrom (Submodule.span ℝ
      (tangentConeAt ℝ ((F.member s).part 0) e)) i.castSucc :=
    hN.submersive (e, s) he i.castSucc j hi
  have hspan : Submodule.span ℝ (tangentConeAt ℝ ((F.member s).part 0) e) =
      T.map ι.toLinearMap := by
    rw [hT]
    conv_lhs => rw [hpart, he']
    rw [tangentConeAt_image ι (ContinuousLinearMap.snd ℝ _ _) fun _ ↦ rfl, Submodule.map_span]
    rfl
  rw [hspan] at hsur
  obtain ⟨_, ⟨a, ha, rfl⟩, ha'⟩ := hsur (Pi.single i.castSucc 1)
  obtain ⟨_, ⟨b, hb, rfl⟩, hb'⟩ := hsur (Pi.single (Fin.last k) 1)
  have hne : i.castSucc ≠ Fin.last k := (Fin.castSucc_lt_last i).ne
  have ha1 : a i.castSucc = 1 := (ha' _ le_rfl).trans (Pi.single_eq_same _ _)
  have ha0 : a (Fin.last k) = 0 := (ha' _ (Fin.le_last _)).trans (Pi.single_eq_of_ne hne.symm _)
  have hb1 : b (Fin.last k) = 1 := (hb' _ (Fin.le_last _)).trans (Pi.single_eq_same _ _)
  obtain ⟨r, hr⟩ := (finrank_eq_one_iff_of_nonzero' (⟨a, ha⟩ : T) fun h ↦ one_ne_zero
    (ha1.symm.trans (congrFun (congrArg Subtype.val h) i.castSucc))).1 hfin ⟨b, hb⟩
  have : r * a (Fin.last k) = b (Fin.last k) := congrFun (congrArg Subtype.val hr) (Fin.last k)
  rw [ha0, mul_zero, hb1] at this
  exact zero_ne_one this

/-- Between two levels inside the outer ones the points of a member form a compact set. -/
theorem isCompact_memberSlice_levels {v : P → FamilyMember (k + 1) 1 K} (hv : IsMemberFamily 1 v)
    (h0 : ∀ s, ∀ e ∈ (v s).part 0, e.1 = 0) (s : P) {p q : ℝ}
    (hp : (v s).lo (Fin.last k) 0 < p) (hq : q < (v s).hi (Fin.last k) (Fin.last _)) :
    IsCompact (memberSlice (v s) ∩ {y | y (Fin.last k) ∈ Icc p q}) := by
  let l : Fin (k + 1) → ℝ := Fin.lastCases p fun i ↦ (v s).hi i.castSucc 0
  let u : Fin (k + 1) → ℝ := Fin.lastCases q fun i ↦ (v s).lo i.castSucc (Fin.last _)
  have hin : ∀ e ∈ (v s).part 0, timeHeight e ∈ Icc p q → ∀ i, e.2 i ∈ Icc (l i) (u i) :=
    fun e he hh i ↦ by
      induction i using Fin.lastCases with
      | last => simpa [l, u] using hh
      | cast i =>
        have hb := mem_box_member hv he i.castSucc
        simp only [l, u, Fin.lastCases_castSucc, mem_Icc]
        exact ⟨(not_le.1 fun h ↦ notMem_lateral hv h0 he i 0 ⟨hb.1.le, h⟩).le,
          (not_le.1 fun h ↦ notMem_lateral hv h0 he i _ ⟨h, hb.2.le⟩).le⟩
  have hbox : ∀ i, (v s).lo i 0 < l i ∧ u i < (v s).hi i (Fin.last _) := fun i ↦ by
    induction i using Fin.lastCases with
    | last => simpa [l, u] using ⟨hp, hq⟩
    | cast i =>
      simp only [l, u, Fin.lastCases_castSucc]
      exact ⟨(lo_lt_hi_member hv s _ 0).1, (lo_lt_hi_member hv s _ _).1⟩
  obtain ⟨F, rfl⟩ := hv
  obtain ⟨N, hN⟩ := F.isFamily 0
  have h := ((hN.pull (.const Unit s)).proper
    ((isCompact_univ_pi fun i ↦ isCompact_Icc (a := l i) (b := u i)).prod isCompact_univ)
    fun w hw i ↦ ⟨(hbox i).1.trans_le (hw.1 i trivial).1,
      (hw.1 i trivial).2.trans_lt (hbox i).2⟩).image
    (continuous_snd.comp continuous_fst :
      Continuous fun z : Canon.Bordism.Ambient (k + 1) × Unit ↦ z.1.2)
  convert h using 1
  ext y
  refine ⟨fun hy ↦ ⟨((0, y), ()), ⟨hy.1, fun i _ ↦ hin _ hy.1 hy.2 i, trivial⟩, rfl⟩, ?_⟩
  rintro ⟨⟨e, _⟩, ⟨he, hC, -⟩, rfl⟩
  refine ⟨show ((0 : ℕ → ℝ), e.2) ∈ (F.member s).part 0 from
    (Prod.ext (h0 s e he) rfl : e = (0, e.2)) ▸ he, ?_⟩
  have := hC (Fin.last k) trivial
  simpa [l, u, paramTime] using this

variable {X : Type} [TopologicalSpace X] {π : C(X, Plane k 1)}

/-- Near a point of a set the height takes all nearby values on it, when it is injective on the
set and some parameter runs through the point horizontally. -/
theorem image_height_mem_nhds {A : Set (Fin (k + 1) → ℝ)}
    (hinj : InjOn (fun y : Fin (k + 1) → ℝ ↦ y (Fin.last k)) A) {c : ℝ → Fin (k + 1) → ℝ}
    (hc : ContDiffAt ℝ ∞ c 0) (hA : ∀ᶠ t in 𝓝 0, c t ∈ A) {i : Fin k}
    (hi : deriv c 0 i.castSucc ≠ 0) :
    (fun y : Fin (k + 1) → ℝ ↦ y (Fin.last k)) '' A ∈ 𝓝 (c 0 (Fin.last k)) := by
  have hd : ContDiffAt ℝ ∞ (deriv c) 0 := hc.derivWithin (m := ∞) le_rfl
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 <|
    hA.and (((hc.of_le (m := 1) (mod_cast le_top)).eventually (by simp)).and
      (((continuous_apply i.castSucc).continuousAt.comp hd.continuousAt).eventually_ne hi))
  set r := δ / 2 with hr'
  have hr : 0 < r := half_pos hδ
  have hI : ∀ t ∈ Icc (-r) r, c t ∈ A ∧ ContDiffAt ℝ 1 c t ∧ deriv c t i.castSucc ≠ 0 :=
    fun t ht ↦ hball (by
      rw [dist_zero_right, Real.norm_eq_abs]
      exact (abs_le.2 ht).trans_lt (half_lt_self hδ))
  have hcd : ∀ t ∈ Icc (-r) r, HasDerivAt (fun u ↦ c u i.castSucc) (deriv c t i.castSucc) t :=
    fun t ht ↦ hasDerivAt_pi.1 ((hI t ht).2.1.differentiableAt (by simp)).hasDerivAt _
  have hne' : ∀ a ∈ Icc (-r) r, ∀ b ∈ Icc (-r) r, a < b → c a ≠ c b := fun a ha b hb hab he ↦ by
    have hsub : Icc a b ⊆ Icc (-r) r := Icc_subset_Icc ha.1 hb.2
    obtain ⟨t, ht, h⟩ := exists_hasDerivAt_eq_zero (f := fun u ↦ c u i.castSucc) hab
      (fun t ht ↦ (hcd t (hsub ht)).continuousAt.continuousWithinAt) (congrFun he _)
      fun t ht ↦ hcd t (hsub (Ioo_subset_Icc_self ht))
    exact (hI t (hsub (Ioo_subset_Icc_self ht))).2.2 h
  have hinjc : InjOn (fun t ↦ c t (Fin.last k)) (Icc (-r) r) := fun a ha b hb e ↦ by
    have he : c a = c b := hinj (hI a ha).1 (hI b hb).1 e
    by_contra hne
    rcases Ne.lt_or_gt hne with h | h
    exacts [hne' a ha b hb h he, hne' b hb a ha h he.symm]
  have hcont : ContinuousOn (fun t ↦ c t (Fin.last k)) (Icc (-r) r) := fun t ht ↦
    ((continuous_apply _).continuousAt.comp (hI t ht).2.1.continuousAt).continuousWithinAt
  have hsub : (fun t ↦ c t (Fin.last k)) '' Icc (-r) r ⊆
      (fun y : Fin (k + 1) → ℝ ↦ y (Fin.last k)) '' A := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨c t, (hI t ht).1, rfl⟩
  have hl : -r ∈ Icc (-r) r := left_mem_Icc.2 (by linarith)
  have hu : r ∈ Icc (-r) r := right_mem_Icc.2 (by linarith)
  have h0 : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr.le⟩
  rcases hcont.strictMonoOn_of_injOn_Icc' (by linarith) hinjc with hm | hm
  · exact mem_of_superset (Icc_mem_nhds (hm hl h0 (by linarith)) (hm h0 hu hr))
      ((intermediate_value_Icc (by linarith) hcont).trans hsub)
  · exact mem_of_superset (Icc_mem_nhds (hm h0 hu hr) (hm hl h0 (by linarith)))
      ((intermediate_value_Icc' (by linarith) hcont).trans hsub)

/-- A set on which the height is injective, with compact parts between the levels of an open
interval and all nearby values near each value, is connected. -/
theorem image_height_eq_and_isPreconnected {A : Set (Fin (k + 1) → ℝ)} {bot top : ℝ}
    (hne : A.Nonempty) (hbox : ∀ y ∈ A, y (Fin.last k) ∈ Ioo bot top)
    (hinj : InjOn (fun y : Fin (k + 1) → ℝ ↦ y (Fin.last k)) A)
    (hcomp : ∀ p q, bot < p → q < top → IsCompact (A ∩ {y | y (Fin.last k) ∈ Icc p q}))
    (hnhds : ∀ y ∈ A, (fun y : Fin (k + 1) → ℝ ↦ y (Fin.last k)) '' A ∈ 𝓝 (y (Fin.last k))) :
    (fun y : Fin (k + 1) → ℝ ↦ y (Fin.last k)) '' A = Ioo bot top ∧ IsPreconnected A := by
  set h : (Fin (k + 1) → ℝ) → ℝ := fun y ↦ y (Fin.last k)
  have honto : h '' A = Ioo bot top := by
    refine Subset.antisymm (image_subset_iff.2 hbox) ?_
    refine isPreconnected_Ioo.subset_of_closure_inter_subset
      (isOpen_iff_mem_nhds.2 <| by rintro _ ⟨y, hy, rfl⟩; exact hnhds y hy) ?_ ?_
    · obtain ⟨y, hy⟩ := hne
      exact ⟨h y, hbox y hy, mem_image_of_mem h hy⟩
    rintro x ⟨hx, hxI⟩
    obtain ⟨p, hp, hp'⟩ := exists_between hxI.1
    obtain ⟨q, hq', hq⟩ := exists_between hxI.2
    have hcl := ((hcomp p q hp hq).image (continuous_apply (Fin.last k))).isClosed
    obtain ⟨y, hy, rfl⟩ := hcl.closure_subset <| mem_closure_iff_nhds.2 fun U hU ↦ by
      obtain ⟨_, ⟨hxU, hxJ⟩, y, hy, rfl⟩ :=
        mem_closure_iff_nhds.1 hx _ (inter_mem hU (Icc_mem_nhds hp' hq'))
      exact ⟨_, hxU, y, ⟨hy, hxJ⟩, rfl⟩
    exact ⟨y, hy.1, rfl⟩
  refine ⟨honto, ?_⟩
  have hg : ∀ r ∈ Ioo bot top,
      Function.invFunOn h A r ∈ A ∧ h (Function.invFunOn h A r) = r := fun r hr ↦
    ⟨Function.invFunOn_mem (honto.symm.subset hr), Function.invFunOn_eq (honto.symm.subset hr)⟩
  have himg : Function.invFunOn h A '' Ioo bot top = A := by
    refine Subset.antisymm (image_subset_iff.2 fun r hr ↦ (hg r hr).1) fun y hy ↦
      ⟨h y, hbox y hy, hinj (hg _ (hbox y hy)).1 hy (hg _ (hbox y hy)).2⟩
  rw [← himg]
  refine isPreconnected_Ioo.image _ fun r hr ↦ ContinuousAt.continuousWithinAt ?_
  obtain ⟨p, hp, hp'⟩ := exists_between hr.1
  obtain ⟨q, hq', hq⟩ := exists_between hr.2
  have hJ : Icc p q ⊆ Ioo bot top := fun x hx ↦ ⟨hp.trans_le hx.1, hx.2.trans_lt hq⟩
  refine ((continuousOn_iff_isClosed.2 fun C hC ↦ ?_).continuousAt (Icc_mem_nhds hp' hq') :
    ContinuousAt (Function.invFunOn h A) r)
  refine ⟨h '' (A ∩ {y | h y ∈ Icc p q} ∩ C),
    (((hcomp p q hp hq).inter_right hC).image (continuous_apply _)).isClosed, ?_⟩
  ext x
  refine ⟨fun ⟨hxC, hx⟩ ↦
    ⟨⟨_, ⟨⟨(hg x (hJ hx)).1, by rw [mem_ofPred_eq, (hg x (hJ hx)).2]; exact hx⟩, hxC⟩,
      (hg x (hJ hx)).2⟩, hx⟩, ?_⟩
  rintro ⟨⟨y, ⟨⟨hy, -⟩, hyC⟩, rfl⟩, hx⟩
  exact ⟨by rw [mem_preimage, hinj (hg _ (hJ hx)).1 hy (hg _ (hJ hx)).2]; exact hyC, hx⟩

omit [TopologicalSpace X] in
/-- Where the velocity of one parameter has vanishing height the point is level for sign `0`. -/
theorem isLevelAt_zero {S : Set ((Fin (k + 1) → ℝ) × P)} (hS : IsFibrewiseSubmanifold 1 S) {s : P}
    {c : ℝ → Fin (k + 1) → ℝ} (hc : ContDiffAt ℝ ∞ c 0) (hd : deriv c 0 ≠ 0)
    (hA : ∀ᶠ t in 𝓝 0, c t ∈ fibreSet S s) (h : deriv c 0 (Fin.last k) = 0) :
    IsLevelAt 0 (fibreSet S s) (c 0) := fun p hp hp0 hpd hpA ↦ by
  obtain ⟨r, hr⟩ := exists_deriv_eq_smul hS hc hd hA hp hpd hpA hp0
  exact ⟨by simp [pathSlope, vectorSlope, hr, h], by rw [zero_mul]⟩

/-- Away from a degenerate inflection a connected bent member rises along the covector. -/
theorem isRisingAt_of_birth {S : Set ((Fin (k + 1) → ℝ) × P)} (hS : IsFibrewiseSubmanifold 1 S)
    {s : P} {w : (Fin (k + 1) → ℝ) → Fin (k + 1) → ℝ} {ξ : Fin k → ℝ}
    (hA : IsPreconnected (fibreSet S s))
    (hb : ∀ y ∈ fibreSet S s, IsBentAt (fibreSet S s) y (w y) ξ) {y₀ : Fin (k + 1) → ℝ}
    (hy₀ : y₀ ∈ fibreSet S s) (hinf : IsInflectionAt (fibreSet S s) y₀)
    (hlev : IsLevelAt 0 (fibreSet S s) y₀) {y : Fin (k + 1) → ℝ} (hy : y ∈ fibreSet S s)
    (hne : y ≠ y₀) : IsRisingAt (fibreSet S s) y (w y) := by
  obtain ⟨D, γ, hD, hDc, h0D, hγ0, hγ, himg, -, -, hvel⟩ :=
    exists_forwardCurve (ξ := ξ) hS (s := s) hA hy₀ fun p hp hd hA' hz ↦ by
      have := (hb (p 0) hA'.self_of_nhds p hp rfl hd hA').1
      rw [hz, mul_zero] at this
      exact lt_irrefl _ this
  have hmem : ∀ x ∈ D, γ x ∈ fibreSet S s := fun x hx ↦
    (himg.subset (mem_image_of_mem γ hx) : γ x ∈ fibreSet S s)
  obtain ⟨u, hu, rfl⟩ : y ∈ γ '' D := himg.symm.subset hy
  have hpar : ∀ x ∈ D, ContDiffAt ℝ ∞ (fun t ↦ γ (x + t)) 0 ∧
      deriv (fun t ↦ γ (x + t)) 0 = deriv γ x ∧ deriv γ x ≠ 0 ∧
      ∀ᶠ t in 𝓝 0, γ (x + t) ∈ fibreSet S s := fun x hx ↦
    ⟨ContDiffAt.comp (g := γ) (0 : ℝ) (by simpa using hγ.contDiffAt (hD.mem_nhds hx))
      (contDiffAt_const.add contDiffAt_id), by rw [deriv_comp_const_add γ, add_zero],
      fun h' ↦ by simpa [h', horizontalCoords, dotProduct] using (hvel x hx).1,
      ((continuous_const.add continuous_id).continuousAt.eventually
        (hD.mem_nhds (show x + id 0 ∈ D by simpa using hx))).mono fun t ht ↦ hmem _ ht⟩
  have hw : ∀ x ∈ D, 0 < w (γ x) ⬝ᵥ deriv γ x := fun x hx ↦ by
    obtain ⟨hq, hqd, hq0, hqA⟩ := hpar x hx
    have h := (hb _ (hmem x hx) _ hq (by rw [add_zero]) (by rwa [hqd]) hqA).1
    rw [hqd] at h
    exact pos_of_mul_pos_left h (hvel x hx).2.le
  obtain ⟨hp, hpd, hd0, hpA⟩ := hpar u hu
  refine ⟨_, hp, by rw [add_zero], by rwa [hpd], hpA, ?_⟩
  rw [hpd]
  refine mul_pos (hw u hu) ?_
  set f : ℝ → ℝ := fun t ↦ γ t (Fin.last k)
  have hcoord : ∀ x ∈ D, deriv f x = deriv γ x (Fin.last k) := fun x hx ↦
    (hasDerivAt_pi.1 ((hγ.contDiffAt (hD.mem_nhds hx)).differentiableAt
      (by simp)).hasDerivAt _).deriv
  have hsl : ∀ x ∈ D, pathSlope (fun t ↦ γ (x + t)) =ᶠ[𝓝 0] fun t ↦ deriv f (x + t) :=
    fun x hx ↦ by
      filter_upwards [(continuous_const.add continuous_id).continuousAt.eventually
        (hD.mem_nhds (show x + id 0 ∈ D by simpa using hx))] with t (ht : x + t ∈ D)
      rw [pathSlope, deriv_comp_const_add γ, vectorSlope, (hvel _ ht).1, Real.sqrt_one, div_one,
        hcoord _ ht]
  have hup : ∀ x ∈ D, deriv (deriv f) x = 0 → 0 < deriv (deriv (deriv f)) x := fun x hx hx0 ↦ by
    obtain ⟨hq, hqd, hq0, hqA⟩ := hpar x hx
    have h := (hb _ (hmem x hx) _ hq (by rw [add_zero]) (by rwa [hqd]) hqA).2 (by
      rw [(hsl x hx).deriv_eq, deriv_comp_const_add (deriv f), add_zero]; exact hx0)
    rw [hqd, (hsl x hx).deriv.deriv_eq, show deriv (fun t ↦ deriv f (x + t)) =
      fun t ↦ deriv (deriv f) (x + t) from funext fun t ↦ deriv_comp_const_add (deriv f) x t,
      deriv_comp_const_add (deriv (deriv f)), add_zero] at h
    exact pos_of_mul_pos_right h (hw x hx).le
  obtain ⟨hq, hqd, hq0, hqA⟩ := hpar 0 h0D
  have hf₁ : deriv f 0 = 0 := by
    have := (hlev _ hq (by rw [add_zero, hγ0]) (by rwa [hqd]) hqA).1
    rw [(hsl 0 h0D).self_of_nhds] at this
    simpa using this
  have hf₂ : deriv (deriv f) 0 = 0 := by
    have := hinf _ hq (by rw [add_zero, hγ0]) (by rwa [hqd]) hqA
    rwa [(hsl 0 h0D).deriv_eq, deriv_comp_const_add (deriv f), add_zero] at this
  rw [← hcoord u hu]
  exact deriv_pos_of_inflection hD hDc h0D ((contDiff_apply ℝ ℝ (Fin.last k)).comp_contDiffOn hγ)
    hup hf₁ hf₂ hu fun h' ↦ hne (by rw [h', hγ0])

/-- A member with framed height which does not have only extrema has a birth: a degenerate
inflection, level for every sign. -/
theorem exists_birth {v : P → TangMember (markProj π (Fin (k + 1) → ℝ)) K}
    (hv : IsMarkedFamily (framedCondition k) v) {s : P} {ξ : Fin k → ℝ}
    (hb : ∀ y ∈ memberSlice (v s).base,
      IsBentAt (memberSlice (v s).base) y ((markValue (v s) (0, y)).getD 0) ξ)
    (hne : ¬ IsMarkedAt (extremaCondition k) (v s)) :
    ∃ y₀ ∈ memberSlice (v s).base, IsHorizontalIn (v s).base ((0 : ℕ → ℝ), y₀) ∧
      IsInflectionAt (memberSlice (v s).base) y₀ ∧
      ∀ ε, IsLevelAt ε (memberSlice (v s).base) y₀ := by
  have hM : IsMemberFamily 1 fun q ↦ (v q).base :=
    (markedCutModel (framedCondition k) π).isMemberFamily (isFamily_markedCutModel_iff.2 hv)
  have h0 : ∀ q, ∀ y ∈ (v q).base.part 0, y.1 = 0 :=
    fun q y hy ↦ hv.isTangFamily.fst_eq_zero q y (mem_iUnion.2 ⟨0, hy⟩)
  obtain ⟨⟨e₁, y₀⟩, z, hz, hbad⟩ : ∃ e z, (v s).label e = some z ∧
      ¬ (extremaCondition k).Good (v s).base.union e z.1.1.2 := by
    simpa [IsMarkedAt] using hne
  have he : (e₁, y₀) ∈ (v s).base.part 0 :=
    union_eq_part_zero (v s).base ▸ hv.isTangFamily.mem_union hz
  obtain rfl : e₁ = 0 := h0 s _ he
  obtain ⟨c, hc, hc0, hcd, hcA, h1, h2⟩ : ∃ c : ℝ → Fin (k + 1) → ℝ, ContDiffAt ℝ ∞ c 0 ∧
      c 0 = y₀ ∧ deriv c 0 ≠ 0 ∧ (∀ᶠ t in 𝓝 0, c t ∈ memberSlice (v s).base) ∧
      heightDeriv c 1 = 0 ∧ heightDeriv c 2 = 0 := by
    by_contra hnb
    push Not at hnb
    exact hbad ((eventually_good_extrema hv he hnb).self_of_nhds z hz)
  obtain ⟨G, hG, hG0, hGd, hGA, hG1, hG2, hfac⟩ := exists_birthParameter
    (isFibrewiseSubmanifold_memberTimes (v := fun q ↦ (v q).base) hM h0) (p := (y₀, s)) he hc hc0
    hcd hcA h1 h2
  have hhG : horizontalCoords (deriv G 0) ≠ 0 := fun h ↦ by
    have := (hb y₀ he G hG hG0 hGd hGA).1
    rw [h, dotProduct_zero, mul_zero] at this
    exact lt_irrefl _ this
  have hdat : ∀ p : ℝ → Fin (k + 1) → ℝ, ContDiffAt ℝ ∞ p 0 → p 0 = y₀ → deriv p 0 ≠ 0 →
      (∀ᶠ t in 𝓝 0, p t ∈ memberSlice (v s).base) →
      pathSlope p 0 = 0 ∧ deriv (pathSlope p) 0 = 0 := fun p hp hp0 hpd hpA ↦ by
    obtain ⟨α, hα, hα0, hα1, hp'⟩ := hfac p hp hp0 hpd hpA
    obtain ⟨-, e₂, e₃, -⟩ := pathSlope_data_of_comp hG hhG hα hα0 hα1 hp'
    refine ⟨?_, by rw [e₃, (pathSlope_data_of_birth hG hhG hG1 hG2).1, mul_zero]⟩
    rw [heightDeriv, iteratedDeriv_one,
      (hasDerivAt_pi.1 (hG.differentiableAt (by simp)).hasDerivAt (Fin.last k)).deriv] at hG1
    rw [e₂, pathSlope, vectorSlope, hG1, zero_div, mul_zero]
  exact ⟨y₀, he, (isHorizontalIn_iff hM h0 he hc hc0 hcd hcA).2 h1,
    fun p hp hp0 hpd hpA ↦ (hdat p hp hp0 hpd hpA).2,
    fun ε p hp hp0 hpd hpA ↦
      ⟨(hdat p hp hp0 hpd hpA).1, by rw [(hdat p hp hp0 hpd hpA).2, mul_zero]⟩⟩

/-- **A bent member with a point which is not an extremum is a pair member**, when there are at
most one level point of each sign and, with a birth, no two points at one height. -/
theorem isPairMember_of_bent_of_not_extrema {v : P → TangMember (markProj π (Fin (k + 1) → ℝ)) K}
    (hv : IsMarkedFamily (framedCondition k) v) {s : P} {ξ : Fin k → ℝ}
    (hbent : ∀ y ∈ memberSlice (v s).base, ∃ z, (v s).label (0, y) = some z ∧
      IsBentAt (memberSlice (v s).base) y z.1.1.2 ξ)
    (hlev : ∀ ε : ℝ, ε ≠ 0 →
      {y ∈ memberSlice (v s).base | IsLevelAt ε (memberSlice (v s).base) y}.Subsingleton)
    (hinj : ∀ y ∈ memberSlice (v s).base, IsInflectionAt (memberSlice (v s).base) y →
      IsLevelAt 1 (memberSlice (v s).base) y →
        InjOn (fun z : Fin (k + 1) → ℝ ↦ z (Fin.last k)) (memberSlice (v s).base))
    (hne : ¬ IsMarkedAt (extremaCondition k) (v s)) :
    IsPairValued (v s).base (markValue (v s)) := by
  set A := memberSlice (v s).base
  have hM : IsMemberFamily 1 fun q ↦ (v q).base :=
    (markedCutModel (framedCondition k) π).isMemberFamily (isFamily_markedCutModel_iff.2 hv)
  have h0 : ∀ q, ∀ y ∈ (v q).base.part 0, y.1 = 0 :=
    fun q y hy ↦ hv.isTangFamily.fst_eq_zero q y (mem_iUnion.2 ⟨0, hy⟩)
  have hS := isFibrewiseSubmanifold_memberTimes (v := fun q ↦ (v q).base) hM h0
  set w := fun y ↦ (markValue (v s) ((0 : ℕ → ℝ), y)).getD 0 with hw
  have hb : ∀ y ∈ A, IsBentAt A y (w y) ξ := fun y hy ↦ by
    obtain ⟨z, hz, h⟩ := hbent y hy
    rwa [show w y = z.1.1.2 by simp [hw, markValue, hz]]
  have hbox : ∀ y ∈ A, y (Fin.last k) ∈ Ioo ((v s).base.lo (Fin.last k) 0)
      ((v s).base.hi (Fin.last k) (Fin.last _)) := fun y hy ↦ mem_box_member hM hy _
  obtain ⟨y₀, hy₀, hhor, hinf, hlev₀⟩ := exists_birth hv hb hne
  have hinjA := hinj y₀ hy₀ hinf (hlev₀ 1)
  -- the height is a bijection onto the levels, so the member is connected
  obtain ⟨honto, hconn⟩ := image_height_eq_and_isPreconnected ⟨y₀, hy₀⟩ hbox hinjA
    (fun p q hp hq ↦ isCompact_memberSlice_levels hM h0 s hp hq) fun y hy ↦ by
      obtain ⟨p, -, hp, hp0, hpd, hpA, -, -, -⟩ :=
        exists_smoothMemberCurve hM h0 (e := ((0 : ℕ → ℝ), y)) hy
      obtain ⟨i, hi⟩ : ∃ i : Fin k, deriv p 0 i.castSucc ≠ 0 := by
        by_contra! h
        have := (hb y hy p hp hp0 hpd (hpA.mono fun t ht ↦ ht.1)).1
        rw [show horizontalCoords (deriv p 0) = 0 from funext h, dotProduct_zero, mul_zero] at this
        exact lt_irrefl _ this
      rw [← show p 0 = y from hp0]
      exact image_height_mem_nhds hinjA hp (hpA.mono fun t ht ↦ ht.1) hi
  -- no other point is level
  have honly : ∀ y ∈ A, ∀ p : ℝ → Fin (k + 1) → ℝ, ContDiffAt ℝ ∞ p 0 → p 0 = y →
      deriv p 0 ≠ 0 → (∀ᶠ t in 𝓝 0, p t ∈ A) → deriv p 0 (Fin.last k) = 0 → y = y₀ :=
    fun y hy p hp hp0 hpd hpA hl ↦ by
      have h := isLevelAt_zero (s := s) hS hp hpd hpA hl
      rw [hp0] at h
      rcases isLevelAt_one_or_neg_one hS hy (hb y hy) h with h₁ | h₁
      · exact hlev 1 one_ne_zero ⟨hy, h₁⟩ ⟨hy₀, hlev₀ 1⟩
      · exact hlev (-1) (by norm_num) ⟨hy, h₁⟩ ⟨hy₀, hlev₀ (-1)⟩
  have hlt : ∀ i j, (v s).base.lo i j < (v s).base.hi i j := fun i j ↦ (lo_lt_hi_member hM s i j).1
  have hgap : ∀ i, ∃ c : Fin (K i),
      y₀ i ∈ Ioo ((v s).base.hi i c.castSucc) ((v s).base.lo i c.succ) := fun i ↦
    exists_gap (mem_box_member hM (e := ((0 : ℕ → ℝ), y₀)) hy₀ i)
      fun j ↦ hhor.notMem_interval hM i j
  choose cell hcell using hgap
  have h₁ := hbox y₀ hy₀
  have h₂ := hcell (Fin.last k)
  obtain ⟨yl, hyl, hl⟩ := honto.symm.subset
    (show (v s).base.hi (Fin.last k) (cell _).castSucc ∈ Ioo _ _ from
      ⟨(lo_lt_hi_member hM s _ _).2.1.trans_lt (hlt _ _), h₂.1.trans h₁.2⟩)
  obtain ⟨yh, hyh, hh⟩ := honto.symm.subset
    (show (v s).base.lo (Fin.last k) (cell _).succ ∈ Ioo _ _ from
      ⟨h₁.1.trans h₂.2, (hlt _ _).trans_le (lo_lt_hi_member hM s _ _).2.2⟩)
  have hrise : ∀ y ∈ A, y ≠ y₀ → IsRisingAt A y (w y) := fun y hy hne' ↦
    isRisingAt_of_birth hS (s := s) hconn hb hy₀ hinf (hlev₀ 0) hy hne'
  exact isPairMember_of_bent hS (s := s) hconn hb hlt hbox
    (fun p q hp hq ↦ isCompact_memberSlice_levels hM h0 s hp hq)
    (fun y hy i j ↦ notMem_lateral hM h0 (e := ((0 : ℕ → ℝ), y)) hy i j) hy₀ hinf cell hcell
    (fun y hy p hp hp0 hpd hpA hl' ↦ by
      rw [honly y hy p hp hp0 hpd hpA hl']
      exact h₂)
    ⟨yl, hyl, hl.le, hrise yl hyl fun h' ↦ h₂.1.ne' (h' ▸ hl)⟩
    ⟨yh, hyh, hh.ge, hrise yh hyh fun h' ↦ h₂.2.ne (h' ▸ hh)⟩

/-- **A bent member which does not have only extrema is a pair member.** -/
theorem IsBentMember.isPairMember {v : P → TangMember (markProj π (Fin (k + 1) → ℝ)) K}
    (hv : IsMarkedFamily (framedCondition k) v) {s : P} (h : IsBentMember (v s))
    (hne : ¬ IsMarkedAt (extremaCondition k) (v s)) :
    IsPairValued (v s).base (markValue (v s)) :=
  let ⟨_, hbent, _, hlev, hinj⟩ := h
  isPairMember_of_bent_of_not_extrema hv hbent hlev hinj hne

end TangleGeneral.Generation
