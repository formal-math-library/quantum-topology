import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.PieceFamily

/-!
# Joining two mated pieces

Two different pieces with mated ends are replaced by one: the first is followed up to the junction
and the second afterwards, its parameter being changed near the junction by the change of
parameter of the mating and blended into an affine one near the far end. Both are independent of
the time when the pieces move.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

namespace PieceFamily

open PieceData (endPlace endParam_mem_Icc)

variable {ι : Type} {P : PieceFamily S ι}

/-- The change of parameter of a mated pair of ends, both turned so that the first piece runs to
the junction and the second away from it. -/
lemma IsSystem.exists_oriented_germ (hP : P.IsSystem) {k l : ι} {b b' : Bool}
    (h : P.mate (k, b) = some (l, b')) :
    ∃ v : ℝ → ℝ, (∀ᶠ x in 𝓝 1, ContDiffAt ℝ ∞ v x) ∧ v 1 = 0 ∧ 0 < deriv v 1 ∧
      ∀ s₀, ∀ᶠ z in 𝓝 (s₀, 1),
        P.path z.1 l (orient (!b') (v z.2)) = P.path z.1 k (orient b z.2) := by
  obtain ⟨u, hu, hue, hud, hev⟩ := hP.exists_germ _ _ h
  have ho : Tendsto (orient b) (𝓝 1) (𝓝 (endParam b)) := by
    rw [← orient_one]; exact (contDiff_orient b).continuous.tendsto 1
  refine ⟨orient (!b') ∘ u ∘ orient b, (ho.eventually hu).mono fun x hx =>
    (contDiff_orient (!b')).contDiffAt.comp x (hx.comp x (contDiff_orient b).contDiffAt), ?_,
        ?_, ?_⟩
  · simp only [Function.comp_apply, orient_one, hue]
    rw [show endParam b' = endParam (!!b') by simp, ← orient_zero (!b'), orient_orient]
  · have h1 : HasDerivAt (orient (!b') ∘ u ∘ orient b)
        (signOf (!b') * (deriv u (endParam b) * signOf b)) 1 := by
      refine (hasDerivAt_orient _ _).comp 1 (HasDerivAt.comp 1 ?_ (hasDerivAt_orient b 1))
      rw [orient_one]
      exact (hu.self_of_nhds.differentiableAt (by simp)).hasDerivAt
    rw [h1.deriv, signOf_not]
    linear_combination hud
  · intro s₀
    have ho' : Tendsto (fun z : ℝ × ℝ => (z.1, orient b z.2)) (𝓝 (s₀, 1))
        (𝓝 (s₀, endParam b)) :=
      (continuous_fst.prodMk ((contDiff_orient b).continuous.comp continuous_snd)).tendsto' _ _
        (by rw [Function.comp_apply, orient_one])
    filter_upwards [ho'.eventually (hev s₀)] with z hz
    simpa [orient_orient] using hz

/-- The far end of a piece joined at its end `b`. -/
def farEnd (k l : ι) (b b' : Bool) (c : Bool) : ι × Bool := bif c then (l, !b') else (k, !b)

open Classical in
/-- Two different pieces with mated ends can be joined to one. -/
theorem IsSystem.exists_merge (hP : P.IsSystem) {k l : ι} {b b' : Bool}
    (h : P.mate (k, b) = some (l, b')) (hkl : k ≠ l) :
    ∃ Q : PieceFamily S {j // j ≠ l}, Q.IsSystem ∧ ∀ s,
      (Q.stage s).image = (P.stage s).image ∧
        (Q.stage s).doublePoints = (P.stage s).doublePoints := by
  obtain ⟨v, hv, hv1, hvd, hev⟩ := hP.exists_oriented_germ h
  have hshift : Tendsto (fun τ : ℝ => 1 + τ) (𝓝 0) (𝓝 1) := by
    simpa using (continuous_const_add (1 : ℝ)).tendsto 0
  obtain ⟨T, hT, w, hw, hw0, hwT⟩ := exists_increasing_blend
    (g := fun τ => v (1 + τ)) (f := fun τ => 1 + τ)
    ((hshift.eventually hv).mono fun τ hτ => hτ.comp τ (contDiffAt_const.add contDiffAt_id))
    (.of_forall fun τ => contDiffAt_const.add contDiffAt_id)
    (by rw [deriv_comp_const_add, add_zero]; exact hvd)
    (by rw [deriv_const_add, deriv_id'']; exact one_pos) (by simp [hv1])
  have hw_0 : w 0 = 0 := hw0.self_of_nhds.trans (by simp [hv1])
  have hw_T : w T = 1 := by have := hwT.self_of_nhds; simpa using this
  have hmono : StrictMonoOn w (Icc 0 T) := strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun τ hτ => (hw τ hτ).1.continuousAt.continuousWithinAt)
    fun τ hτ => (hw τ (interior_subset hτ)).2
  have hwmem : ∀ τ ∈ Icc 0 T, w τ ∈ Icc (0 : ℝ) 1 := fun τ hτ =>
    ⟨hw_0 ▸ hmono.monotoneOn ⟨le_rfl, hT.le⟩ hτ hτ.1,
      hw_T ▸ hmono.monotoneOn hτ ⟨hT.le, le_rfl⟩ hτ.2⟩
  let c : ℝ := 1 + T
  have hc : 0 < c := by positivity
  let N : ℝ → ℝ → S.carrier := fun s t => if c * t < 1 then P.path s k (orient b (c * t))
    else P.path s l (orient (!b') (w (c * t - 1)))
  let path' : ℝ → {j // j ≠ l} → ℝ → S.carrier := fun s j =>
    if j.1 = k then N s else P.path s j.1
  let g : {j // j ≠ l} × Bool → ι × Bool := fun a =>
    if a.1.1 = k then farEnd k l b b' a.2 else (a.1.1, a.2)
  let L : {j // j ≠ l} × ℝ → ι × ℝ := fun a =>
    if a.1.1 = k then
      if c * a.2 ≤ 1 then (k, orient b (c * a.2)) else (l, orient (!b') (w (c * a.2 - 1)))
    else (a.1.1, a.2)
  have hh : P.mate (l, b') = some (k, b) := P.mate_symm h
  have hg1 : ∀ a, g a ≠ (k, b) := fun a e => by
    simp only [g] at e
    split_ifs at e with hk
    · cases hx : a.2 <;> cases b <;> simp [farEnd, hx, hkl.symm] at e
    · exact hk (congrArg Prod.fst e)
  have hg2 : ∀ a, g a ≠ (l, b') := fun a e => by
    simp only [g] at e
    split_ifs at e with hk
    · cases hx : a.2 <;> cases b' <;> simp [farEnd, hx, hkl] at e
    · exact a.1.2 (congrArg Prod.fst e)
  have hgi : Function.Injective g := by
    rintro ⟨⟨j, hj⟩, x⟩ ⟨⟨j', hj'⟩, y⟩ e
    simp only [g] at e
    split_ifs at e with h1 h2 h2
    · subst h1 h2
      cases x <;> cases y <;> simp [farEnd, hkl, hkl.symm] at e ⊢
    · cases x <;> simp [farEnd] at e
      exacts [absurd e.1.symm h2, absurd e.1.symm hj']
    · cases y <;> simp [farEnd] at e
      exacts [absurd e.1 h1, absurd e.1 hj]
    · simp only [Prod.mk.injEq] at e
      exact Prod.ext (Subtype.ext e.1) e.2
  have hgs : ∀ f : ι × Bool, f ≠ (k, b) → f ≠ (l, b') → ∃ a, g a = f := by
    rintro ⟨i, z⟩ h1 h2
    rcases eq_or_ne i k with rfl | hik
    · refine ⟨(⟨i, hkl⟩, false), ?_⟩
      have : z = !b := by cases z <;> cases b <;> simp_all
      simp [g, farEnd, this]
    rcases eq_or_ne i l with rfl | hil
    · refine ⟨(⟨k, hkl⟩, true), ?_⟩
      have : z = !b' := by cases z <;> cases b' <;> simp_all
      simp [g, farEnd, this]
    · exact ⟨(⟨i, hil⟩, z), by simp [g, hik]⟩
  have hmate_ex : ∀ a, ∃ o : Option ({j // j ≠ l} × Bool), P.mate (g a) = o.map g := fun a => by
    rcases hm : P.mate (g a) with _ | f
    · exact ⟨none, rfl⟩
    obtain ⟨a', ha'⟩ := hgs f
      (fun e => hg2 a (by
        have := P.mate_symm hm
        rw [e, h, Option.some.injEq] at this
        exact this.symm))
      (fun e => hg1 a (by
        have := P.mate_symm hm
        rw [e, hh, Option.some.injEq] at this
        exact this.symm))
    exact ⟨some a', by simp [ha']⟩
  choose mate' hmate' using hmate_ex
  let Q : PieceFamily S {j // j ≠ l} :=
    { path := path'
      mate := mate'
      mate_symm := fun a a' e => by
        have := P.mate_symm ((hmate' a).trans (by rw [e]; rfl))
        rw [hmate'] at this
        obtain ⟨a'', ha'', he⟩ := Option.map_eq_some_iff.1 this
        rwa [hgi he] at ha''
      mate_ne := fun a e => P.mate_ne (g a) (by rw [hmate', e]; rfl) }
  -- the joined path near a parameter before, at and after the junction
  have hN₁ : ∀ s t, c * t ≤ 1 →
      ∀ᶠ z in 𝓝 (s, t), N z.1 z.2 = P.path z.1 k (orient b (c * z.2)) := by
    intro s t ht
    have hc2 : Continuous fun z : ℝ × ℝ => c * z.2 := by fun_prop
    rcases ht.lt_or_eq with hlt | heq
    · filter_upwards [(hc2.tendsto (s, t)).eventually (gt_mem_nhds hlt)] with z hz
      exact if_pos hz
    · have hx1 : Tendsto (fun z : ℝ × ℝ => (z.1, c * z.2)) (𝓝 (s, t)) (𝓝 (s, 1)) :=
        (continuous_fst.prodMk hc2).tendsto' _ _ (by rw [heq])
      have hx0 : Tendsto (fun z : ℝ × ℝ => c * z.2 - 1) (𝓝 (s, t)) (𝓝 0) :=
        (hc2.sub continuous_const).tendsto' _ _ (by simp [heq])
      filter_upwards [hx1.eventually (hev s), hx0.eventually hw0] with z hz hz'
      simp only [N] at hz ⊢
      split_ifs
      · rfl
      · rw [hz', ← hz]; simp
  have hN₂ : ∀ s t, 1 < c * t →
      ∀ᶠ z in 𝓝 (s, t), N z.1 z.2 = P.path z.1 l (orient (!b') (w (c * z.2 - 1))) :=
    fun s t ht => by
      filter_upwards [((by fun_prop : Continuous fun z : ℝ × ℝ => c * z.2).tendsto (s,
          t)).eventually
        (lt_mem_nhds ht)] with z hz
      exact if_neg hz.le.not_gt
  have hrange : ∀ t ∈ Icc (0 : ℝ) 1, c * t ≤ 1 + T ∧ 0 ≤ c * t := fun t ht =>
    ⟨mul_le_of_le_one_right hc.le ht.2, mul_nonneg hc.le ht.1⟩
  have hd₁ : ∀ t, HasDerivAt (fun x => orient b (c * x)) (signOf b * c) t := fun t =>
    (hasDerivAt_orient b _).comp t (hasDerivAt_const_mul c)
  have hd₂ : ∀ t ∈ Icc (0 : ℝ) 1, 1 < c * t →
      HasDerivAt (fun x => orient (!b') (w (c * x - 1)))
        (signOf (!b') * (deriv w (c * t - 1) * c)) t := fun t ht h1 => by
    have hmem : c * t - 1 ∈ Icc 0 T := ⟨by linarith, by linarith [(hrange t ht).1]⟩
    exact (hasDerivAt_orient _ _).comp t ((((hw _ hmem).1.differentiableAt
        (by simp)).hasDerivAt).comp
      t ((hasDerivAt_const_mul c).sub_const 1))
  have hsl : ∀ {s t : ℝ} {p : ℝ × ℝ → Prop}, (∀ᶠ z in 𝓝 (s, t), p z) →
      ∀ᶠ x in 𝓝[Icc 0 1] t, p (s, x) := fun {s t p} h =>
    nhdsWithin_le_nhds (((Continuous.prodMk_right s).tendsto t).eventually h)
  have hvel₁ : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, c * t ≤ 1 →
      curveVelocityWithin S true (N s) t =
        (signOf b * c) • curveVelocityWithin S true (P.path s k) (orient b (c * t)) := by
    intro s t ht h1
    have hmem : orient b (c * t) ∈ Icc (0 : ℝ) 1 :=
      orient_mem_Icc b ⟨(hrange t ht).2, h1⟩
    rcases h1.lt_or_eq with hlt | heq
    · have hmaps : ∀ᶠ x in 𝓝[Icc 0 1] t, orient b (c * x) ∈ Icc (0 : ℝ) 1 := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
          (((continuous_const_mul c).tendsto t).eventually (gt_mem_nhds hlt))] with x hx hx'
        exact orient_mem_Icc b ⟨(hrange x hx).2, hx'.le⟩
      exact curveVelocityWithin_reparam (c := P.path s k) (φ := fun x => orient b (c * x))
        subset_rfl
        ((((hP.isSystem_stage s).isRegularPath k).contMDiffOn _ hmem).mdifferentiableWithinAt
          (by simp)) (hd₁ t).hasDerivWithinAt ht hmem hmaps (hsl (hN₁ s t h1))
    · have hk : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (P.path s k) (orient b (c * t)) := by
        rw [heq, orient_one]
        exact ((hP.isSystem_stage s).smooth_end _ _ h).self_of_nhds
      exact curveVelocityWithin_reparam (c := P.path s k) (φ := fun x => orient b (c * x))
        (U := univ) (subset_univ _) ((hk.mdifferentiableAt (by simp)).mdifferentiableWithinAt)
        (hd₁ t).hasDerivWithinAt ht hmem (.of_forall fun _ => mem_univ _) (hsl (hN₁ s t h1))
  have hvel₂ : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, 1 < c * t →
      curveVelocityWithin S true (N s) t = (signOf (!b') * (deriv w (c * t - 1) * c)) •
        curveVelocityWithin S true (P.path s l) (orient (!b') (w (c * t - 1))) := by
    intro s t ht h1
    have hτ : c * t - 1 ∈ Icc 0 T := ⟨by linarith, by linarith [(hrange t ht).1]⟩
    have hmem : orient (!b') (w (c * t - 1)) ∈ Icc (0 : ℝ) 1 := orient_mem_Icc _ (hwmem _ hτ)
    have hmaps : ∀ᶠ x in 𝓝[Icc 0 1] t, orient (!b') (w (c * x - 1)) ∈ Icc (0 : ℝ) 1 := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        (((continuous_const_mul c).tendsto t).eventually (lt_mem_nhds h1))] with x hx hx'
      exact orient_mem_Icc _ (hwmem _ ⟨by linarith, by linarith [(hrange x hx).1]⟩)
    exact curveVelocityWithin_reparam (c := P.path s l)
      (φ := fun x => orient (!b') (w (c * x - 1))) subset_rfl
      ((((hP.isSystem_stage s).isRegularPath l).contMDiffOn _ hmem).mdifferentiableWithinAt
        (by simp)) (hd₂ t ht h1).hasDerivWithinAt ht hmem hmaps (hsl (hN₂ s t h1))
  have hsmooth : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, ContMDiffWithinAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞
      (fun z : ℝ × ℝ => N z.1 z.2) (univ ×ˢ Icc 0 1) (s, t) := by
    intro s t ht
    have hz : (s, t) ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 := ⟨trivial, ht⟩
    rcases le_or_gt (c * t) 1 with h1 | h1
    · have hφ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
          fun z : ℝ × ℝ => (z.1, orient b (c * z.2)) :=
        contMDiff_fst.prodMk
          (((contDiff_orient b).comp (contDiff_const.mul contDiff_id)).contMDiff.comp contMDiff_snd)
      have he := nhdsWithin_le_nhds (s := univ ×ˢ Icc (0 : ℝ) 1) (hN₁ s t h1)
      rcases h1.lt_or_eq with hlt | heq
      · have hmaps : ∀ᶠ z in 𝓝[univ ×ˢ Icc 0 1] (s, t),
            (z.1, orient b (c * z.2)) ∈ univ ×ˢ Icc (0 : ℝ) 1 := by
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
            (((by fun_prop : Continuous fun z : ℝ × ℝ => c * z.2).tendsto (s, t)).eventually
              (gt_mem_nhds hlt))] with z hz hz'
          exact ⟨trivial, orient_mem_Icc b ⟨(hrange _ hz.2).2, hz'.le⟩⟩
        exact (((hP.contMDiffOn k _ ⟨trivial, orient_mem_Icc b ⟨(hrange t ht).2, h1⟩⟩).comp'
          (f := fun z : ℝ × ℝ => (z.1, orient b (c * z.2))) (s, t)
          (hφ _).contMDiffWithinAt).mono_of_mem_nhdsWithin
          (inter_mem self_mem_nhdsWithin hmaps)).congr_of_eventuallyEq_of_mem he hz
      · have hk := (hP.smooth_end _ _ h s).self_of_nhds
        rw [← orient_one, ← heq] at hk
        exact ((ContMDiffAt.comp (f := fun z : ℝ × ℝ => (z.1, orient b (c * z.2))) (s, t) hk
          (hφ _)).contMDiffWithinAt).congr_of_eventuallyEq_of_mem he hz
    · have hτ : c * t - 1 ∈ Icc 0 T := ⟨by linarith, by linarith [(hrange t ht).1]⟩
      have he := nhdsWithin_le_nhds (s := univ ×ˢ Icc (0 : ℝ) 1) (hN₂ s t h1)
      have hφ : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
          (fun z : ℝ × ℝ => (z.1, orient (!b') (w (c * z.2 - 1)))) (s, t) :=
        contMDiffAt_fst.prodMk ((((contDiff_orient _).contDiffAt.comp t ((hw _ hτ).1.comp t
          ((contDiffAt_const.mul contDiffAt_id).sub contDiffAt_const)))).contMDiffAt.comp (s, t)
            contMDiffAt_snd)
      have hmaps : ∀ᶠ z in 𝓝[univ ×ˢ Icc 0 1] (s, t),
          (z.1, orient (!b') (w (c * z.2 - 1))) ∈ univ ×ˢ Icc (0 : ℝ) 1 := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
          (((by fun_prop : Continuous fun z : ℝ × ℝ => c * z.2).tendsto (s, t)).eventually
            (lt_mem_nhds h1))] with z hz hz'
        exact ⟨trivial, orient_mem_Icc _ (hwmem _
          ⟨by linarith, by linarith [(hrange _ hz.2).1]⟩)⟩
      exact (((hP.contMDiffOn l _ ⟨trivial, orient_mem_Icc _ (hwmem _ hτ)⟩).comp'
        (f := fun z : ℝ × ℝ => (z.1, orient (!b') (w (c * z.2 - 1)))) (s, t)
        hφ.contMDiffWithinAt).mono_of_mem_nhdsWithin
        (inter_mem self_mem_nhdsWithin hmaps)).congr_of_eventuallyEq_of_mem he hz
  -- the lift
  have hLk : ∀ t, L (⟨k, hkl⟩, t) =
      if c * t ≤ 1 then (k, orient b (c * t)) else (l, orient (!b') (w (c * t - 1))) :=
    fun t => if_pos rfl
  have hL : ∀ a : {j // j ≠ l} × ℝ, a.2 ∈ Icc (0 : ℝ) 1 → (L a).2 ∈ Icc (0 : ℝ) 1 ∧
      ∃ r : ℝ, r ≠ 0 ∧ ∀ s, (Q.stage s).point a = (P.stage s).point (L a) ∧
        (Q.stage s).velocity a = r • (P.stage s).velocity (L a) := by
    rintro ⟨⟨j, hj⟩, t⟩ ht
    rcases eq_or_ne j k with rfl | hjk
    · simp only [PieceData.point, PieceData.velocity, stage_path, Q, path', if_pos, hLk]
      rcases le_or_gt (c * t) 1 with h1 | h1
      · rw [if_pos h1]
        exact ⟨orient_mem_Icc b ⟨(hrange t ht).2, h1⟩, signOf b * c,
          mul_ne_zero (signOf_ne_zero b) hc.ne',
          fun s => ⟨(hN₁ s t h1).self_of_nhds, hvel₁ s t ht h1⟩⟩
      · rw [if_neg h1.not_ge]
        have hτ : c * t - 1 ∈ Icc 0 T := ⟨by linarith, by linarith [(hrange t ht).1]⟩
        exact ⟨orient_mem_Icc _ (hwmem _ hτ), _,
          mul_ne_zero (signOf_ne_zero _) (mul_ne_zero (hw _ hτ).2.ne' hc.ne'),
          fun s => ⟨(hN₂ s t h1).self_of_nhds, hvel₂ s t ht h1⟩⟩
    · simp only [PieceData.point, PieceData.velocity, stage_path, Q, path', L, hjk, if_false]
      exact ⟨ht, 1, one_ne_zero, fun s => ⟨trivial, (one_smul ℝ _).symm⟩⟩
  refine ⟨Q, hP.of_injective_lift L g (fun s j => ?_) (fun j => ?_) (fun a => ?_) hmate' hL
    (fun a a' ha ha' e => ?_) (fun a => ?_) (fun f a ha e => ?_) fun a ha => ?_⟩
  · show IsRegularPath S (path' s j)
    by_cases hjk : j.1 = k
    · simp only [path', if_pos hjk]
      refine ⟨fun t ht => ?_, fun t ht => ?_⟩
      · exact (hsmooth s t ht).comp t
          (contMDiffWithinAt_const.prodMk contMDiffWithinAt_id) fun x hx => ⟨trivial, hx⟩
      · rcases le_or_gt (c * t) 1 with h1 | h1
        · rw [hvel₁ s t ht h1]
          exact smul_ne_zero (mul_ne_zero (signOf_ne_zero b) hc.ne')
            (((hP.isSystem_stage s).isRegularPath k).velocity_ne_zero _
              (orient_mem_Icc b ⟨(hrange t ht).2, h1⟩))
        · have hτ : c * t - 1 ∈ Icc 0 T := ⟨by linarith, by linarith [(hrange t ht).1]⟩
          rw [hvel₂ s t ht h1]
          exact smul_ne_zero (mul_ne_zero (signOf_ne_zero _) (mul_ne_zero (hw _ hτ).2.ne' hc.ne'))
            (((hP.isSystem_stage s).isRegularPath l).velocity_ne_zero _
              (orient_mem_Icc _ (hwmem _ hτ)))
    · simpa [path', hjk] using (hP.isSystem_stage s).isRegularPath j.1
  · show ContMDiffOn _ _ _ (fun z : ℝ × ℝ => path' z.1 j z.2) _
    by_cases hjk : j.1 = k
    · simp only [path', if_pos hjk]
      rintro ⟨s, t⟩ ⟨-, ht⟩
      exact hsmooth s t ht
    · simp only [path', if_neg hjk]
      exact hP.contMDiffOn j.1
  · obtain ⟨⟨j, hj⟩, x⟩ := a
    simp only [Q, path', g]
    by_cases hjk : j = k
    · simp only [if_pos hjk]
      cases x
      · refine ⟨signOf b * c, endParam (!b), ?_, ?_, fun s => ?_⟩
        · cases b <;> simp [farEnd, signOf, hc]
        · simp [farEnd, endParam]
        · refine (hN₁ s _ (by simp [endParam])).mono fun z hz => hz.trans ?_
          cases b <;> simp [farEnd, signOf, endParam] <;> ring_nf
      · refine ⟨signOf (!b') * c, orient (!b') (-T), ?_, ?_, fun s => ?_⟩
        · cases b' <;> simp [farEnd, signOf, hc]
        · cases b' <;> simp [farEnd, signOf, endParam, c]
        · have h1 : (1 : ℝ) < c * endParam true := by simp [endParam, c, hT]
          have hx : Tendsto (fun z : ℝ × ℝ => c * z.2 - 1 - T) (𝓝 (s, endParam true)) (𝓝 0) :=
            ((by fun_prop : Continuous fun z : ℝ × ℝ => c * z.2 - 1 - T).tendsto' _ _
              (by simp [endParam, c]))
          filter_upwards [hN₂ s _ h1, hx.eventually hwT] with z hz hx'
          simp only [add_sub_cancel] at hx'
          rw [hz, hx']
          simp only [farEnd, Bool.cond_true]
          cases b' <;> simp [signOf] <;> ring_nf
    · simp only [if_neg hjk]
      exact ⟨1, 0, by rw [one_mul, signOf_mul_self]; exact one_pos, by simp,
        fun s => Eventually.of_forall fun z => by simp⟩
  · obtain ⟨⟨j, hj⟩, t⟩ := a
    obtain ⟨⟨j', hj'⟩, t'⟩ := a'
    have horient : ∀ (z : Bool) {x y : ℝ}, orient z x = orient z y → x = y := fun z x y e => by
      rw [← orient_orient z x, e, orient_orient]
    simp only [L] at e
    by_cases h1 : j = k <;> by_cases h3 : j' = k
    · subst h1 h3
      simp only [if_true] at e
      by_cases h2 : c * t ≤ 1 <;> by_cases h4 : c * t' ≤ 1 <;>
        simp only [h2, h4, if_true, if_false, Prod.mk.injEq] at e
      · exact Prod.ext rfl (mul_left_cancel₀ hc.ne' (horient b e.2))
      · exact absurd e.1 hkl
      · exact absurd e.1.symm hkl
      · have hw' := hmono.injOn ⟨by linarith [not_le.1 h2], by linarith [(hrange t ha).1]⟩
          ⟨by linarith [not_le.1 h4], by linarith [(hrange t' ha').1]⟩ (horient _ e.2)
        exact Prod.ext rfl (mul_left_cancel₀ hc.ne' (sub_left_inj.1 hw'))
    · simp only [h1, h3, if_true, if_false] at e
      split_ifs at e <;> simp only [Prod.mk.injEq] at e
      exacts [absurd e.1.symm h3, absurd e.1.symm hj']
    · simp only [h1, h3, if_true, if_false] at e
      split_ifs at e <;> simp only [Prod.mk.injEq] at e
      exacts [absurd e.1 h1, absurd e.1 hj]
    · simp only [h1, h3, if_false, Prod.mk.injEq] at e
      exact Prod.ext (Subtype.ext e.1) e.2
  · obtain ⟨⟨j, hj⟩, x⟩ := a
    simp only [L, g, endPlace]
    by_cases hjk : j = k
    · simp only [if_pos hjk]
      cases x
      · simp [endParam, farEnd, orient_zero]
      · rw [if_neg (by simp [endParam, c, hT])]
        simp [endParam, farEnd, c, hw_T, orient_one]
    · simp [hjk]
  · by_cases h1 : f = (k, b)
    · refine .inr ⟨(l, b'), h1 ▸ h, fun a' ha' e' => ?_⟩
      obtain ⟨⟨j, hj⟩, t⟩ := a'
      simp only [L, endPlace] at e'
      split_ifs at e' with h3 h4 <;> simp only [Prod.mk.injEq] at e'
      · exact hkl e'.1
      · rw [show endParam b' = endParam (!!b') by simp, ← orient_zero (!b')] at e'
        have h0 : w (c * t - 1) = w 0 := by
          rw [hw_0, ← orient_orient (!b') (w (c * t - 1)), e'.2, orient_orient]
        have := hmono.injOn ⟨by linarith [not_le.1 h4], by linarith [(hrange t ha').1]⟩
          ⟨le_rfl, hT.le⟩ h0
        linarith [not_le.1 h4]
      · exact hj e'.1
    by_cases h2 : f = (l, b')
    · exfalso
      subst h2
      obtain ⟨⟨j, hj⟩, t⟩ := a
      simp only [L, endPlace] at e
      split_ifs at e with h3 h4 <;> simp only [Prod.mk.injEq] at e
      · exact hkl e.1
      · rw [show endParam b' = endParam (!!b') by simp, ← orient_zero (!b')] at e
        have h0 : w (c * t - 1) = w 0 := by
          rw [hw_0, ← orient_orient (!b') (w (c * t - 1)), e.2, orient_orient]
        have := hmono.injOn ⟨by linarith [not_le.1 h4], by linarith [(hrange t ha).1]⟩
          ⟨le_rfl, hT.le⟩ h0
        linarith [not_le.1 h4]
      · exact hj e.1
    exact .inl (hgs f h1 h2)
  · obtain ⟨i, s⟩ := a
    rcases eq_or_ne i k with rfl | hik
    · have hs := orient_mem_Icc b ha
      refine ⟨(⟨i, hkl⟩, orient b s / c), ⟨div_nonneg hs.1 hc.le,
        (div_le_one hc).2 (hs.2.trans (by simp [c, hT.le]))⟩, fun _ => .inl ?_⟩
      rw [hLk, mul_div_cancel₀ _ hc.ne', if_pos hs.2, orient_orient]
    rcases eq_or_ne i l with rfl | hil
    · have hy := orient_mem_Icc (!b') ha
      rcases eq_or_ne (orient (!b') s) 0 with hy0 | hy0
      · refine ⟨(⟨k, hkl⟩, 1 / c), ⟨by positivity, (div_le_one hc).2 (by simp [c, hT.le])⟩,
          fun _ => .inr ⟨(k, b), (i, b'), h, ?_, ?_⟩⟩
        · rw [hLk, mul_div_cancel₀ _ hc.ne', if_pos le_rfl, orient_one]; rfl
        · rw [endPlace, ← orient_orient (!b') s, hy0, orient_zero, Bool.not_not]
      · obtain ⟨τ, hτ, hwτ⟩ := intermediate_value_Icc hT.le
          (fun τ hτ => (hw τ hτ).1.continuousAt.continuousWithinAt)
          (show orient (!b') s ∈ Icc (w 0) (w T) by rwa [hw_0, hw_T])
        have hτ0 : 0 < τ := hτ.1.lt_of_ne fun e => hy0 (by rw [← hwτ, ← e, hw_0])
        refine ⟨(⟨k, hkl⟩, (1 + τ) / c),
          ⟨div_nonneg (by linarith) hc.le, (div_le_one hc).2 (by simp [c, hτ.2])⟩,
          fun _ => .inl ?_⟩
        rw [hLk, mul_div_cancel₀ _ hc.ne', if_neg (by linarith), add_sub_cancel_left, hwτ,
          orient_orient]
    · exact ⟨(⟨i, hil⟩, s), ha, fun _ => .inl (by simp [L, hik])⟩

end PieceFamily

end Canon.MarkedSurface
