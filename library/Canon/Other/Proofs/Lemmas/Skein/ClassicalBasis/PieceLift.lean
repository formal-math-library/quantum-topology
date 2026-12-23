import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.PieceSystem

/-!
# Injective changes of pieces

A family of pieces that maps injectively onto the places of a system, has near each of its ends an
affine change of parameter to an end of the system and has the corresponding mates, is a system
with the same points and double points.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- The coordinate that runs towards the end `b` of the unit interval. -/
def orient (b : Bool) (x : ℝ) : ℝ := bif b then x else 1 - x

@[simp] lemma orient_true (x : ℝ) : orient true x = x := rfl

@[simp] lemma orient_false (x : ℝ) : orient false x = 1 - x := rfl

lemma orient_orient (b : Bool) (x : ℝ) : orient b (orient b x) = x := by cases b <;> simp

lemma orient_one (b : Bool) : orient b 1 = endParam b := by cases b <;> simp [endParam]

lemma orient_zero (b : Bool) : orient b 0 = endParam (!b) := by cases b <;> simp [endParam]

lemma orient_mem_Icc (b : Bool) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    orient b x ∈ Icc (0 : ℝ) 1 := by
  cases b
  · exact ⟨by simpa using hx.2, by simpa using hx.1⟩
  · exact hx

lemma hasDerivAt_orient (b : Bool) (x : ℝ) : HasDerivAt (orient b) (signOf b) x := by
  cases b
  · show HasDerivAt (fun y : ℝ => 1 - y) (-1) x
    simpa using (hasDerivAt_id x).const_sub 1
  · exact hasDerivAt_id x

lemma contDiff_orient (b : Bool) : ContDiff ℝ ∞ (orient b) := by
  cases b
  · exact contDiff_const.sub contDiff_id
  · exact contDiff_id

lemma signOf_not (b : Bool) : signOf (!b) = -signOf b := by cases b <;> simp [signOf]

/-- A change of parameter between two ends, read through affine changes of parameter near them
that keep the directions. -/
lemma exists_affine_germ {b b' c c' : Bool} {α β α' β' : ℝ} {u : ℝ → ℝ}
    (hα : 0 < α * (signOf b * signOf c)) (he : α * endParam b + β = endParam c)
    (hα' : 0 < α' * (signOf b' * signOf c')) (he' : α' * endParam b' + β' = endParam c')
    (hu : ∀ᶠ x in 𝓝 (endParam c), ContDiffAt ℝ ∞ u x) (hue : u (endParam c) = endParam c')
    (hud : deriv u (endParam c) * (signOf c * signOf c') < 0) :
    ∃ w : ℝ → ℝ, (∀ᶠ x in 𝓝 (endParam b), ContDiffAt ℝ ∞ w x) ∧
      w (endParam b) = endParam b' ∧ deriv w (endParam b) * (signOf b * signOf b') < 0 ∧
      ∀ x, α' * w x + β' = u (α * x + β) := by
  have hα0 : α' ≠ 0 := fun h => by simp [h] at hα'
  let w : ℝ → ℝ := fun x => (u (α * x + β) - β') / α'
  have hc : Tendsto (fun x : ℝ => α * x + β) (𝓝 (endParam b)) (𝓝 (endParam c)) := by
    rw [← he]; exact (by fun_prop : Continuous fun x : ℝ => α * x + β).tendsto _
  have hsm : ∀ᶠ x in 𝓝 (endParam b), ContDiffAt ℝ ∞ w x :=
    (hc.eventually hu).mono fun x hx =>
      ((hx.comp x ((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const)).sub
        contDiffAt_const).div_const α'
  have hw : w (endParam b) = endParam b' := by
    simp only [w, he, hue, ← he']; field_simp; ring
  have hd : HasDerivAt w (deriv u (endParam c) * α / α') (endParam b) := by
    have h1 : HasDerivAt u (deriv u (endParam c)) (α * endParam b + β) := by
      rw [he]; exact (hu.self_of_nhds.differentiableAt (by simp)).hasDerivAt
    exact ((h1.comp (endParam b) ((hasDerivAt_const_mul α).add_const β)).sub_const β').div_const α'
  refine ⟨w, hsm, hw, ?_, fun x => by simp only [w]; field_simp; ring⟩
  rw [hd.deriv]
  have hα2 : 0 < α' ^ 2 := by positivity
  have key : deriv u (endParam c) * α / α' * (signOf b * signOf b') * α' ^ 2 =
      deriv u (endParam c) * (signOf c * signOf c') *
        (α * (signOf b * signOf c)) * (α' * (signOf b' * signOf c')) := by
    have e : deriv u (endParam c) * α / α' * (signOf b * signOf b') * α' ^ 2 =
        deriv u (endParam c) * α * α' * (signOf b * signOf b') := by
      field_simp
    rw [e]
    cases c <;> cases c' <;> simp [signOf] <;> ring
  have := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hud hα) hα'
  rw [← key] at this
  exact neg_of_mul_neg_left this hα2.le

namespace PieceData

variable {ι κ : Type} {P : PieceData S ι} {Q : PieceData S κ}

/-- Near each end the new path is an affine change of parameter of the path of an end of the old
pieces, in the same direction. -/
def EndsAgree (Q : PieceData S κ) (P : PieceData S ι) (g : κ × Bool → ι × Bool) : Prop :=
  ∀ a : κ × Bool, ∃ α β : ℝ, 0 < α * (signOf a.2 * signOf (g a).2) ∧
    α * endParam a.2 + β = endParam (g a).2 ∧
    Q.path a.1 =ᶠ[𝓝 (endParam a.2)] P.path (g a).1 ∘ fun x => α * x + β

variable {g : κ × Bool → ι × Bool}

lemma IsSystem.smooth_end_of_agree (hP : P.IsSystem) (hA : EndsAgree Q P g)
    (hmate : ∀ a, P.mate (g a) = (Q.mate a).map g) {a a' : κ × Bool} (h : Q.mate a = some a') :
    ∀ᶠ x in 𝓝 (endParam a.2), ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (Q.path a.1) x := by
  obtain ⟨α, β, -, he, hev⟩ := hA a
  have hc : Tendsto (fun x : ℝ => α * x + β) (𝓝 (endParam a.2)) (𝓝 (endParam (g a).2)) := by
    rw [← he]; exact (by fun_prop : Continuous fun x : ℝ => α * x + β).tendsto _
  filter_upwards [hc.eventually (hP.smooth_end (g a) (g a') (by simp [hmate, h])),
    eventually_eventually_nhds.2 hev] with x hx hx'
  exact (hx.comp x ((contDiff_const.mul contDiff_id).add contDiff_const).contMDiff.contMDiffAt
    ).congr_of_eventuallyEq hx'

lemma IsSystem.exists_germ_of_agree (hP : P.IsSystem) (hA : EndsAgree Q P g)
    (hmate : ∀ a, P.mate (g a) = (Q.mate a).map g) {a a' : κ × Bool} (h : Q.mate a = some a') :
    ∃ u, Q.IsGerm a a' u := by
  obtain ⟨α, β, hα, he, hev⟩ := hA a
  obtain ⟨α', β', hα', he', hev'⟩ := hA a'
  obtain ⟨u, hu, hue, hud, huev⟩ := hP.exists_germ (g a) (g a') (by simp [hmate, h])
  obtain ⟨w, hsm, hw, hwd, hwu⟩ := exists_affine_germ hα he hα' he' hu hue hud
  refine ⟨w, hsm, hw, hwd, ?_⟩
  have hc : Tendsto (fun x : ℝ => α * x + β) (𝓝 (endParam a.2)) (𝓝 (endParam (g a).2)) := by
    rw [← he]; exact (by fun_prop : Continuous fun x : ℝ => α * x + β).tendsto _
  have hwc : Tendsto w (𝓝 (endParam a.2)) (𝓝 (endParam a'.2)) := by
    simpa [ContinuousAt, hw] using hsm.self_of_nhds.continuousAt
  filter_upwards [hwc.eventually hev', hev, hc.eventually huev] with x h1 h2 h3
  simp only [Function.comp_apply] at h1 h2 h3 ⊢
  rw [h1, h2, ← h3, hwu]

/-- An end without mate keeps its direction up to a positive factor. -/
lemma EndsAgree.endVelocity_eq (hP : P.IsSystem) (hA : EndsAgree Q P g) (a : κ × Bool) :
    ∃ r : ℝ, 0 < r ∧
      endVelocity S (Q.path a.1) a.2 = r • endVelocity S (P.path (g a).1) (g a).2 := by
  obtain ⟨α, β, hα, he, hev⟩ := hA a
  refine ⟨α * (signOf a.2 * signOf (g a).2), hα, ?_⟩
  have hmaps : ∀ᶠ x in 𝓝[Icc 0 1] (endParam a.2), α * x + β ∈ Icc (0 : ℝ) 1 := by
    have hc : Tendsto (fun x : ℝ => α * x + β) (𝓝 (endParam a.2)) (𝓝 (endParam (g a).2)) := by
      rw [← he]; exact (by fun_prop : Continuous fun x : ℝ => α * x + β).tendsto _
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hc.eventually
      (Metric.ball_mem_nhds _ zero_lt_one))] with x hx hb
    rw [Real.dist_eq, abs_lt] at hb
    obtain ⟨k, c⟩ := a
    rcases hg : (g (k, c)).2 <;> cases c <;> simp [hg, signOf, endParam] at hα he hb ⊢ <;>
      constructor <;> nlinarith [hx.1, hx.2, hb.1, hb.2]
  have hv := curveVelocityWithin_reparam (S := S) (c := P.path (g a).1) (c' := Q.path a.1)
    (φ := fun x => α * x + β) (t := endParam a.2) (d := α) subset_rfl
    (((hP.isRegularPath _).contMDiffOn _ (by rw [he]; exact endParam_mem_Icc _)
      ).mdifferentiableWithinAt (by simp))
    ((hasDerivAt_const_mul α).add_const β).hasDerivWithinAt (endParam_mem_Icc _)
    (by rw [he]; exact endParam_mem_Icc _) hmaps (nhdsWithin_le_nhds hev)
  rw [he] at hv
  simp only [endVelocity, hv, smul_smul]
  congr 1
  cases a.2 <;> cases (g a).2 <;> simp [signOf]

/-- An injective change of pieces. -/
theorem IsSystem.of_injective_lift (hP : P.IsSystem) (L : κ × ℝ → ι × ℝ) (g : κ × Bool → ι × Bool)
    (hreg : ∀ k, IsRegularPath S (Q.path k)) (hA : EndsAgree Q P g)
    (hmate : ∀ a, P.mate (g a) = (Q.mate a).map g)
    (hL : ∀ a : κ × ℝ, a.2 ∈ Icc (0 : ℝ) 1 → (L a).2 ∈ Icc (0 : ℝ) 1 ∧
      Q.point a = P.point (L a) ∧ ∃ r : ℝ, r ≠ 0 ∧ Q.velocity a = r • P.velocity (L a))
    (hinj : ∀ a b : κ × ℝ, a.2 ∈ Icc (0 : ℝ) 1 → b.2 ∈ Icc (0 : ℝ) 1 → L a = L b → a = b)
    (hend : ∀ a, L (endPlace a) = endPlace (g a))
    (hrange : ∀ f : ι × Bool, ∀ a : κ × ℝ, a.2 ∈ Icc (0 : ℝ) 1 → L a = endPlace f →
      (∃ a', g a' = f) ∨ ∃ f', P.mate f = some f' ∧
        ∀ b : κ × ℝ, b.2 ∈ Icc (0 : ℝ) 1 → L b ≠ endPlace f')
    (hsurj : ∀ b : ι × ℝ, b.2 ∈ Icc (0 : ℝ) 1 →
      ∃ a : κ × ℝ, a.2 ∈ Icc (0 : ℝ) 1 ∧ P.Same (L a) b) :
    Q.IsSystem ∧ Q.image = P.image ∧ Q.doublePoints = P.doublePoints := by
  have hgi : Function.Injective g := fun a b h => endPlace_injective
    (hinj _ _ (endParam_mem_Icc _) (endParam_mem_Icc _) (by rw [hend, hend, h]))
  refine hP.of_lift L hreg (fun e e' h => hP.smooth_end_of_agree hA hmate h)
    (fun e e' h => hP.exists_germ_of_agree hA hmate h) hL (fun a b ha hb => ⟨?_, ?_⟩) hsurj
    (fun e he => ⟨g e, by simp [hmate, he], hend e, hA.endVelocity_eq hP e⟩) fun a ha h => ?_
  · rintro (rfl | ⟨e, e', h, rfl, rfl⟩)
    · exact .inl rfl
    · exact .inr ⟨g e, g e', by simp [hmate, h], (hend e).symm, (hend e').symm⟩
  · rintro (h | ⟨f, f', h, hf, hf'⟩)
    · exact .inl (hinj a b ha hb h)
    rcases hrange f a ha hf.symm with ⟨a', rfl⟩ | ⟨f'', hf'', hno⟩
    · obtain rfl : endPlace a' = a := hinj _ _ (endParam_mem_Icc _) ha ((hend a').trans hf)
      rw [hmate] at h
      obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.1 h
      obtain rfl : endPlace b' = b := hinj _ _ (endParam_mem_Icc _) hb ((hend b').trans hf')
      exact .inr ⟨a', b', hb', rfl, rfl⟩
    · rw [hf'', Option.some.injEq] at h
      exact absurd (h ▸ hf'.symm) (hno b hb)
  · obtain ⟨f, hf, hfe⟩ := h
    rcases hrange f a ha hfe.symm with ⟨a', rfl⟩ | ⟨f', hf', -⟩
    · refine ⟨a', ?_, hinj _ _ (endParam_mem_Icc _) ha ((hend a').trans hfe)⟩
      rw [hmate] at hf
      simpa using hf
    · rw [hf] at hf'
      simp at hf'

end PieceData

end Canon.MarkedSurface
