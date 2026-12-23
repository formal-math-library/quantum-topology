import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.PieceLift

/-!
# Systems of pieces that move with time

Pieces that depend smoothly on a time and form a system at each time, mated ends being joined by
changes of parameter that do not depend on the time. An affine change of parameter near the ends
keeps these properties.

## Main definitions

* `Canon.MarkedSurface.PieceFamily`, `Canon.MarkedSurface.PieceFamily.stage`;
* `Canon.MarkedSurface.PieceFamily.IsSystem`.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- Pieces moving with time, with the ends that continue one another. -/
structure PieceFamily (S : MarkedSurface) (ι : Type) where
  /-- The paths at each time. -/
  path : ℝ → ι → ℝ → S.carrier
  /-- The end that continues a given end. -/
  mate : ι × Bool → Option (ι × Bool)
  /-- Continuation is symmetric. -/
  mate_symm : ∀ ⦃e e'⦄, mate e = some e' → mate e' = some e
  /-- No end continues itself. -/
  mate_ne : ∀ e, mate e ≠ some e

namespace PieceFamily

variable {ι κ : Type} (F : PieceFamily S ι)

/-- The pieces at one time. -/
def stage (s : ℝ) : PieceData S ι := ⟨F.path s, F.mate, F.mate_symm, F.mate_ne⟩

@[simp] lemma stage_path (s : ℝ) : (F.stage s).path = F.path s := rfl

@[simp] lemma stage_mate (s : ℝ) : (F.stage s).mate = F.mate := rfl

/-- The change of parameter `u` carries the end `e` onto the end `e'` at every time, uniformly
near each time. -/
def IsGerm (e e' : ι × Bool) (u : ℝ → ℝ) : Prop :=
  (∀ᶠ x in 𝓝 (endParam e.2), ContDiffAt ℝ ∞ u x) ∧ u (endParam e.2) = endParam e'.2 ∧
    deriv u (endParam e.2) * (signOf e.2 * signOf e'.2) < 0 ∧
    ∀ s₀, ∀ᶠ z in 𝓝 (s₀, endParam e.2), F.path z.1 e'.1 (u z.2) = F.path z.1 e.1 z.2

/-- The pieces form a system at each time and move smoothly, mated ends smoothly up to a
neighbourhood and joined by changes of parameter independent of the time. -/
structure IsSystem : Prop where
  isSystem_stage : ∀ s, (F.stage s).IsSystem
  contMDiffOn : ∀ k, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞
    (fun z : ℝ × ℝ => F.path z.1 k z.2) (univ ×ˢ Icc 0 1)
  smooth_end : ∀ e e', F.mate e = some e' → ∀ s₀, ∀ᶠ z in 𝓝 (s₀, endParam e.2),
    ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ (fun y : ℝ × ℝ => F.path y.1 e.1 y.2) z
  exists_germ : ∀ e e', F.mate e = some e' → ∃ u, F.IsGerm e e' u

variable {F} {G : PieceFamily S κ} {g : κ × Bool → ι × Bool}

/-- Near each end the new path is, uniformly near each time, an affine change of parameter of the
path of an end of the old pieces, in the same direction. -/
def EndsAgree (G : PieceFamily S κ) (F : PieceFamily S ι) (g : κ × Bool → ι × Bool) : Prop :=
  ∀ a : κ × Bool, ∃ α β : ℝ, 0 < α * (signOf a.2 * signOf (g a).2) ∧
    α * endParam a.2 + β = endParam (g a).2 ∧
    ∀ s₀, ∀ᶠ z in 𝓝 (s₀, endParam a.2), G.path z.1 a.1 z.2 = F.path z.1 (g a).1 (α * z.2 + β)

lemma EndsAgree.stage (hA : EndsAgree G F g) (s : ℝ) :
    PieceData.EndsAgree (G.stage s) (F.stage s) g := fun a => by
  obtain ⟨α, β, hα, he, hev⟩ := hA a
  exact ⟨α, β, hα, he, ((Continuous.prodMk_right s).tendsto _).eventually (hev s)⟩

/-- A time slice of a change of parameter near an end. -/
lemma tendsto_affine (s₀ : ℝ) {α β x y : ℝ} (h : α * x + β = y) :
    Tendsto (fun z : ℝ × ℝ => (z.1, α * z.2 + β)) (𝓝 (s₀, x)) (𝓝 (s₀, y)) :=
  (by fun_prop : Continuous fun z : ℝ × ℝ => (z.1, α * z.2 + β)).tendsto' _ _ (by rw [h])

lemma IsSystem.smooth_end_of_agree (hF : F.IsSystem) (hA : EndsAgree G F g)
    (hmate : ∀ a, F.mate (g a) = (G.mate a).map g) {a a' : κ × Bool} (h : G.mate a = some a')
    (s₀ : ℝ) : ∀ᶠ z in 𝓝 (s₀, endParam a.2),
      ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ (fun y : ℝ × ℝ => G.path y.1 a.1 y.2) z := by
  obtain ⟨α, β, -, he, hev⟩ := hA a
  filter_upwards [(tendsto_affine s₀ he).eventually
    (hF.smooth_end (g a) (g a') (by simp [hmate, h]) s₀), eventually_eventually_nhds.2 (hev s₀)]
    with z hz hz'
  refine (ContMDiffAt.comp (f := fun y : ℝ × ℝ => (y.1, α * y.2 + β)) z hz
    ?_).congr_of_eventuallyEq hz'
  exact contMDiffAt_fst.prodMk (((contDiff_const.mul contDiff_id).add
    contDiff_const).contMDiff.contMDiffAt.comp z contMDiffAt_snd)

lemma IsSystem.exists_germ_of_agree (hF : F.IsSystem) (hA : EndsAgree G F g)
    (hmate : ∀ a, F.mate (g a) = (G.mate a).map g) {a a' : κ × Bool} (h : G.mate a = some a') :
    ∃ u, G.IsGerm a a' u := by
  obtain ⟨α, β, hα, he, hev⟩ := hA a
  obtain ⟨α', β', hα', he', hev'⟩ := hA a'
  obtain ⟨u, hu, hue, hud, huev⟩ := hF.exists_germ (g a) (g a') (by simp [hmate, h])
  obtain ⟨w, hsm, hw, hwd, hwu⟩ := exists_affine_germ hα he hα' he' hu hue hud
  refine ⟨w, hsm, hw, hwd, fun s₀ => ?_⟩
  have hwc : Tendsto (fun z : ℝ × ℝ => (z.1, w z.2)) (𝓝 (s₀, endParam a.2))
      (𝓝 (s₀, endParam a'.2)) :=
    (continuous_fst.tendsto _).prodMk_nhds (by
      simpa [ContinuousAt, hw, Function.comp_def] using
        (hsm.self_of_nhds.continuousAt.tendsto.comp (continuous_snd.tendsto (s₀, endParam a.2))))
  filter_upwards [hwc.eventually (hev' s₀), hev s₀, (tendsto_affine s₀ he).eventually (huev s₀)]
    with z h1 h2 h3
  rw [h1, h2, ← h3, hwu]

/-- An injective change of pieces, the same at all times. -/
theorem IsSystem.of_injective_lift (hF : F.IsSystem) (L : κ × ℝ → ι × ℝ)
    (g : κ × Bool → ι × Bool)
    (hreg : ∀ s k, IsRegularPath S (G.path s k))
    (hsmooth : ∀ k, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞
      (fun z : ℝ × ℝ => G.path z.1 k z.2) (univ ×ˢ Icc 0 1))
    (hA : EndsAgree G F g) (hmate : ∀ a, F.mate (g a) = (G.mate a).map g)
    (hL : ∀ a : κ × ℝ, a.2 ∈ Icc (0 : ℝ) 1 → (L a).2 ∈ Icc (0 : ℝ) 1 ∧ ∃ r : ℝ, r ≠ 0 ∧ ∀ s,
      (G.stage s).point a = (F.stage s).point (L a) ∧
        (G.stage s).velocity a = r • (F.stage s).velocity (L a))
    (hinj : ∀ a b : κ × ℝ, a.2 ∈ Icc (0 : ℝ) 1 → b.2 ∈ Icc (0 : ℝ) 1 → L a = L b → a = b)
    (hend : ∀ a, L (PieceData.endPlace a) = PieceData.endPlace (g a))
    (hrange : ∀ f : ι × Bool, ∀ a : κ × ℝ, a.2 ∈ Icc (0 : ℝ) 1 → L a = PieceData.endPlace f →
      (∃ a', g a' = f) ∨ ∃ f', F.mate f = some f' ∧
        ∀ b : κ × ℝ, b.2 ∈ Icc (0 : ℝ) 1 → L b ≠ PieceData.endPlace f')
    (hsurj : ∀ b : ι × ℝ, b.2 ∈ Icc (0 : ℝ) 1 →
      ∃ a : κ × ℝ, a.2 ∈ Icc (0 : ℝ) 1 ∧ ∀ s, (F.stage s).Same (L a) b) :
    G.IsSystem ∧ ∀ s, (G.stage s).image = (F.stage s).image ∧
      (G.stage s).doublePoints = (F.stage s).doublePoints := by
  have key : ∀ s, (G.stage s).IsSystem ∧ (G.stage s).image = (F.stage s).image ∧
      (G.stage s).doublePoints = (F.stage s).doublePoints := fun s =>
    (hF.isSystem_stage s).of_injective_lift L g (hreg s) (hA.stage s) hmate
      (fun a ha => ⟨(hL a ha).1, (hL a ha).2.elim fun r hr => ⟨(hr.2 s).1, r, hr.1, (hr.2 s).2⟩⟩)
      hinj hend hrange fun b hb => (hsurj b hb).imp fun a ha => ⟨ha.1, ha.2 s⟩
  exact ⟨⟨fun s => (key s).1, hsmooth, fun e e' h => hF.smooth_end_of_agree hA hmate h,
    fun e e' h => hF.exists_germ_of_agree hA hmate h⟩, fun s => (key s).2⟩

end PieceFamily

end Canon.MarkedSurface
