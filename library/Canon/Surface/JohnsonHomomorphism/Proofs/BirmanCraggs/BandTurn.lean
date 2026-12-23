/-
The action of a twist on the classes of loops.
-/
import Canon.Surface.JohnsonHomomorphism.Proofs.BirmanCraggs.LoopClass
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Basic

/-!
# Twists and classes of loops

A band gives a map of the surface to `ℝ / ℤ` which turns once across it and is zero off it. A
twist adds to the turns of any map along a loop the number of crossings of the band, that is the
turns of this map, times the sign and times the turns of the map along the core.

## Main definitions

* `StableMappingClass.bandTurn b`: the map that turns once across the band.

## Main results

* `StableMappingClass.continuous_bandExtend`: functions on the strip, periodic and equal to an
  outside function near its ends, extend continuously;
* `StableMappingClass.winding_comp_twist`: the formula for twists.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace StableMappingClass

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- Points of a closed strip of a band form a closed set. -/
theorem isClosed_bandStrip [T2Space F] (b : Canon.SignedBand F) (a a' : ℝ) :
    IsClosed (b.band '' (univ ×ˢ Icc a a')) :=
  (b.isAnnularBand.isCompact_image a a').isClosed

/-- A periodic function on the strip which equals an outside function beyond `±a`, extended by
that function, is continuous if the outside function is continuous off the middle strip. -/
theorem continuous_bandExtend [T2Space F] (b : Canon.SignedBand F) {A : Type*}
    [TopologicalSpace A] {g : ℝ × ℝ → A} {o : F → A} (hg : Continuous g)
    (hp : ∀ x s, ∀ m : ℤ, g (x + m, s) = g (x, s)) {a : ℝ}
    (ho : ContinuousOn o (b.band '' (univ ×ˢ Icc (-a) a))ᶜ)
    (he : ∀ q : ℝ × ℝ, q.2 ∉ Icc (-a) a → g q = o (b.band q)) :
    Continuous (extend b.band g o) := by
  have hb := b.isAnnularBand
  have hfac := hb.factorsThrough (g := g) hp
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ range b.band
  · obtain ⟨q, rfl⟩ := hx
    rw [ContinuousAt, ← hb.isLocalDiffeomorph.isLocalHomeomorph.map_nhds_eq q,
      Filter.tendsto_map'_iff, hfac.extend_apply]
    refine (hg.tendsto q).congr fun p => (hfac.extend_apply o p).symm
  · set K := b.band '' (univ ×ˢ Icc (-a) a)
    have hK : Kᶜ ∈ 𝓝 x := (isClosed_bandStrip b _ _).isOpen_compl.mem_nhds
      fun h => hx (image_subset_range _ _ h)
    refine (ho.continuousAt hK).congr ?_
    filter_upwards [hK] with y hy
    by_cases hyr : y ∈ range b.band
    · obtain ⟨p, rfl⟩ := hyr
      rw [hfac.extend_apply]
      exact (he p fun h => hy ⟨p, ⟨mem_univ _, h⟩, rfl⟩).symm
    · rw [extend_apply' _ _ _ hyr]

variable [T2Space F] (b : Canon.SignedBand F)

/-- Beyond one half the step of a twist is an integer, so zero modulo one. -/
theorem coe_step_eq_zero {s : ℝ} (h : s ∉ Icc (-(1 / 2) : ℝ) (1 / 2)) :
    (Canon.Band.step s : AddCircle (1 : ℝ)) = 0 := by
  obtain ⟨m, hm⟩ := Canon.Band.exists_step_eq h
  exact (AddCircle.coe_eq_zero_iff 1).2 ⟨m, by simp [hm]⟩

/-- The map to `ℝ / ℤ` which turns once across the band and is zero off it. -/
def bandTurn : C(F, AddCircle (1 : ℝ)) :=
  ⟨extend b.band (fun q => (Canon.Band.step q.2 : AddCircle (1 : ℝ))) 0,
    continuous_bandExtend b
      ((AddCircle.continuous_mk' (1 : ℝ)).comp
        (Canon.Band.contDiff_step.continuous.comp continuous_snd))
      (fun _ _ _ => rfl) continuousOn_const fun _ h => coe_step_eq_zero h⟩

/-- The turning map in the band. -/
theorem bandTurn_band (q : ℝ × ℝ) :
    bandTurn b (b.band q) = (Canon.Band.step q.2 : AddCircle (1 : ℝ)) :=
  (b.isAnnularBand.factorsThrough
    (g := fun q => (Canon.Band.step q.2 : AddCircle (1 : ℝ))) fun _ _ _ => rfl).extend_apply 0 q

/-- The turning map off the band. -/
theorem bandTurn_of_notMem {x : F} (hx : x ∉ range b.band) : bandTurn b x = 0 :=
  extend_apply' (fun q : ℝ × ℝ => (Canon.Band.step q.2 : AddCircle (1 : ℝ)))
    (0 : F → AddCircle (1 : ℝ)) x hx

omit [T2Space F] in
/-- The core of a band as a loop. -/
theorem isLoop_core : IsLoop fun t => b.band (t, 0) :=
  ⟨b.isAnnularBand.contMDiff.continuous.comp (continuous_id.prodMk continuous_const),
    fun t => b.isAnnularBand.periodic t 0⟩

/-- A twist adds the crossings of the band, with its sign, times the turns along the core. -/
theorem winding_comp_twist [IsManifold (𝓡 2) ∞ F] (h : C(F, AddCircle (1 : ℝ))) {γ : ℝ → F}
    (hγ : IsLoop γ) :
    winding h (b.twist ∘ γ) = winding h γ +
      ((b.sign : ℤˣ) : ℤ) * winding h (fun t => b.band (t, 0)) * winding (bandTurn b) γ := by
  have hb := b.isAnnularBand
  set ε : ℤ := ((b.sign : ℤˣ) : ℤ)
  set m := winding h fun t => b.band (t, 0)
  let T : C(F, F) := ⟨b.twist, b.twist.contMDiff.continuous⟩
  -- the lift over the strip
  obtain ⟨H, hH, hHl⟩ := Canon.exists_addCircle_lift (h.continuous.comp hb.contMDiff.continuous)
  have hper : ∀ x s, H (x + 1, s) = H (x, s) + m := by
    intro x s
    have h1 := Canon.lift_sub_eq (θ := fun q : ℝ × ℝ => H (q.1 + 1, q.2)) (η := H) (by fun_prop) hH
      (fun q => by rw [hHl, hHl]; exact congrArg h (hb.periodic q.1 q.2)) (x, s) (0, 0)
    have h2 := cast_winding_eq_of_lift (isLoop_core b) (θ := fun t => H (t, 0)) (by fun_prop)
      fun t => hHl (t, 0)
    simp only [zero_add] at h1
    linarith
  have hperz : ∀ x s, ∀ k : ℤ, H (x + k, s) = H (x, s) + k * m := by
    intro x s k
    induction k with
    | zero => simp
    | succ j ih =>
      push_cast at ih ⊢
      rw [← add_assoc, hper, ih]
      ring
    | pred j ih =>
      have := hper (x + ((-(j : ℤ) - 1 : ℤ) : ℝ)) s
      push_cast at ih this ⊢
      rw [show x + (-(j : ℝ) - 1) + 1 = x + -(j : ℝ) by ring, ih] at this
      linarith
  let g : ℝ × ℝ → ℝ := fun q =>
    H (q.1 + ε * Canon.Band.step q.2, q.2) - H q - (ε * m : ℤ) * Canon.Band.step q.2
  have hgc : Continuous g := by
    have := Canon.Band.contDiff_step.continuous
    fun_prop
  have hgp : ∀ x s, ∀ k : ℤ, g (x + k, s) = g (x, s) := fun x s k => by
    simp only [g, hperz]
    rw [show x + (k : ℝ) + ε * Canon.Band.step s = x + ε * Canon.Band.step s + k by ring, hperz]
    ring
  have hR : Continuous (extend b.band g 0) := continuous_bandExtend b hgc hgp
    (o := fun _ => (0 : ℝ)) continuousOn_const (a := 1 / 2) fun q hq => by
      obtain ⟨j, hj⟩ := Canon.Band.exists_step_eq hq
      simp only [g, hj]
      rw [show (ε : ℝ) * j = ((ε * j : ℤ) : ℝ) by push_cast; ring, hperz]
      push_cast
      ring
  -- the difference after and before the twist has a lift
  have hl : ∀ x, (((extend b.band g 0 : F → ℝ) x : ℝ) : AddCircle (1 : ℝ)) =
      (h.comp T + -h + -((ε * m) • bandTurn b)) x := by
    intro x
    show _ = h (b.twist x) + -h x + -((ε * m) • bandTurn b x)
    by_cases hx : x ∈ range b.band
    · obtain ⟨q, rfl⟩ := hx
      rw [(hb.factorsThrough hgp).extend_apply,
        show b.twist (b.band q) = b.band (Canon.Band.shear ε q) from Canon.Band.twist_apply hb ε q,
        bandTurn_band, ← AddCircle.coe_zsmul, zsmul_eq_mul]
      simp only [g, AddCircle.coe_add, AddCircle.coe_neg, hHl, sub_eq_add_neg, comp_apply]
      rfl
    · rw [extend_apply' _ _ _ hx, bandTurn_of_notMem b hx,
        show b.twist x = x from Canon.Band.twist_of_notMem hx ε]
      simp
  have e := winding_eq_zero_of_lift hγ _ hR hl
  rw [← loopClass_apply hγ, map_add, map_add, map_neg, map_neg, map_zsmul, smul_eq_mul] at e
  simp only [loopClass_apply] at e
  change winding h (b.twist ∘ γ) + -winding h γ + -(ε * m * winding (bandTurn b) γ) = 0 at e
  linarith

end StableMappingClass
