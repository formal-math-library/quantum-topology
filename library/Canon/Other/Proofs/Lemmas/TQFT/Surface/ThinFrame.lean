import Canon.Other.Proofs.Lemmas.Manifold.DiffeomorphOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.TQFT.Surface.CriticalBox

/-!
# Thin slabs around a critical level

A thin slab around the critical level of a standard function with one critical point is covered by
a window around the point and a product of a closed one-manifold, less a closed part, with the
interval. Two such coverings which are matched by a diffeomorphism of the one-manifolds give a
diffeomorphism of the slabs preserving the functions, up to the shift of the critical value.

## Main definitions

* `slabWindow`: the part of the square used by the slabs.
* `ThinFrame B L η`: the covering of the slab of half-width `η`.
* `ThinFrame.Matches F F' σ`: the diffeomorphism `σ` respects the two coverings.
* `ThinFrame.transfer F F' σ`: the map of slabs.

## Main results

* `ThinFrame.Matches.transfer_facts`: the map of slabs is a diffeomorphism preserving orientation
  and, up to the shift, the functions.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon.TQFT

variable {X Y : ClosedOrientedManifold 1} {W : Bordism X Y} {f : W.carrier → ℝ} {r σ τ : ℝ}
  {X' Y' : ClosedOrientedManifold 1} {W' : Bordism X' Y'} {f' : W'.carrier → ℝ}

/-- The window `|u| < 3 a`, `|v| < 4 a` of the square of half-side `r = 10 a`. -/
def slabWindow (r : ℝ) : Set (ℝ × ℝ) := {q | |q.1| < 3 * (r / 10) ∧ |q.2| < 4 * (r / 10)}

theorem isOpen_slabWindow (r : ℝ) : IsOpen (slabWindow r) :=
  (isOpen_lt continuous_fst.abs continuous_const).inter
    (isOpen_lt continuous_snd.abs continuous_const)

theorem slabWindow_subset {r : ℝ} (hr : 0 < r) : slabWindow r ⊆ Metric.ball 0 r := fun q hq =>
  mem_square_iff.2 ⟨by linarith [hq.1], by linarith [hq.2]⟩

/-- A covering of the slab `|f - f z| < η` by the window and a product `(L \ inner) × (-η, η)`,
the second coordinate being the value less `f z`. -/
structure ThinFrame (B : CriticalBox W f r σ τ) (L : ClosedOrientedManifold 1) (η : ℝ) where
  /-- The part of the one-manifold that only the window covers. -/
  inner : Set L.carrier
  /-- It is closed. -/
  isClosed_inner : IsClosed inner
  /-- The product map. -/
  toFun : L.carrier × ℝ → W.carrier
  /-- The second coordinate is the value less the critical one. -/
  apply_toFun : ∀ p ∈ innerᶜ ×ˢ Ioo (-η) η, f (toFun p) = f B.centre + p.2
  /-- It is injective. -/
  injOn : InjOn toFun (innerᶜ ×ˢ Ioo (-η) η)
  /-- It is a local diffeomorphism. -/
  isLocalDiffeomorphOn :
    IsLocalDiffeomorphOn ((𝓡 1).prod 𝓘(ℝ, ℝ)) (collarModel 1) ∞ toFun (innerᶜ ×ˢ Ioo (-η) η)
  /-- It preserves orientation. -/
  preserves : ∀ p ∈ innerᶜ ×ˢ Ioo (-η) η, PreservesOrientationAt
    (L.orientation.prod ManifoldOrientation.real) W.orientation toFun p
  /-- The window and the product cover the slab. -/
  cover : ∀ w, |f w - f B.centre| < η →
    w ∈ B.chart '' slabWindow r ∨ w ∈ toFun '' (innerᶜ ×ˢ Ioo (-η) η)

namespace ThinFrame

variable {B : CriticalBox W f r σ τ} {B' : CriticalBox W' f' r σ τ}
  {L L' : ClosedOrientedManifold 1} {η : ℝ}

/-- The source of the product map. -/
abbrev dom (F : ThinFrame B L η) : Set (L.carrier × ℝ) := F.innerᶜ ×ˢ Ioo (-η) η

theorem isOpen_dom (F : ThinFrame B L η) : IsOpen F.dom :=
  F.isClosed_inner.isOpen_compl.prod isOpen_Ioo

/-- The frame of a thinner slab. -/
def restrict (F : ThinFrame B L η) {η' : ℝ} (h : η' ≤ η) : ThinFrame B L η' where
  inner := F.inner
  isClosed_inner := F.isClosed_inner
  toFun := F.toFun
  apply_toFun p hp := F.apply_toFun p ⟨hp.1, Ioo_subset_Ioo (neg_le_neg h) h hp.2⟩
  injOn := F.injOn.mono (prod_mono Subset.rfl (Ioo_subset_Ioo (neg_le_neg h) h))
  isLocalDiffeomorphOn p :=
    F.isLocalDiffeomorphOn ⟨p.1, p.2.1, Ioo_subset_Ioo (neg_le_neg h) h p.2.2⟩
  preserves p hp := F.preserves p ⟨hp.1, Ioo_subset_Ioo (neg_le_neg h) h hp.2⟩
  cover w hw := by
    rcases F.cover w (hw.trans_le h) with hc | ⟨p, hp, rfl⟩
    · exact .inl hc
    · rw [F.apply_toFun p hp, add_sub_cancel_left, abs_lt] at hw
      exact .inr ⟨p, ⟨hp.1, hw⟩, rfl⟩

/-- A diffeomorphism of the one-manifolds respects the two coverings: it carries inner part to
inner part and the overlaps of window and product to each other, same coordinates in the window. -/
structure Matches (F : ThinFrame B L η) (F' : ThinFrame B' L' η)
    (s : L.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ L'.carrier) : Prop where
  /-- Orientation is preserved. -/
  preserves : IsOrientationPreserving L.orientation L'.orientation s
  /-- Inner parts correspond. -/
  mem_inner_iff : ∀ l, s l ∈ F'.inner ↔ l ∈ F.inner
  /-- Overlaps correspond. -/
  compat : ∀ q ∈ slabWindow r, ∀ p ∈ F.dom,
    F.toFun p = B.chart q ↔ F'.toFun (s p.1, p.2) = B'.chart q

theorem Matches.symm {F : ThinFrame B L η} {F' : ThinFrame B' L' η}
    {s : L.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ L'.carrier} (h : Matches F F' s) : Matches F' F s.symm where
  preserves := IsOrientationPreserving.symm_diffeomorph h.preserves
  mem_inner_iff l := by
    conv_rhs => rw [← s.apply_symm_apply l, h.mem_inner_iff]
  compat q hq p hp := by
    have := h.compat q hq (s.symm p.1, p.2)
      ⟨fun hc => hp.1 (s.apply_symm_apply p.1 ▸ (h.mem_inner_iff _).2 hc), hp.2⟩
    rw [Diffeomorph.apply_symm_apply] at this
    exact this.symm

/-- Matching passes to thinner slabs. -/
theorem Matches.restrict {F : ThinFrame B L η} {F' : ThinFrame B' L' η}
    {s : L.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ L'.carrier} (h : Matches F F' s) {η' : ℝ} (hη : η' ≤ η) :
    Matches (F.restrict hη) (F'.restrict hη) s where
  preserves := h.preserves
  mem_inner_iff := h.mem_inner_iff
  compat q hq p hp := h.compat q hq p ⟨hp.1, Ioo_subset_Ioo (neg_le_neg hη) hη hp.2⟩

open Classical in
/-- The map of slabs: the identity of coordinates in the windows, `s × id` in the products. -/
def transfer (F : ThinFrame B L η) (F' : ThinFrame B' L' η)
    (s : L.carrier → L'.carrier) (w : W.carrier) : W'.carrier :=
  if w ∈ B.chart '' slabWindow r then B'.chart (invFunOn B.chart (slabWindow r) w)
  else if h : ∃ p ∈ F.dom, F.toFun p = w then F'.toFun (s h.choose.1, h.choose.2)
  else B'.centre

variable {F : ThinFrame B L η} {F' : ThinFrame B' L' η}
  {s : L.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ L'.carrier}

theorem transfer_chart (F : ThinFrame B L η) (F' : ThinFrame B' L' η)
    (s : L.carrier → L'.carrier) {q : ℝ × ℝ} (hq : q ∈ slabWindow r) :
    transfer F F' s (B.chart q) = B'.chart q := by
  rw [transfer, if_pos (mem_image_of_mem _ hq),
    (B.injOn.mono (slabWindow_subset B.pos)).leftInvOn_invFunOn hq]

theorem Matches.transfer_toFun (h : Matches F F' s) {p : L.carrier × ℝ} (hp : p ∈ F.dom) :
    transfer F F' s (F.toFun p) = F'.toFun (s p.1, p.2) := by
  by_cases hw : F.toFun p ∈ B.chart '' slabWindow r
  · obtain ⟨q, hq, he⟩ := hw
    rw [← he, transfer_chart F F' s hq, (h.compat q hq p hp).1 he.symm]
  · have hex : ∃ p' ∈ F.dom, F.toFun p' = F.toFun p := ⟨p, hp, rfl⟩
    rw [transfer, if_neg hw, dif_pos hex]
    rw [F.injOn hex.choose_spec.1 hp hex.choose_spec.2]

theorem Matches.mem_dom (h : Matches F F' s) {p : L.carrier × ℝ} (hp : p ∈ F.dom) :
    (s p.1, p.2) ∈ F'.dom :=
  ⟨fun hc => hp.1 ((h.mem_inner_iff _).1 hc), hp.2⟩

/-- On the slab the map of slabs is a local diffeomorphism, preserves orientation and the values
less the critical ones, and the map in the other direction undoes it. -/
theorem Matches.transfer_facts (h : Matches F F' s) {w : W.carrier}
    (hw : |f w - f B.centre| < η) :
    f' (transfer F F' s w) - f' B'.centre = f w - f B.centre ∧
    transfer F' F s.symm (transfer F F' s w) = w ∧
    IsLocalDiffeomorphAt (collarModel 1) (collarModel 1) ∞ (transfer F F' s) w ∧
    PreservesOrientationAt W.orientation W'.orientation (transfer F F' s) w := by
  have hsub := slabWindow_subset B.pos
  rcases F.cover w hw with ⟨q, hq, rfl⟩ | ⟨p, hp, rfl⟩
  · have hev : transfer F F' s ∘ B.chart =ᶠ[𝓝 q] B'.chart :=
      eventually_of_mem ((isOpen_slabWindow r).mem_nhds hq) fun v hv => transfer_chart F F' s hv
    have hl : IsLocalDiffeomorphAt (collarModel 1) (collarModel 1) ∞ (transfer F F' s)
        (B.chart q) :=
      (B.isLocalDiffeomorphAt (hsub hq)).of_comp_right
        ((B'.isLocalDiffeomorphAt (hsub hq)).congr_of_eventuallyEq hev)
    refine ⟨?_, ?_, hl, ?_⟩
    · rw [transfer_chart F F' s hq, B'.apply_chart q (hsub hq), B.apply_chart q (hsub hq)]
      ring
    · rw [transfer_chart F F' s hq, transfer_chart F' F s.symm hq]
    · exact (show PreservesOrientationAt planeOrientation W.orientation B.chart q from
        B.preserves q (hsub hq)).of_comp_right
        ((show PreservesOrientationAt planeOrientation W'.orientation B'.chart q from
          B'.preserves q (hsub hq)).congr hev)
        (hl.mdifferentiableAt (by simp)) ((B.isLocalDiffeomorphAt (hsub hq)).mdifferentiableAt
          (by simp))
  · have hev : transfer F F' s ∘ F.toFun =ᶠ[𝓝 p] F'.toFun ∘ Prod.map s id :=
      eventually_of_mem (F.isOpen_dom.mem_nhds hp) fun v hv => h.transfer_toFun hv
    have hp' := h.mem_dom hp
    have hlF : IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) (collarModel 1) ∞ F.toFun p :=
      F.isLocalDiffeomorphOn ⟨p, hp⟩
    have hlF' : IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) (collarModel 1) ∞ F'.toFun
        (Prod.map s id p) := F'.isLocalDiffeomorphOn ⟨_, hp'⟩
    have hls : IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞
        (Prod.map s id) p :=
      (s.isLocalDiffeomorph p.1).prodMap
        ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph p.2)
    have hl : IsLocalDiffeomorphAt (collarModel 1) (collarModel 1) ∞ (transfer F F' s)
        (F.toFun p) :=
      hlF.of_comp_right ((hls.comp _ _ hlF').congr_of_eventuallyEq hev)
    refine ⟨?_, ?_, hl, ?_⟩
    · rw [h.transfer_toFun hp, F'.apply_toFun _ hp', F.apply_toFun p hp]
      ring
    · rw [h.transfer_toFun hp, h.symm.transfer_toFun hp', Diffeomorph.symm_apply_apply]
    · refine (F.preserves p hp).of_comp_right ?_ (hl.mdifferentiableAt (by simp))
        (hlF.mdifferentiableAt (by simp))
      refine (PreservesOrientationAt.comp (f := Prod.map s id) (g := F'.toFun)
        (F'.preserves _ hp') ?_ (hlF'.mdifferentiableAt (by simp))
        (hls.mdifferentiableAt (by simp))).congr hev
      exact (h.preserves.prodMap (isOrientationPreserving_id _) (s.mdifferentiable (by simp))
        mdifferentiable_id) p

end ThinFrame

end Canon.TQFT
