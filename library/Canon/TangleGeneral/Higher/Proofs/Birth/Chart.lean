import Canon.Lemmas.Bordism.Higher.BoxImage
import Canon.Lemmas.Bordism.Higher.StrSimplex
import Canon.Lemmas.CobordismGeneral.Sites.AxisFunction
import Canon.TangleGeneral.Higher.Proofs.Morse.Centred

/-!
# Families with an aligned birth chart

An aligned birth chart of a family of tangles of dimension `n + 1` parametrises every member
smoothly by an open set of coordinates.  The last time is the restriction of a function on all
coordinates with a fold along the axis `p`, and the last horizontal coordinates with a time read
the coordinates up to `p`, moved along the axis.  So the horizontal points of a member lie on the
axis, over the critical points of the profile, whose derivative is strictly convex: among them is
at most one birth.

## Main definitions

* `TangleGeneral.Higher.IsBirthChart p M dom φ F sh`: an aligned birth chart.

## Main results

* `TangleGeneral.Higher.IsBirthChart.preimage`, `IsBirthChart.inter_box`: naturality.
* `TangleGeneral.Higher.IsBirthChart.critical_iff`: the horizontal points.
* `TangleGeneral.Higher.IsBirthChart.strictMono_deriv_deriv`: at most one degenerate one.
-/

open Set Filter HigherBord
open CobordismGeneral (IsAxisFunction axisRestriction)
open scoped ContDiff Topology

noncomputable section

-- The forms are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l m : ℕ} {p : Fin (n + 1)}

/-- **An aligned birth chart with axis `p`** of the members of a family, with the shift of the
rows along the axis. -/
structure IsBirthChart (p : Fin (n + 1)) (M : Set (Total 0 (k + (n + 1)) l))
    (dom : Set ((Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)))
    (φ : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ)
    (F : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ)
    (sh : ℝ × (Fin (l + 1) → ℝ) → Fin (n + 1) → ℝ) : Prop where
  /-- The domain is open. -/
  isOpen : IsOpen dom
  /-- The parametrisation is smooth. -/
  contDiffOn : ContDiffOn ℝ ∞ φ dom
  /-- It is an immersion of each member. -/
  injective_fderiv : ∀ q ∈ dom, Function.Injective (fderiv ℝ (fun x ↦ φ (x, (q : _ × _).2)) q.1)
  /-- It is injective on each member. -/
  injOn : InjOn (fun q ↦ (φ q, q.2)) dom
  /-- Its values are the points of the members. -/
  mem_iff : ∀ (y : Fin (k + (n + 1)) → ℝ) (s : ExtSimplex l),
    ((0 : Fin 0 → ℝ), y, s) ∈ M ↔ ∃ x, (x, s.1) ∈ dom ∧ φ (x, s.1) = y
  /-- The height is smooth on all coordinates. -/
  contDiff_height : ContDiff ℝ ∞ F
  /-- It has a fold along the axis at every parameter. -/
  isAxisFunction : ∀ w, IsAxisFunction (fun x ↦ F (x, w)) p
  /-- The shift is smooth. -/
  contDiff_shift : ContDiff ℝ ∞ sh
  /-- The axis itself is not moved. -/
  shift_axis : ∀ z, sh z p = 0
  /-- The height gives the last time. -/
  last_eq : ∀ q ∈ dom, φ q (Fin.last (k + n)) = F q
  /-- The last horizontal coordinates with a time are the coordinates up to the axis, moved. -/
  row_eq : ∀ q ∈ dom, ∀ i : Fin (n + 1), ∀ (_ : i ≤ p) (_ : (p : ℕ) + 1 ≤ n + i),
    φ q ⟨k + n + i - ((p : ℕ) + 1), by omega⟩ = q.1 i + sh (q.1 p, q.2) i

namespace IsBirthChart

variable {M : Set (Total 0 (k + (n + 1)) l)} {dom : Set ((Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ))}
  {φ : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}
  {F : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ}
  {sh : ℝ × (Fin (l + 1) → ℝ) → Fin (n + 1) → ℝ} (h : IsBirthChart p M dom φ F sh)
include h

/-- Charts pull back along maps of extended simplices. -/
theorem preimage (f : Fin (m + 1) → Fin (l + 1)) :
    IsBirthChart p (Total.map f ⁻¹' M)
      ((fun q ↦ (q.1, ExtSimplex.pushforward f q.2)) ⁻¹' dom)
      (fun q ↦ φ (q.1, ExtSimplex.pushforward f q.2))
      (fun q ↦ F (q.1, ExtSimplex.pushforward f q.2))
      (fun z ↦ sh (z.1, ExtSimplex.pushforward f z.2)) := by
  have hL : ContDiff ℝ ∞ fun q : (Fin (n + 1) → ℝ) × (Fin (m + 1) → ℝ) ↦
      (q.1, ExtSimplex.pushforward f q.2) :=
    contDiff_fst.prodMk ((ExtSimplex.pushforward f).contDiff.comp contDiff_snd)
  exact
    { isOpen := h.isOpen.preimage hL.continuous
      contDiffOn := h.contDiffOn.comp hL.contDiffOn (mapsTo_preimage _ _)
      injective_fderiv := fun q hq ↦ h.injective_fderiv _ hq
      injOn := fun q hq q' hq' he ↦ by
        obtain ⟨hφ, hs⟩ := Prod.mk.inj he
        have := h.injOn hq hq' (Prod.ext hφ (congrArg (ExtSimplex.pushforward f) hs))
        exact Prod.ext (Prod.mk.inj this).1 hs
      mem_iff := fun y s ↦ h.mem_iff y (ExtSimplex.map f s)
      contDiff_height := h.contDiff_height.comp hL
      isAxisFunction := fun w ↦ h.isAxisFunction (ExtSimplex.pushforward f w)
      contDiff_shift := h.contDiff_shift.comp
        (contDiff_fst.prodMk ((ExtSimplex.pushforward f).contDiff.comp contDiff_snd))
      shift_axis := fun z ↦ h.shift_axis _
      last_eq := fun q hq ↦ h.last_eq _ hq
      row_eq := fun q hq i hi hi' ↦ h.row_eq _ hq i hi hi' }

/-- Charts restrict to boxes. -/
theorem inter_box {K : Fin (k + (n + 1)) → ℕ} (I : ∀ i, IntSimplex (K i) l) :
    ∃ dom', dom' ⊆ dom ∧ IsBirthChart p (M ∩ Prod.snd ⁻¹' boxFamily I) dom' φ F sh := by
  obtain ⟨W, hWo, hW⟩ := exists_isOpen_ambient_box 0 I
  let a : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → HigherBord.Ambient 0 (k + (n + 1)) l :=
    fun q ↦ ((0 : Fin 0 → ℝ), φ q, q.2)
  have ha : ContinuousOn a dom :=
    continuousOn_const.prodMk (h.contDiffOn.continuousOn.prodMk continuousOn_snd)
  refine ⟨dom ∩ a ⁻¹' W, inter_subset_left, ha.isOpen_inter_preimage h.isOpen hWo,
    h.contDiffOn.mono inter_subset_left, fun q hq ↦ h.injective_fderiv q hq.1,
    h.injOn.mono inter_subset_left, fun y s ↦ ⟨fun ⟨hy, hb⟩ ↦ ?_, fun ⟨x, hx, he⟩ ↦ ?_⟩,
    h.contDiff_height, h.isAxisFunction, h.contDiff_shift, h.shift_axis,
    fun q hq ↦ h.last_eq q hq.1, fun q hq ↦ h.row_eq q hq.1⟩
  · obtain ⟨x, hx, he⟩ := (h.mem_iff y s).1 hy
    refine ⟨x, ⟨hx, ?_⟩, he⟩
    show a (x, s.1) ∈ W
    simpa [a, he, Total.toAmbient] using (hW ((0 : Fin 0 → ℝ), y, s)).2 hb
  · refine ⟨(h.mem_iff y s).2 ⟨x, hx.1, he⟩, (hW ((0 : Fin 0 → ℝ), y, s)).1 ?_⟩
    have hxW : a (x, s.1) ∈ W := hx.2
    simpa [a, he, Total.toAmbient] using hxW

/-- **The horizontal points** lie on the axis, over the critical points of the profile. -/
theorem critical_iff (w : Fin (l + 1) → ℝ) {x : Fin (n + 1) → ℝ} :
    fderiv ℝ (fun y ↦ F (y, w)) x = 0 ↔
      x = Pi.single p (x p) ∧ deriv (axisRestriction (fun y ↦ F (y, w)) p) (x p) = 0 :=
  (h.isAxisFunction w).fderiv_eq_zero_iff
    ((h.contDiff_height.comp (contDiff_id.prodMk contDiff_const)).of_le
      (WithTop.coe_le_coe.2 le_top))

/-- **The second derivative of the profile increases**, so at most one horizontal point of a
member is degenerate. -/
theorem strictMono_deriv_deriv (w : Fin (l + 1) → ℝ) :
    StrictMono (deriv (deriv (axisRestriction (fun y ↦ F (y, w)) p))) :=
  strictMono_of_deriv_pos fun X ↦ by
    simpa [iteratedDeriv_eq_iterate] using (h.isAxisFunction w).third X

end IsBirthChart

end TangleGeneral.Higher
