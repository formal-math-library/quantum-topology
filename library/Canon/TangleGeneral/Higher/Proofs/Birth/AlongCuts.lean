import Canon.TangleGeneral.Higher.Proofs.Birth.AlongBordism
import Canon.TangleGeneral.Higher.Proofs.Birth.Contract
import Canon.TangleGeneral.Higher.Proofs.Birth.FoldSet
import Canon.TangleGeneral.Higher.Proofs.Birth.Inflection

/-!
# The cuts of the axis and of the last time through the contraction along the axis

A contracted sheet has every value in the axis coordinate and the last time wherever its height
moves across the axis, so everywhere off the axis, and at a point of the axis the family has such
a value as soon as the contracted sheet has.  So where the fold over the new span and window
meets the new intervals only inside those of the family these two cuts hold at all scales, and
only the rows before the axis and the other horizontal directions
need margins.

## Main results

* `TangleGeneral.Higher.IsBirthChart.surjective_of_cut`: a chart over an interval of the family.
* `TangleGeneral.Higher.IsBirthChart.surjective_axis`: the two last coordinates of a chart.
* `TangleGeneral.Higher.alongCuts_of_rows`: **the cuts, given those before the axis.**
-/

open Set Function HigherBord
open CobordismGeneral (axisRestriction)
open scoped ContDiff

noncomputable section

-- The Hessians are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l : ℕ} {p : Fin (n + 1)} {K K' : Fin (k + (n + 1)) → ℕ}
  {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l} {M : Set (Total 0 (k + (n + 1)) l)}
  {dom : Set ((Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ))}
  {φ : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}
  {F : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ}
  {sh : ℝ × (Fin (l + 1) → ℝ) → Fin (n + 1) → ℝ}

namespace IsBirthChart

variable (h : IsBirthChart p M dom φ F sh) {x : Fin (n + 1) → ℝ} {s : ExtSimplex l}
include h

/-- Over an interval of the family a chart of a part has every value from its direction on. -/
theorem surjective_of_cut (hM : M ⊆ σ.M) (hx : (x, s.1) ∈ dom) {i : Fin (k + (n + 1))}
    {c : Fin (K i + 1)} (hc : φ (x, s.1) i ∈ Icc ((σ.I i).a c s) ((σ.I i).b c s)) :
    Surjective fun v (r : {r // i ≤ r}) ↦ fderiv ℝ φ (x, s.1) (v, 0) r.1 := by
  have hmem : ((0 : Fin 0 → ℝ), φ (x, s.1), s) ∈ σ.M := hM ((h.mem_iff _ s).2 ⟨x, hx, rfl⟩)
  obtain ⟨hxS, m, G, -, hG, -, honto⟩ := σ.cut_submersive i c _ hmem hc.1 hc.2
  intro u
  obtain ⟨e, he, hpe⟩ := honto (u, 0) ⟨trivial, Submodule.zero_mem _⟩
  obtain ⟨hp₁, hp₂⟩ := Prod.ext_iff.1 hpe
  have hv : e.2.1 ∈ verticalCoords σ.M ((0 : Fin 0 → ℝ), φ (x, s.1), s) := by
    refine ⟨(e.1, e.2.1), ?_, rfl⟩
    show ((e.1, e.2.1, 0) : HigherBord.Ambient 0 (k + (n + 1)) l) ∈ tangentSpace _ _
    rw [tangentSpace_eq_ker hG hxS,
      show ((e.1, e.2.1, 0) : HigherBord.Ambient 0 (k + (n + 1)) l) = e from
        Prod.ext rfl (Prod.ext rfl hp₂.symm)]
    exact he
  rw [h.verticalCoords_eq_range hM hx] at hv
  obtain ⟨v, hv⟩ := hv
  refine ⟨v, funext fun r ↦ ?_⟩
  show fderiv ℝ φ (x, s.1) (v, 0) r.1 = u r
  rw [← h.fderiv_slice (q := (x, s.1)) hx v]
  exact (congrFun hv r.1).trans (congrFun hp₁ r)

/-- The axis coordinate and the last time of the velocities. -/
theorem velocity_axis_last (hn : 1 ≤ n) (hx : (x, s.1) ∈ dom) (v : Fin (n + 1) → ℝ) :
    fderiv ℝ φ (x, s.1) (v, 0) (axisDir k n) = v p ∧
      fderiv ℝ φ (x, s.1) (v, 0) (Fin.last (k + n)) = fderiv ℝ (fun y ↦ F (y, s.1)) x v := by
  have hd := ((h.contDiffAt_slice hx).differentiableAt (by simp)).hasFDerivAt
  have hev := (Continuous.prodMk_left (X := Fin (n + 1) → ℝ) s.1).continuousAt.eventually
    (h.isOpen.mem_nhds hx)
  simp only [← h.fderiv_slice (q := (x, s.1)) hx]
  refine ⟨DFunLike.congr_fun ((hasFDerivAt_pi'.1 hd (axisDir k n)).unique
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) p).hasFDerivAt
      |>.congr_of_eventuallyEq (hev.mono fun y hy ↦ ?_))) v,
    DFunLike.congr_fun ((hasFDerivAt_pi'.1 hd (Fin.last (k + n))).unique
      (((h.contDiff_height.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)
        x).hasFDerivAt.congr_of_eventuallyEq (hev.mono fun y hy ↦ h.last_eq _ hy))) v⟩
  show φ (y, s.1) (axisDir k n) = y p
  rw [show axisDir k n = (⟨k + n + p - ((p : ℕ) + 1), by omega⟩ : Fin (k + (n + 1))) from
    Fin.ext (show k + n - 1 = k + n + (p : ℕ) - ((p : ℕ) + 1) by omega),
    h.axis_row hn (q := (y, s.1)) hy]

/-- Where the height moves across the axis a chart has every value of the axis coordinate and the
last time, and of the last time alone where it moves at all. -/
theorem surjective_axis (hn : 1 ≤ n) (hx : (x, s.1) ∈ dom) {i : Fin (k + (n + 1))}
    (hi : axisDir k n ≤ i)
    (hne : ∃ v, (i ≠ Fin.last (k + n) → v p = 0) ∧ fderiv ℝ (fun y ↦ F (y, s.1)) x v ≠ 0) :
    Surjective fun v (r : {r // i ≤ r}) ↦ fderiv ℝ φ (x, s.1) (v, 0) r.1 := by
  obtain ⟨v, hvp, hv⟩ := hne
  intro u
  let a : ℝ := if hi' : i ≤ axisDir k n then u ⟨axisDir k n, hi'⟩ else 0
  let e : Fin (n + 1) → ℝ := Pi.single p a
  let c := (u ⟨Fin.last (k + n), Fin.le_last i⟩ - fderiv ℝ (fun y ↦ F (y, s.1)) x e) /
    fderiv ℝ (fun y ↦ F (y, s.1)) x v
  refine ⟨e + c • v, funext fun ⟨r, hr⟩ ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := h.velocity_axis_last hn hx (e + c • v)
  rcases eq_or_ne r (Fin.last (k + n)) with rfl | hrl
  · refine h₂.trans ?_
    rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv, add_sub_cancel]
  · obtain rfl : r = axisDir k n := le_antisymm (le_axisDir hrl) (hi.trans hr)
    refine h₁.trans ?_
    have hil : i ≠ Fin.last (k + n) := fun e' ↦ hrl (le_antisymm (Fin.le_last _) (e' ▸ hr))
    simp [e, a, hr, hvp hil]

/-- At a point of the axis where a chart has every value from the axis coordinate or the last
time on, it is the last time alone and the profile moves. -/
theorem eq_last_of_surjective_single (hn : 1 ≤ n) {X : ℝ} (hx : (Pi.single p X, s.1) ∈ dom)
    {i : Fin (k + (n + 1))}
    (hs : Surjective fun v (r : {r // i ≤ r}) ↦ fderiv ℝ φ (Pi.single p X, s.1) (v, 0) r.1) :
    i = Fin.last (k + n) ∧ deriv (axisRestriction (fun y ↦ F (y, s.1)) p) X ≠ 0 := by
  have hd : ∀ v, fderiv ℝ (fun y ↦ F (y, s.1)) (Pi.single p X) v =
      v p * deriv (axisRestriction (fun y ↦ F (y, s.1)) p) X := fun v ↦
    (h.isAxisFunction s.1).fderiv_single
      ((h.contDiff_height.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)) X v
  obtain ⟨v, hv⟩ := hs fun r ↦ if r.1 = Fin.last (k + n) then 1 else 0
  obtain ⟨h₁, h₂⟩ := h.velocity_axis_last hn hx v
  have e := (congrFun hv ⟨Fin.last (k + n), Fin.le_last i⟩).symm.trans (h₂.trans (hd v))
  simp only [if_true] at e
  refine ⟨by_contra fun hil ↦ ?_, fun h0 ↦ by simp [h0] at e⟩
  have e' := (congrFun hv ⟨axisDir k n, le_axisDir hil⟩).symm.trans h₁
  simp only [if_neg (axisDir_ne_last (by omega : 0 < n))] at e'
  simp [← e'] at e

end IsBirthChart

variable {J : ∀ i, IntSimplex (K' i) l} {ζ T : (Fin (l + 1) → ℝ) → ℝ}

/-- **The cuts of the contracted sheets hold once those before the axis do**, when the fold over
the new span and window meets the new intervals only inside those of the family. -/
theorem alongCuts_of_rows (hn : 1 ≤ n) (hζ : ContDiff ℝ ∞ ζ) (hT : ContDiff ℝ ∞ T)
    (hJ : ∀ i, axisDir k n ≤ i → ∀ (j : Fin (K' i + 1)) (s : ExtSimplex l) (X : ℝ),
      ∀ y ∈ foldPoints σ (X, s),
        X ∈ Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s) →
        y (Fin.last (k + n)) ∈
          Ioo ((J (Fin.last (k + n))).a 0 s) ((J (Fin.last (k + n))).b (Fin.last _) s) →
        y i ∈ Icc ((J i).a j s) ((J i).b j s) →
        ∃ c, y i ∈ Icc ((σ.I i).a c s) ((σ.I i).b c s))
    (hrows : ∀ M dom φ F sh, IsBirthChart (l := l) p M dom φ F sh → M ⊆ σ.M →
      ∀ x (s : ExtSimplex l) (i : Fin (k + (n + 1))) (j : Fin (K' i + 1)), i < axisDir k n →
        (x, s.1) ∈ alongDom p dom ζ T →
        (alongPoint p φ F (ζ s.1) (T s.1) (x, s.1), s) ∈ boxFamily J →
        alongPoint p φ F (ζ s.1) (T s.1) (x, s.1) i ∈
          Icc ((J i).a j s) ((J i).b j s) →
        Surjective fun v (r : {r // i ≤ r}) ↦ fderiv ℝ
          (fun q ↦ alongPoint p φ F (ζ q.2) (T q.2) q) (x, s.1) (v, 0) r.1) :
    AlongCuts p σ J ζ T := by
  intro M dom φ F sh h hM x s i j hx hbox hy
  rcases lt_or_ge i (axisDir k n) with hi | hi
  · exact hrows M dom φ F sh h hM x s i j hi hx hbox hy
  have hc := h.along hn hζ hT (M' := {z | ∃ u, (u, z.2.2.1) ∈ alongDom p dom ζ T ∧
    alongPoint p φ F (ζ z.2.2.1) (T z.2.2.1) (u, z.2.2.1) = z.2.1})
    fun _ _ ↦ Iff.rfl
  refine hc.surjective_axis hn hx hi (by_contra fun hne ↦ ?_)
  push Not at hne
  obtain ⟨X, rfl⟩ : ∃ X, x = Pi.single p X := ⟨x p, (hc.isAxisFunction s.1).eq_single
    ((hc.contDiff_height.comp (contDiff_id.prodMk contDiff_const)).of_le
      (WithTop.coe_le_coe.2 le_top)) fun v hv ↦ hne v fun _ ↦ hv⟩
  have hax : (Pi.single p X, s.1) ∈ dom := by simpa using hx.1
  have hval : alongPoint p φ F (ζ s.1) (T s.1) (Pi.single p X, s.1) i =
      φ (Pi.single p X, s.1) i := by
    rcases eq_or_ne i (Fin.last (k + n)) with rfl | hil
    · rw [h.last_eq _ hax]
      simp [alongPoint, axisForm, CobordismGeneral.Generation.axisCross_single]
    · obtain rfl : i = axisDir k n := le_antisymm (le_axisDir hil) hi
      rw [h.alongPoint_axisDir hn (q := (Pi.single p X, s.1)) hx, show axisDir k n =
          (⟨k + n + p - ((p : ℕ) + 1), by omega⟩ : Fin (k + (n + 1))) from
        Fin.ext (show k + n - 1 = k + n + (p : ℕ) - ((p : ℕ) + 1) by omega),
        h.axis_row hn hax]
  have hlast : alongPoint p φ F (ζ s.1) (T s.1) (Pi.single p X, s.1) (Fin.last (k + n)) =
      φ (Pi.single p X, s.1) (Fin.last (k + n)) := by
    rw [h.last_eq _ hax]
    simp [alongPoint, axisForm, CobordismGeneral.Generation.axisCross_single]
  have hfX : φ (Pi.single p X, s.1) (axisDir k n) = X := by
    rw [show axisDir k n = (⟨k + n + p - ((p : ℕ) + 1), by omega⟩ : Fin (k + (n + 1))) from
      Fin.ext (show k + n - 1 = k + n + (p : ℕ) - ((p : ℕ) + 1) by omega), h.axis_row hn hax]
    simp
  rw [hval] at hy
  obtain ⟨c, hc'⟩ := hJ i hi j s X _
    ⟨hM ((h.mem_iff _ s).2 ⟨_, hax, rfl⟩), h.isFoldTangent_single hn hM hax, hfX⟩
    (by simpa [h.alongPoint_axisDir hn (q := (Pi.single p X, s.1)) hx] using
      mem_Ioo.2 (hbox (axisDir k n)))
    (hlast ▸ mem_Ioo.2 (hbox (Fin.last (k + n)))) hy
  obtain ⟨rfl, h0⟩ := h.eq_last_of_surjective_single hn hax (h.surjective_of_cut hM hax hc')
  refine h0 ?_
  have e := (hc.isAxisFunction s.1).fderiv_single
    ((hc.contDiff_height.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)) X
    (Pi.single p 1)
  rw [hne _ fun e ↦ absurd rfl e, Pi.single_eq_same, one_mul] at e
  exact (congrArg (fun f ↦ deriv f X)
    (axisRestriction_contractHeight (F := F) (ζ := ζ) (t := T s.1) (s := s.1)).symm).trans e.symm

end TangleGeneral.Higher
