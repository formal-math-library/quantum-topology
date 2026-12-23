import Canon.CobordismGeneral.Generation.Proofs.Legs.MorseSqueeze.Directions
import Canon.Lemmas.CobordismGeneral.Sites.SaddleBox
import Canon.Lemmas.CobordismGeneral.Sites.SaddleRegions
import Canon.TangleGeneral.Higher.Proofs.Morse.Squeeze.Regular
import Canon.TangleGeneral.Higher.Proofs.Morse.Squeeze.Saddle
import Mathlib.Analysis.Convex.Deriv

/-!
# Margins exist where the member has a Morse form

At one parameter let the member over the closed box be parametrised by coordinates in which the
last time is the restriction of a function on all coordinates with Morse forms of index `j` as
Hessians and, below the top index, the first `j` coordinates are the last `j` horizontal ones.
Then the signed height is a saddle, fold points are least along the other coordinates, and small
factors of the rows, and then of the window, are allowed.

## Main definitions

* `TangleGeneral.Higher.IsFormAt`: the coordinates at one parameter about a horizontal point.

## Main results

* `TangleGeneral.Higher.IsFormAt.exists_isLowInside`: a factor of the rows.
* `TangleGeneral.Higher.IsFormAt.exists_window`: after it a factor of the window.
-/

open Set Filter Metric HigherBord
open CobordismGeneral (splitCoords)
open CobordismGeneral.Generation (morseForms rowCount rowCount_le kernelSign morseStart
  isCoordSaddle_kernelSign_mul kernelSign_mul_self)
open scoped ContDiff Topology

noncomputable section

-- The forms are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l j : ℕ} {K : Fin (k + n + 1) → ℕ}

/-- **A Morse form at one parameter**: coordinates of points of the member, covering it over the
closed box, with a function of all coordinates, about a horizontal point. -/
structure IsFormAt (σ : PBordSimplex 0 (n + 1) (k + n + 1) K l) (j : ℕ)
    (lo hi c : ExtSimplex l → Fin (k + n + 1) → ℝ) (s : ExtSimplex l)
    (dom : Set (Fin (n + 1) → ℝ)) (φ : (Fin (n + 1) → ℝ) → Fin (k + n + 1) → ℝ)
    (F : (Fin (n + 1) → ℝ) → ℝ) : Prop where
  /-- The domain is open. -/
  isOpen : IsOpen dom
  /-- The parametrisation is smooth. -/
  contDiffOn : ContDiffOn ℝ ∞ φ dom
  /-- Its values are points of the member. -/
  mem : ∀ p ∈ dom, ((0 : Fin 0 → ℝ), φ p, s) ∈ σ.M
  /-- They cover the member over the closed box. -/
  covers : ∀ x ∈ σ.M, x.2.2 = s → (∀ i, x.2.1 i ∈ Icc (lo s i) (hi s i)) →
    ∃ p ∈ dom, φ p = x.2.1
  /-- The height is smooth on all coordinates. -/
  contDiff_height : ContDiff ℝ ∞ F
  /-- Its Hessians are negative on the first `j` coordinates and positive on the others. -/
  mem_morseForms : ∀ p, fderiv ℝ (fderiv ℝ F) p ∈ morseForms j
  /-- It gives the last time. -/
  last_eq : ∀ p ∈ dom, φ p (Fin.last (k + n)) = F p
  /-- Below the top index the first coordinates are the last horizontal ones. -/
  row_eq : ∀ p ∈ dom, ∀ (_ : j ≤ n) (i : Fin j),
    φ p ⟨k + n - j + i, by omega⟩ = p ⟨i, by omega⟩
  /-- The centre is in the closed box. -/
  centre_mem_Icc : ∀ i, c s i ∈ Icc (lo s i) (hi s i)
  /-- It is a point of the member. -/
  centre_mem : ((0 : Fin 0 → ℝ), c s, s) ∈ σ.M
  /-- It is horizontal. -/
  horizontal : ∀ v ∈ verticalSpace σ.M ((0 : Fin 0 → ℝ), c s, s), v.2 (Fin.last (k + n)) = 0

variable {σ : PBordSimplex 0 (n + 1) (k + n + 1) K l}
  {lo hi c : ExtSimplex l → Fin (k + n + 1) → ℝ} {s : ExtSimplex l}
  {dom : Set (Fin (n + 1) → ℝ)} {φ : (Fin (n + 1) → ℝ) → Fin (k + n + 1) → ℝ}
  {F : (Fin (n + 1) → ℝ) → ℝ}

/-- The signed height in the rows and the other coordinates. -/
abbrev signedHeight (F : (Fin (n + 1) → ℝ) → ℝ) (j : ℕ) :
    (Fin (rowCount n j) → ℝ) × (Fin (n + 1 - rowCount n j) → ℝ) → ℝ :=
  fun u ↦ kernelSign n j * F ((splitCoords (rowCount_le n j)).symm u)

namespace IsFormAt

variable (h : IsFormAt σ j lo hi c s dom φ F)
include h

/-- The velocities of the coordinates are vertical. -/
theorem velocity_mem {p : Fin (n + 1) → ℝ} (hp : p ∈ dom) (v : Fin (n + 1) → ℝ) :
    ((0 : Fin 0 → ℝ), fderiv ℝ φ p v) ∈ verticalSpace σ.M ((0 : Fin 0 → ℝ), φ p, s) := by
  have hline : HasDerivAt (fun t : ℝ ↦ p + t • v) v 0 :=
    (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const v :
      HasDerivAt (fun t : ℝ ↦ t • v) v 0).const_add p
  have hd : HasDerivAt (fun t : ℝ ↦ φ (p + t • v)) (fderiv ℝ φ p v) 0 :=
    ((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hp)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  show (((0 : Fin 0 → ℝ), fderiv ℝ φ p v, 0) : HigherBord.Ambient 0 (k + n + 1) l) ∈
    tangentSpace _ _
  refine mem_tangentSpace_of_hasDerivAt ((hasDerivAt_const (0 : ℝ) (0 : Fin 0 → ℝ)).prodMk
    (hd.prodMk (hasDerivAt_const 0 s.1))) (by simp [Total.toAmbient]) ?_
  filter_upwards [hline.continuousAt.preimage_mem_nhds
    (h.isOpen.mem_nhds (by simpa using hp))] with t ht
  exact ⟨_, h.mem _ ht, rfl⟩

/-- The rows and the last time of a velocity. -/
theorem velocity_apply {p : Fin (n + 1) → ℝ} (hp : p ∈ dom) (v : Fin (n + 1) → ℝ) :
    fderiv ℝ φ p v (Fin.last (k + n)) = fderiv ℝ F p v ∧
      ∀ i : Fin (rowCount n j),
        fderiv ℝ φ p v ⟨k + n - rowCount n j + i, by have := rowCount_le n j; omega⟩ =
          v (Fin.castLE (rowCount_le n j) i) := by
  have hd := ((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hp)).differentiableAt
    (by simp)).hasFDerivAt
  have hcoord := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + n + 1) ↦ ℝ) i).hasFDerivAt.comp p hd
  refine ⟨DFunLike.congr_fun ((hcoord (Fin.last (k + n))).unique
    (((h.contDiff_height.differentiable (by simp)) p).hasFDerivAt.congr_of_eventuallyEq
      (eventually_of_mem (h.isOpen.mem_nhds hp) fun q hq ↦ h.last_eq q hq))) v, fun i ↦ ?_⟩
  have hj : j ≤ n := by
    by_contra hj
    have := i.2
    simp [rowCount, morseStart, if_neg hj] at this
  have hr : rowCount n j = j := by simp only [rowCount, morseStart, if_pos hj]; omega
  refine DFunLike.congr_fun ((hcoord _).unique
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ)
      (Fin.castLE (rowCount_le n j) i)).hasFDerivAt.congr_of_eventuallyEq
      (eventually_of_mem (h.isOpen.mem_nhds hp) fun q hq ↦ ?_))) v
  have e := h.row_eq q hq hj (Fin.cast hr i)
  simp only [Function.comp_apply, ContinuousLinearMap.proj_apply]
  convert e using 2 <;> exact Fin.ext (by simp [hr])

/-- The rows of a point are its first coordinates. -/
theorem row_apply {p : Fin (n + 1) → ℝ} (hp : p ∈ dom) (i : Fin (rowCount n j)) :
    φ p ⟨k + n - rowCount n j + i, by have := rowCount_le n j; omega⟩ =
      (splitCoords (rowCount_le n j) p).1 i := by
  have hj : j ≤ n := by
    by_contra hj
    have := i.2
    simp [rowCount, morseStart, if_neg hj] at this
  have hr : rowCount n j = j := by simp only [rowCount, morseStart, if_pos hj]; omega
  have e := h.row_eq p hp hj (Fin.cast hr i)
  rw [CobordismGeneral.splitCoords_fst]
  convert e using 2 <;> exact Fin.ext (by simp [hr])

/-- The centre is a critical point. -/
theorem exists_centre : ∃ p₀ ∈ dom, φ p₀ = c s ∧ fderiv ℝ F p₀ = 0 := by
  obtain ⟨p₀, hp₀, he⟩ := h.covers _ h.centre_mem rfl h.centre_mem_Icc
  refine ⟨p₀, hp₀, he, ContinuousLinearMap.ext fun v ↦ ?_⟩
  rw [← (h.velocity_apply hp₀ v).1]
  have hv := h.velocity_mem hp₀ v
  rw [he] at hv
  exact h.horizontal _ hv

/-- **The signed height is a saddle** about the coordinates of the centre. -/
theorem isSaddleFamily {p₀ : Fin (n + 1) → ℝ} (hcrit : fderiv ℝ F p₀ = 0) :
    IsSaddleFamily (fun z : Unit × _ ↦ signedHeight F j z.2)
      fun _ ↦ splitCoords (rowCount_le n j) p₀ := by
  set sp := splitCoords (rowCount_le n j)
  have hsad := isCoordSaddle_kernelSign_mul h.contDiff_height h.mem_morseForms
  have hG := hsad.isSaddleFun (rowCount_le n j)
  have hcont : Continuous (signedHeight F j) :=
    continuous_const.mul (h.contDiff_height.continuous.comp sp.symm.continuous)
  have h0 : fderiv ℝ (signedHeight F j) (sp p₀) = 0 := ContinuousLinearMap.ext fun z ↦ by
    show fderiv ℝ ((fun x ↦ kernelSign n j * F x) ∘ sp.symm) (sp p₀) z = 0
    rw [CobordismGeneral.IsCoordSaddle.fderiv_blocks (rowCount_le n j),
      fderiv_const_mul ((h.contDiff_height.differentiable (by simp)) p₀), hcrit]
    simp
  refine
    { continuous := hcont.comp continuous_snd
      continuous_centre := continuous_const
      strictConvex := fun _ p ↦ CobordismGeneral.strictConvexOn_of_tangent
        (fun q ↦ (fderiv ℝ (signedHeight F j) (p, q)).toLinearMap.comp (LinearMap.inr ℝ _ _))
        fun x y hne ↦ hG.lt_snd trivial trivial trivial hne
      concave := fun _ ↦ hG.concaveOn_fst trivial
      centre_min := fun _ q ↦ hG.le_of_partial_snd (mk_mem_prod trivial trivial)
        (fun w ↦ DFunLike.congr_fun h0 (0, w)) trivial
      lt_centre := fun _ p hne ↦ ?_ }
  have := hG.lt_fst (p := (sp p₀).1) (q := (sp p₀).2) trivial trivial trivial hne
  rw [show ((sp p₀).1, (sp p₀).2) = sp p₀ from rfl] at this
  rw [show fderiv ℝ (((fun x ↦ kernelSign n j * F x) ∘ sp.symm)) (sp p₀) = 0 from h0] at this
  simpa using this

/-- A point at which the member does not submerse from the first row on is least along the
other coordinates. -/
theorem isMin_of_not_surjects {p : Fin (n + 1) → ℝ} (hp : p ∈ dom)
    (hfold : ¬ SurjectsFrom σ.M ((0 : Fin 0 → ℝ), φ p, s) (firstRow (k + n) (rowCount n j)))
    (q : Fin (n + 1 - rowCount n j) → ℝ) :
    signedHeight F j (splitCoords (rowCount_le n j) p) ≤
      signedHeight F j ((splitCoords (rowCount_le n j) p).1, q) := by
  set sp := splitCoords (rowCount_le n j)
  have hε := left_ne_zero_of_mul_eq_one (kernelSign_mul_self n j)
  have hzero : ∀ y, fderiv ℝ F p (sp.symm (0, y)) = 0 := fun y ↦ by_contra fun hy ↦ hfold fun f ↦ by
    let a : Fin (rowCount n j) → ℝ := fun i ↦
      f ⟨⟨k + n - rowCount n j + i, by have := rowCount_le n j; omega⟩, Fin.mk_le_mk.2 (by omega)⟩
    set v := sp.symm (a, 0) + ((f ⟨Fin.last _, Fin.le_last _⟩ - fderiv ℝ F p (sp.symm (a, 0))) /
      fderiv ℝ F p (sp.symm (0, y))) • sp.symm (0, y) with hv
    refine ⟨_, h.velocity_mem hp v, fun b ↦ ?_⟩
    show fderiv ℝ φ p v b.1 = f b
    rcases eq_or_ne b.1 (Fin.last (k + n)) with hb | hb
    · rw [hb, (h.velocity_apply hp v).1, show f b = f ⟨Fin.last _, Fin.le_last _⟩ from
        congrArg f (Subtype.ext hb), hv, map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hy,
        add_sub_cancel]
    · have h₁ : k + n - rowCount n j ≤ (b.1 : ℕ) := b.2
      have h₂ : (b.1 : ℕ) < k + n := Fin.val_lt_last hb
      let i : Fin (rowCount n j) := ⟨b.1 - (k + n - rowCount n j), by omega⟩
      have hi : b.1 = ⟨k + n - rowCount n j + i, by have := rowCount_le n j; omega⟩ :=
        Fin.ext (show (b.1 : ℕ) = k + n - rowCount n j + (b.1 - (k + n - rowCount n j)) by omega)
      rw [hi, (h.velocity_apply hp v).2 i,
        ← CobordismGeneral.splitCoords_fst (rowCount_le n j) v i, hv, map_add, map_smul]
      simp only [sp, ContinuousLinearEquiv.apply_symm_apply, Prod.fst_add, Prod.smul_fst,
        Pi.add_apply, Pi.zero_apply, smul_zero, add_zero, a]
      exact congrArg f (Subtype.ext hi.symm)
  obtain ⟨p₀, -, -, hcrit⟩ := h.exists_centre
  refine (isCoordSaddle_kernelSign_mul h.contDiff_height h.mem_morseForms).isSaddleFun
    (rowCount_le n j) |>.le_of_partial_snd (x := ((sp p).1, (sp p).2))
      (mk_mem_prod trivial trivial) (fun w ↦ ?_) trivial
  rw [show ((sp p).1, (sp p).2) = sp p from rfl,
    CobordismGeneral.IsCoordSaddle.fderiv_blocks (rowCount_le n j),
    fderiv_const_mul ((h.contDiff_height.differentiable (by simp)) p)]
  simp [hzero, sp]

/-- **Small factors of the rows keep the low points inside.** -/
theorem exists_isLowInside {U : Set ((Fin (k + n + 1) → ℝ) × ExtSimplex l)} (hU : IsOpen U)
    (hcU : (c s, s) ∈ U) :
    ∃ α ∈ Ioo (0 : ℝ) 1,
      IsLowInside σ (rowCount n j) (kernelSign n j) c lo hi U s α 0 := by
  obtain ⟨p₀, hp₀, he, hcrit⟩ := h.exists_centre
  set sp := splitCoords (rowCount_le n j) with hsp
  let R : ℝ := 1 + ∑ i, (hi s i - lo s i)
  have hwidth : ∀ i, 0 ≤ hi s i - lo s i := fun i ↦
    sub_nonneg.2 ((h.centre_mem_Icc i).1.trans (h.centre_mem_Icc i).2)
  have hR : 0 < R := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ ↦ hwidth i)
  let V : Set (Unit × (Fin (rowCount n j) → ℝ) × (Fin (n + 1 - rowCount n j) → ℝ)) :=
    {z | sp.symm z.2 ∈ dom ∧ (φ (sp.symm z.2), s) ∈ U}
  have hV : IsOpen V :=
    ((h.contDiffOn.continuousOn.prodMk continuousOn_const).isOpen_inter_preimage h.isOpen
      hU).preimage (sp.symm.continuous.comp continuous_snd)
  obtain ⟨α, hα⟩ := (h.isSaddleFamily hcrit).exists_isRowMargin (R := fun _ ↦ R) hV
    (b := fun _ ↦ 0) (fun _ ↦ hR)
    (fun _ ↦ by simpa [V, sp, he] using And.intro hp₀ hcU) ()
  refine ⟨α, hα.1, fun x hx hxs hbox hrow hlast ↦ ?_⟩
  obtain ⟨p, hp, hpe⟩ := h.covers x hx hxs hbox
  have hmem : (sp p).1 ∈ closedBall (sp p₀).1 (α * R) := by
    refine mem_closedBall.2 ((dist_pi_le_iff (mul_nonneg hα.1.1.le hR.le)).2 fun i ↦ ?_)
    set a : Fin (k + n + 1) := ⟨k + n - rowCount n j + i, by have := rowCount_le n j; omega⟩
    have e₁ : (sp p).1 i = x.2.1 a := by rw [← h.row_apply hp i, hpe]
    have e₂ : (sp p₀).1 i = c s a := by rw [← h.row_apply hp₀ i, he]
    obtain ⟨h₁, h₂⟩ := hrow a (Fin.mk_le_mk.2 (by omega)) fun e ↦ by
      have := congrArg Fin.val e
      simp only [a, Fin.val_last] at this
      have hrn : rowCount n j ≤ n := Nat.sub_le _ _
      omega
    obtain ⟨h₃, h₄⟩ := h.centre_mem_Icc a
    have hwa : hi s a - lo s a ≤ R := (Finset.single_le_sum (fun i _ ↦ hwidth i)
      (Finset.mem_univ a)).trans (le_add_of_nonneg_left zero_le_one)
    rw [Real.dist_eq, e₁, e₂, abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hwa hα.1.1.le, hα.1.1]
  have hF : signedHeight F j ((sp p).1, (sp p).2) ≤
      signedHeight F j (sp p₀) + 0 * ((0 : ℝ) - signedHeight F j (sp p₀)) := by
    simp only [signedHeight, hsp, Prod.mk.eta, ContinuousLinearEquiv.symm_apply_apply, zero_mul,
      add_zero, ← h.last_eq p hp, ← h.last_eq p₀ hp₀, hpe, he]
    simpa [hxs] using hlast
  have hin := ((h.isSaddleFamily hcrit).mem_of_le (s := ()) hα.2 hmem hF).2
  simpa [sp, hpe, hxs] using hin

/-- **After a factor of the rows there is a factor of the window.** -/
theorem exists_window {U : Set ((Fin (k + n + 1) → ℝ) × ExtSimplex l)} (hU : IsOpen U)
    (hlo : Continuous lo) (hhi : Continuous hi) (hc : Continuous c)
    (hin : ∀ i s, (σ.I i).a 0 s < lo s i ∧ hi s i < (σ.I i).b (Fin.last (K i)) s)
    (hlast : c s (Fin.last (k + n)) ∈ Ioo (lo s (Fin.last (k + n))) (hi s (Fin.last (k + n))))
    {g : ExtSimplex l → Fin (k + n + 1) → ℝ} (hg : ∀ i, 0 < g s i) {α : ℝ} (hα : 0 < α)
    (hlow : IsLowInside σ (rowCount n j) (kernelSign n j) c lo hi U s α 0) :
    ∃ β ∈ Ioo (0 : ℝ) 1, IsLowInside σ (rowCount n j) (kernelSign n j) c lo hi U s α β ∧
      IsNarrowFold σ (rowCount n j) (kernelSign n j) c lo hi g s α β := by
  obtain ⟨p₀, hp₀, he, hcrit⟩ := h.exists_centre
  set sp := splitCoords (rowCount_le n j) with hsp
  have hsad := h.isSaddleFamily hcrit
  obtain ⟨g₀, hg₀, hg₀le⟩ : ∃ g₀ > 0, ∀ i, g₀ ≤ g s i :=
    ⟨Finset.univ.inf' Finset.univ_nonempty (g s), (Finset.lt_inf'_iff _).2 fun i _ ↦ hg i,
      fun i ↦ Finset.inf'_le _ (Finset.mem_univ i)⟩
  obtain ⟨α₀, hα₀⟩ := hsad.exists_isRowMargin (V := univ) (R := fun _ ↦ 1) (b := fun _ ↦ 0)
    isOpen_univ (fun _ ↦ one_pos) (fun _ ↦ trivial) ()
  obtain ⟨β₀, hβ₀⟩ := hsad.exists_isWindowMargin (g := fun _ ↦ α * g₀ / α₀)
    (a := fun _ ↦ lowerEnd (kernelSign n j) lo hi s) isOpen_univ continuous_const
    (fun _ ↦ one_pos) continuous_const (fun _ ↦ div_pos (mul_pos hα hg₀) hα₀.1.1) hα₀
  have hev := (Continuous.continuousAt (x := (0 : ℝ)) (f := fun β ↦ (s, α, β)) (by fun_prop)
    ).eventually (eventually_isLowInside hlo hhi hc hin hU hlow)
  obtain ⟨β, hβU, hβ⟩ := ((hev.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
    (Ioo_mem_nhdsGT hβ₀.1.1)).exists
  refine ⟨β, ⟨hβ.1, hβ.2.trans hβ₀.1.2⟩, hβU,
    IsNarrowFold.mono (β := β₀) (fun x hx hxs hbox hfold hlev i hi₁ hi₂ ↦ ?_) hβ.2.le
      ⟨hlast.1.le, hlast.2.le⟩⟩
  obtain ⟨p, hp, hpe⟩ := h.covers x hx hxs hbox
  obtain ⟨x₀, y, t⟩ := x
  obtain rfl : x₀ = 0 := Subsingleton.elim _ _
  obtain rfl : t = s := hxs
  obtain rfl : φ p = y := hpe
  have hε := left_ne_zero_of_mul_eq_one (kernelSign_mul_self n j)
  have hlow' : lowerEnd (kernelSign n j) lo hi t ≤ signedHeight F j (sp p₀) := by
    simp only [signedHeight, hsp, ContinuousLinearEquiv.symm_apply_apply, ← h.last_eq p₀ hp₀, he]
    rcases le_total 0 (kernelSign n j) with hs | hs
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hlast.1.le hs)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hlast.2.le hs)
  have hd := hsad.dist_lt_of_isMin (s := ()) hβ₀
    (mul_pos hα₀.1.1 (div_pos (mul_pos hα hg₀) hα₀.1.1)) hlow'
    (p := (sp p).1) (q := (sp p).2) (h.isMin_of_not_surjects hp hfold _)
    (by
      simp only [signedHeight, hsp, Prod.mk.eta, ContinuousLinearEquiv.symm_apply_apply,
        ← h.last_eq p hp, ← h.last_eq p₀ hp₀, he]
      exact hlev)
  rw [mul_div_cancel₀ _ hα₀.1.1.ne'] at hd
  have h₁ : k + n - rowCount n j ≤ (i : ℕ) := hi₁
  have h₂ : (i : ℕ) < k + n := Fin.val_lt_last hi₂
  let r : Fin (rowCount n j) := ⟨i - (k + n - rowCount n j), by omega⟩
  have hr : i = ⟨k + n - rowCount n j + r, by have := rowCount_le n j; omega⟩ :=
    Fin.ext (show (i : ℕ) = k + n - rowCount n j + (i - (k + n - rowCount n j)) by omega)
  have hle := (dist_le_pi_dist (sp p).1 (sp p₀).1 r).trans_lt hd
  rw [Real.dist_eq, ← h.row_apply hp r, ← h.row_apply hp₀ r, ← hr, he] at hle
  exact hle.trans_le (mul_le_mul_of_nonneg_left (hg₀le i) hα.le)

end IsFormAt

end TangleGeneral.Higher
