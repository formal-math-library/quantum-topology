import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SmoothingPoint
import Canon.Other.Proofs.Lemmas.Skein.WritheForm.Arcs
import Canon.Other.Proofs.Lemmas.Skein.WritheForm.Writhe

/-!
# The sum over directions at a Kauffman triple

The directions of a crossing that an A-smoothing continues lose one from the writhe there, those
that a B-smoothing continues gain one, and the other directions of the two smoothings have equal
writhes, so that they cancel in the skein relation at a square root `A` of `-1`.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein.WritheForm

open FrameParity

/-- The upper and the lower strand of the crossing. -/
def crossingArcs : Bool → ℝ → E3
  | false => fun w => modelPoint w 0 (bend (w ^ 2))
  | true => fun w => modelPoint 0 w 0

/-- The rays at the ends of the strands of the crossing. -/
def crossingEnds (b : Bool) (s : ℤˣ) : Fin 4 :=
  if b then (if s = 1 then 3 else 1) else (if s = 1 then 2 else 0)

/-- The side of an arc of a smoothing. -/
def side (b : Bool) : ℝ := if b then 1 else -1

lemma side_cases (b : Bool) : side b = 1 ∨ side b = -1 := by cases b <;> simp [side]

/-- The two arcs of the A-smoothing. -/
def arcsA (b : Bool) : ℝ → E3 := smoothingPoint (side b)

/-- The rays at the ends of the arcs of the A-smoothing. -/
def endsA (b : Bool) (s : ℤˣ) : Fin 4 :=
  if b then (if s = 1 then 2 else 1) else (if s = 1 then 3 else 0)

/-- The two arcs of the B-smoothing. -/
def arcsB (b : Bool) (w : ℝ) : E3 := flipSecond (arcsA b w)

/-- The rays at the ends of the arcs of the B-smoothing. -/
def endsB (b : Bool) (s : ℤˣ) : Fin 4 :=
  if b then (if s = 1 then 2 else 3) else (if s = 1 then 1 else 0)

lemma half_image : (fun w : ℝ => (w + 1) / 2) '' Ioo (-1) 1 = Ioo 0 1 := by
  ext u
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
  · exact fun hu => ⟨2 * u - 1, ⟨by linarith [hu.1], by linarith [hu.2]⟩, by ring⟩

lemma image_half {c : ℝ → E3} {α : ℝ → E3} (h : ∀ w, c w = α ((w + 1) / 2)) :
    c '' Ioo (-1) 1 = α '' Ioo 0 1 := by
  rw [← half_image, image_image]
  exact image_congr fun w _ => h w

/-- Beyond the middle the width of the smoothings is the distance from it. -/
lemma smoothingWidth_of_lt {t : ℝ} (ht : 3 / 4 < t) (s : ℤˣ) :
    smoothingWidth (((s : ℤ) : ℝ) * t) = t := by
  have h : |((s : ℤ) : ℝ) * t| = t := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp <;> linarith
  rw [smoothingWidth_of_half_le_abs (by rw [h]; linarith), h]

/-- A curve with a coordinate function equal to the parameter is regular. -/
lemma deriv_ne_zero_of_apply {c : ℝ → E3} (hc : ContDiff ℝ ∞ c) (ℓ : E3 →L[ℝ] ℝ)
    (h : ∀ w, ℓ (c w) = w) (w : ℝ) : deriv c w ≠ 0 := fun h0 => by
  have h1 := ℓ.hasFDerivAt.comp_hasDerivAt w ((hc.differentiable (by simp) w).hasDerivAt)
  rw [show (ℓ : E3 → ℝ) ∘ c = id from funext h, h0, map_zero] at h1
  exact one_ne_zero ((hasDerivAt_id w).unique h1)

lemma contDiff_arcsB (b : Bool) : ContDiff ℝ ∞ (arcsB b) := by
  have h := contDiff_euclidean.1 (contDiff_smoothingPoint (side b))
  exact contDiff_modelPoint (h 0) (h 1).neg (h 2)

theorem isArcPair_crossing : IsArcPair crossingModel crossingArcs crossingEnds where
  contDiff b := by
    have := contDiff_bend
    cases b <;> exact contDiff_modelPoint (by fun_prop) (by fun_prop) (by fun_prop)
  deriv_ne_zero b := by
    cases b
    · exact deriv_ne_zero_of_apply (contDiff_modelPoint contDiff_id contDiff_const
        (contDiff_bend.comp (contDiff_id.pow 2))) (EuclideanSpace.proj 0) fun _ => rfl
    · exact deriv_ne_zero_of_apply (contDiff_modelPoint contDiff_const contDiff_id contDiff_const)
        (EuclideanSpace.proj 1) fun _ => rfl
  injOn b b' x _ y _ h := by
    have h0 := congrArg (· 0) h
    have h1 := congrArg (· 1) h
    have h2 := congrArg (· 2) h
    cases b <;> cases b' <;> simp [crossingArcs] at h0 h1 h2
    · exact ⟨rfl, h0⟩
    · exact absurd h2 (by rw [h0]; exact (bend_pos (by norm_num)).ne')
    · exact absurd h2.symm (by rw [← h0]; exact (bend_pos (by norm_num)).ne')
    · exact ⟨rfl, h1⟩
  eq_union := by
    rw [crossingModel_inter_modelBox, image_half (α := overArc) fun w => ?_,
      image_half (α := underArc) fun w => ?_] <;>
      simp [crossingArcs, overArc, underArc, show 2 * ((w + 1) / 2) - 1 = w by ring]
  middle b w hw := by
    cases b
    · exact ⟨hw, by norm_num [crossingArcs], by
        simp only [crossingArcs, modelPoint_two, abs_of_nonneg (bend_nonneg _)]
        linarith [bend_le (w ^ 2)]⟩
    · exact ⟨by norm_num [crossingArcs], hw, by norm_num [crossingArcs]⟩
  ends b s t ht := by
    have hb : bend (t ^ 2) = 0 := bend_eq_zero (by nlinarith [ht.1])
    cases b <;> rcases Int.units_eq_one_or s with rfl | rfl <;>
      simp [crossingArcs, crossingEnds, ray, hb]
  surjective := by decide

theorem isArcPair_smoothingA : IsArcPair smoothingModelA arcsA endsA where
  contDiff b := contDiff_smoothingPoint _
  deriv_ne_zero b := deriv_ne_zero_of_apply (contDiff_smoothingPoint _)
    (EuclideanSpace.proj 0 + EuclideanSpace.proj 1) fun w => by simp [arcsA]; ring
  injOn b b' x _ y _ h := by
    have h0 := congrArg (· 0) h
    have h1 := congrArg (· 1) h
    simp [arcsA] at h0 h1
    obtain rfl : x = y := by linarith
    refine ⟨?_, rfl⟩
    cases b <;> cases b' <;> simp [side] at h0 ⊢ <;> linarith [smoothingWidth_pos x]
  eq_union := by
    rw [smoothingModelA_inter_modelBox, image_half (α := smoothingArc (-1)) fun w => ?_,
      image_half (α := smoothingArc 1) fun w => ?_] <;>
      simp [arcsA, side, smoothingPoint]
  middle b w hw :=
    have h := smoothingPoint_mem_core (side_cases b) hw
    ⟨h.1, h.2.1, by simp [arcsA]⟩
  ends b s t ht := by
    have h := smoothingWidth_of_lt ht.1 s
    cases b <;> rcases Int.units_eq_one_or s with rfl | rfl <;>
      refine eq_modelPoint_iff.2 ⟨?_, ?_, smoothingPoint_two _ _⟩ <;>
      simp only [arcsA, smoothingPoint_zero, smoothingPoint_one, h] <;> simp [side]
    all_goals ring_nf
  surjective := by decide

theorem isArcPair_smoothingB : IsArcPair smoothingModelB arcsB endsB where
  contDiff := contDiff_arcsB
  deriv_ne_zero b := deriv_ne_zero_of_apply (contDiff_arcsB b)
    (EuclideanSpace.proj 0 - EuclideanSpace.proj 1) fun w => by
      simp [arcsB, arcsA, flipSecond]; ring
  injOn b b' x hx y hy h := isArcPair_smoothingA.injOn b b' x hx y hy (injective_flipSecond h)
  eq_union := by
    rw [smoothingModelB_inter_modelBox,
      image_half (α := flipSecond.comp (smoothingArc (-1))) fun w => ?_,
      image_half (α := flipSecond.comp (smoothingArc 1)) fun w => ?_] <;>
      simp [arcsB, arcsA, side, smoothingPoint]
  middle b w hw :=
    have h := isArcPair_smoothingA.middle b w hw
    ⟨h.1, (abs_neg _).trans_le h.2.1, h.2.2⟩
  ends b s t ht := by
    rw [arcsB, isArcPair_smoothingA.ends b s t ht]
    cases b <;> rcases Int.units_eq_one_or s with rfl | rfl <;>
      simp [flipSecond, endsA, endsB, ray]
  surjective := by decide

lemma flat_smoothingA : ∀ q ∈ smoothingModelA ∩ modelBox, q 2 = 0 := fun _ h => h.1.2

lemma flat_smoothingB : ∀ q ∈ smoothingModelB ∩ modelBox, q 2 = 0 := fun _ h => h.1.2

lemma add_inv_unit {R : Type*} [CommRing R] {ι : Rˣ} (hι : (ι : R) ^ 2 = -1) :
    (ι : R) + (↑ι⁻¹ : R) = 0 := by
  linear_combination (↑ι⁻¹ : R) * hι - (ι : R) * ι.mul_inv

/-- At a crossing the sum over directions satisfies the skein relation at a unit `ι` with
`ι² = -1`. -/
theorem writheSum_kauffmanTriple {R : Type*} [CommRing R] {ι : Rˣ} (hι : (ι : R) ^ 2 = -1)
    {L LA LB : FramedLink (𝓡 3) E3} (h : IsKauffmanTriple (standardOrientation 3) L LA LB) :
    writheSum L ι = (ι : R) * writheSum LA ι + (↑ι⁻¹ : R) * writheSum LB ι := by
  obtain ⟨φ, K, hφ, hL, hA, hB⟩ := h
  have hc := isArcPair_crossing
  have hcA := isArcPair_smoothingA
  have hcB := isArcPair_smoothingB
  let eL := arcSigns φ crossingArcs L
  let eA := arcSigns φ arcsA LA
  let eB := arcSigns φ arcsB LB
  have e₁ := sum_arcSigns_eq hφ hc hL hcA hA (P := fun e => e false = e true)
    (Q := fun f => f false = f true) (F := fun σ => ((ι ^ orientedWrithe L σ : Rˣ) : R))
    (G := fun τ => (ι : R) * ((ι ^ orientedWrithe LA τ : Rˣ) : R))
    (by decide) (by decide) (by decide)
    fun σ τ h hP => by
      rw [orientedWrithe_crossing hφ hL hA flat_smoothingA (hc.diff_slab_eq hcA) h
        (eL σ false) (eL σ true) (fun x hx => hc.arcSigns_pos hφ hL false hx)
        (fun x hx => hc.arcSigns_pos hφ hL true hx), ← Units.val_mul,
        show eL σ false = eL σ true from hP, Int.units_mul_self, Units.val_one,
        zpow_add_one, Units.val_mul, mul_comm]
  have e₂ := sum_arcSigns_eq hφ hc hL hcB hB (P := fun e => ¬e false = e true)
    (Q := fun f => f false = f true) (F := fun σ => ((ι ^ orientedWrithe L σ : Rˣ) : R))
    (G := fun τ => (↑ι⁻¹ : R) * ((ι ^ orientedWrithe LB τ : Rˣ) : R))
    (by decide) (by decide) (by decide)
    fun σ τ h hP => by
      rw [orientedWrithe_crossing hφ hL hB flat_smoothingB (hc.diff_slab_eq hcB) h
        (eL σ false) (eL σ true) (fun x hx => hc.arcSigns_pos hφ hL false hx)
        (fun x hx => hc.arcSigns_pos hφ hL true hx), ← Units.val_mul,
        Int.units_ne_iff_eq_neg.1 (show eL σ false ≠ eL σ true from hP), neg_mul,
        Int.units_mul_self, Units.val_neg, Units.val_one, zpow_add, zpow_neg_one, Units.val_mul,
        mul_comm]
  have e₃ := sum_arcSigns_eq hφ hcA hA hcB hB (P := fun e => ¬e false = e true)
    (Q := fun f => ¬f false = f true) (F := fun σ => ((ι ^ orientedWrithe LA σ : Rˣ) : R))
    (G := fun τ => ((ι ^ orientedWrithe LB τ : Rˣ) : R)) (by decide) (by decide) (by decide)
    fun σ τ h _ => by
      rw [orientedWrithe_eq_of_flat hφ hA hB flat_smoothingA flat_smoothingB
        (hcA.diff_slab_eq hcB) h]
  simp only [writheSum]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun σ => eL σ false = eL σ true),
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun σ => eA σ false = eA σ true),
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun σ => eB σ false = eB σ true)]
  simp only [eL, eA, eB] at *
  rw [← Finset.mul_sum] at e₁ e₂
  linear_combination e₁ + e₂ - (ι : R) * e₃ -
    (∑ τ with ¬arcSigns φ arcsB LB τ false = arcSigns φ arcsB LB τ true,
      ((ι ^ orientedWrithe LB τ : Rˣ) : R)) * (add_inv_unit hι)

end Canon.Skein.WritheForm

end
