import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PetalVector
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PlaneMove
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SegmentSlide
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SymmetryOperator
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HolesTurnDiffeo

/-!
# The half turn of the first holes behind the handle, widened

The half turn about the holes from the second on acts on the state space like the same turn with
the annulus moved out as far as the first hole allows, which turns rigidly a larger disc.

## Main definitions

* `Canon.BHMVPlanar.radialTurn`: the turn about a point of the axis by an angle depending on the
  square of the distance;
* `Canon.BHMVPlanar.wideTurn`: the widened turn.

## Main results

* `Canon.BHMVPlanar.exists_wideTurn_vector`, `Canon.BHMVPlanar.exists_wideTurn_preimage`
* `Canon.BHMVPlanar.tangentMap_wideTurn_uprightSupport`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology Real

namespace Canon.BHMVPlanar

open Skein (spaceFramedPoint)
open Skein.LineKink (Space)
open SegmentSlide (uprightSupport uprightLoop)
open StandardSurface (centreBetween holesInner holesOuter holesTurnSymmetry holesTurn)

/-- The turn about the point `c` of the axis by the angle `θ` of the squared distance from it. -/
def radialTurn (c : ℝ) (θ : ℝ → ℝ) (w : ℝ × ℝ) : ℝ × ℝ :=
  (c + ((w.1 - c) * Real.cos (θ ((w.1 - c) ^ 2 + w.2 ^ 2)) -
      w.2 * Real.sin (θ ((w.1 - c) ^ 2 + w.2 ^ 2))),
    (w.1 - c) * Real.sin (θ ((w.1 - c) ^ 2 + w.2 ^ 2)) +
      w.2 * Real.cos (θ ((w.1 - c) ^ 2 + w.2 ^ 2)))

variable {c : ℝ} {θ θ' : ℝ → ℝ}

/-- A turn keeps the distance from its centre. -/
theorem sq_radialTurn (w : ℝ × ℝ) :
    ((radialTurn c θ w).1 - c) ^ 2 + (radialTurn c θ w).2 ^ 2 = (w.1 - c) ^ 2 + w.2 ^ 2 := by
  simp only [radialTurn, add_sub_cancel_left]
  linear_combination ((w.1 - c) ^ 2 + w.2 ^ 2) *
    Real.sin_sq_add_cos_sq (θ ((w.1 - c) ^ 2 + w.2 ^ 2))

/-- Turns about one point add their angles. -/
theorem radialTurn_radialTurn (w : ℝ × ℝ) :
    radialTurn c θ' (radialTurn c θ w) = radialTurn c (fun ρ => θ' ρ + θ ρ) w := by
  rw [radialTurn, sq_radialTurn]
  simp only [radialTurn, add_sub_cancel_left, Real.cos_add, Real.sin_add]
  ext <;> simp only <;> ring

/-- Where the angle vanishes nothing turns. -/
theorem radialTurn_eq_self {w : ℝ × ℝ} (h : θ ((w.1 - c) ^ 2 + w.2 ^ 2) = 0) :
    radialTurn c θ w = w := by
  simp [radialTurn, h]

variable (i : ℕ)

/-- The radius of the disc that the widened turn turns rigidly. -/
def wideInner : ℝ := 3 * i / 2 + 17 / 10

/-- The radius beyond which the widened turn turns nothing. -/
def wideOuter : ℝ := 3 * i / 2 + 89 / 50

/-- The widened turn by `n` half turns about the middle of the holes `1` to `i + 1`. -/
def wideTurn (n : ℤ) : ℝ × ℝ → ℝ × ℝ :=
  radialTurn (centreBetween 1 (i + 2)) fun ρ => π * n * (1 - Real.smoothTransition
    ((ρ - wideInner i ^ 2) / (wideOuter i ^ 2 - wideInner i ^ 2)))

/-- The middle of the holes. -/
theorem centreBetween_one : centreBetween 1 (i + 2) = 6 + 3 * (i : ℝ) / 2 := by
  simp only [centreBetween]; push_cast; ring

/-- The radii of the turn before widening. -/
theorem holesRadius_one : holesInner 1 (i + 2) = 3 * (i : ℝ) / 2 + 13 / 10 ∧
    holesOuter 1 (i + 2) = 3 * (i : ℝ) / 2 + 7 / 5 := by
  simp only [holesInner, holesOuter, centreBetween]
  push_cast
  constructor <;> ring

/-- The turn by `-n` undoes that by `n`. -/
theorem wideTurn_neg_wideTurn (n : ℤ) (w : ℝ × ℝ) : wideTurn i (-n) (wideTurn i n w) = w := by
  rw [wideTurn, wideTurn, radialTurn_radialTurn, radialTurn_eq_self]
  push_cast
  ring

/-- The widened turn is smooth. -/
theorem contDiff_wideTurn (n : ℤ) : ContDiff ℝ ∞ (wideTurn i n) := by
  have h : ContDiff ℝ ∞ fun w : ℝ × ℝ => π * n * (1 - Real.smoothTransition
      (((w.1 - centreBetween 1 (i + 2)) ^ 2 + w.2 ^ 2 - wideInner i ^ 2) /
        (wideOuter i ^ 2 - wideInner i ^ 2))) :=
    contDiff_const.mul (contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop)))
  unfold wideTurn radialTurn
  fun_prop

/-- Inside, one widened half turn is the reflection in the middle. -/
theorem wideTurn_one_of_le {w : ℝ × ℝ}
    (h : (w.1 - centreBetween 1 (i + 2)) ^ 2 + w.2 ^ 2 ≤ wideInner i ^ 2) :
    wideTurn i 1 w = (2 * centreBetween 1 (i + 2) - w.1, -w.2) := by
  have h0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hd : 0 < wideOuter i ^ 2 - wideInner i ^ 2 := by
    simp only [wideOuter, wideInner]; nlinarith
  rw [wideTurn, radialTurn, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le)]
  ext <;> simp
  ring

/-- Outside, the widened turn does nothing. -/
theorem wideTurn_of_le (n : ℤ) {w : ℝ × ℝ}
    (h : wideOuter i ^ 2 ≤ (w.1 - centreBetween 1 (i + 2)) ^ 2 + w.2 ^ 2) :
    wideTurn i n w = w := by
  have h0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hd : 0 < wideOuter i ^ 2 - wideInner i ^ 2 := by
    simp only [wideOuter, wideInner]; nlinarith
  refine radialTurn_eq_self ?_
  rw [Real.smoothTransition.one_of_one_le ((one_le_div hd).2 (by linarith)), sub_self, mul_zero]

variable {i} {g : ℕ}

/-- The annulus in which the two turns differ lies in the planar region. -/
theorem mem_planarRegion_of_wideAnnulus (hi : i + 2 ≤ g) {w : ℝ × ℝ}
    (h₀ : holesInner 1 (i + 2) ^ 2 < (w.1 - centreBetween 1 (i + 2)) ^ 2 + w.2 ^ 2)
    (h₁ : (w.1 - centreBetween 1 (i + 2)) ^ 2 + w.2 ^ 2 < wideOuter i ^ 2) :
    w ∈ planarRegion g := by
  have hg : (i : ℝ) + 2 ≤ g := by exact_mod_cast hi
  have h0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  rw [(holesRadius_one i).1, centreBetween_one] at h₀
  rw [centreBetween_one, wideOuter] at h₁
  set u := w.1 - (6 + 3 * (i : ℝ) / 2) with hu
  set r := √(u ^ 2 + w.2 ^ 2)
  have hr : r ^ 2 = u ^ 2 + w.2 ^ 2 := Real.sq_sqrt (by positivity)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hlo : 3 * (i : ℝ) / 2 + 13 / 10 ≤ r := Real.le_sqrt_of_sq_le h₀.le
  have hhi : r ≤ 3 * (i : ℝ) / 2 + 89 / 50 := (Real.sqrt_le_left (by linarith)).2 h₁.le
  refine mem_planarRegion.2 ⟨?_, fun l => ?_⟩
  · have hur : |u| ≤ r := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg w.2]) hr0
    have e : w.1 = u + (6 + 3 * (i : ℝ) / 2) := by rw [hu]; ring
    have hn : w.1 ^ 2 + w.2 ^ 2 ≤ (r + (6 + 3 * (i : ℝ) / 2)) ^ 2 := by
      rw [e]; nlinarith [le_abs_self u]
    nlinarith
  · set d := 3 * ((l : ℝ) + 1) - (6 + 3 * (i : ℝ) / 2) with hd
    have hgap : (6 / 5 : ℝ) ≤ r - |d| ∨ (6 / 5 : ℝ) ≤ |d| - r := by
      rcases Nat.eq_zero_or_pos (l : ℕ) with hl | hl
      · refine .inr ?_
        rw [hd, hl, abs_of_nonpos (by push_cast; linarith)]
        push_cast
        linarith
      rcases le_or_gt (l : ℕ) (i + 1) with hl' | hl'
      · have h1 : (1 : ℝ) ≤ (l : ℕ) := by exact_mod_cast hl
        have h2 : ((l : ℕ) : ℝ) ≤ i + 1 := by exact_mod_cast hl'
        exact .inl (by linarith [abs_le.2 (show -(3 * (i : ℝ) / 2) ≤ d ∧ d ≤ 3 * (i : ℝ) / 2 by
          constructor <;> linarith)])
      · have h2 : (i : ℝ) + 2 ≤ (l : ℕ) := by exact_mod_cast hl'
        exact .inr (by linarith [le_abs_self d])
    have := StandardSurface.gap_le (d := d) hr hr0 (by norm_num) hgap
    rw [show w.1 - 3 * ((l : ℝ) + 1) = u - d by rw [hu, hd]; ring]
    linarith

section Vector

variable {R : Type*} [CommRing R] {A : Rˣ}

/-- The half turn of the state space is that of the widened turn. -/
theorem exists_wideTurn_vector (hi : i + 2 ≤ g) (n : ℤ)
    (M : FramedLink (𝓡 3) (standardHandlebodyUnion [g])) :
    ∃ M' : FramedLink (𝓡 3) (standardHandlebodyUnion [g]),
      (inSpace M').support =
        tangentMap (𝓡 3) (𝓡 3) (levelMap (wideTurn i n)) '' (inSpace M).support ∧
      (inSpace M').image = levelMap (wideTurn i n) '' (inSpace M).image ∧
      (holesTurnSymmetry g (show 1 < i + 2 by omega) hi n).stateEquiv R A
        (bhmvStateSpace.vector R A M) = bhmvStateSpace.vector R A M' := by
  set P := holesTurnSymmetry g (show 1 < i + 2 by omega) hi n
  set c := centreBetween 1 (i + 2) with hc
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  obtain ⟨ha, hb⟩ := holesRadius_one i
  let u : ℝ → ℝ := Real.smoothTransition
  let A₁ : ℝ → ℝ := fun s => holesInner 1 (i + 2) + 2 / 5 * u s
  let B₁ : ℝ → ℝ := fun s => holesOuter 1 (i + 2) + 19 / 50 * u s
  have hd : ∀ s, 0 < B₁ s ^ 2 - A₁ s ^ 2 := fun s => by
    have h0 := Real.smoothTransition.nonneg s
    have h1 := Real.smoothTransition.le_one s
    simp only [A₁, B₁, u, ha, hb]; nlinarith
  let θ : ℝ → ℝ → ℝ := fun s ρ => π * n * (Real.smoothTransition
    ((ρ - holesInner 1 (i + 2) ^ 2) / (holesOuter 1 (i + 2) ^ 2 - holesInner 1 (i + 2) ^ 2)) -
      Real.smoothTransition ((ρ - A₁ s ^ 2) / (B₁ s ^ 2 - A₁ s ^ 2)))
  let Φ : ℝ → ℝ × ℝ → ℝ × ℝ := fun s => radialTurn c (θ s)
  have hρ : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℝ) => (q.2.1 - c) ^ 2 + q.2.2 ^ 2 := by fun_prop
  have hA : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℝ) => A₁ q.1 :=
    contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp contDiff_fst))
  have hB : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℝ) => B₁ q.1 :=
    contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp contDiff_fst))
  have hθ : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℝ) => θ q.1 ((q.2.1 - c) ^ 2 + q.2.2 ^ 2) :=
    contDiff_const.mul ((Real.smoothTransition.contDiff.comp
      ((hρ.sub contDiff_const).div_const _)).sub (Real.smoothTransition.contDiff.comp
        ((hρ.sub (hA.pow 2)).div ((hB.pow 2).sub (hA.pow 2)) fun q => (hd q.1).ne')))
  have hθ0 : θ 0 = fun _ => 0 := funext fun ρ => by simp [θ, A₁, B₁, u]
  have hx : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℝ) => q.2.1 - c := by fun_prop
  have hy : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℝ) => q.2.2 := by fun_prop
  have hsm : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℝ) => Φ q.1 q.2 :=
    (contDiff_const.add ((hx.mul hθ.cos).sub (hy.mul hθ.sin))).prodMk
      ((hx.mul hθ.sin).add (hy.mul hθ.cos))
  have hleft : ∀ s, LeftInverse (radialTurn c fun ρ => -θ s ρ) (Φ s) := fun s w => by
    rw [radialTurn_radialTurn, radialTurn_eq_self]
    exact neg_add_cancel _
  have hcd : ∀ s, ContDiff ℝ ∞ (radialTurn c fun ρ => -θ s ρ) := fun s => by
    have := (hθ.comp (contDiff_const.prodMk contDiff_id)).neg (f := fun w : ℝ × ℝ =>
      θ s ((w.1 - c) ^ 2 + w.2 ^ 2))
    unfold radialTurn; fun_prop
  have hΦ : IsEmbeddingFamily Φ := ⟨hsm, fun s => (hleft s).injective, fun s z => by
    have hz := (hsm.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
      (f := fun w => Φ s w) z
    have h := fderiv_comp z ((hcd s).differentiable (by simp) (Φ s z)) hz
    rw [(hleft s).comp_eq_id, fderiv_id] at h
    intro v v' e
    exact (DFunLike.congr_fun h v).trans ((congrArg _ e).trans (DFunLike.congr_fun h v').symm),
    funext fun w => radialTurn_eq_self (congrFun hθ0 _)⟩
  have hkeep : ∀ s, ∀ w ∈ planarRegion g, Φ s w ∈ planarRegion g := fun s w hw => by
    have h0 := Real.smoothTransition.nonneg s
    have h1 := Real.smoothTransition.le_one s
    have hao : holesInner 1 (i + 2) ^ 2 < holesOuter 1 (i + 2) ^ 2 := by
      rw [ha, hb]; nlinarith
    rcases le_or_gt ((w.1 - c) ^ 2 + w.2 ^ 2) (holesInner 1 (i + 2) ^ 2) with h | h
    · rwa [show Φ s w = w from radialTurn_eq_self (by
        simp only [θ]
        rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
          (by linarith)), Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
            (sub_nonpos.2 (h.trans (by simp only [A₁, u, ha]; nlinarith))) (hd s).le),
          sub_self, mul_zero])]
    rcases le_or_gt (wideOuter i ^ 2) ((w.1 - c) ^ 2 + w.2 ^ 2) with h' | h'
    · rwa [show Φ s w = w from radialTurn_eq_self (by
        have hB' : B₁ s ^ 2 ≤ wideOuter i ^ 2 := by
          simp only [B₁, u, hb, wideOuter]; nlinarith
        simp only [θ]
        rw [Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by
            rw [wideOuter] at h'; rw [ha, hb]; nlinarith)),
          Real.smoothTransition.one_of_one_le ((one_le_div (hd s)).2 (by linarith)),
          sub_self, mul_zero])]
    exact mem_planarRegion_of_wideAnnulus hi (by rw [sq_radialTurn]; exact h)
      (by rw [sq_radialTurn]; exact h')
  set M₀ := M.map P.handlebodyDiffeo.contMDiff P.handlebodyDiffeo.injective
    P.isOrientationPreserving_handlebodyDiffeo.injective_mfderiv
  obtain ⟨M', hiso, hsupp, himg⟩ := exists_moved_levelMap M₀ hΦ fun s x hx => by
    obtain ⟨h1, h2⟩ := mem_union_singleton.1 (image_inSpace_subset M₀ hx)
    exact mem_union_singleton.2 ⟨by simpa using hkeep s _ h1, by simpa using h2⟩
  have hwide : ∀ w, Φ 1 (holesTurn 1 (i + 2) n w) = wideTurn i n w := fun w => by
    have e : holesTurn 1 (i + 2) n w = radialTurn c (fun ρ => π * n * (1 - Real.smoothTransition
      ((ρ - holesInner 1 (i + 2) ^ 2) /
        (holesOuter 1 (i + 2) ^ 2 - holesInner 1 (i + 2) ^ 2)))) w := rfl
    rw [e, show Φ 1 = radialTurn c (θ 1) from rfl, radialTurn_radialTurn, wideTurn]
    congr 1
    funext ρ
    simp only [θ, A₁, B₁, u, Real.smoothTransition.one, mul_one, ha, hb, wideInner, wideOuter]
    ring_nf
  have hlev : levelMap (Φ 1) ∘ P.space = levelMap (wideTurn i n) := funext fun x => by
    ext l
    fin_cases l <;> simp [HandlebodyProfile.PlanarSymmetry.space, spaceLift, P, holesTurnSymmetry,
      hwide]
  have hM₀ : (inSpace M₀).support =
      tangentMap (𝓡 3) (𝓡 3) P.space '' (inSpace M).support := by
    rw [inSpace, inSpace, FramedLink.support_map, FramedLink.support_map, FramedLink.support_map,
      image_image, image_image]
    refine image_congr fun v _ => ?_
    rw [← tangentMap_comp_at _ ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
        (P.handlebodyDiffeo.contMDiff.mdifferentiableAt (by simp)),
      ← tangentMap_comp_at _ (P.contMDiff_space.mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))]
    rfl
  have hsupp' : (inSpace M').support =
      tangentMap (𝓡 3) (𝓡 3) (levelMap (wideTurn i n)) '' (inSpace M).support := by
    rw [hsupp, hM₀, image_image]
    refine image_congr fun v _ => ?_
    rw [← tangentMap_comp_at _
      ((contDiff_levelMap (hΦ.contDiff_member 1)).contMDiff.mdifferentiableAt (n := ∞) (by simp))
      (P.contMDiff_space.mdifferentiableAt (by simp)), hlev]
  refine ⟨M', hsupp', ?_, (P.stateMap_vector M).trans
    (congrArg Submodule.Quotient.mk (SkeinModule.mk_eq_mk_of_isIsotopic hiso))⟩
  rw [FramedLink.image, FramedLink.image, hsupp', image_image, image_image]
  rfl

/-- Every link is carried by the half turn of the state space from its preimage under the widened
turn. -/
theorem exists_wideTurn_preimage (hi : i + 2 ≤ g)
    (L : FramedLink (𝓡 3) (standardHandlebodyUnion [g])) :
    ∃ L' : FramedLink (𝓡 3) (standardHandlebodyUnion [g]),
      tangentMap (𝓡 3) (𝓡 3) (levelMap (wideTurn i 1)) '' (inSpace L').support =
        (inSpace L).support ∧
      levelMap (wideTurn i 1) '' (inSpace L').image = (inSpace L).image ∧
      (holesTurnSymmetry g (show 1 < i + 2 by omega) hi 1).stateEquiv R A
        (bhmvStateSpace.vector R A L') = bhmvStateSpace.vector R A L := by
  obtain ⟨L', hL', hL'i, -⟩ := exists_wideTurn_vector (R := R) (A := A) hi (-1) L
  have hid : levelMap (wideTurn i 1) ∘ levelMap (wideTurn i (-1)) = id := funext fun x => by
    have := wideTurn_neg_wideTurn i (-1) (x 0, x 1)
    rw [neg_neg] at this
    ext l
    fin_cases l <;> simp [this]
  have hs : tangentMap (𝓡 3) (𝓡 3) (levelMap (wideTurn i 1)) '' (inSpace L').support =
      (inSpace L).support := by
    rw [hL', image_image]
    refine (image_congr fun v _ => ?_).trans (image_id _)
    rw [← tangentMap_comp_at _ ((contDiff_levelMap (contDiff_wideTurn i 1)).contMDiff
        |>.mdifferentiableAt (n := ∞) (by simp))
      ((contDiff_levelMap (contDiff_wideTurn i (-1))).contMDiff.mdifferentiableAt (n := ∞)
        (by simp)), hid, tangentMap_id]
  refine ⟨L', hs, ?_, ?_⟩
  · rw [hL'i, image_image]
    exact (image_congr' fun x => congrFun hid x).trans (image_id _)
  obtain ⟨M, hM, -, hv⟩ := exists_wideTurn_vector (R := R) (A := A) hi 1 L'
  rw [hv]
  exact congrArg Submodule.Quotient.mk (SkeinModule.mk_eq_mk_of_isIsotopic
    (isIsotopic_of_inSpace_support_eq (hM.trans hs)))

end Vector

/-- The turn carries an upright loop over a segment of the disc that it turns rigidly to the one
over the reflected segment. -/
theorem tangentMap_wideTurn_uprightSupport {N Z : ℝ → ℝ} (hN' : ∀ x, 0 < deriv N x)
    (hN0 : N (-1) = 0) (hN1 : N 1 = 1) {p q : ℝ × ℝ}
    (hp : (p.1 - centreBetween 1 (i + 2)) ^ 2 + p.2 ^ 2 < wideInner i ^ 2)
    (hq : (q.1 - centreBetween 1 (i + 2)) ^ 2 + q.2 ^ 2 < wideInner i ^ 2) (κ : ℝ) :
    tangentMap (𝓡 3) (𝓡 3) (levelMap (wideTurn i 1)) '' uprightSupport N Z p q κ =
      uprightSupport N Z (2 * centreBetween 1 (i + 2) - p.1, -p.2)
        (2 * centreBetween 1 (i + 2) - q.1, -q.2) κ := by
  set c := centreBetween 1 (i + 2)
  rw [uprightSupport, uprightSupport, ← range_comp]
  refine congrArg range (funext fun t => ?_)
  set z := uprightLoop N Z p q t with hz
  have hmono := (strictMono_of_deriv_pos hN').monotone
  have h01 : 0 ≤ N (Skein.Closure.cn t) ∧ N (Skein.Closure.cn t) ≤ 1 :=
    ⟨hN0 ▸ hmono (Real.neg_one_le_cos _), hN1 ▸ hmono (Real.cos_le_one _)⟩
  have hzin : (z 0 - c) ^ 2 + z 1 ^ 2 < wideInner i ^ 2 := by
    have e₀ : z 0 - c = (1 - N (Skein.Closure.cn t)) * (p.1 - c) +
        N (Skein.Closure.cn t) * (q.1 - c) := by simp [hz, uprightLoop]; ring
    have e₁ : z 1 = (1 - N (Skein.Closure.cn t)) * p.2 + N (Skein.Closure.cn t) * q.2 := by
      simp [hz, uprightLoop]; ring
    rw [e₀, e₁]
    set a := N (Skein.Closure.cn t)
    have hlt : (1 - a) * ((p.1 - c) ^ 2 + p.2 ^ 2) + a * ((q.1 - c) ^ 2 + q.2 ^ 2) <
        wideInner i ^ 2 := by
      rcases h01.1.eq_or_lt with e | e
      · simpa [← e] using hp
      · nlinarith [mul_pos e (sub_pos.2 hq), mul_nonneg (sub_nonneg.2 h01.2) (sub_pos.2 hp).le]
    nlinarith [mul_nonneg (mul_nonneg h01.1 (sub_nonneg.2 h01.2))
      (add_nonneg (sq_nonneg ((p.1 - c) - (q.1 - c))) (sq_nonneg (p.2 - q.2)))]
  let L : Space →L[ℝ] Space := -(ContinuousLinearMap.id ℝ Space) +
    (2 : ℝ) • (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).smulRight
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
  have hev : levelMap (wideTurn i 1) =ᶠ[𝓝 z] fun x => L x + !₂[2 * c, 0, 0] := by
    have ho : IsOpen {x : Space | (x 0 - c) ^ 2 + x 1 ^ 2 < wideInner i ^ 2} :=
      isOpen_lt (by fun_prop) continuous_const
    filter_upwards [ho.mem_nhds hzin] with x hx
    ext l
    fin_cases l <;> simp [L, wideTurn_one_of_le i (w := (x 0, x 1)) hx.le, c]
    · ring
    · ring
  have hder : mfderiv (𝓡 3) (𝓡 3) (levelMap (wideTurn i 1)) z = L := by
    rw [mfderiv_eq_fderiv, hev.fderiv_eq]
    exact (L.hasFDerivAt.add_const _).fderiv
  refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
  · show levelMap (wideTurn i 1) z = uprightLoop N Z _ _ t
    rw [hev.eq_of_nhds]
    ext l
    fin_cases l <;> simp [L, hz, uprightLoop] <;> ring
  · show mfderiv (𝓡 3) (𝓡 3) (levelMap (wideTurn i 1)) z
      (κ • !₂[q.2 - p.2, -(q.1 - p.1), 0]) = _
    rw [hder]
    show L (κ • !₂[q.2 - p.2, -(q.1 - p.1), 0]) =
      (κ • !₂[-q.2 - -p.2, -(2 * c - q.1 - (2 * c - p.1)), 0] : Space)
    ext l
    fin_cases l <;> simp [L] <;> ring

end Canon.BHMVPlanar

end
