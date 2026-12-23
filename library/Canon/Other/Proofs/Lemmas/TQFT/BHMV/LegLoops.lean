import Canon.Other.Proofs.Lemmas.Skein.BoxAlgebra.EncircledRow
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.LegWindow
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.LoopKind
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.MeridianFamily
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SectionKinds
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.UprightSlide

/-!
# Loops round bunches of legs of a net of petals

Beside a link straight in the upper half of the window over the legs of a net of petals, the loop
of the window round a bunch of neighbouring legs is an upright loop over a segment of that level.
The upright loops of a plane across the first axis below the holes slide to it when it goes round
the legs left of the plane, and the meridians of a hole when it goes round the left bundle of
that hole.

## Main definitions

* `Canon.BHMVPlanar.legSpan`: where a link over such a window lies.

## Main results

* `Canon.BHMVPlanar.exists_legLoop`: the loop of the window as an upright loop;
* `Canon.BHMVPlanar.vector_eq_of_adds_chordKind`, `Canon.BHMVPlanar.vector_eq_of_adds_lowerKind`,
  `Canon.BHMVPlanar.vector_eq_of_adds_meridianKind`: the loops of the kinds as loops of the
  window;
* `Canon.BHMVPlanar.petalRow_bundles`: where the bundles of legs are.
-/

noncomputable section

open Set Function Real Bundle CategoryTheory
open Canon.PlanarMatching (petalSize petalPlace)
open scoped Manifold ContDiff

namespace Canon

namespace PlanarMatching

/-- A row of petals has two points for each strand of a petal. -/
theorem petalSize_eq_sum : ∀ {g : ℕ} (a : Fin g → ℕ), petalSize a = ∑ m, 2 * a m
  | 0, _ => by simp [petalSize]
  | g + 1, a => by
    rw [petalSize, petalSize_eq_sum, Fin.sum_univ_castSucc]
    omega

/-- The places of a petal follow those of the petals before it, the left bundle first. -/
theorem val_petalPlace : ∀ {g : ℕ} (a : Fin g → ℕ) (j : Fin g) (s : Bool) (i : Fin (a j)),
    (petalPlace a j s i : ℕ) = ∑ m ∈ Finset.Iio j, 2 * a m + (if s then a j else 0) + i
  | 0, _, j, _, _ => j.elim0
  | g + 1, a, j, s, i => by
    induction j using Fin.lastCases with
    | last =>
      have h : petalSize (fun m : Fin g => a m.castSucc) = ∑ m ∈ Finset.Iio (Fin.last g),
          2 * a m := by
        rw [petalSize_eq_sum, Fin.Iio_last_eq_map, Finset.sum_map]
        rfl
      cases s <;> simp [val_petalPlace_last_false, val_petalPlace_last_true, h]
    | cast j =>
      rw [val_petalPlace_castSucc, val_petalPlace (fun m => a m.castSucc) j s i,
        Fin.Iio_castSucc, Finset.sum_map]
      rfl

end PlanarMatching

namespace BHMVPlanar

open Skein (spaceFramedPoint IsPlanarTangle LoopShape)
open Skein.Closure (cn sn)
open Skein.LineKink (Space framed)
open Skein.BoxAlgebra (outsideBox upperLevel IsRowValue IsSubWindow Realises)
open Skein.Encircling (planarLift axisMeridian graphPt polarPt loopEigen)
open SegmentSlide (uprightSupport uprightLoop)

variable {g : ℕ}

/-- The legs come petal by petal, those of the left bundle of a hole left of it, then those of
the right bundle right of it. -/
theorem petalRow_bundles (a : Fin g → ℕ) (i : Fin g) (r : Fin (petalSize a)) :
    ((r : ℕ) < ∑ m ∈ Finset.Iio i, 2 * a m → petalRow a r < petalCentre i - 3 / 2) ∧
      (∑ m ∈ Finset.Iio i, 2 * a m ≤ r → (r : ℕ) < ∑ m ∈ Finset.Iio i, 2 * a m + a i →
        petalRow a r ∈ Ioo (petalCentre i - 6 / 5) (petalCentre i - 21 / 20)) ∧
      (∑ m ∈ Finset.Iio i, 2 * a m + a i ≤ r →
        (r : ℕ) < ∑ m ∈ Finset.Iio i, 2 * a m + a i + a i →
        petalRow a r ∈ Ioo (petalCentre i + 21 / 20) (petalCentre i + 6 / 5)) ∧
      (∑ m ∈ Finset.Iio i, 2 * a m + a i + a i ≤ r → petalCentre i + 3 / 2 < petalRow a r) := by
  obtain ⟨j, s, k, rfl⟩ := PlanarMatching.exists_petalPlace a r
  have hk := k.isLt
  obtain ⟨hl, hr⟩ := legX_mem a j k
  have hmono : ∀ {p q : Fin g}, p < q →
      ∑ m ∈ Finset.Iio p, 2 * a m + a p + a p ≤ ∑ m ∈ Finset.Iio q, 2 * a m := fun {p q} h => by
    have hs : insert p (Finset.Iio p) ⊆ Finset.Iio q :=
      Finset.insert_subset (Finset.mem_Iio.2 h) (Finset.Iio_subset_Iio h.le)
    have := Finset.sum_le_sum_of_subset (f := fun m => 2 * a m) hs
    rw [Finset.sum_insert (by simp)] at this
    omega
  rw [petalRow_place, PlanarMatching.val_petalPlace]
  simp only [mem_Ioo] at hl hr ⊢
  rcases lt_trichotomy j i with h | rfl | h
  · have hm := hmono h
    have hc := petalCentre_add_three_le h
    refine ⟨fun _ => ?_, fun h' => absurd h' ?_, fun h' => absurd h' ?_, fun h' => absurd h' ?_⟩
    · cases s <;> linarith
    all_goals cases s <;> simp <;> omega
  · cases s
    · exact ⟨fun h' => absurd h' (by simp), fun _ _ => hl,
        fun h' => absurd h' (by simp), fun h' => absurd h' (by simp; omega)⟩
    · exact ⟨fun h' => absurd h' (by simp; omega), fun _ h' => absurd h' (by simp),
        fun _ _ => hr, fun h' => absurd h' (by simp)⟩
  · have hm := hmono h
    have hc := petalCentre_add_three_le h
    refine ⟨fun h' => absurd h' ?_, fun _ h' => absurd h' ?_, fun _ h' => absurd h' ?_,
      fun _ => ?_⟩
    rotate_right
    · cases s <;> linarith
    all_goals omega

/-- Where a link over the window of the legs lies: in the middle level, on the petals, or right
below them, above the level `y₀` on the legs only. -/
def legSpan (a : Fin g → ℕ) (y₀ : ℝ) : Set Space :=
  {x | x 2 = 1 / 2 ∧ ((3 / 2 < x 0 ∧ x 1 ∈ Icc (-(3 / 2) : ℝ) (-(4 / 5)) ∧
    (y₀ < x 1 → ∃ r, x 0 = petalRow a r)) ∨ ∃ j i, (x 0, x 1) ∈ petalStrand a j i)}

/-- What the slides need to know of the span: above the level only legs run below the caps, and
above the legs a point is near a hole, outside a circle round it. -/
theorem legSpan_spec {a : Fin g → ℕ} {y₀ : ℝ} {x : Space} (hx : x ∈ legSpan a y₀) :
    x 2 = 1 / 2 ∧ 3 / 2 < x 0 ∧ -(3 / 2) ≤ x 1 ∧ x 1 ≤ 3 / 2 ∧
      (y₀ < x 1 → x 1 < 21 / 20 → ∃ r, x 0 = petalRow a r) ∧
      (-(4 / 5) < x 1 → ∃ j : Fin g, |x 0 - petalCentre j| < 6 / 5) ∧
      ∀ i : Fin g, |x 0 - petalCentre i| ≤ 3 / 2 → 0 ≤ x 1 →
        (103 / 100 : ℝ) ^ 2 < (x 0 - petalCentre i) ^ 2 + x 1 ^ 2 := by
  obtain ⟨h2, ⟨h0, ⟨h1, h1'⟩, hrow⟩ | ⟨j, i, hp⟩⟩ := hx
  · exact ⟨h2, h0, h1, by linarith, fun h _ => hrow h, fun h => absurd h (not_lt.2 h1'),
      fun _ _ h => absurd h (by linarith)⟩
  obtain ⟨l1, l2⟩ := legX_mem a j i
  obtain ⟨r1, r2⟩ := legX_mem a j i.rev
  simp only [mem_Ioo] at l1 l2 r1 r2
  have hfacts : (x 0 ∈ Icc (legX a j false i) (legX a j true i.rev)) ∧
      x 1 ∈ Icc (-(4 / 5) : ℝ) (3 / 2) ∧
      (x 0 = legX a j false i ∨ x 0 = legX a j true i.rev ∨ 21 / 20 ≤ x 1) := by
    rcases hp with (⟨e, hy⟩ | hp) | ⟨e, hy⟩
    · simp only [mem_Icc] at e hy ⊢
      exact ⟨⟨e.ge, by linarith [r2.1]⟩, ⟨hy.1, by linarith⟩, .inl e⟩
    · obtain ⟨a1, ⟨a2, a3⟩, a4, -⟩ := petalCap_cases hp
      exact ⟨a1, ⟨by linarith, a3⟩, a4⟩
    · simp only [mem_Icc] at e hy ⊢
      exact ⟨⟨by linarith [r1.1], e.le⟩, ⟨hy.1, by linarith⟩, .inr (.inl e)⟩
  obtain ⟨⟨b0, b1⟩, ⟨b2, b3⟩, b4⟩ := hfacts
  have hnear : |x 0 - petalCentre j| < 6 / 5 := abs_lt.2 ⟨by linarith, by linarith⟩
  refine ⟨h2, ?_, by linarith, b3, fun _ h => ?_, fun _ => ⟨j, hnear⟩, fun k hk h => ?_⟩
  · have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    simp only [petalCentre] at l1
    linarith
  · rcases b4 with e | e | e
    exacts [⟨_, e.trans (petalRow_place a j false i).symm⟩,
      ⟨_, e.trans (petalRow_place a j true i.rev).symm⟩, absurd e (not_le.2 h)]
  obtain rfl : j = k := by
    rcases lt_trichotomy j k with e | e | e
    · linarith [petalCentre_add_three_le e, (abs_lt.1 hnear).2, (abs_le.1 hk).1]
    · exact e
    · linarith [petalCentre_add_three_le e, (abs_lt.1 hnear).1, (abs_le.1 hk).2]
  rcases b4 with e | e | e <;> nlinarith

/-- Segments below the holes lie in the region. -/
theorem segment_subset_planarRegion_below (hg : 0 < g) {p q : ℝ × ℝ}
    (hp : p ∈ Icc (1 : ℝ) (3 * g + 3 / 2) ×ˢ Ico (-2 : ℝ) (-1))
    (hq : q ∈ Icc (1 : ℝ) (3 * g + 3 / 2) ×ˢ Ico (-2 : ℝ) (-1)) :
    segment ℝ p q ⊆ planarRegion g := by
  refine (((convex_Icc _ _).prod (convex_Ico _ _)).segment_subset hp hq).trans ?_
  rintro ⟨x, y⟩ ⟨⟨h1, h2⟩, h3, h4⟩
  have : (1 : ℝ) ≤ g := by exact_mod_cast hg
  dsimp only at h1 h2 h3 h4
  exact mem_planarRegion.2 ⟨by dsimp only; nlinarith,
    fun i => by dsimp only; nlinarith [sq_nonneg (x - 3 * ((i : ℝ) + 1))]⟩

/-- Off the hole, the part of the strip left of a centre lies in the region. -/
theorem mem_planarRegion_left (i : Fin g) {z : ℝ × ℝ}
    (h1 : z.1 ∈ Icc (petalCentre i - 3 / 2) (petalCentre i)) (h2 : z.2 ∈ Icc (-2 : ℝ) 2)
    (h3 : 1 < (z.1 - petalCentre i) ^ 2 + z.2 ^ 2) : z ∈ planarRegion g := by
  have h0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have hi : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.2
  have hz : (0 : ℝ) ≤ z.1 ∧ z.1 ≤ 3 * g := by
    simp only [petalCentre, mem_Icc] at h1
    constructor <;> linarith
  refine mem_planarRegion.2 ⟨by nlinarith [h2.1, h2.2, hz.1, hz.2], fun k => ?_⟩
  rcases lt_trichotomy k i with e | rfl | e
  · have e' := petalCentre_add_three_le e
    simp only [petalCentre, mem_Icc] at e' h1
    nlinarith [sq_nonneg z.2]
  · simpa [petalCentre] using h3
  · have e' := petalCentre_add_three_le e
    simp only [petalCentre, mem_Icc] at e' h1
    nlinarith [sq_nonneg z.2]

/-- Segments from a quarter circle round a hole to a point above the bundle left of it keep off
the hole. -/
theorem segment_subset_planarRegion_left (i : Fin g) {S C : ℝ} (hS : 0 ≤ S) (hC : 0 ≤ C)
    (hsc : S ^ 2 + C ^ 2 = 1) :
    segment ℝ (petalCentre i - 102 / 100 * S, 102 / 100 * C)
      ((petalCentre i - 3 / 2, 198 / 100) : ℝ × ℝ) ⊆ planarRegion g := by
  rintro z ⟨p, t, hp, ht, hpt, rfl⟩
  obtain rfl : p = 1 - t := by linarith
  have hS1 : S ≤ 1 := by nlinarith
  have hC1 : C ≤ 1 := by nlinarith
  set u := t * (3 / 2) + (1 - t) * (102 / 100 * S)
  set w := t * (198 / 100) + (1 - t) * (102 / 100 * C)
  rw [show (1 - t) • ((petalCentre i - 102 / 100 * S, 102 / 100 * C) : ℝ × ℝ) +
      t • (petalCentre i - 3 / 2, 198 / 100) = (petalCentre i - u, w) by
    ext <;> simp [u, w] <;> ring]
  have hu : 0 ≤ u ∧ u ≤ 3 / 2 := ⟨by positivity, by simp only [u]; nlinarith⟩
  have hw : 0 ≤ w ∧ w ≤ 2 := ⟨by positivity, by simp only [w]; nlinarith⟩
  -- the component along the radius of the moving end exceeds one
  have hlin : 102 / 100 ≤ u * S + w * C := by
    have e : u * S + w * C = 102 / 100 + t * (3 / 2 * S + 198 / 100 * C - 102 / 100) := by
      simp only [u, w]; linear_combination (1 - t) * (102 / 100) * hsc
    have h1 : (1 : ℝ) ≤ S + C := by nlinarith
    rw [e]
    nlinarith
  refine mem_planarRegion_left i ⟨?_, ?_⟩ ⟨?_, hw.2⟩ ?_ <;> dsimp only
  · linarith [hu.2]
  · linarith [hu.1]
  · linarith [hw.1]
  · nlinarith [sq_nonneg (u * C - w * S)]

/-! ### The loop of the window -/

variable {K : Type*} [Field K] {A : Kˣ} {δ : K}

/-- The circle round the axis of a smaller window as an upright loop. -/
theorem image_axisMeridian {ξ η : ℝ → ℝ} (hξs : ContDiff ℝ ∞ ξ) (hξ' : ∀ t, 0 < deriv ξ t)
    (hηs : ContDiff ℝ ∞ η) (hη' : ∀ t, 0 < deriv η t)
    (hξ : ∀ t, ξ t ∈ Ioo (3 / 2 : ℝ) (3 * g + 3 / 2))
    (hη : ∀ t, η t ∈ Ioo (-(26 / 25) : ℝ) (-(101 / 100))) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {W' : FibreWindow 𝓘(ℝ, ℝ × ℝ) (standardHandlebodyOrientation [g]) (regionProj g)}
    (hW : IsSubWindow (legWindow hξs hξ' hηs hη' hξ hη) W' (Prod.map f upperLevel))
    {u₀ u₁ : ℝ} (hu : u₀ < u₁) :
    tangentMap (𝓡 3) (𝓡 3) (Subtype.val : standardHandlebodyUnion [g] → Space) ''
        (framed (𝓡 3) W'.space '' axisMeridian 0) =
      uprightSupport (fun s => (ξ (f (3 / 4 * s)) - u₀) / (u₁ - u₀))
        (fun s => Real.sigmoid (6 * s)) (u₀, η (upperLevel 0)) (u₁, η (upperLevel 0))
        (-(deriv (η ∘ upperLevel) 0) / (u₁ - u₀)) := by
  set Φ : Space → Space := fun q =>
    !₂[ξ (f (q 0)), η (upperLevel (q 1)), Real.sigmoid (8 * q 2)]
  have hc : ContDiff ℝ ∞ (η ∘ upperLevel) := hηs.comp Skein.BoxAlgebra.contDiff_upperLevel
  have hΦ : ContDiff ℝ ∞ Φ := contDiff_euclidean.2 fun i => by
    fin_cases i
    exacts [hξs.comp (hf.comp (EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).contDiff),
      hc.comp (EuclideanSpace.proj (1 : Fin 3) : Space →L[ℝ] ℝ).contDiff,
      (contDiff_sigmoid.of_le le_top).comp
        (contDiff_const.mul (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).contDiff)]
  have hval : Subtype.val ∘ W'.space = Φ := funext fun q => by
    rw [hW.space]
    show (slabSpace (bandChart_mem_planarRegion hξ hη) _ : Space) = _
    rw [coe_slabSpace]
    ext i
    fin_cases i <;> simp [Φ, bandChart, verticalShear, Canon.planeProj]
  have hd : ∀ q : Space, q 1 = 0 → tangentMap (𝓡 3) (𝓡 3) Φ ⟨q, graphPt 0 1⟩ =
      spaceFramedPoint (Φ q) !₂[0, deriv (η ∘ upperLevel) 0, 0] := fun q hq => by
    refine TotalSpace.ext rfl (heq_of_eq ?_)
    show mfderiv (𝓡 3) (𝓡 3) Φ q (graphPt 0 1) = _
    rw [mfderiv_eq_fderiv]
    refine ((hΦ.differentiable (by simp) q).hasFDerivAt.hasLineDerivAt (graphPt 0 1)).unique ?_
    show HasDerivAt (fun t : ℝ => Φ (q + t • graphPt 0 1)) _ 0
    have h1 : HasDerivAt (η ∘ upperLevel) (deriv (η ∘ upperLevel) 0) 0 :=
      (hc.differentiable (by simp) 0).hasDerivAt
    have h2 := (h1.smul_const (!₂[0, 1, 0] : Space)).const_add
      (!₂[ξ (f (q 0)), 0, Real.sigmoid (8 * q 2)] : Space)
    refine (h2.congr_of_eventuallyEq (.of_forall fun t => ?_)).congr_deriv ?_
    · ext i
      fin_cases i <;> simp [Φ, graphPt, hq]
    · ext i
      fin_cases i <;> simp [spaceFramedPoint]
  have key : ∀ t, tangentMap (𝓡 3) (𝓡 3) Subtype.val
      (framed (𝓡 3) W'.space (graphPt (polarPt (3 / 4) (-(2 * π * t))) 0, graphPt 0 1)) =
      spaceFramedPoint (uprightLoop (fun s => (ξ (f (3 / 4 * s)) - u₀) / (u₁ - u₀))
          (fun s => Real.sigmoid (6 * s)) (u₀, η (upperLevel 0)) (u₁, η (upperLevel 0)) t)
        ((-(deriv (η ∘ upperLevel) 0) / (u₁ - u₀)) •
          !₂[η (upperLevel 0) - η (upperLevel 0), -(u₁ - u₀), 0]) := fun t => by
    rw [framed, ← tangentMap_comp_at _ ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt
      (by simp))
      (W'.isPositiveEmbedding.2.1.mdifferentiableAt (by simp)), hval, hd _ (by simp [graphPt])]
    have hne := (sub_pos.2 hu).ne'
    refine congrArg₂ spaceFramedPoint ?_ ?_
    · ext i
      fin_cases i <;> simp [Φ, uprightLoop, graphPt, polarPt, cn, sn, Real.cos_neg, Real.sin_neg]
      · field_simp
        ring
      · ring_nf
    · ext i
      fin_cases i <;> simp
      field_simp
      ring
  rw [image_image]
  ext y
  constructor
  · rintro ⟨_, ⟨θ, rfl⟩, rfl⟩
    refine ⟨-θ / (2 * π), (key _).symm.trans ?_⟩
    rw [show -(2 * π * (-θ / (2 * π))) = θ by field_simp]
  · rintro ⟨t, rfl⟩
    exact ⟨_, ⟨-(2 * π * t), rfl⟩, key t⟩

/-- **The loop of the window.** For a bunch of `n` legs after the first `k` there are an element `ℓ`
with the eigenvalue of a loop round the bunch, also on what comes through a clasp, and an upright
loop round this bunch, in a level of the band, which beside a link of each matching inside the
span gives the value of the matching followed by `ℓ`. -/
theorem exists_legLoop {a : Fin g → ℕ} {D : PlanarMatching 0 (petalSize a)} {ξ η : ℝ → ℝ}
    {hξs : ContDiff ℝ ∞ ξ} {hξ' : ∀ t, 0 < deriv ξ t}
    {hηs : ContDiff ℝ ∞ η} {hη' : ∀ t, 0 < deriv η t}
    {hξ : ∀ t, ξ t ∈ Ioo (3 / 2 : ℝ) (3 * g + 3 / 2)}
    {hη : ∀ t, η t ∈ Ioo (-(26 / 25) : ℝ) (-(101 / 100))}
    {x : Fin (petalSize a) → ℝ} (hx : ∀ r, ξ (x r) = petalRow a r) (hx1 : ∀ r, |x r| < 1)
    {L₀ : FramedLink (𝓡 3) (standardHandlebodyUnion [g])}
    (hL₀ : (inSpace L₀).support = framed (𝓡 3) (slabMap id) '' planarLift (petalNet a D))
    (hδA : δ = -(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) (hδ : δ ≠ 0)
    {val : TemperleyLieb δ (petalSize a) →ₗ[K]
      SkeinModule (standardHandlebodyOrientation [g]) K A}
    (hval : IsRowValue (legWindow hξs hξ' hηs hη' hξ hη)
      (outsideBox (legWindow hξs hξ' hηs hη' hξ hη) L₀) x val)
    {k n m : ℕ} (hnm : petalSize a = k + n + m) :
    ∃ (u₀ u₁ c₀ : ℝ) (N Z : ℝ → ℝ) (ℓ : TemperleyLieb δ n),
      (ContDiff ℝ ∞ N ∧ (∀ t, 0 < deriv N t) ∧ ContDiff ℝ ∞ Z ∧ (∀ t, 0 < deriv Z t) ∧
        N (-1) = 0 ∧ N 1 = 1 ∧ Z 0 = 1 / 2 ∧ ∀ t ∈ Icc (-1 : ℝ) 1, Z t ∈ Ioo (0 : ℝ) 1) ∧
      c₀ ≠ 0 ∧ TL.idCoeff ℓ = loopEigen A n ∧
      (∀ (c : ℕ) (P : TemperleyLieb δ c), TL.IsInternalClasp P →
        ∀ (G : TLCat.of δ n ⟶ TLCat.of δ c) (e : TLCat.of δ c ⟶ TLCat.of δ n)
          (M : PlanarMatching (petalSize a) (petalSize a)),
          val (TL.diagram δ M ≫ eqToHom (TL.of_congr hnm) ≫
              TL.tensorHom δ (TL.tensorHom δ (𝟙 (TLCat.of δ k)) (G ≫ P.asHom ≫ e ≫ ℓ.asHom))
                (𝟙 (TLCat.of δ m)) ≫ eqToHom (TL.of_congr hnm.symm)) =
            loopEigen A c • val (TL.diagram δ M ≫ eqToHom (TL.of_congr hnm) ≫
              TL.tensorHom δ (TL.tensorHom δ (𝟙 (TLCat.of δ k)) (G ≫ P.asHom ≫ e))
                (𝟙 (TLCat.of δ m)) ≫ eqToHom (TL.of_congr hnm.symm))) ∧
      u₀ < u₁ ∧
      (u₀ ∈ Ioo (3 / 2 : ℝ) (3 * g + 3 / 2) ∧ u₁ ∈ Ioo (3 / 2 : ℝ) (3 * g + 3 / 2)) ∧
      (∀ r : Fin (petalSize a), ((r : ℕ) < k → petalRow a r < u₀) ∧ (k ≤ r → u₀ < petalRow a r) ∧
        ((r : ℕ) < k + n → petalRow a r < u₁) ∧ (k + n ≤ r → u₁ < petalRow a r)) ∧
      η (upperLevel 0) ∈ Ioo (η 0) (-(101 / 100)) ∧
      ∀ M, ∃ (c : ℕ) (L X : FramedLink (𝓡 3) (standardHandlebodyUnion [g])),
        (inSpace L).image ⊆ legSpan a (η 0) ∧
        (inSpace X).support = uprightSupport N Z (u₀, η (upperLevel 0)) (u₁, η (upperLevel 0)) c₀ ∪
          (inSpace L).support ∧
        SkeinModule.mk (standardHandlebodyOrientation [g]) K A L = δ ^ c • val (TL.diagram δ M) ∧
        SkeinModule.mk (standardHandlebodyOrientation [g]) K A X = δ ^ c •
          val (TL.diagram δ M ≫ eqToHom (TL.of_congr hnm) ≫
            TL.tensorHom δ (TL.tensorHom δ (𝟙 (TLCat.of δ k)) ℓ.asHom) (𝟙 (TLCat.of δ m)) ≫ eqToHom
                (TL.of_congr hnm.symm)) := by
  have hrow := (exists_legRow hξs hξ' hηs hη' hξ hη hx hx1 hL₀).1
  obtain ⟨f, ℓ, hf, hf', hin, hrange, hℓ, hclasp, H⟩ : ∃ (f : ℝ → ℝ) (ℓ : TemperleyLieb δ n),
      ContDiff ℝ ∞ f ∧ (∀ t, 0 < deriv f t) ∧
      (∀ r : Fin (petalSize a), k ≤ (r : ℕ) → (r : ℕ) < k + n →
        x r ∈ f '' Ioo (-(3 / 4)) (3 / 4)) ∧
      (∀ t, |f t| < 1 ∧ (∀ r : Fin (petalSize a), (r : ℕ) < k → x r < f t) ∧
        ∀ r : Fin (petalSize a), k + n ≤ (r : ℕ) → f t < x r) ∧
      TL.idCoeff ℓ = loopEigen A n ∧
      (∀ (c : ℕ) (P : TemperleyLieb δ c), TL.IsInternalClasp P →
        ∀ (G : TLCat.of δ n ⟶ TLCat.of δ c) (e : TLCat.of δ c ⟶ TLCat.of δ n)
          (M : PlanarMatching (petalSize a) (petalSize a)),
          val (TL.diagram δ M ≫ eqToHom (TL.of_congr hnm) ≫
              TL.tensorHom δ (TL.tensorHom δ (𝟙 (TLCat.of δ k)) (G ≫ P.asHom ≫ e ≫ ℓ.asHom))
                (𝟙 (TLCat.of δ m)) ≫ eqToHom (TL.of_congr hnm.symm)) =
            loopEigen A c • val (TL.diagram δ M ≫ eqToHom (TL.of_congr hnm) ≫
              TL.tensorHom δ (TL.tensorHom δ (𝟙 (TLCat.of δ k)) (G ≫ P.asHom ≫ e))
                (𝟙 (TLCat.of δ m)) ≫ eqToHom (TL.of_congr hnm.symm))) ∧
      ∀ M, ∃ (W' : FibreWindow 𝓘(ℝ, ℝ × ℝ) (standardHandlebodyOrientation [g]) (regionProj g))
        (c : ℕ) (L X : FramedLink (𝓡 3) (standardHandlebodyUnion [g])),
        IsSubWindow (legWindow hξs hξ' hηs hη' hξ hη) W' (Prod.map f upperLevel) ∧
        Realises (legWindow hξs hξ' hηs hη' hξ hη)
          (outsideBox (legWindow hξs hξ' hηs hη' hξ hη) L₀) x M c L ∧
        X.support = L.support ∪ framed (𝓡 3) W'.space '' axisMeridian 0 ∧
        (∀ S, Skein.BoxAlgebra.IsFlatOver (legWindow hξs hξ' hηs hη' hξ hη) L S →
          ∀ z ∈ S, 0 < z.2 → ∃ i, z.1 = x i) ∧
        SkeinModule.mk (standardHandlebodyOrientation [g]) K A L = δ ^ c • val (TL.diagram δ M) ∧
        SkeinModule.mk (standardHandlebodyOrientation [g]) K A X = δ ^ c •
          val (TL.diagram δ M ≫ eqToHom (TL.of_congr hnm) ≫
            TL.tensorHom δ (TL.tensorHom δ (𝟙 (TLCat.of δ k)) ℓ.asHom) (𝟙 (TLCat.of δ m)) ≫ eqToHom
                (TL.of_congr hnm.symm)) := by
    clear hx hx1 hL₀
    revert x val
    generalize petalSize a = N at hnm
    subst hnm
    intro x val hval hrow
    obtain ⟨f, ℓ, h1, h2, h3, h4, h5, h6, H⟩ := hrow.exists_encircled (by simp)
      (isIntervalBundleWithZeroSection_regionProj g) hδA hδ hval
    refine ⟨f, ℓ, h1, h2, fun r hk hr => ?_, fun t => ⟨(h4 t).1, fun r hr => ?_, fun r hr => ?_⟩,
      h5, fun c P hP G e M => by simpa using h6 c P hP G e M, fun M => ?_⟩
    · simpa [Fin.castAdd, Fin.natAdd, Nat.add_sub_cancel' hk] using h3 ⟨r - k, by omega⟩
    · simpa [Fin.castAdd] using (h4 t).2.1 ⟨r, hr⟩
    · simpa [Fin.natAdd, Nat.add_sub_cancel' hr] using
        (h4 t).2.2 ⟨r - (k + n), by have := r.isLt; omega⟩
    · simpa using H M
  have hmξ := strictMono_of_deriv_pos hξ'
  have hmf := strictMono_of_deriv_pos hf'
  have hmη := strictMono_of_deriv_pos hη'
  set u₀ := ξ (f (-(3 / 4)))
  set u₁ := ξ (f (3 / 4))
  have hu : u₀ < u₁ := hmξ (hmf (by norm_num))
  have hκ : 0 < deriv (η ∘ upperLevel) 0 := by
    rw [deriv_comp _ (hηs.differentiable (by simp) _)
      (Skein.BoxAlgebra.contDiff_upperLevel.differentiable (by simp) _)]
    exact mul_pos (hη' _) (Skein.BoxAlgebra.deriv_upperLevel_pos _)
  have hins : ∀ r : Fin (petalSize a), k ≤ (r : ℕ) → (r : ℕ) < k + n →
      u₀ < petalRow a r ∧ petalRow a r < u₁ := fun r hk hr => by
    obtain ⟨t, ht, e⟩ := hin r hk hr
    rw [← hx r, ← e]
    exact ⟨hmξ (hmf ht.1), hmξ (hmf ht.2)⟩
  refine ⟨u₀, u₁, -(deriv (η ∘ upperLevel) 0) / (u₁ - u₀),
    fun s => (ξ (f (3 / 4 * s)) - u₀) / (u₁ - u₀), fun s => Real.sigmoid (6 * s), ℓ,
    ⟨((hξs.comp (hf.comp (contDiff_const.mul contDiff_id))).sub contDiff_const).div_const _,
      fun s => ?_, (contDiff_sigmoid.of_le le_top).comp (contDiff_const.mul contDiff_id),
      fun s => ?_, by simp [u₀], ?_, ?_, fun t _ => ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩⟩,
    div_ne_zero (neg_ne_zero.2 hκ.ne') (sub_pos.2 hu).ne', hℓ, hclasp, hu, ⟨hξ _, hξ _⟩,
    fun r => ⟨fun hr => ?_, fun hk => ?_, fun hr => ?_, fun hr => ?_⟩,
    ⟨hmη (Skein.BoxAlgebra.upperLevel_pos 0), (hη _).2⟩, fun M => ?_⟩
  · have h1 : HasDerivAt (fun s => f (3 / 4 * s)) (deriv f (3 / 4 * s) * (3 / 4 * 1)) s :=
      (hf.differentiable (by simp) _).hasDerivAt.comp s ((hasDerivAt_id s).const_mul _)
    have h2 : HasDerivAt (fun s => (ξ (f (3 / 4 * s)) - u₀) / (u₁ - u₀))
        (deriv ξ (f (3 / 4 * s)) * (deriv f (3 / 4 * s) * (3 / 4 * 1)) / (u₁ - u₀)) s :=
      ((((hξs.differentiable (by simp) _).hasDerivAt).comp s h1).sub_const _).div_const _
    rw [h2.deriv]
    exact div_pos (mul_pos (hξ' _) (mul_pos (hf' _) (by norm_num))) (sub_pos.2 hu)
  · have h1 : HasDerivAt (fun s => Real.sigmoid (6 * s))
        (Real.sigmoid (6 * s) * (1 - Real.sigmoid (6 * s)) * (6 * 1)) s :=
      (Real.hasDerivAt_sigmoid _).comp s ((hasDerivAt_id s).const_mul _)
    rw [h1.deriv]
    exact mul_pos (mul_pos (Real.sigmoid_pos _) (sub_pos.2 (Real.sigmoid_lt_one _))) (by norm_num)
  · simp [u₁, (sub_pos.2 hu).ne']
  · norm_num [Real.sigmoid_zero]
  · exact hx r ▸ hmξ ((hrange _).2.1 r hr)
  · rcases lt_or_ge (r : ℕ) (k + n) with hr | hr
    · exact (hins r hk hr).1
    · exact hx r ▸ hmξ ((hrange _).2.2 r hr)
  · rcases lt_or_ge (r : ℕ) k with hk | hk
    · exact hx r ▸ hmξ ((hrange _).2.1 r hk)
    · exact (hins r hk hr).2
  · exact hx r ▸ hmξ ((hrange _).2.2 r hr)
  obtain ⟨W', c, L, X, hW, hre, hX, hline, hL, hXv⟩ := H M
  obtain ⟨lo, U, -, hU, hsupp, hbd, S, hS, hband⟩ :=
    exists_legBottom hξs hξ' hηs hη' hξ hη hx hx1 hL₀ hre
  refine ⟨c, L, X, ?_, ?_, hL, hXv⟩
  · rw [FramedLink.image, hsupp, proj_image_framed_planarLift]
    rintro _ ⟨q, hq, rfl⟩
    refine ⟨by simp, ?_⟩
    rcases hq with hq | hq
    · refine .inl ⟨by simpa using (hbd q hq).1, ⟨by simpa using (hbd q hq).2.2,
        by simpa using (hU.level_mem hq).2⟩, fun h => ?_⟩
      replace h : η 0 < q.2 := by simpa using h
      rcases hband q hq ((hmη (by norm_num : (-1 : ℝ) < 0)).trans h) with ⟨z, hz, rfl⟩ | ⟨r, hr⟩
      · obtain ⟨i, hi⟩ := hline S hS z hz (hmη.lt_iff_lt.1 h)
        exact ⟨i, by simpa [bandChart, ← hx i] using congrArg ξ hi⟩
      · exact ⟨r, by simpa using hr⟩
    · obtain ⟨j, i, hji⟩ := mem_iUnion₂.1 hq
      exact .inr ⟨j, i, by simpa using hji⟩
  · rw [inSpace, FramedLink.support_map, hX, image_union, union_comm]
    congr 1
    · exact image_axisMeridian hξs hξ' hηs hη' hξ hη hf hW hu
    · exact (FramedLink.support_map ..).symm

/-! ### The slides -/

variable {R : Type*} [CommRing R] {A' : Rˣ} {N Z : ℝ → ℝ}
  (hN : ContDiff ℝ ∞ N) (hN' : ∀ x, 0 < deriv N x) (hZ : ContDiff ℝ ∞ Z)
  (hZ' : ∀ x, 0 < deriv Z x) (hN0 : N (-1) = 0) (hN1 : N 1 = 1) (hZ0 : Z 0 = 1 / 2)
  (hZmem : ∀ x ∈ Icc (-1 : ℝ) 1, Z x ∈ Ioo (0 : ℝ) 1)
  {a : Fin g → ℕ} {y₀ y₁ u₀ u₁ : ℝ}
  {L : FramedLink (𝓡 3) (standardHandlebodyUnion [g])} (hL : (inSpace L).image ⊆ legSpan a y₀)
include hN hN' hZ hZ' hN0 hN1 hZ0 hZmem hL

/-- A slide with end points on straight paths. -/
theorem exists_line_slide {p p' q q' : ℝ × ℝ}
    (hne : ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • p + s • p' ≠ (1 - s) • q + s • q')
    (hseg : ∀ s ∈ Icc (0 : ℝ) 1,
      segment ℝ ((1 - s) • p + s • p') ((1 - s) • q + s • q') ⊆ planarRegion g)
    (hp : ∀ z ∈ segment ℝ p p', ∀ x ∈ legSpan a y₀, (x 0, x 1) ≠ z)
    (hq : ∀ z ∈ segment ℝ q q', ∀ x ∈ legSpan a y₀, (x 0, x 1) ≠ z)
    {c c' : ℝ} (hc : c ≠ 0) (hc' : c' ≠ 0) {X : FramedLink (𝓡 3) (standardHandlebodyUnion [g])}
    (hX : (inSpace X).support = uprightSupport N Z p q c ∪ (inSpace L).support) :
    ∃ X' : FramedLink (𝓡 3) (standardHandlebodyUnion [g]),
      (inSpace X').support = uprightSupport N Z p' q' c' ∪ (inSpace L).support ∧
        bhmvStateSpace.vector R A' X = bhmvStateSpace.vector R A' X' := by
  have hmem : ∀ {u v : ℝ × ℝ}, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • u + s • v ∈ segment ℝ u v :=
    fun s hs => ⟨1 - s, s, sub_nonneg.2 hs.2, hs.1, sub_add_cancel _ _, rfl⟩
  obtain ⟨X', hX', h⟩ := SegmentSlide.exists_slide_vector (R := R) (A := A') hN hN' hZ hZ' hN0 hN1
    hZ0 hZmem (fun x hx => (hL hx).1) (P := fun s => (1 - s) • p + s • p')
    (Q := fun s => (1 - s) • q + s • q') (by fun_prop) (by fun_prop) hne hseg
    (fun s hs x hx => hp _ (hmem s hs) x (hL hx)) (fun s hs x hx => hq _ (hmem s hs) x (hL hx))
    hc hc' (L := X) (by simpa using hX)
  exact ⟨X', by simpa using hX', h⟩

omit hN hN' hZ hZ' hN0 hN1 hZ0 hZmem hL in
/-- A point of a segment along an axis. -/
theorem mem_segment_axes {p q z : ℝ × ℝ} (hz : z ∈ segment ℝ p q) :
    (p.1 = q.1 → z.1 = p.1 ∧ z.2 ∈ uIcc p.2 q.2) ∧
      (p.2 = q.2 → z.2 = p.2 ∧ z.1 ∈ uIcc p.1 q.1) := by
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := hz
  refine ⟨fun e => ⟨?_, ?_⟩, fun e => ⟨?_, ?_⟩⟩
  · simp [← e, ← add_mul, huv]
  · rw [← segment_eq_uIcc]; exact ⟨u, v, hu, hv, huv, rfl⟩
  · simp [← e, ← add_mul, huv]
  · rw [← segment_eq_uIcc]; exact ⟨u, v, hu, hv, huv, rfl⟩

/-- The last slide along the level of the band. -/
theorem vector_eq_of_level (hy₁ : y₁ ∈ Ioo y₀ (-(101 / 100))) (hy₀ : -(3 / 2) < y₀) (hg : 0 < g)
    {v₀ v₁ : ℝ} (hv : v₀ < v₁) (hu : u₀ < u₁)
    (hv' : v₀ ∈ Icc (1 : ℝ) (3 * g + 3 / 2) ∧ v₁ ∈ Icc (1 : ℝ) (3 * g + 3 / 2))
    (hu' : u₀ ∈ Icc (1 : ℝ) (3 * g + 3 / 2) ∧ u₁ ∈ Icc (1 : ℝ) (3 * g + 3 / 2))
    (h₀ : ∀ r, petalRow a r ∉ uIcc v₀ u₀) (h₁ : ∀ r, petalRow a r ∉ uIcc v₁ u₁)
    {c c' : ℝ} (hc : c ≠ 0) (hc' : c' ≠ 0)
    {X X' : FramedLink (𝓡 3) (standardHandlebodyUnion [g])}
    (hX : (inSpace X).support = uprightSupport N Z (v₀, y₁) (v₁, y₁) c ∪ (inSpace L).support)
    (hX' : (inSpace X').support = uprightSupport N Z (u₀, y₁) (u₁, y₁) c' ∪ (inSpace L).support) :
    bhmvStateSpace.vector R A' X = bhmvStateSpace.vector R A' X' := by
  have hclear : ∀ {v u : ℝ}, (∀ r, petalRow a r ∉ uIcc v u) →
      ∀ z ∈ segment ℝ ((v, y₁) : ℝ × ℝ) (u, y₁), ∀ x ∈ legSpan a y₀, (x 0, x 1) ≠ z :=
    fun {v u} h z hz x hx e => by
      obtain ⟨e2, e1⟩ := (mem_segment_axes hz).2 rfl
      obtain ⟨-, -, -, -, hrow, -⟩ := legSpan_spec hx
      subst e
      dsimp only at e1 e2
      obtain ⟨r, hr⟩ := hrow (by linarith [hy₁.1]) (by linarith [hy₁.2])
      exact h r (hr ▸ e1)
  have hy : y₁ ∈ Ico (-2 : ℝ) (-1) := ⟨by linarith [hy₁.1], by linarith [hy₁.2]⟩
  obtain ⟨X₂, hX₂, h⟩ := exists_line_slide (R := R) (A' := A') hN hN' hZ hZ' hN0 hN1 hZ0 hZmem hL
    (p := (v₀, y₁)) (p' := (u₀, y₁)) (q := (v₁, y₁)) (q' := (u₁, y₁))
    (fun s hs e => by
      have := congrArg Prod.fst e
      simp at this
      rcases eq_or_lt_of_le hs.1 with e0 | e0
      · subst e0; linarith
      · nlinarith [mul_le_mul_of_nonneg_left hv.le (sub_nonneg.2 hs.2),
          mul_lt_mul_of_pos_left hu e0])
    (fun s hs => by
      have hcv : Convex ℝ (Icc (1 : ℝ) (3 * g + 3 / 2) ×ˢ Ico (-2 : ℝ) (-1)) :=
        (convex_Icc _ _).prod (convex_Ico _ _)
      exact segment_subset_planarRegion_below hg
        (hcv ⟨hv'.1, hy⟩ ⟨hu'.1, hy⟩ (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel _ _))
        (hcv ⟨hv'.2, hy⟩ ⟨hu'.2, hy⟩ (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel _ _)))
    (hclear h₀) (hclear h₁) hc hc' hX
  refine h.trans (congrArg Submodule.Quotient.mk (SkeinModule.mk_eq_mk_of_isIsotopic
    (FramedLink.isIsotopic_of_support_eq ?_)))
  refine ((injective_tangentMap (I := 𝓡 3) (J := 𝓡 3)
    (Subtype.val_injective : Injective (Subtype.val : standardHandlebodyUnion [g] → Space))
    fun p => (ManifoldOrientation.bijective_differential_val (I := 𝓡 3)
      (standardHandlebodyUnion [g]) p).1).image_injective ?_)
  have hmap : ∀ L : FramedLink (𝓡 3) (standardHandlebodyUnion [g]),
      tangentMap (𝓡 3) (𝓡 3) Subtype.val '' L.support = (inSpace L).support := fun L =>
    (FramedLink.support_map ..).symm
  rw [hmap, hmap]
  exact hX₂.trans hX'.symm

/-- **A plane between legs.** An operator that adds the upright loops of a plane across the first
axis below the holes adds the loop of the window round the legs left of the plane. -/
theorem vector_eq_of_adds_cutKind {κ : LoopKind [g]} (hκ : κ.toFun = turnAxes)
    {T : Module.End R (bhmvStateSpace R A' [g])} (hT : κ.Adds T) {v : ℝ}
    (hv : v ∈ Icc (2 : ℝ) (3 * g + 3 / 2)) (hleg : ∀ r, petalRow a r ≠ v)
    (hy₁ : y₁ ∈ Ioo y₀ (-(101 / 100))) (hy₀ : -(3 / 2) < y₀) (hu : u₀ < u₁)
    (hallowed : ∀ S : LoopShape, S.height = v → (∀ t ∈ Icc (-1 : ℝ) 1,
      S.fst t ∈ Icc (-(19 / 10)) y₁ ∧ S.snd t ∈ Ioo (0 : ℝ) 1) → κ.Allowed S)
    (havoid : ∀ S : LoopShape, S.height = v →
      Icc (-(3 / 2)) y₀ ⊆ Ioo (S.fst (-(7 / 10))) (S.fst (7 / 10)) →
      (1 / 2 : ℝ) ∈ Ioo (S.snd (-(7 / 10))) (S.snd (7 / 10)) → κ.Avoids S (inSpace L).image)
    (hu' : u₀ ∈ Ioo (3 / 2 : ℝ) (3 * g + 3 / 2) ∧ u₁ ∈ Ioo (3 / 2 : ℝ) (3 * g + 3 / 2))
    (hcut : ∀ r, u₀ < petalRow a r ∧ (petalRow a r < v → petalRow a r < u₁) ∧
      (v < petalRow a r → u₁ < petalRow a r))
    {c₀ : ℝ} (hc₀ : c₀ ≠ 0) {X : FramedLink (𝓡 3) (standardHandlebodyUnion [g])}
    (hX : (inSpace X).support = uprightSupport N Z (u₀, y₁) (u₁, y₁) c₀ ∪ (inSpace L).support) :
    T (bhmvStateSpace.vector R A' L) = bhmvStateSpace.vector R A' X := by
  have hg : 0 < g := by
    rcases Nat.eq_zero_or_pos g with rfl | h
    · simp at hv; linarith [hv.1, hv.2]
    · exact h
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hsp := fun x (hx : x ∈ (inSpace L).image) => legSpan_spec (hL hx)
  have hy : y₁ ∈ Ico (-2 : ℝ) (-1) := ⟨by linarith [hy₁.1], by linarith [hy₁.2]⟩
  have hp : ∀ x ∈ legSpan a y₀, ∀ w : ℝ, (x 0, x 1) ≠ (w, -(19 / 10)) := fun x hx w e => by
    linarith [(legSpan_spec hx).2.2.1, congrArg Prod.snd e]
  have hq : ∀ x ∈ legSpan a y₀, (x 0, x 1) ≠ (v, y₁) := fun x hx e => by
    obtain ⟨e0, e1⟩ := Prod.ext_iff.1 e
    dsimp only at e0 e1
    obtain ⟨r, hr⟩ := (legSpan_spec hx).2.2.2.2.1 (by linarith [hy₁.1]) (by linarith [hy.2])
    exact hleg r (hr.symm.trans e0)
  obtain ⟨X₁, c₁, hc₁, hX₁, hT₁⟩ := SegmentSlide.exists_upright_of_adds hN hN' hZ hZ' hN0 hN1 hZ0
    hZmem (fun x hx => (hsp x hx).1) hκ hT (h := v) (p := -(19 / 10)) (q := y₁) (a := -(3 / 2))
    (b := y₀) (by norm_num) hy₀.le hy₁.1 hallowed havoid (fun x hx => hp x (hL hx) v)
    (fun x hx => hq x (hL hx))
  rw [hT₁]
  have hcv : Convex ℝ (Icc (1 : ℝ) (3 * g + 3 / 2) ×ˢ Ico (-2 : ℝ) (-1)) :=
    (convex_Icc _ _).prod (convex_Ico _ _)
  have hv₀ : (v, -(19 / 10)) ∈ Icc (1 : ℝ) (3 * g + 3 / 2) ×ˢ Ico (-2 : ℝ) (-1) :=
    ⟨⟨by linarith [hv.1], hv.2⟩, by norm_num, by norm_num⟩
  have hw₀ : ((11 / 10, -(19 / 10)) : ℝ × ℝ) ∈ Icc (1 : ℝ) (3 * g + 3 / 2) ×ˢ Ico (-2 : ℝ) (-1) :=
    ⟨⟨by norm_num, by dsimp only; linarith⟩, by norm_num, by norm_num⟩
  have hw₁ : ((11 / 10, y₁) : ℝ × ℝ) ∈ Icc (1 : ℝ) (3 * g + 3 / 2) ×ˢ Ico (-2 : ℝ) (-1) :=
    ⟨⟨by norm_num, by dsimp only; linarith⟩, hy⟩
  have hv₁ : (v, y₁) ∈ Icc (1 : ℝ) (3 * g + 3 / 2) ×ˢ Ico (-2 : ℝ) (-1) :=
    ⟨⟨by linarith [hv.1], hv.2⟩, hy⟩
  have hqs : ∀ z ∈ segment ℝ ((v, y₁) : ℝ × ℝ) (v, y₁), ∀ x ∈ legSpan a y₀, (x 0, x 1) ≠ z :=
    fun z hz x hx => by
      rw [segment_same] at hz
      exact hz ▸ hq x hx
  -- under everything to the left
  obtain ⟨X₂, hX₂, h₂⟩ := exists_line_slide (R := R) (A' := A') hN hN' hZ hZ' hN0 hN1 hZ0 hZmem hL
    (p := (v, -(19 / 10))) (p' := (11 / 10, -(19 / 10))) (q := (v, y₁)) (q' := (v, y₁))
    (fun s hs e => by
      have := congrArg Prod.snd e
      simp at this
      nlinarith [hy.2, hy.1, hy₁.1])
    (fun s hs => segment_subset_planarRegion_below hg
      (hcv hv₀ hw₀ (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel _ _))
      (by rw [← add_smul, sub_add_cancel, one_smul]; exact hv₁))
    (fun z hz x hx e => by
      obtain ⟨e2, -⟩ := (mem_segment_axes hz).2 rfl
      subst e
      dsimp only at e2
      linarith [(legSpan_spec hx).2.2.1])
    hqs hc₁ hc₁ hX₁
  -- up to the level
  obtain ⟨X₃, hX₃, h₃⟩ := exists_line_slide (R := R) (A' := A') hN hN' hZ hZ' hN0 hN1 hZ0 hZmem hL
    (p := (11 / 10, -(19 / 10))) (p' := (11 / 10, y₁)) (q := (v, y₁)) (q' := (v, y₁))
    (fun s hs e => by
      have := congrArg Prod.fst e
      simp [← add_mul] at this
      linarith [hv.1])
    (fun s hs => segment_subset_planarRegion_below hg
      (hcv hw₀ hw₁ (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel _ _))
      (by rw [← add_smul, sub_add_cancel, one_smul]; exact hv₁))
    (fun z hz x hx e => by
      obtain ⟨e1, -⟩ := (mem_segment_axes hz).1 rfl
      subst e
      dsimp only at e1
      linarith [(legSpan_spec hx).2.1])
    hqs hc₁ hc₁ hX₂
  rw [h₂, h₃]
  refine vector_eq_of_level hN hN' hZ hZ' hN0 hN1 hZ0 hZmem hL hy₁ hy₀ hg
    (v₀ := 11 / 10) (v₁ := v) (by linarith [hv.1]) hu
    ⟨⟨by norm_num, by linarith⟩, by linarith [hv.1], hv.2⟩
    ⟨⟨by linarith [hu'.1.1], hu'.1.2.le⟩, by linarith [hu'.2.1], hu'.2.2.le⟩
    (fun r h => ?_) (fun r h => ?_) hc₁ hc₀ hX₃ hX
  · rw [uIcc_of_le (by linarith [hu'.1.1])] at h
    linarith [h.2, (hcut r).1]
  · obtain ⟨-, h1, h2⟩ := hcut r
    rcases lt_or_gt_of_ne (hleg r) with e | e
    · rcases mem_uIcc.1 h with h' | h' <;> linarith [h'.1, h'.2, h1 e]
    · rcases mem_uIcc.1 h with h' | h' <;> linarith [h'.1, h'.2, h2 e]

/-- An operator that adds the upright loops over a segment of a plane off the legs, which below
the caps or between the petals meets them nowhere above the window, adds the loop of the window
round the legs left of the plane. -/
theorem vector_eq_of_adds_sectionKind {T : Module.End R (bhmvStateSpace R A' [g])} {c lo hi : ℝ}
    {hlh : lo < hi} {hin hend}
    (hT : (sectionKind (g := g) c lo hi hlh hin hend).Adds T)
    (hc : c ∈ Icc (2 : ℝ) (3 * g + 3 / 2)) (hleg : ∀ r, petalRow a r ≠ c)
    (hlo : lo < -(19 / 10)) (hhi : -(101 / 100) ≤ hi)
    (hclear : hi ≤ 21 / 20 ∨ ∀ j : Fin g, 6 / 5 ≤ |c - petalCentre j|)
    (hy₁ : y₁ ∈ Ioo y₀ (-(101 / 100))) (hy₀ : -(3 / 2) < y₀) (hu : u₀ < u₁)
    (hu' : u₀ ∈ Ioo (3 / 2 : ℝ) (3 * g + 3 / 2) ∧ u₁ ∈ Ioo (3 / 2 : ℝ) (3 * g + 3 / 2))
    (hcut : ∀ r, u₀ < petalRow a r ∧ (petalRow a r < c → petalRow a r < u₁) ∧
      (c < petalRow a r → u₁ < petalRow a r))
    {c₀ : ℝ} (hc₀ : c₀ ≠ 0) {X : FramedLink (𝓡 3) (standardHandlebodyUnion [g])}
    (hX : (inSpace X).support = uprightSupport N Z (u₀, y₁) (u₁, y₁) c₀ ∪ (inSpace L).support) :
    T (bhmvStateSpace.vector R A' L) = bhmvStateSpace.vector R A' X := by
  refine vector_eq_of_adds_cutKind hN hN' hZ hZ' hN0 hN1 hZ0 hZmem hL rfl hT hc hleg hy₁ hy₀ hu
    (fun S hS h => ⟨hS, fun t ht => ⟨⟨by linarith [(h t ht).1.1],
      by linarith [(h t ht).1.2, hy₁.2]⟩, (h t ht).2⟩⟩)
    (fun S _ h1 h2 x hx e hx1 => ?_) hu' hcut hc₀ hX
  obtain ⟨e2, -, e1, -, hrow, hcap, -⟩ := legSpan_spec (hL hx)
  refine ⟨h1 ⟨e1, not_lt.1 fun hlt => ?_⟩, e2 ▸ h2⟩
  by_cases hb : x 1 < 21 / 20
  · obtain ⟨s, hs⟩ := hrow hlt hb
    exact hleg s (hs.symm.trans e)
  rcases hclear with h | h
  · linarith [hx1.2, not_lt.1 hb]
  · obtain ⟨j, hj⟩ := hcap (by linarith [not_lt.1 hb])
    linarith [h j, e ▸ hj]

/-- **The chord.** An operator that adds the upright loops over the chord behind a hole adds the
loop of the window round the legs up to that chord. -/
theorem vector_eq_of_adds_chordKind (i : Fin g) {T : Module.End R (bhmvStateSpace R A' [g])}
    (hT : (chordKind (g := g) i.isLt).Adds T) (hy₁ : y₁ ∈ Ioo y₀ (-(101 / 100)))
    (hy₀ : -(3 / 2) < y₀) (hu : u₀ < u₁)
    (hu' : u₀ ∈ Ioo (3 / 2 : ℝ) (3 * g + 3 / 2) ∧ u₁ ∈ Ioo (3 / 2 : ℝ) (3 * g + 3 / 2))
    {n : ℕ} (hn : n = ∑ m ∈ Finset.Iio i, 2 * a m + a i + a i)
    (hcut : ∀ r : Fin (petalSize a), u₀ < petalRow a r ∧
      ((r : ℕ) < n → petalRow a r < u₁) ∧ (n ≤ r → u₁ < petalRow a r))
    {c₀ : ℝ} (hc₀ : c₀ ≠ 0) {X : FramedLink (𝓡 3) (standardHandlebodyUnion [g])}
    (hX : (inSpace X).support = uprightSupport N Z (u₀, y₁) (u₁, y₁) c₀ ∪ (inSpace L).support) :
    T (bhmvStateSpace.vector R A' L) = bhmvStateSpace.vector R A' X := by
  have hi0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have hi1 : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.2
  obtain ⟨hR, hR2⟩ := StandardSurface.rim_chord (g := g) i.isLt
  set c := StandardSurface.chordAbscissa i with hc
  have hce : c = petalCentre i + 3 / 2 := by
    simp only [c, StandardSurface.chordAbscissa, petalCentre]; ring
  have hcb : 9 / 2 ≤ c ∧ c ≤ 3 * g + 3 / 2 := by
    simp only [c, StandardSurface.chordAbscissa]; constructor <;> linarith
  have hRb : (19 / 10 : ℝ) < StandardSurface.rim g c := by nlinarith
  have hside : ∀ r : Fin (petalSize a), ((r : ℕ) < n → petalRow a r < c) ∧
      (n ≤ r → c < petalRow a r) := fun r => by
    obtain ⟨p1, p2, p3, p4⟩ := petalRow_bundles a i r
    simp only [mem_Ioo] at p2 p3
    subst hn
    refine ⟨fun h => ?_, fun h => by linarith [p4 h]⟩
    set O := ∑ m ∈ Finset.Iio i, 2 * a m
    rcases lt_or_ge (r : ℕ) O with h₁ | h₁
    · linarith [p1 h₁]
    rcases lt_or_ge (r : ℕ) (O + a i) with h₂ | h₂
    · linarith [(p2 h₁ h₂).2]
    · linarith [(p3 h₂ h).2]
  refine vector_eq_of_adds_sectionKind hN hN' hZ hZ' hN0 hN1 hZ0 hZmem hL hT
    ⟨by linarith, hcb.2⟩ (fun r e => ?_) (by linarith) (by linarith) (.inr fun j => ?_) hy₁ hy₀ hu
    hu' (fun r => ⟨(hcut r).1, fun h => (hcut r).2.1 ?_, fun h => (hcut r).2.2 ?_⟩) hc₀ hX
  · rcases lt_or_ge (r : ℕ) n with h | h
    · exact ((hside r).1 h).ne e
    · exact ((hside r).2 h).ne' e
  · rcases le_or_gt j i with h | h
    · have : petalCentre j ≤ petalCentre i := by
        rcases eq_or_lt_of_le h with rfl | h
        · rfl
        · linarith [petalCentre_add_three_le h]
      exact le_trans (by linarith) (le_abs_self _)
    · exact le_trans (by linarith [petalCentre_add_three_le h]) (neg_le_abs _)
  · by_contra h'
    linarith [(hside r).2 (not_lt.1 h')]
  · by_contra h'
    linarith [(hside r).1 (not_le.1 h')]

/-- **The lower segment.** An operator that adds the upright loops across a hole on the negative
side adds the loop of the window round the legs left of the middle of that hole. -/
theorem vector_eq_of_adds_lowerKind (i : Fin g) {T : Module.End R (bhmvStateSpace R A' [g])}
    (hT : (lowerKind (g := g) i.isLt).Adds T) (hy₁ : y₁ ∈ Ioo y₀ (-(101 / 100)))
    (hy₀ : -(3 / 2) < y₀) (hu : u₀ < u₁)
    (hu' : u₀ ∈ Ioo (3 / 2 : ℝ) (3 * g + 3 / 2) ∧ u₁ ∈ Ioo (3 / 2 : ℝ) (3 * g + 3 / 2))
    {n : ℕ} (hn : n = ∑ m ∈ Finset.Iio i, 2 * a m + a i)
    (hcut : ∀ r : Fin (petalSize a), u₀ < petalRow a r ∧
      ((r : ℕ) < n → petalRow a r < u₁) ∧ (n ≤ r → u₁ < petalRow a r))
    {c₀ : ℝ} (hc₀ : c₀ ≠ 0) {X : FramedLink (𝓡 3) (standardHandlebodyUnion [g])}
    (hX : (inSpace X).support = uprightSupport N Z (u₀, y₁) (u₁, y₁) c₀ ∪ (inSpace L).support) :
    T (bhmvStateSpace.vector R A' L) = bhmvStateSpace.vector R A' X := by
  have hi0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have hi1 : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.2
  set c := StandardSurface.holeAbscissa i with hc
  have hce : c = petalCentre i := rfl
  have hcb : 3 ≤ c ∧ c ≤ 3 * g := by
    simp only [c, StandardSurface.holeAbscissa]; constructor <;> linarith
  have hR : (19 / 10 : ℝ) < StandardSurface.rim g c := Real.lt_sqrt_of_sq_lt (by nlinarith)
  have hside : ∀ r : Fin (petalSize a), ((r : ℕ) < n → petalRow a r < c) ∧
      (n ≤ r → c < petalRow a r) := fun r => by
    obtain ⟨p1, p2, p3, p4⟩ := petalRow_bundles a i r
    simp only [mem_Ioo] at p2 p3
    subst hn
    set O := ∑ m ∈ Finset.Iio i, 2 * a m
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases lt_or_ge (r : ℕ) O with h₁ | h₁
      · linarith [p1 h₁]
      · linarith [(p2 h₁ h).2]
    · rcases lt_or_ge (r : ℕ) (O + a i + a i) with h₁ | h₁
      · linarith [(p3 h h₁).1]
      · linarith [p4 h₁]
  refine vector_eq_of_adds_sectionKind hN hN' hZ hZ' hN0 hN1 hZ0 hZmem hL hT
    ⟨by linarith, by linarith⟩ (fun r e => ?_) (by linarith) (by norm_num) (.inl (by norm_num))
    hy₁ hy₀ hu hu' (fun r => ⟨(hcut r).1, fun h => (hcut r).2.1 ?_, fun h => (hcut r).2.2 ?_⟩)
    hc₀ hX
  · rcases lt_or_ge (r : ℕ) n with h | h
    · exact ((hside r).1 h).ne e
    · exact ((hside r).2 h).ne' e
  · by_contra h'
    linarith [(hside r).2 (not_lt.1 h')]
  · by_contra h'
    linarith [(hside r).1 (not_le.1 h')]

/-- The meridians of a hole slide round it to a loop between its side and the bundle left of
it. -/
theorem exists_vector_eq_beside_hole (i : Fin g) {T : Module.End R (bhmvStateSpace R A' [g])}
    (hT : (meridianKind (genera := [g]) 0
      (⟨i, by simp⟩ : Fin [g][((0 : Fin [g].length) : ℕ)])).Adds T) :
    ∃ (X : FramedLink (𝓡 3) (standardHandlebodyUnion [g])) (c : ℝ), c ≠ 0 ∧
      (inSpace X).support = uprightSupport N Z (petalCentre i - 102 / 100, 0)
        (petalCentre i - 3 / 2, 198 / 100) c ∪ (inSpace L).support ∧
      T (bhmvStateSpace.vector R A' L) = bhmvStateSpace.vector R A' X := by
  set c := petalCentre i with hcdef
  have hc3 : (3 : ℝ) ≤ c ∧ c ≤ 3 * g := by
    have h0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    have h1 : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.2
    simp only [c, petalCentre]
    constructor <;> linarith
  have hsp := fun x (hx : x ∈ (inSpace L).image) => legSpan_spec (hL hx)
  have hregion := fun z => mem_planarRegion_left (g := g) i (z := z)
  have hrad : ∀ x ∈ (inSpace L).image, |x 0 - c| ≤ 3 / 2 → 0 ≤ x 1 →
      (103 / 100 : ℝ) ^ 2 < (x 0 - c) ^ 2 + x 1 ^ 2 :=
    fun x hx => (hsp x hx).2.2.2.2.2.2 i
  obtain ⟨X₁, c₁, hc₁, hX₁, hT₁⟩ := SegmentSlide.exists_upright_of_adds (κ := meridianKind
      (genera := [g]) 0 (⟨i, by simp⟩ : Fin [g][((0 : Fin [g].length) : ℕ)]))
    hN hN' hZ hZ' hN0 hN1 hZ0 hZmem (fun x hx => (hsp x hx).1) rfl hT (h := c)
    (p := 102 / 100) (q := 198 / 100) (a := 103 / 100) (b := 3 / 2) (by norm_num) (by norm_num)
    (by norm_num)
    (fun S hS h => ⟨by simp [hS, holeX, c, petalCentre], fun t ht => ⟨by linarith [(h t ht).1.1], by
      simp [holeX]
      simp only [c, petalCentre] at hc3
      nlinarith [(h t ht).1.1, (h t ht).1.2], by simpa using (h t ht).2⟩⟩)
    (fun S _ h1 h2 x hx e0 e1 _ => by
      have e : x 0 = c := by simpa [holeX, c, petalCentre] using e0
      have h := hrad x hx (by rw [e, sub_self, abs_zero]; norm_num) (le_of_lt (one_pos.trans e1))
      rw [e, sub_self] at h
      exact ⟨h1 ⟨by nlinarith, (hsp x hx).2.2.2.1⟩, (hsp x hx).1 ▸ h2⟩)
    (fun x hx e => by
      obtain ⟨e0, e1⟩ := Prod.ext_iff.1 e
      dsimp only at e0 e1
      have h := hrad x hx (by rw [e0, sub_self, abs_zero]; norm_num) (by linarith)
      rw [e0, e1] at h
      norm_num at h)
    (fun x hx e => by linarith [(hsp x hx).2.2.2.1, congrArg Prod.snd e])
  rw [hT₁]
  -- the outer end to the left
  obtain ⟨X₂, hX₂, h₂⟩ := exists_line_slide (R := R) (A' := A') hN hN' hZ hZ' hN0 hN1 hZ0
    hZmem hL (p := (c, 102 / 100)) (p' := (c, 102 / 100)) (q := (c, 198 / 100))
    (q' := (c - 3 / 2, 198 / 100))
    (fun s hs e => by
      have := congrArg Prod.snd e
      norm_num [← add_mul] at this)
    (fun s hs z hz => by
      have hb : z ∈ Icc (c - 3 / 2) c ×ˢ Icc (102 / 100 : ℝ) (198 / 100) := by
        refine ((convex_Icc _ _).prod (convex_Icc _ _)).segment_subset ?_ ?_ hz
        · rw [← add_smul, sub_add_cancel, one_smul]
          exact ⟨⟨by linarith, le_rfl⟩, le_rfl, by norm_num⟩
        · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> nlinarith [hs.1, hs.2]
      exact hregion z hb.1 ⟨by linarith [hb.2.1], by linarith [hb.2.2]⟩
        (by nlinarith [sq_nonneg (z.1 - c), hb.2.1]))
    (fun z hz x hx e => by
      rw [segment_same] at hz
      obtain ⟨e0, e1⟩ := Prod.ext_iff.1 (e.trans hz)
      dsimp only at e0 e1
      have h := (legSpan_spec hx).2.2.2.2.2.2 i (by rw [e0, sub_self, abs_zero]; norm_num)
        (by linarith)
      rw [e0, e1, sub_self] at h
      norm_num at h)
    (fun z hz x hx e => by
      obtain ⟨e2, -⟩ := (mem_segment_axes hz).2 rfl
      subst e
      dsimp only at e2
      linarith [(legSpan_spec hx).2.2.2.1])
    hc₁ hc₁ hX₁
  -- the inner end round the hole
  obtain ⟨P, hP, hPs⟩ : ∃ P : ℝ → ℝ × ℝ, ContDiff ℝ ∞ P ∧ ∀ s,
      P s = (c - 102 / 100 * Real.sin (π / 2 * s), 102 / 100 * Real.cos (π / 2 * s)) :=
    ⟨_, by fun_prop, fun s => rfl⟩
  have htrig : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ Real.sin (π / 2 * s) ∧ 0 ≤ Real.cos (π / 2 * s) :=
    fun s hs => ⟨Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos, hs.1])
        (by nlinarith [Real.pi_pos, hs.2]),
      Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos, hs.1],
        by nlinarith [Real.pi_pos, hs.2]⟩⟩
  obtain ⟨X₃, hX₃, h₃⟩ := SegmentSlide.exists_slide_vector (R := R) (A := A') hN hN' hZ hZ'
    hN0 hN1 hZ0 hZmem (fun x hx => (hsp x hx).1) hP (Q := fun _ => (c - 3 / 2, 198 / 100))
    contDiff_const
    (fun s hs e => by
      have := congrArg Prod.snd e
      simp [hPs] at this
      nlinarith [Real.cos_le_one (π / 2 * s)])
    (fun s hs => by
      rw [hPs]
      exact segment_subset_planarRegion_left i (htrig s hs).1 (htrig s hs).2
        (Real.sin_sq_add_cos_sq _))
    (fun s hs x hx e => by
      obtain ⟨hsin, hcos⟩ := htrig s hs
      rw [hPs] at e
      obtain ⟨e0, e1⟩ := Prod.ext_iff.1 e
      dsimp only at e0 e1
      have h := hrad x hx (by rw [e0, abs_le]; constructor <;>
        nlinarith [Real.sin_le_one (π / 2 * s)]) (by rw [e1]; positivity)
      rw [e0, e1, show (c - 102 / 100 * Real.sin (π / 2 * s) - c) ^ 2 +
          (102 / 100 * Real.cos (π / 2 * s)) ^ 2 = (102 / 100 : ℝ) ^ 2 by
        linear_combination (102 / 100 : ℝ) ^ 2 * Real.sin_sq_add_cos_sq (π / 2 * s)] at h
      norm_num at h)
    (fun s _ x hx e => by linarith [(hsp x hx).2.2.2.1, congrArg Prod.snd e])
    hc₁ hc₁ (L := X₂) (by rw [hPs]; simpa using hX₂)
  rw [hPs] at hX₃
  simp only [mul_one, Real.sin_pi_div_two, Real.cos_pi_div_two, mul_zero] at hX₃
  exact ⟨X₃, c₁, hc₁, hX₃, h₂.trans h₃⟩

/-- **The meridian.** An operator that adds the meridians of a hole adds the loop of the window
round the left bundle of that hole. -/
theorem vector_eq_of_adds_meridianKind (i : Fin g) {T : Module.End R (bhmvStateSpace R A' [g])}
    (hT : (meridianKind (genera := [g]) 0
      (⟨i, by simp⟩ : Fin [g][((0 : Fin [g].length) : ℕ)])).Adds T)
    (hy₁ : y₁ ∈ Ioo y₀ (-(101 / 100))) (hy₀ : -(3 / 2) < y₀) (hu : u₀ < u₁)
    (hu' : u₀ ∈ Ioo (3 / 2 : ℝ) (3 * g + 3 / 2) ∧ u₁ ∈ Ioo (3 / 2 : ℝ) (3 * g + 3 / 2))
    {k n : ℕ} (hk : k = ∑ m ∈ Finset.Iio i, 2 * a m) (hn : n = a i)
    (hcut : ∀ r : Fin (petalSize a), ((r : ℕ) < k → petalRow a r < u₀) ∧
      (k ≤ r → u₀ < petalRow a r) ∧ ((r : ℕ) < k + n → petalRow a r < u₁) ∧
      (k + n ≤ r → u₁ < petalRow a r))
    {c₀ : ℝ} (hc₀ : c₀ ≠ 0) {X : FramedLink (𝓡 3) (standardHandlebodyUnion [g])}
    (hX : (inSpace X).support = uprightSupport N Z (u₀, y₁) (u₁, y₁) c₀ ∪ (inSpace L).support) :
    T (bhmvStateSpace.vector R A' L) = bhmvStateSpace.vector R A' X := by
  set c := petalCentre i with hcdef
  have hc3 : (3 : ℝ) ≤ c ∧ c ≤ 3 * g := by
    have h0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    have h1 : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.2
    simp only [c, petalCentre]
    constructor <;> linarith
  have hyI : y₁ ∈ Ioo (-2 : ℝ) (-1) := ⟨by linarith [hy₁.1], by linarith [hy₁.2]⟩
  have hcentre : ∀ k : Fin g, k = i ∨ (petalCentre k + 3 ≤ c ∨ c + 3 ≤ petalCentre k) := fun k => by
    rcases lt_trichotomy k i with e | e | e
    exacts [.inr (.inl (petalCentre_add_three_le e)), .inl e,
      .inr (.inr (petalCentre_add_three_le e))]
  have hregion := fun z => mem_planarRegion_left (g := g) i (z := z)
  -- the legs keep clear of the two end points
  have hlegs : ∀ r, petalRow a r ≠ c - 3 / 2 ∧ petalRow a r ≠ c - 102 / 100 := fun r => by
    obtain ⟨j, s, k, rfl⟩ := PlanarMatching.exists_petalPlace a r
    rw [petalRow_place]
    obtain ⟨⟨l1, l2⟩, r1, r2⟩ := legX_mem a j k
    rcases hcentre j with rfl | e | e <;> cases s <;> constructor <;> intro h <;> linarith
  have hbelow : ∀ v : ℝ, (∀ r, petalRow a r ≠ v) → ∀ x ∈ legSpan a y₀, x 1 < 21 / 20 →
      y₀ < x 1 → x 0 ≠ v := fun v hv x hx h h' e => by
    obtain ⟨r, hr⟩ := (legSpan_spec hx).2.2.2.2.1 h' h
    exact hv r (hr.symm.trans e)
  -- the loop starts with the shape that the turn carries to the final one
  set N₀ : ℝ → ℝ := fun t => 1 - N (-t) with hN₀
  have hN₀s : ContDiff ℝ ∞ N₀ := contDiff_const.sub (hN.comp contDiff_neg)
  have hN₀' : ∀ t, 0 < deriv N₀ t := fun t => by
    have h : HasDerivAt N₀ (-(deriv N (-t) * -1)) t :=
      ((hN.differentiable (by simp) _).hasDerivAt.comp t ((hasDerivAt_id t).neg)).const_sub 1
    rw [h.deriv, mul_neg_one, neg_neg]
    exact hN' _
  have hN₀0 : N₀ (-1) = 0 := by simp [N₀, hN1]
  have hN₀1 : N₀ 1 = 1 := by simp [N₀, hN0]
  obtain ⟨X₃, c₁, hc₁, hX₃, hT₃⟩ :=
    exists_vector_eq_beside_hole (R := R) (A' := A') hN₀s hN₀' hZ hZ' hN₀0 hN₀1 hZ0 hZmem hL i hT
  -- down beside the hole, the outer end first
  have hdown : ∀ v : ℝ, (∀ r, petalRow a r ≠ v) → ∀ b : ℝ, b < 21 / 20 → y₁ ≤ b →
      ∀ z ∈ segment ℝ ((v, b) : ℝ × ℝ) (v, y₁), ∀ x ∈ legSpan a y₀, (x 0, x 1) ≠ z :=
    fun v hv b hb hb' z hz x hx e => by
      obtain ⟨e1, e2⟩ := (mem_segment_axes hz).1 rfl
      subst e
      dsimp only at e1 e2
      rw [uIcc_of_ge hb'] at e2
      exact hbelow v hv x hx (by linarith [e2.2]) (by linarith [e2.1, hy₁.1]) e1
  obtain ⟨X₄, hX₄, h₄⟩ := exists_line_slide (R := R) (A' := A') hN₀s hN₀' hZ hZ' hN₀0 hN₀1 hZ0
    hZmem hL (p := (c - 102 / 100, 0)) (p' := (c - 102 / 100, 0)) (q := (c - 3 / 2, 198 / 100))
    (q' := (c - 3 / 2, y₁))
    (fun s hs e => by
      have := congrArg Prod.fst e
      simp [← add_mul] at this
      linarith)
    (fun s hs z hz => by
      have hb : z ∈ Icc (c - 3 / 2) (c - 102 / 100) ×ˢ Icc (-2 : ℝ) 2 := by
        refine ((convex_Icc _ _).prod (convex_Icc _ _)).segment_subset ?_ ?_ hz
        · rw [← add_smul, sub_add_cancel, one_smul]
          exact ⟨⟨by linarith, le_rfl⟩, by norm_num, by norm_num⟩
        · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> nlinarith [hs.1, hs.2, hyI.1, hyI.2]
      exact hregion z ⟨hb.1.1, by linarith [hb.1.2]⟩ hb.2 (by nlinarith [hb.1.2, sq_nonneg z.2]))
    (fun z hz x hx e => by
      rw [segment_same] at hz
      obtain ⟨e0, e1⟩ := Prod.ext_iff.1 (e.trans hz)
      dsimp only at e0 e1
      exact hbelow _ (fun r => (hlegs r).2) x hx (by rw [e1]; norm_num)
        (by rw [e1]; linarith [hy₁.1, hy₁.2]) e0)
    (fun z hz x hx e => by
      obtain ⟨e1, e2⟩ := (mem_segment_axes hz).1 rfl
      subst e
      dsimp only at e1 e2
      rw [uIcc_of_ge (by linarith [hyI.2])] at e2
      by_cases h : x 1 < 21 / 20
      · exact hbelow _ (fun r => (hlegs r).1) x hx h (by linarith [e2.1, hy₁.1]) e1
      · obtain ⟨j, hj⟩ := (legSpan_spec hx).2.2.2.2.2.1 (by linarith)
        rw [e1, abs_lt] at hj
        rcases hcentre j with rfl | e | e <;> linarith [hj.1, hj.2])
    hc₁ hc₁ hX₃
  obtain ⟨X₅, hX₅, h₅⟩ := exists_line_slide (R := R) (A' := A') hN₀s hN₀' hZ hZ' hN₀0 hN₀1 hZ0
    hZmem hL (p := (c - 102 / 100, 0)) (p' := (c - 102 / 100, y₁)) (q := (c - 3 / 2, y₁))
    (q' := (c - 3 / 2, y₁))
    (fun s hs e => by
      have := congrArg Prod.fst e
      simp [← add_mul] at this
      linarith)
    (fun s hs z hz => by
      have hb : z ∈ Icc (c - 3 / 2) (c - 102 / 100) ×ˢ Icc (-2 : ℝ) 2 := by
        refine ((convex_Icc _ _).prod (convex_Icc _ _)).segment_subset ?_ ?_ hz
        · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> nlinarith [hs.1, hs.2, hyI.1, hyI.2]
        · rw [← add_smul, sub_add_cancel, one_smul]
          exact ⟨⟨le_rfl, by linarith⟩, hyI.1.le, by linarith [hyI.2]⟩
      exact hregion z ⟨hb.1.1, by linarith [hb.1.2]⟩ hb.2 (by nlinarith [hb.1.2, sq_nonneg z.2]))
    (hdown _ (fun r => (hlegs r).2) 0 (by norm_num) (by linarith [hyI.2]))
    (hdown _ (fun r => (hlegs r).1) y₁ (by linarith [hyI.2]) le_rfl)
    hc₁ hc₁ hX₄
  -- read backwards
  have hX₅' : (inSpace X₅).support =
      uprightSupport N Z (c - 3 / 2, y₁) (c - 102 / 100, y₁) (-c₁) ∪ (inSpace L).support := by
    rw [hX₅, ← SegmentSlide.uprightSupport_reverse]
    simp only [hN₀, neg_neg, sub_sub_cancel]
  rw [hT₃, h₄, h₅]
  refine vector_eq_of_level hN hN' hZ hZ' hN0 hN1 hZ0 hZmem hL hy₁ hy₀ i.pos
    (v₀ := c - 3 / 2) (v₁ := c - 102 / 100) (by linarith) hu
    ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    ⟨⟨by linarith [hu'.1.1], hu'.1.2.le⟩, by linarith [hu'.2.1], hu'.2.2.le⟩
    (fun r h => ?_) (fun r h => ?_) (neg_ne_zero.2 hc₁) hc₀ hX₅' hX
  all_goals
    subst hk hn
    obtain ⟨p1, p2, p3, p4⟩ := petalRow_bundles a i r
    obtain ⟨j1, j2, j3, j4⟩ := hcut r
    simp only [mem_Ioo, ← hcdef] at p2 p3 p1 p4
    set O := ∑ m ∈ Finset.Iio i, 2 * a m
    have k1 : petalRow a r < c - 3 / 2 → petalRow a r < u₀ := fun h => j1 <| by
      by_contra h'
      rcases lt_or_ge (r : ℕ) (O + a i) with h₁ | h₁
      · linarith [(p2 (not_lt.1 h') h₁).1]
      rcases lt_or_ge (r : ℕ) (O + a i + a i) with h₂ | h₂
      · linarith [(p3 h₁ h₂).1]
      · linarith [p4 h₂]
    have k2 : c - 3 / 2 < petalRow a r → u₀ < petalRow a r := fun h => j2 <| by
      by_contra h'
      linarith [p1 (not_le.1 h')]
    have k3 : petalRow a r < c - 102 / 100 → petalRow a r < u₁ := fun h => j3 <| by
      by_contra h'
      rcases lt_or_ge (r : ℕ) (O + a i + a i) with h₂ | h₂
      · linarith [(p3 (not_lt.1 h') h₂).1]
      · linarith [p4 h₂]
    have k4 : c - 102 / 100 < petalRow a r → u₁ < petalRow a r := fun h => j4 <| by
      by_contra h'
      rcases lt_or_ge (r : ℕ) O with h₁ | h₁
      · linarith [p1 h₁]
      · linarith [(p2 h₁ (not_le.1 h')).2]
  · rcases lt_or_gt_of_ne (hlegs r).1 with e | e
    · rcases mem_uIcc.1 h with h' | h' <;> linarith [h'.1, h'.2, k1 e]
    · rcases mem_uIcc.1 h with h' | h' <;> linarith [h'.1, h'.2, k2 e]
  · rcases lt_or_gt_of_ne (hlegs r).2 with e | e
    · rcases mem_uIcc.1 h with h' | h' <;> linarith [h'.1, h'.2, k3 e]
    · rcases mem_uIcc.1 h with h' | h' <;> linarith [h'.1, h'.2, k4 e]

end BHMVPlanar

end Canon

end
