import Canon.Other.Proofs.Lemmas.Skein.BoxAlgebra.FlatMatching
import Canon.Other.Proofs.Lemmas.Skein.BoxAlgebra.LiftWindow
import Canon.Other.Proofs.Lemmas.Skein.BoxAlgebra.NarrowRealisation
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.Product
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.ProductWindow
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.AnnulusRegion
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.DiscTriangular

/-!
# Flat links in the square over one curve

For a pants decomposition with one curve, a flat link straight at the band whose shadow misses the
seam lies over one square, so it realises a planar matching there. If this is the identity it is a
multiple of the parallel straight strands; otherwise it is a multiple of a link with a level of
fewer strands, which a translation carries to the curve.

## Main results

* `Canon.IsTorusChart.exists_vector_span`
-/

noncomputable section

open Set Function Filter Topology
open Bundle (TotalSpace)
open scoped Manifold ContDiff Real

namespace Canon

open Skein (thickeningOrientation liftPoint vertical)
open Skein.BoxAlgebra
open Skein.LineKink (framed)
open Skein.Encircling (rowLines planarLift)

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {K : ℝ × ℝ → F}

/-- Equally spaced positions of `m` strands, symmetric about zero. -/
def centredPosition (m : ℕ) (j : Fin m) : ℝ := (2 * (j : ℝ) + 1 - m) / (8 * m)

lemma abs_centredPosition {m : ℕ} (j : Fin m) : |centredPosition m j| < 1 / 8 := by
  have hm : (j : ℝ) + 1 ≤ m := by exact_mod_cast j.isLt
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  rw [centredPosition, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 8 * m),
    div_lt_iff₀ (by linarith)]
  rw [abs_lt]
  constructor <;> linarith

lemma strictMono_centredPosition (m : ℕ) : StrictMono (centredPosition m) := fun i j h => by
  have hm : (0 : ℝ) < m := by exact_mod_cast i.pos
  have : (i : ℝ) < j := by exact_mod_cast h
  simp only [centredPosition]
  gcongr

lemma centredPosition_rev {m : ℕ} (j : Fin m) : centredPosition m j.rev = -centredPosition m j := by
  rw [centredPosition, centredPosition, Fin.val_rev, Nat.cast_sub (by omega : (j : ℕ) + 1 ≤ m)]
  push_cast
  ring

namespace IsTorusChart

/-- The shadow of strands that run straight near the axis at the standard positions and miss the
middle vertical. -/
structure IsRowShadow (K : ℝ × ℝ → F) (m : ℕ) (X : Set F) : Prop where
  straight : ∀ t u : ℝ, |u| ≤ 1 / 4 →
    (K (t, u) ∈ X ↔ ∃ j, ∃ n : ℤ, t = centredPosition m j + n)
  miss : ∀ u ∈ Ioo (0 : ℝ) 1, K (1 / 2, u) ∉ X

variable (hK : IsTorusChart K) {m : ℕ} {X X' : Set F}
include hK

/-- Every point has coordinates in the closed open period about the axis. -/
lemma exists_rep (y : F) : ∃ t ∈ Ico (-(1 / 2) : ℝ) (1 / 2), ∃ u ∈ Ico (0 : ℝ) 1,
    K (t, u) = y := by
  obtain ⟨⟨a, b⟩, rfl⟩ := hK.surjective y
  refine ⟨Int.fract (a + 1 / 2) - 1 / 2, ⟨by linarith [Int.fract_nonneg (a + 1 / 2)],
    by linarith [Int.fract_lt_one (a + 1 / 2)]⟩, Int.fract b,
    ⟨Int.fract_nonneg b, Int.fract_lt_one b⟩, ?_⟩
  rw [← hK.apply_add (⌊a + 1 / 2⌋) ⌊b⌋]
  congr 1
  refine Prod.ext ?_ (Int.fract_add_floor b)
  linarith [Int.fract_add_floor (a + 1 / 2)]

/-- The shadow stays a distance away from the middle vertical. -/
lemma IsRowShadow.exists_bound (hS : IsRowShadow K m X) (hc : IsClosed X) :
    ∃ r, 1 / 8 ≤ r ∧ r < 1 / 2 ∧
      ∀ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2), ∀ u ∈ Icc (0 : ℝ) 1, K (t, u) ∈ X → |t| ≤ r := by
  set T := (Icc (-(1 / 2) : ℝ) (1 / 2) ×ˢ Icc (0 : ℝ) 1) ∩ K ⁻¹' X
  set A := insert (1 / 8 : ℝ) ((fun p : ℝ × ℝ => |p.1|) '' T)
  have hA : IsCompact A := (((isCompact_Icc.prod isCompact_Icc).inter_right
    (hc.preimage hK.contMDiff.continuous)).image (by fun_prop)).insert _
  obtain ⟨r, hrA, hr⟩ := hA.exists_isGreatest (insert_nonempty _ _)
  refine ⟨r, hr (mem_insert _ _), ?_, fun t ht u hu h =>
    hr (mem_insert_of_mem _ ⟨(t, u), ⟨⟨ht, hu⟩, h⟩, rfl⟩)⟩
  rcases hrA with rfl | ⟨⟨t, u⟩, ⟨⟨ht, hu⟩, h⟩, rfl⟩
  · norm_num
  replace h : K (t, u) ∈ X := h
  replace hu : u ∈ Icc (0 : ℝ) 1 := hu
  refine lt_of_le_of_ne (abs_le.2 ht) fun e => ?_
  have e' : t = 1 / 2 ∨ t = -(1 / 2) := (abs_eq (by norm_num)).1 e
  have hhalf : K (1 / 2, u) ∈ X := by
    rcases e' with rfl | rfl
    · exact h
    · rwa [← hK.periodic_fst, show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at h
  by_cases hu' : u ∈ Ioo (0 : ℝ) 1
  · exact hS.miss u hu' hhalf
  have h0 : K (1 / 2, 0) ∈ X := by
    rcases eq_or_lt_of_le hu.1 with e0 | h0
    · rwa [← e0] at hhalf
    · have e1 : u = 1 := le_antisymm hu.2 (not_lt.1 fun h1 => hu' ⟨h0, h1⟩)
      have h01 := hK.periodic_snd (1 / 2) 0
      rw [zero_add] at h01
      rwa [e1, h01] at hhalf
  obtain ⟨j, n, hn⟩ := (hS.straight _ 0 (by norm_num)).1 h0
  have hj := abs_lt.1 (abs_centredPosition j)
  obtain rfl : n = 0 := int_eq_zero_of_abs_lt (by rw [abs_lt]; constructor <;> linarith)
  simp only [Int.cast_zero, add_zero] at hn
  linarith

variable {s k r : ℝ}

/-- In the square of a window the shadow is the straight lines outside the box and runs within the
width of the box, and outside it nothing depends on the shadow. -/
lemma IsRowShadow.square_spec (hS : IsRowShadow K m X) (hs : s = 1 ∨ s = -1) (hk : 0 < k)
    (hr : r < Real.arctan k / π) (hr8 : 1 / 8 ≤ r)
    (hb : ∀ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2), ∀ u ∈ Icc (0 : ℝ) 1, K (t, u) ∈ X → |t| ≤ r)
    {B : ℝ × ℝ → F}
    (hB : ∀ q, B q = K (s * (Real.arctan (k * q.1) / π), 1 / 2 + Real.arctan q.2 / π)) :
    (∀ z : ℝ × ℝ, 1 ≤ |z.2| →
      (z ∈ B ⁻¹' X ↔ ∃ j, z.1 = Real.tan (π * centredPosition m j) / k)) ∧
    (∀ z ∈ B ⁻¹' X, |z.1| < 1) ∧
    X \ B '' square = (K '' {p | ∃ j, p.1 = centredPosition m j}) \ B '' square := by
  have hπ := Real.pi_pos
  set f : ℝ → ℝ := fun a => Real.arctan (k * a) / π
  have hfI : ∀ a, |f a| < 1 / 2 := fun a => abs_arctan_div_pi_lt (k * a)
  have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsf : ∀ a, |s * f a| = |f a| := fun a => by rw [abs_mul, hs1, one_mul]
  have hf1 : ∀ a, |f a| ≤ r → |a| < 1 := fun a ha => by
    by_contra! hle
    refine absurd (hr.trans_le ?_) (not_lt.2 ha)
    simp only [f]
    rw [abs_div, abs_of_pos hπ, div_le_div_iff_of_pos_right hπ]
    rcases le_abs.1 hle with h | h
    · exact le_trans (Real.arctan_strictMono.monotone (by nlinarith)) (le_abs_self _)
    · refine le_trans ?_ (neg_le_abs _)
      rw [← Real.arctan_neg]
      exact Real.arctan_strictMono.monotone (by nlinarith)
  have hfx : ∀ a j, f a = centredPosition m j ↔ a = Real.tan (π * centredPosition m j) / k :=
      fun a j => by
    obtain ⟨h1, h2⟩ := abs_lt.1 (abs_centredPosition j)
    simp only [f]
    rw [div_eq_iff hπ.ne', mul_comm _ π, eq_div_iff hk.ne', mul_comm a k]
    exact ⟨fun e => by rw [← e, Real.tan_arctan],
      fun e => by rw [e, Real.arctan_tan (by nlinarith) (by nlinarith)]⟩
  have htail : ∀ z : ℝ × ℝ, 1 ≤ |z.2| →
      (z ∈ B ⁻¹' X ↔ ∃ j, z.1 = Real.tan (π * centredPosition m j) / k) := by
    intro z hz
    obtain ⟨u', hu', e⟩ : ∃ u', |u'| ≤ 1 / 4 ∧ B z = K (s * f z.1, u') := by
      have h4 : π / 4 ≤ |Real.arctan z.2| := by
        rcases le_abs.1 hz with h | h
        · exact (Real.arctan_one ▸ Real.arctan_strictMono.monotone h).trans (le_abs_self _)
        · refine le_trans ?_ (neg_le_abs _)
          rw [← Real.arctan_neg, ← Real.arctan_one]
          exact Real.arctan_strictMono.monotone h
      have h2 := abs_lt.1 (abs_arctan_div_pi_lt z.2)
      have h4' : 1 / 4 ≤ |Real.arctan z.2 / π| := by
        rw [abs_div, abs_of_pos hπ, le_div_iff₀ hπ]; linarith
      rcases le_abs.1 h4' with h | h
      · exact ⟨Real.arctan z.2 / π - 1 / 2, abs_le.2 ⟨by linarith, by linarith [h2.2]⟩,
          (hB z).trans ((congrArg (fun v => K (s * f z.1, v))
            (show 1 / 2 + Real.arctan z.2 / π = Real.arctan z.2 / π - 1 / 2 + 1 by ring)).trans
              (hK.periodic_snd _ _))⟩
      · exact ⟨1 / 2 + Real.arctan z.2 / π, abs_le.2 ⟨by linarith [h2.1], by linarith⟩, hB z⟩
    rw [mem_preimage, e, hS.straight _ _ hu']
    constructor
    · rintro ⟨j, n, hn⟩
      have hj := abs_lt.1 (abs_centredPosition j)
      have hz1 := abs_lt.1 ((hsf z.1).trans_lt (hfI z.1))
      obtain rfl : n = 0 := int_eq_zero_of_abs_lt (by rw [abs_lt]; constructor <;> linarith)
      rw [Int.cast_zero, add_zero] at hn
      rcases hs with rfl | rfl
      · exact ⟨j, (hfx _ j).1 (by linarith)⟩
      · exact ⟨j.rev, (hfx _ _).1 (by rw [centredPosition_rev]; linarith)⟩
    · rintro ⟨j, hj⟩
      have := (hfx z.1 j).2 hj
      rcases hs with rfl | rfl
      · exact ⟨j, 0, by simp [this]⟩
      · exact ⟨j.rev, 0, by simp [this, centredPosition_rev]⟩
  have hwidth : ∀ z ∈ B ⁻¹' X, |z.1| < 1 := fun z hz => hf1 _ <| by
    rw [← hsf]
    refine hb _ (abs_le.1 ((hsf _).trans_le (hfI _).le)) _ ⟨?_, ?_⟩ (by
      simpa only [mem_preimage, hB] using hz) <;>
      linarith [abs_lt.1 (abs_arctan_div_pi_lt z.2)]
  refine ⟨htail, hwidth, Set.ext fun y => ?_⟩
  obtain ⟨t, ht, u, hu, rfl⟩ := hK.exists_rep y
  have hrow : K (t, u) ∈ K '' {p | ∃ j, p.1 = centredPosition m j} ↔
      ∃ j, ∃ n : ℤ, t = centredPosition m j + n := by
    constructor
    · rintro ⟨⟨a, b⟩, ⟨j, rfl⟩, e⟩
      obtain ⟨n, n', hn⟩ := hK.injective_mod _ _ e
      exact ⟨j, n, (Prod.mk.inj hn).1⟩
    · rintro ⟨j, n, rfl⟩
      refine ⟨(centredPosition m j, u), ⟨j, rfl⟩, ?_⟩
      simpa using (hK.apply_add n 0 (centredPosition m j) u).symm
  rw [Set.mem_sdiff, Set.mem_sdiff, and_congr_left_iff]
  intro hout
  rw [hrow]
  rcases eq_or_lt_of_le hu.1 with e0 | hu0
  · exact hS.straight t u (by rw [← e0]; norm_num)
  rcases eq_or_lt_of_le ht.1 with e | ht'
  · refine iff_of_false (fun h => hS.miss u ⟨hu0, hu.2⟩ ?_) fun ⟨j, n, hn⟩ => ?_
    · rwa [← e, ← hK.periodic_fst, show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at h
    · have hj := abs_lt.1 (abs_centredPosition j)
      have h0 : -1 < (n : ℝ) := by linarith
      have h1 : (n : ℝ) < 0 := by linarith
      norm_cast at h0 h1
      omega
  -- the point of the square
  set a := Real.tan (π * (s * t)) / k
  set b := Real.tan (π * (u - 1 / 2))
  have hst := abs_lt.1 (show |s * t| < 1 / 2 by
    rw [abs_mul, hs1, one_mul, abs_lt]; exact ⟨ht', ht.2⟩)
  have hfa : f a = s * t := by
    simp only [f, a]
    rw [mul_div_cancel₀ _ hk.ne', Real.arctan_tan (by nlinarith) (by nlinarith),
      mul_div_cancel_left₀ _ hπ.ne']
  have hgb : 1 / 2 + Real.arctan b / π = u := by
    simp only [b]
    rw [Real.arctan_tan (by nlinarith) (by nlinarith [hu.2]), mul_div_cancel_left₀ _ hπ.ne']
    ring
  have hy : B (a, b) = K (t, u) := by
    rw [hB, hgb, show Real.arctan (k * (a, b).1) / π = f a from rfl, hfa, ← mul_assoc,
      show s * s = 1 by rcases hs with rfl | rfl <;> norm_num, one_mul]
  have hout' : ¬((a, b) ∈ square) := fun h => hout ⟨_, h, hy⟩
  constructor
  · intro h
    have ha := hwidth (a, b) (by rwa [mem_preimage, hy])
    have hb1 : 1 ≤ |b| := not_lt.1 fun hlt => hout' ⟨ha, hlt⟩
    obtain ⟨j, hj⟩ := (htail (a, b) hb1).1 (by rwa [mem_preimage, hy])
    have := (hfx a j).2 hj
    rw [hfa] at this
    rcases hs with rfl | rfl
    · exact ⟨j, 0, by simpa using this⟩
    · exact ⟨j.rev, 0, by rw [centredPosition_rev, Int.cast_zero, add_zero]; linarith⟩
  · rintro ⟨j, n, hn⟩
    have hj := abs_lt.1 (abs_centredPosition j)
    obtain rfl : n = 0 := int_eq_zero_of_abs_lt (by
      rw [abs_lt]; constructor <;> linarith [ht.2])
    rw [Int.cast_zero, add_zero] at hn
    have ha : |a| < 1 := hf1 a (by
      rw [hfa, abs_mul, hs1, one_mul, hn]
      linarith [abs_centredPosition j])
    have hb1 : 1 ≤ |b| := not_lt.1 fun hlt => hout' ⟨ha, hlt⟩
    have hj' : ∃ j, a = Real.tan (π * centredPosition m j) / k := by
      rcases hs with rfl | rfl
      · exact ⟨j, (hfx a j).1 (by rw [hfa, hn, one_mul])⟩
      · exact ⟨j.rev, (hfx a _).1 (by rw [hfa, hn, centredPosition_rev]; ring)⟩
    rw [← hy]
    exact (htail (a, b) hb1).2 hj'

variable [T2Space F] [IsManifold (𝓡 2) ∞ F]

omit [T2Space F] in
/-- The torus is moved onto itself by the translations of its coordinates. -/
lemma exists_translate (v : ℝ × ℝ) : ∃ g : ℝ → F → F,
    ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun p : ℝ × F => g p.1 p.2) ∧
      (∀ s, Injective (g s)) ∧ (∀ s x, Injective (mfderiv (𝓡 2) (𝓡 2) (g s) x)) ∧
      (∀ x, g 0 x = x) ∧ ∀ s p, g s (K p) = K (p + s • v) := by
  set g : ℝ → F → F := fun s x => K (surjInv hK.surjective x + s • v)
  have hg : ∀ s p, g s (K p) = K (p + s • v) := fun s p => by
    obtain ⟨n, n', e⟩ := hK.injective_mod _ _ (surjInv_eq hK.surjective (K p)).symm
    show K (surjInv hK.surjective (K p) + s • v) = _
    rw [e, show ((p.1 + n, p.2 + n') : ℝ × ℝ) + s • v =
      ((p + s • v).1 + n, (p + s • v).2 + n') from Prod.ext (by simp; ring) (by simp; ring),
      hK.apply_add n n']
  have hsm : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun p : ℝ × F => g p.1 p.2) := by
    rintro ⟨s, x⟩
    obtain ⟨p, rfl⟩ := hK.surjective x
    have hl := hK.isLocalDiffeomorph p
    have hN : hl.localInverse.source ∈ 𝓝 (K p) :=
      hl.localInverse_open_source.mem_nhds hl.localInverse_mem_source
    have hΦ : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ hl.localInverse (K p) :=
      hl.localInverse_contMDiffOn.contMDiffAt hN
    have h1 : ContMDiffAt (𝓘(ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ) ∞
        (fun q : ℝ × F => hl.localInverse q.2) (s, K p) :=
      ContMDiffAt.comp (f := Prod.snd) (s, K p) hΦ contMDiffAt_snd
    have h2 : ContMDiffAt (𝓘(ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ) ∞
        (fun q : ℝ × F => q.1 • v) (s, K p) :=
      (contDiff_id.smul contDiff_const).contMDiff.contMDiffAt.comp _ contMDiffAt_fst
    refine (hK.contMDiff.contMDiffAt.comp _ (h1.add h2)).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds hN] with q hq
    show g q.1 q.2 = _
    conv_lhs => rw [← hl.localInverse_right_inv hq]
    rw [hg]
    rfl
  have hd : ∀ s, MDifferentiable (𝓡 2) (𝓡 2) (g s) := fun s =>
    (hsm.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp)
  have hinv : ∀ s x, g (-s) (g s x) = x := fun s x => by
    obtain ⟨p, rfl⟩ := hK.surjective x
    rw [hg s p, hg (-s)]
    congr 1
    module
  refine ⟨g, hsm, fun s => (LeftInverse.injective (hinv s)), fun s x => ?_, fun x => ?_, hg⟩
  · have h := mfderiv_comp x (hd (-s) (g s x)) (hd s x)
    rw [show g (-s) ∘ g s = id from funext (hinv s), mfderiv_id] at h
    intro a b e
    exact (DFunLike.congr_fun h a).trans
      ((congrArg (mfderiv (𝓡 2) (𝓡 2) (g (-s)) (g s x)) e).trans (DFunLike.congr_fun h b).symm)
  · obtain ⟨p, rfl⟩ := hK.surjective x
    rw [hg, zero_smul, add_zero]

omit [T2Space F] in
/-- A window over the open square in which straight strands are lines of the row. -/
lemma exists_window (o : ManifoldOrientation (𝓡 2) F) {k : ℝ} (hk : 0 < k) :
    ∃ (W : FibreWindow (𝓡 2) (thickeningOrientation o) (Prod.fst : F × openUnitInterval → F))
      (s : ℝ), (s = 1 ∨ s = -1) ∧
      (∀ q, W.base q = K (s * (Real.arctan (k * q.1) / π), 1 / 2 + Real.arctan q.2 / π)) ∧
      ∀ z, framed ((𝓡 2).prod 𝓘(ℝ)) W.space (flatPt z, vertical) =
        liftPoint (𝓡 2) (W.base z) middleHeight 1 := by
  have hπ := Real.pi_pos
  set f : ℝ → ℝ := fun a => Real.arctan (k * a) / π
  set g : ℝ → ℝ := fun b => 1 / 2 + Real.arctan b / π
  have hf : ∀ a, HasDerivAt f (1 / (1 + (k * a) ^ 2) * (k * 1) / π) a := fun a =>
    (((hasDerivAt_id a).const_mul k).arctan).div_const π
  have hg : ∀ b, HasDerivAt g (1 / (1 + b ^ 2) / π) b := fun b =>
    ((Real.hasDerivAt_arctan b).div_const π).const_add _
  set P : ℝ × ℝ → ℝ × ℝ := fun q => (f q.1, g q.2)
  have hP : ContDiff ℝ ∞ P :=
    (((Real.contDiff_arctan.comp (contDiff_const.mul contDiff_id)).div_const π).comp
      contDiff_fst).prodMk ((contDiff_const.add (Real.contDiff_arctan.div_const π)).comp
        contDiff_snd)
  have hPd : ∀ z v, fderiv ℝ P z v = (1 / (1 + (k * z.1) ^ 2) * (k * 1) / π * v.1,
      1 / (1 + z.2 ^ 2) / π * v.2) := fun z v => by
    have h : HasFDerivAt P _ z := ((hf z.1).comp_hasFDerivAt z
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z))).prodMk
      ((hg z.2).comp_hasFDerivAt z (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z)))
    rw [h.fderiv]
    simp
  have hPi : ∀ z, Injective (fderiv ℝ P z) := fun z a b e => by
    have h1 : 1 / (1 + (k * z.1) ^ 2) * (k * 1) / π ≠ 0 := by positivity
    have h2 : 1 / (1 + z.2 ^ 2) / π ≠ 0 := by positivity
    simp only [hPd, Prod.mk.injEq] at e
    exact Prod.ext (mul_left_cancel₀ h1 e.1) (mul_left_cancel₀ h2 e.2)
  have hdet : 0 < (fderiv ℝ P 0 (1, 0)).1 * (fderiv ℝ P 0 (0, 1)).2 -
      (fderiv ℝ P 0 (1, 0)).2 * (fderiv ℝ P 0 (0, 1)).1 := by
    simp [hPd]
    positivity
  have hd : ∀ z, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) K z) := fun z =>
    (hK.bijective_mfderiv z).injective
  have hφ' : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (K ∘ planeMirror) :=
    hK.contMDiff.comp planeMirror.contDiff.contMDiff
  have hd' : ∀ z, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (K ∘ planeMirror) z) := fun z => by
    rw [mfderiv_comp z (hK.contMDiff.mdifferentiableAt (by simp))
      (planeMirror.contDiff.contMDiff.mdifferentiableAt (n := ∞) (by simp)),
      mfderiv_eq_fderiv, planeMirror.fderiv]
    exact (hd _).comp planeMirror.injective
  have hinj : ∀ s : ℝ, s = 1 ∨ s = -1 → Injective fun q : ℝ × ℝ => K (s * f q.1, g q.2) :=
    fun s hs p q e => by
      have hI : ∀ a, |s * f a| < 1 / 2 := fun a => by
        rw [abs_mul, show |s| = 1 by rcases hs with rfl | rfl <;> norm_num, one_mul]
        exact abs_arctan_div_pi_lt _
      have h1 := abs_lt.1 (hI p.1); have h2 := abs_lt.1 (hI q.1)
      have h3 := abs_lt.1 (abs_arctan_div_pi_lt p.2)
      have h4 := abs_lt.1 (abs_arctan_div_pi_lt q.2)
      have := hK.eq_of_apply_eq e (by rw [abs_lt]; constructor <;> linarith)
        (by simp only [g]; rw [abs_lt]; constructor <;> linarith)
      simp only [Prod.mk.injEq, f, g] at this
      refine Prod.ext (mul_left_cancel₀ hk.ne' (Real.arctan_injective ?_))
        (Real.arctan_injective ?_)
      · have := mul_left_cancel₀ (by rcases hs with rfl | rfl <;> norm_num) this.1
        field_simp at this; exact this
      · have := add_left_cancel this.2
        field_simp at this; exact this
  rcases preservesOrientationAt_productChart_or hK.contMDiff hd (by simp) o with h0 | h0
  · obtain ⟨W, hWb, hWs⟩ := exists_fibreWindow_productChart hK.contMDiff hd (by simp) o h0 hP
      (fun p q e => hinj 1 (.inl rfl) (by simpa [P] using e)) hPi hdet
    refine ⟨W, 1, .inl rfl, fun q => by simp [hWb, P, f, g], fun z => ?_⟩
    rw [hWs, framed_productChart_eq_liftPoint (hK.contMDiff.comp hP.contMDiff) (by
      simp [flatPt, Skein.Encircling.graphPt]) (by simp [Canon.planeProj, vertical, Prod.ext_iff])
      (by simp [vertical]), hWb, planeProj_flatPt]
  · obtain ⟨W, hWb, hWs⟩ := exists_fibreWindow_productChart hφ' hd' (by simp) o h0 hP
      (by simpa [comp_def, P] using hinj (-1) (.inr rfl)) hPi hdet
    refine ⟨W, -1, .inr rfl, fun q => by simp [hWb, P, f, g], fun z => ?_⟩
    rw [hWs, framed_productChart_eq_liftPoint (hφ'.comp hP.contMDiff) (by
      simp [flatPt, Skein.Encircling.graphPt]) (by simp [Canon.planeProj, vertical, Prod.ext_iff])
      (by simp [vertical]), hWb, planeProj_flatPt]

omit [T2Space F] in
/-- The parallel straight strands at the standard positions. -/
lemma exists_straightLink (m : ℕ) :
    ∃ L₀ : FramedLink ((𝓡 2).prod 𝓘(ℝ)) (F × openUnitInterval),
      L₀.support = (fun y => liftPoint (𝓡 2) y middleHeight 1) ''
        (K '' {p | ∃ j, p.1 = centredPosition m j}) := by
  have hc : ∀ j : Fin m, ContMDiff 𝓘(ℝ) (𝓡 2) ∞ fun t => K (centredPosition m j, t) := fun j =>
    hK.contMDiff.comp (contDiff_const.prodMk contDiff_id).contMDiff
  have hband := Skein.isFramedLinkBand_liftPoint (I := 𝓡 2)
    (c := fun j t => K (centredPosition m j, t)) (h := fun (_ : Fin m) (_ : ℝ) => middleHeight) hc
    (fun j t => hK.periodic_snd _ t) (fun j t h0 => ?_) (fun _ => contDiff_const)
    (fun _ _ => rfl) (fun i j s t e _ => ?_) one_ne_zero
  · refine ⟨⟨m, _, hband⟩, Set.ext fun p => ?_⟩
    simp only [FramedLink.support, mem_iUnion, Set.mem_range, image_image, mem_image,
      mem_ofPred_eq, Prod.exists]
    constructor
    · rintro ⟨j, t, rfl⟩; exact ⟨_, t, ⟨j, rfl⟩, rfl⟩
    · rintro ⟨_, t, ⟨j, rfl⟩, rfl⟩; exact ⟨j, t, rfl⟩
  · have hd : HasFDerivAt (fun t : ℝ => ((centredPosition m j, t) : ℝ × ℝ))
        ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) t :=
      (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id t)
    have h1 : curveVelocity (𝓡 2) (fun t => K (centredPosition m j, t)) t =
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) K (centredPosition m j, t) ((0 : ℝ), (1 : ℝ)) := by
      show mfderiv 𝓘(ℝ) (𝓡 2) (K ∘ fun t : ℝ => (centredPosition m j, t)) t (1 : ℝ) = _
      rw [mfderiv_comp t (hK.contMDiff.mdifferentiableAt (by simp))
        hd.differentiableAt.mdifferentiableAt,
        mfderiv_eq_fderiv (f := fun t : ℝ => (centredPosition m j, t)), hd.fderiv]
      rfl
    have : ((0 : ℝ), (1 : ℝ)) = 0 :=
      (hK.bijective_mfderiv _).injective (h1.symm.trans (h0.trans (map_zero _).symm))
    exact one_ne_zero (congrArg Prod.snd this)
  · obtain ⟨n, n', hn⟩ := hK.injective_mod _ _ e
    obtain ⟨h1, h2⟩ := Prod.mk.inj hn
    have hi := abs_lt.1 (abs_centredPosition i)
    have hj := abs_lt.1 (abs_centredPosition j)
    obtain rfl : n = 0 := int_eq_zero_of_abs_lt (by rw [abs_lt]; constructor <;> linarith)
    refine ⟨(strictMono_centredPosition m).injective (by simpa using h1.symm), n', by linarith⟩

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- The straight strands make the shadow of a row. -/
lemma isRowShadow_strands (m : ℕ) :
    IsRowShadow K m (K '' {p | ∃ j, p.1 = centredPosition m j}) ∧
      ∀ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2), ∀ u : ℝ,
        K (t, u) ∈ K '' {p | ∃ j, p.1 = centredPosition m j} → |t| ≤ 1 / 8 := by
  have hiff : ∀ t u, K (t, u) ∈ K '' {p | ∃ j, p.1 = centredPosition m j} ↔
      ∃ j, ∃ n : ℤ, t = centredPosition m j + n := fun t u => by
    constructor
    · rintro ⟨⟨a, b⟩, ⟨j, rfl⟩, e⟩
      obtain ⟨n, n', hn⟩ := hK.injective_mod _ _ e
      exact ⟨j, n, (Prod.mk.inj hn).1⟩
    · rintro ⟨j, n, rfl⟩
      exact ⟨(centredPosition m j, u), ⟨j, rfl⟩, by simpa using (hK.apply_add n 0 _ u).symm⟩
  have hbd : ∀ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2), ∀ u : ℝ,
      K (t, u) ∈ K '' {p | ∃ j, p.1 = centredPosition m j} → |t| ≤ 1 / 8 := fun t ht u h => by
    obtain ⟨j, n, rfl⟩ := (hiff t u).1 h
    have hj := abs_lt.1 (abs_centredPosition j)
    obtain rfl : n = 0 := int_eq_zero_of_abs_lt (by
      rw [abs_lt]; constructor <;> linarith [ht.1, ht.2])
    rw [Int.cast_zero, add_zero]
    exact (abs_centredPosition j).le
  refine ⟨⟨fun t u _ => hiff t u, fun u _ h => ?_⟩, hbd⟩
  have := hbd (1 / 2) (by norm_num) u h
  norm_num at this

omit hK [T2Space F] in
/-- Straight strands in the band that miss the middle vertical make the shadow of a row. -/
lemma isRowShadow_of_isStraightAt {L : FramedLink ((𝓡 2).prod 𝓘(ℝ)) (F × openUnitInterval)}
    (hst : L.IsStraightAt (band K) (centredPosition m))
    (hmiss : Disjoint L.shadow (K '' ({1 / 2} ×ˢ Ioo 0 1))) : IsRowShadow K m L.shadow := by
  refine ⟨fun t u hu => ?_, fun u hu h =>
    disjoint_left.1 hmiss h ⟨(1 / 2, u), ⟨rfl, hu⟩, rfl⟩⟩
  have h4 := abs_le.1 hu
  have hπ := Real.pi_pos
  have hmem : ∀ {v : ℝ}, |v| ≤ 1 / 4 → π * v ∈ Ioo (-(π / 2)) (π / 2) := fun {v} hv => by
    obtain ⟨a, b⟩ := abs_le.1 hv
    constructor <;> nlinarith
  have h1 : |Real.tan (π * u)| ≤ 1 := by
    rw [abs_le, ← Real.tan_pi_div_four, ← Real.tan_neg]
    constructor
    · exact Real.strictMonoOn_tan.monotoneOn ⟨by linarith, by linarith⟩ (hmem hu) (by nlinarith)
    · exact Real.strictMonoOn_tan.monotoneOn (hmem hu) ⟨by linarith, by linarith⟩ (by nlinarith)
  have := hst t _ h1
  rwa [show band K (t, Real.tan (π * u)) = K (t, u) by
    simp only [band]
    rw [Real.arctan_tan (hmem hu).1 (hmem hu).2, mul_div_cancel_left₀ _ hπ.ne']] at this

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- Over a window of the square the straight strands are lines. -/
lemma preimage_strands (hs : s = 1 ∨ s = -1) (hk : 0 < k) {B : ℝ × ℝ → F}
    (hB : ∀ q, B q = K (s * (Real.arctan (k * q.1) / π), 1 / 2 + Real.arctan q.2 / π))
    (hr : r < Real.arctan k / π) (hr8 : 1 / 8 ≤ r) :
    B ⁻¹' (K '' {p | ∃ j, p.1 = centredPosition m j}) =
      rowLines (fun j => Real.tan (π * centredPosition m j) / k) := by
  obtain ⟨hS, hbd⟩ := hK.isRowShadow_strands m
  obtain ⟨htail, -, -⟩ :=
    hS.square_spec hK hs hk hr hr8 (fun t ht u _ h => (hbd t ht u h).trans hr8) hB
  have hkey : ∀ z : ℝ × ℝ, (z ∈ B ⁻¹' (K '' {p | ∃ j, p.1 = centredPosition m j}) ↔
      ((z.1, 2) : ℝ × ℝ) ∈ B ⁻¹' (K '' {p | ∃ j, p.1 = centredPosition m j})) := fun z => by
    have hmove : ∀ a u u', K (a, u) ∈ K '' {p | ∃ j, p.1 = centredPosition m j} →
        K (a, u') ∈ K '' {p | ∃ j, p.1 = centredPosition m j} := by
      rintro a u u' ⟨p, ⟨j, hj⟩, e⟩
      obtain ⟨n, n', hn⟩ := hK.injective_mod _ _ e
      refine ⟨(p.1, u'), ⟨j, hj⟩, ?_⟩
      rw [(Prod.mk.inj hn).1]
      simpa using (hK.apply_add n 0 p.1 u').symm
    simp only [mem_preimage, hB]
    exact ⟨hmove _ _ _, hmove _ _ _⟩
  ext z
  rw [hkey, htail _ (by norm_num)]
  rfl

/-- A level of straight strands in the square is carried to the axis. -/
lemma exists_isStraightAt_of_squareLevel {L : FramedLink ((𝓡 2).prod 𝓘(ℝ)) (F × openUnitInterval)}
    (hL : L.IsFlat) (hs : s = 1 ∨ s = -1) (hk : 0 < k) {B : ℝ × ℝ → F}
    (hB : ∀ q, B q = K (s * (Real.arctan (k * q.1) / π), 1 / 2 + Real.arctan q.2 / π))
    (hmiss : ∀ u ∈ Ioo (0 : ℝ) 1, K (1 / 2, u) ∉ L.shadow) {l w : ℝ} (hw : 0 < w) {n : ℕ}
    {y : Fin n → ℝ} (hy : Injective y)
    (hlev : ∀ q : ℝ × ℝ, |q.2 - l| < w → (q ∈ B ⁻¹' L.shadow ↔ ∃ j, q.1 = y j)) :
    ∃ (L' : FramedLink ((𝓡 2).prod 𝓘(ℝ)) (F × openUnitInterval)) (z : Fin n → ℝ),
      L.IsIsotopic L' ∧ L'.IsFlat ∧ L'.IsStraightAt (band K) z ∧ Injective z ∧
        ∀ j, |z j| < 1 / 2 := by
  have hπ := Real.pi_pos
  have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hI : ∀ a, |s * (Real.arctan (k * a) / π)| < 1 / 2 := fun a => by
    rw [abs_mul, hs1, one_mul]; exact abs_arctan_div_pi_lt _
  set g : ℝ → ℝ := fun b => 1 / 2 + Real.arctan b / π
  have hgc : Continuous g := by fun_prop
  have hgmono : StrictMono g := fun a b h => by
    have := div_lt_div_of_pos_right (Real.arctan_strictMono h) hπ
    simp only [g]
    linarith
  have hgI : ∀ b, g b ∈ Ioo (0 : ℝ) 1 := fun b => by
    have := abs_lt.1 (abs_arctan_div_pi_lt b)
    constructor <;> simp only [g] <;> linarith
  obtain ⟨η, hη, hη1, hη2⟩ : ∃ η > 0, η ≤ g l - g (l - w) ∧ η ≤ g (l + w) - g l :=
    ⟨_, lt_min (sub_pos.2 (hgmono (by linarith))) (sub_pos.2 (hgmono (by linarith))),
      min_le_left _ _, min_le_right _ _⟩
  set z : Fin n → ℝ := fun j => s * (Real.arctan (k * y j) / π)
  have hzone : ∀ t u : ℝ, |u| < η →
      (K (t, u + g l) ∈ L.shadow ↔ ∃ j, ∃ i : ℤ, t = z j + i) := by
    intro t u hu
    obtain ⟨h1, h2⟩ := abs_lt.1 hu
    obtain ⟨b, ⟨hb1, hb2⟩, hb⟩ := intermediate_value_Ioo (show l - w ≤ l + w by linarith)
      hgc.continuousOn (show u + g l ∈ Ioo (g (l - w)) (g (l + w)) from
        ⟨by linarith, by linarith⟩)
    have hbl : |b - l| < w := abs_lt.2 ⟨by linarith, by linarith⟩
    have hshift : ∀ (a : ℝ) (i : ℤ), K (a + i, u + g l) = K (a, u + g l) := fun a i => by
      simpa using hK.apply_add i 0 a (u + g l)
    constructor
    · intro h
      obtain ⟨t', ht'd⟩ : ∃ t', t' = Int.fract (t + 1 / 2) - 1 / 2 := ⟨_, rfl⟩
      have ht' : t = t' + ⌊t + 1 / 2⌋ := by
        linarith [Int.fract_add_floor (t + 1 / 2)]
      rw [ht', hshift] at h
      rcases eq_or_lt_of_le (show -(1 / 2) ≤ t' by linarith [Int.fract_nonneg (t + 1 / 2)]) with
        e0 | h0
      · refine absurd ?_ (hmiss (u + g l) (hb ▸ hgI b))
        rwa [← e0, ← hK.periodic_fst, show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at h
      · set a := Real.tan (π * (s * t')) / k
        obtain ⟨h3, h4⟩ := abs_lt.1 (show |s * t'| < 1 / 2 by
          rw [abs_mul, hs1, one_mul, abs_lt]
          exact ⟨h0, by linarith [Int.fract_lt_one (t + 1 / 2)]⟩)
        have hfa : s * (Real.arctan (k * a) / π) = t' := by
          simp only [a]
          rw [mul_div_cancel₀ _ hk.ne', Real.arctan_tan (by nlinarith) (by nlinarith),
            mul_div_cancel_left₀ _ hπ.ne', ← mul_assoc, hs2, one_mul]
        obtain ⟨j, hj⟩ := (hlev (a, b) hbl).1 (by
          rw [mem_preimage, hB]
          show K (s * (Real.arctan (k * a) / π), g b) ∈ L.shadow
          rwa [hfa, hb])
        exact ⟨j, ⌊t + 1 / 2⌋, ht'.trans (by rw [← hfa, show a = y j from hj])⟩
    · rintro ⟨j, i, rfl⟩
      have hmem := (hlev (y j, b) hbl).2 ⟨j, rfl⟩
      rw [mem_preimage, hB] at hmem
      rw [hshift, ← hb]
      exact hmem
  obtain ⟨G, hG, hGi, hGd, hG0, hGK⟩ := hK.exists_translate (0, -g l)
  obtain ⟨L₁, hiso₁, hf₁, hs₁'⟩ := hL.exists_isIsotopic_move hG hGi hGd hG0
  have hev : ∀ᶠ u : ℝ in 𝓝 0, |Real.arctan u / π| < η :=
    (((Real.continuous_arctan.div_const π).abs).tendsto' 0 0 (by simp)).eventually
      (gt_mem_nhds hη)
  obtain ⟨ε, hε, hεη⟩ := Metric.eventually_nhds_iff.1 hev
  have hzone₁ : ∀ t u, |u - 0| < min ε 1 →
      (band K (t, u) ∈ L₁.shadow ↔ ∃ j, ∃ i : ℤ, t = z j + i) := fun t u hu => by
    rw [sub_zero] at hu
    rw [← hzone t _ (hεη (show dist u 0 < ε by
      rw [Real.dist_0_eq_abs]; exact hu.trans_le (min_le_left _ _))), hs₁']
    have hmove : G 1 (K (t, Real.arctan u / π + g l)) = band K (t, u) := by
      rw [hGK]; simp [band]
    rw [← hmove, (hGi 1).mem_set_image]
  obtain ⟨L₂, hiso₂, hf₂, hst₂, -⟩ := hf₁.exists_isStraightAt_of_level hK.isAnnularBand_band
    (lt_min hε one_pos) (by simp) hzone₁
  refine ⟨L₂, z, .trans _ _ _ hiso₁ hiso₂, hf₂, hst₂, fun i j h => hy ?_, fun j => hI _⟩
  have h1 := mul_left_cancel₀ (show s ≠ 0 by rintro rfl; simp at hs2) h
  exact mul_left_cancel₀ hk.ne' (Real.arctan_injective ((div_left_inj' hπ.ne').1 h1))

end IsTorusChart

namespace IsTorusChart

variable (hK : IsTorusChart K) [T2Space F] [IsManifold (𝓡 2) ∞ F] [SecondCountableTopology F]
  {P : SimpleDiagram (𝓡 2) F} {genera : List ℕ} {o : ManifoldOrientation (𝓡 2) F}
  {c : F × openUnitInterval → standardHandlebodyUnion genera}
include hK

/-- **One link for each number of crossings.** For a diagram of one curve along the axis, the
vector of a flat link that runs straight at the band and misses the middle vertical is a multiple
of one vector modulo diagrams with fewer crossings and the same signs. -/
theorem exists_vector_span (hn : P.numComponents = 1)
    (hcore : ∀ i t, P.component i t = K (t, 0))
    (hc : IsBoundaryCollar (thickeningOrientation o) (standardHandlebodyOrientation genera) c)
    {R : Type*} [CommRing R] {A : Rˣ} (hA : IsUnit (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2)) (m : ℕ) :
    ∃ w, ∀ L : FramedLink ((𝓡 2).prod 𝓘(ℝ)) (F × openUnitInterval), L.IsFlat →
      L.IsStraightAt (band K) (centredPosition m) →
      Disjoint L.shadow (K '' ({1 / 2} ×ˢ Ioo 0 1)) →
      collarVector hc R A (SkeinModule.mk _ R A L) ∈
        (R ∙ w) ⊔ crossingSpan hc R A P (collarSigns c L) (· < fun _ => m) := by
  have hπ := Real.pi_pos
  obtain ⟨L₀, hL₀⟩ := hK.exists_straightLink m
  refine ⟨collarVector hc R A (SkeinModule.mk _ R A L₀), fun L hL hst hmiss => ?_⟩
  obtain ⟨hf₀, -, -⟩ := FramedLink.isFlat_of_support_eq one_pos hL₀
  obtain ⟨L₁, hiso, hsup⟩ := hL.exists_isIsotopic_support_eq middleHeight one_pos
  obtain ⟨hf₁, -, -⟩ := FramedLink.isFlat_of_support_eq one_pos hsup
  rw [SkeinModule.mk_eq_mk_of_isIsotopic hiso, collarSigns_eq_of_isIsotopic hc hiso]
  have hS := isRowShadow_of_isStraightAt hst hmiss
  obtain ⟨hS₀, hbd₀⟩ := hK.isRowShadow_strands m
  obtain ⟨r, hr8, hr2, hr⟩ := hS.exists_bound hK L.isCompact_shadow.isClosed
  have hrπ : π * r ∈ Ioo (-(π / 2)) (π / 2) := ⟨by nlinarith, by nlinarith⟩
  set k := Real.tan (π * r) + 1
  have hrk : r < Real.arctan k / π := by
    rw [lt_div_iff₀ hπ, mul_comm]
    exact (Real.arctan_tan hrπ.1 hrπ.2).symm.trans_lt (Real.arctan_strictMono (lt_add_one _))
  have hk : 0 < k :=
    add_pos (Real.tan_pos_of_pos_of_lt_pi_div_two (by nlinarith) hrπ.2) one_pos
  obtain ⟨W, s, hs, hB, hframe⟩ := hK.exists_window o hk
  obtain ⟨htail, hwidth, hout⟩ := hS.square_spec hK hs hk hrk hr8 hr hB
  obtain ⟨htail₀, hwidth₀, hout₀⟩ := hS₀.square_spec hK hs hk hrk hr8
    (fun t ht u _ h => (hbd₀ t ht u h).trans hr8) hB
  set y : Fin m → ℝ := fun j => Real.tan (π * centredPosition m j) / k
  have hy1 : ∀ j, |y j| < 1 := fun j =>
    hwidth₀ (y j, 2) ((htail₀ _ (by norm_num)).2 ⟨j, rfl⟩)
  have hym : StrictMono y := fun i j h => by
    have hi := abs_lt.1 (abs_centredPosition i)
    have hj := abs_lt.1 (abs_centredPosition j)
    exact div_lt_div_of_pos_right (Real.strictMonoOn_tan ⟨by nlinarith, by nlinarith⟩
      ⟨by nlinarith, by nlinarith⟩ (mul_lt_mul_of_pos_left (strictMono_centredPosition m h) hπ)) hk
  have hov₀ := isFlatOver_of_support_eq hframe hL₀
  have hC₀ := outsideBox_of_support_eq hframe hL₀
  have hov := isFlatOver_of_support_eq hframe hsup
  have hC := outsideBox_of_support_eq hframe hsup
  have hCC : outsideBox W L₁ = outsideBox W L₀ := by rw [hC, hC₀, hout, hout₀]
  rw [hK.preimage_strands hs hk hB hrk hr8] at hov₀
  have hflatrow : IsFlatRow W (outsideBox W L₀) y :=
    hov₀.isFlatRow hf₀.isRegularShadow hy1 hym
  obtain ⟨D, e, hD⟩ := hov.exists_realises continuous_fst hf₁.isRegularShadow hy1 hym htail hwidth
  rw [hCC] at hD
  have hps := isIntervalBundleWithZeroSection_prod (𝓡 2) F
  by_cases hid : D = PlanarMatching.id m
  · -- straight strands with circles
    subst hid
    have hid₀ : Realises W (outsideBox W L₀) y (PlanarMatching.id m) 0 L₀ := by
      refine hov₀.realises (isPlanarTangle_segments hym.injective (by norm_num))
        (fun z hz => ?_) (fun z hz => ?_) rfl
      · obtain ⟨-, i, hi⟩ := mem_segments.1 hz
        rw [hi]; exact hy1 i
      · rw [mem_segments]
        exact ⟨fun ⟨i, hi⟩ => ⟨abs_le.1 hz.2.le, i, hi⟩, fun ⟨_, i, hi⟩ => ⟨i, hi⟩⟩
    have h := Realises.pow_smul_mk (R := R) (A := A) (by simp) hps hflatrow hD hid₀
    rw [pow_zero, one_smul] at h
    exact Submodule.mem_sup_left (Submodule.mem_span_singleton.2 ⟨_, by rw [h, map_smul]⟩)
  -- a turn: a level with fewer strands
  obtain ⟨e', L₂, S₂, l, w, n, y', hn', hyi', hy', hw, hlw, hD₂, hov₂, hlev⟩ :=
    hflatrow.exists_realises_narrow hps.isLineFibred hid
  have hq := Realises.pow_smul_mk (R := R) (A := A) (by simp) hps hflatrow hD hD₂
  obtain ⟨T, -, -, -, hout₂⟩ := hD₂.exists_isFlatOver hps.isLineFibred hflatrow
  set X₂ : Set F :=
    (K '' {p | ∃ j, p.1 = centredPosition m j} \ W.base '' square) ∪ W.base '' (S₂ ∩ square)
  have hsup₂ : L₂.support = (fun x => liftPoint (𝓡 2) x middleHeight 1) '' X₂ := by
    rw [hov₂.holdsInBox.2, hout₂, hC₀, image_union, image_image]
    congr 1
    ext z
    constructor
    · rintro ⟨p, ⟨hp, hb⟩, rfl⟩
      obtain ⟨v, hv, rfl⟩ := mem_planarLift_iff.1 hp
      exact ⟨v, ⟨hv, flatPt_mem_modelBox.1 hb⟩, (hframe v).symm⟩
    · rintro ⟨v, ⟨hv, hsq⟩, rfl⟩
      exact ⟨_, ⟨mem_planarLift_iff.2 ⟨v, hv, rfl⟩, flatPt_mem_modelBox.2 hsq⟩, hframe v⟩
  obtain ⟨hf₂, hs₂, -⟩ := FramedLink.isFlat_of_support_eq one_pos hsup₂
  have hlev' : W.base ⁻¹' L₂.shadow = S₂ := by
    rw [hs₂]; exact (isFlatOver_of_support_eq hframe hsup₂).unique hov₂
  have hmiss₂ : ∀ u ∈ Ioo (0 : ℝ) 1, K (1 / 2, u) ∉ L₂.shadow := by
    intro u hu h
    rcases hs₂.subset h with ⟨h, -⟩ | ⟨v, -, hv⟩
    · exact hS₀.miss u hu h
    · rw [hB] at hv
      obtain ⟨i, i', hi⟩ := hK.injective_mod _ _ hv
      have hv1 := abs_lt.1 (show |s * (Real.arctan (k * v.1) / π)| < 1 / 2 by
        rw [abs_mul, show |s| = 1 by rcases hs with rfl | rfl <;> norm_num, one_mul]
        exact abs_arctan_div_pi_lt _)
      have hi' := (Prod.mk.inj hi).1
      have a1 : (0 : ℝ) < i := by linarith
      have a2 : (i : ℝ) < 1 := by linarith
      norm_cast at a1 a2
      omega
  obtain ⟨L₃, z, hiso₃, hf₃, hst₃, hzi, hzI⟩ :=
    hK.exists_isStraightAt_of_squareLevel hf₂ hs hk hB hmiss₂ hw hyi'
      fun q hq => by rw [hlev']; exact hlev q hq
  have hcoreb : ∀ i t, band K (t, 0) = P.component i t := fun i t => by rw [band_zero, hcore]
  have hsign : collarSigns c L₃ = collarSigns c L₁ := by
    rw [← collarSigns_eq_of_isIsotopic hc hiso₃]
    funext j
    refine FramedLink.windingSign_eq_of_sdiff_eq W.isPositiveEmbedding
      (mdifferentiable_collarAngle hc.contMDiff j) ?_
    have key : ∀ M : FramedLink ((𝓡 2).prod 𝓘(ℝ)) (F × openUnitInterval),
        M.image \ W.space '' Skein.modelBox = TotalSpace.proj '' outsideBox W M := fun M => by
      ext p
      constructor
      · rintro ⟨⟨v, hv, rfl⟩, hp⟩; exact ⟨v, ⟨hv, hp⟩, rfl⟩
      · rintro ⟨v, ⟨hv, hp⟩, rfl⟩; exact ⟨mem_image_of_mem _ hv, hp⟩
    rw [key, key, hout₂, hCC]
  have hmem₃ : collarVector hc R A (SkeinModule.mk _ R A L₂) ∈
      crossingSpan hc R A P (collarSigns c L₁) (· < fun _ => m) := by
    rw [SkeinModule.mk_eq_mk_of_isIsotopic hiso₃]
    refine collarVector_mk_mem_crossingSpan hc ⟨hf₃, fun i =>
      hf₃.isShadowTransverse_of_isStraightAt hK.isAnnularBand_band (hcoreb i) hst₃⟩ hsign ?_
    have hcard : crossingNumbers P L₃ = fun _ => n := funext fun i =>
      hst₃.ncard_inter hK.isAnnularBand_band (hcoreb i) hzI hzi
    rw [hcard, Pi.lt_def]
    exact ⟨fun _ => (by omega : n ≤ m), ⟨0, by omega⟩, (by omega : n < m)⟩
  refine Submodule.mem_sup_right ?_
  obtain ⟨v, hv⟩ := hA.pow e'
  have h := congrArg (collarVector hc R A) hq
  rw [map_smul, map_smul, ← hv] at h
  rw [← one_smul R (collarVector hc R A (SkeinModule.mk _ R A L₁)), ← v.inv_mul, mul_smul, h]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hmem₃)

end IsTorusChart

end Canon

end
