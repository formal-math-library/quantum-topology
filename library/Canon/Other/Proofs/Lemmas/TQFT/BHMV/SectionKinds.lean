import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SectionLift
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.ArcBand
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.ChordSections

/-!
# The curves across the holes and over the chords as loops near the boundary

An open segment of a parallel to the second axis, with its ends off the handlebody and the rest
under it, gives a kind of loop near the boundary: the upright loops over the segment. Such are
the chords behind the holes and the segments on the negative side between the holes and the rim,
as the meridians of the holes are on the positive side. The flat lifts of the curves over these
segments add the loops of these kinds.

## Main definitions

* `Canon.BHMVPlanar.sectionKind`: the upright loops over a segment;
* `Canon.BHMVPlanar.chordKind`, `Canon.BHMVPlanar.lowerKind`: those over the chords and over the
  segments on the negative side of the holes.

## Main results

* `Canon.BHMVPlanar.adds_flatLift_chordCurve`, `Canon.BHMVPlanar.adds_flatLift_arcCurve`,
  `Canon.BHMVPlanar.adds_flatLift_arcCurve_neg`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

namespace StandardSurface

open HandlebodyProfile RegularFunction
open Skein.Closure (cn sn)

variable {g i k : ℕ}

/-- Half the distance from a hole to the rim is positive. -/
theorem arcRadius_pos (hk : k < g) : 0 < arcRadius g k (holeAbscissa k) := by
  obtain ⟨-, hb, -, -⟩ := holeEdge_lt_rim (g := g) hk (x := holeAbscissa k) (by simp)
  unfold arcRadius; linarith

/-- Over a hole the ordinate between the hole and the rim has a positive stretch. -/
theorem arcStretch_pos (hk : k < g) {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) :
    0 < arcStretch g k (holeAbscissa k,
      arcMiddle g k (holeAbscissa k) + arcRadius g k (holeAbscissa k) * a) := by
  obtain ⟨h0, hb, -, -⟩ := holeEdge_lt_rim (g := g) hk (x := holeAbscissa k) (by simp)
  have hy : 0 < arcMiddle g k (holeAbscissa k) + arcRadius g k (holeAbscissa k) * a := by
    unfold arcMiddle arcRadius; nlinarith [ha.1]
  exact div_pos (mul_pos (mul_pos (by linarith) (by linarith))
    (mul_pos (collarRatio_spec.2.1 _) (collarRatio_spec.2.1 _))) edge_pos

theorem sign_mul_mem {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) (s : Bool) :
    sign s * a ∈ Icc (-1 : ℝ) 1 := by
  cases s <;> simp [sign] <;> constructor <;> linarith [ha.1, ha.2]

/-- The oval across a hole on a side of the axis. -/
def holeOval (s : Bool) (hk : k < g) : UprightOval g where
  abscissa := holeAbscissa k
  ordinate a :=
    sign s * arcMiddle g k (holeAbscissa k) + arcRadius g k (holeAbscissa k) * a
  stretch a := arcRadius g k (holeAbscissa k) *
    √(arcStretch g k (holeAbscissa k,
      arcMiddle g k (holeAbscissa k) + arcRadius g k (holeAbscissa k) * (sign s * a)))
  contDiff_ordinate := contDiff_const.add (contDiff_const.mul contDiff_id)
  deriv_ordinate_pos a _ := by
    rw [deriv_const_add, deriv_const_mul_field, deriv_id'', mul_one]
    exact arcRadius_pos hk
  contDiffAt_stretch a ha := by
    have hy : ContDiff ℝ ∞ fun a : ℝ =>
        arcMiddle g k (holeAbscissa k) + arcRadius g k (holeAbscissa k) * (sign s * a) :=
      contDiff_const.add (contDiff_const.mul (contDiff_const.mul contDiff_id))
    refine contDiffAt_const.mul
      (ContDiffAt.sqrt ?_ (arcStretch_pos hk (sign_mul_mem ha s)).ne')
    unfold arcStretch
    dsimp only
    exact ((((hy.add contDiff_const).mul (contDiff_const.add hy)).mul
      ((collarRatio_spec.1.comp ((contDiff_const.add (hy.pow 2)).sub contDiff_const)).mul
        (collarRatio_spec.1.comp (contDiff_const.sub (contDiff_const.add (hy.pow 2)))))).div_const
          _).contDiffAt
  stretch_pos a ha := mul_pos (arcRadius_pos hk)
    (Real.sqrt_pos.2 (arcStretch_pos hk (sign_mul_mem ha s)))
  profile_eq a ha := by
    obtain ⟨-, -, hA, hB⟩ := holeEdge_lt_rim (g := g) hk (x := holeAbscissa k) (by simp)
    have hss := sign_mul_self s
    set x := holeAbscissa k
    set y := arcMiddle g k x + arcRadius g k x * (sign s * a) with hy
    have e0 : sign s * arcMiddle g k x + arcRadius g k x * a = sign s * y := by
      rw [hy]; linear_combination (-arcRadius g k x * a) * hss
    have e0' : (sign s * y) ^ 2 = y ^ 2 := by linear_combination y ^ 2 * hss
    have e1 : (x - holeAbscissa k) ^ 2 + y ^ 2 - 1 = (y - holeEdge k x) * (y + holeEdge k x) := by
      have : holeEdge k x ^ 2 = 1 - (x - holeAbscissa k) ^ 2 := Real.sq_sqrt hA.le
      linear_combination this
    have e2 : (3 * (g : ℝ) + 2) ^ 2 - (x ^ 2 + y ^ 2) = (rim g x - y) * (rim g x + y) := by
      have : rim g x ^ 2 = (3 * (g : ℝ) + 2) ^ 2 - x ^ 2 := Real.sq_sqrt hB.le
      linear_combination -this
    have he := edge_pos.ne'
    rw [e0, profile_eq_mul hk (by simp [x]), e0', ← collarRatio_spec.2.2, ← collarRatio_spec.2.2,
      mul_pow, Real.sq_sqrt (arcStretch_pos hk (sign_mul_mem ha s)).le, arcStretch]
    rw [e1, e2]
    have e5 : (y - holeEdge k x) * (rim g x - y) = arcRadius g k x ^ 2 * (1 - a ^ 2) := by
      rw [hy, arcRadius, arcMiddle]
      linear_combination (-((rim g x - holeEdge k x) / 2) ^ 2 * a ^ 2) * hss
    field_simp
    linear_combination (rim g x + y) * (y + holeEdge k x) *
      collarRatio ((y - holeEdge k x) * (y + holeEdge k x)) *
      collarRatio ((rim g x - y) * (rim g x + y)) * e5

theorem incl_arcCurve_eq_point (hk : k < g) (t : ℝ) :
    incl (arcCurve g true hk t) = (holeOval true hk).point t := by
  show incl (arcBand g k true (t, 0)) = _
  rw [incl_arcBand hk]
  ext l
  fin_cases l <;> simp [arcPoint, arcPlane, arcAbscissa, UprightOval.point, holeOval, sign]
  · simp [cn]
  · simp [cn, sn]
    ring

/-- On the negative side the curve runs the other way round the oval. -/
theorem incl_arcCurve_eq_point_neg (hk : k < g) (t : ℝ) :
    incl (arcCurve g false hk t) = (holeOval false hk).point (1 / 2 - t) := by
  show incl (arcBand g k false (t, 0)) = _
  rw [incl_arcBand hk]
  have hc : cn (1 / 2 - t) = -Real.cos (2 * Real.pi * t) := by
    rw [cn, show 2 * Real.pi * (1 / 2 - t) = Real.pi - 2 * Real.pi * t by ring, Real.cos_pi_sub]
  have hs : sn (1 / 2 - t) = Real.sin (2 * Real.pi * t) := by
    rw [sn, show 2 * Real.pi * (1 / 2 - t) = Real.pi - 2 * Real.pi * t by ring, Real.sin_pi_sub]
  ext l
  fin_cases l <;> simp [arcPoint, arcPlane, arcAbscissa, UprightOval.point, holeOval, sign, hc, hs,
    -one_div]
  · ring
  · ring_nf

theorem ordinate_holeOval (hk : k < g) :
    ((holeOval true hk).ordinate (-1) = 1 ∧
        (holeOval true hk).ordinate 1 = rim g (holeAbscissa k)) ∧
      (holeOval false hk).ordinate (-1) = -rim g (holeAbscissa k) ∧
        (holeOval false hk).ordinate 1 = -1 := by
  have : holeEdge k (holeAbscissa k) = 1 := by simp [holeEdge]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [holeOval, arcMiddle, arcRadius, sign, this] <;> ring

/-- The open chord behind the hole `i` lies under the handlebody. -/
theorem factor_pos_chord (hi : i < g) {q : Space} (hq : q 0 = chordAbscissa i)
    (hy : q 1 ∈ Ioo (-rim g (chordAbscissa i)) (rim g (chordAbscissa i))) (l : Option (Fin g)) :
    0 < factor g l q := by
  obtain ⟨hR, hR2⟩ := rim_chord hi
  have := sq_lt_sq' hy.1 hy.2
  match l with
  | none => simp [factor, hq]; linarith
  | some l =>
    simp only [factor, hq, chordAbscissa]
    rcases le_or_gt (l : ℕ) i with h | h
    · have : ((l : ℕ) : ℝ) ≤ i := by exact_mod_cast h
      nlinarith [sq_nonneg (q 1)]
    · have : (i : ℝ) + 1 ≤ (l : ℕ) := by exact_mod_cast h
      nlinarith [sq_nonneg (q 1)]

/-- The open segment below a hole lies under the handlebody. -/
theorem factor_pos_lower (hk : k < g) {q : Space} (hq : q 0 = holeAbscissa k)
    (hy : q 1 ∈ Ioo (-rim g (holeAbscissa k)) (-1)) (l : Option (Fin g)) :
    0 < factor g l q := by
  obtain ⟨-, -, -, hB⟩ := holeEdge_lt_rim (g := g) hk (x := holeAbscissa k) (by simp)
  have h2 : rim g (holeAbscissa k) ^ 2 = _ := Real.sq_sqrt hB.le
  have h3 : q 1 ^ 2 < rim g (holeAbscissa k) ^ 2 := by
    rw [← neg_sq (q 1)]
    exact pow_lt_pow_left₀ (by linarith [hy.1]) (by linarith [hy.2]) two_ne_zero
  match l with
  | none => simp [factor, hq]; linarith
  | some l =>
    simp only [factor, hq]
    nlinarith [hy.2, sq_nonneg (holeAbscissa k - 3 * (((l : ℕ) : ℝ) + 1))]

end StandardSurface

namespace BHMVPlanar

open Skein (LoopShape)
open StandardSurface (rim rim_chord chordAbscissa holeAbscissa)
open HandlebodyProfile (factor)

variable {g i k : ℕ}

/-- The upright loops over an open segment of the parallel to the second axis at the abscissa `c`
that lies under the handlebody and has its ends off it; such a loop avoids a part of the
handlebody if its middle square covers the cut of the part over the segment. -/
def sectionKind (c lo hi : ℝ) (hlh : lo < hi)
    (hin : ∀ q : EuclideanSpace ℝ (Fin 3), q 0 = c → q 1 ∈ Ioo lo hi →
      ∀ l : Option (Fin g), 0 < factor g l q)
    (hend : ∀ q : EuclideanSpace ℝ (Fin 3), q 0 = c → q 1 = lo ∨ q 1 = hi →
      ∃ l : Option (Fin g), factor g l q ≤ 0) : LoopKind [g] where
  toFun := turnAxes
  contMDiff := turnAxes.contDiff.contMDiff
  injective := turnAxes.injective
  injective_mfderiv x := by
    rw [mfderiv_eq_fderiv, turnAxes.fderiv]
    exact turnAxes.injective
  Allowed S := S.height = c ∧ ∀ a ∈ Icc (-1 : ℝ) 1,
    S.fst a ∈ Ioo lo hi ∧ S.snd a ∈ Ioo (0 : ℝ) 1
  Avoids S D := ∀ x ∈ D, x 0 = c → x 1 ∈ Ioo lo hi →
    x 1 ∈ Ioo (S.fst (-(7 / 10))) (S.fst (7 / 10)) ∧ x 2 ∈ Ioo (S.snd (-(7 / 10))) (S.snd (7 / 10))
  allowed_blend {S T} hS hT s := by
    have h0 := sub_nonneg.2 (Real.smoothTransition.le_one s)
    have h1 := Real.smoothTransition.nonneg s
    refine ⟨?_, fun a ha => ⟨?_, ?_⟩⟩
    · show (1 - _) * S.height + _ * T.height = _
      rw [hS.1, hT.1]
      ring
    · exact convex_Ioo lo hi (hS.2 a ha).1 (hT.2 a ha).1 h0 h1 (sub_add_cancel _ _)
    · exact convex_Ioo (0 : ℝ) 1 (hS.2 a ha).2 (hT.2 a ha).2 h0 h1 (sub_add_cancel _ _)
  avoids_blend {S T D} hS hT s x hx e e' := by
    have h0 := sub_nonneg.2 (Real.smoothTransition.le_one s)
    have h1 := Real.smoothTransition.nonneg s
    obtain ⟨⟨a, b⟩, c, d⟩ := hS x hx e e'
    obtain ⟨⟨a', b'⟩, c', d'⟩ := hT x hx e e'
    exact ⟨⟨convex_Iio (x 1) a a' h0 h1 (sub_add_cancel _ _),
      convex_Ioi (x 1) b b' h0 h1 (sub_add_cancel _ _)⟩,
      convex_Iio (x 2) c c' h0 h1 (sub_add_cancel _ _),
      convex_Ioi (x 2) d d' h0 h1 (sub_add_cancel _ _)⟩
  avoids_mono h hS x hx := hS x (h hx)
  avoids_of_forall h x hx := h x hx x rfl
  image_subset {S} hS := by
    rintro _ ⟨q, ⟨a, b, hab, q0, q1, q2⟩, rfl⟩
    have hIcc : ∀ {u v : ℝ}, u ^ 2 + v ^ 2 = 1 → u ∈ Icc (-1 : ℝ) 1 := fun {u v} h =>
      abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg v]))
    obtain ⟨hy, -⟩ := hS.2 a (hIcc hab)
    obtain ⟨-, hz⟩ := hS.2 b (hIcc (u := b) (v := a) (by linarith))
    rw [SetLike.mem_coe, HandlebodyProfile.mem_handlebody, HandlebodyProfile.profile_pos_iff]
    exact ⟨hin _ (by simp [q2, hS.1]) (by simpa [q0] using hy), by simpa [q1] using hz⟩
  disjoint {S D} hS hD := disjoint_left.2 fun p hp hpD => by
    obtain ⟨q, ⟨a, b, hab, q0, q1, q2⟩, rfl⟩ := hp
    have hmem := (hS.2 a (abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by nlinarith)))).1
    obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hD _ hpD (by simp [q2, hS.1]) (by simpa [q0] using hmem)
    simp [q0, q1] at a1 a2 b1 b2
    have ha := sq_lt_sq' (S.strictMono_fst.lt_iff_lt.1 a1) (S.strictMono_fst.lt_iff_lt.1 a2)
    have hb := sq_lt_sq' (S.strictMono_snd.lt_iff_lt.1 b1) (S.strictMono_snd.lt_iff_lt.1 b2)
    linarith
  exists_avoids {D} hD hDU := by
    have hC : IsCompact (D ∩ {x | x 0 = c ∧ x 1 ∈ Icc lo hi}) :=
      hD.inter_right ((isClosed_eq (EuclideanSpace.proj (0 : Fin 3)).continuous
        continuous_const).inter
          (isClosed_Icc.preimage (EuclideanSpace.proj (1 : Fin 3)).continuous))
    obtain ⟨μ, hμ, hμle⟩ := hC.exists_forall_le' (a := 0)
      (f := fun x => min (min (x 1 - lo) (hi - x 1)) (min (x 2) (1 - x 2)))
      (by fun_prop) (fun x ⟨hxD, hxc, hx1⟩ => by
        obtain ⟨hp, h0, h1⟩ := HandlebodyProfile.mem_handlebody.1 (hDU hxD)
        have hne : ¬ (x 1 = lo ∨ x 1 = hi) := fun h => by
          obtain ⟨l, hl⟩ := hend x hxc h
          exact hl.not_gt (HandlebodyProfile.profile_pos_iff.1 hp l)
        rw [not_or] at hne
        exact lt_min (lt_min (sub_pos.2 (hx1.1.lt_of_ne (Ne.symm hne.1)))
          (sub_pos.2 (hx1.2.lt_of_ne hne.2))) (lt_min h0 (sub_pos.2 h1)))
    obtain ⟨δ, hδ, hδμ, hδR, hδ4⟩ :
        ∃ δ : ℝ, 0 < δ ∧ δ < μ ∧ 2 * δ < hi - lo ∧ δ < 1 / 4 := by
      have h := lt_min hμ (lt_min (half_pos (sub_pos.2 hlh)) (by norm_num : (0 : ℝ) < 1 / 4))
      have h1 := min_le_left μ (min ((hi - lo) / 2) (1 / 4))
      have h2 := (min_le_right μ (min ((hi - lo) / 2) (1 / 4))).trans (min_le_left _ _)
      have h3 := (min_le_right μ (min ((hi - lo) / 2) (1 / 4))).trans (min_le_right _ _)
      exact ⟨min μ (min ((hi - lo) / 2) (1 / 4)) / 2, half_pos h, by linarith, by linarith,
        by linarith⟩
    obtain ⟨f, hf, hfd, hfv⟩ := exists_increasing_through 3 ![-1, -(7 / 10), 7 / 10, 1]
      ![lo + δ / 2, lo + δ, hi - δ, hi - δ / 2]
      (Fin.strictMono_iff_lt_succ.2 fun i => by
        fin_cases i <;> simp [Matrix.cons_val_two] <;> linarith)
      (Fin.strictMono_iff_lt_succ.2 fun i => by
        fin_cases i <;> simp [Matrix.cons_val_two] <;> linarith)
    obtain ⟨h, hh, hhd, hhv⟩ := exists_increasing_through 3 ![-1, -(7 / 10), 7 / 10, 1]
      ![δ / 2, δ, 1 - δ, 1 - δ / 2]
      (Fin.strictMono_iff_lt_succ.2 fun i => by
        fin_cases i <;> simp [Matrix.cons_val_two] <;> linarith)
      (Fin.strictMono_iff_lt_succ.2 fun i => by
        fin_cases i <;> simp [Matrix.cons_val_two] <;> linarith)
    let S : LoopShape := ⟨f, h, c, hf, hh, hfd, hhd⟩
    have f0 : f (-1) = lo + δ / 2 := hfv 0
    have f1 : f (-(7 / 10)) = lo + δ := hfv 1
    have f2 : f (7 / 10) = hi - δ := hfv 2
    have f3 : f 1 = hi - δ / 2 := hfv 3
    have g0 : h (-1) = δ / 2 := hhv 0
    have g1 : h (-(7 / 10)) = δ := hhv 1
    have g2 : h (7 / 10) = 1 - δ := hhv 2
    have g3 : h 1 = 1 - δ / 2 := hhv 3
    refine ⟨S, ⟨rfl, fun a ha => ?_⟩, fun x hx e e' => ?_⟩
    · have k1 := S.strictMono_fst.monotone ha.1
      have k2 := S.strictMono_fst.monotone ha.2
      have k3 := S.strictMono_snd.monotone ha.1
      have k4 := S.strictMono_snd.monotone ha.2
      simp only [S, f0, f3, g0, g3] at k1 k2 k3 k4 ⊢
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · have := hμle x ⟨hx, e, Ioo_subset_Icc_self e'⟩
      simp only [le_min_iff] at this
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := this
      simp only [S, f1, f2, g1, g2]
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- The upright loops over the chord behind the hole `i`. -/
def chordKind (hi : i < g) : LoopKind [g] :=
  sectionKind (chordAbscissa i) (-rim g (chordAbscissa i)) (rim g (chordAbscissa i))
    (neg_lt_self (rim_chord hi).1) (fun _ hq hy l => StandardSurface.factor_pos_chord hi hq hy l)
    fun q hq h => ⟨none, by
      have : q 1 ^ 2 = rim g (chordAbscissa i) ^ 2 := by rcases h with h | h <;> simp [h]
      simp [factor, hq, this, (rim_chord hi).2]⟩

/-- The upright loops across the hole `k` on the negative side. -/
def lowerKind (hk : k < g) : LoopKind [g] :=
  sectionKind (holeAbscissa k) (-rim g (holeAbscissa k)) (-1)
    (neg_lt_neg (by
      obtain ⟨-, h, -, -⟩ :=
        StandardSurface.holeEdge_lt_rim (g := g) hk (x := holeAbscissa k) (by simp)
      simpa [StandardSurface.holeEdge] using h))
    (fun _ hq hy l => StandardSurface.factor_pos_lower hk hq hy l)
    fun q hq h => by
      obtain ⟨-, -, -, hB⟩ :=
        StandardSurface.holeEdge_lt_rim (g := g) hk (x := holeAbscissa k) (by simp)
      rcases h with h | h
      · exact ⟨none, by simp [factor, hq, h, rim, Real.sq_sqrt hB.le]⟩
      · exact ⟨some ⟨k, hk⟩, by simp [factor, hq, h, holeAbscissa]⟩

variable {R : Type*} [CommRing R] {A : Rˣ}
  {Φ : SkeinAlgebra (StandardCollar.orientation g) R A →ₐ[R]
    Module.End R (bhmvStateSpace R A [g])}

/-- The flat lift of a chord curve adds the upright loops over the chord. -/
theorem adds_flatLift_chordCurve (hi : i < g)
    (hΦ : ∀ L, IsTQFTOperator (StandardCollar.isBoundaryCollar g) L
      (Φ (SkeinAlgebra.mk _ R A L))) :
    (chordKind hi).Adds (Φ (SkeinAlgebra.mk _ R A (StandardSurface.chordCurve g hi).flatLift)) := by
  refine (StandardSurface.chordSectionOval hi (x := chordAbscissa i) (by simp)).adds_flatLift hΦ rfl
    (fun S (hS : (chordKind hi).Allowed S) => ⟨hS.1, fun a ha => ?_⟩)
    (fun S D _ hD y hy z _ hmem => by
      simpa using hD _ hmem (by simp [StandardSurface.chordSectionOval])
        (by simpa [StandardSurface.chordSectionOval] using hy))
    (StandardSurface.incl_chordCurve_eq_section hi)
  obtain ⟨h1, h2⟩ := hS.2 a ha
  exact ⟨by simpa [StandardSurface.chordSectionOval] using h1, h2⟩

/-- The flat lift of the curve across a hole on the positive side adds the meridians of that
hole. -/
theorem adds_flatLift_arcCurve (hk : k < g)
    (hΦ : ∀ L, IsTQFTOperator (StandardCollar.isBoundaryCollar g) L
      (Φ (SkeinAlgebra.mk _ R A L))) :
    (meridianKind (genera := [g]) 0 (⟨k, hk⟩ : Fin [g][((0 : Fin [g].length) : ℕ)])).Adds
      (Φ (SkeinAlgebra.mk _ R A (StandardSurface.arcCurve g true hk).flatLift)) := by
  obtain ⟨⟨h0, h1⟩, -⟩ := StandardSurface.ordinate_holeOval hk
  have hx : (StandardSurface.holeOval true hk).abscissa = 3 * ((k : ℝ) + 1) := rfl
  refine (StandardSurface.holeOval true hk).adds_flatLift hΦ rfl (fun S hS => ⟨?_, fun a ha => ?_⟩)
    (fun S D _ hD y hy z hz hmem => ?_) (StandardSurface.incl_arcCurve_eq_point hk)
  · rw [hx, hS.height_eq]; simp [holeX]
  · obtain ⟨a1, a2, a3⟩ := hS.inside a ha
    rw [h0, h1]
    refine ⟨⟨a1, ?_⟩, by simpa using a3⟩
    simp [StandardSurface.rim, holeAbscissa]
    simp [holeX] at a2
    exact Real.lt_sqrt_of_sq_lt (by linarith)
  · rw [h0] at hy
    have h := hD _ hmem (by simp [hx, holeX]) (by simpa using hy.1) (by simpa using hz)
    simpa [hx] using h

/-- The flat lift of the curve across a hole on the negative side adds the upright loops over
the segment between that hole and the rim there. -/
theorem adds_flatLift_arcCurve_neg (hk : k < g)
    (hΦ : ∀ L, IsTQFTOperator (StandardCollar.isBoundaryCollar g) L
      (Φ (SkeinAlgebra.mk _ R A L))) :
    (lowerKind hk).Adds
      (Φ (SkeinAlgebra.mk _ R A (StandardSurface.arcCurve g false hk).flatLift)) := by
  obtain ⟨-, h0, h1⟩ := StandardSurface.ordinate_holeOval hk
  obtain ⟨γ, hγ⟩ := (StandardSurface.holeOval false hk).exists_curve
  have hrange : (StandardSurface.arcCurve g false hk).range = γ.range := by
    ext p
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨1 / 2 - t, RegularFunction.isEmbedding_incl.injective
        ((hγ _).trans (StandardSurface.incl_arcCurve_eq_point_neg hk t).symm)⟩
    · rintro ⟨t, rfl⟩
      exact ⟨1 / 2 - t, RegularFunction.isEmbedding_incl.injective
        ((StandardSurface.incl_arcCurve_eq_point_neg hk _).trans (by rw [hγ, sub_sub_cancel]))⟩
  rw [SkeinAlgebra.mk_eq_of_isIsotopic _ R A
    (SimpleClosedCurve.flatLift_isIsotopic_of_range_eq hrange)]
  refine (StandardSurface.holeOval false hk).adds_flatLift hΦ rfl
    (fun S (hS : (lowerKind hk).Allowed S) => ⟨hS.1, fun a ha => ?_⟩)
    (fun S D _ hD y hy z _ hmem => ?_) hγ
  · rw [h0, h1]; exact hS.2 a ha
  · rw [h0, h1] at hy
    simpa [StandardSurface.holeOval] using
      hD _ hmem (by simp [StandardSurface.holeOval]) (by simpa using hy)

end BHMVPlanar

end Canon

end
