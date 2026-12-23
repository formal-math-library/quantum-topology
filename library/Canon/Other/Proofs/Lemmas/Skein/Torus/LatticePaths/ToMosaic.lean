import Canon.Other.Proofs.Lemmas.Skein.Torus.Lattice.Link
import Canon.Other.Proofs.Lemmas.Skein.Torus.LatticePaths.Interpolation
import Canon.Other.Proofs.Lemmas.Skein.Torus.LatticePaths.StaircaseMosaic

/-!
# Every framed link is a mosaic up to framing

The rounded staircases of a fine sampling, with the heights of the original curves, are moved
vertically to the bumps of their mosaic; the order at the crossings stays. So every framed link in
the thickened punctured torus has up to a power of `-A³` the class of the link of a mosaic on a
lattice of odd size.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Real Set

namespace Canon.Skein.Torus

/-- Embedded curves whose angles are immersed form a link in angle coordinates. -/
lemma IsSpaceCurves.isAngleLink {n : ℕ} {V : Fin n → ℝ → (ℝ × ℝ) × ℝ} (h : IsSpaceCurves V)
    (hne : ∀ i t, deriv (fun t => (V i t).1) t ≠ 0) :
    IsAngleLink (fun i t => (V i t).1) fun i t => (V i t).2 :=
  ⟨fun i => (h.smooth i).fst, fun i => (h.smooth i).snd, h.height_mem,
    fun i t => (sub_mem_periods_iff.1 (h.periodic i t)).1.symm,
    fun i t => (sub_mem_periods_iff.1 (h.periodic i t)).2.symm,
    fun i j s t hv hz => h.injective i j s t (sub_mem_periods_iff.2 ⟨hv, hz⟩), hne⟩

namespace Lattice.Sampling

open Mosaic (cell)

variable {n : ℕ} {V : Fin n → ℝ → (ℝ × ℝ) × ℝ} (P : Sampling V)

/-- The time change is strictly increasing. -/
lemma strictMono_time (i : Fin n) : StrictMono (P.corners.time i) :=
  strictMono_of_deriv_pos (P.deriv_time_pos i)

/-- Whole periods add whole rounds to the time. -/
lemma time_add_int (i : Fin n) (t : ℝ) (k : ℤ) :
    P.corners.time i (t + k) = P.corners.time i t + k * P.corners.steps i := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => push_cast at *; rw [← add_assoc, P.corners.time_add_one, ih]; ring
  | pred k ih =>
    have h := P.corners.time_add_one i (t + (-k - 1 : ℤ))
    push_cast at *
    rw [show t + (-(k : ℝ) - 1) + 1 = t + -(k : ℝ) by ring, ih] at h
    linarith

/-- The time takes every value. -/
lemma surjective_time (i : Fin n) : Function.Surjective (P.corners.time i) := by
  intro y
  have hL : (0 : ℝ) < P.corners.steps i := by
    have := P.corners.two_le_steps i
    exact_mod_cast (by omega : (0 : ℤ) < P.corners.steps i)
  set k := ⌊(y - P.corners.time i 0) / P.corners.steps i⌋
  have h1 := P.time_add_int i 0 k
  have h2 := P.time_add_int i 0 (k + 1)
  rw [zero_add] at h1 h2
  have f1 := (le_div_iff₀ hL).1 (Int.floor_le ((y - P.corners.time i 0) / P.corners.steps i))
  have f2 := (div_lt_iff₀ hL).1
    (Int.lt_floor_add_one ((y - P.corners.time i 0) / P.corners.steps i))
  push_cast at h2
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (show (k : ℝ) ≤ (k : ℝ) + 1 by linarith)
    (P.corners.contDiff_time i).continuous.continuousOn
    (show y ∈ Icc (P.corners.time i k) (P.corners.time i ((k : ℝ) + 1)) from
      ⟨by linarith, by linarith⟩)
  exact ⟨t, ht⟩

/-- The height of the curve where its staircase is at a whole time. -/
def heightAt (i : Fin n) (m : ℤ) : ℝ := (V i (Function.surjInv (P.surjective_time i) m)).2

/-- The height is that at every parameter with this time. -/
lemma heightAt_eq {i : Fin n} {m : ℤ} {t : ℝ} (h : P.corners.time i t = m) :
    P.heightAt i m = (V i t).2 := by
  rw [heightAt, (P.strictMono_time i).injective
    ((Function.surjInv_eq (P.surjective_time i) _).trans h.symm)]

include P in
/-- Whole periods keep the heights. -/
lemma snd_add_int (i : Fin n) (t : ℝ) (k : ℤ) : (V i (t + k)).2 = (V i t).2 :=
  sub_eq_zero.1 (sub_mem_periods_of_int (fun j => ⟨_, ⟨rfl, _, _, rfl⟩, P.turns j⟩) i t k).1

/-- The heights repeat after whole rounds. -/
lemma heightAt_periodic (i : Fin n) {a b : ℤ} (h : P.corners.steps i ∣ a - b) :
    P.heightAt i a = P.heightAt i b := by
  obtain ⟨q, hq⟩ := h
  obtain ⟨t, ht⟩ := P.surjective_time i b
  have hq' : (a : ℝ) - b = P.corners.steps i * q := mod_cast hq
  rw [P.heightAt_eq ht, P.heightAt_eq (t := t + q) (by rw [P.time_add_int, ht]; linarith),
    P.snd_add_int]

/-- The staircase with the heights of the bumps of its mosaic. -/
def bumpHeight (i : Fin n) (t : ℝ) : ℝ :=
  bumpPath (P.corners.bumps P.heightAt i) (P.corners.time i t)

/-- The vertical movement from the heights of the curves to the bumps. -/
def raise (i : Fin n) (p : ℝ × ℝ) : (ℝ × ℝ) × ℝ :=
  (P.corners.curve i (P.corners.time i p.2), (1 - p.1) * (V i p.2).2 + p.1 * P.bumpHeight i p.2)

/-- The vertical movement starts where the straight one ends. -/
lemma raise_zero (i : Fin n) (t : ℝ) : P.raise i (0, t) = P.interpolate i (1, t) := by
  simp [raise, interpolate]

/-- The vertical movement is smooth. -/
lemma contDiff_raise (hV : IsSpaceCurves V) (i : Fin n) : ContDiff ℝ ∞ (P.raise i) :=
  (((P.corners.contDiff_curve i).comp (P.corners.contDiff_time i)).comp contDiff_snd).prodMk
    (((contDiff_const.sub contDiff_fst).mul ((hV.smooth i).snd.comp contDiff_snd)).add
      (contDiff_fst.mul
        (((contDiff_bumpPath _).comp (P.corners.contDiff_time i)).comp contDiff_snd)))

/-- The angles of the movements are immersed. -/
lemma deriv_fst_raise_ne (hV : IsSpaceCurves V) (u : ℝ) (i : Fin n) (t : ℝ) :
    deriv (fun t => (P.raise i (u, t)).1) t ≠ 0 := by
  have h := ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).hasFDerivAt (x := P.interpolate i (1, t)))
    |>.comp_hasDerivAt t (P.hasDerivAt_interpolate hV 1 i t)
  rw [show (fun t => (P.raise i (u, t)).1) = fun t => (P.interpolate i (1, t)).1 from
    funext fun t => by simp [raise, interpolate], show deriv (fun t => (P.interpolate i (1, t)).1) t
    = _ from h.deriv]
  exact P.velocity_one_ne i t

/-- The order of the heights at a crossing stays during the vertical movement. -/
lemma height_ne_of_isCrossing (hV : IsSpaceCurves V) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {i j : Fin n}
    {s t : ℝ} {m l : ℤ} {v : ZMod (2 * P.M + 1) × ZMod (2 * P.M + 1)}
    (h : P.corners.IsCrossing v i m j l) (hs : P.corners.time i s = m)
    (ht : P.corners.time j t = l) : (P.raise i (u, s)).2 ≠ (P.raise j (u, t)).2 := by
  have hz : P.heightAt i m ≠ P.heightAt j l := by
    rw [P.heightAt_eq hs, P.heightAt_eq ht]
    intro he
    obtain ⟨rfl, k, hk⟩ :=
      (P.isSpaceCurves hV (right_mem_Icc.2 zero_le_one)).injective i j s t <| by
      rw [sub_mem_periods_iff]
      refine ⟨?_, he⟩
      simp only [interpolate, sub_self, zero_smul, zero_add, one_smul, hs, ht]
      obtain ⟨⟨a, ha⟩, b, hb⟩ := Corners.cell_eq_iff.1 (h.1.trans h.2.1.symm)
      rw [P.corners.curve_eq (m := m) (by norm_num), P.corners.curve_eq (m := l) (by norm_num),
        (P.corners.sides_of_horizontal h.2.2.1).2, (P.corners.sides_of_vertical h.2.2.2).2,
        tilePoint_opp, tilePoint_opp, sub_self, sub_self, Mosaic.angleMap_scale_eq_iff]
      refine ⟨(a, b), ?_⟩
      simp only [neg_zero, zero_smul, add_zero, ← Mosaic.latticePoint_add]
      push_cast at ha hb
      congr 1
      ext <;> simp <;> linarith
    have hd : P.corners.steps i ∣ m - l := by
      refine ⟨-k, ?_⟩
      have : ((m - l : ℤ) : ℝ) = ((P.corners.steps i * -k : ℤ) : ℝ) := by
        push_cast
        rw [← hs, ← ht, hk, P.time_add_int]
        ring
      exact_mod_cast this
    exact P.corners.not_pass_both ((P.corners.same_visit hd).2.2.2.1.1 h.2.2.1) h.2.2.2
  have hpos : 0 < bend ((8 * (0 : ℝ)) ^ 2) / 8 := div_pos (bend_pos (by simp)) (by norm_num)
  have e : ∀ k (q : ℤ) (x : ℝ), P.corners.time k x = q → (P.raise k (u, x)).2 =
      (1 - u) * P.heightAt k q +
        u * (1 / 2 + P.corners.bumps P.heightAt k q * (bend ((8 * (0 : ℝ)) ^ 2) / 8)) :=
    fun k q x hx => by
    simp only [raise, bumpHeight, hx, bumpPath_eq _ (show |(q : ℝ) - q| ≤ 3 / 4 by norm_num),
      bumpPiece, sub_self, P.heightAt_eq hx]
  rw [e i m s hs, e j l t ht]
  rcases P.corners.bumps_of_isCrossing P.heightAt h (fun k a b => P.heightAt_periodic k) hz with
    ⟨hlt, hi, hj⟩ | ⟨hlt, hi, hj⟩ <;> rw [hi, hj]
  · refine ne_of_lt ((combination_lt hu (d := 0) ?_ ?_).trans_eq (add_zero _)) <;> linarith
  · refine ne_of_gt ((combination_lt hu (d := 0) ?_ ?_).trans_eq (add_zero _)) <;> linarith

/-- The vertical movement keeps the curves embedded. -/
theorem isSpaceCurves_raise (hV : IsSpaceCurves V) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsSpaceCurves fun i t => P.raise i (u, t) := by
  refine ⟨fun i => (P.contDiff_raise hV i).comp (contDiff_const.prodMk contDiff_id),
    fun i t => ?_, fun i t => ?_, fun i j s t h => ?_, fun i t h0 => ?_⟩
  · obtain ⟨b1, b2⟩ := bumpPath_mem (c := P.corners.bumps P.heightAt i)
      (fun _ => Tile.abs_bump_le _ _) (P.corners.time i t)
    exact (convex_Ioo (0 : ℝ) 1) (hV.height_mem i t)
      (show P.bumpHeight i t ∈ Ioo (0 : ℝ) 1 from ⟨by linarith!, by linarith!⟩)
      (by linarith [hu.2]) hu.1 (by ring)
  · simp only [raise, bumpHeight, P.corners.time_add_one, P.corners.curve_add_steps i (by omega),
      bumpPath_add_period (P.corners.bumps_add_steps P.heightAt i), P.turns i t]
    exact ⟨by simp, _, _, by simp; exact ⟨rfl, rfl⟩⟩
  · obtain ⟨he, hh⟩ := sub_mem_periods_iff.1 h
    rcases P.corners.eq_or_isCrossing_of_curve he with ⟨rfl, q, hq⟩ | ⟨m, l, hm, hl, hX | hX⟩
    · exact ⟨rfl, q, (P.strictMono_time i).injective (by rw [hq, P.time_add_int])⟩
    · exact absurd hh (P.height_ne_of_isCrossing hV hu hX hm hl)
    · exact absurd hh (P.height_ne_of_isCrossing hV hu hX hl hm).symm
  · refine P.deriv_fst_raise_ne hV u i t ?_
    have hd := (((P.contDiff_raise hV i).comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp) t (f := fun t => P.raise i (u, t))).hasDerivAt
    rw [show deriv (fun t => (P.raise i (u, t)).1) t = _ from
      (((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).hasFDerivAt).comp_hasDerivAt t hd).deriv, h0]
    exact map_zero _

/-- The angle coordinates of the rounded staircases at a stage of the vertical movement. -/
lemma isAngleLink_raise (hV : IsSpaceCurves V) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsAngleLink (fun i t => (P.raise i (u, t)).1) fun i t => (P.raise i (u, t)).2 :=
  (P.isSpaceCurves_raise hV hu).isAngleLink (P.deriv_fst_raise_ne hV u)

/-- At the end the framed points are those of the mosaic. -/
lemma support_raise_one (hV : IsSpaceCurves V) {c : ℝ} (hc : c ≠ 0) :
    (angleLink c hc (P.isAngleLink_raise hV (right_mem_Icc.2 zero_le_one))).support =
      ((P.corners.mosaic P.heightAt).link edgeRamp isRamp_edgeRamp c hc).support := by
  rw [support_angleLink, Mosaic.support_link]
  ext x
  simp only [mem_iUnion, mem_range, mem_image, raise, sub_self, zero_mul, zero_add, one_mul,
    bumpHeight]
  constructor
  · rintro ⟨i, t, rfl⟩
    exact ⟨_, P.corners.mem_cover P.heightAt i (P.corners.time i t), rfl⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨i, τ, hv, hz⟩ := P.corners.exists_of_mem_cover P.heightAt hy
    obtain ⟨t, rfl⟩ := P.surjective_time i τ
    exact ⟨i, t, by rw [hz]; exact framedPoint_congr hv.symm⟩

/-- Curves that avoid the puncture avoid it during the vertical movement. -/
lemma raise_mem_punctured (hp : ∀ i t, angleMap 1 (V i t).1 ∈ punctured) (u : ℝ) (i : Fin n)
    (t : ℝ) : angleMap 1 (P.raise i (u, t)).1 ∈ punctured := by
  simpa [raise, interpolate] using P.mem_punctured hp (right_mem_Icc.2 zero_le_one) i t

end Lattice.Sampling

variable {R : Type*} [CommRing R] {A : Rˣ}

/-- Every framed link in the thickened punctured torus has up to framing the class of the link of
a mosaic on a lattice of odd size. -/
theorem exists_mosaic_puncturedLink (L : FramedLink torusModel (punctured × openUnitInterval)) :
    ∃ (N : ℕ) (_ : NeZero N) (hN : Odd N) (D : Mosaic N),
      IsFramingMultiple (thickeningOrientation puncturedOrientation) R A
        (SkeinModule.mk (thickeningOrientation puncturedOrientation) R A L)
        (SkeinModule.mk (thickeningOrientation puncturedOrientation) R A
          (D.puncturedLink hN modelRamp isRamp_modelRamp (1 / 8) (by norm_num))) := by
  obtain ⟨V, hV, hp, hL⟩ := exists_isSpaceCurves_punctured L
  obtain ⟨P⟩ := Lattice.exists_sampling hV
  have hN : Odd (2 * P.M + 1) := odd_two_mul_add_one _
  refine ⟨2 * P.M + 1, inferInstance, hN, P.corners.mosaic P.heightAt, ?_⟩
  have hc : (1 / 8 : ℝ) ≠ 0 := by norm_num
  let L₁ := puncturedLink (1 / 8) hc (P.isAngleLink_raise hV (left_mem_Icc.2 zero_le_one))
    (P.raise_mem_punctured hp 0)
  let L₂ := puncturedLink (1 / 8) hc (P.isAngleLink_raise hV (right_mem_Icc.2 zero_le_one))
    (P.raise_mem_punctured hp 1)
  have hi : ∀ u i t, puncturedInclusion
      (puncturedPoint (1 / 8) (P.raise i (u, t)).1 (P.raise i (u, t)).2).proj =
        (spacePoint (P.raise i (u, t)) 0).proj := fun u i t =>
    puncturedInclusion_puncturedPoint (v := (P.raise i (u, t)).1) _ (P.raise_mem_punctured hp u i t)
  have h1 := mk_isFramingMultiple_of_puncturedFamily (R := R) (A := A) (P.contDiff_interpolate hV)
    (fun u hu => P.isSpaceCurves hV hu) (fun u hu => P.mem_punctured hp hu) (L := L) (L' := L₁)
    (Equiv.refl _) (Equiv.refl _)
    (fun i t => by rw [hL]; simp [Lattice.Sampling.interpolate])
    (fun i t => by simp [← P.raise_zero]; exact hi 0 i t)
  have h2 := mk_isFramingMultiple_of_puncturedFamily (R := R) (A := A) (P.contDiff_raise hV)
    (fun u hu => P.isSpaceCurves_raise hV hu) (fun u _ => P.raise_mem_punctured hp u) (L := L₁)
    (L' := L₂) (Equiv.refl _) (Equiv.refl _) (fun i t => hi 0 i t) (fun i t => hi 1 i t)
  refine (h1.trans h2).trans (.of_eq (SkeinModule.mk_eq_mk_of_isIsotopic (.trans _ _ _
    (FramedLink.isIsotopic_of_support_eq (L' := (P.corners.mosaic P.heightAt).puncturedLink hN
      edgeRamp isRamp_edgeRamp _ hc) (injective_tangentMap_puncturedInclusion.image_injective ?_))
    ((P.corners.mosaic P.heightAt).isIsotopic_puncturedLink hN isRamp_edgeRamp isRamp_modelRamp hc
      _ (by norm_num)))))
  rw [image_support_puncturedLink, Mosaic.image_support_puncturedLink]
  exact P.support_raise_one hV hc

end Canon.Skein.Torus

end
