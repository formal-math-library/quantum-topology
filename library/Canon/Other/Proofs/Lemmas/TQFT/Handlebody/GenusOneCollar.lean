import Canon.Other.Proofs.Lemmas.Manifold.FlatTorus.Diffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Family
import Canon.Other.Proofs.Lemmas.Skein.Torus.SpaceEmbedding
import Canon.Other.Proofs.Lemmas.TQFT.Collar.SolidTorus
import Canon.Other.Proofs.Skein.SkeinAlgebra.Map
import Canon.Other.Proofs.TQFT.BHMV.Collar
import Canon.Other.Proofs.TQFT.BHMV.StateSpace

/-!
# A collar of the standard handlebody of genus one

The round solid torus is deformed in space onto the standard handlebody of genus one: its round
section is squeezed onto a square, then moved onto the square section of each radial half-plane
about the hole. The tori about the core circle thereby become a collar of the standard handlebody,
joined in space to the standard embedding of the thickened torus.

## Main definitions

* `Canon.GenusOneCollar.deform`: the deformation, with inverse `Canon.GenusOneCollar.undeform`;
* `Canon.GenusOneCollar.collar`: the collar.

## Main results

* `Canon.GenusOneCollar.isBoundaryCollar_collar`: it is a collar of the closed oriented torus;
* `Canon.GenusOneCollar.exists_family`: the joining family.
-/

noncomputable section

open Set Metric Module
open scoped Manifold ContDiff Topology

namespace Canon.GenusOneCollar

open SolidTorusCollar (V axisDist coreDist solidTorus axisDist_pos)

/-- The distance from the centre of the hole to the outer rim, in a direction of cosine `c`. -/
def rim (c : ℝ) : ℝ := -3 * c + √(16 + 9 * c ^ 2)

lemma one_lt_rim {c : ℝ} (hc : c ^ 2 ≤ 1) : 1 < rim c := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 16 + 9 * c ^ 2 by positivity)
  have h0 := Real.sqrt_nonneg (16 + 9 * c ^ 2)
  unfold rim
  nlinarith [sq_nonneg (√(16 + 9 * c ^ 2) - 3 * c - 1)]

lemma lt_rim_iff {x y r : ℝ} (hr : 0 < r) (h : r ^ 2 = x ^ 2 + y ^ 2) :
    (3 + x) ^ 2 + y ^ 2 < 25 ↔ r < rim (x / r) := by
  have hS := Real.sq_sqrt (show (0 : ℝ) ≤ 16 + 9 * (x / r) ^ 2 by positivity)
  have hS0 := Real.sqrt_nonneg (16 + 9 * (x / r) ^ 2)
  have hx : x / r * r = x := div_mul_cancel₀ x hr.ne'
  unfold rim
  generalize x / r = c at hS hS0 hx ⊢
  generalize √(16 + 9 * c ^ 2) = S at hS hS0 ⊢
  subst hx
  constructor
  · intro hlt
    nlinarith [sq_nonneg (r + 3 * c - S), sq_nonneg (r + 3 * c + S)]
  · intro hlt
    have : 0 < r + 3 * c + S := by nlinarith [sq_nonneg (S + 3 * c)]
    nlinarith [mul_pos this (sub_pos.2 (show r + 3 * c < S by linarith))]

/-- The width of the section, at time `l` and in a direction of cosine `c`. -/
def width (l c : ℝ) : ℝ := (1 - l) + l * (rim c - 1) / 2

lemma width_pos {l c : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) (hc : c ^ 2 ≤ 1) : 0 < width l c := by
  have := one_lt_rim hc
  unfold width
  rcases h0.eq_or_lt with rfl | h0
  · simp
  · have : 0 < l * (rim c - 1) := mul_pos h0 (by linarith)
    linarith

/-- The first coordinate in the section, squeezed towards the square. -/
def squeezeFst (l : ℝ) (p : V) : ℝ := (axisDist p - 2) / √(1 - l * p 2 ^ 2)

/-- The second coordinate in the section, squeezed towards the square. -/
def squeezeSnd (l : ℝ) (p : V) : ℝ := p 2 / √(1 - l * (axisDist p - 2) ^ 2)

/-- The radius about the moving axis of the deformed point. -/
def radius (l : ℝ) (p : V) : ℝ :=
  2 * (1 - l) + l * (1 + (rim (p 0 / axisDist p) - 1) / 2) +
    width l (p 0 / axisDist p) * squeezeFst l p

/-- The deformation of the solid torus at time `l`. -/
def deform (l : ℝ) (p : V) : V :=
  !₂[3 * l + radius l p * (p 0 / axisDist p), radius l p * (p 1 / axisDist p),
    l / 2 + ((1 - l) + l / 2) * squeezeSnd l p]

/-- The distance from the moving axis. -/
def movedAxisDist (l : ℝ) (q : V) : ℝ := √((q 0 - 3 * l) ^ 2 + q 1 ^ 2)

/-- The first section coordinate of a deformed point. -/
def sectionFst (l : ℝ) (q : V) : ℝ :=
  (movedAxisDist l q - 2 * (1 - l) -
      l * (1 + (rim ((q 0 - 3 * l) / movedAxisDist l q) - 1) / 2)) /
    width l ((q 0 - 3 * l) / movedAxisDist l q)

/-- The second section coordinate of a deformed point. -/
def sectionSnd (l : ℝ) (q : V) : ℝ := (q 2 - l / 2) / ((1 - l) + l / 2)

/-- The inverse of the deformation. -/
def undeform (l : ℝ) (q : V) : V :=
  let a := sectionFst l q
  let b := sectionSnd l q
  let d := 1 - l ^ 2 * a ^ 2 * b ^ 2
  !₂[(2 + a * √((1 - l * b ^ 2) / d)) * ((q 0 - 3 * l) / movedAxisDist l q),
    (2 + a * √((1 - l * b ^ 2) / d)) * (q 1 / movedAxisDist l q),
    b * √((1 - l * a ^ 2) / d)]

variable {l : ℝ} {p : V}

lemma sq_coreDist_lt (hp : coreDist p < 1) : (axisDist p - 2) ^ 2 + p 2 ^ 2 < 1 := by
  rwa [coreDist, Real.sqrt_lt' one_pos, one_pow] at hp

lemma sq_axisDist (p : V) : axisDist p ^ 2 = p 0 ^ 2 + p 1 ^ 2 := Real.sq_sqrt (by positivity)

lemma sq_cos_le (hp : coreDist p < 1) : (p 0 / axisDist p) ^ 2 ≤ 1 := by
  rw [div_pow, div_le_one (by have := axisDist_pos hp; positivity), sq_axisDist]
  nlinarith

lemma squeeze_facts (h1 : l ≤ 1) (hp : coreDist p < 1) :
    0 < 1 - l * p 2 ^ 2 ∧ 0 < 1 - l * (axisDist p - 2) ^ 2 ∧
      squeezeFst l p ^ 2 < 1 ∧ squeezeSnd l p ^ 2 < 1 := by
  have h := sq_coreDist_lt hp
  have ha := mul_le_of_le_one_left (sq_nonneg (p 2)) h1
  have hb := mul_le_of_le_one_left (sq_nonneg (axisDist p - 2)) h1
  have hA : 0 < 1 - l * p 2 ^ 2 := by nlinarith [sq_nonneg (axisDist p - 2)]
  have hB : 0 < 1 - l * (axisDist p - 2) ^ 2 := by nlinarith [sq_nonneg (p 2)]
  refine ⟨hA, hB, ?_, ?_⟩
  · rw [squeezeFst, div_pow, Real.sq_sqrt hA.le, div_lt_one hA]
    linarith
  · rw [squeezeSnd, div_pow, Real.sq_sqrt hB.le, div_lt_one hB]
    linarith

lemma radius_pos (h0 : 0 ≤ l) (h1 : l ≤ 1) (hp : coreDist p < 1) : 0 < radius l p := by
  obtain ⟨-, -, hu, -⟩ := squeeze_facts h1 hp
  have hw := width_pos h0 h1 (sq_cos_le hp)
  obtain ⟨hu0, -⟩ := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 hu)
  have : -width l (p 0 / axisDist p) < width l (p 0 / axisDist p) * squeezeFst l p := by
    nlinarith
  unfold radius
  unfold width at this ⊢
  nlinarith

lemma deform_zero (hp : coreDist p < 1) : deform 0 p = p := by
  have hr := (axisDist_pos hp).ne'
  ext i
  fin_cases i <;> simp [deform, radius, width, squeezeFst, squeezeSnd] <;> field_simp

lemma movedAxisDist_deform (h0 : 0 ≤ l) (h1 : l ≤ 1) (hp : coreDist p < 1) :
    movedAxisDist l (deform l p) = radius l p := by
  have hr := axisDist_pos hp
  rw [movedAxisDist, Real.sqrt_eq_iff_eq_sq (by positivity) (radius_pos h0 h1 hp).le]
  simp [deform]
  field_simp
  linear_combination -(radius l p) ^ 2 * sq_axisDist p

/-- The inverse recovers every point of the solid torus. -/
lemma undeform_deform (h0 : 0 ≤ l) (h1 : l ≤ 1) (hp : coreDist p < 1) :
    undeform l (deform l p) = p := by
  have hr := axisDist_pos hp
  have hR := radius_pos h0 h1 hp
  have hw := width_pos h0 h1 (sq_cos_le hp)
  have hm : (1 - l) + l / 2 ≠ 0 := by linarith
  obtain ⟨hA, hB, -, -⟩ := squeeze_facts h1 hp
  have hp2 := sq_coreDist_lt hp
  have e0 : (deform l p 0 - 3 * l) / movedAxisDist l (deform l p) = p 0 / axisDist p := by
    rw [movedAxisDist_deform h0 h1 hp]; simp [deform]; field_simp
  have e1 : deform l p 1 / movedAxisDist l (deform l p) = p 1 / axisDist p := by
    rw [movedAxisDist_deform h0 h1 hp]; simp [deform]; field_simp
  have ea : sectionFst l (deform l p) = squeezeFst l p := by
    rw [sectionFst, e0, movedAxisDist_deform h0 h1 hp, div_eq_iff hw.ne']
    unfold radius
    ring
  have eb : sectionSnd l (deform l p) = squeezeSnd l p := by
    simp [sectionSnd, deform, hm]
  have hC : 0 < 1 - l * (axisDist p - 2) ^ 2 - l * p 2 ^ 2 := by
    nlinarith [mul_le_of_le_one_left (add_nonneg (sq_nonneg (axisDist p - 2)) (sq_nonneg (p 2))) h1]
  have hA' : (√(1 - l * p 2 ^ 2)) ^ 2 = 1 - l * p 2 ^ 2 := Real.sq_sqrt hA.le
  have hB' : (√(1 - l * (axisDist p - 2) ^ 2)) ^ 2 = 1 - l * (axisDist p - 2) ^ 2 :=
    Real.sq_sqrt hB.le
  set A := 1 - l * p 2 ^ 2 with hAdef
  set B := 1 - l * (axisDist p - 2) ^ 2 with hBdef
  have hd : 1 - l ^ 2 * squeezeFst l p ^ 2 * squeezeSnd l p ^ 2 =
      (1 - l * (axisDist p - 2) ^ 2 - l * p 2 ^ 2) / (A * B) := by
    rw [squeezeFst, squeezeSnd, div_pow, div_pow, ← hAdef, ← hBdef, hA', hB']
    field_simp
    rw [hAdef, hBdef]
    ring
  have hfst : (1 - l * squeezeSnd l p ^ 2) /
      (1 - l ^ 2 * squeezeFst l p ^ 2 * squeezeSnd l p ^ 2) = A := by
    rw [hd, squeezeSnd, div_pow, ← hBdef, hB']
    field_simp
  have hsnd : (1 - l * squeezeFst l p ^ 2) /
      (1 - l ^ 2 * squeezeFst l p ^ 2 * squeezeSnd l p ^ 2) = B := by
    rw [hd, squeezeFst, div_pow, ← hAdef, hA']
    field_simp
    rw [div_eq_one_iff_eq (by rw [hBdef] at hC; exact hC.ne')]
    ring
  have hu : squeezeFst l p * √A = axisDist p - 2 := by
    rw [squeezeFst, ← hAdef, div_mul_cancel₀ _ (Real.sqrt_pos.2 hA).ne']
  have hv : squeezeSnd l p * √B = p 2 := by
    rw [squeezeSnd, ← hBdef, div_mul_cancel₀ _ (Real.sqrt_pos.2 hB).ne']
  ext i
  fin_cases i <;> simp [undeform, ea, eb, e0, e1, hfst, hsnd, hu, hv]
  all_goals field_simp

lemma contDiff_coord (i : Fin 3) : ContDiff ℝ ∞ fun q : V => q i :=
  (EuclideanSpace.proj i : V →L[ℝ] ℝ).contDiff

lemma contDiff_rim : ContDiff ℝ ∞ rim :=
  (contDiff_const.mul contDiff_id).add
    ((contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))).sqrt fun c => by
      show 16 + 9 * c ^ 2 ≠ 0
      positivity)

/-- The deformation is smooth in the time and the point. -/
lemma contDiffAt_deform {x : ℝ × V} (h1 : x.1 ≤ 1) (hp : coreDist x.2 < 1) :
    ContDiffAt ℝ ∞ (fun x : ℝ × V => deform x.1 x.2) x := by
  obtain ⟨hA, hB, -, -⟩ := squeeze_facts h1 hp
  have hr := axisDist_pos hp
  have hl : ContDiffAt ℝ ∞ (fun x : ℝ × V => x.1) x := contDiff_fst.contDiffAt
  have hc (i : Fin 3) : ContDiffAt ℝ ∞ (fun x : ℝ × V => x.2 i) x :=
    ((contDiff_coord i).comp contDiff_snd).contDiffAt
  have hax : ContDiffAt ℝ ∞ (fun x : ℝ × V => axisDist x.2) x :=
    (((hc 0).pow 2).add ((hc 1).pow 2)).sqrt fun h => by simp [axisDist, h] at hr
  have hu : ContDiffAt ℝ ∞ (fun x : ℝ × V => squeezeFst x.1 x.2) x :=
    (hax.sub contDiffAt_const).div ((contDiffAt_const.sub (hl.mul ((hc 2).pow 2))).sqrt hA.ne')
      (Real.sqrt_pos.2 hA).ne'
  have hv : ContDiffAt ℝ ∞ (fun x : ℝ × V => squeezeSnd x.1 x.2) x :=
    (hc 2).div ((contDiffAt_const.sub (hl.mul ((hax.sub contDiffAt_const).pow 2))).sqrt hB.ne')
      (Real.sqrt_pos.2 hB).ne'
  have hcos := (hc 0).div hax hr.ne'
  have hrim : ContDiffAt ℝ ∞ (fun x : ℝ × V => rim (x.2 0 / axisDist x.2)) x :=
    contDiff_rim.contDiffAt.comp x hcos
  have hw : ContDiffAt ℝ ∞ (fun x : ℝ × V => width x.1 (x.2 0 / axisDist x.2)) x :=
    (contDiffAt_const.sub hl).add ((hl.mul (hrim.sub contDiffAt_const)).div_const 2)
  have hrad : ContDiffAt ℝ ∞ (fun x : ℝ × V => radius x.1 x.2) x :=
    ((contDiffAt_const.mul (contDiffAt_const.sub hl)).add
      (hl.mul (contDiffAt_const.add ((hrim.sub contDiffAt_const).div_const 2)))).add (hw.mul hu)
  refine contDiffAt_euclidean.2 fun i => ?_
  fin_cases i
  · exact (contDiffAt_const.mul hl).add (hrad.mul hcos)
  · exact hrad.mul ((hc 1).div hax hr.ne')
  · exact (hl.div_const 2).add (((contDiffAt_const.sub hl).add (hl.div_const 2)).mul hv)

/-- The inverse is smooth at deformed points. -/
lemma contDiffAt_undeform {q : V} (h0 : 0 ≤ l) (h1 : l ≤ 1) (hq : 0 < movedAxisDist l q)
    (ha : sectionFst l q ^ 2 < 1) (hb : sectionSnd l q ^ 2 < 1) :
    ContDiffAt ℝ ∞ (undeform l) q := by
  have hab : 0 < 1 - l ^ 2 * sectionFst l q ^ 2 * sectionSnd l q ^ 2 := by
    have : l ^ 2 ≤ 1 := pow_le_one₀ h0 h1
    nlinarith [mul_lt_one_of_nonneg_of_lt_one_left (sq_nonneg _) ha hb.le,
      mul_le_of_le_one_left (mul_nonneg (sq_nonneg (sectionFst l q))
        (sq_nonneg (sectionSnd l q))) this]
  have hA : 0 < 1 - l * sectionSnd l q ^ 2 := by
    nlinarith [mul_le_of_le_one_left (sq_nonneg (sectionSnd l q)) h1]
  have hB : 0 < 1 - l * sectionFst l q ^ 2 := by
    nlinarith [mul_le_of_le_one_left (sq_nonneg (sectionFst l q)) h1]
  have hc (i : Fin 3) : ContDiffAt ℝ ∞ (fun q : V => q i) q := (contDiff_coord i).contDiffAt
  have hm : ContDiffAt ℝ ∞ (movedAxisDist l) q :=
    ((((hc 0).sub contDiffAt_const).pow 2).add ((hc 1).pow 2)).sqrt fun h => by
      simp [movedAxisDist, h] at hq
  have hcos := ((hc 0).sub (contDiffAt_const (c := 3 * l))).div hm hq.ne'
  have hrim : ContDiffAt ℝ ∞ (fun q : V => rim ((q 0 - 3 * l) / movedAxisDist l q)) q :=
    contDiff_rim.contDiffAt.comp q hcos
  have hw : width l ((q 0 - 3 * l) / movedAxisDist l q) ≠ 0 := (width_pos h0 h1 (by
    rw [div_pow, div_le_one (by positivity), movedAxisDist, Real.sq_sqrt (by positivity)]
    nlinarith)).ne'
  have hfst : ContDiffAt ℝ ∞ (sectionFst l) q :=
    ((hm.sub contDiffAt_const).sub (contDiffAt_const.mul
      (contDiffAt_const.add ((hrim.sub contDiffAt_const).div_const 2)))).div
      (contDiffAt_const.add ((contDiffAt_const.mul (hrim.sub contDiffAt_const)).div_const 2)) hw
  have hsnd : ContDiffAt ℝ ∞ (sectionSnd l) q :=
    ((hc 2).sub contDiffAt_const).div_const _
  have hd : ContDiffAt ℝ ∞
      (fun q => 1 - l ^ 2 * sectionFst l q ^ 2 * sectionSnd l q ^ 2) q :=
    contDiffAt_const.sub ((contDiffAt_const.mul (hfst.pow 2)).mul (hsnd.pow 2))
  have hs : ContDiffAt ℝ ∞ (fun q => √((1 - l * sectionSnd l q ^ 2) /
      (1 - l ^ 2 * sectionFst l q ^ 2 * sectionSnd l q ^ 2))) q :=
    ((contDiffAt_const.sub (contDiffAt_const.mul (hsnd.pow 2))).div hd hab.ne').sqrt
      (div_pos hA hab).ne'
  have ht : ContDiffAt ℝ ∞ (fun q => √((1 - l * sectionFst l q ^ 2) /
      (1 - l ^ 2 * sectionFst l q ^ 2 * sectionSnd l q ^ 2))) q :=
    ((contDiffAt_const.sub (contDiffAt_const.mul (hfst.pow 2))).div hd hab.ne').sqrt
      (div_pos hB hab).ne'
  refine contDiffAt_euclidean.2 fun i => ?_
  fin_cases i
  · exact (contDiffAt_const.add (hfst.mul hs)).mul hcos
  · exact (contDiffAt_const.add (hfst.mul hs)).mul ((hc 1).div hm hq.ne')
  · exact hsnd.mul ht

/-- The section coordinates of a deformed point are the squeezed ones, so its inverse is smooth
there. -/
lemma contDiffAt_undeform_deform (h0 : 0 ≤ l) (h1 : l ≤ 1) (hp : coreDist p < 1) :
    ContDiffAt ℝ ∞ (undeform l) (deform l p) := by
  obtain ⟨-, -, hu, hv⟩ := squeeze_facts h1 hp
  have hw := width_pos h0 h1 (sq_cos_le hp)
  have hR := radius_pos h0 h1 hp
  have hm : (1 - l) + l / 2 ≠ 0 := by linarith
  refine contDiffAt_undeform h0 h1 (by rwa [movedAxisDist_deform h0 h1 hp]) ?_ ?_
  · have e : sectionFst l (deform l p) = squeezeFst l p := by
      rw [sectionFst, movedAxisDist_deform h0 h1 hp,
        show (deform l p 0 - 3 * l) / radius l p = p 0 / axisDist p by
          simp [deform]; field_simp, div_eq_iff hw.ne']
      unfold radius
      ring
    rwa [e]
  · simpa [sectionSnd, deform, hm] using hv

lemma mem_standardHandlebodyUnion_one {q : V} :
    q ∈ standardHandlebodyUnion [1] ↔
      q 0 ^ 2 + q 1 ^ 2 < 25 ∧ 1 < (q 0 - 3) ^ 2 + q 1 ^ 2 ∧ 0 < q 2 ∧ q 2 < 1 := by
  have e : ∀ a : ℝ, ‖(⟨q 0 - a, q 1⟩ : ℂ)‖ ^ 2 = (q 0 - a) ^ 2 + q 1 ^ 2 := fun a => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have h3 : (⟨q 0, q 1⟩ : ℂ) - 3 = ⟨q 0 - 3, q 1⟩ := by apply Complex.ext <;> simp
  have h0 : (⟨q 0, q 1⟩ : ℂ) = ⟨q 0 - 0, q 1⟩ := by rw [sub_zero]
  have hint : interior (standardHandlebody 1) =
      (ball (0 : ℂ) (3 * (1 : ℕ) + 2) \ ⋃ i : Fin 1, closedBall (3 * ((i : ℂ) + 1)) 1) ×ˢ
        Ioo (0 : ℝ) 1 := by
    rw [standardHandlebody, interior_prod_eq, interior_Icc, discWithHoles, sdiff_eq,
      interior_inter, interior_closedBall (0 : ℂ) (by positivity : (3 * (1 : ℕ) + 2 : ℝ) ≠ 0),
      interior_compl, closure_iUnion_of_finite, sdiff_eq]
    simp [closure_ball]
  have h : q ∈ standardHandlebodyUnion [1] ↔ ‖(⟨q 0, q 1⟩ : ℂ)‖ < 5 ∧
      1 < ‖(⟨q 0, q 1⟩ : ℂ) - 3‖ ∧ 0 < q 2 ∧ q 2 < 1 := by
    simp [standardHandlebodyUnion, standardHandlebodyInterior, hint,
      spaceToPlaneTimesLine, dist_eq_norm, and_assoc]
    norm_num
  rw [h, h3, h0, ← abs_of_pos (show (0 : ℝ) < 5 by norm_num), ← abs_norm, ← sq_lt_sq, e]
  rw [← sub_zero (q 0)] at *
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by nlinarith [e 3, norm_nonneg (⟨q 0 - 0 - 3, q 1⟩ : ℂ)], h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by nlinarith [e 3, norm_nonneg (⟨q 0 - 0 - 3, q 1⟩ : ℂ)], h3⟩

/-- At time one the solid torus lands in the standard handlebody. -/
lemma deform_mem (hp : coreDist p < 1) : deform 1 p ∈ standardHandlebodyUnion [1] := by
  obtain ⟨-, -, hu, hv⟩ := squeeze_facts le_rfl hp
  have hc := one_lt_rim (sq_cos_le hp)
  have hr := axisDist_pos hp
  have hR := radius_pos zero_le_one le_rfl hp
  obtain ⟨hu0, hu1⟩ := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 hu)
  obtain ⟨hv0, hv1⟩ := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 hv)
  have hlo : 1 < radius 1 p := by unfold radius width; nlinarith
  have hhi : radius 1 p < rim (p 0 / axisDist p) := by unfold radius width; nlinarith
  have hsq : radius 1 p ^ 2 =
      (radius 1 p * (p 0 / axisDist p)) ^ 2 + (radius 1 p * (p 1 / axisDist p)) ^ 2 := by
    field_simp
    linear_combination sq_axisDist p
  refine mem_standardHandlebodyUnion_one.2 ⟨?_, ?_, ?_, ?_⟩
  · simp [deform]
    have := (lt_rim_iff (x := radius 1 p * (p 0 / axisDist p))
      (y := radius 1 p * (p 1 / axisDist p)) hR hsq).2 (by
        rwa [mul_div_cancel_left₀ _ hR.ne'])
    linarith
  · simp [deform]
    nlinarith
  all_goals
    simp [deform]
    linarith

/-- At time one the inverse maps the standard handlebody back to the solid torus. -/
lemma undeform_spec {q : V} (hq : q ∈ standardHandlebodyUnion [1]) :
    coreDist (undeform 1 q) < 1 ∧ deform 1 (undeform 1 q) = q ∧
      ContDiffAt ℝ ∞ (undeform 1) q := by
  obtain ⟨hout, hin, hz0, hz1⟩ := mem_standardHandlebodyUnion_one.1 hq
  set m := movedAxisDist 1 q with hm
  have hm2 : m ^ 2 = (q 0 - 3) ^ 2 + q 1 ^ 2 := by
    rw [hm, movedAxisDist, Real.sq_sqrt (by positivity), mul_one]
  have hm0 : 1 < m := by nlinarith [Real.sqrt_nonneg ((q 0 - 3 * 1) ^ 2 + q 1 ^ 2),
    show m = √((q 0 - 3 * 1) ^ 2 + q 1 ^ 2) from rfl]
  set c := (q 0 - 3) / m with hc
  have hhi : m < rim c := (lt_rim_iff (by linarith) hm2).1 (by linarith)
  have hc1 : c ^ 2 ≤ 1 := by
    rw [hc, div_pow, div_le_one (by positivity), hm2]; nlinarith
  have hrim := one_lt_rim hc1
  set a := sectionFst 1 q with ha
  set b := sectionSnd 1 q with hb
  have ea : a = (m - (1 + (rim c - 1) / 2)) / ((rim c - 1) / 2) := by
    rw [ha, sectionFst, ← hm, mul_one, ← hc, width]; ring_nf
  have eb : b = 2 * q 2 - 1 := by rw [hb, sectionSnd]; ring
  have ha1 : a ^ 2 < 1 := by
    rw [sq_lt_one_iff_abs_lt_one, abs_lt, ea]
    constructor
    · rw [lt_div_iff₀ (by linarith)]; linarith
    · rw [div_lt_one (by linarith)]; linarith
  have hb1 : b ^ 2 < 1 := by
    rw [sq_lt_one_iff_abs_lt_one, abs_lt, eb]; constructor <;> linarith
  refine ⟨?_, ?_, contDiffAt_undeform zero_le_one le_rfl (by linarith) ha1 hb1⟩
  all_goals set d := 1 - a ^ 2 * b ^ 2 with hd
  all_goals
    have hd0 : 0 < d := by nlinarith [mul_lt_one_of_nonneg_of_lt_one_left (sq_nonneg a) ha1 hb1.le]
  all_goals have hs := Real.sq_sqrt (div_pos (sub_pos.2 hb1) hd0).le
  all_goals have ht := Real.sq_sqrt (div_pos (sub_pos.2 ha1) hd0).le
  all_goals set S := a * √((1 - b ^ 2) / d) with hS
  all_goals set T := b * √((1 - a ^ 2) / d) with hT
  all_goals
    have hcore : S ^ 2 + T ^ 2 < 1 := by
      rw [hS, hT, mul_pow, mul_pow, hs, ht, ← mul_div_assoc, ← mul_div_assoc, ← add_div,
        div_lt_one hd0, hd]
      nlinarith [mul_pos (sub_pos.2 ha1) (sub_pos.2 hb1)]
  all_goals
    have hun : undeform 1 q = !₂[(2 + S) * c, (2 + S) * (q 1 / m), T] := by
      ext i
      fin_cases i <;>
        simp [undeform, ← ha, ← hb, ← hm, hS, hT, hc, hd, mul_one]
  all_goals
    have hS2 : 0 < 2 + S := by nlinarith [sq_nonneg T]
  all_goals
    have hax : axisDist (undeform 1 q) = 2 + S := by
      rw [hun, axisDist, Real.sqrt_eq_iff_eq_sq (by positivity) hS2.le]
      simp [hc]
      field_simp
      linear_combination -hm2
  · rw [coreDist, Real.sqrt_lt' one_pos, hax, hun]
    simp
    linarith
  · have h0 : undeform 1 q 0 / axisDist (undeform 1 q) = c := by
      rw [hax, hun]; simp [hS2.ne']
    have h1 : undeform 1 q 1 / axisDist (undeform 1 q) = q 1 / m := by
      rw [hax, hun]; simp [hS2.ne']
    have hA : (1 - 1 * undeform 1 q 2 ^ 2) = (1 - b ^ 2) / d := by
      rw [hun]; simp only [Matrix.cons_val]
      rw [hT, mul_pow, ht]; field_simp; rw [hd]; ring
    have hB : (1 - 1 * (axisDist (undeform 1 q) - 2) ^ 2) = (1 - a ^ 2) / d := by
      rw [hax, add_sub_cancel_left, hS, mul_pow, hs]; field_simp; rw [hd]; ring
    have hu : squeezeFst 1 (undeform 1 q) = a := by
      rw [squeezeFst, hA, hax, add_sub_cancel_left, hS,
        mul_div_cancel_right₀ _ (Real.sqrt_pos.2 (div_pos (sub_pos.2 hb1) hd0)).ne']
    have hv : squeezeSnd 1 (undeform 1 q) = b := by
      rw [squeezeSnd, hB, hun]
      simp only [Matrix.cons_val]
      rw [hT, mul_div_cancel_right₀ _ (Real.sqrt_pos.2 (div_pos (sub_pos.2 ha1) hd0)).ne']
    have hrad : radius 1 (undeform 1 q) = m := by
      have hne : rim c - 1 ≠ 0 := by linarith
      rw [radius, h0, hu, width, ea]; field_simp; ring
    ext i
    fin_cases i <;> simp [deform, hrad, h0, h1, hv, eb, hc] <;> field_simp <;> ring

/-! ### The collar -/

/-- The time of the family: zero before `0` and one after `1`, smoothly. -/
def time (s : ℝ) : ℝ := Real.smoothTransition s

lemma time_mem (s : ℝ) : 0 ≤ time s ∧ time s ≤ 1 :=
  ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩

/-- The standard torus in space lies in the solid torus. -/
lemma coreDist_spaceEmbedding (x : Torus × openUnitInterval) :
    coreDist (Skein.Torus.spaceEmbedding x) = x.2 :=
  SolidTorusCollar.coreDist_point x.2.2.1.le (by linarith [x.2.2.2]) x.1.2 x.1.1

lemma coreDist_spaceEmbedding_lt (x : Torus × openUnitInterval) :
    coreDist (Skein.Torus.spaceEmbedding x) < 1 := by
  rw [coreDist_spaceEmbedding]; exact x.2.2.2

/-- The family of embeddings of the thickened torus, from the standard one to the collar. -/
def family (s : ℝ) (x : Torus × openUnitInterval) : V :=
  deform (time s) (Skein.Torus.spaceEmbedding x)

lemma contMDiff_family : ContMDiff (𝓘(ℝ).prod (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ))) (𝓡 3) ∞
    fun x : ℝ × (Torus × openUnitInterval) => family x.1 x.2 := fun x => by
  have h := (contDiffAt_deform (x := (time x.1, Skein.Torus.spaceEmbedding x.2))
    (time_mem _).2 (coreDist_spaceEmbedding_lt _)).contMDiffAt
  exact ContMDiffAt.comp (g := fun y : ℝ × V => deform y.1 y.2) x h
    (((Real.smoothTransition.contDiff (n := ⊤)).contMDiff.comp contMDiff_fst).prodMk_space
      (Skein.Torus.contMDiff_spaceEmbedding.comp contMDiff_snd)).contMDiffAt

lemma injective_family (s : ℝ) : Function.Injective (family s) := fun x y h =>
  Skein.Torus.spaceEmbedding_injective <| by
    have h' := congrArg (undeform (time s)) h
    rwa [family, family, undeform_deform (time_mem s).1 (time_mem s).2
        (coreDist_spaceEmbedding_lt x), undeform_deform (time_mem s).1 (time_mem s).2
        (coreDist_spaceEmbedding_lt y)] at h'

lemma contMDiff_family_at (s : ℝ) :
    ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡 3) ∞ (family s) :=
  contMDiff_family.comp (contMDiff_const.prodMk contMDiff_id)

lemma injective_mfderiv_family (s : ℝ) (x : Torus × openUnitInterval) :
    Function.Injective (mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡 3) (family s) x) := by
  have hU : MDifferentiableAt (𝓡 3) (𝓡 3) (undeform (time s)) (family s x) :=
    (contDiffAt_undeform_deform (time_mem s).1 (time_mem s).2
      (coreDist_spaceEmbedding_lt x)).contMDiffAt.mdifferentiableAt (by simp)
  have e := mfderiv_comp x hU ((contMDiff_family_at s).mdifferentiableAt (by simp))
  rw [show undeform (time s) ∘ family s = Skein.Torus.spaceEmbedding from funext fun y =>
    undeform_deform (time_mem s).1 (time_mem s).2 (coreDist_spaceEmbedding_lt y)] at e
  intro v w hvw
  refine Skein.Torus.isOrientationPreserving_spaceEmbedding.injective_mfderiv x ?_
  rw [e]
  exact congrArg (mfderiv (𝓡 3) (𝓡 3) (undeform (time s)) (family s x)) hvw

lemma family_of_nonpos {s : ℝ} (hs : s ≤ 0) : family s = Skein.Torus.spaceEmbedding :=
  funext fun x => by
    rw [family, time, Real.smoothTransition.zero_of_nonpos hs,
      deform_zero (coreDist_spaceEmbedding_lt x)]

/-- The family keeps the orientation. -/
lemma isOrientationPreserving_family :
    IsOrientationPreserving (Skein.thickeningOrientation Skein.Torus.orientation)
      (standardOrientation 3) (family 1) := fun x => by
  refine preservesOrientation_family (f := fun z : ℝ × _ => family z.1 z.2)
    (fun s => (contMDiff_family (s, x)).of_le (by simp)) (fun s => ⟨injective_mfderiv_family s x,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [Module.finrank_prod])
        (f := (differential (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡 3) (family s) x).toLinearMap)).1
        (injective_mfderiv_family s x)⟩) _ _ ?_
  show PreservesOrientation (differential _ (𝓡 3) (family 0) x).toLinearMap _ _
  rw [family_of_nonpos le_rfl]
  exact Skein.Torus.isOrientationPreserving_spaceEmbedding x

lemma family_one : family 1 = fun x => deform 1 (Skein.Torus.spaceEmbedding x) :=
  funext fun x => by rw [family, time, Real.smoothTransition.one]

/-- The collar of the standard handlebody of genus one. -/
def collar (q : FlatTorus.orientedTorus.carrier × openUnitInterval) :
    standardHandlebodyUnion [1] :=
  ⟨family 1 (FlatTorus.torusDiffeomorph q.1, q.2), by
    rw [family_one]; exact deform_mem (coreDist_spaceEmbedding_lt _)⟩

lemma contMDiff_collar : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ collar :=
  (ContMDiff.subtypeVal_comp_iff _ _).1
    ((contMDiff_family_at 1).comp (Skein.contMDiff_thicken FlatTorus.torusDiffeomorph.contMDiff))

lemma injective_collar : Function.Injective collar := fun _ _ h =>
  (FlatTorus.torusDiffeomorph.injective.prodMap Function.injective_id)
    (injective_family 1 (congrArg Subtype.val h))

lemma isOrientationPreserving_collar :
    IsOrientationPreserving (Skein.thickeningOrientation FlatTorus.orientedTorus.orientation)
      (standardHandlebodyOrientation [1]) collar := fun q => by
  refine PreservesOrientationAt.of_comp_left (g := Subtype.val)
    (isOrientationPreserving_standardHandlebodyOrientation [1] (collar q)) ?_
    (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
    (contMDiff_collar.mdifferentiableAt (by simp))
  exact (isOrientationPreserving_family.comp
    (Skein.isOrientationPreserving_thicken FlatTorus.torusDiffeomorph.contMDiff
      (ManifoldOrientation.isOrientationPreserving_comap Skein.Torus.orientation
        FlatTorus.torusDiffeomorph (FlatTorus.torusDiffeomorph.contMDiff.of_le (by simp))
        FlatTorus.bijective_differential_torusDiffeomorph))
    ((contMDiff_family_at 1).mdifferentiable (by simp))
    ((Skein.contMDiff_thicken FlatTorus.torusDiffeomorph.contMDiff).mdifferentiable (by simp))) q

lemma bijective_mfderiv_collar (q : FlatTorus.orientedTorus.carrier × openUnitInterval) :
    Function.Bijective (mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) collar q) :=
  (isOrientationPreserving_collar q).bijective

lemma mem_image_collar {x : standardHandlebodyUnion [1]} {t : openUnitInterval} :
    x ∈ collar '' (univ ×ˢ Ioi t) ↔ (t : ℝ) < coreDist (undeform 1 x.1) := by
  obtain ⟨hc, he, -⟩ := undeform_spec x.2
  constructor
  · rintro ⟨q, ⟨-, hq⟩, rfl⟩
    rw [show (collar q).1 = deform 1 (Skein.Torus.spaceEmbedding
        (FlatTorus.torusDiffeomorph q.1, q.2)) from congrFun family_one _,
      undeform_deform zero_le_one le_rfl (coreDist_spaceEmbedding_lt _), coreDist_spaceEmbedding]
    exact hq
  intro h
  obtain ⟨q, ⟨-, hq⟩, hq'⟩ :=
    (SolidTorusCollar.mem_image_collar (x := ⟨undeform 1 x.1, hc⟩)).2 h
  refine ⟨(FlatTorus.torusDiffeomorph.symm (q.1.2, q.1.1), q.2), ⟨mem_univ _, hq⟩, Subtype.ext ?_⟩
  show family 1 (FlatTorus.torusDiffeomorph _, q.2) = x.1
  rw [FlatTorus.torusDiffeomorph.apply_symm_apply, family_one]
  exact (congrArg (deform 1) (congrArg Subtype.val hq')).trans he

/-- The deformed tori about the core are a collar of the standard handlebody of genus one. -/
theorem isBoundaryCollar_collar :
    IsBoundaryCollar (Skein.thickeningOrientation FlatTorus.orientedTorus.orientation)
      (standardHandlebodyOrientation [1]) collar where
  contMDiff := contMDiff_collar
  bijective_mfderiv := bijective_mfderiv_collar
  isOpenEmbedding := by
    refine Topology.IsOpenEmbedding.of_comp collar (standardHandlebodyUnion [1]).isOpenEmbedding'
      (isOpenEmbedding_of_bijective_mfderiv (contMDiff_subtype_val.comp contMDiff_collar)
        (Subtype.val_injective.comp injective_collar) fun x => ?_)
    rw [mfderiv_comp x (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
      (contMDiff_collar.mdifferentiableAt (by simp))]
    exact (ManifoldOrientation.bijective_differential_val (I := 𝓡 3) _ (collar x)).comp
      (bijective_mfderiv_collar x)
  isOrientationPreserving := isOrientationPreserving_collar
  isCompact_compl t := by
    have e : (collar '' (univ ×ˢ Ioi t))ᶜ =
        Subtype.val ⁻¹' (deform 1 '' {p | coreDist p ≤ t}) := by
      ext x
      obtain ⟨hc, he, -⟩ := undeform_spec x.2
      rw [mem_compl_iff, mem_image_collar, not_lt, mem_preimage]
      refine ⟨fun h => ⟨_, h, he⟩, fun ⟨p, hp, hpx⟩ => ?_⟩
      rw [← hpx, undeform_deform zero_le_one le_rfl ((show coreDist p ≤ t from hp).trans_lt t.2.2)]
      exact hp
    rw [e, Subtype.isCompact_iff]
    erw [Subtype.image_preimage_coe, inter_eq_right.2]
    · have hK : IsCompact {p : V | coreDist p ≤ t} := by
        have h := SolidTorusCollar.isCompact_compl_upper t
        rw [Subtype.isCompact_iff] at h
        convert h using 1
        ext p
        refine ⟨fun (hp : coreDist p ≤ t) => ⟨⟨p, hp.trans_lt t.2.2⟩, ?_, rfl⟩, ?_⟩
        · rw [mem_compl_iff, SolidTorusCollar.mem_image_collar, not_lt]; exact hp
        · rintro ⟨y, hy, rfl⟩
          rw [mem_compl_iff, SolidTorusCollar.mem_image_collar, not_lt] at hy
          exact hy
      refine hK.image_of_continuousOn fun p hp => ?_
      exact ((contDiffAt_deform (x := (1, p)) le_rfl
        ((show coreDist p ≤ t from hp).trans_lt t.2.2)).continuousAt.comp
          (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
    · rintro _ ⟨p, hp, rfl⟩
      exact deform_mem ((show coreDist p ≤ t from hp).trans_lt t.2.2)
  exists_disjoint K hK := by
    have hcont : Continuous fun x : standardHandlebodyUnion [1] =>
        (⟨undeform 1 x.1, (undeform_spec x.2).1⟩ : solidTorus) :=
      Continuous.subtype_mk (continuous_iff_continuousAt.2 fun x =>
        (undeform_spec x.2).2.2.continuousAt.comp continuous_subtype_val.continuousAt) _
    obtain ⟨t, ht⟩ := SolidTorusCollar.exists_disjoint_upper _ (hK.image hcont)
    refine ⟨t, Set.disjoint_left.2 fun x hx hx' => Set.disjoint_left.1 ht ⟨x, hx, rfl⟩ ?_⟩
    exact SolidTorusCollar.mem_image_collar.2 (mem_image_collar.1 hx')

/-- A family of embeddings joins the collar, read on the standard torus, to the standard
embedding of the thickened torus in space. -/
theorem exists_family :
    ∃ g : ℝ → Torus × openUnitInterval → V,
      ContMDiff (𝓘(ℝ).prod (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ))) (𝓡 3) ∞
          (fun x : ℝ × _ => g x.1 x.2) ∧
        (∀ s, Function.Injective (g s)) ∧
        (∀ s x, Function.Injective (mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡 3) (g s) x)) ∧
        g 0 = Subtype.val ∘ collar ∘ Prod.map FlatTorus.torusDiffeomorph.symm id ∧
        g 1 = Skein.Torus.spaceEmbedding := by
  refine ⟨fun s => family (1 - s), contMDiff_family.comp
    ((((contDiff_const (c := (1 : ℝ))).sub contDiff_id).contMDiff.comp contMDiff_fst).prodMk
      contMDiff_snd),
    fun s => injective_family _, fun s => injective_mfderiv_family _, ?_, ?_⟩
  · funext x
    simp only [sub_zero, Function.comp_apply, collar, Prod.map_fst, Prod.map_snd, id_eq,
      FlatTorus.torusDiffeomorph.apply_symm_apply, Prod.mk.eta]
  · simp [family_of_nonpos le_rfl]

end Canon.GenusOneCollar

end
