import Canon.Other.Proofs.Lemmas.Manifold.Slab.GermPlacement
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.CapColumn
import Canon.Other.Proofs.Lemmas.Skein.Torus.Squash

/-!
# Columns of all of space in the collar

Space squeezed sideways round the unit square, with its heights moved by a profile of values below
seven halves, is carried by a thin column between the radii two and three. Its vertical lines in
the middle plane are radial, so a radial row is seen there as a straight row.

## Main definitions

* `Canon.profileColumn`, `Canon.profileDepth`

## Main results

* `Canon.norm_profileColumn_mem`, `Canon.preservesOrientationAt_profileColumn`
* `Canon.Skein.IsRadialRow.isStraightRow_profileColumn`
-/

noncomputable section

open Set Function Real
open scoped Manifold ContDiff

namespace Canon

open Skein (columnBox)
open Skein.Torus (squash squash_abs_lt squash_eq_self contDiff_squash deriv_squash_pos
  squash_injective)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The column of width `c` on all of space: squeezed sideways round the square, with the heights
moved by the profile `f`. -/
def profileColumn (c : ℝ) (f : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  capColumn c !₂[squash (z 0), f (z 1), squash (z 2)]

/-- The width of the box at a height of the profile. -/
def profileDepth (f : ℝ → ℝ) (y : ℝ) : ℝ := 26 / 25 - f y / 50

variable {f : ℝ → ℝ}

lemma profileDepth_mem (hb : ∀ y, |f y| < 7 / 2) (y : ℝ) :
    profileDepth f y ∈ Ioo (97 / 100 : ℝ) (111 / 100) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 (hb y)
  constructor <;> simp only [profileDepth] <;> linarith

lemma profileColumn_apply (c : ℝ) (hb : ∀ y, |f y| < 7 / 2) (z : EuclideanSpace ℝ (Fin 3)) :
    profileColumn c f z = (11 / 5 : ℝ) •
      !₂[c * squash (z 0) * profileDepth f (z 1), -profileDepth f (z 1), c * squash (z 2)] := by
  have h := (abs_lt.1 (hb (z 1))).2
  rw [profileColumn, capColumn_apply c (by simp; linarith)]
  ext i
  fin_cases i <;> simp [profileDepth]

/-- The vertical lines in the middle plane of the column are radial. -/
lemma profileColumn_line (c : ℝ) (hb : ∀ y, |f y| < 7 / 2) {x : ℝ} (hx : |x| ≤ 1) (y : ℝ) :
    profileColumn c f !₂[x, y, 0] = (11 / 5 * profileDepth f y) • !₂[c * x, -1, 0] := by
  rw [profileColumn_apply c hb]
  ext i
  fin_cases i <;> simp [squash_eq_self hx, squash_eq_self (show |(0 : ℝ)| ≤ 1 by simp)]
  ring

lemma contDiff_profileColumn (c : ℝ) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (profileColumn c f) := by
  refine (contDiff_capColumn c).comp (contDiff_euclidean.2 fun i => ?_)
  fin_cases i <;> simp
  exacts [contDiff_squash.comp (contDiff_piLp_apply (p := 2) (i := (0 : Fin 3))),
    hf.comp (contDiff_piLp_apply (p := 2) (i := (1 : Fin 3))),
    contDiff_squash.comp (contDiff_piLp_apply (p := 2) (i := (2 : Fin 3)))]

lemma profileColumn_injective {c : ℝ} (hc : c ≠ 0) (hf : Injective f) :
    Injective (profileColumn c f) := fun v w h => by
  have h' := capColumn_injective hc h
  refine PiLp.ext fun i => ?_
  have := congrArg (fun p : E3 => p i) h'
  fin_cases i <;> simp at this ⊢
  exacts [squash_injective this, hf this, squash_injective this]

/-- The column lies between the radii two and three. -/
theorem norm_profileColumn_mem (hb : ∀ y, |f y| < 7 / 2) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) (1 / 15))
    (z : EuclideanSpace ℝ (Fin 3)) : ‖profileColumn c f z‖ ∈ Ioo (2 : ℝ) 3 := by
  obtain ⟨hw, hw'⟩ := profileDepth_mem hb (z 1)
  rw [profileColumn_apply c hb]
  set w := profileDepth f (z 1)
  have hn : ‖(11 / 5 : ℝ) • (!₂[c * squash (z 0) * w, -w, c * squash (z 2)] : E3)‖ ^ 2 =
      121 / 25 * ((c * squash (z 0) * w) ^ 2 + w ^ 2 + (c * squash (z 2)) ^ 2) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three, mul_pow, sq_abs]
    ring
  have hb' : ∀ s, (c * squash s) ^ 2 ≤ (1 / 5) ^ 2 := fun s => by
    have := abs_lt.1 (squash_abs_lt s)
    refine sq_le_sq' ?_ ?_ <;> nlinarith [hc.1, hc.2]
  have hxw : (c * squash (z 0) * w) ^ 2 ≤ (1 / 5) ^ 2 * (111 / 100) ^ 2 := by
    rw [mul_pow _ w 2]
    exact mul_le_mul (hb' _) (pow_le_pow_left₀ (by linarith) hw'.le 2) (sq_nonneg _) (sq_nonneg _)
  constructor <;> nlinarith [norm_nonneg ((11 / 5 : ℝ) •
    (!₂[c * squash (z 0) * w, -w, c * squash (z 2)] : E3)), hb' (z 2),
    sq_nonneg (c * squash (z 0) * w), sq_nonneg (c * squash (z 2))]

/-- The differential of the column. -/
theorem fderiv_profileColumn (c : ℝ) (hf : ContDiff ℝ ∞ f) (hb : ∀ y, |f y| < 7 / 2)
    (z v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (profileColumn c f) z v =
      !₂[11 / 5 * (c * (deriv squash (z 0) * v 0) * profileDepth f (z 1) -
          c * squash (z 0) * (deriv f (z 1) * v 1 / 50)),
        11 / 5 * (deriv f (z 1) * v 1 / 50),
        11 / 5 * (c * (deriv squash (z 2) * v 2))] := by
  have hz : ∀ i : Fin 3, HasDerivAt (fun u : ℝ => z i + u * v i) (v i) 0 := fun i => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (z i)
  have hs : ∀ a : ℝ, HasDerivAt squash (deriv squash a) a := fun a =>
    (contDiff_squash.differentiable (by simp) a).hasDerivAt
  have g0 := ((hs (z 0)).comp_of_eq (0 : ℝ) (hz 0) (by simp)).const_mul c
  have g1 := ((hf.differentiable (by simp) (z 1)).hasDerivAt).comp_of_eq (0 : ℝ) (hz 1) (by simp)
  have g2 := ((hs (z 2)).comp_of_eq (0 : ℝ) (hz 2) (by simp)).const_mul c
  have gw : HasDerivAt (fun u : ℝ => profileDepth f (z 1 + u * v 1))
      (-(deriv f (z 1) * v 1 / 50)) 0 := (g1.div_const 50).const_sub _
  have h1 : HasDerivAt (fun u : ℝ => z + u • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have hl := HasFDerivAt.comp_hasDerivAt (l := profileColumn c f) (0 : ℝ)
    (by simpa using ((contDiff_profileColumn c hf).differentiable (by simp) z).hasFDerivAt) h1
  refine PiLp.ext fun i => ?_
  refine ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl).unique ?_
  fin_cases i <;> simp only [EuclideanSpace.proj, comp_def] <;> simp [profileColumn_apply c hb]
  exacts [((g0.mul gw).congr_deriv (by simp; ring)).const_mul _,
    ((gw.const_mul (11 / 5)).neg).congr_deriv (by ring), g2.const_mul _]

/-- A column with a rising profile preserves the orientation of space. -/
theorem preservesOrientationAt_profileColumn {c : ℝ} (hc : 0 < c) (hf : ContDiff ℝ ∞ f)
    (hf' : ∀ y, 0 < deriv f y) (hb : ∀ y, |f y| < 7 / 2) (z : EuclideanSpace ℝ (Fin 3)) :
    PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) (profileColumn c f)
      z := by
  refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
  rw [Skein.Closure.differential_eq_fderiv,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, fderiv_profileColumn c hf hb]
  have := deriv_squash_pos (z 0)
  have := hf' (z 1)
  have := deriv_squash_pos (z 2)
  have := (profileDepth_mem hb (z 1)).1
  have : 0 < profileDepth f (z 1) := by linarith
  apply_rules [mul_pos, div_pos] <;> norm_num

namespace Skein

open RibbonTangle (IsEnd)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- A picture that the column carries onto a radial row is a straight row. -/
theorem IsRadialRow.isStraightRow_profileColumn {P Q : SpacePicture κ Coupon}
    {t : List (TangleEnd κ)} {x x' : Fin t.length → ℝ} (h : IsRadialRow P t x) {c : ℝ}
    (hc : c ∈ Ioc (0 : ℝ) (1 / 15)) (hx : ∀ j, x j = c * x' j) (hx' : ∀ j, |x' j| < 1)
    (hdir : ∀ d ∈ Q.ribbons, d.direction.proj = d.framed.proj) {a b : ℝ}
    (hf : ContDiff ℝ ∞ f) (hf' : ∀ y, 0 < deriv f y)
    (hb : ∀ y, |f y| < 7 / 2) (hQ : (Q.restrict (columnBox a b)).map (profileColumn c f) =
      P.restrict (profileColumn c f '' columnBox a b)) :
    IsStraightRow Q t x' a b := by
  have hc' : c ∈ Icc (0 : ℝ) (1 / 15) := Ioc_subset_Icc_self hc
  refine ⟨fun i j hij => ?_, hx', ?_, fun j y hy => ?_, fun d hd hU => ?_⟩
  · have := h.strictMono hij
    rw [hx, hx] at this
    exact lt_of_mul_lt_mul_left this hc.1.le
  · refine eq_empty_of_forall_notMem fun e he => ?_
    have hm : (profileColumn c f ∘ e.1, e.2) ∈
        ((Q.restrict (columnBox a b)).map (profileColumn c f) : SpacePicture κ Coupon).coupons :=
      ⟨e, he, rfl⟩
    rw [hQ] at hm
    exact eq_empty_iff_forall_notMem.1 h.coupons _ hm.1
  · have hv : (!₂[x' j, y, 0] : EuclideanSpace ℝ (Fin 3)) ∈ columnBox a b :=
      ⟨by simpa using (hx' j).le, by simp, by simpa using hy⟩
    have he := profileColumn_line c hb (hx' j).le y
    rw [← hx j] at he
    obtain ⟨hn, hn'⟩ := norm_profileColumn_mem hb hc' !₂[x' j, y, 0]
    rw [he] at hn hn'
    obtain ⟨e, he', hee⟩ := h.covered j _ (mul_pos (show (0 : ℝ) < 11 / 5 by
      norm_num) ((show (0 : ℝ) < 97 / 100 by norm_num).trans (profileDepth_mem hb y).1))
      ⟨by linarith, by linarith⟩
    have hmem : e ∈ (P.restrict (profileColumn c f '' columnBox a b)).ribbons :=
      ⟨he', _, hv, he.trans hee.symm⟩
    rw [← hQ] at hmem
    obtain ⟨d, ⟨hd, -⟩, rfl⟩ := hmem
    exact ⟨d, hd, profileColumn_injective hc.1.ne' (strictMono_of_deriv_pos hf').injective
      (hee.trans he.symm)⟩
  · obtain ⟨⟨z, w⟩, ⟨z', u⟩, e⟩ := d
    obtain rfl : z' = z := hdir _ hd
    obtain ⟨u, rfl⟩ :
        ∃ u' : EuclideanSpace ℝ (Fin 3), (u' : TangentSpace (𝓡 3) z') = u := ⟨u, rfl⟩
    obtain ⟨w, rfl⟩ :
        ∃ w' : EuclideanSpace ℝ (Fin 3), (w' : TangentSpace (𝓡 3) z') = w := ⟨w, rfl⟩
    change z' ∈ _ at hU
    have hP : (tangentMap (𝓡 3) (𝓡 3) (profileColumn c f) ⟨z', w⟩,
        tangentMap (𝓡 3) (𝓡 3) (profileColumn c f) ⟨z', u⟩, e) ∈
        ((Q.restrict (columnBox a b)).map (profileColumn c f)).ribbons := ⟨_, ⟨hd, hU⟩, rfl⟩
    rw [hQ] at hP
    obtain ⟨-, j, s, k, hs, he, ⟨hl2, hlc⟩, ⟨hcolour, hsign⟩, hdirc⟩ := h.straight _ hP.1
    change profileColumn c f z' = s • !₂[x j, -1, 0] at he
    have e0 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) he
    have e1 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) he
    have e2 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) he
    simp [profileColumn_apply c hb, hc.1.ne'] at e0 e1 e2
    have hw0 : 0 < profileDepth f (z' 1) := lt_trans (by norm_num) (profileDepth_mem hb _).1
    have h0 : z' 0 = x' j := Torus.squash_injective (by
      rw [Torus.squash_eq_self (hx' j).le]
      have : c * profileDepth f (z' 1) * (Torus.squash (z' 0) - x' j) = 0 := by
        rw [hx j] at e0
        linear_combination 5 / 11 * e0 - (5 / 11 * c * x' j) * e1
      have h' := (mul_eq_zero.1 this).resolve_left (mul_pos hc.1 hw0).ne'
      linarith)
    have h2 : z' 2 = 0 := Torus.squash_injective
      (by rw [e2, Torus.squash_eq_self (show |(0 : ℝ)| ≤ 1 by simp)])
    have hd' : ∀ v : EuclideanSpace ℝ (Fin 3),
        (tangentMap (𝓡 3) (𝓡 3) (profileColumn c f) ⟨z', v⟩).2 =
          fderiv ℝ (profileColumn c f) z' v := fun v => by
      show mfderiv (𝓡 3) (𝓡 3) (profileColumn c f) z' v = _
      rw [mfderiv_eq_fderiv]
      rfl
    have hcu : ∀ i, coord i (tangentMap (𝓡 3) (𝓡 3) (profileColumn c f) ⟨z', u⟩) =
        fderiv ℝ (profileColumn c f) z' u i :=
      fun i => congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q i) (hd' u)
    have hcw : ∀ i, coord i (tangentMap (𝓡 3) (𝓡 3) (profileColumn c f) ⟨z', w⟩) =
        fderiv ℝ (profileColumn c f) z' w i :=
      fun i => congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q i) (hd' w)
    simp only [RibbonPoint.direction, RibbonPoint.framed] at hdirc hl2 hlc hsign
    rw [hd'] at hdirc
    have k0 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) hdirc
    have k1 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) hdirc
    have k2 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) hdirc
    simp only [hcu, hcw] at hl2 hlc hsign
    have d0 := (Torus.deriv_squash_pos (z' 0)).ne'
    have d1 := hf' (z' 1)
    have d2 := (Torus.deriv_squash_pos (z' 2)).ne'
    have hs0 : Torus.squash (z' 0) = x' j := by rw [h0, Torus.squash_eq_self (hx' j).le]
    simp [fderiv_profileColumn c hf hb, hc.1.ne', d2, hs0] at k0 k1 k2 hl2 hlc hsign
    have hu0 : u 0 = 0 := by
      rw [hx j] at k0
      have : c * profileDepth f (z' 1) * (deriv Torus.squash (z' 0) * u 0) = 0 := by
        linear_combination 5 / 11 * k0 + (5 / 11 * c * x' j) * k1
      exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left
        (mul_pos hc.1 hw0).ne')).resolve_left d0
    rw [hu0] at hlc
    refine ⟨j, h0, h2, ⟨hl2, ?_⟩, ⟨hcolour, ?_⟩, hu0, k2⟩
    · show 0 < u 0 * w 1 - u 1 * w 0
      rw [hu0]
      have hd0 := mul_pos (mul_pos (mul_pos hc.1 hw0) (Torus.deriv_squash_pos (z' 0))) d1
      have : c * profileDepth f (z' 1) * deriv Torus.squash (z' 0) * deriv f (z' 1) *
          (u 1 * w 0) < 0 := by linarith
      linarith [neg_of_mul_neg_right this hd0.le]
    · show bif (t.get j).2 then 0 < u 1 else u 1 < 0
      simp only [List.get_eq_getElem]
      cases hj : t[(j : ℕ)].2 <;> simp [hj] at hsign ⊢ <;> nlinarith

end Skein

end Canon

end
