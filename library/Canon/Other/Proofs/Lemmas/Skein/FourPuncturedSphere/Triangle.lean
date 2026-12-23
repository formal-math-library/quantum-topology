import Canon.Other.Proofs.Lemmas.Skein.FourPuncturedSphere.LoopIsotopies
import Canon.Other.Proofs.Lemmas.Skein.FourPuncturedSphere.SlopeOperators
import Canon.Other.Proofs.Lemmas.Skein.FourPuncturedSphere.TwistWordSlope
import Canon.Other.Proofs.Lemmas.Skein.QuantumCommutation.Relation

/-!
# The base triangle of the four-punctured sphere

The loops around two neighbouring punctures and the loop around the two outer ones form a
triangle: the pillowcase resolves their products. Each half twist takes it to a neighbouring
triangle, shearing the slopes.

## Main definitions

* `Canon.Skein.FourPuncturedSphere.baseTriangle`: the triangle.
* `Canon.Skein.FourPuncturedSphere.bandTwist`: the twists of the two bands.

## Main results

* `Canon.Skein.FourPuncturedSphere.isTriangle_baseTriangle`
* `Canon.Skein.FourPuncturedSphere.reaches_bandTwist`
* `Canon.Skein.FourPuncturedSphere.exists_reaches_bandWord`
-/

noncomputable section

open scoped Manifold ContDiff
open Real Set Function

namespace Canon.Skein.FourPuncturedSphere

open Canon.QuantumCommutation Canon.PlatModel SlopeTriangle

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The twists of the horizontal band, about `(0, -1)`, and of the vertical one, about `(1, 0)`. -/
def bandTwist (h : Bool) (k : ℤ) : SkeinAlgebra orientation R A →ₐ[R] SkeinAlgebra orientation R A
    :=
  twistHom R A (if h then 0 else 1) k

/-- The base triangle: the curves of slopes `0`, `∞` and `1`. -/
def baseTriangle : SlopeTriangle (SkeinAlgebra orientation R A) :=
  (⟨(pairLoop 0).skein orientation R A,
      outerLoop.skein orientation R A * (holeLoop 2).skein orientation R A +
        (holeLoop 0).skein orientation R A * (holeLoop 1).skein orientation R A, (1, 0, 0)⟩,
    ⟨(pairLoop 1).skein orientation R A,
      outerLoop.skein orientation R A * (holeLoop 0).skein orientation R A +
        (holeLoop 1).skein orientation R A * (holeLoop 2).skein orientation R A, (0, 0, 1)⟩,
    ⟨diagonalLoop.skein orientation R A,
      outerLoop.skein orientation R A * (holeLoop 1).skein orientation R A +
        (holeLoop 0).skein orientation R A * (holeLoop 2).skein orientation R A, (1, 1, 1)⟩)

variable {R A}

lemma skein_eq_of_range {γ δ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) markedPlane}
    (h : γ.range = δ.range) : γ.skein orientation R A = δ.skein orientation R A :=
  SkeinAlgebra.mk_eq_of_isIsotopic _ R A (SimpleClosedCurve.flatLift_isIsotopic_of_range_eq h)

/-- The products of the loops around two neighbouring punctures, with `W` the curve of slope
`-1`. -/
theorem pairLoop_mul_pairLoop :
    (pairLoop 0).skein orientation R A * (pairLoop 1).skein orientation R A =
      ((A : R) * A) • (baseTriangle R A).2.2.elem + ((↑A⁻¹ : R) * ↑A⁻¹) •
          twistHom R A 1 1 ((pairLoop 0).skein orientation R A) + (baseTriangle R A).2.2.const ∧
    (pairLoop 1).skein orientation R A * (pairLoop 0).skein orientation R A =
      ((A : R) * A) • twistHom R A 1 1 ((pairLoop 0).skein orientation R A) +
        ((↑A⁻¹ : R) * ↑A⁻¹) • (baseTriangle R A).2.2.elem + (baseTriangle R A).2.2.const := by
  have hfin : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  have hR : (0 : ℤ) * 0 - (-1) * 1 = 1 := by norm_num
  have hP := isPillowMap_pillowMap
  obtain ⟨t₁, t₂, t₃, t₄⟩ := hP.range_quarterTurn
  have c : ∀ {i j : ℤ} (hi : i = 1 ∨ i = -1) (hj : j = 1 ∨ j = -1),
      ((hP.comp_affine hR).cornerCurve hi hj).skein orientation R A =
        (hP.cornerCurve hj hi).skein orientation R A := fun hi hj =>
    skein_eq_of_range (hP.range_cornerCurve_turn hR hi hj)
  have hb := skein_cornerCurve_middle (R := R) (A := A)
  have hd := skein_cornerCurve_edge (R := R) (A := A)
  have hc := skein_cornerCurve_outer (R := R) (A := A) (i := 1) (.inl rfl) (k := 2) (l := 0)
    (by norm_num) (by norm_num)
  have ha := skein_cornerCurve_outer (R := R) (A := A) (i := -1) (.inr rfl) (k := 0) (l := 2)
    (by norm_num) (by norm_num)
  rw [twistHom_one_pairLoop_zero.2]
  simp only [baseTriangle]
  rw [← skein_risingCurve]
  constructor
  · have h : hP.axisCurve.skein orientation R A * hP.crossCurve.skein orientation R A = _ :=
      hP.axisCurve_mul_crossCurve_eq hfin R A
    rw [skein_axisCurve, skein_crossCurve] at h
    refine h.trans (congrArg _ ?_)
    show (hP.cornerCurve (i := 1) (j := -1) _ _).skein orientation R A *
      (hP.cornerCurve (i := -1) (j := 1) _ _).skein orientation R A +
      (hP.cornerCurve (i := 1) (j := 1) _ _).skein orientation R A *
        (hP.cornerCurve (i := -1) (j := -1) _ _).skein orientation R A = _
    rw [hb, hd, hc, ha, (commute_holeLoop R A 1 (outerLoop.skein orientation R A)).eq,
      (commute_holeLoop R A 2 ((holeLoop 0).skein orientation R A)).eq]
  · have h : (hP.comp_affine hR).axisCurve.skein orientation R A *
        (hP.comp_affine hR).crossCurve.skein orientation R A = _ :=
      (hP.comp_affine hR).axisCurve_mul_crossCurve_eq hfin R A
    rw [skein_eq_of_range t₁, skein_eq_of_range t₂, skein_axisCurve, skein_crossCurve] at h
    refine h.trans (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_)
    · exact congrArg (_ • ·) (skein_eq_of_range t₃)
    · exact congrArg (_ • ·) (skein_eq_of_range t₄)
    show ((hP.comp_affine hR).cornerCurve (i := 1) (j := -1) _ _).skein orientation R A *
      ((hP.comp_affine hR).cornerCurve (i := -1) (j := 1) _ _).skein orientation R A +
      ((hP.comp_affine hR).cornerCurve (i := 1) (j := 1) _ _).skein orientation R A *
        ((hP.comp_affine hR).cornerCurve (i := -1) (j := -1) _ _).skein orientation R A = _
    rw [c, c, c, c, hd, hb, hc, ha,
      (commute_holeLoop R A 2 ((holeLoop 0).skein orientation R A)).eq]

/-- The half twists permute the constants. -/
lemma twistHom_const (v : Fin 2) {k : ℤ} (hk : k = 1 ∨ k = -1) :
    twistHom R A v k (baseTriangle R A).1.const =
        (if v = 0 then (baseTriangle R A).1.const else (baseTriangle R A).2.2.const) ∧
    twistHom R A v k (baseTriangle R A).2.1.const =
        (if v = 0 then (baseTriangle R A).2.2.const else (baseTriangle R A).2.1.const) ∧
    twistHom R A v k (baseTriangle R A).2.2.const =
        (if v = 0 then (baseTriangle R A).2.1.const else (baseTriangle R A).1.const) := by
  fin_cases v <;>
    simp [baseTriangle, twistHom_outerLoop, twistHom_holeLoop _ hk, swapped, Equiv.swap_apply_def,
      Fin.ext_iff, (commute_holeLoop R A 1 ((holeLoop 0).skein orientation R A)).eq,
      (commute_holeLoop R A 2 ((holeLoop 1).skein orientation R A)).eq]

lemma baseTriangle_central (x : SkeinAlgebra orientation R A) :
    (baseTriangle R A).1.const * x = x * (baseTriangle R A).1.const ∧
    (baseTriangle R A).2.1.const * x = x * (baseTriangle R A).2.1.const ∧
    (baseTriangle R A).2.2.const * x = x * (baseTriangle R A).2.2.const :=
  ⟨(((commute_outerLoop R A x).mul_left (commute_holeLoop R A 2 x)).add_left
      ((commute_holeLoop R A 0 x).mul_left (commute_holeLoop R A 1 x))).eq,
    (((commute_outerLoop R A x).mul_left (commute_holeLoop R A 0 x)).add_left
      ((commute_holeLoop R A 1 x).mul_left (commute_holeLoop R A 2 x))).eq,
    (((commute_outerLoop R A x).mul_left (commute_holeLoop R A 1 x)).add_left
      ((commute_holeLoop R A 0 x).mul_left (commute_holeLoop R A 2 x))).eq⟩

section algebra

variable {𝒜 : Type*} [Ring 𝒜] [Algebra R 𝒜] {q : Rˣ} {u v w n c : 𝒜}

lemma rel_of_products (h₁ : u * v = (q : R) • w + (↑q⁻¹ : R) • n + c)
    (h₂ : v * u = (q : R) • n + (↑q⁻¹ : R) • w + c) :
    (q : R) • (u * v) - (↑q⁻¹ : R) • (v * u) =
      ((q : R) ^ 2 - (↑q⁻¹ : R) ^ 2) • w + ((q : R) - ↑q⁻¹) • c := by
  rw [h₁, h₂]
  module

lemma eq_third_of_product (h : u * v = (q : R) • w + (↑q⁻¹ : R) • n + c) :
    n = (q : R) • (u * v) - ((q : R) ^ 2) • w - (q : R) • c := by
  rw [h]
  simp only [smul_add, smul_smul, Units.mul_inv, one_smul, ← sq]
  abel

end algebra

/-- The eight products: those of the base triangle and their images under a half twist of each
band. -/
lemma baseTriangle_products :
    let T := baseTriangle R A
    let W := twistHom R A 1 1 T.1.elem
    (T.1.elem * T.2.1.elem = (↑(A ^ 2) : R) • T.2.2.elem + (↑(A ^ 2)⁻¹ : R) • W + T.2.2.const) ∧
    (T.2.1.elem * T.1.elem = (↑(A ^ 2) : R) • W + (↑(A ^ 2)⁻¹ : R) • T.2.2.elem + T.2.2.const) ∧
    (T.1.elem * T.2.2.elem = (↑(A ^ 2) : R) • twistHom R A 0 1 T.2.2.elem +
      (↑(A ^ 2)⁻¹ : R) • T.2.1.elem + T.2.1.const) ∧
    (T.2.2.elem * T.1.elem = (↑(A ^ 2) : R) • T.2.1.elem +
      (↑(A ^ 2)⁻¹ : R) • twistHom R A 0 1 T.2.2.elem + T.2.1.const) ∧
    (T.2.2.elem * T.2.1.elem = (↑(A ^ 2) : R) • twistHom R A 1 (-1) T.2.2.elem +
      (↑(A ^ 2)⁻¹ : R) • T.1.elem + T.1.const) ∧
    (T.2.1.elem * T.2.2.elem = (↑(A ^ 2) : R) • T.1.elem +
      (↑(A ^ 2)⁻¹ : R) • twistHom R A 1 (-1) T.2.2.elem + T.1.const) := by
  intro T W
  have hq : ((A ^ 2 : Rˣ) : R) = (A : R) * A := by rw [Units.val_pow_eq_pow_val, sq]
  have hq' : (((A ^ 2)⁻¹ : Rˣ) : R) = (↑A⁻¹ : R) * ↑A⁻¹ := by
    rw [← inv_pow, Units.val_pow_eq_pow_val, sq]
  obtain ⟨e₁, e₂⟩ := pairLoop_mul_pairLoop (R := R) (A := A)
  rw [← hq, ← hq'] at e₁ e₂
  -- the twists of the two bands
  have hY : twistHom R A 0 1 T.2.1.elem = T.2.2.elem := twistHom_zero_pairLoop_one.1
  have hW : twistHom R A 0 1 W = T.2.1.elem := by
    have : W = twistHom R A 0 (-1) T.2.1.elem :=
      twistHom_one_pairLoop_zero.2.trans twistHom_zero_pairLoop_one.2.symm
    rw [this]
    simpa using twistHom_twistHom (R := R) (A := A) 0 (-1) T.2.1.elem
  have hG : twistHom R A 1 (-1) T.1.elem = T.2.2.elem := twistHom_one_pairLoop_zero.1
  have hW' : twistHom R A 1 (-1) W = T.1.elem := twistHom_twistHom 1 1 T.1.elem
  have f₁ : twistHom R A 0 1 T.1.elem = T.1.elem := twistHom_pairLoop 0 1
  have f₂ : twistHom R A 1 (-1) T.2.1.elem = T.2.1.elem := twistHom_pairLoop 1 (-1)
  have hc₀ := (twistHom_const (R := R) (A := A) 0 (.inl rfl : (1 : ℤ) = 1 ∨ _)).2.2
  have hc₁ := (twistHom_const (R := R) (A := A) 1 (.inr rfl : (-1 : ℤ) = 1 ∨ _)).2.2
  simp only [if_pos, if_neg (show (1 : Fin 2) ≠ 0 by decide)] at hc₀ hc₁
  have E₁ : T.1.elem * T.2.1.elem =
      (↑(A ^ 2) : R) • T.2.2.elem + (↑(A ^ 2)⁻¹ : R) • W + T.2.2.const := e₁
  have E₂ : T.2.1.elem * T.1.elem =
      (↑(A ^ 2) : R) • W + (↑(A ^ 2)⁻¹ : R) • T.2.2.elem + T.2.2.const := e₂
  refine ⟨E₁, E₂, ?_, ?_, ?_, ?_⟩
  · have h := congrArg (twistHom R A 0 1) E₁
    rwa [map_mul, map_add, map_add, map_smul, map_smul, f₁, hY, hW, hc₀] at h
  · have h := congrArg (twistHom R A 0 1) E₂
    rwa [map_mul, map_add, map_add, map_smul, map_smul, f₁, hY, hW, hc₀] at h
  · have h := congrArg (twistHom R A 1 (-1)) E₁
    rwa [map_mul, map_add, map_add, map_smul, map_smul, f₂, hG, hW', hc₁] at h
  · have h := congrArg (twistHom R A 1 (-1)) E₂
    rwa [map_mul, map_add, map_add, map_smul, map_smul, f₂, hG, hW', hc₁] at h

/-- The loops around two neighbouring punctures and around the outer two form a triangle. -/
theorem isTriangle_baseTriangle : IsTriangle (A ^ 2) (baseTriangle R A) := by
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ := baseTriangle_products (R := R) (A := A)
  exact ⟨rel_of_products e₁ e₂, rel_of_products e₆ e₅, rel_of_products e₄ e₃,
    baseTriangle_central⟩

/-- Each half twist of a band takes the base triangle to a reached one, shearing the forms. -/
theorem reaches_bandTwist (h : Bool) (k : ℤ) (hk : k = 1 ∨ k = -1) :
    Reaches (A ^ 2) (baseTriangle R A)
      ((baseTriangle R A).map (bandTwist R A h k) (shearForm h (1 * k))) := by
  obtain ⟨e₁, -, -, e₄, -, e₆⟩ := baseTriangle_products (R := R) (A := A)
  obtain ⟨y₁, y₂⟩ := twistHom_zero_pairLoop_one (R := R) (A := A)
  obtain ⟨g₁, g₂⟩ := twistHom_one_pairLoop_zero (R := R) (A := A)
  have back : ∀ v (k : ℤ) (x y : SkeinAlgebra orientation R A),
      twistHom R A v k x = y → twistHom R A v (-k) y = x := fun v k x y e => by
    rw [← e, twistHom_twistHom]
  set T := baseTriangle R A
  rcases hk with rfl | rfl <;> cases h
  · -- the vertical band: `(W, Y, G)`
    obtain ⟨c₀, c₁, c₂⟩ := twistHom_const (R := R) (A := A) 1 (.inl rfl : (1 : ℤ) = 1 ∨ _)
    have hZ : twistHom R A 1 1 T.2.2.elem = T.1.elem := by
      have := back 1 (-1) _ _ g₁
      rwa [neg_neg] at this
    convert (Reaches.refl (q := A ^ 2) (T₀ := T)).flip.rotate.rotate using 1
    refine Prod.ext (SlopeVertex.ext (eq_third_of_product e₁) c₀ rfl)
      (Prod.ext (SlopeVertex.ext (twistHom_pairLoop 1 1) c₁ rfl) (SlopeVertex.ext hZ c₂ rfl))
  · -- the horizontal band: `(G, Z, new)`
    obtain ⟨c₀, c₁, c₂⟩ := twistHom_const (R := R) (A := A) 0 (.inl rfl : (1 : ℤ) = 1 ∨ _)
    convert (Reaches.refl (q := A ^ 2) (T₀ := T)).rotate.rotate.flip using 1
    refine Prod.ext (SlopeVertex.ext (twistHom_pairLoop 0 1) c₀ rfl)
      (Prod.ext (SlopeVertex.ext y₁ c₁ rfl) (SlopeVertex.ext (eq_third_of_product e₄) c₂ rfl))
  · -- the vertical band backwards: `(Z, Y, new)`
    obtain ⟨c₀, c₁, c₂⟩ := twistHom_const (R := R) (A := A) 1 (.inr rfl : (-1 : ℤ) = 1 ∨ _)
    convert (Reaches.refl (q := A ^ 2) (T₀ := T)).rotate.flip using 1
    refine Prod.ext (SlopeVertex.ext g₁ c₀ rfl)
      (Prod.ext (SlopeVertex.ext (twistHom_pairLoop 1 (-1)) c₁ rfl)
        (SlopeVertex.ext (eq_third_of_product e₆) c₂ rfl))
  · -- the horizontal band backwards: `(G, W, Y)`
    obtain ⟨c₀, c₁, c₂⟩ := twistHom_const (R := R) (A := A) 0 (.inr rfl : (-1 : ℤ) = 1 ∨ _)
    have hW : twistHom R A 0 (-1) T.2.1.elem = twistHom R A 1 1 T.1.elem := y₂.trans g₂.symm
    convert (Reaches.refl (q := A ^ 2) (T₀ := T)).flip.rotate using 1
    refine Prod.ext (SlopeVertex.ext (twistHom_pairLoop 0 (-1)) c₀ rfl)
      (Prod.ext (SlopeVertex.ext (hW.trans (eq_third_of_product e₁)) c₁ rfl)
        (SlopeVertex.ext (back 0 1 _ _ y₁) c₂ rfl))

/-- The image of a base curve under a word of half twists heads a reached triangle, of the slope
of the continued fraction. -/
theorem exists_reaches_bandWord (h : Bool) (l : List ℤ) :
    ∃ T, Reaches (A ^ 2) (baseTriangle R A) T ∧
      T.1.elem = wordMap (bandTwist R A) h l
        (if wordBase h l then (pairLoop 0).skein orientation R A
          else (pairLoop 1).skein orientation R A) ∧
      T.1.form = slopeForm (wordSlope 1 h l) :=
  exists_reaches_wordMap (σ := 1) (one_mul 1) (fun _ j k x => (twistHom_comp _ j k x).symm)
    (fun _ x => twistHom_zero _ x) reaches_bandTwist rfl rfl h l

end Canon.Skein.FourPuncturedSphere

end
