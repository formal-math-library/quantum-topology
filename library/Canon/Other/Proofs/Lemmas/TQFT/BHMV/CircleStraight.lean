import Canon.Other.Proofs.Lemmas.TQFT.BHMV.CutLoops
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PlanarRegion
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PlaneMove

/-!
# A longitude straightened and lowered beside a flat link

A circle round a hole at a height above a flat link is moved by motions of space to an oval with
upright sides at two given positions, and this is lowered to the level of the link when the plane
set of the link avoids a box round the oval.

## Main definitions

* `Canon.BHMVPlanar.straightOval`: the oval with upright sides.

## Main results

* `Canon.BHMVPlanar.exists_straightened`
-/

noncomputable section

open Set Function Real
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

open Skein.LineKink (Space framed)
open Skein.Encircling (planarLift)

/-- A share that rises from zero at `a` to one at `b`. -/
def riseShare (a b t : ℝ) : ℝ := smoothTransition ((t - a) / (b - a))

lemma riseShare_mem (a b t : ℝ) : riseShare a b t ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

lemma riseShare_eq_zero {a b t : ℝ} (hab : a < b) (h : t ≤ a) : riseShare a b t = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

lemma riseShare_eq_one {a b t : ℝ} (hab : a < b) (h : b ≤ t) : riseShare a b t = 1 :=
  smoothTransition.one_of_one_le ((le_div_iff₀ (by linarith)).2 (by linarith))

lemma contDiff_riseShare (a b : ℝ) : ContDiff ℝ ∞ (riseShare a b) :=
  smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

/-- The square of the divisor of the half width of the oval at a level of the circle. -/
def ovalSquare (b : ℝ) : ℝ :=
  1 - b ^ 2 + riseShare ((202 / 205) ^ 2) 1 (b ^ 2) * (1 + b ^ 2)

lemma ovalSquare_pos (b : ℝ) : 0 < ovalSquare b := by
  have h := riseShare_mem ((202 / 205) ^ 2) 1 (b ^ 2)
  rcases lt_or_ge (b ^ 2) 1 with hb | hb
  · simp only [ovalSquare]; nlinarith [h.1, sq_nonneg b]
  · rw [ovalSquare, riseShare_eq_one (by norm_num) hb]; linarith

lemma sq_le_ovalSquare {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) : a ^ 2 ≤ ovalSquare b := by
  have := mul_nonneg (riseShare_mem ((202 / 205) ^ 2) 1 (b ^ 2)).1
    (by positivity : (0 : ℝ) ≤ 1 + b ^ 2)
  simp only [ovalSquare]
  linarith

lemma ovalSquare_eq_of_sq_le {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) (hb : b ^ 2 ≤ (202 / 205) ^ 2) :
    ovalSquare b = a ^ 2 := by
  rw [ovalSquare, riseShare_eq_zero (by norm_num) hb]
  linarith

lemma contDiff_ovalSquare : ContDiff ℝ ∞ ovalSquare :=
  (contDiff_const.sub (contDiff_id.pow 2)).add
    (((contDiff_riseShare _ _).comp (contDiff_id.pow 2)).mul
        (contDiff_const.add (contDiff_id.pow 2)))

/-- The oval round a centre with upright sides at a distance from it. -/
def straightOval (c X : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧ p.1 = c + X * a / √(ovalSquare b) ∧ p.2 = 41 / 40 * b}

lemma abs_sub_le_of_mem_straightOval {c X : ℝ} (hX : 0 ≤ X) {p : ℝ × ℝ}
    (hp : p ∈ straightOval c X) : |p.1 - c| ≤ X ∧ |p.2| ≤ 41 / 40 := by
  obtain ⟨a, b, h, e₁, e₂⟩ := hp
  rw [e₁, e₂, add_sub_cancel_left]
  refine ⟨?_, abs_le.2 ⟨by nlinarith [sq_nonneg a], by nlinarith [sq_nonneg a]⟩⟩
  rw [abs_div, abs_mul, abs_of_nonneg hX, abs_of_nonneg (Real.sqrt_nonneg _),
    div_le_iff₀ (Real.sqrt_pos.2 (ovalSquare_pos b))]
  exact mul_le_mul_of_nonneg_left (Real.abs_le_sqrt (sq_le_ovalSquare h)) hX

/-- A family with a smooth family of left inverses that starts at the identity is one of
embeddings. -/
lemma isEmbeddingFamily_of_leftInverse {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f h : ℝ → V → V} (hf : ContDiff ℝ ∞ fun q : ℝ × V => f q.1 q.2)
    (hh : ContDiff ℝ ∞ fun q : ℝ × V => h q.1 q.2) (hinv : ∀ s, LeftInverse (h s) (f s))
    (h0 : f 0 = id) : IsEmbeddingFamily f := by
  refine ⟨hf, fun s => (hinv s).injective, fun s z => ?_, h0⟩
  have hd : ∀ {k : ℝ → V → V}, (ContDiff ℝ ∞ fun q : ℝ × V => k q.1 q.2) → ∀ w,
      DifferentiableAt ℝ (k s) w := fun hk w =>
    ((hk.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) w
  have e := fderiv_comp z (hd hh (f s z)) (hd hf z)
  rw [show h s ∘ f s = id from funext (hinv s), fderiv_id] at e
  exact LeftInverse.injective (g := fderiv ℝ (h s) (f s z)) fun v =>
    (DFunLike.congr_fun e v).symm

/-- A map of space acts on an upright framed point by its derivative along the upright line. -/
lemma tangentMap_upright {f : Space → Space} (hf : ContDiff ℝ ∞ f) (p : Space) (a : ℝ) {w : Space}
    (h : ∀ i, HasDerivAt (fun t : ℝ => f (p + t • EuclideanSpace.single (2 : Fin 3) a) i) (w i) 0) :
    tangentMap (𝓡 3) (𝓡 3) f
        (⟨p, EuclideanSpace.single (2 : Fin 3) a⟩ : TangentBundle (𝓡 3) Space) = ⟨f p, w⟩ := by
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  show mfderiv (𝓡 3) (𝓡 3) f p (EuclideanSpace.single 2 a) = w
  rw [mfderiv_eq_fderiv]
  have hl : HasDerivAt (fun t : ℝ => p + t • EuclideanSpace.single (2 : Fin 3) a)
      (EuclideanSpace.single (2 : Fin 3) a) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (EuclideanSpace.single (2 : Fin 3) a)).const_add p
  have hfp : HasFDerivAt f (fderiv ℝ f p)
      (p + (0 : ℝ) • EuclideanSpace.single (2 : Fin 3) a) := by
    simpa using (hf.differentiable (by simp) p).hasFDerivAt
  refine PiLp.ext fun i => ?_
  exact ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0
    (hfp.comp_hasDerivAt 0 hl)).unique (h i)

section Motions

variable (c X X' : ℝ)

/-- The log of the stretch of the circle at a level. -/
def stretchLog (y : ℝ) : ℝ := Real.log (4 / 5 * X / √(ovalSquare (4 / 5 * y)))

/-- The share of the straightening at a height. -/
def topShare (z : ℝ) : ℝ := riseShare (9 / 16) (5 / 8) z

/-- The straightening of the circle at the height three quarters. -/
def straightenMap (s : ℝ) (p : Space) : Space :=
  !₂[c + (p 0 - c) * exp (smoothTransition s * topShare (p 2) * stretchLog X (p 1)),
    p 1 * exp (smoothTransition s * topShare (p 2) * Real.log (41 / 50)), p 2]

/-- The share of the lowering over a point of the plane. -/
def boxShare (x y : ℝ) : ℝ :=
  (1 - riseShare (X ^ 2) (X' ^ 2) ((x - c) ^ 2)) *
    (1 - riseShare ((41 / 40) ^ 2) ((103 / 100) ^ 2) (y ^ 2))

/-- The lowering of what lies over the box. -/
def lowerMap (s : ℝ) (p : Space) : Space :=
  !₂[p 0, p 1, p 2 + smoothTransition s * boxShare c X X' (p 0) (p 1) * (p 2 - 1)]

lemma boxShare_mem (x y : ℝ) : boxShare c X X' x y ∈ Icc (0 : ℝ) 1 := by
  have h₁ := riseShare_mem (X ^ 2) (X' ^ 2) ((x - c) ^ 2)
  have h₂ := riseShare_mem ((41 / 40) ^ 2) ((103 / 100) ^ 2) (y ^ 2)
  simp only [mem_Icc] at *
  constructor <;> simp only [boxShare] <;> nlinarith

variable {X} (hX : 0 < X)
include hX

lemma contDiff_stretchLog : ContDiff ℝ ∞ (stretchLog X) := by
  have hs : ∀ y, 0 < √(ovalSquare (4 / 5 * y)) := fun y => Real.sqrt_pos.2 (ovalSquare_pos _)
  exact (contDiff_const.div ((contDiff_ovalSquare.comp (contDiff_const.mul contDiff_id)).sqrt
    fun y => (ovalSquare_pos _).ne') fun y => (hs y).ne').log fun y =>
      (div_pos (by linarith) (hs y)).ne'

lemma isEmbeddingFamily_straightenMap : IsEmbeddingFamily (straightenMap c X) := by
  have hk := contDiff_stretchLog hX
  have ht : ContDiff ℝ ∞ topShare := contDiff_riseShare _ _
  have hT : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : ℝ × Space => q.2 i := fun i =>
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp contDiff_snd
  have hu : ∀ k : ℝ, ContDiff ℝ ∞ fun q : ℝ × Space =>
      smoothTransition q.1 * topShare (q.2 2) * k := fun k =>
    ((hT.comp contDiff_fst).mul (ht.comp (hc 2))).mul contDiff_const
  let back : ℝ → Space → Space := fun s p =>
    !₂[c + (p 0 - c) * exp (-(smoothTransition s * topShare (p 2) *
        stretchLog X (p 1 * exp (-(smoothTransition s * topShare (p 2) * Real.log (41 / 50)))))),
      p 1 * exp (-(smoothTransition s * topShare (p 2) * Real.log (41 / 50))), p 2]
  refine isEmbeddingFamily_of_leftInverse (h := back) (contDiff_euclidean.2 fun i => ?_)
    (contDiff_euclidean.2 fun i => ?_) (fun s p => ?_) (funext fun p => ?_)
  · fin_cases i
    exacts [contDiff_const.add (((hc 0).sub contDiff_const).mul
      (((hT.comp contDiff_fst).mul (ht.comp (hc 2))).mul (hk.comp (hc 1))).exp),
      (hc 1).mul (hu _).exp, hc 2]
  · fin_cases i
    exacts [contDiff_const.add (((hc 0).sub contDiff_const).mul
      ((((hT.comp contDiff_fst).mul (ht.comp (hc 2))).mul
        (hk.comp ((hc 1).mul (hu _).neg.exp))).neg).exp),
      (hc 1).mul (hu _).neg.exp, hc 2]
  · ext i
    fin_cases i <;> simp [back, straightenMap, mul_assoc, ← Real.exp_add]
  · ext i
    fin_cases i <;> simp [straightenMap, smoothTransition.zero]

omit hX in
lemma isEmbeddingFamily_lowerMap : IsEmbeddingFamily (lowerMap c X X') := by
  have hT : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : ℝ × Space => q.2 i := fun i =>
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp contDiff_snd
  have hσ : ContDiff ℝ ∞ fun q : ℝ × Space =>
      smoothTransition q.1 * boxShare c X X' (q.2 0) (q.2 1) :=
    (hT.comp contDiff_fst).mul
      ((contDiff_const.sub ((contDiff_riseShare _ _).comp (((hc 0).sub contDiff_const).pow 2))).mul
        (contDiff_const.sub ((contDiff_riseShare _ _).comp ((hc 1).pow 2))))
  have hpos : ∀ (s : ℝ) (x y : ℝ), 0 < 1 + smoothTransition s * boxShare c X X' x y := fun s x y =>
    add_pos_of_pos_of_nonneg one_pos
      (mul_nonneg (smoothTransition.nonneg s) (boxShare_mem c X X' x y).1)
  let back : ℝ → Space → Space := fun s p =>
    !₂[p 0, p 1, (p 2 + smoothTransition s * boxShare c X X' (p 0) (p 1)) /
      (1 + smoothTransition s * boxShare c X X' (p 0) (p 1))]
  refine isEmbeddingFamily_of_leftInverse (h := back) (contDiff_euclidean.2 fun i => ?_)
    (contDiff_euclidean.2 fun i => ?_) (fun s p => ?_) (funext fun p => ?_)
  · fin_cases i
    exacts [hc 0, hc 1, (hc 2).add (hσ.mul ((hc 2).sub contDiff_const))]
  · fin_cases i
    exacts [hc 0, hc 1, ((hc 2).add hσ).div (contDiff_const.add hσ) fun q => (hpos _ _ _).ne']
  · ext i
    fin_cases i <;> simp [back, lowerMap]
    rw [div_eq_iff (hpos _ _ _).ne']
    ring
  · ext i
    fin_cases i <;> simp [lowerMap, smoothTransition.zero]

end Motions

variable {g : ℕ} {X X' : ℝ}

/-- Near a hole everything outside it lies in the region. -/
lemma mem_planarRegion_near (j : Fin g) {p : ℝ × ℝ} (hx : |p.1 - 3 * ((j : ℝ) + 1)| ≤ 5 / 4)
    (hy : |p.2| ≤ 5 / 4) (hd : 1 < (p.1 - 3 * ((j : ℝ) + 1)) ^ 2 + p.2 ^ 2) :
    p ∈ planarRegion g := by
  have hj : (j : ℝ) + 1 ≤ g := by exact_mod_cast j.isLt
  have h0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  obtain ⟨hx₁, hx₂⟩ := abs_le.1 hx
  obtain ⟨hy₁, hy₂⟩ := abs_le.1 hy
  refine mem_planarRegion.2 ⟨by nlinarith, fun k => ?_⟩
  rcases lt_trichotomy (k : ℕ) j with h | h | h
  · have : (k : ℝ) + 1 ≤ j := by exact_mod_cast h
    nlinarith
  · rw [Fin.ext h]; exact hd
  · have : (j : ℝ) + 1 ≤ k := by exact_mod_cast h
    nlinarith

/-- The straightening keeps the circle outside the hole. -/
lemma straightened_mem (hX : 21 / 20 ≤ X ∧ X ≤ 6 / 5) {a b u : ℝ} (h : a ^ 2 + b ^ 2 = 1)
    (hu : u ∈ Icc (0 : ℝ) 1) :
    |5 / 4 * a * exp (u * stretchLog X (5 / 4 * b))| ≤ 5 / 4 ∧
      |5 / 4 * b * exp (u * Real.log (41 / 50))| ≤ 5 / 4 ∧
      1 < (5 / 4 * a * exp (u * stretchLog X (5 / 4 * b))) ^ 2 +
        (5 / 4 * b * exp (u * Real.log (41 / 50))) ^ 2 := by
  have hl := Real.log_neg (by norm_num : (0 : ℝ) < 41 / 50) (by norm_num)
  set F := exp (u * Real.log (41 / 50)) with hF
  have hF1 : F ≤ 1 := by rw [hF, ← Real.exp_zero]; exact Real.exp_le_exp.2 (by nlinarith [hu.1])
  have hF2 : 41 / 50 ≤ F := by
    rw [hF, ← Real.exp_log (show (0 : ℝ) < 41 / 50 by norm_num)]
    exact Real.exp_le_exp.2 (by rw [Real.log_exp]; nlinarith [hu.2])
  have hs := Real.sqrt_pos.2 (ovalSquare_pos b)
  set r := 4 / 5 * X / √(ovalSquare b) with hr
  have hr0 : 0 < r := div_pos (by linarith [hX.1]) hs
  have hk : stretchLog X (5 / 4 * b) = Real.log r := by
    rw [stretchLog, hr, ← mul_assoc]
    norm_num
  rw [hk]
  set G := exp (u * Real.log r) with hG
  have hGI : G ∈ uIcc 1 r := by
    rcases le_total 1 r with h1 | h1
    · rw [uIcc_of_le h1, hG]
      exact ⟨Real.one_le_exp (mul_nonneg hu.1 (Real.log_nonneg h1)), (Real.exp_le_exp.2
        (mul_le_of_le_one_left (Real.log_nonneg h1) hu.2)).trans (Real.exp_log hr0).le⟩
    · rw [uIcc_of_ge h1, hG]
      have hl' := Real.log_nonpos hr0.le h1
      exact ⟨(Real.exp_log hr0).symm.le.trans (Real.exp_le_exp.2 (by nlinarith [hu.2])),
        Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hu.1 hl')⟩
  have ha : |a| ≤ √(ovalSquare b) := Real.abs_le_sqrt (sq_le_ovalSquare h)
  have hra : 5 / 4 * |a| * r ≤ X := by
    rw [show 5 / 4 * |a| * r = X * (|a| / √(ovalSquare b)) by rw [hr]; ring]
    exact mul_le_of_le_one_right (by linarith [hX.1]) ((div_le_one hs).2 ha)
  have ha1 : |a| ≤ 1 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have hb1 : |b| ≤ 1 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have hF0 : 0 ≤ F := (Real.exp_pos _).le
  have hG0 : 0 ≤ G := (Real.exp_pos _).le
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_mul, abs_mul, abs_of_nonneg hG0, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 4)]
    obtain ⟨-, h2⟩ := hGI
    rcases max_choice 1 r with e | e <;> rw [e] at h2 <;> nlinarith [abs_nonneg a, hX.2]
  · rw [abs_mul, abs_mul, abs_of_nonneg hF0, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 4)]
    nlinarith [abs_nonneg b]
  · rcases le_or_gt (b ^ 2) ((202 / 205) ^ 2) with hb | hb
    · have he : r * |a| = 4 / 5 * X := by
        rw [hr, ovalSquare_eq_of_sq_le h hb, Real.sqrt_sq_eq_abs,
          div_mul_cancel₀ _ (abs_ne_zero.2 fun e => by rw [e] at h; nlinarith)]
      have hsq : ∀ t : ℝ, (5 / 4 * a * t) ^ 2 = (5 / 4 * |a| * t) ^ 2 := fun t => by
        rw [mul_pow, mul_pow, mul_pow, mul_pow, sq_abs]
      have hY : (41 / 40 : ℝ) ^ 2 * b ^ 2 ≤ (5 / 4 * b * F) ^ 2 := by
        rw [mul_pow, mul_pow]
        nlinarith [pow_le_pow_left₀ (by norm_num) hF2 2, sq_nonneg b]
      rw [hsq]
      obtain ⟨h1, -⟩ := hGI
      rcases min_choice 1 r with e | e <;> rw [e] at h1
      · nlinarith [pow_le_pow_left₀ (by norm_num) h1 2, sq_abs a]
      · have : X ≤ 5 / 4 * |a| * G := by nlinarith [abs_nonneg a]
        nlinarith [pow_le_pow_left₀ (by linarith [hX.1]) this 2, sq_nonneg (5 / 4 * b * F)]
    · rw [mul_pow (5 / 4 * b)]
      nlinarith [pow_le_pow_left₀ (by norm_num) hF2 2, sq_nonneg (5 / 4 * a * G)]

/-- **A longitude straightened and lowered.** Beside a flat link whose plane set avoids a box
round a hole the longitude at the height three quarters becomes the flat oval with upright
sides. -/
theorem exists_straightened (j : Fin g) (hX : 21 / 20 ≤ X) (hXX : X < X') (hX' : X ≤ 6 / 5)
    {S : Set (ℝ × ℝ)}
    (hS : ∀ p ∈ S, X' ≤ |p.1 - 3 * ((j : ℝ) + 1)| ∨ 103 / 100 ≤ |p.2|)
    {L : FramedLink (𝓡 3) (standardHandlebodyUnion [g])}
    (hL : (inSpace L).support =
      Skein.Closure.lift '' {p : Space | ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧
          p 0 = 3 * ((j : ℝ) + 1) + 5 / 4 * a ∧ p 1 = 5 / 4 * b ∧ p 2 = 3 / 4} ∪
        framed (𝓡 3) (slabMap id) '' planarLift S) :
    ∃ L' : FramedLink (𝓡 3) (standardHandlebodyUnion [g]), L.IsIsotopic L' ∧
      (inSpace L').support = framed (𝓡 3) (slabMap id) ''
        planarLift (straightOval (3 * ((j : ℝ) + 1)) X ∪ S) := by
  set c := 3 * ((j : ℝ) + 1)
  have hX0 : 0 < X := by linarith
  set circ : Set Space := {p | ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧
    p 0 = c + 5 / 4 * a ∧ p 1 = 5 / 4 * b ∧ p 2 = 3 / 4}
  have hflat : ∀ T : Set (ℝ × ℝ), framed (𝓡 3) (slabMap id) '' planarLift T =
      (fun q : ℝ × ℝ => (⟨!₂[q.1, q.2, 1 / 2], EuclideanSpace.single 2 2⟩ :
        TangentBundle (𝓡 3) Space)) '' T := by
    intro T
    have hv : ∀ v : Space, framed (𝓡 3) (slabMap id) (v, Skein.vertical) =
        ⟨!₂[v 0, v 1, 1 / 2 + 2 * v 2], EuclideanSpace.single 2 2⟩ := fun v => by
      refine Bundle.TotalSpace.ext (by simp [slabMap]) (heq_of_eq ?_)
      show mfderiv (𝓡 3) (𝓡 3) (slabMap id) v Skein.vertical = _
      rw [mfderiv_eq_fderiv]
      refine (fderiv_slabMap contDiff_id v _).trans ?_
      ext i
      fin_cases i <;> simp [Skein.vertical]
    ext u
    constructor
    · rintro ⟨⟨v, w⟩, ⟨h, h2, h3⟩, rfl⟩
      simp only at h h2 h3
      subst h3
      exact ⟨_, h, by rw [hv, h2, mul_zero, add_zero]⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨(!₂[q.1, q.2, 0], Skein.vertical), ⟨by simpa using hq, by simp, rfl⟩,
        by rw [hv]; exact Bundle.TotalSpace.ext (by ext i; fin_cases i <;> simp) HEq.rfl⟩
  rw [hflat] at hL
  have himg : (inSpace L).image = circ ∪ (fun q : ℝ × ℝ => !₂[q.1, q.2, 1 / 2]) '' S := by
    rw [FramedLink.image, hL, image_union, image_image, image_image]
    simp [Skein.Closure.lift]
  have htop : ∀ t : ℝ, 5 / 8 ≤ t → topShare t = 1 := fun t => riseShare_eq_one (by norm_num)
  have hlow : ∀ t : ℝ, t ≤ 9 / 16 → topShare t = 0 := fun t => riseShare_eq_zero (by norm_num)
  -- the straightening
  obtain ⟨L₁, hL₁, i₁⟩ := exists_moved L (isEmbeddingFamily_straightenMap c hX0) fun s => by
    have hin := image_inSpace_subset L
    rw [himg] at hin ⊢
    rintro _ ⟨p, hp | ⟨q, hq, rfl⟩, rfl⟩
    · obtain ⟨a, b, h, h0, h1, h2⟩ := hp
      obtain ⟨m₁, m₂, m₃⟩ := straightened_mem ⟨hX, hX'⟩ h
        (u := smoothTransition s) ⟨smoothTransition.nonneg s, smoothTransition.le_one s⟩
      refine mem_union_singleton.2 ⟨mem_planarRegion_near j ?_ ?_ ?_, ?_⟩ <;>
        simp only [straightenMap, h0, h1, h2, htop _ (by norm_num : (5 / 8 : ℝ) ≤ 3 / 4),
          mul_one, add_sub_cancel_left, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, c] <;>
        first | assumption | norm_num
    · have : straightenMap c X s !₂[q.1, q.2, 1 / 2] = !₂[q.1, q.2, 1 / 2] := by
        ext i
        fin_cases i <;> simp [straightenMap, hlow _ (by norm_num : (2⁻¹ : ℝ) ≤ 9 / 16)]
      rw [this]
      exact hin (.inr ⟨q, hq, rfl⟩)
  have hf₁ := (isEmbeddingFamily_straightenMap c hX0).contDiff_member 1
  set ov : ℝ × ℝ → TangentBundle (𝓡 3) Space := fun q =>
    ⟨!₂[q.1, q.2, 3 / 4], EuclideanSpace.single 2 1⟩
  have hs₁ : (inSpace L₁).support = ov '' straightOval c X ∪
      (fun q : ℝ × ℝ => (⟨!₂[q.1, q.2, 1 / 2], EuclideanSpace.single 2 2⟩ :
        TangentBundle (𝓡 3) Space)) '' S := by
    rw [hL₁, FramedLink.support_map, hL]
    show tangentMap (𝓡 3) (𝓡 3) (straightenMap c X 1) '' _ = _
    rw [image_union, image_image, image_image]
    congr 1
    · have key : ∀ p : Space, p 2 = 3 / 4 → tangentMap (𝓡 3) (𝓡 3) (straightenMap c X 1)
          (Skein.Closure.lift p) = ov (c + (p 0 - c) * exp (stretchLog X (p 1)),
            p 1 * exp (Real.log (41 / 50))) := fun p hp => by
        rw [Skein.Closure.lift, tangentMap_upright hf₁ p 1 (w := EuclideanSpace.single 2 1)
          fun i => ?_]
        · refine Bundle.TotalSpace.ext ?_ HEq.rfl
          ext i
          fin_cases i <;> simp [straightenMap, ov, hp, htop _ (by norm_num : (5 / 8 : ℝ) ≤ 3 / 4)]
        · have hev : ∀ᶠ t in nhds (0 : ℝ), topShare (p 2 + t) = 1 :=
            Filter.eventually_of_mem (Ioi_mem_nhds (show (-1 / 8 : ℝ) < 0 by norm_num)) fun t ht =>
              htop _ (by rw [hp]; simp only [mem_Ioi] at ht; linarith)
          fin_cases i
          · refine HasDerivAt.congr_of_eventuallyEq
              (hasDerivAt_const 0 (c + (p 0 - c) * exp (stretchLog X (p 1)))) ?_ |>.congr_deriv
              (by simp)
            filter_upwards [hev] with t ht
            simp [straightenMap, ht]
          · refine HasDerivAt.congr_of_eventuallyEq
              (hasDerivAt_const 0 (p 1 * exp (Real.log (41 / 50)))) ?_ |>.congr_deriv (by simp)
            filter_upwards [hev] with t ht
            simp [straightenMap, ht]
          · simpa [straightenMap] using (hasDerivAt_id (0 : ℝ)).const_add (p 2)
      ext u
      constructor
      · rintro ⟨p, ⟨a, b, h, h0, h1, h2⟩, rfl⟩
        refine ⟨(c + X * a / √(ovalSquare b), 41 / 40 * b), ⟨a, b, h, rfl, rfl⟩, ?_⟩
        beta_reduce
        rw [key p h2, h0, h1, stretchLog, ← mul_assoc, add_sub_cancel_left,
          Real.exp_log (div_pos (by linarith) (Real.sqrt_pos.2 (ovalSquare_pos _))),
          Real.exp_log (by norm_num : (0 : ℝ) < 41 / 50)]
        norm_num
        congr 2 <;> ring
      · rintro ⟨q, ⟨a, b, h, e1, e2⟩, rfl⟩
        refine ⟨!₂[c + 5 / 4 * a, 5 / 4 * b, 3 / 4], ⟨a, b, h, by simp, by simp, by simp⟩, ?_⟩
        beta_reduce
        rw [key _ (by simp)]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, stretchLog, ← mul_assoc,
          add_sub_cancel_left]
        rw [Real.exp_log (div_pos (by linarith) (Real.sqrt_pos.2 (ovalSquare_pos _))),
          Real.exp_log (by norm_num : (0 : ℝ) < 41 / 50)]
        norm_num
        congr 1
        exact Prod.ext (by rw [e1]; ring) (by rw [e2]; ring)
    · refine image_congr fun q _ => ?_
      rw [tangentMap_upright hf₁ _ 2 (w := EuclideanSpace.single 2 2) fun i => ?_]
      · refine Bundle.TotalSpace.ext ?_ HEq.rfl
        ext i
        fin_cases i <;> simp [straightenMap, hlow _ (by norm_num : (2⁻¹ : ℝ) ≤ 9 / 16)]
      · have hev : ∀ᶠ t in nhds (0 : ℝ), topShare (2⁻¹ + t * 2) = 0 :=
          Filter.eventually_of_mem (Iio_mem_nhds (show (0 : ℝ) < 1 / 32 by norm_num)) fun t ht =>
            hlow _ (by simp only [mem_Iio] at ht; linarith)
        fin_cases i
        · refine HasDerivAt.congr_of_eventuallyEq (hasDerivAt_const 0 q.1) ?_ |>.congr_deriv
            (by simp)
          filter_upwards [hev] with t ht
          simp [straightenMap, ht]
        · refine HasDerivAt.congr_of_eventuallyEq (hasDerivAt_const 0 q.2) ?_ |>.congr_deriv
            (by simp)
          filter_upwards [hev] with t ht
          simp [straightenMap, ht]
        · simpa [straightenMap] using ((hasDerivAt_id (0 : ℝ)).mul_const 2).const_add (2⁻¹ : ℝ)
  -- the lowering
  have hin₁ : (inSpace L₁).image ⊆ standardHandlebodyUnion [g] := image_inSpace_subset L₁
  have hSq : ∀ q ∈ S, boxShare c X X' q.1 q.2 = 0 := fun q hq => by
    rcases hS q hq with h | h
    · rw [boxShare, riseShare_eq_one (by nlinarith) (by
        rw [← sq_abs (q.1 - c)]
        exact pow_le_pow_left₀ (by linarith) h 2), sub_self, zero_mul]
    · rw [boxShare, riseShare_eq_one (t := q.2 ^ 2) (by norm_num) (by
        rw [← sq_abs q.2]
        exact pow_le_pow_left₀ (by norm_num) h 2), sub_self, mul_zero]
  have hOv : ∀ q ∈ straightOval c X, boxShare c X X' q.1 q.2 = 1 := fun q hq => by
    obtain ⟨h1, h2⟩ := abs_sub_le_of_mem_straightOval hX0.le hq
    rw [boxShare, riseShare_eq_zero (by nlinarith) (by
      rw [← sq_abs (q.1 - c)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2), riseShare_eq_zero (by norm_num) (by
      rw [← sq_abs q.2]
      exact pow_le_pow_left₀ (abs_nonneg _) h2 2), sub_zero, mul_one]
  obtain ⟨L₂, hL₂, i₂⟩ := exists_moved L₁ (isEmbeddingFamily_lowerMap c (X := X) X') fun s => by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨hreg, h0, h1⟩ := mem_union_singleton.1 (hin₁ hp)
    rw [FramedLink.image, hs₁, image_union, image_image, image_image] at hp
    refine mem_union_singleton.2 ⟨by simpa [lowerMap] using hreg, ?_⟩
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · simp [ov, lowerMap, hOv q hq]
      constructor <;> linarith [smoothTransition.nonneg s, smoothTransition.le_one s]
    · simp [lowerMap, hSq q hq]
      norm_num
  have hf₂ := (isEmbeddingFamily_lowerMap c (X := X) X').contDiff_member 1
  refine ⟨L₂, Relation.EqvGen.trans _ _ _ i₁ i₂, ?_⟩
  rw [hflat, image_union, hL₂, FramedLink.support_map, hs₁]
  show tangentMap (𝓡 3) (𝓡 3) (lowerMap c X X' 1) '' _ = _
  rw [image_union, image_image, image_image]
  congr 1 <;> refine image_congr fun q hq => ?_
  · rw [tangentMap_upright hf₂ _ 1 (w := EuclideanSpace.single 2 2) fun i => ?_]
    · refine Bundle.TotalSpace.ext ?_ HEq.rfl
      ext i
      fin_cases i <;> simp [lowerMap, hOv q hq]
      norm_num
    · fin_cases i
      · simpa [lowerMap] using hasDerivAt_const (0 : ℝ) q.1
      · simpa [lowerMap] using hasDerivAt_const (0 : ℝ) q.2
      · have := (((hasDerivAt_id (0 : ℝ)).const_add (3 / 4 : ℝ)).fun_add
          (((hasDerivAt_id (0 : ℝ)).const_add (3 / 4 : ℝ)).sub_const 1))
        norm_num at this
        simpa [ov, lowerMap, hOv q hq, smoothTransition.one] using this
  · rw [tangentMap_upright hf₂ _ 2 (w := EuclideanSpace.single 2 2) fun i => ?_]
    · refine Bundle.TotalSpace.ext ?_ HEq.rfl
      ext i
      fin_cases i <;> simp [lowerMap, hSq q hq]
    · fin_cases i
      · simpa [lowerMap] using hasDerivAt_const (0 : ℝ) q.1
      · simpa [lowerMap] using hasDerivAt_const (0 : ℝ) q.2
      · simpa [lowerMap, hSq q hq] using ((hasDerivAt_id (0 : ℝ)).mul_const 2).const_add (2⁻¹ : ℝ)

end Canon.BHMVPlanar

end
