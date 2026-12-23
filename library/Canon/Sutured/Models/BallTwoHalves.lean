import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Sutured.Models.BallHalves

/-!
# The two balls left by the equatorial disc

The disjoint union of two balls with one annulus each, mapped onto the two parts of the ball beyond
the planes at the heights `± c`.

## Main definitions

* `Sutured.Test.twoBalls`: the sutured structure on the disjoint union.
* `Sutured.Test.twoBallsMap`: the map into the ball.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Module Set Manifold

noncomputable section

namespace Sutured.Test

attribute [local instance] finrank_real_complex_fact'

theorem neg_sideWidth_lt : -sideWidth < 0 := neg_neg_of_pos sideWidth_pos

/-- The upper ball: its annulus lies between the equator and the height of `√(3/5)`. -/
def upperBall : SuturedManifold (ClosedBall.orientation 3) := bandBall sideWidth_pos

/-- The lower ball, the mirror image. -/
def lowerBall : SuturedManifold (ClosedBall.orientation 3) := bandBall neg_sideWidth_lt

theorem isOutwardPointing_inl_iff (x : ClosedBall 3) (v : EuclideanSpace ℝ (Fin 3)) :
    IsOutwardPointing (𝓡∂ 3) (Sum.inl x : ClosedBall 3 ⊕ ClosedBall 3) v →
      IsOutwardPointing (𝓡∂ 3) x v := by
  rintro ⟨hb, ε, hε, h⟩
  refine ⟨?_, ε, hε, fun t h1 h2 => by simpa using h t h1 h2⟩
  rcases (𝓡∂ 3).isInteriorPoint_or_isBoundaryPoint x with hx | hx
  · exact absurd hb (((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).1
      ((𝓡∂ 3).interiorPoint_inl x hx))
  · exact hx

theorem isOutwardPointing_inr_iff (x : ClosedBall 3) (v : EuclideanSpace ℝ (Fin 3)) :
    IsOutwardPointing (𝓡∂ 3) (Sum.inr x : ClosedBall 3 ⊕ ClosedBall 3) v →
      IsOutwardPointing (𝓡∂ 3) x v := by
  rintro ⟨hb, ε, hε, h⟩
  refine ⟨?_, ε, hε, fun t h1 h2 => by simpa using h t h1 h2⟩
  rcases (𝓡∂ 3).isInteriorPoint_or_isBoundaryPoint x with hx | hx
  · exact absurd hb (((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).1
      ((𝓡∂ 3).interiorPoint_inr x hx))
  · exact hx

theorem boundary_twoBalls :
    (𝓡∂ 3).boundary (ClosedBall 3 ⊕ ClosedBall 3) =
      {q | ∃ p : ClosedBall 3, ‖p.val‖ = 1 ∧ (q = Sum.inl p ∨ q = Sum.inr p)} := by
  rw [ModelWithCorners.boundary_disjointUnion, ClosedBall.boundary_eq]
  ext (p | p) <;> simp

theorem positive_sum_inl {a e : ℝ} (h : a < e) (z : Circle) (t : ℝ)
    (ν : EuclideanSpace ℝ (Fin 3))
    (hν : IsOutwardPointing (𝓡∂ 3)
      (Sum.inl (bandBetween a e (z, t)) : ClosedBall 3 ⊕ ClosedBall 3) ν) :
    IsPositiveFrame ((ClosedBall.orientation 3).sum (ClosedBall.orientation 3))
      (Sum.inl (bandBetween a e (z, t)))
      ![ν, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3)
          (fun s : ℝ => (Sum.inl (bandBetween a e (z * Circle.exp s, t)) :
            ClosedBall 3 ⊕ ClosedBall 3)) 0 (1 : ℝ),
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3)
          (fun s : ℝ => (Sum.inl (bandBetween a e (z, s)) : ClosedBall 3 ⊕ ClosedBall 3))
            t (1 : ℝ)] := by
  have hh := positive_bandBetween h z t ν (isOutwardPointing_inl_iff _ _ hν)
  have e0 : ∀ (f : ℝ → ClosedBall 3) (s : ℝ), MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) f s →
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (Sum.inl ∘ f : ℝ → ClosedBall 3 ⊕ ClosedBall 3) s (1 : ℝ) =
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) f s (1 : ℝ) := fun f s hf => by
    rw [mfderiv_comp s ((ContMDiff.inl (n := ∞) _).mdifferentiableAt (by simp)) hf,
      mfderiv_sumInl (p := (Sum.inl (f s) : ClosedBall 3 ⊕ ClosedBall 3))]
    rfl
  have e1 := e0 (fun s => bandBetween a e (z * Circle.exp s, t)) 0
    ((((contMDiff_bandBetween _ _).comp ((contMDiff_const.mul contMDiff_circleExp).prodMk
      contMDiff_const)) 0).mdifferentiableAt (by simp))
  have e2 := e0 (fun s => bandBetween a e (z, s)) t
    ((((contMDiff_bandBetween _ _).comp (contMDiff_const.prodMk contMDiff_id)) t
      ).mdifferentiableAt (by simp))
  simp only [Function.comp_def] at e1 e2
  rw [e1, e2]
  exact hh

theorem positive_sum_inr {a e : ℝ} (h : a < e) (z : Circle) (t : ℝ)
    (ν : EuclideanSpace ℝ (Fin 3))
    (hν : IsOutwardPointing (𝓡∂ 3)
      (Sum.inr (bandBetween a e (z, t)) : ClosedBall 3 ⊕ ClosedBall 3) ν) :
    IsPositiveFrame ((ClosedBall.orientation 3).sum (ClosedBall.orientation 3))
      (Sum.inr (bandBetween a e (z, t)))
      ![ν, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3)
          (fun s : ℝ => (Sum.inr (bandBetween a e (z * Circle.exp s, t)) :
            ClosedBall 3 ⊕ ClosedBall 3)) 0 (1 : ℝ),
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3)
          (fun s : ℝ => (Sum.inr (bandBetween a e (z, s)) : ClosedBall 3 ⊕ ClosedBall 3))
            t (1 : ℝ)] := by
  have hh := positive_bandBetween h z t ν (isOutwardPointing_inr_iff _ _ hν)
  have e0 : ∀ (f : ℝ → ClosedBall 3) (s : ℝ), MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) f s →
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (Sum.inr ∘ f : ℝ → ClosedBall 3 ⊕ ClosedBall 3) s (1 : ℝ) =
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) f s (1 : ℝ) := fun f s hf => by
    rw [mfderiv_comp s ((ContMDiff.inr (n := ∞) _).mdifferentiableAt (by simp)) hf,
      mfderiv_sumInr (q' := f s)]
    rfl
  have e1 := e0 (fun s => bandBetween a e (z * Circle.exp s, t)) 0
    ((((contMDiff_bandBetween _ _).comp ((contMDiff_const.mul contMDiff_circleExp).prodMk
      contMDiff_const)) 0).mdifferentiableAt (by simp))
  have e2 := e0 (fun s => bandBetween a e (z, s)) t
    ((((contMDiff_bandBetween _ _).comp (contMDiff_const.prodMk contMDiff_id)) t
      ).mdifferentiableAt (by simp))
  simp only [Function.comp_def] at e1 e2
  rw [e1, e2]
  exact hh

section Pair

variable {a e a' e' : ℝ} (h : a < e) (h' : a' < e')

/-- The collars of two balls with one annulus each, between the parameters `a` and `e` in the first
and between `a'` and `e'` in the second. -/
def pairCollar (a e a' e' : ℝ) : Fin 2 → C^∞⟮(𝓡 1).prod 𝓘(ℝ, ℝ), Circle × ℝ; 𝓡∂ 3,
    ClosedBall 3 ⊕ ClosedBall 3⟯ :=
  ![⟨Sum.inl ∘ bandBetween a e, ContMDiff.inl.comp (contMDiff_bandBetween _ _)⟩,
    ⟨Sum.inr ∘ bandBetween a' e', ContMDiff.inr.comp (contMDiff_bandBetween _ _)⟩]

include h h' in
theorem positive_pair : ∀ (i : Fin 2) (z : Circle) (t : ℝ)
    (ν : TangentSpace (𝓡∂ 3) (pairCollar a e a' e' i (z, t))),
    IsOutwardPointing (𝓡∂ 3) (pairCollar a e a' e' i (z, t)) ν →
      IsPositiveFrame ((ClosedBall.orientation 3).sum (ClosedBall.orientation 3))
        (pairCollar a e a' e' i (z, t))
        ![ν, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => pairCollar a e a' e' i (z * Circle.exp s, t)) 0
            (1 : ℝ),
          mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => pairCollar a e a' e' i (z, s)) t (1 : ℝ)] := by
  intro i z t ν hν
  fin_cases i
  · exact positive_sum_inl h z t ν hν
  · exact positive_sum_inr h' z t ν hν

theorem coe_pairCollar_zero :
    (pairCollar a e a' e' 0 : Circle × ℝ → ClosedBall 3 ⊕ ClosedBall 3) =
      Sum.inl ∘ bandBetween a e := rfl

theorem coe_pairCollar_one :
    (pairCollar a e a' e' 1 : Circle × ℝ → ClosedBall 3 ⊕ ClosedBall 3) =
      Sum.inr ∘ bandBetween a' e' := rfl

include h h' in
theorem isEmbedding_pairCollar : ∀ i, Topology.IsEmbedding (pairCollar a e a' e' i) := by
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · rw [coe_pairCollar_zero]
    exact Topology.IsEmbedding.inl.comp (isEmbedding_bandBetween h)
  · rw [coe_pairCollar_one]
    exact Topology.IsEmbedding.inr.comp (isEmbedding_bandBetween h')

theorem pairCollar_subset :
    ∀ i, range (pairCollar a e a' e' i) ⊆ (𝓡∂ 3).boundary (ClosedBall 3 ⊕ ClosedBall 3) := by
  rw [boundary_twoBalls]
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · rw [coe_pairCollar_zero]
    rintro _ ⟨p, rfl⟩
    exact ⟨bandBetween a e p, norm_bandPoint _, Or.inl rfl⟩
  · rw [coe_pairCollar_one]
    rintro _ ⟨p, rfl⟩
    exact ⟨bandBetween a' e' p, norm_bandPoint _, Or.inr rfl⟩

theorem pairCollar_disjoint :
    Pairwise fun i j => Disjoint (range (pairCollar a e a' e' i))
      (range (pairCollar a e a' e' j)) := by
  have h : Disjoint (range (pairCollar a e a' e' 0)) (range (pairCollar a e a' e' 1)) := by
    rw [coe_pairCollar_zero, coe_pairCollar_one, disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    exact Sum.inr_ne_inl hq
  have key : ∀ i j : Fin 2, i ≠ j →
      Disjoint (range (pairCollar a e a' e' i)) (range (pairCollar a e a' e' j)) :=
    Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun hne => absurd rfl hne, fun _ => h⟩,
      Fin.forall_fin_two.2 ⟨fun _ => h.symm, fun hne => absurd rfl hne⟩⟩
  exact fun i j hij => key i j hij

theorem mem_rPlus_pair_iff : ∀ i p,
    pairCollar a e a' e' i p ∈ (Sum.inl '' (bandBall h).rPlus ∪ Sum.inr '' (bandBall h').rPlus :
      Set (ClosedBall 3 ⊕ ClosedBall 3)) ↔ 1 ≤ p.2 := by
  refine Fin.forall_fin_two.2 ⟨fun p => ?_, fun p => ?_⟩
  · rw [coe_pairCollar_zero]
    simp only [Function.comp_apply, mem_union, mem_image, Sum.inl.injEq, exists_eq_right,
      reduceCtorEq, and_false, exists_false, or_false]
    exact (bandBall h).mem_rPlus_iff (0 : Fin 1) p
  · rw [coe_pairCollar_one]
    simp only [Function.comp_apply, mem_union, mem_image, Sum.inr.injEq, exists_eq_right,
      reduceCtorEq, and_false, exists_false, false_or]
    exact (bandBall h').mem_rPlus_iff (0 : Fin 1) p

theorem mem_rMinus_pair_iff : ∀ i p,
    pairCollar a e a' e' i p ∈ (Sum.inl '' (bandBall h).rMinus ∪ Sum.inr '' (bandBall h').rMinus :
      Set (ClosedBall 3 ⊕ ClosedBall 3)) ↔ p.2 ≤ -1 := by
  refine Fin.forall_fin_two.2 ⟨fun p => ?_, fun p => ?_⟩
  · rw [coe_pairCollar_zero]
    simp only [Function.comp_apply, mem_union, mem_image, Sum.inl.injEq, exists_eq_right,
      reduceCtorEq, and_false, exists_false, or_false]
    exact (bandBall h).mem_rMinus_iff (0 : Fin 1) p
  · rw [coe_pairCollar_one]
    simp only [Function.comp_apply, mem_union, mem_image, Sum.inr.injEq, exists_eq_right,
      reduceCtorEq, and_false, exists_false, false_or]
    exact (bandBall h').mem_rMinus_iff (0 : Fin 1) p

theorem mem_iUnion_pairCollar_iff (S : Set (Circle × ℝ)) (q : ClosedBall 3 ⊕ ClosedBall 3) :
    q ∈ ⋃ i, pairCollar a e a' e' i '' S ↔
      q ∈ Sum.inl '' (bandBetween a e '' S) ∪ Sum.inr '' (bandBetween a' e' '' S) := by
  rw [mem_iUnion, Fin.exists_fin_two, coe_pairCollar_zero, coe_pairCollar_one,
    image_comp, image_comp, mem_union]

/-- Two balls with one annulus each. -/
def bandPair :
    SuturedManifold ((ClosedBall.orientation 3).sum (ClosedBall.orientation 3)) where
  numAnnuli := 2
  collar := pairCollar a e a' e'
  collar_isEmbedding := isEmbedding_pairCollar h h'
  collar_subset := pairCollar_subset
  collar_disjoint := pairCollar_disjoint
  tori := ∅
  rPlus := Sum.inl '' (bandBall h).rPlus ∪ Sum.inr '' (bandBall h').rPlus
  rMinus := Sum.inl '' (bandBall h).rMinus ∪ Sum.inr '' (bandBall h').rMinus
  isClosed_tori := isClosed_empty
  isClosed_rPlus := (Topology.IsClosedEmbedding.inl.isClosedMap _ (bandBall h).isClosed_rPlus).union
    (Topology.IsClosedEmbedding.inr.isClosedMap _ (bandBall h').isClosed_rPlus)
  isClosed_rMinus :=
    (Topology.IsClosedEmbedding.inl.isClosedMap _ (bandBall h).isClosed_rMinus).union
      (Topology.IsClosedEmbedding.inr.isClosedMap _ (bandBall h').isClosed_rMinus)
  disjoint_rPlus_rMinus := by
    rw [disjoint_left]
    rintro (p | p) hp hm <;> simp at hp hm
    · exact disjoint_left.1 (bandBall h).disjoint_rPlus_rMinus hp hm
    · exact disjoint_left.1 (bandBall h').disjoint_rPlus_rMinus hp hm
  disjoint_tori := empty_disjoint _
  disjoint_tori_collar _ := empty_disjoint _
  tori_torus _ h := h.elim
  boundary_eq := by
    rw [ModelWithCorners.boundary_disjointUnion]
    conv_lhs => arg 1; rw [(bandBall h).boundary_eq]
    conv_lhs => arg 2; rw [(bandBall h').boundary_eq]
    ext q
    simp only [mem_union, mem_iUnion_pairCollar_iff, mem_empty_iff_false, or_false]
    rcases q with p | p <;> simp [bandBall]
  mem_rPlus_iff := mem_rPlus_pair_iff h h'
  mem_rMinus_iff := mem_rMinus_pair_iff h h'
  positive := positive_pair h h'

theorem annuli_bandPair :
    (bandPair h h').annuli = Sum.inl '' (bandBall h).annuli ∪ Sum.inr '' (bandBall h').annuli := by
  ext q
  rw [SuturedManifold.annuli]
  refine (mem_iUnion_pairCollar_iff _ q).trans ?_
  rcases q with p | p <;> simp [SuturedManifold.annuli, bandBall]

end Pair

/-- The two balls together. -/
def twoBalls :
    SuturedManifold ((ClosedBall.orientation 3).sum (ClosedBall.orientation 3)) :=
  bandPair sideWidth_pos neg_sideWidth_lt

theorem annuli_twoBalls :
    twoBalls.annuli = Sum.inl '' upperBall.annuli ∪ Sum.inr '' lowerBall.annuli :=
  annuli_bandPair _ _

/-- The two balls onto the two sides of the equatorial disc. -/
def twoBallsMap : ClosedBall 3 ⊕ ClosedBall 3 → ClosedBall 3 :=
  Sum.elim (halfMap 1) (halfMap (-1))

theorem signVal_one : signVal 1 = 1 := by simp [signVal]

theorem signVal_neg_one : signVal (-1) = -1 := by simp [signVal]

theorem range_twoBallsMap :
    range twoBallsMap = {q | cutHeight ≤ |q.val 2|} := by
  rw [twoBallsMap, Sum.elim_range, range_halfMap, range_halfMap]
  ext q
  simp [signVal_one, signVal_neg_one, le_abs]

theorem isEmbedding_twoBallsMap : Topology.IsEmbedding twoBallsMap := by
  refine (Continuous.isClosedEmbedding ((continuous_halfMap 1).sumElim (continuous_halfMap (-1)))
    ?_).isEmbedding
  refine (injective_halfMap 1).sumElim (injective_halfMap (-1)) fun p q h => ?_
  have h1 := range_halfMap 1 ▸ mem_range_self (f := halfMap 1) p
  have h2 := range_halfMap (-1) ▸ mem_range_self (f := halfMap (-1)) q
  simp only [mem_ofPred_eq, signVal_one, signVal_neg_one, h] at h1 h2
  linarith [cutHeight_pos]

theorem sq_inv_sqrt_two : (Real.sqrt 2)⁻¹ ^ 2 = (1 / 2 : ℝ) := by
  have := two_mul_inv_sqrt_two_sq; linarith

/-- The image of the upper part of a sphere between two heights. -/
theorem halfMap_image_heights (σ : ℤˣ) {lo hi : ℝ} (hlo : 0 ≤ lo) (hhi : lo ≤ hi) :
    halfMap σ '' {p | ‖p.val‖ = 1 ∧ lo ≤ signVal σ * p.val 2 ∧ signVal σ * p.val 2 ≤ hi} =
      {q | ‖q.val‖ = 1 ∧ cutHeight ≤ signVal σ * q.val 2 ∧
        1 / 5 + 4 / 5 * lo ^ 2 ≤ q.val 2 ^ 2 ∧ q.val 2 ^ 2 ≤ 1 / 5 + 4 / 5 * hi ^ 2} := by
  have hs : ∀ a : ℝ, (signVal σ * a) ^ 2 = a ^ 2 := fun a => by
    rw [mul_pow, sq (signVal σ), signVal_mul_self, one_mul]
  ext q
  constructor
  · rintro ⟨p, ⟨hp, h1, h2⟩, rfl⟩
    obtain ⟨e1, -, e3⟩ := halfMap_upper hp (hlo.trans h1)
    refine ⟨e1, (range_halfMap σ ▸ mem_range_self p : halfMap σ p ∈ _), ?_, ?_⟩ <;> rw [e3]
    · have := pow_le_pow_left₀ hlo h1 2
      rw [hs] at this; linarith
    · have := pow_le_pow_left₀ (hlo.trans h1) h2 2
      rw [hs] at this; linarith
  · rintro ⟨hq, hc, h1, h2⟩
    obtain ⟨p, rfl⟩ : q ∈ range (halfMap σ) := by rw [range_halfMap]; exact hc
    have hn : ‖p.val‖ = 1 := by
      by_contra hne
      exact (norm_halfMap_lt (lt_of_le_of_ne p.norm_val_le hne)).ne hq
    rcases le_total 0 (signVal σ * p.val 2) with hpos | hneg
    · obtain ⟨-, -, e3⟩ := halfMap_upper hn hpos
      rw [e3] at h1 h2
      refine ⟨p, ⟨hn, ?_, ?_⟩, rfl⟩
      · exact le_of_pow_le_pow_left₀ two_ne_zero hpos (by rw [hs]; linarith)
      · exact le_of_pow_le_pow_left₀ two_ne_zero (hlo.trans hhi) (by rw [hs]; linarith)
    · have e := halfMap_lower hn hneg
      rw [e, hs, sq_cutHeight] at h1
      have h0 : lo = 0 := sq_eq_zero_iff.1 (le_antisymm (by linarith) (sq_nonneg lo))
      -- the point is on the rim
      have hr : p.val 2 = 0 := by
        have h4 := sum_sq_of_norm_eq_one hq
        have h5 := axisSq_halfPoint σ p.val
        rw [e, hs, sq_cutHeight] at h4
        change halfPoint σ p.val 0 ^ 2 + halfPoint σ p.val 1 ^ 2 + 1 / 5 = 1 at h4
        rw [h5, axisSq] at h4
        have := sum_sq_of_norm_eq_one hn
        exact sq_eq_zero_iff.1 (by linarith)
      exact ⟨p, ⟨hn, by rw [hr, h0, mul_zero], by rw [hr, mul_zero]; linarith⟩, rfl⟩

/-- The image of the half of the sphere facing the disc. -/
theorem halfMap_image_plane (σ : ℤˣ) :
    halfMap σ '' {p | ‖p.val‖ = 1 ∧ signVal σ * p.val 2 ≤ 0} =
      {q | q.val 2 = signVal σ * cutHeight} := by
  ext q
  constructor
  · rintro ⟨p, ⟨hp, h⟩, rfl⟩
    exact halfMap_lower hp h
  · intro hq
    have hc : cutHeight ≤ signVal σ * q.val 2 := by
      rw [show q.val 2 = _ from hq, ← mul_assoc, signVal_mul_self, one_mul]
    obtain ⟨p, rfl⟩ : q ∈ range (halfMap σ) := by rw [range_halfMap]; exact hc
    -- slide down to the sphere
    set w := Real.sqrt (1 - axisSq p.val)
    have hw : w ^ 2 = 1 - axisSq p.val :=
      Real.sq_sqrt (by nlinarith [axisSq_add_sq_le p.norm_val_le, sq_nonneg (p.val 2)])
    let v : EuclideanSpace ℝ (Fin 3) := !₂[p.val 0, p.val 1, -(signVal σ * w)]
    have hv : ‖v‖ = 1 := norm_eq_one_of_sum_sq (by
      simp [v, mul_pow, sq (signVal σ), signVal_mul_self]
      rw [hw, axisSq]; ring)
    refine ⟨ClosedBall.mk v hv.le, ⟨hv, ?_⟩, ?_⟩
    · show signVal σ * v 2 ≤ 0
      simp [v, ← mul_assoc, signVal_mul_self]
      exact Real.sqrt_nonneg _
    · refine ClosedBall.ext ?_
      have e : (halfMap σ (ClosedBall.mk v hv.le)).val 2 = signVal σ * cutHeight :=
        halfMap_lower hv (by
          show signVal σ * v 2 ≤ 0
          simp [v, ← mul_assoc, signVal_mul_self]; exact Real.sqrt_nonneg _)
      ext i
      fin_cases i
      · simp [halfMap, halfPoint, v]
      · simp [halfMap, halfPoint, v]
      · exact e.trans (show _ = (halfMap σ p).val 2 from hq.symm)

theorem twoBallsMap_image_annuli :
    twoBallsMap '' twoBalls.annuli =
      {q | ‖q.val‖ = 1 ∧ cutHeight ≤ |q.val 2| ∧ q.val 2 ^ 2 ≤ 1 / 2} := by
  rw [annuli_twoBalls, image_union, twoBallsMap, image_image, image_image]
  simp only [Sum.elim_inl, Sum.elim_inr, upperBall, lowerBall, annuli_bandBall, bandHeight_zero,
    bandHeight_neg]
  have h38 : (1 : ℝ) / 5 + 4 / 5 * bandHeight sideWidth ^ 2 = 1 / 2 := by
    rw [sq_bandHeight_sideWidth]; norm_num
  have hm : 0 ≤ bandHeight sideWidth := by
    rw [← bandHeight_zero, bandHeight_le_iff]; exact sideWidth_pos.le
  have e1 := halfMap_image_heights 1 le_rfl hm
  have e2 := halfMap_image_heights (-1) le_rfl hm
  simp only [signVal_one, signVal_neg_one, one_mul, neg_mul, h38] at e1 e2
  rw [show {x : ClosedBall 3 | ‖x.val‖ = 1 ∧ -bandHeight sideWidth ≤ x.val 2 ∧ x.val 2 ≤ 0} =
    {p | ‖p.val‖ = 1 ∧ 0 ≤ -p.val 2 ∧ -p.val 2 ≤ bandHeight sideWidth} by
      ext p; simp only [mem_ofPred_eq]; constructor <;> rintro ⟨a, b, c⟩ <;>
        exact ⟨a, by linarith, by linarith⟩, e1, e2]
  ext q
  simp only [mem_union, mem_ofPred_eq, le_abs]
  constructor
  · rintro (⟨a, b, -, d⟩ | ⟨a, b, -, d⟩)
    exacts [⟨a, Or.inl b, d⟩, ⟨a, Or.inr b, d⟩]
  · rintro ⟨a, b | b, d⟩
    · exact Or.inl ⟨a, b, by nlinarith [sq_cutHeight, cutHeight_pos], d⟩
    · exact Or.inr ⟨a, b, by nlinarith [sq_cutHeight, cutHeight_pos], d⟩

theorem inv_sqrt_two_eq : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 5 + 4 / 5 * bandHeight sideWidth ^ 2 := by
  rw [sq_bandHeight_sideWidth, sq_inv_sqrt_two]; norm_num

theorem halfMap_image_cap (σ : ℤˣ) :
    halfMap σ '' {p | ‖p.val‖ = 1 ∧ bandHeight sideWidth ≤ signVal σ * p.val 2} =
      cap (signVal σ) := by
  have hm : 0 ≤ bandHeight sideWidth := by
    rw [← bandHeight_zero, bandHeight_le_iff]; exact sideWidth_pos.le
  have hle : ∀ p : ClosedBall 3, signVal σ * p.val 2 ≤ 1 := fun p => by
    have := axisSq_add_sq_le p.norm_val_le
    refine le_of_abs_le ((abs_le_one_iff_mul_self_le_one).2 ?_)
    rw [mul_mul_mul_comm, signVal_mul_self, one_mul]
    rw [axisSq] at this
    nlinarith [sq_nonneg (p.val 0), sq_nonneg (p.val 1)]
  have e := halfMap_image_heights σ hm ((abs_lt.1 (abs_bandHeight_lt_one sideWidth)).2.le)
  rw [show {p : ClosedBall 3 | ‖p.val‖ = 1 ∧ bandHeight sideWidth ≤ signVal σ * p.val 2} =
    {p | ‖p.val‖ = 1 ∧ bandHeight sideWidth ≤ signVal σ * p.val 2 ∧ signVal σ * p.val 2 ≤ 1} by
      ext p; exact ⟨fun ⟨a, b⟩ => ⟨a, b, hle p⟩, fun ⟨a, b, _⟩ => ⟨a, b⟩⟩, e,
    ← inv_sqrt_two_eq]
  ext q
  have hq2 : q.val 2 ^ 2 = (signVal σ * q.val 2) ^ 2 := by
    rw [mul_pow, sq (signVal σ), signVal_mul_self, one_mul]
  have hpos : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
  simp only [mem_ofPred_eq, cap, hq2]
  constructor
  · rintro ⟨a, b, c, -⟩
    exact ⟨a, le_of_pow_le_pow_left₀ two_ne_zero (cutHeight_pos.le.trans b) c⟩
  · rintro ⟨a, b⟩
    refine ⟨a, ?_, pow_le_pow_left₀ hpos.le b 2, ?_⟩
    · refine le_trans ?_ b
      exact le_of_pow_le_pow_left₀ two_ne_zero hpos.le (by
        rw [sq_cutHeight, sq_inv_sqrt_two]; norm_num)
    · have := pow_le_pow_left₀ (hpos.le.trans b) (hle q) 2
      linarith

theorem twoBallsMap_image_rPlus :
    twoBallsMap '' twoBalls.rPlus = cap 1 ∪ {q | q.val 2 = -cutHeight} := by
  show twoBallsMap '' (Sum.inl '' upperBall.rPlus ∪ Sum.inr '' lowerBall.rPlus) = _
  rw [image_union, twoBallsMap, image_image, image_image]
  simp only [Sum.elim_inl, Sum.elim_inr, upperBall, lowerBall, bandBall, bandHeight_zero]
  have e1 := halfMap_image_cap 1
  have e2 := halfMap_image_plane (-1)
  simp only [signVal_one, signVal_neg_one, one_mul, neg_mul, Left.neg_nonpos_iff] at e1 e2
  rw [e1, e2]

theorem twoBallsMap_image_rMinus :
    twoBallsMap '' twoBalls.rMinus = {q | q.val 2 = cutHeight} ∪ cap (-1) := by
  show twoBallsMap '' (Sum.inl '' upperBall.rMinus ∪ Sum.inr '' lowerBall.rMinus) = _
  rw [image_union, twoBallsMap, image_image, image_image]
  simp only [Sum.elim_inl, Sum.elim_inr, upperBall, lowerBall, bandBall, bandHeight_zero,
    bandHeight_neg]
  have e1 := halfMap_image_plane 1
  have e2 := halfMap_image_cap (-1)
  simp only [signVal_one, signVal_neg_one, one_mul, neg_mul, le_neg] at e1 e2
  rw [e1, e2]

theorem contMDiffAt_sumElim_inl {f g : ClosedBall 3 → ClosedBall 3} {x : ClosedBall 3}
    (hf : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ f x) :
    ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ (Sum.elim f g) (Sum.inl x : ClosedBall 3 ⊕ ClosedBall 3) := by
  have h : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ (Sum.elim id (fun _ => x) :
      ClosedBall 3 ⊕ ClosedBall 3 → ClosedBall 3) (Sum.inl x) :=
    (contMDiff_id.sumElim contMDiff_const) _
  refine (hf.comp_of_eq h rfl).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_range_inl.mem_nhds (mem_range_self x)] with y hy
  obtain ⟨z, rfl⟩ := hy
  rfl

theorem contMDiffAt_sumElim_inr {f g : ClosedBall 3 → ClosedBall 3} {x : ClosedBall 3}
    (hf : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ g x) :
    ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ (Sum.elim f g) (Sum.inr x : ClosedBall 3 ⊕ ClosedBall 3) := by
  have h : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ (Sum.elim (fun _ => x) id :
      ClosedBall 3 ⊕ ClosedBall 3 → ClosedBall 3) (Sum.inr x) :=
    (contMDiff_const.sumElim contMDiff_id) _
  refine (hf.comp_of_eq h rfl).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_range_inr.mem_nhds (mem_range_self x)] with y hy
  obtain ⟨z, rfl⟩ := hy
  rfl

theorem isPositiveFrame_sumElim_inl (σ : ℤˣ) {g : ClosedBall 3 → ClosedBall 3} {x : ClosedBall 3}
    (hx : ‖x.val‖ < 1)
    {v : Fin 3 → TangentSpace (𝓡∂ 3) (Sum.inl x : ClosedBall 3 ⊕ ClosedBall 3)}
    (hv : IsPositiveFrame ((ClosedBall.orientation 3).sum (ClosedBall.orientation 3))
      (Sum.inl x) v) :
    IsPositiveFrame (ClosedBall.orientation 3) (halfMap σ x)
      fun k => mfderiv (𝓡∂ 3) (𝓡∂ 3) (Sum.elim (halfMap σ) g)
        (Sum.inl x : ClosedBall 3 ⊕ ClosedBall 3) (v k) := by
  have e : mfderiv (𝓡∂ 3) (𝓡∂ 3) (Sum.elim (halfMap σ) g)
      (Sum.inl x : ClosedBall 3 ⊕ ClosedBall 3) = mfderiv (𝓡∂ 3) (𝓡∂ 3) (halfMap σ) x := by
    rw [← Manifold.mfderiv_comp_inl, Sum.elim_comp_inl]
  rw [e]
  exact isPositiveFrame_halfMap σ hx hv

theorem isPositiveFrame_sumElim_inr (σ : ℤˣ) {g : ClosedBall 3 → ClosedBall 3} {x : ClosedBall 3}
    (hx : ‖x.val‖ < 1)
    {v : Fin 3 → TangentSpace (𝓡∂ 3) (Sum.inr x : ClosedBall 3 ⊕ ClosedBall 3)}
    (hv : IsPositiveFrame ((ClosedBall.orientation 3).sum (ClosedBall.orientation 3))
      (Sum.inr x) v) :
    IsPositiveFrame (ClosedBall.orientation 3) (halfMap σ x)
      fun k => mfderiv (𝓡∂ 3) (𝓡∂ 3) (Sum.elim g (halfMap σ))
        (Sum.inr x : ClosedBall 3 ⊕ ClosedBall 3) (v k) := by
  have e : mfderiv (𝓡∂ 3) (𝓡∂ 3) (Sum.elim g (halfMap σ))
      (Sum.inr x : ClosedBall 3 ⊕ ClosedBall 3) = mfderiv (𝓡∂ 3) (𝓡∂ 3) (halfMap σ) x := by
    rw [← Manifold.mfderiv_comp_inr, Sum.elim_comp_inr]
  rw [e]
  exact isPositiveFrame_halfMap σ hx hv

end Sutured.Test
