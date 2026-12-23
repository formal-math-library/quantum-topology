import Canon.Other.Proofs.Lemmas.Manifold.FourPuncturedSphere.HalfTurnClass
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FourPuncturedSphere.PictureFunctional
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FourPuncturedSphere.Step
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FourPuncturedSphere.TwistBasis
import Mathlib.Data.Matrix.Mul

/-!
# A half turn in the middle of the closures

For framed points between the heights `±2`, the brackets with the closures by two states form a
matrix. Turning the framed points by half a turn about two of the strands and resolving the
crossing above or below changes this matrix by the matrix of the half turn on the states.

## Main definitions

* `Canon.FourPuncturedSphere.midPart`: the straight middle of a closure;
* `Canon.FourPuncturedSphere.closureBrackets`: the matrix of brackets with the closures.

## Main results

* `Canon.FourPuncturedSphere.stepMatrix_mul_closureBrackets`: the effect of a half turn.
-/

noncomputable section

open Set Bundle Matrix
open scoped Manifold ContDiff Topology ComplexConjugate

namespace Canon.FourPuncturedSphere

open Skein Skein.PlanePicture Skein.FrameParity
open SpaceBracket (push moved support_moved)

/-- The middle of a closure: four vertical segments. -/
def midPart : Set ℂ := {w | w.re ∈ ({-1, 0, 1, 2} : Set ℝ) ∧ |w.im| ≤ 2}

/-- The pieces of a closure above the axis: the top and the straight middle above it. -/
theorem mem_topPieces (i : Fin 2) (w : ℂ) :
    w ∈ (⋃ b, topPiece i b '' Icc (-4) 4) ↔ w ∈ topPart i ∨ w ∈ midPart ∧ 0 ≤ w.im := by
  have e : ∀ v : ℂ, v + ((4 : ℝ) : ℂ) * Complex.I = v + 4 * Complex.I := fun v => by push_cast; rfl
  have hfar : ∀ b {u : ℝ}, 2 ≤ |u| → (stateCap i b u).im = -|u| := fun b u hu => by
    have := congrArg Complex.im (topPiece_far i b hu)
    simp [topPiece] at this
    linarith
  constructor
  · intro h
    obtain ⟨b, u, hu, rfl⟩ := mem_iUnion.1 h
    rcases lt_or_ge (-2) (stateCap i b u).im with h2 | h2
    · exact .inl ⟨stateCap i b u, ⟨mem_iUnion.2 ⟨b, mem_range_self u⟩, h2⟩, e _⟩
    have h4 : -4 ≤ (stateCap i b u).im := by
      rcases eq_or_lt_of_le (abs_le.2 hu) with h' | h'
      · rw [hfar b (by linarith)]; linarith
      · have := topPiece_im_pos i b h'
        simp [topPiece] at this
        linarith
    refine .inr ⟨⟨?_, ?_⟩, ?_⟩
    · simpa [topPiece] using stateCap_low (i := i) (b := b) (u := u) (by linarith)
    · simp [topPiece]; rw [abs_le]; constructor <;> linarith
    · simp [topPiece]; linarith
  · intro h
    obtain ⟨v, hv, rfl, h0⟩ : ∃ v ∈ upperState i, v + 4 * Complex.I = w ∧ -4 ≤ v.im := by
      rcases h with ⟨v, ⟨hv, hv'⟩, rfl⟩ | ⟨⟨hre, him⟩, h0⟩
      · exact ⟨v, hv, (e v).symm, by linarith [show -2 < v.im from hv']⟩
      · refine ⟨w - 4 * Complex.I, (mem_upperState_of_lt ?_).2 ?_, sub_add_cancel _ _, ?_⟩
        · simp; linarith [(abs_le.1 him).2]
        · simpa using hre
        · simp; linarith
    obtain ⟨b, u, rfl⟩ := mem_iUnion.1 hv
    refine mem_iUnion.2 ⟨b, u, ?_, rfl⟩
    by_contra hu
    rw [mem_Icc, ← abs_le, not_le] at hu
    rw [hfar b (by linarith)] at h0
    linarith

/-- A closure consists of a top, the middle and a bottom. -/
theorem closedState_eq (i j : Fin 2) :
    closedState i j = topPart i ∪ midPart ∪ conj '' topPart j := by
  ext w
  have hc : ∀ S : Set ℂ, w ∈ conj '' S ↔ conj w ∈ S := fun S =>
    ⟨by rintro ⟨v, hv, rfl⟩; rwa [Complex.conj_conj], fun h => ⟨_, h, Complex.conj_conj w⟩⟩
  have hm : conj w ∈ midPart ↔ w ∈ midPart := by simp [midPart]
  simp only [closedState, mem_union, hc, mem_topPieces, hm, Complex.conj_im]
  constructor
  · rintro ((h | ⟨h, -⟩) | h | ⟨h, -⟩)
    exacts [.inl (.inl h), .inl (.inr h), .inr h, .inl (.inr h)]
  · rintro ((h | h) | h)
    · exact .inl (.inl h)
    · rcases le_total 0 w.im with h0 | h0
      exacts [.inl (.inr ⟨h, h0⟩), .inr (.inr ⟨h, neg_nonneg.2 h0⟩)]
    · exact .inr (.inl h)

/-- A top lies high. -/
theorem le_im_of_mem_topPart {i : Fin 2} {w : ℂ} (hw : w ∈ topPart i) : 2 ≤ w.im := by
  obtain ⟨v, ⟨-, hv⟩, rfl⟩ := hw
  simp
  linarith [show -2 < v.im from hv]

/-- A turn after a turn that it undoes. -/
theorem flatTurn_comp_eq_id {c s t : ℝ} (h : ∀ z, turnPath c t (turnPath c s z) = z) :
    (flatTurn c t).toFun 1 ∘ (flatTurn c s).toFun 1 = id := funext fun x => by
  have hv : ∀ v : ℂ × ℝ, planeCoord (pictureEquiv v) = v.1 ∧ pictureEquiv v 2 = v.2 := fun v =>
    Prod.ext_iff.1 ((pictureEquiv_symm_apply _).symm.trans (pictureEquiv.symm_apply_apply v))
  simp only [Function.comp_apply, flatTurn, heightTurn_one_apply, (hv _).1, (hv _).2, h]
  rw [← pictureEquiv_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  rfl

/-- Half a turn about two of the points carries the middle to itself. -/
theorem push_flatTurn_midPart {c : ℝ} (hc : IsTurnCentre c) {t : ℝ}
    (ht : t = 1 / 2 ∨ t = -(1 / 2)) :
    push (flatTurn c t) '' (framedPoint '' midPart) = framedPoint '' midPart := by
  have hsub : ∀ {s : ℝ}, s = 1 / 2 ∨ s = -(1 / 2) →
      push (flatTurn c s) '' (framedPoint '' midPart) ⊆ framedPoint '' midPart := by
    rintro s hs _ ⟨_, ⟨w, ⟨hre, him⟩, rfl⟩, rfl⟩
    by_cases hp : ∃ side, w.re = c + cond side (1 / 2) (-(1 / 2))
    · obtain ⟨side, hside⟩ := hp
      have e : framedPoint w = ⟨pictureEquiv (pairPoint c side, w.im), normal⟩ := by
        refine TotalSpace.ext ?_ HEq.rfl
        ext k
        fin_cases k <;> simp [spacePoint, pairPoint, hside]
      have hu : circlePoint s = -1 := by
        rcases hs with rfl | rfl
        exacts [circlePoint_half, circlePoint_neg_half]
      rw [e, flatTurn, push_heightTurn_normal, pairPoint_half c side hu]
      refine ⟨⟨c + cond (!side) (1 / 2) (-(1 / 2)), w.im⟩, ⟨?_, him⟩, TotalSpace.ext ?_ HEq.rfl⟩
      · rcases hc with rfl | rfl <;> cases side <;> norm_num
      · ext k
        fin_cases k <;> simp [spacePoint, pairPoint]
    · push Not at hp
      have h1 := hp true
      have h2 := hp false
      rw [flatTurn, push_heightTurn_of_far _ ?_]
      · exact mem_image_of_mem _ ⟨hre, him⟩
      rw [show planeCoord (framedPoint w).proj - (c : ℂ) = ((w.re - c : ℝ) : ℂ) by
        apply Complex.ext <;> simp [planeCoord_apply, spacePoint], Complex.norm_real,
        Real.norm_eq_abs]
      simp only [mem_insert_iff, mem_singleton_iff] at hre
      rcases hc with rfl | rfl <;> rcases hre with h | h | h | h <;>
        first
          | (refine absurd ?_ h1; norm_num [h]; done) | (refine absurd ?_ h2; norm_num [h]; done)
          | norm_num [h]
  refine (hsub ht).antisymm fun p hp => ⟨push (flatTurn c (-t)) p,
    hsub (by rcases ht with rfl | rfl <;> simp) (mem_image_of_mem _ hp), ?_⟩
  refine push_push_eq_self (flatTurn_comp_eq_id ?_) p
  rcases ht with rfl | rfl
  exacts [turnPath_half_neg c, by rw [neg_neg]; exact turnPath_neg_half c]

/-- The first turn undone by the second. -/
theorem push_flatTurn_neg_half (c : ℝ) (S : Set (TangentBundle (𝓡 3) E3)) :
    push (flatTurn c (-(1 / 2))) '' (push (flatTurn c (1 / 2)) '' S) = S := by
  rw [image_image]
  exact (image_congr fun p _ => push_push_eq_self
    (flatTurn_comp_eq_id (turnPath_neg_half c)) p).trans (image_id' S)

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- The brackets of framed points closed by the states. -/
def closureBrackets (X : Set (TangentBundle (𝓡 3) E3)) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j => setBracket A (X ∪ framedPoint '' closedState i j)

/-- The entries of the half turn matrix: the resolutions in front of the state `i`. -/
theorem stepMatrix_apply (b : Bool) (i k : Fin 2) :
    stepMatrix A b i k =
      (if k = cond b 1 0 then
        (A : R) * if i = cond b 1 0 then -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) else 1 else 0) +
      if k = i then (↑A⁻¹ : R) else 0 := by
  have h : (A : R) * ↑A⁻¹ = 1 := A.mul_inv
  cases b <;> fin_cases i <;> fin_cases k <;> simp [stepMatrix] <;>
    linear_combination (↑A⁻¹ : R) * h

/-- **A half turn in the middle of the closures.** -/
theorem stepMatrix_mul_closureBrackets (b : Bool) {X : Set (TangentBundle (𝓡 3) E3)}
    (hX : ∀ p ∈ X, |p.proj 2| ≤ 2)
    (hex : ∀ i j, ∃ L : FramedLink (𝓡 3) E3, L.support = X ∪ framedPoint '' closedState i j)
    (hex' : ∀ i j, ∃ L : FramedLink (𝓡 3) E3, L.support =
      push (flatTurn (twistCentre b) (1 / 2)) '' X ∪ framedPoint '' closedState i j) :
    stepMatrix A b * closureBrackets A (push (flatTurn (twistCentre b) (1 / 2)) '' X) =
      closureBrackets A X * (stepMatrix A b)ᵀ := by
  set d : Fin 2 := cond b 1 0 with hd
  have hcd : capCentre d 0 = twistCentre b := by cases b <;> simp [d, capCentre, twistCentre]
  set c := twistCentre b
  set h := push (flatTurn c (1 / 2))
  set g := push (flatTurn c (-(1 / 2)))
  set Mi := framedPoint '' midPart
  set Bo : Fin 2 → Set (TangentBundle (𝓡 3) E3) := fun j => framedPoint '' (conj '' topPart j)
  set To : Fin 2 → Set (TangentBundle (𝓡 3) E3) := fun i => framedPoint '' topPart i
  have hc := isTurnCentre_twistCentre b
  have hproj : ∀ {s : ℝ} {p : TangentBundle (𝓡 3) E3},
      (push (flatTurn c s) p).proj 2 = p.proj 2 := fun {s p} => by
    rw [SpaceBracket.proj_push, flatTurn, heightTurn_apply_two]
  have hMi : ∀ p ∈ Mi, |p.proj 2| ≤ 2 := by
    rintro _ ⟨w, hw, rfl⟩
    simpa [spacePoint] using hw.2
  have hTo : ∀ i, ∀ p ∈ To i, 2 ≤ p.proj 2 := fun i => by
    rintro _ ⟨w, hw, rfl⟩
    simpa [spacePoint] using le_im_of_mem_topPart hw
  have hBo : ∀ i, ∀ p ∈ Bo i, p.proj 2 ≤ -2 := fun i => by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    simpa [spacePoint, Complex.conj_im] using le_im_of_mem_topPart hw
  have hsplit : ∀ i j, framedPoint '' closedState i j = To i ∪ Mi ∪ Bo j := fun i j => by
    rw [closedState_eq, image_union, image_union]
  set P : Matrix (Fin 2) (Fin 2) R :=
    Matrix.of fun k j => setBracket A (h '' X ∪ Mi ∪ h '' Bo j ∪ To k)
  have hval : ∀ {S : Set (TangentBundle (𝓡 3) E3)} {L : FramedLink (𝓡 3) E3}, L.support = S →
      SpaceBracket.spaceBracket A (SkeinModule.mk (standardOrientation 3) R A L) =
        setBracket A S := fun hL => (setBracket_eq A hL).symm
  have top : ∀ i j, closureBrackets A X i j = ∑ k, stepMatrix A b i k * P k j := fun i j => by
    obtain ⟨L, hL⟩ := hex i j
    obtain ⟨Ld, Li, h1, h2, hmk⟩ := exists_step_top (A := A) d i (R := X ∪ Mi ∪ Bo j)
      (by
        rintro p ((hp | hp) | hp)
        exacts [(abs_le.1 (hX p hp)).2, (abs_le.1 (hMi p hp)).2, by linarith [hBo j p hp]])
      (L := L) (by rw [hL, hsplit]; ac_rfl)
    have e : push (flatTurn (capCentre d 0) (1 / 2)) '' (X ∪ Mi ∪ Bo j) =
        h '' X ∪ Mi ∪ h '' Bo j := by
      rw [hcd, image_union, image_union, push_flatTurn_midPart hc (.inl rfl)]
    rw [e] at h1 h2
    show setBracket A (X ∪ framedPoint '' closedState i j) = _
    rw [← hval hL, hmk, map_add, map_smul, map_smul, hval h1, hval h2, smul_eq_mul, smul_eq_mul]
    simp only [P, Matrix.of_apply, stepMatrix_apply, ← hd, To, add_mul, ite_mul, zero_mul,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have low : ∀ k l, closureBrackets A (h '' X) k l = ∑ m, P k m * stepMatrix A b l m :=
      fun k l => by
    obtain ⟨L, hL⟩ := hex' k l
    obtain ⟨Ld, Lj, h1, h2, hmk⟩ := exists_step_bottom (A := A) d l (R := h '' X ∪ Mi ∪ To k)
      (by
        rintro p ((⟨q, hq, rfl⟩ | hp) | hp)
        exacts [by rw [hproj]; exact (abs_le.1 (hX q hq)).1, (abs_le.1 (hMi p hp)).1,
          by linarith [hTo k p hp]])
      (L := L) (by rw [hL, hsplit]; simp only [Bo, To]; ac_rfl)
    have e : push (flatTurn (capCentre d 0) (-(1 / 2))) '' (h '' X ∪ Mi ∪ To k) =
        X ∪ Mi ∪ g '' To k := by
      rw [hcd, image_union, image_union, push_flatTurn_midPart hc (.inr rfl),
        push_flatTurn_neg_half]
    rw [e] at h1 h2
    have hP : ∀ m, P k m = setBracket A (X ∪ Mi ∪ g '' To k ∪ Bo m) := fun m => by
      show setBracket A _ = _
      rw [← setBracket_push A (flatTurn c (-(1 / 2))), image_union, image_union, image_union,
        push_flatTurn_midPart hc (.inr rfl), push_flatTurn_neg_half, push_flatTurn_neg_half]
      congr 1
      simp only [g, Mi]
      ac_rfl
    show setBracket A (h '' X ∪ framedPoint '' closedState k l) = _
    rw [← hval hL, hmk, map_add, map_smul, map_smul, hval h1, hval h2, smul_eq_mul, smul_eq_mul]
    simp only [stepMatrix_apply, ← hd, hP, Bo, mul_add, mul_ite, mul_zero,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    split_ifs <;> ring
  have e1 : closureBrackets A X = stepMatrix A b * P := by
    ext i j
    rw [top, Matrix.mul_apply]
  have e2 : closureBrackets A (h '' X) = P * (stepMatrix A b)ᵀ := by
    ext k l
    rw [low, Matrix.mul_apply]
    rfl
  rw [e1, e2, mul_assoc]

end Canon.FourPuncturedSphere

end
