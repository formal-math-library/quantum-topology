/-
The imaginary part of the Rogers sum of a gluing as a sum of Bloch–Wigner values.
-/
import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.SixOne.SaddleValue
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.ChainVolume.SignedVolume
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Dilogarithm.Classical
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.ClassCertificate

/-!
# The volume as the imaginary part of the Rogers sum of a gluing

The imaginary part of the Rogers value of a flattening is the Bloch–Wigner value of the shape and
half an alternating form in the two log-parameters.  That form is an alternating sum over the four
faces of a function of their logarithms, so in a gluing with an order and logarithms that agree on
glued faces it drops out of the signed sum, which is then the volume of the tetrahedra.

## Main results

* `VolumeConjecture.Expansion.im_rogersTerm`
* `VolumeConjecture.Expansion.im_sum_cellSign_rogersTerm`
* `VolumeConjecture.Expansion.GluingData.im_sum_rogersTerm`: for certified data, the sum of the
  Bloch–Wigner values of the shapes.
* `VolumeConjecture.Expansion.GluingData.two_pi_mul_re_rate`
-/

noncomputable section

open Complex
open scoped Real

namespace VolumeConjecture.Expansion

open Canon (IdealGluing blochWigner idealVolume)
open Canon.IdealTetrahedron

/-- Off the real axis the imaginary part of the dilogarithm is the Bloch–Wigner value less
`log |z| arg (1 - z)`. -/
theorem im_dilog {z : ℂ} (hz : z.im ≠ 0) :
    (dilog z).im = blochWigner z - Real.log ‖z‖ * (1 - z).arg := by
  have hz0 : z ≠ 0 := fun h => hz (by simp [h])
  have hπ := Real.pi_pos
  have hne : z.arg ≠ 0 := fun h => hz (arg_eq_zero_iff.1 h).2
  have hneπ : z.arg ≠ π := fun h => hz (arg_eq_pi_iff.1 h).2
  obtain ⟨k, hk⟩ : ∃ k : ℤ, 0 < z.arg / (2 * π) + k ∧ z.arg / (2 * π) + k < 1 ∧
      z.arg / (2 * π) + k ≠ 1 / 2 := by
    have h1 := neg_pi_lt_arg z
    have h2 := lt_of_le_of_ne z.arg_le_pi hneπ
    rcases lt_or_gt_of_ne hne with h | h
    · refine ⟨1, ?_, ?_, fun e => ?_⟩ <;> push_cast at * <;> field_simp at * <;> linarith
    · refine ⟨0, ?_, ?_, fun e => ?_⟩ <;> push_cast at * <;> field_simp at * <;> linarith
  set t : ℂ := log z / (2 * π * I) + k with ht
  have htre : t.re = z.arg / (2 * π) + k := by
    simp [ht, div_re, normSq, log_im, log_re]
    field_simp
  have htim : t.im = -Real.log ‖z‖ / (2 * π) := by
    simp [ht, div_im, normSq, log_im, log_re]
    field_simp
  have hexp : exp (2 * π * I * t) = z := by
    rw [ht, mul_add, exp_add, mul_div_cancel₀ _ (by simp [Real.pi_ne_zero]), exp_log hz0,
      mul_comm _ (k : ℂ), exp_int_mul_two_pi_mul_I, mul_one]
  have hs : t ∈ Canon.FiveTwo.strip := ⟨by rw [htre]; exact hk.1, by rw [htre]; exact hk.2.1⟩
  have h := Canon.SixOne.two_pi_mul_re_dilog hs (by rw [htre]; exact hk.2.2)
  have hl : (Canon.FiveTwo.logTerm t).im = (1 - z).arg := by
    rw [Canon.FiveTwo.logTerm, hexp, log_im]
  rw [hl, hexp, dilog_half, htim] at h
  rw [← hexp, ← two_pi_I_mul_dilog hs.1 hs.2, hexp]
  simp at h ⊢
  field_simp at h
  linarith

/-- An alternating form of two complex numbers. -/
def wedge (a b : ℂ) : ℝ :=
  a.re * b.im - a.im * b.re

/-- **The imaginary part of the Rogers value of a flattening.** -/
theorem im_rogersTerm (F : FlattenedBloch.Flattening) (hz : F.z.1.im ≠ 0) :
    (rogersTerm F).im = blochWigner F.z.1 + wedge (F.logParam 0) (F.logParam 1) / 2 := by
  simp [rogersTerm, wedge, FlattenedBloch.Flattening.logParam, im_dilog hz, pow_two, log_re,
    log_im]
  ring

/-- The alternating form of the log-parameters, face by face. -/
theorem wedge_eq_sum_faces (l : Fin 4 → Fin 4 → ℂ) :
    wedge (l 0 3 + l 1 2 - l 0 2 - l 1 3) (l 0 2 + l 1 3 - l 0 1 - l 2 3) =
      ∑ a : Fin 4, (-1) ^ (a : ℕ) * (wedge (facePairs l a 0) (facePairs l a 1) +
        wedge (facePairs l a 1) (facePairs l a 2) + wedge (facePairs l a 2) (facePairs l a 0)) := by
  simp [Fin.sum_univ_four, facePairs, Fin.succAbove, wedge]
  ring

/-- The shape in terms of the determinants is fixed by the log-parameters. -/
theorem shape_eq_of_logParam {F G : FlattenedBloch.Flattening}
    (h₀ : F.logParam 0 = G.logParam 0) (h₁ : F.logParam 1 = G.logParam 1) : F.z.1 = G.z.1 := by
  have hsq : ∀ {x : ℂ} (k : ℤ), x ≠ 0 → exp (2 * (log x + k * π * I)) = x ^ 2 := fun k hx => by
    rw [mul_add, exp_add, ← mul_assoc, ← mul_assoc, mul_comm (2 : ℂ) (k : ℂ), mul_assoc (k : ℂ),
      mul_assoc (k : ℂ), exp_int_mul_two_pi_mul_I, mul_one, two_mul, exp_add, exp_log hx, sq]
  have h1 : ∀ H : FlattenedBloch.Flattening, (1 : ℂ) - H.z.1 ≠ 0 := fun H =>
    sub_ne_zero.2 H.z.2.2.symm
  simp only [FlattenedBloch.Flattening.logParam, Matrix.cons_val_zero, Matrix.cons_val_one]
    at h₀ h₁
  have e0 := congrArg (fun t => exp (2 * t)) h₀
  have e1 := congrArg (fun t => exp (2 * t)) (show log (1 - F.z.1) + ((-F.q : ℤ) : ℂ) * π * I =
    log (1 - G.z.1) + ((-G.q : ℤ) : ℂ) * π * I by push_cast; linear_combination -h₁)
  simp only [hsq _ F.z.2.1, hsq _ G.z.2.1] at e0
  simp only [hsq _ (h1 F), hsq _ (h1 G)] at e1
  linear_combination (1 / 2 : ℂ) * e0 - (1 / 2 : ℂ) * e1

variable {v : Fin 4 → Fin 2 → ℂ}

/-- The sign of four vectors times their ideal volume does not depend on their order. -/
theorem sign_cellDet_mul_idealVolume_comp (σ : Equiv.Perm (Fin 4)) :
    ((SignType.sign (cellDet (v ∘ σ)) : ℤ) : ℝ) * idealVolume (v ∘ σ) =
      ((SignType.sign (cellDet v) : ℤ) : ℝ) * idealVolume v := by
  have hd : cellDet (v ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℝ) * cellDet v := by
    rw [cellDet, cellDet, ← Matrix.det_permute]
    rfl
  have hi : idealVolume (v ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℝ) * idealVolume v := by
    rw [idealVolume_eq_straightVolume, idealVolume_eq_straightVolume,
      ← Canon.UpperHalfSpace3.straightVolume_comp_perm]
    rfl
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
    simp [hd, hi, h, Left.sign_neg]

/-- The signed Bloch–Wigner value at the shape of an ordered tetrahedron. -/
theorem cellSign_mul_blochWigner_shape (hv : IsIndependent v) :
    (cellSign v : ℝ) * blochWigner
        (vecDet (v 0) (v 3) * vecDet (v 1) (v 2) / (vecDet (v 0) (v 2) * vecDet (v 1) (v 3))) =
      ((SignType.sign (cellDet v) : ℤ) : ℝ) * idealVolume v := by
  have hs := sign_cellDet hv
  have hne : (crossRatio (v 0) (v 1) (v 2) (v 3)).im ≠ 0 := fun h => by
    rw [h, sign_zero, sign_eq_zero_iff] at hs
    exact cellDet_ne_zero hv hs
  have e : vecDet (v 0) (v 3) * vecDet (v 1) (v 2) / (vecDet (v 0) (v 2) * vecDet (v 1) (v 3)) =
      (crossRatio (v 0) (v 1) (v 2) (v 3))⁻¹ := by
    rw [crossRatio, inv_div, mul_comm (vecDet (v 1) (v 2))]
  rw [e, Canon.blochWigner_inv (fun h => hne (by simp [h])) (fun h => hne (by simp [h])),
    cellSign_eq_neg_sign_im_crossRatio hv, hs, idealVolume]
  push_cast
  ring

variable {ι : Type*} [Fintype ι] {D : IdealGluing ι} {ord : ι → Equiv.Perm (Fin 4)}

/-- **The imaginary part of the signed Rogers sum of a gluing.** -/
theorem im_sum_cellSign_rogersTerm (hD : D.IsMatched) (hord : IsVertexOrder D ord)
    {l : ι → Fin 4 → Fin 4 → ℂ}
    (hl : ∀ t a b, a < b → exp (2 * l t a b) =
      vecDet (orderedVertices D ord t a) (orderedVertices D ord t b) ^ 2)
    (hlglue : ∀ f, facePairs (l f.1) f.2 =
      facePairs (l (orderedPair D ord f).1) (orderedPair D ord f).2)
    {F : ι → FlattenedBloch.Flattening}
    (h₀ : ∀ t, (F t).logParam 0 = l t 0 3 + l t 1 2 - l t 0 2 - l t 1 3)
    (h₁ : ∀ t, (F t).logParam 1 = l t 0 2 + l t 1 3 - l t 0 1 - l t 2 3) :
    (∑ t, (cellSign (orderedVertices D ord t) : ℂ) * rogersTerm (F t)).im =
      ∑ t, ((SignType.sign (cellDet (D.vertex t)) : ℤ) : ℝ) * idealVolume (D.vertex t) := by
  obtain ⟨G, hG⟩ := exists_flattening_orderedVertices hD hl
  have hz : ∀ t, (F t).z.1 = _ := fun t => (shape_eq_of_logParam
    ((h₀ t).trans (hG t).1.symm) ((h₁ t).trans (hG t).2.1.symm)).trans (hG t).2.2
  have hne : ∀ t, (F t).z.1.im ≠ 0 := fun t h => by
    have hv := isIndependent_orderedVertices hD ord t
    have hs := sign_cellDet hv
    rw [hz] at h
    have : (crossRatio (orderedVertices D ord t 0) (orderedVertices D ord t 1)
        (orderedVertices D ord t 2) (orderedVertices D ord t 3)).im = 0 := by
      rw [crossRatio, ← inv_div, inv_im, mul_comm (vecDet (orderedVertices D ord t 1)
        (orderedVertices D ord t 2)), h]
      simp
    rw [this, sign_zero, sign_eq_zero_iff] at hs
    exact cellDet_ne_zero hv hs
  let φ : ι × Fin 4 → ℝ := fun f => (cellSign (orderedVertices D ord f.1) : ℝ) *
    ((-1) ^ (f.2 : ℕ) * (wedge (facePairs (l f.1) f.2 0) (facePairs (l f.1) f.2 1) +
      wedge (facePairs (l f.1) f.2 1) (facePairs (l f.1) f.2 2) +
        wedge (facePairs (l f.1) f.2 2) (facePairs (l f.1) f.2 0)))
  have hφ : ∑ f, φ f = 0 := by
    have key : ∀ f, φ (orderedPair D ord f) = -φ f := fun f => by
      have hs := congrArg (Int.cast : ℤ → ℝ) (hord.sign_orderedPair hD f)
      push_cast at hs
      simp only [φ, ← hlglue f, ← mul_assoc, hs, neg_mul]
    have := (Fintype.sum_equiv (IsVertexOrder.involutive_orderedPair (ord := ord) hD).toPerm
      (fun f => φ (orderedPair D ord f)) φ fun f => rfl).symm
    simp only [key, Finset.sum_neg_distrib] at this
    linarith
  have hterm : ∀ t, ((cellSign (orderedVertices D ord t) : ℂ) * rogersTerm (F t)).im =
      ((SignType.sign (cellDet (D.vertex t)) : ℤ) : ℝ) * idealVolume (D.vertex t) +
        (∑ a, φ (t, a)) / 2 := fun t => by
    rw [show ((cellSign (orderedVertices D ord t) : ℂ) * rogersTerm (F t)).im =
      (cellSign (orderedVertices D ord t) : ℝ) * (rogersTerm (F t)).im by simp,
      im_rogersTerm _ (hne t), h₀, h₁, wedge_eq_sum_faces, mul_add, hz,
      cellSign_mul_blochWigner_shape (isIndependent_orderedVertices hD ord t)]
    simp only [φ, ← Finset.mul_sum]
    rw [orderedVertices, sign_cellDet_mul_idealVolume_comp]
    ring
  rw [Complex.im_sum, Finset.sum_congr rfl fun t _ => hterm t, Finset.sum_add_distrib,
    ← Finset.sum_div, ← Fintype.sum_prod_type, hφ, zero_div, add_zero]

namespace GluingData

variable {n : ℕ} {G : GluingData n} {u : ℂ} {rank : Fin n → Fin 4 → Fin 4}
  {positive : Fin n → Bool}

/-- **In certified data the imaginary part of the signed Rogers sum is the volume.** -/
theorem im_sum_rogersTerm (hV : G.IsValid) (hu : G.root.IsRoot u)
    (ho : G.orderTest rank positive = true) {F : Fin n → FlattenedBloch.Flattening}
    (hF : ∀ i,
      let l := halfLogDet (orderedVertices (G.gluing u) (fun i => (rankPerm rank i).symm) i)
      (F i).logParam 0 = l 0 3 + l 1 2 - l 0 2 - l 1 3 ∧
        (F i).logParam 1 = l 0 2 + l 1 3 - l 0 1 - l 2 3) :
    (∑ i, (if positive i then -1 else 1 : ℂ) * rogersTerm (F i)).im =
      ∑ i, blochWigner (G.shape u i) := by
  set ord : Fin n → Equiv.Perm (Fin 4) := fun i => (rankPerm rank i).symm
  have hD := hV.isMatched hu
  have hord : IsVertexOrder (G.gluing u) ord := isVertexOrder_gluing ho
  have hε : ∀ i, (if positive i then -1 else 1 : ℂ) =
      (cellSign (orderedVertices (G.gluing u) ord i) : ℂ) := fun i => by
    rw [cellSign_gluing hV hu ho i]
    split_ifs <;> simp
  simp only [hε]
  rw [im_sum_cellSign_rogersTerm hD hord
    (fun t a b hab => exp_two_mul_halfLogDet (isIndependent_orderedVertices hD ord t) hab.ne)
    (facePairs_halfLogDet hord fun i a b hb => hV.mulVec_vertex hu i a b hb)
    (fun t => (hF t).1) fun t => (hF t).2]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc := IsValid.crossRatio_shape hu i
  rw [← sign_cellDet_mul_idealVolume_comp (G.shapeFlag i).2,
    sign_cellDet (v := (G.gluing u).vertex i ∘ (G.shapeFlag i).2)
      ((hD.independent i).comp _ (G.shapeFlag i).2.injective), idealVolume]
  simp only [Function.comp_apply]
  rw [hc, sign_pos (hV.im_shape_pos hu i)]
  simp

/-- A rate with the signed Rogers sum as value has the volume as real part. -/
theorem two_pi_mul_re_rate (hV : G.IsValid) (hu : G.root.IsRoot u)
    (ho : G.orderTest rank positive = true) {F : Fin n → FlattenedBloch.Flattening}
    (hF : ∀ i,
      let l := halfLogDet (orderedVertices (G.gluing u) (fun i => (rankPerm rank i).symm) i)
      (F i).logParam 0 = l 0 3 + l 1 2 - l 0 2 - l 1 3 ∧
        (F i).logParam 1 = l 0 2 + l 1 3 - l 0 1 - l 2 3) {ς : ℂ} {k : ℤ}
    (hrate : 2 * π * I * ς =
      (∑ i, (if positive i then -1 else 1 : ℂ) * rogersTerm (F i)) + k * (π : ℂ) ^ 2) :
    2 * π * ς.re = ∑ i, blochWigner (G.shape u i) := by
  rw [← im_sum_rogersTerm hV hu ho hF]
  have h := congrArg Complex.im hrate
  simp [pow_two] at h ⊢
  linarith

end GluingData

end VolumeConjecture.Expansion

end
