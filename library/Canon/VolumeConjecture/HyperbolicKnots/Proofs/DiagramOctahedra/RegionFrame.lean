import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DiagramOctahedra.RegionSolution
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.RepresentationVolume.NormalForm

/-!
# The frames of a representation of the group of a diagram

In a representation of the group of a diagram with unipotent meridians every arc has a frame in
which the matrices of the two regions beside it have their normal form.  The changes of frame at the
corners of a crossing depend on one number of the crossing and on the traces of the regions.

## Main definitions and results

* `KashaevVolumeConjecture.DiagramOctahedra.IsRegionFrame`
* `KashaevVolumeConjecture.DiagramOctahedra.exists_isRegionFrame`
* `KashaevVolumeConjecture.DiagramOctahedra.IsRegionFrame.exists_change_eq`
-/

noncomputable section

open Diagram Diagram.PD Matrix Hyperbolic Knot
open Jorgensen (trace_conj)
open scoped MatrixGroups OnePoint

namespace KashaevVolumeConjecture.DiagramOctahedra

/-- A matrix that moves a point has the normal form of a region in a frame at this point. -/
theorem exists_eq_conj_regionMatrix {Y : SL(2, ℂ)} {q : OnePoint ℂ}
    (h : moebiusAtInfinity Y q ≠ q) :
    ∃ M : SL(2, ℂ), moebiusAtInfinity M ∞ = q ∧ Y = M * regionMatrix (Matrix.trace Y.1) * M⁻¹ := by
  obtain ⟨G, rfl⟩ := exists_moebiusAtInfinity_infty_eq q
  obtain ⟨g, rfl⟩ : ∃ g, G * g * G⁻¹ = Y := ⟨G⁻¹ * Y * G, by group⟩
  have h1 : g 1 0 ≠ 0 := fun h1 => h (by
    rw [← moebiusAtInfinity_mul, inv_mul_cancel_right, moebiusAtInfinity_mul,
      (Kleinian.moebiusAtInfinity_infty_iff g).2 h1])
  obtain ⟨l, hl⟩ := IsAlgClosed.exists_pow_nat_eq (g 1 0)⁻¹ two_pos
  have hl0 : l ≠ 0 := fun h2 => inv_ne_zero h1 (by rw [← hl, h2]; simp)
  have hl' : g 1 0 * l ^ 2 = 1 := by rw [hl, mul_inv_cancel₀ h1]
  let U : SL(2, ℂ) := ⟨!![l, -(g 1 1 * l); 0, l⁻¹], by simp [det_fin_two, hl0]⟩
  have hU : g * U = U * regionMatrix (g 0 0 + g 1 1) := by
    have hd := g.2
    rw [det_fin_two] at hd
    refine Subtype.ext (show g.1 * !![l, -(g 1 1 * l); 0, l⁻¹] =
      !![l, -(g 1 1 * l); 0, l⁻¹] * !![g 0 0 + g 1 1, -1; 1, 0] from ?_)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp
    · ring
    · linear_combination (- l ^ 2) * hd - g 0 1 * hl'
    · linear_combination hl'
    · linear_combination (-g 1 1) * hl'
  refine ⟨G * U, ?_, ?_⟩
  · rw [moebiusAtInfinity_mul, (Kleinian.moebiusAtInfinity_infty_iff U).2 rfl]
  · rw [trace_conj, trace_fin_two, mul_assoc G U, ← hU]
    group

/-- Two matrices that differ by a unipotent one have the normal form in one frame. -/
theorem exists_eq_conj_regionMatrix_pair {Y Y' : SL(2, ℂ)} {q : OnePoint ℂ}
    (h : moebiusAtInfinity Y q ≠ q) (hq : moebiusAtInfinity (Y * Y'⁻¹) q = q)
    (ht : Matrix.trace (Y * Y'⁻¹).1 = 2) :
    ∃ M : SL(2, ℂ), moebiusAtInfinity M ∞ = q ∧ Y = M * regionMatrix (Matrix.trace Y.1) * M⁻¹ ∧
      Y' = M * regionMatrix (Matrix.trace Y'.1) * M⁻¹ := by
  obtain ⟨M, rfl, hM⟩ := exists_eq_conj_regionMatrix h
  refine ⟨M, rfl, hM, ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g, M * g * M⁻¹ = Y' := ⟨M⁻¹ * Y' * M, by group⟩
  rw [trace_conj, trace_fin_two]
  generalize Matrix.trace Y.1 = t at hM
  subst hM
  have h1 : M * regionMatrix t * M⁻¹ * (M * g * M⁻¹)⁻¹ = M * (regionMatrix t * g⁻¹) * M⁻¹ := by
    group
  have h2 : (regionMatrix t * g⁻¹).1 =
      !![t * g 1 1 + g 1 0, -(t * g 0 1) - g 0 0; g 1 1, -g 0 1] := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, adjugate_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [regionMatrix, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  rw [h1, trace_conj, h2, trace_fin_two_of] at ht
  have h3 : g 1 1 = 0 := by
    rw [h1] at hq
    have h4 : moebiusAtInfinity (regionMatrix t * g⁻¹) ∞ = ∞ := by
      simpa [moebiusAtInfinity, mul_smul] using hq
    simpa [h2] using (Kleinian.moebiusAtInfinity_infty_iff _).1 h4
  have hd := g.2
  rw [det_fin_two, h3] at hd
  rw [h3] at ht
  have h4 : g 1 0 = 1 := by
    rw [← sub_eq_zero, ← sq_eq_zero_iff]
    linear_combination g 1 0 * ht - hd
  have h5 : g 0 1 = -1 := by linear_combination h4 - ht
  have h6 : g = regionMatrix (g 0 0 + g 1 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [regionMatrix, h3, h4, h5]
  rw [← h6]

/-- A matrix that commutes with the matrix of a region is a combination of it and `1`. -/
theorem apply_of_mul_regionMatrix {g : SL(2, ℂ)} {t : ℂ}
    (h : g * regionMatrix t = regionMatrix t * g) :
    g 0 1 = -g 1 0 ∧ g 0 0 = g 1 1 + t * g 1 0 := by
  have h1 : g.1 * !![t, -1; 1, 0] = !![t, -1; 1, 0] * g.1 := congrArg Subtype.val h
  have h2 := congrFun (congrFun h1 1) 1
  have h3 := congrFun (congrFun h1 1) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h2 h3
  exact ⟨h2.symm, by linear_combination -h3⟩

/-- The number of the crossing, read from the change of frame at one of its corners. -/
def cornerNumber (b : Bool) (g : SL(2, ℂ)) : ℂ := bif b then g 1 0 / g 0 0 else -(g 1 0 / g 1 1)

/-- A matrix that commutes with the matrix of a region is a change of frame at a corner. -/
theorem eq_smul_cornerMatrix {g : SL(2, ℂ)} {t : ℂ} (h : g * regionMatrix t = regionMatrix t * g)
    {b : Bool} (h0 : (bif b then g 0 0 else g 1 1) ≠ 0) :
    g.1 = (-bif b then g 0 0 else g 1 1) • cornerMatrix b (cornerNumber b g) t := by
  obtain ⟨h1, h2⟩ := apply_of_mul_regionMatrix h
  cases b
  · simp only [cond_false] at h0 ⊢
    ext i j
    fin_cases i <;> fin_cases j <;> simp [cornerMatrix, cornerNumber] <;> field_simp
    · rw [h2]; ring
    · rw [h1]
  · simp only [cond_true] at h0 ⊢
    ext i j
    fin_cases i <;> fin_cases j <;> simp [cornerMatrix, cornerNumber] <;> field_simp
    · rw [h1]
    · rw [h2]; ring

/-- The matrices that take `0` to a given number. -/
theorem moebiusAtInfinity_zero_eq_iff {g : SL(2, ℂ)} {w : ℂ} :
    moebiusAtInfinity g (0 : ℂ) = w ↔ g 1 1 ≠ 0 ∧ g 0 1 = w * g 1 1 := by
  rw [moebiusAtInfinity, Kleinian.toGL_smul_coe, mul_zero, mul_zero, zero_add, zero_add]
  split_ifs with h
  · simp [h]
  · rw [OnePoint.coe_eq_coe, div_eq_iff h]
    exact (and_iff_right h).symm

/-- The matrices that take `∞` to a given number. -/
theorem moebiusAtInfinity_infty_eq_iff {g : SL(2, ℂ)} {w : ℂ} :
    moebiusAtInfinity g ∞ = w ↔ g 1 0 ≠ 0 ∧ g 0 0 = w * g 1 0 := by
  rw [moebiusAtInfinity, Kleinian.toGL_smul_infty]
  split_ifs with h
  · simp [h]
  · rw [OnePoint.coe_eq_coe, div_eq_iff h]
    exact (and_iff_right h).symm

/-- Two corners beside each other have the same number. -/
theorem cornerNumber_eq {b : Bool} {g g' : SL(2, ℂ)} {t t' : ℂ}
    (h : g * regionMatrix t = regionMatrix t * g) (h' : g' * regionMatrix t' = regionMatrix t' * g')
    (h0 : (bif b then g 0 0 else g 1 1) ≠ 0) (h0' : (bif b then g' 1 1 else g' 0 0) ≠ 0)
    (hp : moebiusAtInfinity (g * g') (bif b then ((0 : ℂ) : OnePoint ℂ) else ∞) =
      bif b then ((0 : ℂ) : OnePoint ℂ) else ∞) :
    cornerNumber (!b) g' = cornerNumber b g := by
  have hmul : ∀ i j, (g * g') i j = g i 0 * g' 0 j + g i 1 * g' 1 j := fun i j => by
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  cases b
  · have h1 := (Kleinian.moebiusAtInfinity_infty_iff _).1 hp
    simp only [cornerNumber, Bool.not_false, cond_false, cond_true] at h0 h0' ⊢
    rw [hmul] at h1
    field_simp
    linear_combination h1
  · have h1 : (g * g') 0 1 = 0 := by simpa using (moebiusAtInfinity_zero_eq_iff.1 hp).2
    simp only [cornerNumber, Bool.not_true, cond_false, cond_true] at h0 h0' ⊢
    rw [hmul, (apply_of_mul_regionMatrix h).1, (apply_of_mul_regionMatrix h').1] at h1
    field_simp
    linear_combination h1

/-- The matrix of a region takes `0` to `∞`. -/
theorem moebiusAtInfinity_conj_regionMatrix (M : SL(2, ℂ)) (t : ℂ) :
    moebiusAtInfinity (M * regionMatrix t * M⁻¹) (moebiusAtInfinity M (0 : ℂ)) =
      moebiusAtInfinity M ∞ := by
  rw [← moebiusAtInfinity_mul, inv_mul_cancel_right, moebiusAtInfinity_mul]
  congr 1
  rw [moebiusAtInfinity, Kleinian.toGL_smul_coe]
  simp [regionMatrix]

variable {P : PD} {d₀ : P.Dart}

/-- The element of the base region is trivial. -/
theorem of_eq_one {d : P.Dart} (h : P.nextCorner.SameCycle d₀ d) : DehnGroup.of P d₀ d = 1 :=
  (apply_eq_of_sameCycle (fun y _ => DehnGroup.of_nextCorner P d₀ y) h).trans
    (DehnGroup.of_base P d₀)

/-- Frames on the arcs of a diagram in which the matrices of the regions have their normal form. -/
structure IsRegionFrame (ρ : DehnGroup P d₀ →* SL(2, ℂ)) (f : P.Dart → OnePoint ℂ) (x : P.Dart → ℂ)
    (M : P.Dart → SL(2, ℂ)) : Prop where
  edge (d) : M (P.edge d) = M d
  /-- Away from the base region the point of the arc stands at infinity. -/
  apply_infty (d) : ¬P.nextCorner.SameCycle d₀ d → ¬P.nextCorner.SameCycle d₀ (P.rot d) →
    moebiusAtInfinity (M d) ∞ = f d
  eq_conj (d) : ¬P.nextCorner.SameCycle d₀ d →
    ρ (DehnGroup.of P d₀ d) = M d * regionMatrix (x d + (x d)⁻¹) * (M d)⁻¹
  eq_conj_rot (d) : ¬P.nextCorner.SameCycle d₀ (P.rot d) → ρ (DehnGroup.of P d₀ (P.rot d)) =
    M d * regionMatrix (x (P.rot d) + (x (P.rot d))⁻¹) * (M d)⁻¹

/-- **The frames of a representation.** -/
theorem exists_isRegionFrame {ρ : DehnGroup P d₀ →* SL(2, ℂ)} {f : P.Dart → OnePoint ℂ}
    {x : P.Dart → ℂ}
    (hf : ∀ d y, moebiusAtInfinity (ρ (DehnGroup.meridian P d₀ d)) y = y ↔ y = f d)
    (htr : ∀ d, Matrix.trace (ρ (DehnGroup.meridian P d₀ d)).1 = 2)
    (hxt : ∀ d, Matrix.trace (ρ (DehnGroup.of P d₀ d)).1 = x d + (x d)⁻¹)
    (harc : ∀ d, ¬P.nextCorner.SameCycle d₀ d → ¬P.nextCorner.SameCycle d₀ (P.rot d) →
      moebiusAtInfinity (ρ (DehnGroup.of P d₀ d)) (f d) ≠ f d) :
    ∃ M, IsRegionFrame ρ f x M := by
  let _ : MulAction SL(2, ℂ) (OnePoint ℂ) := .compHom _ Matrix.SpecialLinearGroup.toGL
  let B : P.Dart → Prop := fun d => P.nextCorner.SameCycle d₀ d
  let Y : P.Dart → SL(2, ℂ) := fun d => ρ (DehnGroup.of P d₀ d)
  let n : P.Dart → SL(2, ℂ) := fun d => regionMatrix (Matrix.trace (Y d).1)
  have hYB : ∀ d, B d → Y d = 1 := fun d hd => (congrArg ρ (of_eq_one hd)).trans (map_one ρ)
  have hnext : ∀ d, P.nextCorner (P.edge d) = P.rot d := fun d => congrArg P.rot (P.edge_edge d)
  have hB : ∀ d, B (P.nextCorner d) ↔ B d := fun d => Equiv.Perm.sameCycle_apply_right
  have hY : ∀ d, Y (P.nextCorner d) = Y d := fun d => congrArg ρ (DehnGroup.of_nextCorner P d₀ d)
  have hm : ∀ d, ρ (DehnGroup.meridian P d₀ d) = Y d * (Y (P.rot d))⁻¹ := fun d => by
    rw [DehnGroup.meridian, map_mul, map_inv]
  let Φ : P.Dart → SL(2, ℂ) → Prop := fun d M =>
    (¬B d → ¬B (P.rot d) → moebiusAtInfinity M ∞ = f d) ∧ (¬B d → Y d = M * n d * M⁻¹) ∧
      (¬B (P.rot d) → Y (P.rot d) = M * n (P.rot d) * M⁻¹)
  have hΦ : ∀ d, ∃ M, Φ d M := fun d => by
    obtain ⟨q, hq⟩ := exists_ne (f d)
    by_cases h1 : B d
    · obtain ⟨M, -, hM⟩ := exists_eq_conj_regionMatrix (Y := Y (P.rot d)) (q := q) fun h => hq <| by
        rw [← hf, hm, hYB d h1, one_mul]
        nth_rw 1 [← h]
        exact moebiusAtInfinity_inv_apply _ _
      exact ⟨M, fun h => (h h1).elim, fun h => (h h1).elim, fun _ => hM⟩
    · by_cases h2 : B (P.rot d)
      · obtain ⟨M, -, hM⟩ := exists_eq_conj_regionMatrix (Y := Y d) (q := q) fun h => hq <| by
          rw [← hf, hm, hYB _ h2, inv_one, mul_one, h]
        exact ⟨M, fun _ h => (h h2).elim, fun _ => hM, fun h => (h h2).elim⟩
      · obtain ⟨M, h3, h4, h5⟩ := exists_eq_conj_regionMatrix_pair (harc d h1 h2)
          (hm d ▸ (hf d _).2 rfl) (hm d ▸ htr d)
        exact ⟨M, fun _ _ => h3, fun _ => h4, fun _ => h5⟩
  have hfe : ∀ d, f (P.edge d) = f d := point_edge (φ := ρ) hf
  have hne : ∀ d, n (P.nextCorner d) = n d := fun d => by simp only [n, hY]
  have hΦe : ∀ d, Φ (P.edge d) = Φ d := fun d => funext fun M => propext <| by
    simp only [Φ, show P.rot (P.edge d) = P.nextCorner d from rfl, hB, hY, hfe, hne, ← hnext d]
    tauto
  have hM := fun d => Classical.epsilon_spec (hΦ d)
  exact ⟨_, fun d => congrArg Classical.epsilon (hΦe d), fun d => (hM d).1,
    fun d hd => by rw [← hxt]; exact (hM d).2.1 hd, fun d hd => by rw [← hxt]; exact (hM d).2.2 hd⟩

/-- The change of frame at a corner. -/
def change (M : P.Dart → SL(2, ℂ)) (d : P.Dart) : SL(2, ℂ) := (M (P.rotPerm.symm d))⁻¹ * M d

theorem mul_change (M : P.Dart → SL(2, ℂ)) (d : P.Dart) : M (P.rotPerm.symm d) * change M d = M d :=
  mul_inv_cancel_left _ _

namespace IsRegionFrame

variable {ρ : DehnGroup P d₀ →* SL(2, ℂ)} {f : P.Dart → OnePoint ℂ} {x : P.Dart → ℂ}
  {M : P.Dart → SL(2, ℂ)} (h : IsRegionFrame ρ f x M)

include h

theorem eq_conj_regionMatrix {d : P.Dart} (hd : ¬P.nextCorner.SameCycle d₀ d) :
    ρ (DehnGroup.of P d₀ d) = M d * regionMatrix (x d + (x d)⁻¹) * (M d)⁻¹ ∧
      ρ (DehnGroup.of P d₀ d) = M (P.rotPerm.symm d) * regionMatrix (x d + (x d)⁻¹) *
        (M (P.rotPerm.symm d))⁻¹ := by
  have h2 := h.eq_conj_rot (P.rotPerm.symm d)
  rw [rot_rotPerm_symm] at h2
  exact ⟨h.eq_conj d hd, h2 hd⟩

/-- The change of frame at a corner commutes with the matrix of the region. -/
theorem change_mul {d : P.Dart} (hd : ¬P.nextCorner.SameCycle d₀ d) :
    change M d * regionMatrix (x d + (x d)⁻¹) = regionMatrix (x d + (x d)⁻¹) * change M d := by
  obtain ⟨h1, h2⟩ := h.eq_conj_regionMatrix hd
  rw [h1] at h2
  calc change M d * regionMatrix (x d + (x d)⁻¹) = (M (P.rotPerm.symm d))⁻¹ *
        (M d * regionMatrix (x d + (x d)⁻¹) * (M d)⁻¹) * M d := by rw [change]; group
    _ = regionMatrix (x d + (x d)⁻¹) * change M d := by rw [h2, change]; group

/-- The matrix of a region takes the points of its arcs seen from below to those seen from above. -/
theorem moebiusAtInfinity_zero {d : P.Dart} (hd : ¬P.nextCorner.SameCycle d₀ d) :
    moebiusAtInfinity (ρ (DehnGroup.of P d₀ d)) (moebiusAtInfinity (M d) (0 : ℂ)) =
        moebiusAtInfinity (M d) ∞ ∧
      moebiusAtInfinity (ρ (DehnGroup.of P d₀ d))
        (moebiusAtInfinity (M (P.rotPerm.symm d)) (0 : ℂ)) =
          moebiusAtInfinity (M (P.rotPerm.symm d)) ∞ := by
  obtain ⟨h1, h2⟩ := h.eq_conj_regionMatrix hd
  exact ⟨by rw [h1]; exact moebiusAtInfinity_conj_regionMatrix _ _,
    by rw [h2]; exact moebiusAtInfinity_conj_regionMatrix _ _⟩

/-- The points of the arcs beside an inner corner stand at infinity. -/
theorem apply_infty_of_isInner {d : P.Dart} (hd : IsInner d₀ d) :
    moebiusAtInfinity (M (P.rotPerm.symm d)) ∞ = f (P.rotPerm.symm d) ∧
      moebiusAtInfinity (M d) ∞ = f d :=
  ⟨h.apply_infty _ hd.1 (by rw [rot_rotPerm_symm]; exact hd.2.1), h.apply_infty _ hd.2.1 hd.2.2⟩

/-- The first entry of a change of frame does not vanish if the crossing has an axis. -/
theorem change_apply_ne_zero {d : P.Dart} (hd : IsInner d₀ d)
    (haxis : moebiusAtInfinity (ρ (DehnGroup.of P d₀ d)) (f (overDart d)) ≠ f (underDart d)) :
    (bif P.isOver d then change M d 0 0 else change M d 1 1) ≠ 0 := fun he => haxis <| by
  have h1 := h.apply_infty_of_isInner hd
  have h2 := h.moebiusAtInfinity_zero hd.2.1
  cases hov : P.isOver d <;> simp only [overDart, underDart, hov, cond_false, cond_true] at he ⊢
  · have h3 : moebiusAtInfinity (change M d) (0 : ℂ) = ∞ := by
      rw [moebiusAtInfinity, Kleinian.toGL_smul_coe]
      simp [he]
    rw [← h1.1, ← h3, ← moebiusAtInfinity_mul (M _) (change M d), mul_change, h2.1, h1.2]
  · have h3 : moebiusAtInfinity (change M d) ∞ = (0 : ℂ) := by
      refine moebiusAtInfinity_infty_eq_iff.2 ⟨fun h5 => ?_, by rw [he, zero_mul]⟩
      have h4 := (change M d).2
      rw [det_fin_two, he, h5] at h4
      simp at h4
    rw [← h1.2, ← mul_change M d, moebiusAtInfinity_mul, h3, h2.2, h1.1]

/-- The corners of a crossing away from the base region have one number. -/
theorem cornerNumber_rot
    (hf : ∀ d y, moebiusAtInfinity (ρ (DehnGroup.meridian P d₀ d)) y = y ↔ y = f d)
    {d : P.Dart} (hd : ∀ i, ¬P.nextCorner.SameCycle d₀ (d.1, i))
    (haxis : ∀ i, moebiusAtInfinity (ρ (DehnGroup.of P d₀ (d.1, i))) (f (overDart (d.1, i))) ≠
      f (underDart (d.1, i))) :
    cornerNumber (P.isOver (P.rot d)) (change M (P.rot d)) =
      cornerNumber (P.isOver d) (change M d) := by
  let _ : MulAction SL(2, ℂ) (OnePoint ℂ) := .compHom _ Matrix.SpecialLinearGroup.toGL
  have hin : ∀ i, IsInner d₀ (d.1, i) := fun i => ⟨hd _, hd _, hd _⟩
  have h0 := h.change_apply_ne_zero (hin _) (haxis d.2)
  have h0' := h.change_apply_ne_zero (hin (d.2 + 1)) (haxis (d.2 + 1))
  have h1 : M (P.rotPerm.symm d) * (change M d * change M (P.rot d)) = M (P.rot d) := by
    rw [← mul_assoc, mul_change]
    simpa [rotPerm_symm_rot] using mul_change M (P.rot d)
  have hopp : P.opp (P.rotPerm.symm d) = P.rot d := by rw [← P.rot_rot, rot_rotPerm_symm]
  have hov : P.isOver (P.rot d) = !P.isOver d := isOver_rot_eq_not _ _
  change (bif P.isOver (P.rot d) then change M (P.rot d) 0 0 else change M (P.rot d) 1 1) ≠ 0 at h0'
  rw [hov] at h0' ⊢
  refine cornerNumber_eq (h.change_mul (hd _)) (h.change_mul (hd _)) h0 (by simpa using h0')
    (smul_left_cancel (M (P.rotPerm.symm d)) ?_)
  have h2 := (h.apply_infty_of_isInner (hin d.2)).1
  have h3 := (h.apply_infty_of_isInner (hin (d.2 + 1))).2
  refine (moebiusAtInfinity_mul _ _ _).symm.trans ?_
  rw [h1]
  cases hov' : P.isOver d
  · exact h3.trans ((congrArg f hopp).symm.trans ((point_opp (φ := ρ) hf (by
      rw [isOver_rotPerm_symm, hov']; rfl)).trans h2.symm))
  · have h4 := inv_of_opp_smul (φ := ρ) hf (d := P.rotPerm.symm d)
      (by rw [isOver_rotPerm_symm, hov']; rfl)
    rw [hopp, ← h2] at h4
    refine (eq_inv_smul_iff.2 (h.moebiusAtInfinity_zero (hd (d.2 + 1))).1).trans ?_
    refine Eq.trans ?_ (eq_inv_smul_iff.2 (h.moebiusAtInfinity_zero (hd (d.2 - 1))).1).symm
    rw [h3]
    exact h4

/-- A crossing with a corner in the base region has the number `1`. -/
theorem cornerNumber_eq_one
    (hf : ∀ d y, moebiusAtInfinity (ρ (DehnGroup.meridian P d₀ d)) y = y ↔ y = f d)
    {d : P.Dart} (hd : IsInner d₀ d) (hb : P.nextCorner.SameCycle d₀ (P.opp d))
    (hx : x (P.rotPerm.symm d) = 1) :
    (bif P.isOver d then change M d 0 0 else change M d 1 1) ≠ 0 ∧
      cornerNumber (P.isOver d) (change M d) = 1 := by
  let _ : MulAction SL(2, ℂ) (OnePoint ℂ) := .compHom _ Matrix.SpecialLinearGroup.toGL
  have hr : P.rot (P.opp d) = P.rotPerm.symm d := by
    rw [P.rotPerm.eq_symm_apply, P.rotPerm_apply, P.rot_rot, P.opp_opp]
  have h1 := (h.eq_conj_regionMatrix hd.1).1
  rw [hx, inv_one, one_add_one_eq_two] at h1
  have h2 : moebiusAtInfinity (M (P.rotPerm.symm d)) (1 : ℂ) = f (P.opp d) := by
    rw [← hf, DehnGroup.meridian, of_eq_one hb, one_mul, map_inv, hr]
    have h3 : moebiusAtInfinity (ρ (DehnGroup.of P d₀ (P.rotPerm.symm d)))
        (moebiusAtInfinity (M (P.rotPerm.symm d)) (1 : ℂ)) =
          moebiusAtInfinity (M (P.rotPerm.symm d)) (1 : ℂ) := by
      rw [h1, ← moebiusAtInfinity_mul, inv_mul_cancel_right, moebiusAtInfinity_mul,
        (moebiusAtInfinity_regionMatrix_two _).2 rfl]
    exact inv_smul_eq_iff.2 h3.symm
  have h3 := (h.apply_infty_of_isInner hd).2
  have key : ∀ q, moebiusAtInfinity (M d) q = f (P.opp d) →
      moebiusAtInfinity (change M d) q = (1 : ℂ) := fun q hq =>
    smul_left_cancel (M (P.rotPerm.symm d)) <| by
      refine (moebiusAtInfinity_mul _ _ _).symm.trans ?_
      rw [mul_change, hq]
      exact h2.symm
  cases hov : P.isOver d
  · have h4 := inv_of_opp_smul (φ := ρ) hf hov
    rw [of_eq_one hb, map_one, inv_one, one_smul, ← h3] at h4
    have h5 := moebiusAtInfinity_zero_eq_iff.1 (key (0 : ℂ)
      ((eq_inv_smul_iff.2 (h.moebiusAtInfinity_zero hd.2.1).1).trans h4.symm))
    rw [one_mul, (apply_of_mul_regionMatrix (h.change_mul hd.2.1)).1] at h5
    simp only [cornerNumber, cond_false]
    exact ⟨h5.1, by rw [← neg_div, h5.2, div_self h5.1]⟩
  · have h4 := moebiusAtInfinity_infty_eq_iff.1 (key ∞ (h3.trans (point_opp (φ := ρ) hf hov).symm))
    rw [one_mul] at h4
    simp only [cornerNumber, cond_true, h4.2]
    exact ⟨h4.1, div_self h4.1⟩

/-- The changes of frame give a number to every crossing. -/
theorem exists_change_eq
    (hf : ∀ d y, moebiusAtInfinity (ρ (DehnGroup.meridian P d₀ d)) y = y ↔ y = f d)
    (hbase : ∀ d, P.nextCorner.SameCycle d₀ d → x (P.rot d) = 1)
    (haxis : ∀ d, (∀ i, ¬P.nextCorner.SameCycle d₀ (d.1, i)) →
      moebiusAtInfinity (ρ (DehnGroup.of P d₀ d)) (f (overDart d)) ≠ f (underDart d)) :
    ∃ δ : P.Crossing → ℂ, (∀ d, P.nextCorner.SameCycle d₀ d → δ d.1 = 1) ∧
      ∀ d, IsInner d₀ d → ∃ c : ℂ, c ≠ 0 ∧
        (change M d).1 = c • cornerMatrix (P.isOver d) (δ d.1) (x d + (x d)⁻¹) := by
  classical
  let N : P.Dart → ℂ := fun d => cornerNumber (P.isOver d) (change M d)
  let δ : P.Crossing → ℂ := fun c =>
    if ∃ i, P.nextCorner.SameCycle d₀ (c, i) then 1 else N (c, 0)
  have key : ∀ d, IsInner d₀ d →
      (bif P.isOver d then change M d 0 0 else change M d 1 1) ≠ 0 ∧ N d = δ d.1 := fun d hd => by
    by_cases hb : ∃ i, P.nextCorner.SameCycle d₀ (d.1, i)
    · obtain ⟨i, hi⟩ := hb
      have h1 : ∀ j k : ZMod 4, k = j ∨ k = j + 1 ∨ k = j + 2 ∨ k = j - 1 := by decide
      have h2 : P.nextCorner.SameCycle d₀ (P.opp d) := by
        rcases h1 d.2 i with rfl | rfl | rfl | rfl
        exacts [(hd.2.1 hi).elim, (hd.2.2 hi).elim, hi, (hd.1 hi).elim]
      have h3 := h.cornerNumber_eq_one hf hd h2 <| by
        rw [← hbase _ h2]
        congr 1
        rw [P.rotPerm.symm_apply_eq, P.rotPerm_apply, P.rot_rot, P.opp_opp]
      exact ⟨h3.1, h3.2.trans (if_pos ⟨i, hi⟩).symm⟩
    · have h1 : δ d.1 = N (d.1, 0) := if_neg hb
      rw [not_exists] at hb
      refine ⟨h.change_apply_ne_zero hd (haxis d hb), h1 ▸ apply_eq_of_sameCycle (σ := P.rotPerm)
        (fun y hy => ?_) (P.sameCycle_rotPerm d.1 d.2)⟩
      have h2 : y.1 = d.1 :=
        apply_eq_of_sameCycle (x := (d.1, 0)) (C := Prod.fst) (fun _ _ => rfl) hy
      rw [← h2] at hb
      exact h.cornerNumber_rot hf hb fun i => haxis _ hb
  refine ⟨δ, fun d hd => if_pos ⟨d.2, hd⟩, fun d hd => ⟨_, neg_ne_zero.2 (key d hd).1, ?_⟩⟩
  rw [← (key d hd).2]
  exact eq_smul_cornerMatrix (h.change_mul hd.2.1) (key d hd).1

end IsRegionFrame

end KashaevVolumeConjecture.DiagramOctahedra

end
