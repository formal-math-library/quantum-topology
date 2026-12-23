import Canon.Bridge.Proofs.Hyperbolic.Knot
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DiagramOctahedra.RegionSolution

/-!
# The volume of a solution of the equations of a diagram

A solution of the equations of a diagram gives a representation of the group of the knot.  So the
sum of the dilogarithms at the corners of the diagram is at most the volume of the knot.

## Main results

* `KashaevVolumeConjecture.DiagramOctahedra.IsRegionSolution.exists_representation_of_frames`
* `KashaevVolumeConjecture.DiagramOctahedra.IsRegionSolution.exists_representation`
* `KashaevVolumeConjecture.DiagramOctahedra.IsRegionSolution.abs_sum_blochWigner_le`
-/

noncomputable section

open Diagram Diagram.PD Matrix Hyperbolic FiniteTypeFoundations Knot
open scoped Manifold MatrixGroups OnePoint

namespace KashaevVolumeConjecture.DiagramOctahedra

/-- A relation between conjugates. -/
theorem mul_conj_eq_one {G : Type*} [Group G] {a b k l m n : G}
    (h : b * (m * n⁻¹) * b⁻¹ = a * (l * k⁻¹) * a⁻¹) :
    a * k * a⁻¹ * (a * l * a⁻¹)⁻¹ * (b * m * b⁻¹) * (b * n * b⁻¹)⁻¹ = 1 := by
  calc _ = a * k * a⁻¹ * (a * l * a⁻¹)⁻¹ * (b * (m * n⁻¹) * b⁻¹) := by group
    _ = 1 := by rw [h]; group

open Classical in
/-- **The representation of changes of frame.** -/
theorem IsRegionSolution.exists_representation_of_frames {P : PD} {d₀ : P.Dart} {x : P.Dart → ℂ}
    {δ : P.Crossing → ℂ} (h : IsRegionSolution P d₀ x δ) {K F : P.Dart → PSL(2, ℂ)}
    (hin : ∀ d, IsInner d₀ d →
      Represents (cornerMatrix (P.isOver d) (δ d.1) (x d + (x d)⁻¹)) (K d))
    (hone : ∀ d, ¬P.nextCorner.SameCycle d₀ d → ¬IsInner d₀ d →
      ∃ a, K d = QuotientGroup.mk (shearMatrix 1 a))
    (hF : ∀ d, F (P.edge d) = F d) (hF' : ∀ d, F (P.rot d) = F d * K (P.rot d)) :
    ∃ (ρ : DehnGroup P d₀ →* SL(2, ℂ)) (f p : P.Dart → OnePoint ℂ),
      (∀ d M, QuotientGroup.mk M = F d → ρ (DehnGroup.of P d₀ d) =
        M * (if P.nextCorner.SameCycle d₀ d then 1 else regionMatrix (x d + (x d)⁻¹)) * M⁻¹) ∧
      ρ (DehnGroup.meridian P d₀ d₀) ≠ 1 ∧
      (∀ d, ρ (DehnGroup.meridian P d₀ d) ≠ 1 →
        ∀ y, moebiusAtInfinity (ρ (DehnGroup.meridian P d₀ d)) y = y ↔ y = f d) ∧
      (∀ d, p (P.nextCorner d) = p d) ∧
      (∀ d, moebiusAtInfinity (ρ (DehnGroup.of P d₀ d)) (p d) = p d) ∧
      ∀ d, blochWignerHom (cornerSymbol (ρ (DehnGroup.of P d₀ d)) (p d) (f (overDart d))
        (f (underDart d))) =
          -(Complex.blochWigner (δ d.1 * x d) + Complex.blochWigner (δ d.1 / x d)) := by
  choose M hM using fun d => QuotientGroup.mk_surjective (F d)
  let B : P.Dart → Prop := fun d => P.nextCorner.SameCycle d₀ d
  have hedge : ∀ d, (QuotientGroup.mk (M (P.edge d)) : PSL(2, ℂ)) =
      QuotientGroup.mk (M d) := fun d => by rw [hM, hM, hF]
  have hrot : ∀ d, QuotientGroup.mk (M (P.rot d)) = QuotientGroup.mk (M d) * K (P.rot d) :=
    fun d => by rw [hM, hM, hF']
  -- the changes of frame respect the matrices of the regions and their fixed points
  have hfix : ∀ d, ¬B d → ∃ C, Represents C (K d) ∧
      C * (regionMatrix (x d + (x d)⁻¹)).1 = (regionMatrix (x d + (x d)⁻¹)).1 * C ∧
      ∀ (g : SL(2, ℂ)) (c : ℂ), c ≠ 0 → g.1 = c • C → moebiusAtInfinity g (x d) = x d :=
    fun d hd => by
    by_cases hd' : IsInner d₀ d
    · refine ⟨_, hin d hd', cornerMatrix_mul_regionMatrix _ _ _, fun g c hc hg => ?_⟩
      have h0 := h.ne_zero d
      have h1 := mul_ne_zero_iff.1 (h.corner d hd')
      refine moebiusAtInfinity_coe_of_smul hc hg ?_ ?_
      · cases P.isOver d
        · simpa [cornerMatrix, sub_eq_add_neg] using fun h2 => h1.1 (by linear_combination -h2)
        · simpa [cornerMatrix, sub_eq_add_neg] using fun h2 => h1.2 (by linear_combination -h2)
      · cases P.isOver d <;> simp [cornerMatrix] <;> field_simp <;> ring
    · have hx := h.apply_eq_one hd'
      obtain ⟨a, ha⟩ := hone d hd hd'
      refine ⟨(shearMatrix 1 a).1, ⟨shearMatrix 1 a, 1, (one_smul _ _).symm, ha.symm⟩, ?_,
        fun g c hc hg => ?_⟩
      · rw [hx]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [shearMatrix, regionMatrix] <;> ring
      · rw [hx]
        exact moebiusAtInfinity_coe_of_smul hc hg (by simp [shearMatrix]) (by simp [shearMatrix])
  let n : P.Dart → SL(2, ℂ) := fun d => if B d then 1 else regionMatrix (x d + (x d)⁻¹)
  have hn₁ : ∀ d, B d → n d = 1 := fun d hd => if_pos hd
  have hn : ∀ d, ¬B d → n d = regionMatrix (x d + (x d)⁻¹) := fun d hd => if_neg hd
  let Y : P.Dart → SL(2, ℂ) := fun d => M d * n d * (M d)⁻¹
  have hY : ∀ d, Y (P.rot d) = M d * n (P.rot d) * (M d)⁻¹ := fun d => by
    simp only [Y, n]
    split_ifs with h1
    · simp
    · obtain ⟨C, hC, hN, -⟩ := hfix _ h1
      exact hC.conj_eq (hrot d) hN
  have hB : ∀ d, B (P.nextCorner d) ↔ B d := fun d => Equiv.Perm.sameCycle_apply_right
  have hYnext : ∀ d, Y (P.nextCorner d) = Y d := fun d => by
    have h1 : n (P.nextCorner d) = n d := by simp only [n, hB, h.apply_nextCorner]
    rw [show P.nextCorner d = P.rot (P.edge d) from rfl, hY, conj_eq_of_mk_eq (hedge d),
      show n (P.rot (P.edge d)) = n d from h1]
  have hbase : ∀ d, B d → Y d = 1 := fun d hd => by simp [Y, n, if_pos hd]
  have hrel : ∀ d, P.isOver d = true →
      Y d * (Y (P.rot d))⁻¹ * Y (P.opp d) * (Y (P.rot (P.opp d)))⁻¹ = 1 := fun d hd => by
    have hopp : P.isOver (P.opp d) = true := by
      rw [← P.rot_rot, isOver_rot_eq_not, isOver_rot_eq_not, hd]
      rfl
    by_cases hb : ∃ i, B (d.1, i)
    · have key : ∀ b, B b → Y (P.opp b) = bif P.isOver b then Y (P.rot b) * Y (P.rot (P.opp b))
          else Y (P.rot (P.opp b)) * Y (P.rot b) := fun b hb => by
        have h0 := h.not_base b hb
        have h1 : P.rotPerm.symm b = P.rot (P.opp b) := by
          rw [P.rotPerm.symm_apply_eq, P.rotPerm_apply, P.rot_rot, P.opp_opp]
        have h2 : ¬B (P.rot (P.opp b)) := fun h2 => by
          have h3 := (h.not_base _ h2).1
          rw [P.rot_rot, P.opp_opp] at h3
          exact h3 hb
        have h3 : IsInner d₀ (P.opp b) := ⟨by
          rw [← P.rot_rot, rotPerm_symm_rot]
          exact h0.1, h0.2, h2⟩
        have h4 : n (P.rot b) = regionMatrix 2 := by
          rw [hn _ h0.1, (h.base b hb).2.2]
          norm_num
        have h5 : n (P.rot (P.opp b)) = regionMatrix 2 := by
          rw [hn _ h2, ← h1, h.apply_rotPerm_symm hb]
          norm_num
        have h6 := hin _ h3
        have h7 : QuotientGroup.mk (M (P.opp b)) =
            QuotientGroup.mk (M (P.rot b)) * K (P.opp b) := by
          rw [← P.rot_rot, hrot]
        have h8 : P.isOver (P.opp b) = P.isOver b := by
          rw [← P.rot_rot, isOver_rot_eq_not, isOver_rot_eq_not, Bool.not_not]
        have h9 : δ (P.opp b).1 = 1 := (h.base b hb).1
        rw [h8, h9] at h6
        rw [hY (P.opp b), ← P.rot_rot, hY (P.rot b), P.rot_rot, h5]
        simp only [Y]
        rw [h4, hn _ h0.2]
        cases hov : P.isOver b <;> rw [hov] at h6
        · rw [h6.conj_eq h7 (base_identity_false _), cond_false]
          group
        · rw [h6.conj_eq h7 (base_identity_true _), cond_true]
          group
      have hro : P.opp (P.rot d) = P.rot (P.opp d) := by rw [← P.rot_rot, ← P.rot_rot]
      obtain hb | hb | hb | hb : B d ∨ B (P.rot d) ∨ B (P.opp d) ∨ B (P.rot (P.opp d)) := by
        obtain ⟨i, hi⟩ := hb
        have h1 : ∀ j k : ZMod 4, k = j ∨ k = j + 1 ∨ k = j + 2 ∨ k = j + 2 + 1 := by decide
        rcases h1 d.2 i with rfl | rfl | rfl | rfl
        exacts [.inl hi, .inr (.inl hi), .inr (.inr (.inl hi)), .inr (.inr (.inr hi))]
      · rw [hbase d hb, key d hb, hd, cond_true]
        group
      · have h1 := key _ hb
        rw [isOver_rot_eq_not, hd, Bool.not_true, cond_false, hro, P.rot_rot, P.rot_rot,
          P.opp_opp] at h1
        rw [hbase _ hb, h1]
        group
      · have h1 := key _ hb
        rw [hopp, cond_true, P.opp_opp] at h1
        rw [hbase _ hb, h1]
        group
      · have h1 := key _ hb
        rw [isOver_rot_eq_not, hopp, Bool.not_true, cond_false, ← hro, P.opp_opp, P.rot_rot, hro,
          P.rot_rot, P.opp_opp] at h1
        rw [hbase _ hb, h1]
        group
    · have hin' : ∀ y : P.Dart, y.1 = d.1 → IsInner d₀ y := by
        rintro ⟨v, i⟩ rfl
        exact ⟨fun h1 => hb ⟨_, h1⟩, fun h1 => hb ⟨_, h1⟩, fun h1 => hb ⟨_, h1⟩⟩
      have h1 := hin (P.rot d) (hin' _ rfl)
      have h2 := hin (P.opp d) (hin' _ rfl)
      rw [isOver_rot_eq_not, hd] at h1
      rw [hopp] at h2
      have h3 : QuotientGroup.mk (M (P.opp d)) =
          QuotientGroup.mk (M d) * (K (P.rot d) * K (P.opp d)) := by
        rw [← mul_assoc, ← hrot, ← P.rot_rot, hrot]
      have h5 := (h1.mul h2).conj_eq h3
        (crossingEquation_iff.1 (h.crossing d fun i hi => hb ⟨i, hi⟩))
      have hn : ∀ y : P.Dart, y.1 = d.1 → n y = regionMatrix (x y + (x y)⁻¹) := fun y hy =>
        hn y (hin' y hy).2.1
      rw [hY, hY (P.opp d)]
      simp only [Y]
      rw [hn d rfl, hn (P.rot d) rfl, hn (P.opp d) rfl, hn (P.rot (P.opp d)) rfl]
      exact mul_conj_eq_one h5
  let ρ : DehnGroup P d₀ →* SL(2, ℂ) := PresentedGroup.toGroup (f := Y) (by
    rintro r ((⟨d, rfl⟩ | rfl) | ⟨d, hd, rfl⟩)
    · simp [hYnext]
    · simp [hbase d₀ (.refl _ _)]
    · have h1 := hrel d hd
      rw [← P.rot_rot] at h1
      simpa using h1)
  have hρ : ∀ d, ρ (DehnGroup.of P d₀ d) = Y d := fun d => PresentedGroup.toGroup.of _
  let f : P.Dart → OnePoint ℂ := fun d =>
    moebiusAtInfinity (M d) (if B d ∨ B (P.rot d) then (1 : ℂ) else ∞)
  let p : P.Dart → OnePoint ℂ := fun d => if B d then ∞ else moebiusAtInfinity (M d) (x d)
  have hf₁ : ∀ d, B d ∨ B (P.rot d) → f d = moebiusAtInfinity (M d) (1 : ℂ) := fun d hd =>
    congrArg (moebiusAtInfinity (M d)) (if_pos hd)
  have hf₂ : ∀ d, ¬(B d ∨ B (P.rot d)) → f d = moebiusAtInfinity (M d) ∞ := fun d hd =>
    congrArg (moebiusAtInfinity (M d)) (if_neg hd)
  have hp₁ : ∀ d, ¬B d → p d = moebiusAtInfinity (M d) (x d) := fun d hd => if_neg hd
  have h1 : ∀ d, ρ (DehnGroup.meridian P d₀ d) = M d * (n d * (n (P.rot d))⁻¹) * (M d)⁻¹ :=
    fun d => by
      rw [DehnGroup.meridian, map_mul, map_inv, hρ, hρ, hY]
      simp only [Y]
      group
  refine ⟨ρ, f, p, fun d A hA => (hρ d).trans (conj_eq_of_mk_eq ((hM d).trans hA.symm) _),
    fun h2 => ?_, fun d hd₁ y => ?_, fun d => ?_, fun d => ?_, fun d => ?_⟩
  · rw [h1, mul_inv_eq_one, mul_eq_left, hn₁ _ (.refl _ _), one_mul, inv_eq_one,
      hn _ (h.not_base _ (.refl _ _)).1] at h2
    have h3 := congrArg (fun A : SL(2, ℂ) => A 1 0) h2
    simp [regionMatrix] at h3
  · have h2 : ∀ q, (∀ z, moebiusAtInfinity (n d * (n (P.rot d))⁻¹) z = z ↔ z = q) →
        (moebiusAtInfinity (ρ (DehnGroup.meridian P d₀ d)) y = y ↔ y = moebiusAtInfinity (M d) q) :=
      fun q hq => by
        rw [h1]
        simp only [moebiusAtInfinity, map_mul, map_inv, mul_smul] at hq ⊢
        rw [← eq_inv_smul_iff, hq, inv_smul_eq_iff]
    by_cases hd : B d ∨ B (P.rot d)
    · rw [hf₁ d hd]
      refine h2 _ fun z => ?_
      rw [← moebiusAtInfinity_regionMatrix_two]
      rcases hd with hd | hd
      · rw [hn₁ d hd, hn _ (h.not_base d hd).1, (h.base d hd).2.2, one_mul, inv_one,
          one_add_one_eq_two]
        simp only [moebiusAtInfinity, map_inv]
        rw [inv_smul_eq_iff, eq_comm]
      · have hx := h.apply_rotPerm_symm hd
        rw [rotPerm_symm_rot] at hx
        rw [hn₁ _ hd, hn d fun h3 => (h.not_base d h3).1 hd, hx, inv_one, inv_one, mul_one,
          one_add_one_eq_two]
    · rw [hf₂ d hd]
      refine h2 _ fun z => ?_
      rw [not_or] at hd
      rw [hn _ hd.1, hn _ hd.2]
      refine moebiusAtInfinity_mul_inv_eq_self fun h3 => hd₁ ?_
      rw [h1, hn _ hd.1, hn _ hd.2, h3, mul_inv_cancel, mul_one, mul_inv_cancel]
  · simp only [p, hB]
    split_ifs with h1
    · rfl
    · obtain ⟨C, hC, -, hx⟩ := hfix _ (mt (hB d).1 h1)
      rw [h.apply_nextCorner] at hx
      rw [h.apply_nextCorner]
      exact (hC.moebiusAtInfinity_eq (hrot (P.edge d)) hx).trans
        (moebiusAtInfinity_eq_of_mk_eq (hedge d) _)
  · rw [hρ]
    simp only [p]
    split_ifs with h1
    · rw [hbase d h1]
      simp [moebiusAtInfinity]
    · simp only [Y, hn d h1, moebiusAtInfinity, map_mul, map_inv, mul_smul, inv_smul_smul]
      exact congrArg _ (moebiusAtInfinity_regionMatrix_eq_self (h.ne_zero d))
  · obtain ⟨e, rfl⟩ : ∃ e, P.rot e = d := ⟨_, rot_rotPerm_symm d⟩
    -- the point of the region in the frame of the dart before the corner
    have hp₂ : ¬B (P.rot e) → p (P.rot e) = moebiusAtInfinity (M e) (x (P.rot e)) := fun h1 => by
      obtain ⟨C, hC, -, hx⟩ := hfix _ h1
      rw [hp₁ _ h1]
      exact hC.moebiusAtInfinity_eq (hrot e) hx
    have hbw : Complex.blochWigner 1 = 0 := by
      exact_mod_cast FurtherTheory.QuadType.blochWigner_ofReal 1
    rw [hρ]
    by_cases hd : IsInner d₀ (P.rot e)
    · have hin' := hin _ hd
      have hne : δ (P.rot e).1 * x (P.rot e) ≠ 1 := fun h1 =>
        (mul_ne_zero_iff.1 (h.corner _ hd)).1 (sub_eq_zero.2 h1.symm)
      simp only [IsInner, rotPerm_symm_rot] at hd
      have hfe := hf₂ e (not_or.2 ⟨hd.1, hd.2.1⟩)
      have hfd := hf₂ (P.rot e) (not_or.2 hd.2)
      by_cases hδ : δ (P.rot e).1 = 0
      · have h1 : f (P.rot e) = f e := by
          rw [hfe, hfd]
          exact hin'.moebiusAtInfinity_eq (hrot e) fun g c _ hg =>
            (Kleinian.moebiusAtInfinity_infty_iff g).2 (by
              rw [show g 1 0 = _ from congrFun (congrFun hg 1) 0]
              cases P.isOver (P.rot e) <;> simp [cornerMatrix, hδ])
        have h2 : Complex.blochWigner 0 = 0 := by
          exact_mod_cast FurtherTheory.QuadType.blochWigner_ofReal 0
        rw [hδ, zero_mul, zero_div, h2, add_zero, neg_zero, cornerSymbol_eq_zero, map_zero]
        refine .inr ?_
        cases hov : P.isOver (P.rot e) <;>
          simp only [overDart, underDart, hov, cond_true, cond_false, rotPerm_symm_rot, h1]
      rw [← blochWignerHom_cornerSymbol (h.ne_zero _) hδ hne]
      refine congrArg _ ?_
      cases hov : P.isOver (P.rot e) <;> rw [hov] at hin' <;>
        simp only [overDart, underDart, hov, cond_true, cond_false, rotPerm_symm_rot]
      · refine Eq.trans ?_ (cornerSymbol_conj (M (P.rot e)) _ _ _ _)
        rw [← hp₁ _ hd.2.1, ← hn _ hd.2.1, hfd, hfe, hin'.moebiusAtInfinity_eq (hrot e)
          fun g c _ hg => moebiusAtInfinity_coe_eq_infty_of_smul hg (by simp [cornerMatrix, hδ])]
      · refine Eq.trans ?_ (cornerSymbol_conj (M e) _ _ _ _)
        rw [← hp₂ hd.2.1, ← hn _ hd.2.1, hfd, hfe, hY, hin'.moebiusAtInfinity_eq (hrot e)
          fun g c hc hg => moebiusAtInfinity_infty_of_smul hc hg (w := (δ (P.rot e).1)⁻¹)
            (by simp [cornerMatrix, hδ]) (by simp [cornerMatrix, hδ])]
    · have hx := h.apply_eq_one hd
      have h1 : δ (P.rot e).1 = 1 ∧
          (B (P.rot e) ∨ p (P.rot e) = f e ∨ p (P.rot e) = f (P.rot e)) := by
        simp only [IsInner, not_and_or, not_not, rotPerm_symm_rot] at hd
        rcases hd with hd | hd | hd
        · exact ⟨(h.base _ hd).1, .inr (.inl (by
            rw [hp₂ (h.not_base _ hd).1, hx, hf₁ e (.inl hd)]))⟩
        · exact ⟨(h.base _ hd).1, .inl hd⟩
        · exact ⟨(h.base _ hd).1, .inr (.inr (by
            rw [hp₁ _ fun h1 => (h.not_base _ h1).1 hd, hx, hf₁ _ (.inr hd)]))⟩
      rw [hx, h1.1, mul_one, div_one, hbw, add_zero, neg_zero]
      rcases h1.2 with h2 | h2
      · rw [hbase _ h2, cornerSymbol_one, map_zero]
      · rw [cornerSymbol_eq_zero (.inl ?_), map_zero]
        cases hov : P.isOver (P.rot e) <;>
          simpa [overDart, underDart, hov, rotPerm_symm_rot, or_comm] using h2

/-- **The representation of a solution.** -/
theorem IsRegionSolution.exists_representation {P : PD} {d₀ : P.Dart} {x : P.Dart → ℂ}
    {δ : P.Crossing → ℂ} (h : IsRegionSolution P d₀ x δ) (hc : P.IsConnected) :
    ∃ (ρ : DehnGroup P d₀ →* SL(2, ℂ)) (f p : P.Dart → OnePoint ℂ),
      ρ (DehnGroup.meridian P d₀ d₀) ≠ 1 ∧
      (∀ d, ρ (DehnGroup.meridian P d₀ d) ≠ 1 →
        ∀ y, moebiusAtInfinity (ρ (DehnGroup.meridian P d₀ d)) y = y ↔ y = f d) ∧
      (∀ d, p (P.nextCorner d) = p d) ∧
      (∀ d, moebiusAtInfinity (ρ (DehnGroup.of P d₀ d)) (p d) = p d) ∧
      ∀ d, blochWignerHom (cornerSymbol (ρ (DehnGroup.of P d₀ d)) (p d) (f (overDart d))
        (f (underDart d))) =
          -(Complex.blochWigner (δ d.1 * x d) + Complex.blochWigner (δ d.1 / x d)) := by
  obtain ⟨K, hin, hone, hcross, hregion⟩ := h.exists_corners
  obtain ⟨F, hF, hF'⟩ := exists_frames hc d₀ K hcross hregion
  obtain ⟨ρ, f, p, -, h⟩ := h.exists_representation_of_frames hin hone hF hF'
  exact ⟨ρ, f, p, h⟩

/-- **The corners of a diagram have at most the volume of the knot**, at every solution of the
equations of the diagram. -/
theorem IsRegionSolution.abs_sum_blochWigner_le {P : PD} {o : P.Orientation} {d₀ : P.Dart}
    {x : P.Dart → ℂ} {δ : P.Crossing → ℂ} (h : IsRegionSolution P d₀ x δ)
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hP : P.IsDiagramOfSphere o K) (hK : K.IsHyperbolic) :
    |∑ d, sign d * (Complex.blochWigner (δ d.1 * x d) + Complex.blochWigner (δ d.1 / x d))| ≤
      (Hyperbolic.volume ↥K.complement).toReal := by
  obtain ⟨L, hL, hD⟩ := hP
  obtain ⟨e⟩ := hL.nonempty_homeomorph_complement
  obtain ⟨S, hΓ, hS⟩ := hK
  obtain ⟨ρ, f, p, h₀, hf, hp, hY, hval⟩ := h.exists_representation
    (PD.isConnected_of_numComponents_eq_one _ hD.numComponents_eq)
  obtain ⟨-, -, -, -, -, -, -, -, hv, -⟩ := exists_holonomy hD e hΓ hS (d₀.1, true)
  rw [toReal_volume_of_hasHyperbolicVolume Knot.Link.isOrientableManifold_complement
    (S.hasHyperbolicVolume hS)]
  refine ((abs_neg _).symm.trans (congrArg _ ?_)).trans_le
    (abs_sum_cornerSymbol_le hD e hΓ hS ρ
      (fun d => hf d fun hd => h₀ (map_meridian_eq_one o hv hd _)) hp hY)
  simp only [map_sum, map_zsmul, hval, smul_neg, Finset.sum_neg_distrib, zsmul_eq_mul]

end KashaevVolumeConjecture.DiagramOctahedra

end
