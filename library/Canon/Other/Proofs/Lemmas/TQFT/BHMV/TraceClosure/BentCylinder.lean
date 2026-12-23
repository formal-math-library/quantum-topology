import Canon.Other.Proofs.Lemmas.Manifold.BentBordism
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Inverse
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.Neck.Diffeomorphs
import Canon.Other.Proofs.Lemmas.TQFT.Surface.CircleReparam
import Canon.Other.Proofs.TQFT.BordismReversal
import Canon.Other.Proofs.TQFT.Circle
import Canon.Other.Proofs.Manifold.ProductOrientation

/-!
# The double of a bent cylinder

The cylinder of a closed surface, bent so that its whole boundary is outgoing, glued to its
reverse is the product of the surface with the circle, the two halves going round half a turn
each.

## Main definitions

* `Canon.Bordism.flip`: a filling read as a filling of the reversed boundary.
* `Canon.Bordism.bentCylinder`: the identity cylinder, bent.

## Main results

* `Canon.Bordism.exists_diffeomorph_bentDouble`
-/

noncomputable section

open Set Function Filter Topology Real
open scoped Manifold ContDiff

namespace Canon

/-- At an interior time the inclusion of the interval in the line is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_intervalVal {t : Icc (0 : ℝ) 1} (ht : (t : ℝ) ∈ Ioo (0 : ℝ) 1) :
    IsLocalDiffeomorphAt (𝓡∂ 1) 𝓘(ℝ) ∞ (Subtype.val : Icc (0 : ℝ) 1 → ℝ) t :=
  isLocalDiffeomorphAt_of_bijective_mfderiv_of_isInteriorPoint
    (Icc_isInteriorPoint_interior ht) univ_mem contMDiff_subtypeVal_Icc.contMDiffOn
    (isOrientationPreserving_intervalVal t).bijective

namespace Bordism

variable {d : ℕ} {Y : ClosedOrientedManifold d}

/-- A filling with the opposite orientation, as a filling of the reversed boundary. -/
def flip (W : Bordism (ClosedOrientedManifold.empty d) Y) :
    Bordism (ClosedOrientedManifold.empty d) Y.reverse where
  carrier := W.carrier
  orientation := -W.orientation
  inCollar := W.inCollar
  outCollar := W.outCollar
  isOpenEmbedding_inCollar := W.isOpenEmbedding_inCollar
  isOpenEmbedding_outCollar := W.isOpenEmbedding_outCollar
  isLocalDiffeomorph_inCollar := W.isLocalDiffeomorph_inCollar
  isLocalDiffeomorph_outCollar := W.isLocalDiffeomorph_outCollar
  isOrientationPreserving_inCollar := fun p => isEmptyElim p.1
  isOrientationReversing_outCollar := by
    have e : (Y.reverse).collarOrientation = -Y.collarOrientation :=
      ManifoldOrientation.ext (funext fun p => prodOrientation_neg_left _ _)
    rw [e]
    exact isOrientationPreserving_neg_neg_iff.2 W.isOrientationReversing_outCollar
  disjoint_collars := W.disjoint_collars
  boundary_eq := W.boundary_eq

/-- The identity cylinder read from the empty manifold to the two copies of its boundary. -/
abbrev bentCylinder (S : ClosedOrientedManifold d) :
    Bordism (ClosedOrientedManifold.empty d) (S.reverse.disjointUnion S) :=
  (cylinder (Diffeomorph.refl (𝓡 d) S.carrier ∞) (isOrientationPreserving_id S.orientation)).bend

/-- A point of the cylinder off the boundary of the bent cylinder is at an interior time. -/
theorem mem_Ioo_of_away {S : ClosedOrientedManifold d} {w : S.carrier × Icc (0 : ℝ) 1}
    (hw : ∀ y, (bentCylinder S).outCollar (y, 0) ≠ w) : (w.2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨w.2.2.1.lt_of_ne fun h => hw (Sum.inl w.1) ?_,
    w.2.2.2.lt_of_ne fun h => hw (Sum.inr w.1) ?_⟩
  · exact (Manifold.cylinderCollarBot_zero w.1).trans (Prod.ext rfl (Subtype.ext h))
  · exact (Manifold.cylinderCollarTop_zero w.1).trans (Prod.ext rfl (Subtype.ext h.symm))

/-- The bent cylinder glued to its reverse is the product with the circle: the two copies go the
two ways round from the time `1` to the time `0`. -/
theorem exists_diffeomorph_bentDouble (S : ClosedOrientedManifold 2)
    (N : ClosedOrientedManifold 3)
    (e : (S.carrier × Circle) ≃ₘ^∞⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ N.carrier)
    (he : IsOrientationPreserving (S.reverse.orientation.prod TQFT.circleOrientation)
      N.orientation e) :
    ∃ Ψ : ((bentCylinder S).comp (bentCylinder S).reverse).carrier
        ≃ₘ^∞⟮collarModel 2, 𝓡 3⟯ N.carrier,
      (∀ w : S.carrier × Icc (0 : ℝ) 1,
        Ψ (((bentCylinder S).gluing (bentCylinder S).reverse).inl w) =
          e (w.1, Circle.exp (π * (1 - (w.2 : ℝ))))) ∧
      IsOrientationPreserving ((bentCylinder S).comp (bentCylinder S).reverse).orientation
        N.orientation Ψ := by
  set B := bentCylinder S
  let g : ℝ → ℝ → Circle := fun ε t => Circle.exp (ε * π * t + (-ε * π))
  let f : ℝ → S.carrier × Icc (0 : ℝ) 1 → N.carrier := fun ε w => e (w.1, g ε w.2)
  let σ : (S.reverse.carrier ⊕ S.carrier) × ℝ → N.carrier := fun p =>
    Sum.elim (fun y => e (y, Circle.exp (π * p.2 + π))) (fun y => e (y, Circle.exp (-π * p.2 + 0)))
      p.1
  have hpi : π ≠ 0 := pi_pos.ne'
  have hg : ∀ ε : ℝ, ε ≠ 0 → IsLocalDiffeomorph 𝓘(ℝ) (𝓡 1) ∞ (g ε) := fun ε hε =>
    TQFT.isLocalDiffeomorph_circleExp.comp (Neck.isLocalDiffeomorph_affine (mul_ne_zero hε hpi) _)
  have hσ : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ σ := by
    have h : ∀ a b : ℝ, a ≠ 0 → IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞
        fun p : S.carrier × ℝ => e (p.1, Circle.exp (a * p.2 + b)) := fun a b ha =>
      e.isLocalDiffeomorph.comp ((Diffeomorph.refl (𝓡 2) S.carrier ∞).isLocalDiffeomorph.prodMap
        (TQFT.isLocalDiffeomorph_circleExp.comp (Neck.isLocalDiffeomorph_affine ha b)))
    rintro ⟨y | y, s⟩
    · exact ((isLocalDiffeomorph_inl (M' := S.carrier) y).prodMap
        ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph s)).of_comp_right (h π π hpi (y, s))
    · exact ((isLocalDiffeomorph_inr (M' := S.reverse.carrier) y).prodMap
        ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph s)).of_comp_right
          (h (-π) 0 (neg_ne_zero.2 hpi) (y, s))
  have hval : ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 16 →
      Manifold.collarProfile (Manifold.halfLineCoord (Manifold.halfLineMk u)) = u := fun u h0 h1 =>
    by
    rw [Manifold.halfLineCoord_mk, max_eq_left h0, Manifold.collarProfile_of_le h1]
  have hint : ∀ ε : ℝ, ε ≠ 0 → ∀ w ∈ (B.gluing B.reverse).away₁,
      IsLocalDiffeomorphAt (collarModel 2) (𝓡 3) ∞ (f ε) w := fun ε hε w hw =>
    ((((Diffeomorph.refl (𝓡 2) S.carrier ∞).isLocalDiffeomorph w.1).prodMap
      ((isLocalDiffeomorphAt_intervalVal (mem_Ioo_of_away fun y hy => hw ⟨y, hy⟩)).comp _ _
        (hg ε hε _))).comp _ _ (e.isLocalDiffeomorph _))
  have hgd : ∀ ε : ℝ, MDifferentiable (𝓡∂ 1) (𝓡 1) (g ε ∘ (Subtype.val : Icc (0 : ℝ) 1 → ℝ)) :=
    fun ε => (contMDiff_circleExp.mdifferentiable one_ne_zero).comp
      (((differentiable_id.const_mul (ε * π)).add_const (-ε * π)).mdifferentiable.comp
        (contMDiff_subtypeVal_Icc.mdifferentiable (n := 1) one_ne_zero))
  have hgo : ∀ t : Icc (0 : ℝ) 1,
      PreservesOrientationAt (ManifoldOrientation.Icc 0 1) TQFT.circleOrientation
          (g 1 ∘ Subtype.val) t ∧
        PreservesOrientationAt (ManifoldOrientation.Icc 0 1) (-TQFT.circleOrientation)
          (g (-1) ∘ Subtype.val) t := fun t => by
    have hv : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) t :=
      contMDiff_subtypeVal_Icc.mdifferentiableAt (n := 1) one_ne_zero
    have he1 : ∀ s, MDifferentiableAt 𝓘(ℝ) (𝓡 1) Circle.exp s := fun s =>
      contMDiff_circleExp.mdifferentiableAt one_ne_zero
    constructor
    · refine PreservesOrientationAt.comp (g := Circle.exp)
        (TQFT.isOrientationPreserving_circleExp _)
        ((preservesOrientationAt_line_of_deriv_pos (g := fun s : ℝ => 1 * π * s + (-1 * π))
          ?_).comp (isOrientationPreserving_intervalVal t)
            (by exact ((differentiableAt_id.const_mul _).add_const _).mdifferentiableAt) hv)
        (he1 _) (((differentiableAt_id.const_mul _).add_const _).mdifferentiableAt.comp t hv)
      simp [pi_pos]
    · refine PreservesOrientationAt.comp (g := Circle.exp)
        (preservesOrientationAt_neg_neg_iff.2 (TQFT.isOrientationPreserving_circleExp _))
        ((preservesOrientationAt_line_of_deriv_neg (g := fun s : ℝ => -1 * π * s + (- -1 * π))
          ?_).comp (isOrientationPreserving_intervalVal t)
            (by exact ((differentiableAt_id.const_mul _).add_const _).mdifferentiableAt) hv)
        (he1 _) (((differentiableAt_id.const_mul _).add_const _).mdifferentiableAt.comp t hv)
      simp [pi_pos]
  have hsign : S.reverse.orientation.prod TQFT.circleOrientation =
      -(S.orientation.prod TQFT.circleOrientation) :=
    ManifoldOrientation.ext (funext fun p => prodOrientation_neg_left _ _)
  have ho : IsOrientationPreserving S.cylinderOrientation N.orientation (f (-1)) := by
    intro w
    refine PreservesOrientationAt.comp (g := e) (he _) ?_ (e.mdifferentiable (by simp) _)
      (mdifferentiableAt_id.prodMap (hgd (-1) w.2))
    have h := (isOrientationPreserving_id S.orientation).prodMap
      (show IsOrientationPreserving (ManifoldOrientation.Icc 0 1) (-TQFT.circleOrientation)
        (g (-1) ∘ Subtype.val) from fun t => (hgo t).2) mdifferentiable_id (hgd (-1)) w
    rw [hsign, ManifoldOrientation.neg_prod_right]
    exact h
  have ho' : IsOrientationPreserving (-S.cylinderOrientation) N.orientation (f 1) := by
    intro w
    refine PreservesOrientationAt.comp (g := e) (he _) ?_ (e.mdifferentiable (by simp) _)
      (mdifferentiableAt_id.prodMap (hgd 1 w.2))
    rw [hsign]
    exact preservesOrientationAt_neg_neg_iff.2
      ((isOrientationPreserving_id S.orientation).prodMap
        (show IsOrientationPreserving (ManifoldOrientation.Icc 0 1) TQFT.circleOrientation
          (g 1 ∘ Subtype.val) from fun t => (hgo t).1) mdifferentiable_id (hgd 1) w)
  have hmeet : ∀ {ε δ : ℝ} {a b : S.carrier × Icc (0 : ℝ) 1}, f ε a = f δ b →
      a.1 = b.1 ∧ ∃ m : ℤ, ε * ((a.2 : ℝ) - 1) = δ * ((b.2 : ℝ) - 1) + 2 * m := by
    intro ε δ a b h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj (e.injective h)
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h₂
    refine ⟨h₁, m, mul_left_cancel₀ hpi ?_⟩
    linarith
  have hm01 : ∀ {m : ℤ}, -2 < (2 * m : ℝ) → (2 * m : ℝ) < 2 → m = 0 := fun {m} h h' => by
    have h1 : (-1 : ℤ) < m := by exact_mod_cast (show (-1 : ℝ) < m by linarith)
    have h2 : m < (1 : ℤ) := by exact_mod_cast (show (m : ℝ) < 1 by linarith)
    omega
  have hinj : ∀ ε : ℝ, |ε| = 1 → Injective (f ε) := fun ε hε a b h => by
    obtain ⟨h₁, m, hm⟩ := hmeet h
    have hb : |ε * ((a.2 : ℝ) - 1) - ε * ((b.2 : ℝ) - 1)| < 2 := by
      rw [← mul_sub, abs_mul, hε, one_mul, abs_lt]
      constructor <;> linarith [a.2.2.1, a.2.2.2, b.2.2.1, b.2.2.2]
    obtain rfl := hm01 (m := m) (by linarith [(abs_lt.1 hb).1]) (by linarith [(abs_lt.1 hb).2])
    refine Prod.ext h₁ (Subtype.ext ?_)
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).1 hε with rfl | rfl <;> push_cast at hm <;> linarith
  have hcover : range (f (-1)) ∪ range (f 1) = univ := by
    refine eq_univ_of_forall fun z => ?_
    obtain ⟨⟨y, u⟩, rfl⟩ := e.surjective z
    obtain ⟨θ, hθ, rfl⟩ : ∃ θ ∈ Ioc (-π) π, Circle.exp θ = u :=
      ⟨_, ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩, Circle.exp_arg u⟩
    rcases le_total 0 θ with h | h
    · refine .inl ⟨(y, ⟨1 - θ / π, sub_nonneg.2 ((div_le_one pi_pos).2 hθ.2),
        sub_le_self _ (div_nonneg h pi_pos.le)⟩), ?_⟩
      refine congrArg (fun v => e (y, Circle.exp v)) ?_
      field_simp
      ring
    · refine .inr ⟨(y, ⟨1 + θ / π, ?_, by linarith [div_nonpos_of_nonpos_of_nonneg h pi_pos.le]⟩),
        ?_⟩
      · have : -1 ≤ θ / π := by rw [le_div_iff₀ pi_pos]; linarith [hθ.1]
        linarith
      refine congrArg (fun v => e (y, Circle.exp v)) ?_
      field_simp
      ring
  have hs₁ : ∀ (y : S.reverse.carrier ⊕ S.carrier) (s : ℝ), 0 ≤ s → s ≤ 1 / 16 →
      f (-1) (B.outCollar (y, Manifold.halfLineMk s)) = σ (y, -s) := fun y s h0 h => by
    rcases y with y | y
    · refine congrArg (fun v => e (y, v)) (Circle.exp_eq_exp.2 ⟨0, ?_⟩)
      show -1 * π * Manifold.collarProfile _ + _ = _
      rw [hval _ h0 h]
      push_cast; ring
    · refine congrArg (fun v => e (y, v)) (Circle.exp_eq_exp.2 ⟨0, ?_⟩)
      show -1 * π * (1 - Manifold.collarProfile _) + _ = _
      simp only [id_eq]
      rw [hval _ h0 h]
      push_cast; ring
  have hs₂ : ∀ (y : S.reverse.carrier ⊕ S.carrier) (s : ℝ), 0 ≤ s → s ≤ 1 / 16 →
      f 1 (B.reverse.inCollar (y, Manifold.halfLineMk s)) = σ (y, s) := fun y s h0 h => by
    rcases y with y | y
    · refine congrArg (fun v => e (y, v)) (Circle.exp_eq_exp.2 ⟨-1, ?_⟩)
      show 1 * π * Manifold.collarProfile _ + _ = _
      rw [hval _ h0 h]
      push_cast; ring
    · refine congrArg (fun v => e (y, v)) (Circle.exp_eq_exp.2 ⟨0, ?_⟩)
      show 1 * π * (1 - Manifold.collarProfile _) + _ = _
      simp only [id_eq]
      rw [hval _ h0 h]
      push_cast; ring
  have hsec : ∀ a b, f (-1) a = f 1 b → ∃ y,
      (B.gluing B.reverse).collar₁ (y, 0) = a ∧ (B.gluing B.reverse).collar₂ (y, 0) = b :=
    fun a b h => by
    obtain ⟨a₁, a₂⟩ := a
    obtain ⟨b₁, b₂⟩ := b
    obtain ⟨h₁, m, hm⟩ := hmeet h
    dsimp only at h₁ hm
    subst h₁
    have h2 : (2 * m : ℝ) = 2 - a₂ - b₂ := by linarith
    have hcases : m = 0 ∨ m = 1 := by
      have h1 : (-1 : ℤ) < m := by
        exact_mod_cast (show (-1 : ℝ) < m by linarith [a₂.2.2, b₂.2.2])
      have h3 : m < (2 : ℤ) := by
        exact_mod_cast (show (m : ℝ) < 2 by linarith [a₂.2.1, b₂.2.1])
      omega
    rcases hcases with rfl | rfl <;> push_cast at h2
    · refine ⟨Sum.inr a₁, ?_, ?_⟩ <;>
        refine (Manifold.cylinderCollarTop_zero a₁).trans (Prod.ext rfl (Subtype.ext ?_))
      · show (1 : ℝ) = _; linarith [a₂.2.2, b₂.2.2]
      · show (1 : ℝ) = _; linarith [a₂.2.2, b₂.2.2]
    · refine ⟨Sum.inl a₁, ?_, ?_⟩ <;>
        refine (Manifold.cylinderCollarBot_zero a₁).trans (Prod.ext rfl (Subtype.ext ?_))
      · show (0 : ℝ) = _; linarith [a₂.2.1, b₂.2.1]
      · show (0 : ℝ) = _; linarith [a₂.2.1, b₂.2.1]
  obtain ⟨Ψ, hl, hr⟩ := Bordism.exists_diffeomorph_comp_of_closed B B.reverse
    (hint (-1) (by norm_num)) (hint 1 one_ne_zero) (fun y => hσ (y, 0)) hs₁ hs₂
    (hinj (-1) (by norm_num)) (hinj 1 (by norm_num))
    (fun a b h => (hsec a b h).imp fun _ h => ⟨h.1.symm, h.2.symm⟩)
    (fun z => hcover.ge (mem_univ z))
  refine ⟨Ψ, fun w => (hl w).trans (congrArg (fun v => e (w.1, Circle.exp v)) (by ring)),
    Manifold.CollarGluing.isOrientationPreserving_of_away _
      (hc₁ := B.isOrientationPreserving_gluing₁ B.reverse)
      (hc₂ := B.isOrientationReversing_gluing₂ B.reverse) Ψ.isLocalDiffeomorph
      (fun w _ => ?_) fun w _ => ?_⟩
  · exact PreservesOrientationAt.congr (ho w) (.of_forall hl)
  · exact PreservesOrientationAt.congr (ho' w) (.of_forall hr)

end Bordism

end Canon

end
