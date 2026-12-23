import Canon.Other.Proofs.StableHomotopy.MadsenTillmann
import Mathlib.Data.Matrix.Mul

/-!
# Rotations of the ambient coordinates

The rotation of the plane of two orthonormal vectors, fixing their complement, and the continuity of
a family of norm-preserving maps on one-point compactifications.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open OnePoint Topology Filter Set

variable {A : Type} [Fintype A]

theorem isCompact_dotProduct_self_le (R : ℝ) : IsCompact {w : A → ℝ | w ⬝ᵥ w ≤ R} := by
  refine (isCompact_univ_pi fun _ : A => isCompact_Icc (a := -(R + 1)) (b := R + 1)
    ).of_isClosed_subset (isClosed_le ?_ continuous_const) fun w hw k _ => ?_
  · unfold dotProduct
    fun_prop
  · have h : w k * w k ≤ R :=
      (Finset.single_le_sum (fun k _ => mul_self_nonneg (w k)) (Finset.mem_univ k)).trans hw
    exact ⟨by nlinarith [sq_nonneg (w k + 1)], by nlinarith [sq_nonneg (w k - 1)]⟩

/-- A family of maps preserving the square norm extends continuously to the points at infinity. -/
theorem continuous_onePointMap_of_dotProduct {X B : Type} [TopologicalSpace X] [Fintype B]
    {F : X → (A → ℝ) → B → ℝ} (hF : Continuous fun p : X × (A → ℝ) => F p.1 p.2)
    (h : ∀ x w, F x w ⬝ᵥ F x w = w ⬝ᵥ w) :
    Continuous fun p : X × OnePoint (A → ℝ) => OnePoint.map (F p.1) p.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨x, v⟩ => ?_
  induction v using OnePoint.rec with
  | infty =>
    refine (OnePoint.hasBasis_nhds_infty.tendsto_right_iff).2 fun K hK => ?_
    obtain ⟨R, hR⟩ := (hK.2.image_of_continuousOn
      (f := fun w : B → ℝ => w ⬝ᵥ w) (by unfold dotProduct; fun_prop)).bddAbove
    have hC : IsClosed ((↑) '' {w : A → ℝ | w ⬝ᵥ w ≤ R} : Set (OnePoint (A → ℝ))) :=
      OnePoint.isClosed_image_coe.2
        ⟨(isCompact_dotProduct_self_le R).isClosed, isCompact_dotProduct_self_le R⟩
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (x := (x, ∞))
      (hC.isOpen_compl.mem_nhds (by simp))] with p hp
    obtain ⟨y, w⟩ := p
    induction w using OnePoint.rec with
    | infty => simp
    | coe w =>
      refine Or.inl ⟨F y w, fun hw => hp ⟨w, ?_, rfl⟩, rfl⟩
      exact (h y w).symm.le.trans (hR ⟨_, hw, rfl⟩)
  | coe v =>
    exact ((IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe).continuousAt_iff
      (x := (x, v))).1 (continuous_coe.comp hF).continuousAt

/-- The rotation with cosine `c` and sine `s` of the plane of `u` and `e`. -/
def planeRotation (c s : ℝ) (u e : A → ℝ) : (A → ℝ) →ₗ[ℝ] A → ℝ where
  toFun w := w + ((c - 1) * (w ⬝ᵥ u) - s * (w ⬝ᵥ e)) • u +
    (s * (w ⬝ᵥ u) + (c - 1) * (w ⬝ᵥ e)) • e
  map_add' v w := by
    ext k
    simp [add_dotProduct]
    ring
  map_smul' a w := by
    ext k
    simp [smul_dotProduct]
    ring

theorem planeRotation_apply (c s : ℝ) (u e w : A → ℝ) :
    planeRotation c s u e w = w + ((c - 1) * (w ⬝ᵥ u) - s * (w ⬝ᵥ e)) • u +
      (s * (w ⬝ᵥ u) + (c - 1) * (w ⬝ᵥ e)) • e := rfl

theorem planeRotation_one_zero (u e w : A → ℝ) : planeRotation 1 0 u e w = w := by
  simp [planeRotation_apply]

theorem planeRotation_dotProduct {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) {u e : A → ℝ}
    (hu : u ⬝ᵥ u = 1) (he : e ⬝ᵥ e = 1) (hue : u ⬝ᵥ e = 0) (v w : A → ℝ) :
    planeRotation c s u e v ⬝ᵥ planeRotation c s u e w = v ⬝ᵥ w := by
  simp only [planeRotation_apply, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, hu, he, hue, dotProduct_comm e u, dotProduct_comm u w,
    dotProduct_comm e w]
  linear_combination ((v ⬝ᵥ u) * (w ⬝ᵥ u) + (v ⬝ᵥ e) * (w ⬝ᵥ e)) * hcs

theorem continuous_planeRotation (e : A → ℝ) :
    Continuous fun p : (ℝ × ℝ × (A → ℝ)) × (A → ℝ) =>
      planeRotation p.1.1 p.1.2.1 p.1.2.2 e p.2 := by
  simp only [planeRotation_apply, dotProduct]
  fun_prop

variable {ι : Type} [Fintype ι] {q : ℕ}

/-- A vector with the new first auxiliary coordinate zero. -/
def raiseVector (w : Ambient ι q) : Ambient ι (q + 1) :=
  Sum.elim (w ∘ Sum.inl) (Fin.cons 0 (w ∘ Sum.inr))

theorem raiseVector_dotProduct (v w : Ambient ι q) : raiseVector v ⬝ᵥ raiseVector w = v ⬝ᵥ w := by
  simp [raiseVector, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_succ]

omit [Fintype ι] in
theorem continuous_raiseVector : Continuous (raiseVector : Ambient ι q → _) := by
  refine continuous_pi fun k => ?_
  rcases k with a | a
  · exact continuous_apply (Sum.inl a)
  · induction a using Fin.cases with
    | zero => simpa [raiseVector] using continuous_const
    | succ a => simpa [raiseVector] using continuous_apply (Sum.inr a)

/-- The unit vector of the new first auxiliary coordinate. -/
def newAxis [DecidableEq ι] : Ambient ι (q + 1) := Pi.single (Sum.inr 0) 1

variable [DecidableEq ι]

theorem newAxis_dotProduct_self : (newAxis : Ambient ι (q + 1)) ⬝ᵥ newAxis = 1 := by
  simp [newAxis]

theorem raiseVector_dotProduct_newAxis (v : Ambient ι q) : raiseVector v ⬝ᵥ newAxis = 0 := by
  simp [newAxis, raiseVector]

omit [Fintype ι] in
theorem splitFirst_symm_apply (τ : ℝ) (v : Ambient ι q) :
    (splitFirst q).symm (τ, v) = raiseVector v + τ • newAxis := by
  funext k
  rcases k with a | a
  · simp [splitFirst, raiseVector, newAxis]
  · induction a using Fin.cases with
    | zero => simp [splitFirst, raiseVector, newAxis]
    | succ a => simp [splitFirst, raiseVector, newAxis, Fin.succ_ne_zero]

end StableHomotopy

end Canon

end
