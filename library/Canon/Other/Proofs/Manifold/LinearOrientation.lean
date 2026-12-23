import Mathlib.LinearAlgebra.Orientation
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Orientations of finite-dimensional real vector spaces and linear maps

Mathlib's `Orientation ℝ E ι` is a ray of top alternating forms. This file says when a frame is
positive for an orientation and when a linear map between possibly different spaces carries one
orientation to another. Both notions make sense in dimension zero, where an orientation is a sign.
-/

noncomputable section

open Module

namespace Canon

variable {E F G : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G]

/-- A tuple of vectors is a positive frame for an orientation if a form representing the
orientation takes a positive value on it.

-/
def IsPositiveFrame {ι : Type*} (o : Orientation ℝ E ι) (v : ι → E) : Prop :=
  ∃ (f : E [⋀^ι]→ₗ[ℝ] ℝ) (hf : f ≠ 0), rayOfNeZero ℝ f hf = o ∧ 0 < f v

section Frame

variable {ι : Type*} {o : Orientation ℝ E ι} {f : E [⋀^ι]→ₗ[ℝ] ℝ} {v : ι → E}

theorem isPositiveFrame_rayOfNeZero (hf : f ≠ 0) :
    IsPositiveFrame (rayOfNeZero ℝ f hf) v ↔ 0 < f v := by
  constructor
  · rintro ⟨g, hg, hgf, hv⟩
    obtain ⟨r, hr, hrf⟩ := ((ray_eq_iff hg hf).1 hgf).exists_pos_left hg hf
    simpa [← hrf] using mul_pos hr hv
  · exact fun hv => ⟨f, hf, rfl, hv⟩

theorem isPositiveFrame_neg_rayOfNeZero (hf : f ≠ 0) :
    IsPositiveFrame (-rayOfNeZero ℝ f hf) v ↔ f v < 0 := by
  rw [neg_rayOfNeZero, isPositiveFrame_rayOfNeZero]
  simp

theorem IsPositiveFrame.not_neg (h : IsPositiveFrame o v) : ¬IsPositiveFrame (-o) v := by
  induction o using Module.Ray.ind with | h f hf =>
  rw [isPositiveFrame_rayOfNeZero] at h
  rw [isPositiveFrame_neg_rayOfNeZero]
  linarith

theorem Basis.isPositiveFrame_orientation [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ E) :
    IsPositiveFrame b.orientation v ↔ 0 < b.det v :=
  isPositiveFrame_rayOfNeZero _

theorem isPositiveFrame_orientation_self [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ E) :
    IsPositiveFrame b.orientation (b : ι → E) := by
  simp [Basis.isPositiveFrame_orientation, Basis.det_self]

end Frame

/-- The index change between frames of two spaces of equal dimension. -/
def frameMap (A : E →ₗ[ℝ] F) (h : finrank ℝ F = finrank ℝ E) (v : Fin (finrank ℝ E) → E) :
    Fin (finrank ℝ F) → F :=
  fun i => A (v (Fin.cast h i))

/-- A linear map carries the orientation `o` to the orientation `o'` if the dimensions agree and
a frame is positive for `o` exactly if its image is positive for `o'`. Between finite-dimensional
spaces a map that does so is bijective.

-/
def PreservesOrientation (A : E →ₗ[ℝ] F) (o : Orientation ℝ E (Fin (finrank ℝ E)))
    (o' : Orientation ℝ F (Fin (finrank ℝ F))) : Prop :=
  ∃ h : finrank ℝ F = finrank ℝ E,
    ∀ v, IsPositiveFrame o v ↔ IsPositiveFrame o' (frameMap A h v)

variable {A : E →ₗ[ℝ] F} {B : F →ₗ[ℝ] G} {o : Orientation ℝ E (Fin (finrank ℝ E))}
  {o' o'' : Orientation ℝ F (Fin (finrank ℝ F))} {p : Orientation ℝ G (Fin (finrank ℝ G))}

theorem PreservesOrientation.finrank_eq (hA : PreservesOrientation A o o') :
    finrank ℝ F = finrank ℝ E :=
  hA.1

theorem preservesOrientation_id (o : Orientation ℝ E (Fin (finrank ℝ E))) :
    PreservesOrientation LinearMap.id o o :=
  ⟨rfl, fun _ => Iff.rfl⟩

theorem PreservesOrientation.comp (hA : PreservesOrientation A o o')
    (hB : PreservesOrientation B o' p) : PreservesOrientation (B ∘ₗ A) o p := by
  obtain ⟨hA, hA'⟩ := hA
  obtain ⟨hB, hB'⟩ := hB
  exact ⟨hB.trans hA, fun v => (hA' v).trans (hB' _)⟩

/-- The value of a form on the image of a basis decides whether orientations are preserved. -/
theorem preservesOrientation_rayOfNeZero_iff {f : E [⋀^Fin (finrank ℝ E)]→ₗ[ℝ] ℝ}
    {g : F [⋀^Fin (finrank ℝ F)]→ₗ[ℝ] ℝ} (hf : f ≠ 0) (hg : g ≠ 0)
    (h : finrank ℝ F = finrank ℝ E) (b : Basis (Fin (finrank ℝ E)) ℝ E) :
    PreservesOrientation A (rayOfNeZero ℝ f hf) (rayOfNeZero ℝ g hg) ↔
      0 < f b * g (frameMap A h b) := by
  set g' := (g.domDomCongr (finCongr h)).compLinearMap A with hg'_def
  have hg' : ∀ v, g (frameMap A h v) = g' v := fun v => rfl
  have e1 : ∀ v, f v = f b * b.det v := fun v => by
    conv_lhs => rw [f.eq_smul_basis_det b]
    simp
  have e2 : ∀ v, g' v = g' b * b.det v := fun v => by
    conv_lhs => rw [g'.eq_smul_basis_det b]
    simp
  have hfb : f b ≠ 0 := f.map_basis_ne_zero_iff b |>.2 hf
  have key : PreservesOrientation A (rayOfNeZero ℝ f hf) (rayOfNeZero ℝ g hg) ↔
      ∀ v, 0 < f b * b.det v ↔ 0 < g' b * b.det v := by
    simp [PreservesOrientation, isPositiveFrame_rayOfNeZero, h, hg', ← e1, ← e2]
  rw [key, hg']
  constructor
  · intro hall
    rcases hfb.lt_or_gt with hneg | hpos
    · rcases isEmpty_or_nonempty (Fin (finrank ℝ E)) with he | hne
      · have hb : ∀ v, b.det v = 1 := fun v => by
          rw [show v = b from Subsingleton.elim _ _, b.det_self]
        have hg'b : g' b ≠ 0 := by
          have : IsEmpty (Fin (finrank ℝ F)) := by rw [h]; exact he
          intro h0
          exact hg (AlternatingMap.ext fun w => by
            rw [show w = frameMap A h b from Subsingleton.elim _ _, hg', h0]; rfl)
        have := hall b
        rw [hb, mul_one, mul_one] at this
        exact mul_pos_of_neg_of_neg hneg
          (lt_of_le_of_ne (not_lt.1 fun h0 => absurd (this.2 h0) hneg.not_gt) hg'b)
      · have := hall (b.unitsSMul (Function.update 1 (Classical.arbitrary _) (-1)))
        have hd : b.det (b.unitsSMul (Function.update 1 (Classical.arbitrary _) (-1))) = -1 := by
          rw [Basis.det_unitsSMul_self, ← Units.coe_prod,
            Finset.prod_update_of_mem (Finset.mem_univ _)]
          simp
        rw [hd] at this
        exact mul_pos_of_neg_of_neg hneg (by linarith [this.1 (by linarith)])
    · exact mul_pos hpos (by simpa [b.det_self] using (hall b).1 (by simpa [b.det_self] using hpos))
  · intro hpos v
    rcases (mul_pos_iff.1 hpos) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [mul_pos_iff_of_pos_left h1, mul_pos_iff_of_pos_left h2]
    · constructor <;> intro h3 <;> nlinarith [mul_pos_of_neg_of_neg h1 h2]

theorem preservesOrientation_neg_iff [FiniteDimensional ℝ E] :
    PreservesOrientation A (-o) (-o') ↔ PreservesOrientation A o o' := by
  induction o using Module.Ray.ind with | h f hf =>
  induction o' using Module.Ray.ind with | h g hg =>
  by_cases h : finrank ℝ F = finrank ℝ E
  · simp [neg_rayOfNeZero, preservesOrientation_rayOfNeZero_iff _ _ h (finBasis ℝ E)]
  · simp [PreservesOrientation, h]

theorem PreservesOrientation.not_neg [FiniteDimensional ℝ E]
    (hA : PreservesOrientation A o o') : ¬PreservesOrientation A o (-o') := by
  induction o using Module.Ray.ind with | h f hf =>
  induction o' using Module.Ray.ind with | h g hg =>
  have h := hA.1
  rw [preservesOrientation_rayOfNeZero_iff hf hg h (finBasis ℝ E)] at hA
  rw [neg_rayOfNeZero, preservesOrientation_rayOfNeZero_iff _ _ h (finBasis ℝ E)]
  simp
  linarith

theorem preservesOrientation_or_neg [FiniteDimensional ℝ E] (hA : Function.Bijective A)
    (o : Orientation ℝ E (Fin (finrank ℝ E))) (o' : Orientation ℝ F (Fin (finrank ℝ F))) :
    PreservesOrientation A o o' ∨ PreservesOrientation A o (-o') := by
  induction o using Module.Ray.ind with | h f hf =>
  induction o' using Module.Ray.ind with | h g hg =>
  let e := LinearEquiv.ofBijective A hA
  let b := finBasis ℝ E
  have h : finrank ℝ F = finrank ℝ E := e.finrank_eq.symm
  have hg' : g (frameMap A h b) ≠ 0 := by
    have : frameMap A h b = ((b.map e).reindex (finCongr h.symm)) := by
      funext i; simp [frameMap, e]
    rw [this]
    exact (g.map_basis_ne_zero_iff _).2 hg
  rw [neg_rayOfNeZero, preservesOrientation_rayOfNeZero_iff _ _ h b,
    preservesOrientation_rayOfNeZero_iff _ _ h b, AlternatingMap.neg_apply, mul_neg, neg_pos]
  exact ((mul_ne_zero ((f.map_basis_ne_zero_iff b).2 hf) hg').lt_or_gt).symm

theorem PreservesOrientation.unique [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hA : PreservesOrientation A o o') (hA' : PreservesOrientation A o o'') : o' = o'' := by
  by_contra hne
  rw [← ne_eq, Orientation.ne_iff_eq_neg _ _ (by simp)] at hne
  exact hA'.not_neg (hne ▸ hA)

/-- An isomorphism with inverse `B` reverses the relation of preserving orientations. -/
theorem PreservesOrientation.symm {B : F →ₗ[ℝ] E} (hA : PreservesOrientation A o o')
    (hAB : ∀ y, A (B y) = y) : PreservesOrientation B o' o := by
  obtain ⟨h, hA⟩ := hA
  refine ⟨h.symm, fun w => ?_⟩
  rw [hA (frameMap B h.symm w)]
  have : frameMap A h (frameMap B h.symm w) = w := by
    funext i; simp [frameMap, hAB]
  rw [this]

theorem PreservesOrientation.bijective [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hA : PreservesOrientation A o o') : Function.Bijective A := by
  have h := hA.1
  induction o using Module.Ray.ind with | h f hf =>
  induction o' using Module.Ray.ind with | h g hg =>
  rw [preservesOrientation_rayOfNeZero_iff hf hg h (finBasis ℝ E)] at hA
  have hinj : Function.Injective A := by
    have hli : LinearIndependent ℝ (frameMap A h (finBasis ℝ E)) := by
      by_contra hd
      rw [g.map_linearDependent _ hd, mul_zero] at hA
      exact lt_irrefl _ hA
    have hsur : Function.Surjective A := by
      rw [← LinearMap.range_eq_top, eq_top_iff,
        ← hli.span_eq_top_of_card_eq_finrank' (by simp), Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact LinearMap.mem_range_self A _
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h.symm).2 hsur
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h.symm).1 hinj⟩

/-- A map is determined to preserve orientations by a composite with a preserving first map. -/
theorem PreservesOrientation.of_comp_right [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hA : PreservesOrientation A o o') (hBA : PreservesOrientation (B ∘ₗ A) o p) :
    PreservesOrientation B o' p := by
  let e := LinearEquiv.ofBijective A hA.bijective
  have he : PreservesOrientation e.symm.toLinearMap o' o :=
    hA.symm (B := e.symm.toLinearMap) fun y => e.apply_symm_apply y
  convert he.comp hBA using 1
  ext y
  exact (congrArg B (e.apply_symm_apply y)).symm

/-- A map is determined to preserve orientations by a composite with a preserving second map. -/
theorem PreservesOrientation.of_comp_left [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    (hB : PreservesOrientation B o' p) (hBA : PreservesOrientation (B ∘ₗ A) o p) :
    PreservesOrientation A o o' := by
  let e := LinearEquiv.ofBijective B hB.bijective
  have he : PreservesOrientation e.symm.toLinearMap p o' :=
    hB.symm (B := e.symm.toLinearMap) fun y => e.apply_symm_apply y
  convert hBA.comp he using 1
  ext y
  exact (e.symm_apply_apply (A y)).symm

/-- Preserving one orientation of a space is the same as having positive determinant. -/
theorem preservesOrientation_self_iff_det_pos [FiniteDimensional ℝ E] (f : E →ₗ[ℝ] E)
    (o : Orientation ℝ E (Fin (finrank ℝ E))) :
    PreservesOrientation f o o ↔ 0 < LinearMap.det f := by
  induction o using Module.Ray.ind with | h g hg =>
  let b := finBasis ℝ E
  have : g (frameMap f rfl b) = LinearMap.det f * g b := by
    have hb : frameMap f rfl b = f ∘ b := rfl
    rw [hb]
    conv_lhs => rw [g.eq_smul_basis_det b]
    simp [Basis.det_comp, b.det_self, mul_comm]
  rw [preservesOrientation_rayOfNeZero_iff _ _ rfl b, this]
  have hne : g b ≠ 0 := (g.map_basis_ne_zero_iff b).2 hg
  have : 0 < g b * g b := mul_self_pos.2 hne
  constructor <;> intro h <;> nlinarith

/-- The orientation that a linear isomorphism gives to its target. -/
def pushOrientation (e : E ≃ₗ[ℝ] F) (o : Orientation ℝ E (Fin (finrank ℝ E))) :
    Orientation ℝ F (Fin (finrank ℝ F)) :=
  Orientation.reindex ℝ F (finCongr e.finrank_eq) (Orientation.map _ e o)

theorem preservesOrientation_push (e : E ≃ₗ[ℝ] F) (o : Orientation ℝ E (Fin (finrank ℝ E))) :
    PreservesOrientation e.toLinearMap o (pushOrientation e o) := by
  induction o using Module.Ray.ind with | h f hf =>
  refine ⟨e.finrank_eq.symm, fun v => ?_⟩
  simp [pushOrientation, isPositiveFrame_rayOfNeZero, frameMap]

section Continuity

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Preserving given orientations is an open condition on linear maps. -/
theorem isOpen_setOf_preservesOrientation (o : Orientation ℝ E (Fin (finrank ℝ E)))
    (o' : Orientation ℝ F (Fin (finrank ℝ F))) :
    IsOpen {A : E →L[ℝ] F | PreservesOrientation A.toLinearMap o o'} := by
  by_cases h : finrank ℝ F = finrank ℝ E
  · induction o using Module.Ray.ind with | h f hf =>
    induction o' using Module.Ray.ind with | h g hg =>
    simp_rw [preservesOrientation_rayOfNeZero_iff hf hg h (finBasis ℝ E)]
    refine isOpen_lt continuous_const (continuous_const.mul ?_)
    have hc : ∀ w, g w = g (finBasis ℝ F) * ((finBasis ℝ F).toMatrix w).det := fun w => by
      conv_lhs => rw [g.eq_smul_basis_det (finBasis ℝ F)]
      simp [Basis.det_apply]
    refine Continuous.congr ?_ fun A => (hc _).symm
    refine continuous_const.mul (Continuous.matrix_det (continuous_matrix fun i j => ?_))
    simp only [Basis.toMatrix_apply, frameMap]
    show Continuous fun A : E →L[ℝ] F => (finBasis ℝ F).coord i (A _)
    exact ((finBasis ℝ F).coord i).continuous_of_finiteDimensional.comp
      ((ContinuousLinearMap.apply ℝ F _).continuous)
  · have he : {A : E →L[ℝ] F | PreservesOrientation A.toLinearMap o o'} = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun A hA => h hA.1
    rw [he]
    exact isOpen_empty

end Continuity

end Canon
