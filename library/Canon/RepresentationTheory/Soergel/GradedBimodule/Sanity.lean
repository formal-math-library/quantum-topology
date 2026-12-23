import Canon.RepresentationTheory.Soergel.GradedBimodule
import Canon.Lemmas.Soergel.TwistedBimodule
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.TensorProduct.Maps

namespace GradedBimodule.Sanity

open CategoryTheory TensorProduct MvPolynomial TwistedBimodule

attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- Left multiplication with any right action is finitely generated (by `1`) on the left. -/
theorem isLeftFinite_twisted_id (φ : A →ₐ[ℚ] A) :
    Bimodule.IsLeftFinite ℚ (twisted (AlgHom.id ℚ A) φ) :=
  finite_leftRes_twisted_id φ

/-- If `A` acts on the left through `p ↦ p(0)`, the left module is `ℚ[x]` with `x` acting by
zero: finitely generated over `A` would make `ℚ[x]` finite-dimensional over `ℚ`. -/
theorem not_isLeftFinite_twisted_evalZero (φ : A →ₐ[ℚ] A) :
    ¬ Bimodule.IsLeftFinite ℚ (twisted evalZero φ) :=
  not_finite_leftRes_twisted_evalZero φ

/-- Sanity (R-molf-R): `ℚ[x]` with left multiplication and right action through `x ↦ 0`
(finitely generated on the left, not on the right) is an object of `ℚ[x]-molf-ℚ[x]`. -/
theorem exists_leftFinite_id_evalZero :
    ∃ M : Bimodule.LeftFinite ℚ A, M.obj = twisted (AlgHom.id ℚ A) evalZero :=
  ⟨⟨_, isLeftFinite_twisted_id evalZero⟩, rfl⟩

/-- Sanity (R-molf-R): `ℚ[x]` with left action through `x ↦ 0` and right multiplication
(finitely generated on the right and as a bimodule, not on the left) is not an object. -/
theorem not_exists_leftFinite_evalZero_id :
    ¬ ∃ M : Bimodule.LeftFinite ℚ A, M.obj = twisted evalZero (AlgHom.id ℚ A) := by
  rintro ⟨M, hM⟩
  have h := M.property
  rw [hM] at h
  exact not_isLeftFinite_twisted_evalZero _ h

/-- The regular bimodule `ℚ[x]` with its degree grading is a graded bimodule. -/
theorem isGrading_regular :
    Bimodule.IsGrading 𝒜 (twisted (AlgHom.id ℚ A) (AlgHom.id ℚ A)) (degGrading _ _) where
  isInternal := isInternal_degGrading _ _
  left_mem {i j r m} hr hm := by
    rw [mem_degGrading, twisted_smul, twistHom_tmul]
    rw [mem_degGrading] at hm
    simpa using SetLike.mul_mem_graded hr hm
  right_mem {i j r m} hr hm := by
    rw [mem_degGrading, twisted_smul, twistHom_tmul]
    rw [mem_degGrading] at hm
    simpa [mul_comm] using SetLike.mul_mem_graded hm hr

/-- The degree grading is compatible with left action through `x ↦ 0`. -/
theorem isGrading_evalZero_id :
    Bimodule.IsGrading 𝒜 (twisted evalZero (AlgHom.id ℚ A)) (degGrading _ _) where
  isInternal := isInternal_degGrading _ _
  left_mem {i j r m} hr hm := by
    rw [mem_degGrading, twisted_smul, twistHom_tmul]
    rw [mem_degGrading] at hm
    simp only [MulOpposite.unop_one, map_one, mul_one, evalZero_apply]
    by_cases hi : i = 0
    · subst hi
      rw [zero_add, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ hm
    · have hc : coeff 0 r = 0 := by
        by_contra hc
        exact hi (by simpa using (hr hc).symm)
      rw [hc, map_zero, zero_mul]
      exact zero_mem _
  right_mem {i j r m} hr hm := by
    rw [mem_degGrading, twisted_smul, twistHom_tmul]
    rw [mem_degGrading] at hm
    simpa [mul_comm] using SetLike.mul_mem_graded hm hr

/-- Sanity (graded bimodule): left multiplication with right action through `x ↦ 1` does not
make the degree grading a bimodule grading (`1 · x = 1` has degree `0`, not `1`). -/
theorem not_isGrading_id_evalOne :
    ¬ Bimodule.IsGrading 𝒜 (twisted (AlgHom.id ℚ A) evalOne) (degGrading _ _) := by
  intro h
  have h1 := h.right_mem (i := 1) (j := 0) (r := X ()) (m := (1 : A))
    (isWeightedHomogeneous_X (R := ℚ) wt ())
    (mem_degGrading.mpr (isWeightedHomogeneous_one (R := ℚ) wt))
  have e : twistHom (AlgHom.id ℚ A) evalOne ((1 : A) ⊗ₜ MulOpposite.op (X ())) * @id A 1 = 1 := by
    rw [twistHom_tmul]; simp [evalOne]
  change twistHom (AlgHom.id ℚ A) evalOne ((1 : A) ⊗ₜ MulOpposite.op (X ())) * @id A 1 ∈ 𝒜 (0 + 1)
    at h1
  rw [e, zero_add] at h1
  exact absurd (IsWeightedHomogeneous.inj_right one_ne_zero
    (isWeightedHomogeneous_one (R := ℚ) wt) h1) (by simp)

/-- Sanity (graded bimodule): left action through `x ↦ 1` with right multiplication does not
make the degree grading a bimodule grading (`x · 1 = 1` has degree `0`, not `1`). -/
theorem not_isGrading_evalOne_id :
    ¬ Bimodule.IsGrading 𝒜 (twisted evalOne (AlgHom.id ℚ A)) (degGrading _ _) := by
  intro h
  have h1 := h.left_mem (i := 1) (j := 0) (r := X ()) (m := (1 : A))
    (isWeightedHomogeneous_X (R := ℚ) wt ())
    (mem_degGrading.mpr (isWeightedHomogeneous_one (R := ℚ) wt))
  have e : twistHom evalOne (AlgHom.id ℚ A) ((X () : A) ⊗ₜ (1 : Aᵐᵒᵖ)) * @id A 1 = 1 := by
    rw [twistHom_tmul]; simp [evalOne]
  change twistHom evalOne (AlgHom.id ℚ A) ((X () : A) ⊗ₜ (1 : Aᵐᵒᵖ)) * @id A 1 ∈ 𝒜 (1 + 0) at h1
  rw [e, add_zero] at h1
  exact absurd (IsWeightedHomogeneous.inj_right one_ne_zero
    (isWeightedHomogeneous_one (R := ℚ) wt) h1) (by simp)

/-- Sanity (graded bimodule): the family whose every piece is the whole bimodule is not a grading
of the regular bimodule `ℚ[x]`, although both actions preserve it: the pieces of a grading are
independent, so two of them meet in zero, and `1 ≠ 0`. -/
theorem not_isGrading_top :
    ¬ Bimodule.IsGrading 𝒜 (twisted (AlgHom.id ℚ A) (AlgHom.id ℚ A)) (fun _ => ⊤) := by
  intro h
  have h01 : (⊤ : AddSubgroup (twisted (AlgHom.id ℚ A) (AlgHom.id ℚ A))) ⊓ ⊤ = ⊥ :=
    (h.isInternal.addSubgroup_iSupIndep.pairwiseDisjoint (zero_ne_one (α := ℤ))).eq_bot
  have h1 : (1 : A) ∈ (⊥ : AddSubgroup (twisted (AlgHom.id ℚ A) (AlgHom.id ℚ A))) := by
    rw [← h01]
    exact ⟨AddSubgroup.mem_top _, AddSubgroup.mem_top _⟩
  exact one_ne_zero (α := A) (AddSubgroup.mem_bot.mp h1)

/-- Sanity (graded bimodule): in any graded bimodule, distinct graded pieces meet in zero. -/
theorem grading_inf_eq_bot {k R : Type*} [CommRing k] [Ring R] [Algebra k R]
    {𝒜' : ℤ → Submodule k R} [GradedAlgebra 𝒜'] (M : GradedBimodule 𝒜') {i j : ℤ} (hij : i ≠ j) :
    M.grading i ⊓ M.grading j = ⊥ :=
  (M.isGrading.isInternal.addSubgroup_iSupIndep.pairwiseDisjoint hij).eq_bot

/-- `ℚ[x]` as a graded bimodule over itself. -/
noncomputable def regular :=
  GradedBimodule.mk (𝒜 := 𝒜) (twisted (AlgHom.id ℚ A) (AlgHom.id ℚ A)) (degGrading _ _)
    isGrading_regular

/-- `ℚ[x]` with left action through `x ↦ 0`, graded by degree. -/
noncomputable def evalZeroLeft :=
  GradedBimodule.mk (𝒜 := 𝒜) (twisted evalZero (AlgHom.id ℚ A)) (degGrading _ _)
    isGrading_evalZero_id

/-- Sanity (morphisms): right multiplication by `x` is a bimodule endomorphism of `ℚ[x]` but not
a degree-preserving one, so no morphism of graded bimodules sends `1` to `x`. -/
theorem not_exists_hom_one_eq_X :
    ¬ ∃ f : regular ⟶ regular, @id A ((GradedBimodule.Hom.hom f).hom (1 : A)) = X () := by
  rintro ⟨f, hf⟩
  have h0 : @id A ((GradedBimodule.Hom.hom f).hom (1 : A)) ∈ 𝒜 0 :=
    GradedBimodule.Hom.map_mem f (mem_degGrading.mpr (isWeightedHomogeneous_one (R := ℚ) wt))
  rw [hf] at h0
  exact absurd (IsWeightedHomogeneous.inj_right (X_ne_zero ()) h0
    (isWeightedHomogeneous_X (R := ℚ) wt ())) (by simp [wt])

/-- Sanity (R-molf^ℤ-R): the regular graded bimodule `ℚ[x]` is an object of `ℚ[x]-molf^ℤ-ℚ[x]`. -/
theorem exists_gradedLeftFinite_regular : ∃ M : GradedBimodule.LeftFinite 𝒜, M.obj = regular :=
  ⟨⟨regular, isLeftFinite_twisted_id _⟩, rfl⟩

/-- Sanity (R-molf^ℤ-R): the graded bimodule `ℚ[x]` with left action through `x ↦ 0` (cyclic as a
bimodule, not finitely generated on the left) is not an object of `ℚ[x]-molf^ℤ-ℚ[x]`. -/
theorem not_exists_gradedLeftFinite_evalZeroLeft :
    ¬ ∃ M : GradedBimodule.LeftFinite 𝒜, M.obj = evalZeroLeft := by
  rintro ⟨M, hM⟩
  have h := M.property
  rw [hM] at h
  exact not_isLeftFinite_twisted_evalZero _ h

/-- The degree grading shifted by one, `M(1)ᵢ = 𝒜ᵢ₊₁`. -/
noncomputable def shiftGrading (ψ φ : A →ₐ[ℚ] A) : ℤ → AddSubgroup (twisted ψ φ) :=
  fun i => (𝒜 (i + 1)).toAddSubgroup

theorem mem_shiftGrading {ψ φ : A →ₐ[ℚ] A} {i : ℤ} {m : twisted ψ φ} :
    m ∈ shiftGrading ψ φ i ↔ @id A m ∈ 𝒜 (i + 1) := Iff.rfl

theorem isInternal_shiftGrading (ψ φ : A →ₐ[ℚ] A) : DirectSum.IsInternal (shiftGrading ψ φ) := by
  have h𝒜 := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top 𝒜).mp
    (DirectSum.Decomposition.isInternal 𝒜)
  have h : DirectSum.IsInternal fun i => 𝒜 (i + 1) := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    exact ⟨h𝒜.1.comp (add_left_injective 1),
      ((Equiv.addRight (1 : ℤ)).iSup_comp (g := 𝒜)).trans h𝒜.2⟩
  exact h

/-- The regular bimodule `ℚ[x]` with its degree grading shifted by one is a graded bimodule. -/
theorem isGrading_regularShift :
    Bimodule.IsGrading 𝒜 (twisted (AlgHom.id ℚ A) (AlgHom.id ℚ A)) (shiftGrading _ _) where
  isInternal := isInternal_shiftGrading _ _
  left_mem {i j r m} hr hm := by
    rw [mem_shiftGrading, twisted_smul, twistHom_tmul]
    rw [mem_shiftGrading] at hm
    simpa [add_assoc] using SetLike.mul_mem_graded hr hm
  right_mem {i j r m} hr hm := by
    rw [mem_shiftGrading, twisted_smul, twistHom_tmul]
    rw [mem_shiftGrading] at hm
    simpa [mul_comm, add_right_comm] using SetLike.mul_mem_graded hm hr

/-- The shifted regular graded bimodule `ℚ[x](1)`. -/
noncomputable def regularShift :=
  GradedBimodule.mk (𝒜 := 𝒜) (twisted (AlgHom.id ℚ A) (AlgHom.id ℚ A)) (shiftGrading _ _)
    isGrading_regularShift

/-- Inhabitant (morphisms): multiplication by `x` is a degree-preserving bimodule map
`ℚ[x] → ℚ[x](1)`, the degree-one map `R → R(1)` of the source's shift convention. -/
theorem nonempty_hom_regular_regularShift :
    Nonempty (GradedBimodule.Hom regular regularShift) :=
  ⟨{ hom := mulX
     map_mem := fun {i m} hm => by
      show X () * @id A m ∈ 𝒜 (i + 1)
      have hm' : @id A m ∈ 𝒜 i := hm
      simpa [add_comm] using
        SetLike.mul_mem_graded (isWeightedHomogeneous_X (R := ℚ) wt ()) hm' }⟩

/-- Sanity (morphisms): the morphism `x · − : ℚ[x] → ℚ[x](1)` is nonzero. -/
theorem exists_hom_regular_regularShift_ne_zero :
    ∃ f : regular ⟶ regularShift, @id A ((GradedBimodule.Hom.hom f).hom (1 : A)) ≠ 0 :=
  ⟨⟨mulX, fun {i m} hm => by
    show X () * @id A m ∈ 𝒜 (i + 1)
    have hm' : @id A m ∈ 𝒜 i := hm
    simpa [add_comm] using SetLike.mul_mem_graded (isWeightedHomogeneous_X (R := ℚ) wt ()) hm'⟩,
    by
      change X () * @id A 1 ≠ 0
      simp⟩

/-- Inhabitant (morphisms): multiplication by `x`, as a degree-preserving bimodule map
`ℚ[x] → ℚ[x](1)` (nonzero, and not an identity: the degree-one map `R → R(1)`). -/
noncomputable def mulXHom : GradedBimodule.Hom regular regularShift where
  hom := mulX
  map_mem {i m} hm := by
    show X () * @id A m ∈ 𝒜 (i + 1)
    have hm' : @id A m ∈ 𝒜 i := hm
    simpa [add_comm] using SetLike.mul_mem_graded (isWeightedHomogeneous_X (R := ℚ) wt ()) hm'

/-- The inhabitant `mulXHom` is nonzero: it sends `1` to `x`. -/
theorem mulXHom_apply_one : @id A ((GradedBimodule.Hom.hom mulXHom).hom (1 : A)) = X () := by
  change X () * @id A 1 = X ()
  simp

section General

variable {k R : Type*} [CommRing k] [Ring R] [Algebra k R] {𝒜' : ℤ → Submodule k R}
  [GradedAlgebra 𝒜']

/-- Reindexing an internal direct sum of subgroups along a translation of the integers. -/
theorem isInternal_add_right {G : Type*} [AddCommGroup G] {B : ℤ → AddSubgroup G}
    (h : DirectSum.IsInternal B) (n : ℤ) : DirectSum.IsInternal fun i => B (i + n) := by
  have hB : DirectSum.IsInternal fun i => AddSubgroup.toIntSubmodule (B i) := h
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hB
  have hS : DirectSum.IsInternal fun i => AddSubgroup.toIntSubmodule (B (i + n)) := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    exact ⟨hB.1.comp (add_left_injective n), ((Equiv.addRight n).iSup_comp
      (g := fun i => AddSubgroup.toIntSubmodule (B i))).trans hB.2⟩
  exact hS

/-- Sanity (shift, for every object): the graded bimodule `M(n)` with `M(n)ᵢ = Mᵢ₊ₙ`, on the
same bimodule. Graded bimodules over any graded ring are closed under all shifts. -/
def shift (M : GradedBimodule 𝒜') (n : ℤ) : GradedBimodule 𝒜' where
  bimod := M.bimod
  grading i := M.grading (i + n)
  isGrading :=
    { isInternal := isInternal_add_right M.isGrading.isInternal n
      left_mem := fun {i j r m} hr hm => by
        have h := M.isGrading.left_mem hr hm
        rwa [← add_assoc] at h
      right_mem := fun {i j r m} hr hm => by
        have h := M.isGrading.right_mem hr hm
        rwa [add_right_comm] at h }

/-- The pieces of `M(n)` are those of `M`, moved by `n`. -/
theorem mem_shift_grading (M : GradedBimodule 𝒜') (n i : ℤ) (m : M.bimod) :
    m ∈ (shift M n).grading i ↔ m ∈ M.grading (i + n) :=
  Iff.rfl

/-- Every morphism of graded bimodules is also one between the shifts. -/
def shiftMap {M N : GradedBimodule 𝒜'} (f : GradedBimodule.Hom M N) (n : ℤ) :
    GradedBimodule.Hom (shift M n) (shift N n) where
  hom := f.hom
  map_mem hm := f.map_mem hm

/-- Both actions at once: in every graded bimodule, a homogeneous `r` acting on the
left and a homogeneous `s` acting on the right move a homogeneous element by both degrees. -/
theorem tmul_smul_mem_grading (M : GradedBimodule 𝒜') {i j l : ℤ} {r s : R} {m : M.bimod}
    (hr : r ∈ 𝒜' i) (hs : s ∈ 𝒜' l) (hm : m ∈ M.grading j) :
    (r ⊗ₜ[k] MulOpposite.op s) • m ∈ M.grading (i + (j + l)) := by
  have h : (r ⊗ₜ[k] MulOpposite.op s : R ⊗[k] Rᵐᵒᵖ) =
      (r ⊗ₜ[k] (1 : Rᵐᵒᵖ)) * ((1 : R) ⊗ₜ[k] MulOpposite.op s) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [h, mul_smul]
  exact M.isGrading.left_mem hr (M.isGrading.right_mem hs hm)

end General

/-- Sanity (shift): the one-off example `ℚ[x](1)` above is the general shift of `ℚ[x]`. -/
theorem regularShift_eq_shift : regularShift = shift regular 1 :=
  rfl

/-- Sanity (the right action raises degrees): in a graded bimodule over `ℚ[x]`, a homogeneous
element fixed by the right action of `x` is zero. A grading that only the left action respects
would not force this. -/
theorem eq_zero_of_right_X_smul_eq (M : GradedBimodule 𝒜) {j : ℤ} {m : M.bimod}
    (hm : m ∈ M.grading j) (h : ((1 : A) ⊗ₜ[ℚ] MulOpposite.op (X () : A)) • m = m) : m = 0 := by
  have h1 := M.isGrading.right_mem (isWeightedHomogeneous_X (R := ℚ) wt ()) hm
  rw [h] at h1
  have hmem : m ∈ M.grading j ⊓ M.grading (j + wt ()) := ⟨hm, h1⟩
  rw [grading_inf_eq_bot M (i := j) (j := j + wt ()) (by simp [wt])] at hmem
  exact (AddSubgroup.mem_bot).mp hmem

/-- The left action raises degrees: in a graded bimodule over `ℚ[x]`, a homogeneous
element fixed by the left action of `x` is zero. -/
theorem eq_zero_of_left_X_smul_eq (M : GradedBimodule 𝒜) {j : ℤ} {m : M.bimod}
    (hm : m ∈ M.grading j) (h : ((X () : A) ⊗ₜ[ℚ] (1 : Aᵐᵒᵖ)) • m = m) : m = 0 := by
  have h1 := M.isGrading.left_mem (isWeightedHomogeneous_X (R := ℚ) wt ()) hm
  rw [h] at h1
  have hmem : m ∈ M.grading j ⊓ M.grading (wt () + j) := ⟨hm, h1⟩
  rw [grading_inf_eq_bot M (i := j) (j := wt () + j) (by simp [wt])] at hmem
  exact (AddSubgroup.mem_bot).mp hmem

/-- Sanity (non-example): on `ℚ[x]` with left multiplication and right action through `x ↦ 1`
no structure of graded bimodule, with whatever grading, has `1` homogeneous: `1 · x = 1`. -/
theorem one_notMem_grading_id_evalOne
    (g : ℤ → AddSubgroup (twisted (AlgHom.id ℚ A) evalOne))
    (hg : Bimodule.IsGrading 𝒜 (twisted (AlgHom.id ℚ A) evalOne) g) (j : ℤ) :
    (1 : A) ∉ (GradedBimodule.mk (twisted (AlgHom.id ℚ A) evalOne) g hg).grading j := by
  intro h1
  have h0 := eq_zero_of_right_X_smul_eq (GradedBimodule.mk _ g hg) (m := (1 : A)) h1 (by
    change twistHom (AlgHom.id ℚ A) evalOne ((1 : A) ⊗ₜ MulOpposite.op (X ())) * @id A 1 = 1
    rw [twistHom_tmul]; simp [evalOne])
  exact one_ne_zero (α := A) h0

/-- Sanity (graded Hom): a morphism of graded bimodules from `ℚ[x]` to a negative shift
`ℚ[x](n)`, `n < 0`, kills `1`: there are no homogeneous polynomials of negative degree. -/
theorem hom_regular_shift_apply_one_of_neg {n : ℤ} (hn : n < 0) (f : regular ⟶ shift regular n) :
    @id A ((GradedBimodule.Hom.hom f).hom (1 : A)) = 0 := by
  have h0 : @id A ((GradedBimodule.Hom.hom f).hom (1 : A)) ∈ 𝒜 (0 + n) :=
    GradedBimodule.Hom.map_mem f (mem_degGrading.mpr (isWeightedHomogeneous_one (R := ℚ) wt))
  rw [zero_add] at h0
  by_contra hne
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.mp hne
  have hw := h0 hd
  have hnonneg : (0 : ℤ) ≤ Finsupp.weight wt d := by
    rw [Finsupp.weight_apply]
    exact Finset.sum_nonneg fun i _ => nsmul_nonneg (by norm_num [wt]) _
  omega

/-- Sanity (the source's notion at `k = ℤ`): a ring bimodule, that is an abelian group with
commuting left and right actions, with a grading for which both actions add degrees, is a graded
bimodule over `ℤ`, with the same pieces and actions; it lies in the left-finite subcategory
exactly when it is finitely generated as a left module. -/
theorem exists_graded_of_ring_bimodule.{uR, vM} {R : Type uR} [Ring R] (𝒜' : ℤ → Submodule ℤ R)
    [GradedAlgebra 𝒜'] (M : Type vM) [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M]
    [SMulCommClass R Rᵐᵒᵖ M] (G : ℤ → AddSubgroup M) (hG : DirectSum.IsInternal G)
    (hl : ∀ (i j : ℤ) (r : R) (m : M), r ∈ 𝒜' i → m ∈ G j → r • m ∈ G (i + j))
    (hr : ∀ (i j : ℤ) (r : R) (m : M), r ∈ 𝒜' i → m ∈ G j →
      MulOpposite.op r • m ∈ G (j + i)) :
    ∃ (N : GradedBimodule.{uR, vM, 0} 𝒜') (e : N.bimod ≃+ M),
      (∀ i x, x ∈ N.grading i ↔ e x ∈ G i) ∧
      (∀ (r : R) x, e ((r ⊗ₜ[ℤ] (1 : Rᵐᵒᵖ)) • x) = r • e x) ∧
      (∀ (r : R) x, e (((1 : R) ⊗ₜ[ℤ] MulOpposite.op r) • x) = MulOpposite.op r • e x) ∧
      (Bimodule.IsLeftFinite ℤ N.bimod ↔ Module.Finite R M) := by
  let _ := TensorProduct.Algebra.module (R := ℤ) (A := R) (B := Rᵐᵒᵖ) (M := M)
  have left_eq : ∀ (r : R) (m : M), (r ⊗ₜ[ℤ] (1 : Rᵐᵒᵖ)) • m = r • m := fun r m => by
    rw [TensorProduct.Algebra.smul_def, one_smul]
  have right_eq : ∀ (r : R) (m : M),
      ((1 : R) ⊗ₜ[ℤ] MulOpposite.op r) • m = MulOpposite.op r • m := fun r m => by
    rw [TensorProduct.Algebra.smul_def, one_smul]
  let N : GradedBimodule 𝒜' :=
    { bimod := ModuleCat.of (R ⊗[ℤ] Rᵐᵒᵖ) M
      grading := G
      isGrading :=
        { isInternal := hG
          left_mem := fun {i j r m} h h' => (left_eq r m).symm ▸ hl i j r m h h'
          right_mem := fun {i j r m} h h' => (right_eq r m).symm ▸ hr i j r m h h' } }
  refine ⟨N, AddEquiv.refl M, fun i x => Iff.rfl, left_eq, right_eq, ?_⟩
  let L := (ModuleCat.restrictScalars
    (Algebra.TensorProduct.includeLeftRingHom (R := ℤ))).obj N.bimod
  let f : L ≃ₗ[R] M :=
    { AddEquiv.refl M with
      map_smul' := fun r m => left_eq r m }
  exact ⟨fun h => @Module.Finite.equiv _ _ _ _ _ _ _ _ h f,
    fun h => @Module.Finite.equiv _ _ _ _ _ _ _ _ h f.symm⟩

/-- Sanity (the laws of a bimodule): in any graded bimodule the left and the right actions
commute, and the base ring acts alike through either. -/
theorem bimodule_laws {k R : Type*} [CommRing k] [Ring R] [Algebra k R]
    {𝒜' : ℤ → Submodule k R} [GradedAlgebra 𝒜'] (M : GradedBimodule 𝒜') (r s : R) (c : k)
    (x : M.bimod) :
    (r ⊗ₜ[k] (1 : Rᵐᵒᵖ)) • ((1 : R) ⊗ₜ[k] MulOpposite.op s) • x =
        ((1 : R) ⊗ₜ[k] MulOpposite.op s) • (r ⊗ₜ[k] (1 : Rᵐᵒᵖ)) • x ∧
      (algebraMap k R c ⊗ₜ[k] (1 : Rᵐᵒᵖ)) • x =
        ((1 : R) ⊗ₜ[k] MulOpposite.op (algebraMap k R c)) • x := by
  constructor
  · rw [← mul_smul, ← mul_smul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, one_mul, mul_one]
  · congr 1
    rw [Algebra.algebraMap_eq_smul_one, MulOpposite.op_smul, MulOpposite.op_one,
      TensorProduct.smul_tmul]

end GradedBimodule.Sanity

