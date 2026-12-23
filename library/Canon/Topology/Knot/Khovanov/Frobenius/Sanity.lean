import Canon.Topology.Knot.Khovanov.Frobenius
import Canon.Topology.Knot.Khovanov.FrobeniusV

noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
  ClosedOrientedManifold Khovanov
open scoped TensorProduct

universe u

namespace Khovanov.FrobeniusSanity

/-- At `c = 0` the deformed comultiplication and counit are Khovanov's `Δ` and `ε`. -/
theorem deformed_zero (R : Type*) [CommRing R] :
    deformedComul R 0 = comul R ∧ deformedCounit R 0 = counit R := by
  constructor <;> ext x <;> simp [deformedComul, deformedCounit]

/-- The counit law `(ε ⊗ id) Δ(a) = a` for every `c`. -/
theorem deformedCounit_deformedComul {R : Type*} [CommRing R] (c : R) (a : DualNumber R) :
    TensorProduct.lid R _ (LinearMap.rTensor _ (deformedCounit R c) (deformedComul R c a)) = a := by
  simp [deformedComul, deformedCounit, comul, counit]
  ext <;> simp
  ring

/-- `A` is cocommutative: the swap fixes `Δ(a)`. -/
theorem deformedComul_comm {R : Type*} [CommRing R] (c : R) (a : DualNumber R) :
    TensorProduct.comm R _ _ (deformedComul R c a) = deformedComul R c a := by
  simp only [deformedComul, comul, LinearMap.add_apply, LinearMap.smulRight_apply, map_add,
    map_smul, TensorProduct.comm_tmul]
  abel_nf

/-- `1 ∈ A_1`: the unit has degree `1`. -/
theorem one_mem_frobeniusGrading : (1 : DualNumber GroundRing) ∈ frobeniusGrading 1 :=
  show (1 : GroundRing) ∈ GroundRing.grading (1 - 1) ∧ (0 : GroundRing) ∈ GroundRing.grading (1 + 1)
    from ⟨by rw [sub_self]; exact SetLike.GradedOne.one_mem, zero_mem _⟩

/-- `X ∈ A_{-1}`: `X` has degree `-1`. -/
theorem eps_mem_frobeniusGrading :
    (DualNumber.eps : DualNumber GroundRing) ∈ frobeniusGrading (-1) :=
  show (0 : GroundRing) ∈ GroundRing.grading (-1 - 1) ∧
      (1 : GroundRing) ∈ GroundRing.grading (-1 + 1)
    from ⟨zero_mem _, by rw [neg_add_cancel]; exact SetLike.GradedOne.one_mem⟩

/-- `R = ℤ[c]` as a graded module over itself (a helper object of `R-mod0`). -/
def ringModule : GradedModule.{0} where
  carrier := GroundRing
  grading := GroundRing.grading
  isInternal := DirectSum.Decomposition.isInternal (ℳ := GroundRing.grading)
  gradedSMul := inferInstance

/-- The counit `ε : A → R` (`ε(1) = -c`, `ε(X) = 1`) is a graded map of degree `1`. -/
theorem exists_counit_homOfDegree_one :
    ∃ f : frobeniusModule.HomOfDegree ringModule 1,
      f.toLinearMap = deformedCounit GroundRing GroundRing.c := by
  refine ⟨⟨deformedCounit GroundRing GroundRing.c, fun j a ha => ?_⟩, rfl⟩
  have ha' : a.fst ∈ GroundRing.grading (j - 1) ∧ a.snd ∈ GroundRing.grading (j + 1) := ha
  have hc : GroundRing.c ∈ GroundRing.grading 2 :=
    MvPolynomial.isWeightedHomogeneous_X (R := ℤ) (fun _ : Unit => (2 : ℤ)) ()
  have h := SetLike.GradedMul.mul_mem hc ha'.1
  rw [show (2 : ℤ) + (j - 1) = 1 + j by ring] at h
  have h' := ha'.2
  rw [add_comm] at h'
  show a.snd - GroundRing.c * a.fst ∈ GroundRing.grading (1 + j)
  exact sub_mem h' h

/-- The unit `ι : R → A`, `ι(r) = r · 1`, is a graded map of degree `1`. -/
theorem exists_unit_homOfDegree_one :
    ∃ f : ringModule.HomOfDegree frobeniusModule 1,
      f.toLinearMap = Algebra.linearMap GroundRing (DualNumber GroundRing) := by
  refine ⟨⟨Algebra.linearMap GroundRing (DualNumber GroundRing), fun j r hr => ?_⟩, rfl⟩
  refine ⟨?_, zero_mem _⟩
  show r ∈ GroundRing.grading (1 + j - 1)
  rwa [add_sub_cancel_left]

/-- The multiplication `m` has degree `-1`: `a ∈ A_i`, `b ∈ A_j` give `ab ∈ A_{i+j-1}`. -/
theorem mul_mem_frobeniusGrading {i j : ℤ} {a b : DualNumber GroundRing}
    (ha : a ∈ frobeniusGrading i) (hb : b ∈ frobeniusGrading j) :
    a * b ∈ frobeniusGrading (i + j - 1) := by
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  refine ⟨?_, ?_⟩
  · have := SetLike.GradedMul.mul_mem ha1 hb1
    simp only [TrivSqZeroExt.fst_mul]
    convert this using 2; ring
  · have h1 := SetLike.GradedMul.mul_mem ha1 hb2
    have h2 := SetLike.GradedMul.mul_mem hb1 ha2
    simp only [TrivSqZeroExt.snd_mul, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op]
    refine add_mem ?_ ?_
    · convert h1 using 2; ring
    · rw [mul_comm]; convert h2 using 2; ring

/-- `A ⊗ A → A^{⊗ Fin 2}`, `x ⊗ y ↦ ⨂ ![x, y]` (a helper identifying the two tensor squares). -/
def tmulFinTwo : DualNumber GroundRing ⊗[GroundRing] DualNumber GroundRing →ₗ[GroundRing]
    ⨂[GroundRing] _ : Fin 2, DualNumber GroundRing :=
  TensorProduct.lift <| LinearMap.mk₂ GroundRing (fun x y => ⨂ₜ[GroundRing] i, ![x, y] i)
    (fun x x' y => by
      have := (PiTensorProduct.tprod GroundRing).map_update_add
        (Fin.cons x (Fin.cons y Fin.elim0) : Fin 2 → DualNumber GroundRing) 0 x x'
      simp only [Fin.update_cons_zero] at this
      exact this)
    (fun r x y => by
      have := (PiTensorProduct.tprod GroundRing).map_update_smul
        (Fin.cons x (Fin.cons y Fin.elim0) : Fin 2 → DualNumber GroundRing) 0 r x
      simp only [Fin.update_cons_zero] at this
      exact this)
    (fun x y y' => by
      have := (PiTensorProduct.tprod GroundRing).map_update_add
        (Fin.cons x (Fin.cons y Fin.elim0) : Fin 2 → DualNumber GroundRing) (Fin.succ 0) y y'
      simp only [← Fin.cons_update, Fin.update_cons_zero] at this
      exact this)
    (fun r x y => by
      have := (PiTensorProduct.tprod GroundRing).map_update_smul
        (Fin.cons x (Fin.cons y Fin.elim0) : Fin 2 → DualNumber GroundRing) (Fin.succ 0) r y
      simp only [← Fin.cons_update, Fin.update_cons_zero] at this
      exact this)

theorem tmulFinTwo_tmul (x y : DualNumber GroundRing) :
    tmulFinTwo (x ⊗ₜ y) = ⨂ₜ[GroundRing] i, ![x, y] i := by
  rw [tmulFinTwo, TensorProduct.lift.tmul]; rfl

/-- `Δ(r + sX) = r·1 ⊗ X + X ⊗ r·1 + (cr + s)X ⊗ X` over `R = ℤ[c]`. -/
theorem deformedComul_eq (a : DualNumber GroundRing) :
    deformedComul GroundRing GroundRing.c a =
      TrivSqZeroExt.inl a.fst ⊗ₜ DualNumber.eps + DualNumber.eps ⊗ₜ TrivSqZeroExt.inl a.fst +
        TrivSqZeroExt.inr (GroundRing.c * a.fst + a.snd) ⊗ₜ DualNumber.eps := by
  have h1 : ∀ r : GroundRing, (TrivSqZeroExt.inl r : DualNumber GroundRing) = r • 1 := fun r => by
    ext <;> simp
  have h2 : ∀ r : GroundRing, (TrivSqZeroExt.inr r : DualNumber GroundRing) = r • DualNumber.eps :=
    fun r => by ext <;> simp
  simp only [deformedComul, comul, h1, h2, LinearMap.add_apply, LinearMap.smulRight_apply,
    AlgHom.toLinearMap_apply, TrivSqZeroExt.fstHom_apply, TrivSqZeroExt.sndHom_apply,
    ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  module

/-- The comultiplication `Δ` has degree `-1`: it sends `A_j` into degree `j - 1` of the product
grading `frobeniusTensorGrading` on `A ⊗ A`. -/
theorem tmulFinTwo_deformedComul_mem {j : ℤ} {a : DualNumber GroundRing}
    (ha : a ∈ frobeniusGrading j) :
    tmulFinTwo (deformedComul GroundRing GroundRing.c a) ∈
      frobeniusTensorGrading (Fin 2) (j - 1) := by
  obtain ⟨ha1, ha2⟩ := ha
  have hc : GroundRing.c ∈ GroundRing.grading 2 :=
    MvPolynomial.isWeightedHomogeneous_X (R := ℤ) (fun _ : Unit => (2 : ℤ)) ()
  have hca := SetLike.GradedMul.mul_mem hc ha1
  rw [show (2 : ℤ) + (j - 1) = j + 1 by ring] at hca
  have hX := eps_mem_frobeniusGrading
  have mem : ∀ (x y : DualNumber GroundRing) (p q : ℤ), x ∈ frobeniusGrading p →
      y ∈ frobeniusGrading q → p + q = j - 1 →
      tmulFinTwo (x ⊗ₜ y) ∈ frobeniusTensorGrading (Fin 2) (j - 1) := by
    intro x y p q hx hy hpq
    refine Submodule.subset_span ⟨1, 0, ![x, y], ![p, q], SetLike.GradedOne.one_mem, fun i => ?_,
      by simpa using hpq, by rw [one_smul]; exact tmulFinTwo_tmul x y⟩
    fin_cases i <;> assumption
  have hl : (TrivSqZeroExt.inl a.fst : DualNumber GroundRing) ∈ frobeniusGrading j :=
    ⟨ha1, zero_mem _⟩
  have hr : (TrivSqZeroExt.inr (GroundRing.c * a.fst + a.snd) : DualNumber GroundRing) ∈
      frobeniusGrading j :=
    ⟨zero_mem _, add_mem hca ha2⟩
  rw [deformedComul_eq, map_add, map_add]
  refine add_mem (add_mem ?_ ?_) ?_
  · exact mem _ _ j (-1) hl hX (by ring)
  · exact mem _ _ (-1) j hX hl (by ring)
  · exact mem _ _ j (-1) hr hX (by ring)

/-- On `A^{⊗0} = R` the grading is that of `R = ℤ[c]`: `c · 1` lies in degree `2`, so `ε`, with
`ε(1) = -c`, is of degree `1` into `A^{⊗ Fin 0}`. -/
theorem c_smul_tprod_mem_frobeniusTensorGrading :
    (GroundRing.c • ⨂ₜ[GroundRing] (_ : Fin 0), (1 : DualNumber GroundRing)) ∈
      frobeniusTensorGrading (Fin 0) 2 :=
  Submodule.subset_span ⟨GroundRing.c, 2, fun _ => 1, fun _ => 0,
    MvPolynomial.isWeightedHomogeneous_X (R := ℤ) (fun _ : Unit => (2 : ℤ)) (),
    fun i => i.elim0, by simp, rfl⟩

/-- In the tangles paper `1` has degree `-1`. -/
theorem one_mem_tangleGrading : (1 : DualNumber ℤ) ∈ tangleGrading ℤ (-1) := by
  simp [tangleGrading, Khovanov.grading, Submodule.mem_span_singleton_self]

/-- In the tangles paper `X` has degree `1`. -/
theorem eps_mem_tangleGrading : (DualNumber.eps : DualNumber ℤ) ∈ tangleGrading ℤ 1 := by
  simp [tangleGrading, Khovanov.grading, Submodule.mem_span_singleton_self]

/-- The trace form `ε(ab)` on `{1, X}` has Gram matrix `[[0, 1], [1, 0]]`, determinant
`-1`, a unit of `ℤ`: the form is nondegenerate over `ℤ`. -/
theorem frobeniusDiscr_counit_int :
    LinearMap.frobeniusDiscr (counit ℤ) ![1, DualNumber.eps] = -1 := by
  simp [LinearMap.frobeniusDiscr, Matrix.det_fin_two, counit]

/-- `Δ(1) = 1 ⊗ X + X ⊗ 1 ≠ 0` (`fst ⊗ snd` sends it to `1`). -/
theorem comul_one_ne_zero : comul ℤ (1 : DualNumber ℤ) ≠ 0 := fun h => by
  have := congrArg (TensorProduct.lid ℤ ℤ ∘ TensorProduct.map
    (TrivSqZeroExt.fstHom ℤ ℤ ℤ).toLinearMap (TrivSqZeroExt.sndHom ℤ ℤ)) h
  simp [comul] at this

/-- In the tangles paper `A` lives in the degrees `1` and `-1` only. -/
theorem tangleGrading_eq_bot (R : Type*) [CommRing R] {j : ℤ} (h : j ≠ 1) (h' : j ≠ -1) :
    tangleGrading R j = ⊥ := by
  rw [tangleGrading, Khovanov.grading, if_neg (by omega), if_neg (by omega)]

/-- Over a field at `c = 0` the deformed maps are those of Khovanov's graded algebra `V`. -/
theorem deformed_zero_eq_gradedFrobeniusV (k : Type*) [Field k] :
    deformedComul k 0 = (gradedFrobeniusV k).2.2.1 ∧
      deformedCounit k 0 = (gradedFrobeniusV k).2.2.2.1 := by
  constructor <;> ext x <;>
    simp [deformedComul, deformedCounit, comul, counit, gradedFrobeniusV]

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
  [Module (DualNumber R) M] [IsScalarTower R (DualNumber R) M]

/-- On `M = A`, `m_A` is the multiplication of `A`. -/
theorem actionMul_dualNumber : actionMul (DualNumber R) = LinearMap.mul' R (DualNumber R) :=
  TensorProduct.ext' fun _ _ => rfl

/-- On `M = A`, `Δ_A` is the comultiplication `Δ` of `A`, on `1` and on `X`. -/
theorem deformedCoaction_dualNumber (c : R) :
    deformedCoaction (DualNumber R) c 1 = deformedComul R c 1 ∧
      deformedCoaction (DualNumber R) c DualNumber.eps = deformedComul R c DualNumber.eps := by
  constructor <;>
    simp [deformedCoaction, deformedComul, comul, TensorProduct.smul_tmul']
  abel

/-- The counit law `(ε ⊗ id) Δ_M(t) = t` of the `A`-comodule `M`. -/
theorem deformedCounit_deformedCoaction (c : R) (t : M) :
    TensorProduct.lid R M (LinearMap.rTensor M (deformedCounit R c) (deformedCoaction M c t)) =
      t := by
  simp [deformedCoaction, deformedCounit, counit]

/-- Coassociativity `(Δ ⊗ id) Δ_M = (id ⊗ Δ_M) Δ_M` of the `A`-comodule `M`. -/
theorem deformedCoaction_coassoc (c : R) (t : M) :
    TensorProduct.assoc R (DualNumber R) (DualNumber R) M
        (LinearMap.rTensor M (deformedComul R c) (deformedCoaction M c t)) =
      LinearMap.lTensor (DualNumber R) (deformedCoaction M c) (deformedCoaction M c t) := by
  have h : (DualNumber.eps : DualNumber R) • (DualNumber.eps : DualNumber R) • t = 0 := by
    rw [smul_smul, DualNumber.eps_mul_eps, zero_smul]
  simp [deformedCoaction, deformedComul, comul, h, TensorProduct.add_tmul, TensorProduct.tmul_add,
    ← TensorProduct.smul_tmul']
  module

/-- In the source's setting `Δ_M` has degree `-1`: on `t` of degree `j` it is a sum of tensors
`a ⊗ s` with `deg a + deg s = j - 1`. -/
theorem deformedCoaction_mem_span (N : GradedModule.{0})
    [Module (DualNumber GroundRing) N.carrier]
    [IsScalarTower GroundRing (DualNumber GroundRing) N.carrier]
    (hX : ∀ (j : ℤ) (t : N.carrier), t ∈ N.grading j →
      (DualNumber.eps : DualNumber GroundRing) • t ∈ N.grading (j - 2))
    {j : ℤ} {t : N.carrier} (ht : t ∈ N.grading j) :
    deformedCoaction N.carrier GroundRing.c t ∈
      Submodule.span ℤ {z | ∃ (p q : ℤ) (a : DualNumber GroundRing) (s : N.carrier),
        a ∈ frobeniusGrading p ∧ s ∈ N.grading q ∧ p + q = j - 1 ∧ z = a ⊗ₜ[GroundRing] s} := by
  have hc : GroundRing.c ∈ GroundRing.grading 2 :=
    MvPolynomial.isWeightedHomogeneous_X (R := ℤ) (fun _ : Unit => (2 : ℤ)) ()
  have hcX : GroundRing.c • (DualNumber.eps : DualNumber GroundRing) ∈ frobeniusGrading 1 := by
    refine ⟨?_, ?_⟩
    · simp
    · simpa using hc
  simp only [deformedCoaction, LinearMap.add_apply, TensorProduct.mk_apply, LinearMap.comp_apply,
    Algebra.lsmul_coe]
  refine add_mem ?_ (Submodule.subset_span ?_)
  · exact Submodule.subset_span ⟨-1, j, _, t, eps_mem_frobeniusGrading, ht, by ring, rfl⟩
  · exact ⟨1, j - 2, _, _, add_mem one_mem_frobeniusGrading hcX, hX j t ht, by ring, rfl⟩

/-- The unit law `m_M(ι_M(t)) = t`. -/
theorem actionMul_unitInclusion (t : M) : actionMul (R := R) M (unitInclusion M t) = t := by
  simp [actionMul, unitInclusion]

/-- The two values that determine `m_M`, for every `A`-module `M`: `1 ⊗ t ↦ t` and
`X ⊗ t ↦ X t`. -/
theorem actionMul_one_tmul_and_eps_tmul (t : M) :
    actionMul M ((1 : DualNumber R) ⊗ₜ[R] t) = t ∧
      actionMul M ((DualNumber.eps : DualNumber R) ⊗ₜ[R] t) = (DualNumber.eps : DualNumber R) • t :=
  ⟨by simp [actionMul], by simp [actionMul]⟩

/-- The value on every pure tensor: `m_M((r + s X) ⊗ t) = r t + s (X t)`. -/
theorem actionMul_tmul (a : DualNumber R) (t : M) :
    actionMul M (a ⊗ₜ[R] t) = a.fst • t + a.snd • ((DualNumber.eps : DualNumber R) • t) := by
  have ha : a = a.fst • (1 : DualNumber R) + a.snd • (DualNumber.eps : DualNumber R) := by
    ext <;> simp
  have h : actionMul M (a ⊗ₜ[R] t) = a • t := by simp [actionMul]
  rw [h]
  conv_lhs => rw [ha]
  rw [add_smul, smul_assoc, smul_assoc, one_smul]

/-- `m_M` is the only `R`-linear map with the two values of the source: a linear map
`A ⊗_R M → M` with `1 ⊗ t ↦ t` and `X ⊗ t ↦ X t` is `m_M`. -/
theorem eq_actionMul (f : DualNumber R ⊗[R] M →ₗ[R] M) (h1 : ∀ t, f (1 ⊗ₜ[R] t) = t)
    (hX : ∀ t, f ((DualNumber.eps : DualNumber R) ⊗ₜ[R] t) = (DualNumber.eps : DualNumber R) • t) :
    f = actionMul M := by
  refine TensorProduct.ext' fun a t => ?_
  have ha : a = a.fst • (1 : DualNumber R) + a.snd • (DualNumber.eps : DualNumber R) := by
    ext <;> simp
  rw [actionMul_tmul]
  conv_lhs => rw [ha]
  rw [TensorProduct.add_tmul, map_add, ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul',
    map_smul, map_smul, h1, hX]

/-- The source's setting: `R = ℤ[c]` with `c` of degree `2`, `A` graded with `1` of degree `1`
and `X` of degree `-1`, and `M` a graded `A`-module, that is a graded `R`-module with an action
of `A` in which `X` lowers the degree by `2`.  The map `m_M` carries `a ⊗ t`, for `a` of degree
`i` in `A` and `t` of degree `j` in `M`, into the degree `i + j - 1` of `M`. -/
theorem actionMul_tmul_mem (N : GradedModule.{0}) [Module (DualNumber GroundRing) N.carrier]
    [IsScalarTower GroundRing (DualNumber GroundRing) N.carrier]
    (hX : ∀ (j : ℤ) (t : N.carrier), t ∈ N.grading j →
      (DualNumber.eps : DualNumber GroundRing) • t ∈ N.grading (j - 2))
    {i j : ℤ} {a : DualNumber GroundRing} {t : N.carrier} (ha : a ∈ frobeniusGrading i)
    (ht : t ∈ N.grading j) :
    actionMul N.carrier (a ⊗ₜ[GroundRing] t) ∈ N.grading (i + j - 1) := by
  rw [actionMul_tmul]
  have h1 : a.fst • t ∈ N.grading (i - 1 + j) := SetLike.GradedSMul.smul_mem ha.1 ht
  have h2 : a.snd • ((DualNumber.eps : DualNumber GroundRing) • t) ∈ N.grading (i + 1 + (j - 2)) :=
    SetLike.GradedSMul.smul_mem ha.2 (hX j t ht)
  rw [show i - 1 + j = i + j - 1 by ring] at h1
  rw [show i + 1 + (j - 2) = i + j - 1 by ring] at h2
  exact add_mem h1 h2

/-- In the same setting `m_M` is homogeneous of degree `-1` for the grading of `A ⊗_R M` by the
sum of the degrees: the part of degree `n` of `A ⊗_R M`, spanned by the `a ⊗ t` with
`deg a + deg t = n`, goes into the degree `n - 1` of `M`. -/
theorem actionMul_mem_of_mem_span (N : GradedModule.{0}) [Module (DualNumber GroundRing) N.carrier]
    [IsScalarTower GroundRing (DualNumber GroundRing) N.carrier]
    (hX : ∀ (j : ℤ) (t : N.carrier), t ∈ N.grading j →
      (DualNumber.eps : DualNumber GroundRing) • t ∈ N.grading (j - 2))
    (n : ℤ) {z : DualNumber GroundRing ⊗[GroundRing] N.carrier}
    (hz : z ∈ Submodule.span ℤ {z | ∃ (i j : ℤ) (a : DualNumber GroundRing) (t : N.carrier),
      a ∈ frobeniusGrading i ∧ t ∈ N.grading j ∧ i + j = n ∧ z = a ⊗ₜ[GroundRing] t}) :
    actionMul N.carrier z ∈ N.grading (n - 1) := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i, j, a, t, ha, ht, rfl, rfl⟩ := hz
    exact actionMul_tmul_mem N hX ha ht
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul m x _ hx => rw [map_zsmul]; exact Submodule.smul_mem _ m hx

/-- The algebra `A` is a graded `A`-module: `X` lowers the degree by `2`. -/
theorem eps_smul_mem_frobeniusGrading {j : ℤ} {t : DualNumber GroundRing}
    (ht : t ∈ frobeniusGrading j) :
    (DualNumber.eps : DualNumber GroundRing) • t ∈ frobeniusGrading (j - 2) := by
  have h := mul_mem_frobeniusGrading eps_mem_frobeniusGrading ht
  rwa [show (-1 : ℤ) + j - 1 = j - 2 by ring] at h

/-- For `M = A` over `R = ℤ[c]` the map `m_A` is homogeneous of degree `-1`, and of no other
degree: `1 ⊗ 1` has degree `2`, and its image `1` lies in the degree `1` of `A` only. -/
theorem actionMul_frobeniusGrading {i j : ℤ} {a b : DualNumber GroundRing}
    (ha : a ∈ frobeniusGrading i) (hb : b ∈ frobeniusGrading j) :
    actionMul (DualNumber GroundRing) (a ⊗ₜ[GroundRing] b) ∈ frobeniusGrading (i + j - 1) ∧
      ∀ k : ℤ, actionMul (DualNumber GroundRing)
        ((1 : DualNumber GroundRing) ⊗ₜ[GroundRing] (1 : DualNumber GroundRing)) ∈
          frobeniusGrading k ↔ k = 1 := by
  refine ⟨mul_mem_frobeniusGrading ha hb, fun k => ?_⟩
  have h1 : actionMul (DualNumber GroundRing)
      ((1 : DualNumber GroundRing) ⊗ₜ[GroundRing] (1 : DualNumber GroundRing)) = 1 :=
    (actionMul_one_tmul_and_eps_tmul 1).1
  rw [h1]
  constructor
  · intro h
    have h0 : MvPolynomial.IsWeightedHomogeneous (fun _ : Unit => (2 : ℤ)) (1 : GroundRing)
        (k - 1) := h.1
    have := MvPolynomial.IsWeightedHomogeneous.inj_right one_ne_zero h0
      (MvPolynomial.isWeightedHomogeneous_one ℤ _)
    omega
  · rintro rfl
    exact one_mem_frobeniusGrading

omit [Module (DualNumber R) M] [IsScalarTower R (DualNumber R) M] in
/-- `(ε ⊗ id) ι_M(t) = ε(1) t = -c t`. -/
theorem deformedCounit_unitInclusion (c : R) (t : M) :
    TensorProduct.lid R M (LinearMap.rTensor M (deformedCounit R c) (unitInclusion M t)) =
      -c • t := by
  simp [unitInclusion, deformedCounit, counit]

variable {C : OrientedBordismCategory.{u} 1} {S : DisjointUnionMonoidal C} {K : Type} [CommRing K]

/-- The sphere `S^0_1 ∘ S^1_0` evaluates to `ε(ι(1)) = ε(1) = -c`. -/
theorem frobeniusTQFT_sphere (c : K)
    (Z : FrobeniusTQFT K (DualNumber K) (deformedComul K c) (deformedCounit K c) S)
    (e : Cobordism (𝟙_ S.Cob) Z.circle) (k : Cobordism Z.circle (𝟙_ S.Cob))
    (he : e.IsElementary 0 1) (hk : k.IsElementary 1 0) :
    (ε Z.toFunctor ≫ Z.toFunctor.map e.toClass ≫ Z.toFunctor.map k.toClass ≫
      η Z.toFunctor).hom (1 : K) = -c := by
  have h := Z.map_counit k hk ((ε Z.toFunctor ≫ Z.toFunctor.map e.toClass).hom 1)
  rw [Z.map_unit e he] at h
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h ⊢
  rw [← h]
  simp [deformedCounit, counit]

/-- Birth then split, `S^2_1 ∘ S^1_0`, gives `Δ(ι(1)) = 1 ⊗ X + X ⊗ 1 + c X ⊗ X`. -/
theorem frobeniusTQFT_birth_split (c : K)
    (Z : FrobeniusTQFT K (DualNumber K) (deformedComul K c) (deformedCounit K c) S)
    (e : Cobordism (𝟙_ S.Cob) Z.circle) (d : Cobordism Z.circle (Z.circle ⊗ Z.circle : S.Cob))
    (he : e.IsElementary 0 1) (hd : d.IsElementary 1 2) :
    TensorProduct.map Z.circleEquiv.toLinearMap Z.circleEquiv.toLinearMap
      ((ε Z.toFunctor ≫ Z.toFunctor.map e.toClass ≫ Z.toFunctor.map d.toClass ≫
        δ Z.toFunctor Z.circle Z.circle).hom (1 : K)) =
      1 ⊗ₜ DualNumber.eps + DualNumber.eps ⊗ₜ 1 + c • (DualNumber.eps ⊗ₜ[K] DualNumber.eps) := by
  have h := Z.map_comul d hd ((ε Z.toFunctor ≫ Z.toFunctor.map e.toClass).hom 1)
  rw [Z.map_unit e he] at h
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h ⊢
  rw [h]
  simp [deformedComul, comul]

end Khovanov.FrobeniusSanity
