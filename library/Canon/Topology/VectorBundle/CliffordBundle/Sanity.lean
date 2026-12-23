/-
Tests for the bundle of complex Clifford algebras.
-/
import Canon.Topology.VectorBundle.CliffordBundle
import Canon.Lemmas.CliffordAlgebra.Injective
import Canon.Topology.Models.MobiusBundle
import Mathlib.LinearAlgebra.CliffordAlgebra.BaseChange
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Tests for `Bundle.cliffordBundle`

* The fibres are the complex Clifford algebras: a vector has square `-‖v‖²`
  (`cliffordVector_mul_self`), two vectors satisfy the polarised relation, the fibre has the
  universal property (`existsUnique_algHom`) and dimension `2 ^ n` (`finrank_cliffordFibre`).
* The grading: vectors are odd, and only zero is an even vector.
* The bundle: a vector of `E` is continuously an element of the algebra
  (`continuous_cliffordVector`), and in the trivialisations the product and the grade involution
  are constant (`exists_structureConstants`).
* The topology: it determines that of `E`, and over the Möbius bundle there is no continuous
  odd section of square `-1` (`mobius_not_exists_odd_section`).
* Examples: the zero bundle gives algebras of dimension `1`, the trivial line bundle over the
  circle commutative algebras of dimension `2` with odd vectors, a plane non-commutative algebras.
-/

namespace Bundle.CliffordBundleSanity

open scoped TensorProduct

section Fibre

variable {B : Type*} {E : B → Type*} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] {x : B}

/-- A vector has square `-‖v‖²`. -/
theorem cliffordVector_mul_self (v : E x) :
    cliffordVector x v * cliffordVector x v = (-(‖v‖ ^ 2 : ℝ) : ℂ) • 1 := by
  refine (CliffordAlgebra.ι_sq_scalar (complexCliffordForm (E x)) (1 ⊗ₜ v)).trans ?_
  change algebraMap ℂ _ ((InnerProductSpace.cliffordForm (E x)).baseChange ℂ (1 ⊗ₜ v)) = _
  rw [Algebra.algebraMap_eq_smul_one, QuadraticForm.baseChange_tmul]
  simp [InnerProductSpace.cliffordForm]
  rfl

/-- Two vectors satisfy `v w + w v = -2 ⟪v, w⟫`. -/
theorem cliffordVector_mul_add_swap (v w : E x) :
    cliffordVector x v * cliffordVector x w + cliffordVector x w * cliffordVector x v =
      (-2 * inner ℝ v w : ℂ) • 1 := by
  have h := cliffordVector_mul_self (v + w)
  have hadd : cliffordVector x (v + w) = cliffordVector x v + cliffordVector x w := by
    simp only [cliffordVector, TensorProduct.tmul_add, map_add]
    rfl
  rw [hadd, add_mul, mul_add, mul_add, cliffordVector_mul_self, cliffordVector_mul_self,
    norm_add_sq_real] at h
  rw [← sub_eq_zero] at h ⊢
  rw [← h]
  push_cast
  module

/-- The map from vectors to the algebra is injective. -/
theorem cliffordVector_injective : Function.Injective (cliffordVector (E := E) x) := by
  have : Invertible (2 : ℂ) := invertibleOfNonzero two_ne_zero
  intro v w h
  have h' := congrArg (TensorProduct.lid ℝ (E x) ∘ (Complex.reLm).rTensor (E x))
    (CliffordAlgebra.ι_injective_of_invertible_two (complexCliffordForm (E x)) h)
  simpa using h'

/-- The universal property of the complex Clifford algebra of a real inner product space. -/
theorem existsUnique_algHom {A : Type*} [Ring A] [Algebra ℂ A] (f : E x →ₗ[ℝ] A)
    (hf : ∀ v, f v * f v = (-(‖v‖ ^ 2 : ℝ) : ℂ) • 1) :
    ∃! φ : CliffordFibre E x →ₐ[ℂ] A, ∀ v, φ (cliffordVector x v) = f v := by
  let g := CliffordAlgebra.lift (InnerProductSpace.cliffordForm (E x)) ⟨f, fun v => by
    rw [hf, Algebra.algebraMap_eq_smul_one]
    simp [InnerProductSpace.cliffordForm]
    rw [← Complex.ofReal_pow, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    rfl⟩
  let φ : CliffordFibre E x →ₐ[ℂ] A :=
    (Algebra.TensorProduct.lift (Algebra.ofId ℂ A) g fun c a => Algebra.commutes c (g a)).comp
      (CliffordAlgebra.toBaseChange ℂ (InnerProductSpace.cliffordForm (E x)))
  refine ⟨φ, fun v => ?_, fun ψ hψ => ?_⟩
  · change (Algebra.TensorProduct.lift (Algebra.ofId ℂ A) g fun c a => Algebra.commutes c (g a))
      (CliffordAlgebra.toBaseChange ℂ (InnerProductSpace.cliffordForm (E x))
        (CliffordAlgebra.ι _ (1 ⊗ₜ v))) = f v
    rw [CliffordAlgebra.toBaseChange_ι]
    refine (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans ?_
    rw [map_one, one_mul]
    exact CliffordAlgebra.lift_ι_apply _ _ _
  · refine CliffordAlgebra.hom_ext ?_
    ext v
    change ψ (cliffordVector x v) = φ (CliffordAlgebra.ι _ (1 ⊗ₜ v))
    rw [hψ]
    change f v = (Algebra.TensorProduct.lift (Algebra.ofId ℂ A) g
      fun c a => Algebra.commutes c (g a))
      (CliffordAlgebra.toBaseChange ℂ (InnerProductSpace.cliffordForm (E x))
        (CliffordAlgebra.ι _ (1 ⊗ₜ v)))
    rw [CliffordAlgebra.toBaseChange_ι]
    refine Eq.trans ?_ (Algebra.TensorProduct.lift_tmul _ _ _ _ _).symm
    rw [map_one, one_mul]
    exact (CliffordAlgebra.lift_ι_apply _ _ _).symm

end Fibre

variable {B : Type*} [TopologicalSpace B] (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] (E : B → Type*)
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [IsContinuousRiemannianBundle F E]

/-- The fibre has dimension `2 ^ n` for a bundle of rank `n`. -/
theorem finrank_cliffordFibre (x : B) :
    Module.finrank ℂ (CliffordFibre E x) = 2 ^ Module.finrank ℝ F := by
  rw [(cliffordCoord (cliffordFrames F E x x)).finrank_eq]
  exact (Module.finrank_fintype_fun_eq_card ℂ).trans (by simp)

/-- A vector is odd. -/
theorem gradeInvolution_cliffordVector (x : B) (v : E x) :
    (cliffordBundle F E).gradeInvolution x (cliffordVector x v) = -cliffordVector x v :=
  CliffordAlgebra.involute_ι _

/-- Only the zero vector is even. -/
theorem gradeInvolution_cliffordVector_eq_iff (x : B) (v : E x) :
    (cliffordBundle F E).gradeInvolution x (cliffordVector x v) = cliffordVector x v ↔ v = 0 := by
  rw [gradeInvolution_cliffordVector]
  refine ⟨fun h => cliffordVector_injective ?_, fun h => ?_⟩
  swap
  · rw [h, show cliffordVector x (0 : E x) = 0 by simp [cliffordVector]; rfl, neg_zero]
  have h2 : (2 : ℂ) • cliffordVector x v = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h]
    exact neg_add_cancel _
  rw [(smul_eq_zero.1 h2).resolve_left two_ne_zero]
  simp [cliffordVector]
  rfl

/-- A vector of `E` gives an element of the bundle of algebras continuously. -/
theorem continuous_cliffordVector :
    Continuous fun p : TotalSpace F E =>
      (⟨p.proj, cliffordVector p.proj p.snd⟩ : TotalSpace (CliffordModel F) (CliffordFibre E)) := by
  have hp : Continuous (TotalSpace.proj : TotalSpace F E → B) := FiberBundle.continuous_proj F E
  refine continuous_iff_continuousAt.2 fun p₀ =>
    (FiberBundle.continuousAt_totalSpace (CliffordModel F) _).2 ⟨hp.continuousAt, ?_⟩
  have hU := (exists_continuousOn_orthonormalFrames (F := F) (E := E) p₀.proj).choose_spec
  have hrepr : ContinuousAt
      (fun p : TotalSpace F E => (cliffordFrames F E p₀.proj p.proj).repr p.snd) p₀ := by
    refine ((PiLp.continuous_toLp 2 _).continuousAt.comp (continuousAt_pi.2 fun j =>
      ((hU.2.2.choose_spec j).continuousAt (hU.1.mem_nhds hU.2.1)).comp hp.continuousAt
        |>.inner_bundle (F := F) (E := E) (b := fun p : TotalSpace F E => p.proj)
          (w := fun p => p.snd) continuousAt_id)).congr (Filter.Eventually.of_forall fun p => ?_)
    ext j
    simp [OrthonormalBasis.repr_apply_apply]
    rfl
  let L : EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) →ₗ[ℝ]
      (Finset (Fin (Module.finrank ℝ F)) → ℂ) :=
    (((stdCliffordCoord _).toLinearMap ∘ₗ CliffordAlgebra.ι _).restrictScalars ℝ) ∘ₗ
      TensorProduct.mk ℝ ℂ _ 1
  refine ((LinearMap.continuous_of_finiteDimensional L).continuousAt.comp hrepr).congr
    (Filter.Eventually.of_forall fun p => ?_)
  exact (congrArg (stdCliffordCoord _)
    (cliffordCongr_ι (cliffordFrames F E p₀.proj p.proj).repr 1 p.snd)).symm

/-- In the trivialisations the product, the unit and the grade involution are constant: the
bundle of algebras is locally trivial. -/
theorem exists_structureConstants (x₀ : B) :
    ∃ (μ : CliffordModel F → CliffordModel F → CliffordModel F)
      (σ : CliffordModel F → CliffordModel F) (u : CliffordModel F), ∀ (x : B),
      (∀ a b : CliffordFibre E x, (trivializationAt (CliffordModel F) (CliffordFibre E) x₀
          ⟨x, a * b⟩).2 =
        μ (trivializationAt (CliffordModel F) (CliffordFibre E) x₀ ⟨x, a⟩).2
          (trivializationAt (CliffordModel F) (CliffordFibre E) x₀ ⟨x, b⟩).2) ∧
      (∀ a : CliffordFibre E x, (trivializationAt (CliffordModel F) (CliffordFibre E) x₀
          ⟨x, (cliffordBundle F E).gradeInvolution x a⟩).2 =
        σ (trivializationAt (CliffordModel F) (CliffordFibre E) x₀ ⟨x, a⟩).2) ∧
      (trivializationAt (CliffordModel F) (CliffordFibre E) x₀ ⟨x, (1 : CliffordFibre E x)⟩).2 =
        u := by
  refine ⟨fun c d => stdCliffordCoord _ ((stdCliffordCoord _).symm c * (stdCliffordCoord _).symm d),
    fun c => stdCliffordCoord _ (CliffordAlgebra.involute ((stdCliffordCoord _).symm c)),
    stdCliffordCoord _ 1, fun x => ⟨fun a b => ?_, fun a => ?_, ?_⟩⟩
  · simp [trivializationAt_clifford_apply]
    exact congrArg (stdCliffordCoord _) (map_mul (cliffordCongr (cliffordFrames F E x₀ x).repr) a b)
  · simp [trivializationAt_clifford_apply]
    exact congrArg (stdCliffordCoord _) (cliffordCongr_involute _ a)
  · simp [trivializationAt_clifford_apply]
    exact congrArg (stdCliffordCoord _) (map_one (cliffordCongr (cliffordFrames F E x₀ x).repr))

include F in
/-- A plane bundle has non-commutative algebras: orthogonal unit vectors do not commute. -/
theorem cliffordVector_mul_ne_swap (x : B) {v w : E x} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hvw : inner ℝ v w = 0) :
    cliffordVector x v * cliffordVector x w ≠ cliffordVector x w * cliffordVector x v := by
  intro h
  have : Nontrivial (CliffordFibre E x) := Module.nontrivial_of_finrank_pos (R := ℂ)
    (by rw [finrank_cliffordFibre F E x]; positivity)
  have h1 := cliffordVector_mul_add_swap v w
  rw [hvw, ← h] at h1
  have h2 : cliffordVector x v * cliffordVector x w = 0 := by
    have : (2 : ℂ) • (cliffordVector x v * cliffordVector x w) = 0 := by
      rw [two_smul, h1]
      simp
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  have h3 := congrArg (fun a => cliffordVector x v * a * cliffordVector x w) h2
  simp only [mul_zero, zero_mul] at h3
  rw [← mul_assoc, mul_assoc, cliffordVector_mul_self, cliffordVector_mul_self, hv, hw] at h3
  simp at h3

section Mobius

/-- A vector is continuously an odd element of the bundle of algebras: the embedding of `E` is
continuous and so is its composite with the grade involution, which is minus the embedding. -/
theorem continuous_cliffordVector_and_odd :
    (Continuous fun p : TotalSpace F E =>
      (⟨p.proj, cliffordVector p.proj p.snd⟩ : TotalSpace (CliffordModel F) (CliffordFibre E))) ∧
    ∀ x (v : E x),
      (cliffordBundle F E).gradeInvolution x (cliffordVector x v) = -cliffordVector x v :=
  ⟨continuous_cliffordVector F E, gradeInvolution_cliffordVector F E⟩

/-- The topology of the algebras determines that of `E`: a section of `E` which is continuous as
a section of the algebras is continuous. -/
theorem continuous_section_of_continuous_cliffordVector {σ : ∀ x, E x}
    (h : Continuous fun x : B =>
      (⟨x, cliffordVector x (σ x)⟩ : TotalSpace (CliffordModel F) (CliffordFibre E))) :
    Continuous fun x : B => (⟨x, σ x⟩ : TotalSpace F E) := by
  refine continuous_iff_continuousAt.2 fun x₀ =>
    (FiberBundle.continuousAt_totalSpace F _).2 ⟨continuousAt_id, ?_⟩
  let L : EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) →ₗ[ℝ]
      (Finset (Fin (Module.finrank ℝ F)) → ℂ) :=
    (((stdCliffordCoord _).toLinearMap ∘ₗ CliffordAlgebra.ι _).restrictScalars ℝ) ∘ₗ
      TensorProduct.mk ℝ ℂ _ 1
  have hL : Function.Injective L := fun v w hvw => cliffordVector_injective
    (E := fun _ : Unit => EuclideanSpace ℝ (Fin (Module.finrank ℝ F))) (x := ())
    ((stdCliffordCoord _).injective hvw)
  obtain ⟨R, hR⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hL)
  have hw : ContinuousAt (fun x => (cliffordFrames F E x₀ x).repr (σ x)) x₀ := by
    refine ((LinearMap.continuous_of_finiteDimensional R).continuousAt.comp
      (continuousAt_clifford_coord F E h.continuousAt)).congr
        (Filter.Eventually.of_forall fun x => ?_)
    exact (congrArg R (congrArg (stdCliffordCoord _)
      (cliffordCongr_ι (cliffordFrames F E x₀ x).repr 1 (σ x)))).trans
        (LinearMap.congr_fun hR _)
  have hU := (exists_continuousOn_orthonormalFrames (F := F) (E := E) x₀).choose_spec
  set e := trivializationAt F E x₀
  have he : ∀ᶠ x in nhds x₀, x ∈ e.baseSet :=
    e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt F E x₀)
  have hS : ∀ i, ContinuousAt (fun x => (e ⟨x, cliffordFrames F E x₀ x i⟩).2) x₀ := fun i =>
    ((FiberBundle.continuousAt_totalSpace F _).1
      ((hU.2.2.choose_spec i).continuousAt (hU.1.mem_nhds hU.2.1))).2
  have heq : ∀ x ∈ e.baseSet, ∑ i, (cliffordFrames F E x₀ x).repr (σ x) i •
      (e ⟨x, cliffordFrames F E x₀ x i⟩).2 = (e ⟨x, σ x⟩).2 := by
    intro x hx
    have h1 : ∀ v : E x, (e ⟨x, v⟩).2 = e.continuousLinearEquivAt ℝ x hx v := fun _ => rfl
    simp only [h1, ← map_smul, ← map_sum, OrthonormalBasis.sum_repr]
  have hsum : ContinuousAt (fun x => ∑ i, (cliffordFrames F E x₀ x).repr (σ x) i •
      (e ⟨x, cliffordFrames F E x₀ x i⟩).2) x₀ :=
    tendsto_finsetSum Finset.univ fun i _ =>
      ((EuclideanSpace.proj i).continuous.continuousAt.comp hw).smul (hS i)
  exact hsum.congr (he.mono heq)

/-- Over the Möbius bundle, of first Stiefel–Whitney class not zero, the Clifford algebras have
no continuous odd section of square `-1`: the bundle of algebras is twisted, unlike that of the
trivial line bundle, where the vector `1` is such a section. -/
theorem mobius_not_exists_odd_section :
    ¬ ∃ s : ∀ z, CliffordFibre MobiusLine z,
      Continuous (fun z => (⟨z, s z⟩ :
        TotalSpace (CliffordModel (EuclideanSpace ℝ (Fin 1))) (CliffordFibre MobiusLine))) ∧
      ∀ z, (cliffordBundle (EuclideanSpace ℝ (Fin 1)) MobiusLine).gradeInvolution z (s z) = -s z ∧
        s z * s z = (-1 : ℂ) • 1 := by
  rintro ⟨s, hs, hz⟩
  have key : ∀ z, ∃ w : MobiusLine z, ‖w‖ = 1 ∧ cliffordVector z w = s z := by
    intro z
    let u : MobiusLine z := (EuclideanSpace.single (0 : Fin 1) (1 : ℝ) : EuclideanSpace ℝ (Fin 1))
    have hu : ‖u‖ = 1 := by
      change ‖(EuclideanSpace.single (0 : Fin 1) (1 : ℝ) : EuclideanSpace ℝ (Fin 1))‖ = 1
      simp
    have : Nontrivial (CliffordFibre MobiusLine z) := Module.nontrivial_of_finrank_pos (R := ℂ)
      (by rw [finrank_cliffordFibre (EuclideanSpace ℝ (Fin 1)) MobiusLine z]; positivity)
    set α := (cliffordBundle (EuclideanSpace ℝ (Fin 1)) MobiusLine).gradeInvolution z
    set c := cliffordVector z u
    have hc : α c = -c := gradeInvolution_cliffordVector _ _ z u
    have hc2 : c * c = (-1 : ℂ) • 1 := by
      rw [cliffordVector_mul_self, hu]
      norm_num
    have hind : ∀ a b : ℂ, a • (1 : CliffordFibre MobiusLine z) + b • c = 0 → a = 0 ∧ b = 0 := by
      intro a b h
      have h' := congrArg α h
      rw [map_add, map_smul, map_smul, map_one, hc, map_zero, smul_neg] at h'
      have ha : (2 * a) • (1 : CliffordFibre MobiusLine z) = 0 := by
        linear_combination (norm := module) h + h'
      have ha0 : a = 0 := by simpa using (smul_eq_zero.1 ha).resolve_right one_ne_zero
      refine ⟨ha0, ?_⟩
      rw [ha0, zero_smul, zero_add] at h
      by_contra hb
      have hc0 := (smul_eq_zero.1 h).resolve_left hb
      rw [hc0, zero_mul] at hc2
      simp at hc2
    have hli : LinearIndependent ℂ ![(1 : CliffordFibre MobiusLine z), c] :=
      LinearIndependent.pair_iff.2 hind
    have hspan := hli.span_eq_top_of_card_eq_finrank (by
      rw [finrank_cliffordFibre (EuclideanSpace ℝ (Fin 1)) MobiusLine z]
      simp)
    have hmem : s z ∈ Submodule.span ℂ (Set.range ![(1 : CliffordFibre MobiusLine z), c]) := by
      rw [hspan]
      trivial
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.singleton_union, Submodule.mem_span_pair] at hmem
    obtain ⟨a, b, hab⟩ := hmem
    have hodd := (hz z).1
    rw [← hab, map_add, map_smul, map_smul, map_one, hc, smul_neg] at hodd
    have ha : (2 * a) • (1 : CliffordFibre MobiusLine z) = 0 := by
      linear_combination (norm := module) hodd
    have ha0 : a = 0 := by simpa using (smul_eq_zero.1 ha).resolve_right one_ne_zero
    rw [ha0, zero_smul, zero_add] at hab
    have hsq := (hz z).2
    rw [← hab, smul_mul_smul_comm, hc2, smul_smul, ← sub_eq_zero, ← sub_smul] at hsq
    have hb : b * b = 1 := by
      have := (smul_eq_zero.1 hsq).resolve_right one_ne_zero
      linear_combination -this
    rcases mul_self_eq_one_iff.1 hb with rfl | rfl
    · exact ⟨u, hu, by rw [← hab, one_smul]⟩
    · refine ⟨-u, by rw [norm_neg]; exact hu, ?_⟩
      rw [← hab, neg_one_smul]
      simp only [cliffordVector, TensorProduct.tmul_neg, map_neg, c]
      rfl
  choose w hw1 hw2 using key
  refine Bundle.Mobius.not_exists_continuous_unit_section
    ⟨fun z => ⟨z, w z⟩, continuous_section_of_continuous_cliffordVector _ _ ?_,
      fun z => ⟨rfl, hw1 z⟩⟩
  simpa only [hw2] using hs

end Mobius

section Line

/-- The trivial line bundle over the circle: algebras of dimension `2`, in which the vector `1`
is odd of square `-1`. -/
theorem line_example (z : Circle) :
    Module.finrank ℂ (CliffordFibre (Trivial Circle ℝ) z) = 2 ∧
      cliffordVector (E := Trivial Circle ℝ) z (1 : ℝ) *
          cliffordVector (E := Trivial Circle ℝ) z (1 : ℝ) = (-1 : ℂ) • 1 ∧
      (cliffordBundle ℝ (Trivial Circle ℝ)).gradeInvolution z
          (cliffordVector (E := Trivial Circle ℝ) z (1 : ℝ)) =
        -cliffordVector (E := Trivial Circle ℝ) z (1 : ℝ) := by
  refine ⟨by simpa using finrank_cliffordFibre ℝ (Trivial Circle ℝ) z, ?_,
    gradeInvolution_cliffordVector ℝ _ z _⟩
  have h := cliffordVector_mul_self (E := Trivial Circle ℝ) (x := z) (1 : ℝ)
  refine h.trans ?_
  norm_num

/-- The zero bundle gives algebras of dimension `1`. -/
theorem zero_example (z : Circle) :
    Module.finrank ℂ (CliffordFibre (Trivial Circle (EuclideanSpace ℝ (Fin 0))) z) = 1 := by
  simpa using finrank_cliffordFibre (EuclideanSpace ℝ (Fin 0))
    (Trivial Circle (EuclideanSpace ℝ (Fin 0))) z

end Line

end Bundle.CliffordBundleSanity
