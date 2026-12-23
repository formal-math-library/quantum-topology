/-
Tests for the image of the quantum representation.
-/
import Canon.QuantumRep.Image
import Canon.QuantumRep.Basic.Sanity
import Canon.Lemmas.LinearAlgebra.SkolemNoether
import Canon.QuantumRep.OperatorSpace.Sanity
import Canon.QuantumRep.SO3Rep.Sanity
import Canon.Lemmas.QuantumRep.FiniteImage.Assembly
import Canon.Lemmas.QuantumRep.FiniteImage.Punctured

/-!
# Tests for `QuantumRep.projectiveImage`

* An automorphism of the operator space lies in the image exactly when a diffeomorphism that
  preserves the colours moves the classes of framed links in the same way.
* With colours that tell the marked points apart only the diffeomorphisms that fix every marked
  point count.
* When every mapping class preserves the colours, as without marked points or with one colour on
  all of them, the image is the range of the homomorphism `QuantumRep.repHom`.
* The projective linear group: where the operators are the endomorphisms of a space on which
  mapping classes act by conjugation, two classes give one element of the image exactly when
  their automorphisms of the space differ by a scalar.
* At level `2`, where the spaces are lines, the image is trivial.
* The SO(3) theory at odd `p`: the image is the range of `QuantumRep.so3Rep`; at `p = 3` it is
  trivial and the torus has a space of dimension `(p - 1) / 2 = 1`; for `p ≥ 5` it is infinite on
  closed surfaces of genus at least two.
* At the levels `2`, `3`, `4` and `6` the image is finite, so the images of all mapping classes,
  Dehn twists among them, have finite order.
* The torus at level `3`: the image contains an element of order `4`, is not commutative, consists
  of automorphisms of the algebra of operators, and contains neither the doubling of operators nor
  the transposition of matrices, although the transposition fixes the identity operator.
* On the torus at level `3` the image is a subgroup of `PGL(2, ℂ)`: it embeds in Mathlib's
  projective linear group of the plane, each element being the conjugation by a matrix
  representing its value.
* On the annulus the spin that permutes marked points of one colour gives an element of the image
  whose order divides the number of points.
-/

namespace QuantumRep

open scoped Manifold ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  (o : Manifold.Orientation I S) (P : Set S) (A : ℂˣ)
  (c : ConnectedComponents (I.boundary S) → ℕ) (d : S → ℕ)

/-- An automorphism of the operator space lies in the image exactly when some diffeomorphism of
the marked surface keeps the colour of every marked point and moves the classes of framed links
as the automorphism does. -/
theorem mem_projectiveImage_iff_exists_diffeo (hP : P.Finite)
    (T : OperatorSpace o P A c d ≃ₗ[ℂ] OperatorSpace o P A c d) :
    T ∈ projectiveImage o P A c d hP ↔
      ∃ f : Surface.diffeoGroup o P, (∀ p ∈ P, d ((f : S ≃ₜ S) p) = d p) ∧
        ∀ L L' : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ),
          shadow L' = Prod.map (f : S ≃ₜ S) id '' shadow L →
            T (OperatorSpace.mk o P A c d L) = OperatorSpace.mk o P A c d L' := by
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
    exact ⟨f, hφ f rfl, fun L L' h => rep_apply_mk o P A c d _ hφ f rfl L L' h⟩
  · rintro ⟨f, hf, hT⟩
    have hφ := preservesColours_mk_of_isTotallyDisconnected hP.isTotallyDisconnected f hf
    exact ⟨QuotientGroup.mk f, hφ,
      (eq_rep_of_forall_apply_mk o P A c d _ hφ f rfl T hT).symm⟩

/-- When all mapping classes preserve the colours the image is the range of the homomorphism
`QuantumRep.repHom`. -/
theorem projectiveImage_eq_range (hP : P.Finite)
    (h : ∀ φ : Surface.Mod o P, PreservesColours d φ) :
    projectiveImage o P A c d hP = (repHom o P A c d h).range := by
  ext T
  exact ⟨fun ⟨φ, _, hT⟩ => ⟨φ, hT⟩, fun ⟨φ, hT⟩ => ⟨φ, h φ, hT⟩⟩

/-- With one colour on all marked points every mapping class has its value in the image. -/
theorem rep_mem_projectiveImage_of_forall_eq (hP : P.Finite)
    (h : ∀ p ∈ P, ∀ q ∈ P, d p = d q) (φ : Surface.Mod o P) :
    rep o P A c d φ (preservesColours_of_forall_eq h φ) ∈ projectiveImage o P A c d hP :=
  ⟨φ, preservesColours_of_forall_eq h φ, rfl⟩

/-- With colours that tell all marked points apart nothing is permuted: the elements of the
image are the automorphisms induced by the diffeomorphisms that fix every marked point. -/
theorem mem_projectiveImage_iff_of_injOn (hP : P.Finite) (hd : P.InjOn d)
    (T : OperatorSpace o P A c d ≃ₗ[ℂ] OperatorSpace o P A c d) :
    T ∈ projectiveImage o P A c d hP ↔
      ∃ f : Surface.diffeoGroup o P, (∀ p ∈ P, (f : S ≃ₜ S) p = p) ∧
        ∀ L L' : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ),
          shadow L' = Prod.map (f : S ≃ₜ S) id '' shadow L →
            T (OperatorSpace.mk o P A c d L) = OperatorSpace.mk o P A c d L' :=
  (mem_projectiveImage_iff_exists_diffeo o P A c d hP T).trans <| exists_congr fun f =>
    and_congr_left fun _ => forall₂_congr fun _ hp =>
      ⟨hd (apply_mem_of_mem_diffeoGroup f hp) hp, congrArg d⟩

/-- The image lies in the projective linear group.  Let the operator space be the space of
endomorphisms of `V` and let the automorphism `U φ` of `V` implement each class `φ` of a surface
without marked points by conjugation.  Every element of the image is the conjugation by some
`U φ`, and two classes give the same element exactly when their automorphisms differ by a
scalar. -/
theorem projectiveImage_eq_conj {V : Type*} [AddCommGroup V] [Module ℂ V]
    (e : OperatorSpace o (∅ : Set S) A c d ≃ₗ[ℂ] Module.End ℂ V)
    (U : Surface.Mod o (∅ : Set S) → (V ≃ₗ[ℂ] V))
    (hU : ∀ φ x, e ((rep o ∅ A c d φ) x) =
      (U φ).toLinearMap ∘ₗ e x ∘ₗ (U φ).symm.toLinearMap) :
    (∀ T ∈ projectiveImage o ∅ A c d Set.finite_empty, ∃ φ, ∀ x,
      e (T x) = (U φ).toLinearMap ∘ₗ e x ∘ₗ (U φ).symm.toLinearMap) ∧
    ∀ φ ψ, rep o ∅ A c d φ = rep o ∅ A c d ψ ↔ ∃ a : ℂ, ∀ v, U φ v = a • U ψ v := by
  refine ⟨fun T ⟨φ, _, hT⟩ => ⟨φ, fun x => by rw [← hT]; exact hU φ x⟩, fun φ ψ => ?_⟩
  have key : rep o ∅ A c d φ = rep o ∅ A c d ψ ↔
      LinearEquiv.conjAlgAut ℂ V (U φ) = LinearEquiv.conjAlgAut ℂ V (U ψ) := by
    constructor
    · intro h
      refine AlgEquiv.ext fun y => ?_
      obtain ⟨x, rfl⟩ := e.surjective y
      rw [LinearEquiv.conjAlgAut_apply, LinearEquiv.conjAlgAut_apply, ← hU, ← hU, h]
    · intro h
      refine LinearEquiv.ext fun x => e.injective ?_
      rw [hU, hU, ← LinearEquiv.conjAlgAut_apply, ← LinearEquiv.conjAlgAut_apply, h]
  rw [key, LinearEquiv.conjAlgAut_eq_iff]

/-- At level `2` the spaces of the theory are lines and the image is trivial. -/
theorem projectiveImage_eq_bot_of_level_two (hP : P.Finite) (hA : (A : ℂ) ^ 4 = -1) :
    projectiveImage o P A c d hP = ⊥ :=
  (Subgroup.eq_bot_iff_forall _).2 fun _ ⟨φ, hφ, hT⟩ =>
    hT.symm.trans (rep_eq_one_of_level_two o P A c d hA φ hφ)

end General

section Torus

variable {A : ℂˣ} (c : ConnectedComponents (((𝓡 1).prod (𝓡 1)).boundary (Circle × Circle)) → ℕ)
  (d : Circle × Circle → ℕ)

/-- The image of the mapping class group of the torus at the level `3` contains an element of
order `4`, the value of a Dehn twist; in particular it is not trivial. -/
theorem exists_orderOf_eq_four_torus (hA : IsPrimitiveRoot A (4 * 3)) :
    ∃ T ∈ projectiveImage Surface.torusOrientation (∅ : Set (Circle × Circle)) A c d
      Set.finite_empty, orderOf T = 4 :=
  ⟨_, ⟨QuotientGroup.mk (Torus.slDiffeo Surface.torusOrientation Torus.twistMatrix),
    preservesColours_empty d _, rfl⟩,
    orderOf_rep_torus_twist_of_level_three hA c d _
      (Torus.slDiffeo_twistMatrix_apply Surface.torusOrientation)⟩

/-- The image of the mapping class group of the torus at the level `3` is not commutative: in
the matrix model the twist is the conjugation by a diagonal matrix with two different entries
and the quarter turn the conjugation by a matrix with no zero entry. -/
theorem exists_not_commute_torus (hA : IsPrimitiveRoot A (4 * 3)) :
    ∃ T ∈ projectiveImage Surface.torusOrientation (∅ : Set (Circle × Circle)) A c d
        Set.finite_empty,
      ∃ U ∈ projectiveImage Surface.torusOrientation (∅ : Set (Circle × Circle)) A c d
        Set.finite_empty, T * U ≠ U * T := by
  obtain ⟨Θ, -, -, hf, hg⟩ := exists_linearEquiv_matrix_rep_torus_of_level_three hA c d
    (Torus.slDiffeo Surface.torusOrientation Torus.twistMatrix)
    (Torus.slDiffeo Surface.torusOrientation Torus.quarterTurnMatrix)
    (Torus.slDiffeo_twistMatrix_apply Surface.torusOrientation)
    (Torus.slDiffeo_quarterTurnMatrix_apply Surface.torusOrientation)
  refine ⟨_, ⟨QuotientGroup.mk (Torus.slDiffeo Surface.torusOrientation Torus.twistMatrix),
      preservesColours_empty d _, rfl⟩, _,
    ⟨QuotientGroup.mk (Torus.slDiffeo Surface.torusOrientation Torus.quarterTurnMatrix),
      preservesColours_empty d _, rfl⟩, fun h => ?_⟩
  have h' := congrArg Θ (LinearEquiv.congr_fun h (Θ.symm !![1, 0; 0, 0]))
  simp only [LinearEquiv.mul_apply, hf, hg, LinearEquiv.apply_symm_apply] at h'
  have hκ : -(A : ℂ) ^ 3 ≠ 0 ∧ -(A : ℂ) ^ 3 ≠ 1 :=
    ⟨neg_ne_zero.2 (pow_ne_zero 3 A.ne_zero), fun h3 =>
      (pow_six_ne_one_and_pow_three_ne_neg_one hA).2 (by linear_combination -h3)⟩
  generalize -(A : ℂ) ^ 3 = κ at hκ h'
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h'
  simp [Matrix.inv_def, Matrix.det_fin_two, Matrix.adjugate_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two, hκ.1] at h01
  have hne : ((-1 - 1 : ℂ))⁻¹ ≠ 0 := by norm_num
  exact hκ.2 (inv_eq_one.1 (mul_left_cancel₀ hne (h01.trans (mul_one _).symm)))

/-- Every element of the image of the torus is an automorphism of the algebra of operators:
in any identification of the operators with matrices that turns stacking into products, it
respects products. -/
theorem apply_mul_of_mem_projectiveImage_torus
    (Θ : OperatorSpace Surface.torusOrientation (∅ : Set (Circle × Circle)) A c d ≃ₗ[ℂ]
      Matrix (Fin 2) (Fin 2) ℂ)
    (hΘ : ∀ L₁ L₂ : TorusLink,
      Θ (OperatorSpace.mk Surface.torusOrientation ∅ A c d (L₁.stack L₂)) =
        Θ (OperatorSpace.mk Surface.torusOrientation ∅ A c d L₁) *
          Θ (OperatorSpace.mk Surface.torusOrientation ∅ A c d L₂))
    {T : OperatorSpace Surface.torusOrientation (∅ : Set (Circle × Circle)) A c d ≃ₗ[ℂ]
      OperatorSpace Surface.torusOrientation (∅ : Set (Circle × Circle)) A c d}
    (hT : T ∈ projectiveImage Surface.torusOrientation ∅ A c d Set.finite_empty)
    (x y : OperatorSpace Surface.torusOrientation (∅ : Set (Circle × Circle)) A c d) :
    Θ (T (Θ.symm (Θ x * Θ y))) = Θ (T x) * Θ (T y) := by
  obtain ⟨φ, hφ, rfl⟩ := hT
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  have hs := fun z => Submodule.eq_top_iff'.1
    (span_range_operatorSpace_mk (o := Surface.torusOrientation)
      (P := (∅ : Set (Circle × Circle))) A c d) z
  induction hs x using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => simp only [map_add, add_mul, ha, hb]
  | smul a b _ hb => simp only [map_smul, smul_mul_assoc, hb]
  | mem a ha =>
    obtain ⟨L₁, rfl⟩ := ha
    induction hs y using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb => simp only [map_add, mul_add, ha, hb]
    | smul a b _ hb => simp only [map_smul, mul_smul_comm, hb]
    | mem b hb =>
      obtain ⟨L₂, rfl⟩ := hb
      obtain ⟨L₁', h₁⟩ := exists_shadow_eq_image f.2 L₁
      obtain ⟨L₂', h₂⟩ := exists_shadow_eq_image f.2 L₂
      rw [← hΘ, LinearEquiv.symm_apply_apply, rep_mk_stack _ _ c d f h₁ h₂, hΘ,
        rep_mk_of_shadow hφ f rfl h₁, rep_mk_of_shadow hφ f rfl h₂]

/-- Non-examples on the torus at the level `3`: the doubling of operators is not in the image,
as it moves the identity operator, and neither is the transposition of matrices in the matrix
model, which fixes the identity operator and reverses products. -/
theorem exists_notMem_projectiveImage_torus (hA : IsPrimitiveRoot A (4 * 3)) :
    ∃ D U : OperatorSpace Surface.torusOrientation (∅ : Set (Circle × Circle)) A c d ≃ₗ[ℂ]
        OperatorSpace Surface.torusOrientation (∅ : Set (Circle × Circle)) A c d,
      (∀ x, D x = (2 : ℂ) • x) ∧
      D ∉ projectiveImage Surface.torusOrientation ∅ A c d Set.finite_empty ∧
      U (OperatorSpace.mk Surface.torusOrientation ∅ A c d ∅) =
        OperatorSpace.mk Surface.torusOrientation ∅ A c d ∅ ∧
      U ∉ projectiveImage Surface.torusOrientation ∅ A c d Set.finite_empty := by
  obtain ⟨Θ, h1, hΘ, -, -⟩ := exists_linearEquiv_matrix_rep_torus_of_level_three hA c d
    (Torus.slDiffeo Surface.torusOrientation Torus.twistMatrix)
    (Torus.slDiffeo Surface.torusOrientation Torus.quarterTurnMatrix)
    (Torus.slDiffeo_twistMatrix_apply Surface.torusOrientation)
    (Torus.slDiffeo_quarterTurnMatrix_apply Surface.torusOrientation)
  refine ⟨LinearEquiv.smulOfNeZero ℂ _ 2 two_ne_zero,
    Θ.trans ((Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℂ ℂ).trans Θ.symm),
    fun x => rfl, ?_, ?_, fun hU => ?_⟩
  · rintro ⟨φ, hφ, h⟩
    have h2 := rep_apply_mk_empty Surface.torusOrientation ∅ A c d φ hφ
    rw [h] at h2
    have h3 := congrArg (fun x => Θ x 0 0) h2
    simp [h1] at h3
  · apply Θ.injective
    simp [h1]
  · have h := apply_mul_of_mem_projectiveImage_torus c d Θ hΘ hU
      (Θ.symm !![1, 0; 0, 0]) (Θ.symm !![0, 1; 0, 0])
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) h
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- In the matrix model the elements of the image of the torus act by automorphisms of the
algebra of matrices. -/
theorem exists_injective_hom_algAut_torus
    (Θ : OperatorSpace Surface.torusOrientation (∅ : Set (Circle × Circle)) A c d ≃ₗ[ℂ]
      Matrix (Fin 2) (Fin 2) ℂ)
    (h1 : Θ (OperatorSpace.mk Surface.torusOrientation ∅ A c d ∅) = 1)
    (hΘ : ∀ L₁ L₂ : TorusLink,
      Θ (OperatorSpace.mk Surface.torusOrientation ∅ A c d (L₁.stack L₂)) =
        Θ (OperatorSpace.mk Surface.torusOrientation ∅ A c d L₁) *
          Θ (OperatorSpace.mk Surface.torusOrientation ∅ A c d L₂)) :
    ∃ aut : projectiveImage Surface.torusOrientation (∅ : Set (Circle × Circle)) A c d
        Set.finite_empty →* (Matrix (Fin 2) (Fin 2) ℂ ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ),
      Function.Injective aut ∧ ∀ T M, aut T M = Θ (T.1 (Θ.symm M)) := by
  have hfix : ∀ T : projectiveImage Surface.torusOrientation (∅ : Set (Circle × Circle)) A c d
      Set.finite_empty, T.1 (Θ.symm 1) = Θ.symm 1 := by
    rintro ⟨T, φ, hφ, rfl⟩
    rw [← h1, LinearEquiv.symm_apply_apply]
    exact rep_apply_mk_empty _ _ _ _ _ φ hφ
  let aut : projectiveImage Surface.torusOrientation (∅ : Set (Circle × Circle)) A c d
      Set.finite_empty →* (Matrix (Fin 2) (Fin 2) ℂ ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) :=
    { toFun := fun T => AlgEquiv.ofLinearEquiv (Θ.symm.trans (T.1.trans Θ))
        (by simp [hfix T])
        (fun M N => by
          simpa using apply_mul_of_mem_projectiveImage_torus c d Θ hΘ T.2 (Θ.symm M) (Θ.symm N))
      map_one' := AlgEquiv.ext fun M => by simp
      map_mul' := fun T U => AlgEquiv.ext fun M => by simp }
  have haut : ∀ T M, aut T M = Θ (T.1 (Θ.symm M)) := fun T M => rfl
  refine ⟨aut, fun T U h => Subtype.ext (LinearEquiv.ext fun x => Θ.injective ?_), haut⟩
  simpa [haut] using AlgEquiv.congr_fun h (Θ x)

/-- An injective action by automorphisms of the algebra of matrices is an injective homomorphism
to the projective linear group. -/
theorem exists_injective_hom_projGenLinGroup {G : Type*} [Group G]
    {aut : G →* (Matrix (Fin 2) (Fin 2) ℂ ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)}
    (hinj : Function.Injective aut) :
    ∃ ι : G →* Matrix.ProjGenLinGroup (Fin 2) ℂ, Function.Injective ι ∧
      ∀ T g, ι T = Matrix.ProjGenLinGroup.mk g ↔ ∀ M, aut T M =
        (g : Matrix (Fin 2) (Fin 2) ℂ) * M *
          ((g⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) := by
  refine ⟨(Matrix.ProjGenLinGroup.equivAlgAut (Fin 2) ℂ).symm.toMonoidHom.comp aut,
    (Matrix.ProjGenLinGroup.equivAlgAut (Fin 2) ℂ).symm.injective.comp hinj, fun T g => ?_⟩
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_eq,
    Matrix.ProjGenLinGroup.equivAlgAut_mk, AlgEquiv.ext_iff]
  exact forall_congr' fun M => by rw [Matrix.GeneralLinearGroup.conjAlgAut_apply]

-- Taking the model of the operators apart is slow to elaborate over the large operator space.
set_option maxHeartbeats 400000 in
/-- **The projective linear group.**  On the torus at the level `3` the image embeds in
`PGL(2, ℂ)`: in the matrix model of the operators each of its elements is the conjugation by a
matrix, whose class in the projective linear group it determines. -/
theorem exists_injective_hom_projGenLinGroup_torus (hA : IsPrimitiveRoot A (4 * 3)) :
    ∃ (Θ : OperatorSpace Surface.torusOrientation (∅ : Set (Circle × Circle)) A c d ≃ₗ[ℂ]
        Matrix (Fin 2) (Fin 2) ℂ)
      (ι : projectiveImage Surface.torusOrientation (∅ : Set (Circle × Circle)) A c d
        Set.finite_empty →* Matrix.ProjGenLinGroup (Fin 2) ℂ),
      Θ (OperatorSpace.mk Surface.torusOrientation ∅ A c d ∅) = 1 ∧
      Function.Injective ι ∧
      ∀ T g, ι T = Matrix.ProjGenLinGroup.mk g ↔ ∀ x, Θ (T.1 x) =
        (g : Matrix (Fin 2) (Fin 2) ℂ) * Θ x *
          ((g⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) := by
  obtain ⟨Θ, h1, hΘ, -, -⟩ := exists_linearEquiv_matrix_rep_torus_of_level_three hA c d
    (Torus.slDiffeo Surface.torusOrientation Torus.twistMatrix)
    (Torus.slDiffeo Surface.torusOrientation Torus.quarterTurnMatrix)
    (Torus.slDiffeo_twistMatrix_apply Surface.torusOrientation)
    (Torus.slDiffeo_quarterTurnMatrix_apply Surface.torusOrientation)
  obtain ⟨aut, hinj, haut⟩ := exists_injective_hom_algAut_torus c d Θ h1 hΘ
  obtain ⟨ι, hι, hspec⟩ := exists_injective_hom_projGenLinGroup hinj
  refine ⟨Θ, ι, h1, hι, fun T g => (hspec T g).trans ⟨fun h x => ?_, fun h M => ?_⟩⟩
  · simpa [haut] using h (Θ x)
  · simpa [haut] using h (Θ.symm M)

end Torus

section SO3

/-- The SO(3) theory at an odd `r`: on a surface without marked points the image is the range of
the quantum representation `QuantumRep.so3Rep` of that theory. -/
theorem projectiveImage_eq_so3Rep_range {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
    (o : Manifold.Orientation I S) (r : ℕ) (A : {A : ℂˣ // IsPrimitiveRoot A (2 * r)}) :
    projectiveImage o (∅ : Set S) (A : ℂˣ) 0 0 Set.finite_empty = (so3Rep o r A).range :=
  projectiveImage_eq_range o ∅ (A : ℂˣ) 0 0 Set.finite_empty (preservesColours_empty 0)

/-- Value.  In the SO(3) theory at `p = 3` the torus has a space of dimension
`(p - 1) / 2 = 1`: its operators are a line, and the image in `PGL₁` is trivial, while at the
parameter of the SU(2) theory with the same `r = 3` it has an element of order `4`. -/
theorem so3_torus_level_three (A : {A : ℂˣ // IsPrimitiveRoot A (2 * 3)}) :
    Module.finrank ℂ
        (OperatorSpace Surface.torusOrientation (∅ : Set (Circle × Circle)) (A : ℂˣ) 0 0) =
          ((3 - 1) / 2) ^ 2 ∧
      projectiveImage Surface.torusOrientation (∅ : Set (Circle × Circle)) (A : ℂˣ) 0 0
        Set.finite_empty = ⊥ := by
  have h6 : IsPrimitiveRoot ((A : ℂˣ) : ℂ) 6 := IsPrimitiveRoot.coe_units_iff.2 A.2
  have h3 : ((A : ℂˣ) : ℂ) ^ 3 = -1 :=
    (h6.pow (by norm_num) (show 6 = 3 * 2 from rfl)).eq_neg_one_of_two_right
  have hne : ((A : ℂˣ) : ℂ) + 1 ≠ 0 := fun h => by
    have h1 : ((A : ℂˣ) : ℂ) ^ 2 = 1 := by linear_combination (((A : ℂˣ) : ℂ) - 1) * h
    exact h6.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num) h1
  have hsq : ((A : ℂˣ) : ℂ) ^ 2 = (A : ℂˣ) - 1 :=
    mul_left_cancel₀ hne (by linear_combination h3)
  refine ⟨OperatorSpace.finrank_torus_of_sixth_root hsq 0 0, ?_⟩
  rw [projectiveImage_eq_so3Rep_range]
  exact MonoidHom.range_eq_bot_iff.2
    (MonoidHom.ext (SO3RepSanity.so3Rep_eq_one_of_three _ A))

/-- In the SO(3) theory at every odd `p ≥ 5` the image of the mapping class group of a closed
surface of genus at least two is infinite. -/
theorem infinite_projectiveImage_so3 {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [T2Space S] [IsManifold (𝓡 2) ∞ S] {g : ℕ}
    (Sg : Surface.ClosedOriented S g) (hg : 2 ≤ g) {p : ℕ} (hp : 5 ≤ p) (hodd : Odd p)
    (A : {A : ℂˣ // IsPrimitiveRoot A (2 * p)}) :
    (projectiveImage Sg.orientation (∅ : Set S) (A : ℂˣ) 0 0 Set.finite_empty :
      Set (OperatorSpace Sg.orientation (∅ : Set S) (A : ℂˣ) 0 0 ≃ₗ[ℂ]
        OperatorSpace Sg.orientation (∅ : Set S) (A : ℂˣ) 0 0)).Infinite := by
  rw [projectiveImage_eq_so3Rep_range, MonoidHom.coe_range]
  exact SO3RepSanity.infinite_range_so3Rep Sg hg hp hodd A

/-- At the levels `2`, `3`, `4` and `6` the image is finite, for every compact oriented surface
with finitely many marked points in its interior: in particular every element, the value of a
Dehn twist among them, has finite order. -/
theorem isOfFinOrder_of_mem_projectiveImage_of_small_level
    {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] {g n : ℕ} (o : Manifold.Orientation (𝓡∂ 2) S)
    (hS : Surface.IsOfType S g n 0) (P : Set S) (hP : P.Finite)
    (hPS : P ⊆ (𝓡∂ 2).interior S) {r : ℕ} (hr : r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 6) (A : ℂˣ)
    (hA : IsPrimitiveRoot A (4 * r)) (c : ConnectedComponents ((𝓡∂ 2).boundary S) → ℕ)
    (d : S → ℕ) {T : OperatorSpace o P A c d ≃ₗ[ℂ] OperatorSpace o P A c d}
    (hT : T ∈ projectiveImage o P A c d hP) : IsOfFinOrder T := by
  have hA' : IsPrimitiveRoot (A : ℂ) (4 * r) := IsPrimitiveRoot.coe_units_iff.2 hA
  have := finite_quotient_radical_punctured o hS hP hPS A (show 0 < r by omega)
    (hA'.pow (by omega) rfl)
  have hfin : (projectiveImage o P A c d hP :
      Set (OperatorSpace o P A c d ≃ₗ[ℂ] OperatorSpace o P A c d)).Finite :=
    finite_setOf_rep_of_level o P A c d hr hA'
  have : Finite (projectiveImage o P A c d hP) := hfin.to_subtype
  exact (projectiveImage o P A c d hP).subtype.isOfFinOrder
    (isOfFinOrder_of_finite (⟨T, hT⟩ : projectiveImage o P A c d hP))

end SO3

section Annulus

open Surface.AnnulusSpin

/-- A permutation of marked points of one colour counts.  On the annulus with `n ≥ 1` marked
points of one colour on the middle circle the spin by one `n`-th of a turn gives an element of
the image, and its order divides `n`. -/
theorem exists_pow_eq_one_mem_projectiveImage_annulus
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡∂ 1)) (Circle × Set.Icc (0 : ℝ) 1)) (A : ℂˣ)
    (c : ConnectedComponents (((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × Set.Icc (0 : ℝ) 1)) → ℕ)
    {n : ℕ} (hn : n ≠ 0) (hfin : (marked n).Finite)
    (f : Surface.diffeoGroup o (marked n))
    (hf : (f : Circle × Set.Icc (0 : ℝ) 1 ≃ₜ Circle × Set.Icc (0 : ℝ) 1) = spin (1 / n)) :
    ∃ T ∈ projectiveImage o (marked n) A c (fun _ => 0) hfin, T ^ n = 1 ∧
      ∀ L L', shadow L' = Prod.map (f : _ ≃ₜ _) id '' shadow L →
        T (OperatorSpace.mk o (marked n) A c (fun _ => 0) L) =
          OperatorSpace.mk o (marked n) A c (fun _ => 0) L' :=
  have hφ := preservesColours_of_forall_eq (o := o) (d := fun _ => 0)
    (fun _ _ _ _ => rfl) (QuotientGroup.mk f)
  ⟨_, ⟨_, hφ, rfl⟩, (rep_mk_spin_one_div_pow o A c (fun _ => 0) hn f hf hφ).1,
    fun L L' h => rep_apply_mk o (marked n) A c (fun _ => 0) _ hφ f rfl L L' h⟩

end Annulus

end QuantumRep
