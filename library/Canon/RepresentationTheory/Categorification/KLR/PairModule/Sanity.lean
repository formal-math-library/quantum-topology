import Canon.RepresentationTheory.Categorification.KLR.PairModule
import Canon.RepresentationTheory.Categorification.KLR.Module.Sanity

noncomputable section

open CategoryTheory

namespace KLR.PairModule.Sanity

open SimpleGraph SimpleGraph.KlrModuleSanity

/-- The zero graded `R(ν)⊗R(ν′)`-module, one vertex, over `ℚ`. -/
def zeroPair (ν ν' : Fin 1 →₀ ℕ) : (⊥ : SimpleGraph (Fin 1)).GradedKlrPairModule.{0} ℚ ν ν' where
  carrier := PUnit.{1}
  grading _ := ⊥
  isInternal := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
    ⟨iSupIndep_def.2 fun _ => Submodule.disjoint_def.2 fun x _ _ => Subsingleton.elim x 0,
      eq_top_iff.2 fun x _ => Subsingleton.elim (0 : PUnit.{1}) x ▸ zero_mem _⟩
  genL_smul_mem _ _ _ _ := (Submodule.mem_bot ℚ).2 (Subsingleton.elim _ _)
  genR_smul_mem _ _ _ _ := (Submodule.mem_bot ℚ).2 (Subsingleton.elim _ _)
  unit_smul _ := Subsingleton.elim _ _

/-- Inhabitant at the empty case `ν = ν′ = 0`. -/
def zeroPairEmpty : (⊥ : SimpleGraph (Fin 1)).GradedKlrPairModule.{0} ℚ 0 0 :=
  zeroPair 0 0

/-- Row on the bare `shift`: `(N{a})_d = N_{d-a}`. -/
theorem shift_grading_row {I : Type*} {G : SimpleGraph I} {k : Type*} [CommRing k]
    {ν ν' : I →₀ ℕ} (N : G.GradedKlrPairModule k ν ν') (a d : ℤ) :
    (N.shift a).grading d = N.grading (d - a) :=
  rfl

/-- Row on the bare `forgetPair`: it keeps the carrier. -/
theorem forgetPair_obj_row {I : Type*} {G : SimpleGraph I} {k : Type*} [CommRing k]
    {ν ν' : I →₀ ℕ} (N : G.GradedKlrPairModule k ν ν') :
    ((forgetPair G k ν ν').obj N : Type _) = N.carrier :=
  rfl

section Laws

open QuiverHecke TensorProduct

variable {I : Type} {G : SimpleGraph I} {k : Type} [CommRing k] {ν ν' : I →₀ ℕ}
  (M : G.GradedKlrPairModule.{0} k ν ν')

/-- A dot on a strand of `ν` raises the degree by `2`. -/
theorem dot_left_raises_two (a : Fin ν.degree) (j : Fin ν.degree → I) {d : ℤ} {x : M.carrier}
    (hx : x ∈ M.grading d) :
    ((Hull.gen _ _ ∅ (.dot a j) : G.KlrHull k ν.degree) ⊗ₜ[k] (1 : G.KlrHull k ν'.degree)) • x ∈
      M.grading (d + 2) := by
  simpa [klrDegree] using M.genL_smul_mem (.dot a j) d x hx

/-- A dot on a strand of `ν′` raises the degree by `2`. -/
theorem dot_right_raises_two (a : Fin ν'.degree) (j : Fin ν'.degree → I) {d : ℤ} {x : M.carrier}
    (hx : x ∈ M.grading d) :
    ((1 : G.KlrHull k ν.degree) ⊗ₜ[k] (Hull.gen _ _ ∅ (.dot a j) : G.KlrHull k ν'.degree)) • x ∈
      M.grading (d + 2) := by
  simpa [klrDegree] using M.genR_smul_mem (.dot a j) d x hx

/-- Non-example: no module living in degree `0` alone lets a dot act by anything but `0`; so `k`
in degree `0` with a dot acting by `1` is no graded module. -/
theorem dot_smul_eq_zero_of_concentrated (h : ∀ d ≠ 0, M.grading d = ⊥) (a : Fin ν'.degree)
    (j : Fin ν'.degree → I) {x : M.carrier} (hx : x ∈ M.grading 0) :
    ((1 : G.KlrHull k ν.degree) ⊗ₜ[k] (Hull.gen _ _ ∅ (.dot a j) : G.KlrHull k ν'.degree)) • x =
      0 := by
  have h2 := dot_right_raises_two M a j hx
  rw [h (0 + 2) (by norm_num)] at h2
  exact (Submodule.mem_bot k).1 h2

end Laws

section Colours

open QuiverHecke TensorProduct

variable {I : Type} {G : SimpleGraph I} {k : Type} [CommRing k] {i i' : I}
  (M : G.GradedKlrPairModule.{0} k (Finsupp.single i 1) (Finsupp.single i' 1))

/-- An idempotent of another colour on the left strand kills the whole module. -/
theorem idemL_other_smul_eq_zero {j : I} (hj : j ≠ i) (x : M.carrier) :
    ((Hull.gen _ _ ∅ (.idem fun _ => j) : G.KlrHull k (Finsupp.single i 1).degree) ⊗ₜ[k]
      (1 : G.KlrHull k (Finsupp.single i' 1).degree)) • x = 0 := by
  rw [← M.unit_smul x, smul_smul, Algebra.TensorProduct.tmul_mul_tmul, klrUnit_single G k i,
    idem_mul_idem, if_neg fun h => hj (congrFun h ⟨0, by simp [Finsupp.degree_single]⟩),
    zero_tmul]
  exact zero_smul (G.KlrPairHull k (Finsupp.single i 1) (Finsupp.single i' 1)) x

/-- An idempotent of another colour on the right strand kills the whole module. -/
theorem idemR_other_smul_eq_zero {j : I} (hj : j ≠ i') (x : M.carrier) :
    ((1 : G.KlrHull k (Finsupp.single i 1).degree) ⊗ₜ[k]
      (Hull.gen _ _ ∅ (.idem fun _ => j) : G.KlrHull k (Finsupp.single i' 1).degree)) • x = 0 := by
  rw [← M.unit_smul x, smul_smul, Algebra.TensorProduct.tmul_mul_tmul, klrUnit_single G k i',
    idem_mul_idem, if_neg fun h => hj (congrFun h ⟨0, by simp [Finsupp.degree_single]⟩),
    tmul_zero]
  exact zero_smul (G.KlrPairHull k (Finsupp.single i 1) (Finsupp.single i' 1)) x

end Colours

section Polynomial

open QuiverHecke TensorProduct

/-- Two vertices and no edge. -/
abbrev G₂ : SimpleGraph (Fin 2) := ⊥

/-- The weight of one strand of the colour `0`. -/
abbrev α : Fin 2 →₀ ℕ := Finsupp.single 0 1

/-- `R(α₀) → ℚ[X₀, X₁]`, the dot going to the variable `v`. -/
def strandHom (v : Fin 2) : G₂.KlrHull ℚ α.degree →ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
  (MvPolynomial.rename fun _ : Unit => v).comp
    (evalPoly G₂ ℚ (degree_single_sub_one 0) fun _ => 0)

/-- The value of `strandHom` on idempotents. -/
theorem strandHom_idem (v : Fin 2) (j : Fin α.degree → Fin 2) :
    strandHom v (Hull.gen _ _ ∅ (.idem j)) = if j = (fun _ => 0) then 1 else 0 := by
  rw [strandHom, AlgHom.comp_apply, evalPoly_idem]
  split_ifs <;> simp

/-- The value of `strandHom` on dots. -/
theorem strandHom_dot (v : Fin 2) (a : Fin α.degree) (j : Fin α.degree → Fin 2) :
    strandHom v (Hull.gen _ _ ∅ (.dot a j)) =
      if j = (fun _ => 0) then MvPolynomial.X v else 0 := by
  rw [strandHom, AlgHom.comp_apply, evalPoly_dot]
  split_ifs <;> simp

/-- `R(α₀) ⊗ R(α₀) → ℚ[X₀, X₁]`. -/
def pairHom : G₂.KlrPairHull ℚ α α →ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
  Algebra.TensorProduct.lift (strandHom 0) (strandHom 1) fun _ _ => Commute.all _ _

/-- A pure tensor acts by the product of the two values. -/
theorem pairHom_tmul (a b : G₂.KlrHull ℚ α.degree) :
    pairHom (a ⊗ₜ[ℚ] b) = strandHom 0 a * strandHom 1 b :=
  Algebra.TensorProduct.lift_tmul _ _ _ a b

/-- Either generator multiplies a polynomial into the degree raised by its own. -/
theorem strandHom_gen_mul_mem (v : Fin 2) (g : Gen (Fin 2) α.degree) (d : ℤ)
    {p : MvPolynomial (Fin 2) ℚ}
    (hp : p ∈ MvPolynomial.weightedHomogeneousSubmodule ℚ (fun _ : Fin 2 => (2 : ℤ)) d) :
    strandHom v (Hull.gen _ _ ∅ g) * p ∈
      MvPolynomial.weightedHomogeneousSubmodule ℚ (fun _ : Fin 2 => (2 : ℤ))
        (d + G₂.klrDegree g) := by
  cases g with
  | idem j =>
    rw [strandHom_idem, show G₂.klrDegree (Gen.idem j) = 0 by rfl, add_zero]
    split_ifs
    · rwa [one_mul]
    · rw [zero_mul]; exact zero_mem _
  | dot a j =>
    rw [strandHom_dot, show G₂.klrDegree (Gen.dot a j) = 2 by simp [klrDegree]]
    split_ifs
    · rw [MvPolynomial.mem_weightedHomogeneousSubmodule] at hp ⊢
      rw [add_comm]
      exact (MvPolynomial.isWeightedHomogeneous_X ℚ _ v).mul hp
    · rw [zero_mul]; exact zero_mem _
  | cross c _ => exact (Fin.cast (degree_single_sub_one 0) c).elim0

/-- `R(α₀) ⊗ R(α₀) ≅ ℚ[X₀, X₁]` acting on itself, each dot of degree `2`. -/
def polyPair : G₂.GradedKlrPairModule.{0} ℚ α α :=
  letI : Module (G₂.KlrPairHull ℚ α α) (MvPolynomial (Fin 2) ℚ) :=
    Module.compHom _ pairHom.toRingHom
  { carrier := MvPolynomial (Fin 2) ℚ
    instModule := this
    instModuleK := inferInstance
    instTower := ⟨fun c x y => by
      show pairHom (c • x) * y = c • (pairHom x * y)
      rw [map_smul, smul_mul_assoc]⟩
    grading := MvPolynomial.weightedHomogeneousSubmodule ℚ fun _ : Fin 2 => (2 : ℤ)
    isInternal := by
      classical
      have := MvPolynomial.weightedDecomposition (R := ℚ) (w := fun _ : Fin 2 => (2 : ℤ))
      exact DirectSum.Decomposition.isInternal
        (ℳ := MvPolynomial.weightedHomogeneousSubmodule ℚ fun _ : Fin 2 => (2 : ℤ))
    genL_smul_mem := fun g d x hx => by
      show pairHom _ * x ∈ _
      rw [pairHom_tmul, map_one, mul_one]
      exact strandHom_gen_mul_mem 0 g d hx
    genR_smul_mem := fun g d x hx => by
      show pairHom _ * x ∈ _
      rw [pairHom_tmul, map_one, one_mul]
      exact strandHom_gen_mul_mem 1 g d hx
    unit_smul := fun x => by
      show pairHom _ * x = x
      rw [pairHom_tmul, klrUnit_single, strandHom_idem, strandHom_idem, if_pos rfl, one_mul,
        one_mul] }

/-- The dot of the one strand. -/
abbrev dot : G₂.KlrHull ℚ α.degree :=
  Hull.gen _ _ ∅ (.dot ⟨0, by simp [Finsupp.degree_single]⟩ fun _ => 0)

/-- The left dot takes `1` to `X₀` and the right dot takes it to `X₁`, two different vectors. -/
theorem polyPair_dots :
    (show MvPolynomial (Fin 2) ℚ from
      ((dot ⊗ₜ[ℚ] 1 : G₂.KlrPairHull ℚ α α) • (show polyPair.carrier from
        (1 : MvPolynomial (Fin 2) ℚ)))) = MvPolynomial.X 0 ∧
    (show MvPolynomial (Fin 2) ℚ from
      ((1 ⊗ₜ[ℚ] dot : G₂.KlrPairHull ℚ α α) • (show polyPair.carrier from
        (1 : MvPolynomial (Fin 2) ℚ)))) = MvPolynomial.X 1 ∧
    (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ≠ MvPolynomial.X 1 := by
  refine ⟨?_, ?_, fun h => absurd (MvPolynomial.X_injective h) (by decide)⟩
  · show pairHom _ * 1 = _
    rw [mul_one, pairHom_tmul, map_one, mul_one, strandHom_dot, if_pos rfl]
  · show pairHom _ * 1 = _
    rw [mul_one, pairHom_tmul, map_one, one_mul, strandHom_dot, if_pos rfl]

/-- `1` sits in degree `0`, and `X₀ X₁`, the value of both dots on it, in degree `4` and no
other. -/
theorem polyPair_degrees :
    (1 : MvPolynomial (Fin 2) ℚ) ∈ polyPair.grading 0 ∧
      (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ∈ polyPair.grading 4 ∧
      ∀ d ≠ 4, (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ∉
        polyPair.grading d := by
  have h : MvPolynomial.IsWeightedHomogeneous (fun _ : Fin 2 => (2 : ℤ))
      (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) 4 :=
    (MvPolynomial.isWeightedHomogeneous_X ℚ _ 0).mul (MvPolynomial.isWeightedHomogeneous_X ℚ _ 1)
  exact ⟨MvPolynomial.isWeightedHomogeneous_one ℚ _, h, fun d hd h' =>
    hd (MvPolynomial.IsWeightedHomogeneous.inj_right (mul_ne_zero (MvPolynomial.X_ne_zero 0)
      (MvPolynomial.X_ne_zero 1)) h' h)⟩

/-- The polynomial module is no shift of itself by `2`: `1` is not in degree `0` there. -/
theorem polyPair_shift_two :
    (1 : MvPolynomial (Fin 2) ℚ) ∈ (polyPair.shift 2).grading 2 ∧
      (1 : MvPolynomial (Fin 2) ℚ) ∉ (polyPair.shift 2).grading 0 :=
  ⟨polyPair_degrees.1, fun h => absurd (MvPolynomial.IsWeightedHomogeneous.inj_right one_ne_zero
    (show MvPolynomial.IsWeightedHomogeneous _ (1 : MvPolynomial (Fin 2) ℚ) ((0 : ℤ) - 2) from h)
    (MvPolynomial.isWeightedHomogeneous_one ℚ _)) (by decide)⟩

end Polynomial

end KLR.PairModule.Sanity
