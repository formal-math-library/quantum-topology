/-
Tests for the homomorphism from the elliptic double to Jordan's algebra.
-/
import Canon.QuantumGroup.QuantumDModule.DiffOpHom
import Canon.QuantumGroup.QuantumDModule.DiffOp.Sanity
import Canon.Lemmas.QuantumGroup.QuantumDModule.CyclicThreeCompletion
import Canon.Lemmas.QuantumGroup.QuantumDModule.TrivialCompletion

/-!
# Tests for `D_q(U) → D_U`

The values at the canonical matrices, entry by entry, that these determine the map, that the copy
of `U` inside `D_U` meets the image in the entries of the monodromy, and a module where the image
of `B_W` is not `1`.  If these entries fill `U` the map is onto.  For `ℤ/3` with a non-degenerate
bicharacter it is an isomorphism, and the functions, restricted along it, are a faithful module with
all endomorphisms in the image.  Where `R = 1` the copy `B` goes to scalars.
-/

noncomputable section

namespace Hopf.RibbonCompletion.DiffOpHomSanity

universe u v w

open TensorProduct Hopf.RibbonCompletion.EllipticDouble.Sanity
open Hopf.RibbonCompletion.FunctionRep (entry_lTensor)

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U] (𝓡 : RibbonCompletion k U)
  [𝓡.LOperators]

/-- A module over `D_U`, restricted to `D_q(U)`: on the canonical matrices it is the action of
`A_W` and of the monodromy. -/
theorem map_restrict_matA_matB {M : Type w} [AddCommGroup M] [Module k M]
    (α : 𝓡.DiffOp →ₐ[k] Module.End k M)
    (W : FDRep k U) (hW : 𝓡.category W) :
    Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V)) (DiffOp.restrict 𝓡 α)
        (EllipticDouble.matA 𝓡 W hW) =
        Algebra.TensorProduct.map (AlgHom.id k _) α (DiffOp.matA 𝓡 W hW) ∧
      Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V)) (DiffOp.restrict 𝓡 α)
          (EllipticDouble.matB 𝓡 W hW) =
        Algebra.TensorProduct.map (AlgHom.id k _) α (DiffOp.matB 𝓡 W hW) := by
  obtain ⟨h₁, h₂⟩ := Classical.choose_spec (p := fun φ : 𝓡.EllipticDouble →ₐ[k] 𝓡.DiffOp =>
    ∀ (W : FDRep k U) (hW : 𝓡.category W),
      Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V)) φ (EllipticDouble.matA 𝓡 W hW) =
          DiffOp.matA 𝓡 W hW ∧
        Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V)) φ
            (EllipticDouble.matB 𝓡 W hW) = DiffOp.matB 𝓡 W hW)
    (EllipticDouble.exists_algHom (DiffOp.isFusionFamily_matA 𝓡) (DiffOp.isFusionFamily_matB 𝓡)
      (DiffOp.isCrossed_matA_matB 𝓡)) W hW
  rw [DiffOp.restrict, show Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V))
      (α.comp (DiffOp.ofEllipticDouble 𝓡)) =
    (Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V)) α).comp
      (Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V)) (DiffOp.ofEllipticDouble 𝓡)) from
    Algebra.TensorProduct.ext' fun _ _ => rfl, AlgHom.comp_apply, AlgHom.comp_apply]
  exact ⟨congrArg _ h₁, congrArg _ h₂⟩

/-- `A_W` goes to `A_W`, and `B_W` to the monodromy of `W` with its second leg in `D_U`. -/
theorem map_matA_matB (W : FDRep k U) (hW : 𝓡.category W) :
    Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V)) (DiffOp.ofEllipticDouble 𝓡)
        (EllipticDouble.matA 𝓡 W hW) = DiffOp.matA 𝓡 W hW ∧
      Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V)) (DiffOp.ofEllipticDouble 𝓡)
          (EllipticDouble.matB 𝓡 W hW) =
        Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V)) (DiffOp.ofU 𝓡)
          (𝓡.monodromy W hW) :=
  Classical.choose_spec (p := fun φ : 𝓡.EllipticDouble →ₐ[k] 𝓡.DiffOp =>
    ∀ (W : FDRep k U) (hW : 𝓡.category W),
      Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V)) φ (EllipticDouble.matA 𝓡 W hW) =
          DiffOp.matA 𝓡 W hW ∧
        Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V)) φ
            (EllipticDouble.matB 𝓡 W hW) = DiffOp.matB 𝓡 W hW) _ W hW

/-- The generator of the first copy at a coefficient goes to the generator of `A` at that
coefficient, and the generator of the second copy to the entry of the monodromy. -/
theorem apply_generator (W : FDRep k U) (hW : 𝓡.category W)
    (ω : Module.Dual k (Module.End k W.V)) :
    DiffOp.ofEllipticDouble 𝓡
        (EllipticDouble.proj 𝓡 (EllipticDouble.generator 𝓡 false (𝓡.coefficient W hW ω))) =
      DiffOp.proj 𝓡 (TensorAlgebra.ι k (𝓡.coefficient W hW ω, 0)) ∧
    DiffOp.ofEllipticDouble 𝓡
        (EllipticDouble.proj 𝓡 (EllipticDouble.generator 𝓡 true (𝓡.coefficient W hW ω))) =
      DiffOp.ofU 𝓡 (entry U ω (𝓡.monodromy W hW)) := by
  obtain ⟨hA, hB⟩ := map_matA_matB 𝓡 W hW
  have e : ∀ b, entry 𝓡.DiffOp ω (pushMatrix (DiffOp.ofEllipticDouble 𝓡) W.V
      ((EllipticDouble.proj 𝓡).toLinearMap.lTensor _
        (EllipticDouble.generatorMatrix 𝓡 b W hW))) =
      DiffOp.ofEllipticDouble 𝓡
        (EllipticDouble.proj 𝓡 (EllipticDouble.generator 𝓡 b (𝓡.coefficient W hW ω))) := fun b => by
    rw [pushMatrix_eq, entry_lTensor, entry_lTensor]
    exact congrArg _ (congrArg _ (entry_generatorMatrix 𝓡 b W hW ω))
  refine ⟨?_, ?_⟩
  · rw [← e false]
    refine (congrArg (entry 𝓡.DiffOp ω) hA).trans ?_
    rw [DiffOp.matA, entry_lTensor]
    exact congrArg _ (lid_rTensor_canonicalElement 𝓡 _ W hW ω)
  · rw [← e true]
    refine (congrArg (entry 𝓡.DiffOp ω) hB).trans ?_
    rw [map_id_eq_lTensor, entry_lTensor]
    rfl

/-- An algebra map on `D_q(U)` is determined by the images of the two canonical families: the
homomorphism is the only one with these values. -/
theorem eq_ofEllipticDouble (φ : 𝓡.EllipticDouble →ₐ[k] 𝓡.DiffOp)
    (hA : ∀ W hW, pushMatrix φ W.V (EllipticDouble.matA 𝓡 W hW) = DiffOp.matA 𝓡 W hW)
    (hB : ∀ W hW, pushMatrix φ W.V (EllipticDouble.matB 𝓡 W hW) = DiffOp.matB 𝓡 W hW) :
    φ = DiffOp.ofEllipticDouble 𝓡 := by
  have key : ∀ (b : Bool) (f : 𝓡.coefficientSpace),
      φ (EllipticDouble.proj 𝓡 (EllipticDouble.generator 𝓡 b f)) =
        DiffOp.ofEllipticDouble 𝓡 (EllipticDouble.proj 𝓡 (EllipticDouble.generator 𝓡 b f)) := by
    intro b f
    obtain ⟨W, hW, ω, hω⟩ := (mem_coefficientSpace_iff 𝓡 f).1 f.2
    rw [show f = 𝓡.coefficient W hW ω from Subtype.ext hω]
    have e : ∀ ψ : 𝓡.EllipticDouble →ₐ[k] 𝓡.DiffOp,
        entry 𝓡.DiffOp ω (pushMatrix ψ W.V ((EllipticDouble.proj 𝓡).toLinearMap.lTensor _
          (EllipticDouble.generatorMatrix 𝓡 b W hW))) =
        ψ (EllipticDouble.proj 𝓡 (EllipticDouble.generator 𝓡 b (𝓡.coefficient W hW ω))) :=
      fun ψ => by
        rw [pushMatrix_eq, entry_lTensor, entry_lTensor]
        exact congrArg _ (congrArg _ (entry_generatorMatrix 𝓡 b W hW ω))
    rw [← e, ← e]
    refine congrArg (entry 𝓡.DiffOp ω) ?_
    cases b
    · exact (hA W hW).trans (map_matA_matB 𝓡 W hW).1.symm
    · exact (hB W hW).trans (map_matA_matB 𝓡 W hW).2.symm
  refine AlgHom.ext fun x => ?_
  obtain ⟨t, rfl⟩ := RingQuot.mkAlgHom_surjective k (EllipticDouble.Rel 𝓡) x
  exact DFunLike.congr_fun (TensorAlgebra.hom_ext (f := φ.comp (EllipticDouble.proj 𝓡))
    (g := (DiffOp.ofEllipticDouble 𝓡).comp (EllipticDouble.proj 𝓡))
    (LinearMap.prod_ext (LinearMap.ext (key false)) (LinearMap.ext (key true)))) t

/-- The entries of every monodromy, in the copy of `U`, are in the image. -/
theorem monodromy_mem_range (W : FDRep k U) (hW : 𝓡.category W)
    (ω : Module.Dual k (Module.End k W.V)) :
    DiffOp.ofU 𝓡 (entry U ω (𝓡.monodromy W hW)) ∈ (DiffOp.ofEllipticDouble 𝓡).range :=
  ⟨_, (apply_generator 𝓡 W hW ω).2⟩

/-- The copy `B` is not killed: for `ℤ/3` with a non-degenerate bicharacter the image of some
`B_W` is not `1`. -/
theorem exists_map_matB_ne_one {k : Type} [Field k] [Invertible (3 : k)] {ζ : k}
    (hζ : ζ ^ 2 + ζ + 1 = 0) :
    ∃ (𝓡 : RibbonCompletion k (MonoidAlgebra k (Multiplicative (ZMod 3)))) (_ : 𝓡.LOperators)
      (W : FDRep k (MonoidAlgebra k (Multiplicative (ZMod 3)))) (hW : 𝓡.category W),
      𝓡.IsFactorizable ∧
        pushMatrix (DiffOp.ofEllipticDouble 𝓡) W.V (EllipticDouble.matB 𝓡 W hW) ≠ 1 := by
  obtain ⟨𝓡, _, W, hW, α, β, hf, -, -, -, -, hne, -⟩ := DiffOpSanity.exists_cyclicThree hζ
  exact ⟨𝓡, inferInstance, W, hW, hf, fun h => hne ((map_matA_matB 𝓡 W hW).2.symm.trans h)⟩

/-- Where Rosso's map is onto `U` the map is onto `D_U`: `A` and `U` generate `D_U`. -/
theorem surjective_ofEllipticDouble
    (hU : ∀ x : U, ∃ (W : FDRep k U) (hW : 𝓡.category W) (ω : Module.Dual k (Module.End k W.V)),
      entry U ω (𝓡.monodromy W hW) = x) :
    Function.Surjective (DiffOp.ofEllipticDouble 𝓡) := by
  rw [← AlgHom.range_eq_top, eq_top_iff]
  rintro y -
  obtain ⟨t, rfl⟩ := RingQuot.mkAlgHom_surjective k (DiffOp.Rel 𝓡) y
  change DiffOp.proj 𝓡 t ∈ _
  induction t using TensorAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ r
  | mul a b ha hb => rw [map_mul]; exact Subalgebra.mul_mem _ ha hb
  | add a b ha hb => rw [map_add]; exact Subalgebra.add_mem _ ha hb
  | ι p =>
    obtain ⟨f, x⟩ := p
    rw [show (f, x) = (f, 0) + (0, x) by simp, map_add, map_add]
    refine Subalgebra.add_mem _ ?_ ?_
    · obtain ⟨W, hW, ω, hω⟩ := (mem_coefficientSpace_iff 𝓡 _).1 f.2
      rw [show f = 𝓡.coefficient W hW ω from Subtype.ext hω]
      exact ⟨_, (apply_generator 𝓡 W hW ω).1⟩
    · obtain ⟨W, hW, ω, rfl⟩ := hU x
      exact monodromy_mem_range 𝓡 W hW ω

section TrivialR

open Hopf.RibbonCompletion.Sanity

variable {k : Type} [Field k] {G : Type} [Group G] [Finite G]

/-- Where `R = 1` the second copy is free of `A`: every `B_W` goes to `1`, although `A_W` does
not. -/
theorem map_matB_eq_one (W : FDRep k (MonoidAlgebra k G)) :
    Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V))
      (DiffOp.ofEllipticDouble (trivialCompletion k (MonoidAlgebra k G)))
      (EllipticDouble.matB (trivialCompletion k (MonoidAlgebra k G)) W trivial) = 1 := by
  rw [(map_matA_matB _ W trivial).2]
  exact (congrArg _ (mul_one _)).trans (map_one _)

/-- Where `R = 1` the second copy acts as the identity on every restricted module. -/
theorem restrict_matB_eq_one {M : Type} [AddCommGroup M] [Module k M]
    (α : (trivialCompletion k (MonoidAlgebra k G)).DiffOp →ₐ[k] Module.End k M)
    (W : FDRep k (MonoidAlgebra k G)) :
    Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V))
      (DiffOp.restrict (trivialCompletion k (MonoidAlgebra k G)) α)
      (EllipticDouble.matB (trivialCompletion k (MonoidAlgebra k G)) W trivial) = 1 := by
  refine ((map_restrict_matA_matB _ α W trivial).2).trans ?_
  rw [show DiffOp.matB (trivialCompletion k (MonoidAlgebra k G)) W trivial = 1 from
    (map_matA_matB _ W trivial).2.symm.trans (map_matB_eq_one W), map_one]

end TrivialR

section CyclicThreeIso

variable {G : Type} [CommGroup G] {K : Type} [Field K]
variable (ℛ : RibbonCompletion K (MonoidAlgebra K G)) (hall : ∀ W, ℛ.category W)

/-- The line of a character of a group. -/
abbrev lineRep (χ : G →* K) : FDRep K (MonoidAlgebra K G) :=
  ⟨K, (Algebra.lmul K K).comp (MonoidAlgebra.lift K K G χ)⟩

/-- A character as a matrix coefficient. -/
def characterCoefficient (χ : G →* K) : ℛ.coefficientSpace :=
  ℛ.coefficient (lineRep χ) (hall _) (LinearMap.applyₗ (1 : K))

/-- An element of a copy at a coefficient. -/
def copy (b : Bool) (f : ℛ.coefficientSpace) : ℛ.EllipticDouble :=
  EllipticDouble.proj ℛ (EllipticDouble.generator ℛ b f)

/-- The matrix at a line has one entry, the generator at the character. -/
theorem matrix_lineRep (b : Bool) (χ : G →* K) :
    (EllipticDouble.proj ℛ).toLinearMap.lTensor _
        (EllipticDouble.generatorMatrix ℛ b (lineRep χ) (hall _)) =
      (1 : Module.End K K) ⊗ₜ[K] copy ℛ b (characterCoefficient ℛ hall χ) := by
  refine lid_rTensor_ext fun ω => ?_
  rw [lid_rTensor_lTensor, AlgHom.toLinearMap_apply]
  refine (congrArg _ (entry_generatorMatrix ℛ b _ _ ω)).trans ?_
  rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
  rw [show ℛ.coefficient (lineRep χ) (hall _) ω = ω 1 • characterCoefficient ℛ hall χ from ?_]
  · simp [copy]
  · refine Subtype.ext (LinearMap.ext fun x => ?_)
    change ω ((lineRep χ).ρ x) = ω 1 * ((lineRep χ).ρ x) (1 : K)
    conv_lhs => rw [show (lineRep χ).ρ x = (lineRep χ).ρ x (1 : K) • (1 : Module.End K K) from
      LinearMap.ext_ring (by simp [lineRep])]
    rw [map_smul, smul_eq_mul, mul_comm]

/-- On a pair of lines a matrix with one entry is that entry in both legs. -/
theorem legs_one_tmul (χ ψ : G →* K) {X : Type} [Ring X] [Algebra K X] (x : X) :
    firstLeg K (lineRep χ).V (lineRep ψ).V X ((1 : Module.End K K) ⊗ₜ[K] x) = 1 ⊗ₜ[K] x ∧
      secondLeg K (lineRep χ).V (lineRep ψ).V X ((1 : Module.End K K) ⊗ₜ[K] x) = 1 ⊗ₜ[K] x := by
  simp [firstLeg, secondLeg, ← Algebra.TensorProduct.one_def]

/-- The form that reads the scalar of an endomorphism of the tensor square of a line. -/
def scalarTwo : Module.Dual K (Module.End K (K ⊗[K] K)) :=
  (TensorProduct.lid K K).toLinearMap ∘ₗ LinearMap.applyₗ (1 ⊗ₜ[K] 1)

/-- Two characters in one copy multiply as characters. -/
theorem copy_mul (b : Bool) (χ ψ : G →* K) :
    copy ℛ b (characterCoefficient ℛ hall χ) * copy ℛ b (characterCoefficient ℛ hall ψ) =
      copy ℛ b (characterCoefficient ℛ hall (χ * ψ)) := by
  classical
  let V := lineRep (K := K) χ
  let W := lineRep (K := K) ψ
  set T : (Module.End K (V.V ⊗[K] W.V))ˣ := ℛ.rMatrix V W (hall V) (hall W)
  set M := (EllipticDouble.proj ℛ).toLinearMap.lTensor _
      (EllipticDouble.generatorMatrix ℛ b (V.tensor W) (ℛ.tensor_mem V W (hall V) (hall W)))
  have h : firstLeg K V.V W.V _ ((1 : Module.End K K) ⊗ₜ[K]
        copy ℛ b (characterCoefficient ℛ hall χ)) * ((T : Module.End K _) ⊗ₜ[K] 1) *
      secondLeg K V.V W.V _ ((1 : Module.End K K) ⊗ₜ[K]
        copy ℛ b (characterCoefficient ℛ hall ψ)) = ((T : Module.End K _) ⊗ₜ[K] 1) * M := by
    rw [← matrix_lineRep ℛ hall b χ, ← matrix_lineRep ℛ hall b ψ]
    cases b
    · exact (mat_fusion ℛ V W (hall V) (hall W)).1
    · exact (mat_fusion ℛ V W (hall V) (hall W)).2
  have h' := congrArg (fun t => entry ℛ.EllipticDouble scalarTwo
    ((((T⁻¹ : (Module.End K (V.V ⊗[K] W.V))ˣ) : Module.End K _) ⊗ₜ[K] 1) * t)) h
  simp only [(legs_one_tmul χ ψ _).1, (legs_one_tmul χ ψ _).2, V, W] at h'
  simp [Algebra.TensorProduct.tmul_mul_tmul, ← mul_assoc, ← Algebra.TensorProduct.one_def] at h'
  rw [show entry ℛ.EllipticDouble scalarTwo M =
    copy ℛ b (ℛ.coefficient (V.tensor W) (ℛ.tensor_mem V W (hall V) (hall W)) scalarTwo) from
      (entry_lTensor _ _ _).trans (congrArg (EllipticDouble.proj ℛ)
        (entry_generatorMatrix ℛ b _ _ _))] at h'
  refine Eq.trans ?_ (h'.trans (congrArg (copy ℛ b) ?_))
  · simp [entry, scalarTwo]
  · refine Subtype.ext (MonoidAlgebra.lhom_ext' fun g => LinearMap.ext_ring ?_)
    simp [characterCoefficient, coefficient, scalarTwo, lineRep, tensorRep,
      MonoidAlgebra.lift_single, Module.endTensorEndAlgHom_apply, V, W]

/-- A character of the second copy moves past one of the first copy up to a scalar. -/
theorem exists_copy_comm (χ ψ : G →* K) :
    ∃ c : K, copy ℛ true (characterCoefficient ℛ hall χ) *
        copy ℛ false (characterCoefficient ℛ hall ψ) =
      c • (copy ℛ false (characterCoefficient ℛ hall ψ) *
        copy ℛ true (characterCoefficient ℛ hall χ)) := by
  let V := lineRep (K := K) χ
  let W := lineRep (K := K) ψ
  set T : (Module.End K (V.V ⊗[K] W.V))ˣ := ℛ.rMatrix V W (hall V) (hall W)
  set S : (Module.End K (V.V ⊗[K] W.V))ˣ := ℛ.rMatrixSwap V W (hall V) (hall W)
  refine ⟨scalarTwo ((T⁻¹ * S⁻¹ : (Module.End K (V.V ⊗[K] W.V))ˣ) : Module.End K _), ?_⟩
  have h := mat_cross ℛ V W (hall V) (hall W)
  rw [show EllipticDouble.matA ℛ W (hall W) = 1 ⊗ₜ[K] copy ℛ false (characterCoefficient ℛ hall ψ)
    from matrix_lineRep ℛ hall false ψ, show EllipticDouble.matB ℛ V (hall V) =
      1 ⊗ₜ[K] copy ℛ true (characterCoefficient ℛ hall χ) from matrix_lineRep ℛ hall true χ] at h
  have h' := congrArg (fun t => entry ℛ.EllipticDouble scalarTwo
    ((((T⁻¹ * S⁻¹ : (Module.End K (V.V ⊗[K] W.V))ˣ) : Module.End K _) ⊗ₜ[K] 1) * t)) h
  simp only [(legs_one_tmul χ ψ _).1, (legs_one_tmul χ ψ _).2, V, W,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one] at h'
  simp [S, T, V, W, mul_assoc] at h'
  simpa [entry, scalarTwo, V, W] using h'

/-- Products of one element of each copy span `D_q(U)` where characters span the coefficients. -/
theorem surjective_copy_mul
    (hO : ⊤ ≤ Submodule.span K (Set.range (characterCoefficient ℛ hall))) :
    Function.Surjective (TensorProduct.lift
      ((LinearMap.mul K ℛ.EllipticDouble).compl₁₂
        ((EllipticDouble.proj ℛ).toLinearMap ∘ₗ EllipticDouble.generator ℛ false)
        ((EllipticDouble.proj ℛ).toLinearMap ∘ₗ EllipticDouble.generator ℛ true))) := by
  set m := TensorProduct.lift ((LinearMap.mul K ℛ.EllipticDouble).compl₁₂
        ((EllipticDouble.proj ℛ).toLinearMap ∘ₗ EllipticDouble.generator ℛ false)
        ((EllipticDouble.proj ℛ).toLinearMap ∘ₗ EllipticDouble.generator ℛ true))
  have hm : ∀ f g, m (f ⊗ₜ[K] g) = copy ℛ false f * copy ℛ true g := fun _ _ => rfl
  -- left multiplication by the two copies preserves the range
  have hgen : ∀ (b : Bool) (f : ℛ.coefficientSpace)
      (t : ℛ.coefficientSpace ⊗[K] ℛ.coefficientSpace), copy ℛ b f * m t ∈ LinearMap.range m := by
    intro b f t
    induction hO (Submodule.mem_top (x := f)) using Submodule.span_induction with
    | zero => simp [copy]
    | add x y _ _ hx hy => simpa [copy, add_mul] using add_mem hx hy
    | smul c x _ hx => simpa [copy] using Submodule.smul_mem _ c hx
    | mem x hx =>
      obtain ⟨χ, rfl⟩ := hx
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simpa [mul_add] using add_mem hx hy
      | tmul u v =>
        rw [hm]
        induction hO (Submodule.mem_top (x := u)) using Submodule.span_induction with
        | zero => simp [copy]
        | add x y _ _ hx hy => simpa [copy, add_mul, mul_add] using add_mem hx hy
        | smul c x _ hx => simpa [copy] using Submodule.smul_mem _ c hx
        | mem x hx =>
          obtain ⟨ξ, rfl⟩ := hx
          cases b
          · rw [← mul_assoc, copy_mul]
            exact ⟨_, hm _ _⟩
          · induction hO (Submodule.mem_top (x := v)) using Submodule.span_induction with
            | zero => simp [copy]
            | add x y _ _ hx hy => simpa [copy, mul_add] using add_mem hx hy
            | smul c x _ hx => simpa [copy] using Submodule.smul_mem _ c hx
            | mem x hx =>
              obtain ⟨η, rfl⟩ := hx
              obtain ⟨c, hc⟩ := exists_copy_comm ℛ hall χ ξ
              rw [← mul_assoc, hc, smul_mul_assoc, mul_assoc, copy_mul]
              exact Submodule.smul_mem _ c ⟨_, hm _ _⟩
  have hone : ∀ b : Bool, copy ℛ b (ℛ.coefficient (FDRep.trivial K _) ℛ.trivial_mem
      (LinearMap.applyₗ (1 : K))) = 1 := by
    intro b
    have h : (EllipticDouble.proj ℛ).toLinearMap.lTensor _
        (EllipticDouble.generatorMatrix ℛ b (FDRep.trivial K _) ℛ.trivial_mem) = 1 := by
      cases b
      · exact (mat_trivial ℛ).1
      · exact (mat_trivial ℛ).2
    have h' := congrArg (entry ℛ.EllipticDouble
      (LinearMap.applyₗ (1 : K) : Module.Dual K (Module.End K K))) h
    refine (((entry_lTensor _ _ _).trans (congrArg (EllipticDouble.proj ℛ)
      (entry_generatorMatrix ℛ b _ _ _))).symm.trans h').trans ?_
    simp [entry, Algebra.TensorProduct.one_def]
  suffices h : ∀ (x : ℛ.EllipticDouble) (q : ℛ.EllipticDouble),
      q ∈ LinearMap.range m → x * q ∈ LinearMap.range m by
    intro x
    simpa using h x 1 ⟨_, by rw [hm, hone, hone, one_mul]⟩
  intro x
  obtain ⟨t, rfl⟩ := RingQuot.mkAlgHom_surjective K (EllipticDouble.Rel ℛ) x
  change ∀ q, q ∈ LinearMap.range m → EllipticDouble.proj ℛ t * q ∈ LinearMap.range m
  induction t using TensorAlgebra.induction with
  | algebraMap r =>
    intro q hq
    rw [AlgHom.commutes, ← Algebra.smul_def]
    exact Submodule.smul_mem _ r hq
  | mul a b ha hb => intro q hq; rw [map_mul, mul_assoc]; exact ha _ (hb _ hq)
  | add a b ha hb => intro q hq; rw [map_add, add_mul]; exact add_mem (ha _ hq) (hb _ hq)
  | ι p =>
    rintro q ⟨s, rfl⟩
    obtain ⟨f, g⟩ := p
    rw [show (f, g) = (f, 0) + (0, g) by simp, map_add, map_add, add_mul]
    exact add_mem (hgen false f s) (hgen true g s)

end CyclicThreeIso

/-- **The source's isomorphism in a factorizable case.** For `ℤ/3` with a non-degenerate
bicharacter the map is bijective, and the functions on the group, the basic module of `D_U`,
restrict to a faithful module over `D_q(U)` in which every endomorphism occurs. -/
theorem bijective_cyclicThree {k : Type} [Field k] [Invertible (3 : k)] {ζ : k}
    (hζ : ζ ^ 2 + ζ + 1 = 0) :
    ∃ (𝓡 : RibbonCompletion k (MonoidAlgebra k (Multiplicative (ZMod 3)))) (_ : 𝓡.LOperators),
      𝓡.IsFactorizable ∧ Function.Bijective (DiffOp.ofEllipticDouble 𝓡) ∧
      ∃ α : 𝓡.DiffOp →ₐ[k] Module.End k (Multiplicative (ZMod 3) → k),
        (∀ (g : Multiplicative (ZMod 3)) (ψ : Multiplicative (ZMod 3) → k)
          (p : Multiplicative (ZMod 3)),
          α (DiffOp.ofU 𝓡 (MonoidAlgebra.of k _ g)) ψ p = ψ (g⁻¹ * p)) ∧
        Function.Bijective (DiffOp.restrict 𝓡 α) := by
  classical
  let 𝓡 := CyclicThree.completion hζ
  have hall : ∀ W, 𝓡.category W := fun _ => trivial
  let A := MonoidAlgebra k (Multiplicative (ZMod 3))
  have hf : 𝓡.IsFactorizable := (isFactorizable_ofRibbonElement_iff_isFactorizable _).2
    (Hopf.CyclicThree.isFactorizable_rMatrix_gen hζ)
  obtain ⟨α, h₁, h₂, -⟩ := FunctionRep.exists_functionRep_commGroup 𝓡 hall
  have hαs : Function.Surjective α := FunctionRep.functionRep_surjective 𝓡 hall α h₁ h₂
  have : FiniteDimensional k A := Module.Finite.of_basis (MonoidAlgebra.basis _ k)
  have htop : 𝓡.coefficientSpace = ⊤ := coefficientSpace_eq_top _ hall
  have : FiniteDimensional k 𝓡.coefficientSpace :=
    Module.Finite.equiv (LinearEquiv.ofTop _ htop).symm
  have : Module.Free k 𝓡.coefficientSpace :=
    Module.Free.of_equiv (LinearEquiv.ofTop _ htop).symm
  have hd : Module.finrank k 𝓡.coefficientSpace = Module.finrank k A :=
    (LinearEquiv.ofTop _ htop).finrank_eq.trans Subspace.dual_finrank_eq
  have hA : Module.finrank k A = 3 := by
    rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis (Multiplicative (ZMod 3)) k)]
    simp
  have hU : ∀ x : A, ∃ (W : FDRep k A) (hW : 𝓡.category W)
      (ω : Module.Dual k (Module.End k W.V)), entry A ω (𝓡.monodromy W hW) = x := by
    obtain ⟨e, he, hval⟩ := (isFactorizable_iff 𝓡).1 hf
    intro x
    obtain ⟨f, rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (K := k)
      (V := 𝓡.coefficientSpace) (V₂ := A) hd (f := e)).1 he x
    obtain ⟨W, hW, ω, hω⟩ := (mem_coefficientSpace_iff 𝓡 _).1 f.2
    exact ⟨W, hW, ω, by rw [← hval, show f = 𝓡.coefficient W hW ω from Subtype.ext hω]⟩
  have hφs := surjective_ofEllipticDouble 𝓡 hU
  -- the three characters span the coefficients
  let χ := CyclicThree.character (k := k) hζ
  have h3 : ζ ^ 3 = 1 := by linear_combination (ζ - 1) * hζ
  have hO : ⊤ ≤ Submodule.span k (Set.range (characterCoefficient 𝓡 hall)) := by
    intro f _
    let v : ZMod 3 → k := fun a =>
      (f : Module.Dual k A) (MonoidAlgebra.of k _ (Multiplicative.ofAdd a))
    have hf' : f = (⅟3 * (v 0 + v 1 + v 2)) • characterCoefficient 𝓡 hall 1 +
        (⅟3 * (v 0 + ζ ^ 2 * v 1 + ζ * v 2)) • characterCoefficient 𝓡 hall χ +
        (⅟3 * (v 0 + ζ * v 1 + ζ ^ 2 * v 2)) • characterCoefficient 𝓡 hall (χ * χ) := by
      refine Subtype.ext (MonoidAlgebra.lhom_ext' fun g => LinearMap.ext_ring ?_)
      obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective g
      have h := inv_mul_cancel₀ (Invertible.ne_zero (3 : k))
      have key : ∀ (b : ZMod 3) (u : ZMod 3 → k), u b = (3 : k)⁻¹ * (u 0 + u 1 + u 2) +
          (3 : k)⁻¹ * (u 0 + ζ ^ 2 * u 1 + ζ * u 2) * ζ ^ b.val +
          (3 : k)⁻¹ * (u 0 + ζ * u 1 + ζ ^ 2 * u 2) * (ζ ^ b.val * ζ ^ b.val) := fun b u => by
        obtain rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 := by revert b; decide
        · rw [ZMod.val_zero]
          linear_combination -(u 0) * h - (3 : k)⁻¹ * (u 1 + u 2) * hζ
        · rw [ZMod.val_one]
          linear_combination -(u 1) * h - (3 : k)⁻¹ * (u 0 + u 2) * hζ -
            (3 : k)⁻¹ * (2 * u 1 + ζ * u 2) * h3
        · rw [show (2 : ZMod 3).val = 2 from rfl]
          linear_combination -(u 2) * h - (3 : k)⁻¹ * (u 0 + u 1) * hζ -
            (3 : k)⁻¹ * (ζ * u 0 + (ζ + ζ ^ 2) * u 1 + (2 + ζ ^ 3) * u 2) * h3
      refine (key a v).trans (Eq.symm ?_)
      simp [characterCoefficient, coefficient, lineRep, χ, CyclicThree.character, v,
        MonoidAlgebra.lift_single]
    rw [hf']
    exact add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
  have hms := surjective_copy_mul 𝓡 hall hO
  have hrs : Function.Surjective (DiffOp.restrict 𝓡 α) := hαs.comp hφs
  have hdim : Module.finrank k (𝓡.coefficientSpace ⊗[k] 𝓡.coefficientSpace) =
      Module.finrank k (Module.End k (Multiplicative (ZMod 3) → k)) := by
    rw [Module.finrank_tensorProduct, hd, hA, Module.finrank_linearMap,
      Module.finrank_fintype_fun_eq_card]
    simp
  let : AddCommGroup (𝓡.coefficientSpace ⊗[k] 𝓡.coefficientSpace) :=
    Module.addCommMonoidToAddCommGroup k
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
    (f := (DiffOp.restrict 𝓡 α).toLinearMap ∘ₗ TensorProduct.lift
      ((LinearMap.mul k 𝓡.EllipticDouble).compl₁₂
        ((EllipticDouble.proj 𝓡).toLinearMap ∘ₗ EllipticDouble.generator 𝓡 false)
        ((EllipticDouble.proj 𝓡).toLinearMap ∘ₗ EllipticDouble.generator 𝓡 true)))).2
    (fun y => by
      obtain ⟨x, rfl⟩ := hrs y
      obtain ⟨s, rfl⟩ := hms x
      exact ⟨s, by rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply]⟩)
  have hri : Function.Injective (DiffOp.restrict 𝓡 α) := fun x y h => by
    obtain ⟨s, rfl⟩ := hms x
    obtain ⟨t, rfl⟩ := hms y
    exact congrArg _ (hinj h)
  exact ⟨𝓡, inferInstance, hf, ⟨fun x y h => hri (congrArg α h), hφs⟩, α, h₁, hri, hrs⟩

end Hopf.RibbonCompletion.DiffOpHomSanity

end
