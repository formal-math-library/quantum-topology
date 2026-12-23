import Canon.Lemmas.FloerAnalysis.Diagram.MultiDiagramData
import Canon.Lemmas.FloerAnalysis.Diagram.TorusTripleDiagram
import Canon.Lemmas.FloerAnalysis.HAT.Differential
import Canon.Lemmas.FloerAnalysis.TRI.TriangleMapLevels
import Canon.Published2.TriangleProduct

/-!
# Tests for the product that counts triangles
-/

namespace Published2.TriangleProduct.Sanity

open FloerAnalysis Set
open scoped TensorProduct

private theorem tensorDifferential_zero {M N : Type*} [AddCommMonoid M] [Module (ZMod 2) M]
    [AddCommMonoid N] [Module (ZMod 2) N] :
    tensorDifferential (0 : M →ₗ[ZMod 2] M) (0 : N →ₗ[ZMod 2] N) = 0 := by
  simp [tensorDifferential]

/-- Without differentials and with equal levels the notion is the associative law: here the product
of two generators is given by a binary operation. -/
theorem isAssociative_iff_assoc {T : Type*} (p : T × T → T) :
    IsAssociative (ι := Fin 4) (G := fun _ _ => T) (fun _ _ _ => (0 : ℚ)) (fun _ _ _ => 0)
      (fun _ _ _ => Finsupp.lmapDomain (ZMod 2) (ZMod 2) p ∘ₗ
        (finsuppTensorFinsupp' (ZMod 2) T T).toLinearMap) ↔
      ∀ x y z, p (p (x, y), z) = p (x, p (y, z)) := by
  set f := Finsupp.lmapDomain (ZMod 2) (ZMod 2) p ∘ₗ
    (finsuppTensorFinsupp' (ZMod 2) T T).toLinearMap with hf
  have mul_tmul (x y : T) :
      f (Finsupp.single x 1 ⊗ₜ Finsupp.single y 1) = Finsupp.single (p (x, y)) 1 := by
    simp [hf, finsuppTensorFinsupp'_single_tmul_single]
  constructor
  · rintro ⟨-, h⟩ x y z
    obtain ⟨s, -, hs⟩ := h 0 1 2 3 (by decide) (by decide) (by decide)
    have := congr($hs ((Finsupp.single x 1 ⊗ₜ Finsupp.single y 1) ⊗ₜ Finsupp.single z 1))
    rw [tensorDifferential_zero, tensorDifferential_zero] at this
    simpa [mul_tmul, sub_eq_zero, Finsupp.single_left_inj] using this
  · refine fun h => ⟨fun _ _ _ _ _ => ⟨?_, fun _ _ _ => by simp [tensorLevel]⟩,
      fun _ _ _ _ _ _ _ => ⟨0, fun _ _ h => by simp at h, ?_⟩⟩
    · rw [tensorDifferential_zero, LinearMap.zero_comp, LinearMap.comp_zero]
    · have e : f ∘ₗ f.rTensor _ = (f ∘ₗ f.lTensor _) ∘ₗ
          (TensorProduct.assoc (ZMod 2) _ _ _).toLinearMap :=
        ((Finsupp.basisSingleOne.tensorProduct Finsupp.basisSingleOne).tensorProduct
          Finsupp.basisSingleOne).ext fun x => by
            simp [Module.Basis.tensorProduct_apply', mul_tmul, h]
      rw [LinearMap.comp_zero, LinearMap.zero_comp, add_zero, e]
      exact LinearMap.ext fun x => sub_self _

/-- Subtraction of integers is not associative. -/
theorem not_isAssociative_sub : ¬ IsAssociative (ι := Fin 4) (G := fun _ _ => ℤ)
    (fun _ _ _ => (0 : ℚ)) (fun _ _ _ => 0) (fun _ _ _ =>
      Finsupp.lmapDomain (ZMod 2) (ZMod 2) (fun x => x.1 - x.2) ∘ₗ
        (finsuppTensorFinsupp' (ZMod 2) ℤ ℤ).toLinearMap) := fun h => by
  simpa using (isAssociative_iff_assoc _).1 h 0 0 1

/-- With one generator everywhere and the product that is not zero, the level of a product is at
most the sum of the levels. -/
theorem isAssociative_iff_level (A : Fin 3 → Fin 3 → ℚ) :
    IsAssociative (G := fun _ _ => Unit) (fun i j _ => A i j) (fun _ _ _ => 0)
      (fun _ _ _ => Finsupp.lmapDomain (ZMod 2) (ZMod 2) Prod.fst ∘ₗ
        (finsuppTensorFinsupp' (ZMod 2) Unit Unit).toLinearMap) ↔ A 0 2 ≤ A 0 1 + A 1 2 := by
  constructor
  · rintro ⟨h, -⟩
    simpa [tensorLevel, finsuppTensorFinsupp'_single_tmul_single] using
      (h 0 1 2 (by decide) (by decide)).2 ((), ()) ()
  · refine fun h => ⟨fun i j l hij hjl => ?_, fun i j l m hij hjl hlm => by omega⟩
    obtain ⟨rfl, rfl, rfl⟩ : i = 0 ∧ j = 1 ∧ l = 2 := by omega
    refine ⟨?_, fun x y _ => by simpa [tensorLevel] using h⟩
    rw [tensorDifferential_zero, LinearMap.zero_comp, LinearMap.comp_zero]

section

open HeegaardFloer
open scoped Manifold

/-- Without an almost complex structure there is no differential. -/
private theorem hatDifferential_zero (D : PointedDiagram) :
    D.hatDifferential (fun _ _ => 0) = 0 := by
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ D.lower) ∩
      torus.model SymmetricProductSpace.mk (range ∘ D.upper)) := D.finite_generator
  have h0 : ¬ IsAlmostComplexPath 𝓘(ℝ, Fin D.d → ℂ)
      (fun (_ : ℝ) (_ : SymmetricProductSpace D.Surface D.d) => 0) := fun h => by
    have h1 : (0 : ℂ) = -1 := congrFun (h.1 0 ⟨le_rfl, zero_le_one⟩
      (SymmetricProductSpace.mk fun _ => Classical.arbitrary D.Surface)
      (fun _ : Fin D.d => (1 : ℂ))) ⟨0, D.d_pos⟩
    simp at h1
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun y => ?_)
  refine (HatDifferential.single_apply x y).trans ?_
  unfold diskCount
  refine finsum_eq_zero_of_forall_eq_zero fun φ => ?_
  split_ifs with h
  · have he : unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) (fun _ _ => 0) (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ = ∅ :=
      eq_empty_of_forall_notMem fun _ ⟨_, hu, _⟩ => h0 hu.1
    exact (congrArg (fun s : Set _ => ((s.ncard : ℕ) : ZMod 2)) he).trans (by simp)
  · rfl

/-- For three families, without differentials, the triangles of a nearly symmetric structure
respect the levels. -/
theorem areTrianglesAssociative_three {D : MultiDiagram 3} (Δ : MultiAnalyticData D)
    {z : Finset D.Surface} (hz : ∀ p ∈ z, p ∉ ⋃ i, ⋃ c, range (D.curve i c))
    {F : ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    (hF : ∀ i j, IsNearlySymmetric (range ∘ D.curve i) (range ∘ D.curve j) Δ.marked
      Δ.nearDiagonal Δ.metric F) :
    AreTrianglesAssociative D z (fun _ _ _ _ => 0) fun _ _ _ _ => F := by
  refine fun A hA => ⟨fun i j l hij hjl => ⟨?_, ?_⟩, fun i j l m hij hjl hlm => by omega⟩
  · simp only [hatDifferential_zero]
    rw [tensorDifferential_zero, LinearMap.zero_comp, LinearMap.comp_zero]
  · exact Δ.doesNotRaiseLevel_triangleMap (T := 1) (Jab := fun _ => F) (Jbc := fun _ => F)
      (Jac := fun _ => F) hz hA hij hjl ⟨(hF i j).2.1.2.comp
        ((contMDiffOn_const (c := (0 : ℝ))).prodMk contMDiffOn_snd)
        fun _ _ => ⟨⟨le_rfl, zero_le_one⟩, mem_univ _⟩, fun _ _ => ⟨hF i j, hF j l⟩,
        fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- An example: three circles on a torus, any two of them meeting in one point. -/
theorem exists_areTrianglesAssociative_torus :
    ∃ F, AreTrianglesAssociative (TorusTripleDiagram.hexagonDiagram 1)
      {TorusTripleDiagram.trianglePoint} (fun _ _ _ _ => 0) fun _ _ _ _ => F := by
  obtain ⟨Δ⟩ := nonempty_multiAnalyticData
    (TorusTripleDiagram.hexagonDiagram 1)
  obtain ⟨F, hF⟩ := Δ.exists_isNearlySymmetric
  refine ⟨F, areTrianglesAssociative_three Δ (fun p hp => ?_) hF⟩
  rw [Finset.mem_singleton.1 hp]
  simp only [mem_iUnion, not_exists]
  exact TorusTripleDiagram.notMem_range TorusTripleDiagram.trianglePoint_spec

end

end Published2.TriangleProduct.Sanity
