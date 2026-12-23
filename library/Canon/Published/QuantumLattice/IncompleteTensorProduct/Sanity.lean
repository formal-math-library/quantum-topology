/-
Tests for the incomplete tensor product of the local spaces.
-/
import Canon.Published.QuantumLattice.IncompleteTensorProduct
import Canon.Quantum.Lattice.QuasiLocal
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-!
# Tests for the incomplete tensor product

* The products of basis vectors are an orthonormal basis, countable for a chain of qubits; the
  product of infinitely many lines is a line. The operators of a volume act on the products by their
  matrix entries, and in the same way when they are read in a larger volume.
* The product of the vectors of reference is cyclic, and the operators of all volumes generate a
  quasi-local algebra.
* Two families of vectors of reference that differ at infinitely many sites give disjoint
  representations.
-/

namespace Published.QuantumLattice.IncompleteTensorProductSanity

open Quantum.Lattice
open scoped lp InnerProductSpace

variable {V : Type*} {d : V → ℕ} {o : ∀ x, Fin (d x)}

/-! ### Products of basis vectors -/

open Classical in
/-- The product `⊗ₓ e_{σ x}` of basis vectors. -/
noncomputable def product (σ : Configuration o) : IncompleteTensorProduct o :=
  lp.single 2 σ 1

theorem inner_product (σ : Configuration o) (ψ : IncompleteTensorProduct o) :
    ⟪product σ, ψ⟫_ℂ = ψ σ := by
  classical
  simpa [product] using lp.inner_single_left (𝕜 := ℂ) σ (1 : ℂ) ψ

/-- The products of basis vectors are an orthonormal family. -/
theorem orthonormal_product : Orthonormal ℂ (product (o := o)) := by
  classical
  rw [orthonormal_iff_ite]
  intro σ τ
  rw [inner_product, product, lp.single_apply, Pi.single_apply]

/-- The products of basis vectors span a dense subspace. -/
theorem dense_span_product :
    Dense (Submodule.span ℂ (Set.range (product (o := o))) : Set (IncompleteTensorProduct o)) := by
  classical
  intro ψ
  refine mem_closure_of_tendsto (lp.hasSum_single (by simp) ψ) (.of_forall fun s => ?_)
  refine Submodule.sum_mem _ fun σ _ => ?_
  have h : lp.single 2 σ (ψ σ) = ψ σ • product σ := by
    rw [product, ← lp.single_smul, smul_eq_mul, mul_one]
  exact h ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ, rfl⟩)

/-- Over countably many sites the orthonormal basis is countable. -/
theorem countable_configuration [Countable V] (o : ∀ x, Fin (d x)) :
    Countable (Configuration o) := by
  classical
  let f (σ : Configuration o) : Finset (Σ x, Fin (d x)) := σ.2.toFinset.image fun x => ⟨x, σ.1 x⟩
  have hf (σ : Configuration o) (x : V) (b : Fin (d x)) :
      ⟨x, b⟩ ∈ f σ ↔ σ.1 x ≠ o x ∧ σ.1 x = b := by
    simp only [f, Finset.mem_image, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, hy, h⟩
      cases h
      exact ⟨hy, rfl⟩
    · rintro ⟨hx, rfl⟩
      exact ⟨x, hx, rfl⟩
  refine Function.Injective.countable (f := f) fun σ τ h => Subtype.ext (funext fun x => ?_)
  by_cases hσ : σ.1 x = o x
  · by_contra hτ
    exact ((hf σ x _).1 (h ▸ (hf τ x _).2 ⟨fun e => hτ (hσ.trans e.symm), rfl⟩)).1 hσ
  · exact ((hf τ x _).1 (h ▸ (hf σ x _).2 ⟨hσ, rfl⟩)).2.symm

/-- The chain of qubits around the vacuum has a separable Hilbert space. -/
theorem countable_configuration_chain : Countable (Configuration fun _ : ℕ => (0 : Fin 2)) :=
  countable_configuration _

/-- The incomplete tensor product of infinitely many lines is a line. -/
theorem finrank_lines :
    Module.finrank ℂ (IncompleteTensorProduct fun _ : ℕ => (0 : Fin 1)) = 1 := by
  let σ : Configuration fun _ : ℕ => (0 : Fin 1) := ⟨fun _ => 0, by simp⟩
  have hσ : ∀ τ, τ = σ := fun τ => Subtype.ext (Subsingleton.elim _ _)
  refine finrank_eq_one (product σ) (orthonormal_product.ne_zero σ) fun ψ => ⟨ψ σ, ?_⟩
  ext τ
  rw [hσ τ]
  simp [product]

variable [DecidableEq V]

/-- The fibre of a product of basis vectors. -/
theorem fibre_product (σ : Configuration o) (X : Finset V) :
    fibre (product σ) X σ = EuclideanSpace.single (fun x : X => σ.1 x) 1 := by
  classical
  ext a
  rw [PiLp.single_apply]
  refine (Pi.single_apply σ (1 : ℂ) (σ.replace X a)).trans
    (if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl)
  · exact funext fun x => (Configuration.replace_apply σ X a x).symm.trans (by rw [h])
  · rw [h, Configuration.replace_self]

/-- The operators act by their matrices on the sites of the volume. -/
theorem volumeRep_apply {X : Finset V} (M : Matrix (∀ x : X, Fin (d x)) (∀ x : X, Fin (d x)) ℂ)
    (ψ : IncompleteTensorProduct o) (σ : Configuration o) :
    volumeRep o X (Matrix.toEuclideanCLM (𝕜 := ℂ) M) ψ σ =
      ∑ a, M (fun x => σ.1 x) a * ψ (σ.replace X a) :=
  rfl

/-- The operators act on a product of basis vectors by their matrix entries. -/
theorem inner_volumeRep_product {X : Finset V} (A : VolumeOp d X) (σ : Configuration o)
    (a : ∀ x : X, Fin (d x)) :
    ⟪product (σ.replace X a), volumeRep o X A (product σ)⟫_ℂ =
      A (EuclideanSpace.single (fun x : X => σ.1 x) 1) a := by
  rw [inner_product, ← fibre_product]
  exact (congrFun (congrArg (fun w => (A w).ofLp) (fibre_replace _ X σ a)) _).trans
    (congrArg _ (funext fun x => Configuration.replace_apply σ X a x))

/-- The operators do nothing outside their volume. -/
theorem inner_volumeRep_product_of_ne {X : Finset V} (A : VolumeOp d X) (σ τ : Configuration o)
    {x : V} (hx : x ∉ X) (h : τ.1 x ≠ σ.1 x) : ⟪product τ, volumeRep o X A (product σ)⟫_ℂ = 0 := by
  classical
  have h0 : fibre (product σ) X τ = 0 := by
    ext a
    refine (Pi.single_apply σ (1 : ℂ) (τ.replace X a)).trans (if_neg fun e => h ?_)
    rw [← e]
    simp [Configuration.replace, hx]
  rw [inner_product]
  refine (congrArg (fun w => A w fun x => τ.1 x) h0).trans ?_
  rw [map_zero]
  rfl

/-! ### The quasi-local algebra -/

/-- The operator `A ⊗ 1` of a larger volume acts on each fibre. -/
theorem includeOp_apply {X Λ : Finset V} (h : X ⊆ Λ) (A : VolumeOp d X)
    (v : EuclideanSpace ℂ (∀ x : Λ, Fin (d x))) (u : ∀ x : Λ, Fin (d x)) :
    includeOp h A v u = A (WithLp.toLp 2 fun a => v fun x =>
      if hx : x.1 ∈ X then a ⟨x, hx⟩ else u x) fun x => u ⟨x, h x.2⟩ := by
  obtain ⟨M, rfl⟩ := EquivLike.surjective (Matrix.toEuclideanCLM (𝕜 := ℂ)) A
  rw [includeOp, StarAlgEquiv.symm_apply_apply, Quantum.localOpOn, Matrix.ofLp_toEuclideanCLM,
    Matrix.ofLp_toEuclideanCLM]
  refine (Fintype.sum_of_injective (fun (a : ∀ x : X, Fin (d x)) (x : Λ) =>
    if hx : x.1 ∈ X then a ⟨x, hx⟩ else u x) (fun a b hab => funext fun x => ?_) _ _
      (fun w hw => ?_) fun a => ?_).symm
  · simpa using congrFun hab ⟨x, h x.2⟩
  · refine mul_eq_zero_of_left (if_neg fun hu => hw ⟨fun x => w ⟨x, h x.2⟩, funext fun x => ?_⟩) _
    by_cases hx : x.1 ∈ X
    · simp [hx]
    · simpa [hx] using hu x (by simpa using hx)
  · refine congrArg (· * v _) (.trans ?_ (if_pos fun i hi => ?_).symm)
    · refine congrArg (M _) (funext fun x => ?_)
      simp
    · have hi' : i.1 ∉ X := by simpa using hi
      simp [hi']

/-- An operator acts in the same way when it is read in a larger volume. -/
theorem volumeRep_includeOp {X Λ : Finset V} (h : X ⊆ Λ) (A : VolumeOp d X) :
    volumeRep o Λ (includeOp h A) = volumeRep o X A := by
  ext ψ σ
  refine (includeOp_apply h A _ _).trans (congrFun (congrArg (fun w => (A w).ofLp) ?_) _)
  ext a
  refine congrArg ψ (Subtype.ext (funext fun x => ?_))
  by_cases hx : x ∈ X
  · simp [Configuration.replace, hx, h hx]
  · simp [Configuration.replace, hx]

/-- A matrix unit takes the product of basis vectors that it meets to another one. -/
theorem volumeRep_single {X : Finset V} (a : ∀ x : X, Fin (d x)) (σ : Configuration o) :
    volumeRep o X (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.single a (fun x => σ.1 x) 1))
      (product σ) = product (σ.replace X a) := by
  classical
  ext τ
  have h : (τ = σ.replace X a) ↔ a = (fun x : X => τ.1 x) ∧ τ.replace X (fun x => σ.1 x) = σ := by
    refine ⟨?_, fun ⟨h, h'⟩ => ?_⟩
    · rintro rfl
      exact ⟨funext fun x => (Configuration.replace_apply σ X a x).symm,
        (Configuration.replace_replace σ X a _).trans (Configuration.replace_self σ X)⟩
    · rw [← h', Configuration.replace_replace, h, Configuration.replace_self]
  rw [volumeRep_apply, Finset.sum_eq_single fun x : X => σ.1 x]
  · rw [product, product, lp.single_apply, lp.single_apply, Pi.single_apply, Pi.single_apply,
      Matrix.single_apply]
    simp only [and_true, ite_mul, one_mul, zero_mul, ← ite_and, h]
  · intro b _ hb
    rw [Matrix.single_apply, if_neg fun h => hb h.2.symm, zero_mul]
  · simp

/-- The representation of each volume is faithful. -/
theorem volumeRep_injective (o : ∀ x, Fin (d x)) (X : Finset V) :
    Function.Injective (volumeRep o X) := by
  intro A B h
  refine ContinuousLinearMap.coe_injective ((EuclideanSpace.basisFun _ ℂ).toBasis.ext fun b => ?_)
  ext a
  let σ : Configuration o := Configuration.replace ⟨o, by simp⟩ X b
  have hb : (fun x : X => σ.1 x) = b := funext fun x => Configuration.replace_apply _ X b x
  have hA := inner_volumeRep_product A σ a
  rw [h, inner_volumeRep_product B σ a, hb] at hA
  simpa using hA.symm

/-- The operators of all volumes generate a quasi-local algebra. -/
theorem exists_isQuasiLocalAlgebra (o : ∀ x, Fin (d x)) :
    ∃ (S : StarSubalgebra ℂ (IncompleteTensorProduct o →L[ℂ] IncompleteTensorProduct o))
      (_ : IsClosed (S : Set (IncompleteTensorProduct o →L[ℂ] IncompleteTensorProduct o)))
      (ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] S),
      (∀ X A, (ι X A : IncompleteTensorProduct o →L[ℂ] IncompleteTensorProduct o) =
        volumeRep o X A) ∧ IsQuasiLocalAlgebra d ι := by
  have hm : Monotone fun X => (volumeRep o X).range := by
    rintro X Λ h _ ⟨A, rfl⟩
    exact ⟨includeOp h A, volumeRep_includeOp h A⟩
  have hc := StarSubalgebra.isClosed_topologicalClosure (⨆ X, (volumeRep o X).range)
  refine ⟨_, hc, fun X => (volumeRep o X).codRestrict _ fun A =>
      StarSubalgebra.le_topologicalClosure _ (le_iSup (fun X => (volumeRep o X).range) X ⟨A, rfl⟩),
    fun X A => rfl, fun X A B h => volumeRep_injective o X (congrArg Subtype.val h),
    fun h A => Subtype.ext (volumeRep_includeOp h A), fun T => ?_⟩
  refine closure_subtype.2 (closure_mono ?_ T.2)
  rw [StarSubalgebra.coe_iSup_of_directed hm.directed_le]
  rintro _ ⟨_, ⟨X, rfl⟩, A, rfl⟩
  exact ⟨_, Set.mem_iUnion.2 ⟨X, A, rfl⟩, rfl⟩

/-- The product of the vectors of reference. -/
noncomputable def vacuum (o : ∀ x, Fin (d x)) : IncompleteTensorProduct o :=
  product ⟨o, by simp⟩

/-- The product of the vectors of reference is cyclic for the operators of the finite volumes. -/
theorem dense_span_vacuum :
    Dense (Submodule.span ℂ (⋃ X, Set.range fun A => volumeRep o X A (vacuum o)) :
      Set (IncompleteTensorProduct o)) := by
  refine dense_span_product.mono (Submodule.span_le.2 ?_)
  rintro _ ⟨σ, rfl⟩
  refine Submodule.subset_span (Set.mem_iUnion.2 ⟨σ.2.toFinset, _,
    (volumeRep_single (fun x => σ.1 x) _).trans (congrArg product ?_)⟩)
  ext x
  by_cases h : σ.1 x = o x <;> simp [Configuration.replace, h]

/-! ### Disjoint representations -/

/-- Two families of vectors of reference that differ at infinitely many sites give disjoint
representations: no nonzero operator intertwines them. -/
theorem eq_zero_of_intertwines {o' : ∀ x, Fin (d x)} (h : {x | o x ≠ o' x}.Infinite)
    (T : IncompleteTensorProduct o →L[ℂ] IncompleteTensorProduct o')
    (hT : ∀ X A ψ, T (volumeRep o X A ψ) = volumeRep o' X A (T ψ)) : T = 0 := by
  refine ContinuousLinearMap.ext_on dense_span_product ?_
  rintro _ ⟨σ, rfl⟩
  ext τ
  obtain ⟨x, hx, hx'⟩ := (h.sdiff (σ.2.union τ.2)).nonempty
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hx hx'
  have h1 := volumeRep_single (X := {x}) (fun y => σ.1 y) σ
  rw [Configuration.replace_self] at h1
  rw [← h1, hT, volumeRep_apply]
  refine Finset.sum_eq_zero fun a _ => mul_eq_zero_of_left ?_ _
  exact if_neg fun e => hx (hx'.1.symm.trans
    ((congrFun e.1 ⟨x, Finset.mem_singleton_self x⟩).trans hx'.2))

end Published.QuantumLattice.IncompleteTensorProductSanity
