/-
Tests for the Lie algebra of a connected reductive group given by its root datum.
-/
import Canon.QuantumGroup.ReductiveLieAlgebra
import Canon.Lemmas.QuantumGroup.ReductiveLieAlgebra
import Canon.Lemmas.QuantumGroup.ReductiveLieAlgebraExamples
import Canon.Lemmas.QuantumGroup.ReductiveLieAlgebraSerre
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Tests for the Lie algebra of a root datum

* the relations between the generators `h_μ`, `e_i`, `f_i`, and the universal property: a
  homomorphism out of the Lie algebra is the same as elements that satisfy these relations;
* the generators generate;
* for `SL₂` the Lie algebra is that of the traceless `2 × 2` matrices, with `e`, `f`, `h` the
  standard matrices; it is not abelian;
* for `GL₂` it is the Lie algebra of all `2 × 2` matrices, the `h_μ` being the diagonal ones;
* for a torus with coweights `Λ^∨` it is abelian, and equal to `k ⊗ Λ^∨`;
* for a simply connected group it is the Lie algebra `Matrix.ToLieAlgebra` that Mathlib attaches
  to the Cartan matrix by the Serre construction;
* for `Sp₄`, with roots of two lengths, it acts on the symplectic space of dimension four by the
  usual matrices.
-/

namespace QuantumGroup

namespace ReductiveLieAlgebraSanity

open ReductiveDatum ReductiveDatum.lieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

section Relations

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ) (k : Type*) [Field k] [CharZero k]

/-- The Cartan elements are additive in the coweight and commute. -/
theorem cartan_relations (μ ν : Λ →+ ℤ) :
    h G k (μ + ν) = h G k μ + h G k ν ∧ ⁅h G k μ, h G k ν⁆ = 0 :=
  ⟨h_add G k μ ν, lie_h_h G k μ ν⟩

/-- `e_i` has weight `α_i` and `f_i` has weight `-α_i` under the Cartan elements. -/
theorem weight_relations (μ : Λ →+ ℤ) (i : I) :
    ⁅h G k μ, e G k i⁆ = (μ (G.root i) : k) • e G k i ∧
      ⁅h G k μ, f G k i⁆ = -((μ (G.root i) : k) • f G k i) :=
  ⟨lie_h_e G k μ i, lie_h_f G k μ i⟩

/-- `[e_i, f_i]` is the Cartan element of the simple coroot, and `[e_i, f_j] = 0` for
`i ≠ j`. -/
theorem lie_e_f_relations (i j : I) :
    ⁅e G k i, f G k i⁆ = h G k (G.coroot i) ∧ (i ≠ j → ⁅e G k i, f G k j⁆ = 0) :=
  ⟨lie_e_f G k i, fun hij => lie_e_f_of_ne G k hij⟩

/-- `[h_(α_i^∨), e_j] = a_ij e_j`, with the Cartan integer `a_ij`; in particular
`[h_(α_i^∨), e_i] = 2 e_i`. -/
theorem lie_coroot_e (i j : I) :
    ⁅h G k (G.coroot i), e G k j⁆ = (G.cartan.cartan i j : k) • e G k j ∧
      ⁅h G k (G.coroot i), e G k i⁆ = (2 : k) • e G k i := by
  refine ⟨?_, ?_⟩
  · rw [lie_h_e, G.coroot_root]
  · rw [lie_h_e, G.coroot_root, G.cartan.cartan_diag]
    norm_num

/-- The Serre relations `(ad e_i)^(1 - a_ij) e_j = 0 = (ad f_i)^(1 - a_ij) f_j` for `i ≠ j`. -/
theorem serre_relations {i j : I} (hij : i ≠ j) :
    (LieAlgebra.ad k (G.lieAlgebra k) (e G k i) ^ (1 - G.cartan.cartan i j).toNat)
        (e G k j) = 0 ∧
      (LieAlgebra.ad k (G.lieAlgebra k) (f G k i) ^ (1 - G.cartan.cartan i j).toNat)
        (f G k j) = 0 :=
  ⟨serre_e G k hij, serre_f G k hij⟩

/-- The universal property: for an additive family `h'` and families `e'`, `f'` in a Lie
algebra `L` that satisfy the relations, there is exactly one homomorphism of Lie algebras from
the Lie algebra of `G` to `L` with `h_μ ↦ h' μ`, `e_i ↦ e' i` and `f_i ↦ f' i`. -/
theorem existsUnique_hom {L : Type*} [LieRing L] [LieAlgebra k L] (h' : (Λ →+ ℤ) →+ L)
    (e' f' : I → L) (hh : ∀ μ ν, ⁅h' μ, h' ν⁆ = 0)
    (he : ∀ μ i, ⁅h' μ, e' i⁆ = (μ (G.root i) : k) • e' i)
    (hf : ∀ μ i, ⁅h' μ, f' i⁆ = -((μ (G.root i) : k) • f' i))
    (hef : ∀ i, ⁅e' i, f' i⁆ = h' (G.coroot i))
    (hef' : ∀ i j, i ≠ j → ⁅e' i, f' j⁆ = 0)
    (hse : ∀ i j, i ≠ j →
      (LieAlgebra.ad k L (e' i) ^ (1 - G.cartan.cartan i j).toNat) (e' j) = 0)
    (hsf : ∀ i j, i ≠ j →
      (LieAlgebra.ad k L (f' i) ^ (1 - G.cartan.cartan i j).toNat) (f' j) = 0) :
    ∃! φ : G.lieAlgebra k →ₗ⁅k⁆ L,
      (∀ μ, φ (h G k μ) = h' μ) ∧ (∀ i, φ (e G k i) = e' i) ∧ ∀ i, φ (f G k i) = f' i :=
  ⟨lift G h' e' f' hh he hf hef hef' hse hsf,
    ⟨lift_h _ _ _ _ _ _ _ _ _ _, lift_e _ _ _ _ _ _ _ _ _ _, lift_f _ _ _ _ _ _ _ _ _ _⟩,
    fun _ hφ => hom_ext G k (fun μ => (hφ.1 μ).trans (lift_h _ _ _ _ _ _ _ _ _ _ μ).symm)
      (fun i => (hφ.2.1 i).trans (lift_e _ _ _ _ _ _ _ _ _ _ i).symm)
      (fun i => (hφ.2.2 i).trans (lift_f _ _ _ _ _ _ _ _ _ _ i).symm)⟩

/-- The elements `h_μ`, `e_i`, `f_i` generate the Lie algebra of `G`. -/
theorem lieSpan_generators :
    LieSubalgebra.lieSpan k (G.lieAlgebra k)
      (Set.range (h G k) ∪ Set.range (e G k) ∪ Set.range (f G k)) = ⊤ :=
  eq_top_iff.2 fun x _ => mem_of_generators G k _
    (fun μ => LieSubalgebra.subset_lieSpan (Or.inl (Or.inl ⟨μ, rfl⟩)))
    (fun i => LieSubalgebra.subset_lieSpan (Or.inl (Or.inr ⟨i, rfl⟩)))
    (fun i => LieSubalgebra.subset_lieSpan (Or.inr ⟨i, rfl⟩)) x

end Relations

section Examples

variable (k : Type*) [Field k] [CharZero k]

/-- For `SL₂` the Lie algebra of the datum is `𝔰𝔩₂`: it is mapped injectively into the `2 × 2`
matrices, onto matrices of trace zero, with `h` of the fundamental coweight, `e` and `f` going
to the standard matrices `H`, `E`, `F`, which span the traceless matrices. -/
theorem sl2_matrices :
    ∃ ρ : sl2.lieAlgebra k →ₗ⁅k⁆ Matrix (Fin 2) (Fin 2) k,
      Function.Injective ρ ∧ (∀ x, Matrix.trace (ρ x) = 0) ∧
        ρ (h sl2 k (AddMonoidHom.id ℤ)) = !![1, 0; 0, -1] ∧
        ρ (e sl2 k 0) = !![0, 1; 0, 0] ∧ ρ (f sl2 k 0) = !![0, 0; 1, 0] :=
  ⟨sl2Rep k, sl2Rep_injective k, trace_sl2Rep k, by
    rw [sl2Rep_h]
    simp, sl2Rep_e k 0, sl2Rep_f k 0⟩

/-- The Lie algebra of `SL₂` is not abelian, and its Cartan element is not zero. -/
theorem sl2_lie_e_f_ne_zero : ⁅e sl2 k 0, f sl2 k 0⁆ ≠ 0 := by
  intro h0
  have hρ := congrArg (sl2Rep k) h0
  rw [LieHom.map_lie, sl2Rep_e, sl2Rep_f, map_zero, Ring.lie_def] at hρ
  have h00 := congrFun (congrFun hρ 0) 0
  simp at h00

/-- For `GL₂` the Lie algebra of the datum is `𝔤𝔩₂`: it is mapped bijectively onto the `2 × 2`
matrices, the Cartan elements of the two coordinate coweights going to the diagonal matrix
units and `e`, `f` to the matrix units `E₁₂`, `E₂₁`. -/
theorem gl2_matrices :
    ∃ ρ : gl2.lieAlgebra k →ₗ⁅k⁆ Matrix (Fin 2) (Fin 2) k,
      Function.Bijective ρ ∧ ρ (h gl2 k (AddMonoidHom.fst ℤ ℤ)) = !![1, 0; 0, 0] ∧
        ρ (h gl2 k (AddMonoidHom.snd ℤ ℤ)) = !![0, 0; 0, 1] ∧
        ρ (e gl2 k 0) = !![0, 1; 0, 0] ∧ ρ (f gl2 k 0) = !![0, 0; 1, 0] :=
  ⟨gl2Rep k, gl2Rep_bijective k, by
    rw [gl2Rep_h]
    simp, by
    rw [gl2Rep_h]
    simp, gl2Rep_e k 0, gl2Rep_f k 0⟩

/-- The Lie algebra of a torus is abelian. -/
theorem torus_abelian (Λ : Type*) [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (x y : (torus Λ).lieAlgebra k) : ⁅x, y⁆ = 0 :=
  torus_lie Λ k x y

/-- The Lie algebra of the torus of rank one is not zero: there is a linear form on it with
value `μ 1` on `h_μ`, so `h` of the identity coweight is not zero. -/
theorem torus_int_h_ne_zero :
    (∃ φ : (torus ℤ).lieAlgebra k →ₗ[k] k, ∀ μ : ℤ →+ ℤ, φ (h (torus ℤ) k μ) = (μ 1 : k)) ∧
      h (torus ℤ) k (AddMonoidHom.id ℤ) ≠ 0 := by
  have key : ∃ φ : (torus ℤ).lieAlgebra k →ₗ[k] k,
      ∀ μ : ℤ →+ ℤ, φ (h (torus ℤ) k μ) = (μ 1 : k) :=
    ⟨(lift (torus ℤ) (L := k) ((Int.castAddHom k).comp (AddMonoidHom.eval (1 : ℤ)))
      Fin.elim0 Fin.elim0 (fun μ ν => by rw [Ring.lie_def, mul_comm, sub_self])
      (fun _ i => i.elim0) (fun _ i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
      (fun i => i.elim0) (fun i => i.elim0) : (torus ℤ).lieAlgebra k →ₗ⁅k⁆ k),
      fun μ => lift_h _ _ _ _ _ _ _ _ _ _ μ⟩
  refine ⟨key, fun h0 => ?_⟩
  obtain ⟨φ, hφ⟩ := key
  have h1 := hφ (AddMonoidHom.id ℤ)
  rw [h0, map_zero] at h1
  simp at h1

/-- Each weight `x` of a torus is a linear form on its Lie algebra, with value `⟨x, μ⟩` on
`h_μ`. -/
theorem exists_torus_form (Λ : Type*) [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (x : Λ) : ∃ φ : (torus Λ).lieAlgebra k →ₗ[k] k, ∀ μ, φ (h (torus Λ) k μ) = (μ x : k) :=
  ⟨(lift (torus Λ) (L := k) ((Int.castAddHom k).comp (AddMonoidHom.eval x))
    Fin.elim0 Fin.elim0 (fun μ ν => by rw [Ring.lie_def, mul_comm, sub_self])
    (fun _ i => i.elim0) (fun _ i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    (fun i => i.elim0) (fun i => i.elim0) : (torus Λ).lieAlgebra k →ₗ⁅k⁆ k),
    fun μ => lift_h _ _ _ _ _ _ _ _ _ _ μ⟩

open TensorProduct in
/-- The Lie algebra of a torus is `k ⊗ Λ^∨`, the element `h_μ` being the coweight `μ`. -/
theorem torus_equiv (Λ : Type*) [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] :
    ∃ φ : k ⊗[ℤ] (Λ →+ ℤ) ≃ₗ[k] (torus Λ).lieAlgebra k,
      ∀ (c : k) (μ : Λ →+ ℤ), φ (c ⊗ₜ μ) = c • h (torus Λ) k μ := by
  let F := (hHom (torus Λ) k).toIntLinearMap.liftBaseChange k
  have hF (c : k) (μ : Λ →+ ℤ) : F (c ⊗ₜ μ) = c • h (torus Λ) k μ :=
    LinearMap.liftBaseChange_tmul ..
  refine ⟨LinearEquiv.ofBijective F ⟨(injective_iff_map_eq_zero F).2 fun x hx => ?_,
    LinearMap.range_eq_top.1 ?_⟩, hF⟩
  · let b := Module.Free.chooseBasis ℤ Λ
    classical
    let B := (b.dualBasis.map (addMonoidHomLequivInt ℤ).symm).baseChange k
    refine B.ext_elem fun i => ?_
    obtain ⟨φ, hφ⟩ := exists_torus_form k Λ (b i)
    have h : φ ∘ₗ F = B.coord i := B.ext fun j => by
      have hj : ((addMonoidHomLequivInt ℤ).symm (b.dualBasis j)) (b i) = if i = j then 1 else 0 :=
        b.dualBasis_apply_self j i
      rw [B.coord_apply, B.repr_self, Finsupp.single_apply, LinearMap.comp_apply,
        Module.Basis.baseChange_apply, hF, one_smul, hφ, Module.Basis.map_apply, hj]
      simp [eq_comm]
    rw [← B.coord_apply, ← h, LinearMap.comp_apply, hx, map_zero, map_zero, Finsupp.zero_apply]
  · exact eq_top_of_lie_mem _ _ _ (fun μ => ⟨1 ⊗ₜ μ, (hF 1 μ).trans (one_smul _ _)⟩)
      (fun i => i.elim0) (fun i => i.elim0)
      (fun μ x _ => torus_lie Λ k (h (torus Λ) k μ) x ▸ zero_mem _) (fun i => i.elim0)
      (fun i => i.elim0)

/-- For the simply connected group of a Cartan datum of finite type, the Lie algebra of the
datum is the Lie algebra `Matrix.ToLieAlgebra` that Mathlib attaches to the Cartan matrix by
the Serre construction: an isomorphism of Lie algebras sends the Cartan element of the simple
coroot `α_i^∨` to the generator `H_i`, and `e_i`, `f_i` to the generators `E_i`, `F_i`. -/
theorem simplyConnected_equiv_serre {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
    (hC : C.IsFiniteType) (hN : C.IsNormalized) :
    ∃ φ : (simplyConnected C hC hN).lieAlgebra k ≃ₗ⁅k⁆ Matrix.ToLieAlgebra k C.cartan,
      (∀ i, φ (h (simplyConnected C hC hN) k ((simplyConnected C hC hN).coroot i)) =
        LieSubmodule.Quotient.mk (N := CartanMatrix.Relations.toIdeal k C.cartan)
          (FreeLieAlgebra.of k (CartanMatrix.Generators.H i))) ∧
      (∀ i, φ (e (simplyConnected C hC hN) k i) =
        LieSubmodule.Quotient.mk (N := CartanMatrix.Relations.toIdeal k C.cartan)
          (FreeLieAlgebra.of k (CartanMatrix.Generators.E i))) ∧
      ∀ i, φ (f (simplyConnected C hC hN) k i) =
        LieSubmodule.Quotient.mk (N := CartanMatrix.Relations.toIdeal k C.cartan)
          (FreeLieAlgebra.of k (CartanMatrix.Generators.F i)) :=
  ⟨serreEquiv k C hC hN,
    fun i => (toSerre_h k C hC hN _).trans (serreCartan_coroot k C hC hN i),
    fun i => toSerre_e k C hC hN i, fun i => toSerre_f k C hC hN i⟩

end Examples

section Symplectic

open Matrix

/-- The weights of the symplectic space of dimension four, in the coordinates on the fundamental
weights of `Sp₄`. -/
def sp4Weight : Fin 4 → Fin 2 → ℤ :=
  ![![1, 0], ![-1, 1], ![1, -1], ![-1, 0]]

/-- The entries of the root vectors of the two simple roots in the symplectic Lie algebra. -/
def sp4E : Fin 2 → Fin 4 → Fin 4 → ℤ :=
  ![![![0, 1, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, -1], ![0, 0, 0, 0]],
    ![![0, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]]

/-- A coweight of `Sp₄` as a diagonal matrix on the symplectic space. -/
def sp4H : ((Fin 2 → ℤ) →+ ℤ) →+ Matrix (Fin 4) (Fin 4) ℤ where
  toFun μ := diagonal fun a => μ (sp4Weight a)
  map_zero' := by simp
  map_add' μ ν := by simp

theorem lie_sp4H {M : Fin 4 → Fin 4 → ℤ} {α : Fin 2 → ℤ}
    (h : ∀ a b, M a b = 0 ∨ sp4Weight a = α + sp4Weight b) (μ : (Fin 2 → ℤ) →+ ℤ) :
    ⁅sp4H μ, of M⁆ = μ α • of M := by
  ext a b
  change (diagonal (fun a => μ (sp4Weight a)) * of M -
    of M * diagonal fun a => μ (sp4Weight a)) a b = _
  rw [Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, of_apply]
  rcases h a b with h | h
  · simp [h]
  · rw [h, map_add, smul_eq_mul]
    ring

variable (k : Type*) [Field k]

/-- An integral matrix as a matrix over the field. -/
def overField : Matrix (Fin 4) (Fin 4) ℤ →+* Matrix (Fin 4) (Fin 4) k :=
  (Int.castRingHom k).mapMatrix

variable {k}

theorem lie_overField (A B : Matrix (Fin 4) (Fin 4) ℤ) :
    ⁅overField k A, overField k B⁆ = overField k ⁅A, B⁆ := by
  simp [Ring.lie_def]

theorem ad_overField (A B : Matrix (Fin 4) (Fin 4) ℤ) (n : ℕ) :
    (LieAlgebra.ad k (Matrix (Fin 4) (Fin 4) k) (overField k A) ^ n) (overField k B) =
      overField k ((fun X => ⁅A, X⁆)^[n] B) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, LieAlgebra.ad_apply, lie_overField,
      Function.iterate_succ_apply']

variable (k) [CharZero k]

/-- The Lie algebra of `Sp₄`, the simply connected group of type `B₂`, acts on the symplectic
space of dimension four: `h_μ` is diagonal with entries the values of `μ` on the four weights,
and the Chevalley generators are the usual matrices of the symplectic Lie algebra. -/
theorem sp4_matrices (hC : CartanDatum.typeB2.IsFiniteType)
    (hN : CartanDatum.typeB2.IsNormalized) :
    ∃ ρ : (simplyConnected CartanDatum.typeB2 hC hN).lieAlgebra k →ₗ⁅k⁆ Matrix (Fin 4) (Fin 4) k,
      (∀ μ, ρ (h _ k μ) =
        diagonal ![(μ ![1, 0] : k), (μ ![-1, 1] : k), (μ ![1, -1] : k), (μ ![-1, 0] : k)]) ∧
      ρ (e _ k 0) = !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, -1; 0, 0, 0, 0] ∧
      ρ (e _ k 1) = !![0, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0; 0, 0, 0, 0] ∧
      ρ (f _ k 0) = !![0, 0, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, -1, 0] ∧
      ρ (f _ k 1) = !![0, 0, 0, 0; 0, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 0] := by
  set G := simplyConnected CartanDatum.typeB2 hC hN
  have hsm (n : ℤ) (M : Matrix (Fin 4) (Fin 4) ℤ) :
      overField k (n • M) = (n : k) • overField k M := by
    rw [map_zsmul, Int.cast_smul_eq_zsmul]
  have hE (i : Fin 2) : ∀ a b, sp4E i a b = 0 ∨ sp4Weight a = G.root i + sp4Weight b := by
    change ∀ a b, _ ∨ _ = (fun r => CartanDatum.typeB2.cartan r i) + _
    revert i
    decide
  have hef (i : Fin 2) : ⁅of (sp4E i), (of (sp4E i))ᵀ⁆ = sp4H (Pi.evalAddMonoidHom _ i) := by
    revert i
    decide
  have hse : ∀ i j, i ≠ j → (fun X => ⁅of (sp4E i), X⁆)^[(1 - CartanDatum.typeB2.cartan i j).toNat]
      (of (sp4E j)) = 0 := by
    decide
  have hsf : ∀ i j, i ≠ j → (fun X => ⁅(of (sp4E i))ᵀ, X⁆)^[(1 - CartanDatum.typeB2.cartan i j).toNat]
      (of (sp4E j))ᵀ = 0 := by
    decide
  obtain ⟨ρ, ⟨hh, he, hf⟩, -⟩ := existsUnique_hom G k ((overField k : _ →+ _).comp sp4H)
    (fun i => overField k (of (sp4E i)))
    (fun i => overField k (of (sp4E i))ᵀ)
    (fun μ ν => (lie_overField _ _).trans ((congrArg _ ((Ring.lie_def _ _).trans
      (sub_eq_zero.2 (by simp [sp4H, mul_comm])))).trans (map_zero _)))
    (fun μ i => (lie_overField _ _).trans (by rw [lie_sp4H (hE i), hsm]))
    (fun μ i => (lie_overField _ _).trans ((congrArg _ (lie_sp4H (M := fun a b => sp4E i b a)
      (α := -G.root i) (fun a b => (hE i b a).imp_right fun h => by
        rw [h, neg_add_cancel_left]) μ)).trans (by
        rw [hsm, map_neg, Int.cast_neg, neg_smul]; rfl)))
    (fun i => (lie_overField _ _).trans (congrArg _ (hef i)))
    (fun i j hij => (lie_overField _ _).trans ((congrArg _ (by revert i j; decide)).trans
      (map_zero _)))
    (fun i j hij => (ad_overField _ _ _).trans ((congrArg _ (hse i j hij)).trans (map_zero _)))
    (fun i j hij => (ad_overField _ _ _).trans ((congrArg _ (hsf i j hij)).trans (map_zero _)))
  refine ⟨ρ, fun μ => (hh μ).trans ?_, (he 0).trans ?_, (he 1).trans ?_, (hf 0).trans ?_,
    (hf 1).trans ?_⟩ <;>
  · ext a b
    fin_cases a <;> fin_cases b <;> simp [overField, sp4H, sp4E, sp4Weight]

end Symplectic

end ReductiveLieAlgebraSanity

end QuantumGroup
