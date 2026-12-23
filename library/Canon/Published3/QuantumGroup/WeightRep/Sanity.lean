/-
Tests for weight representations of a quantum group and their category.
-/
import Mathlib
import Canon.Lemmas.Links3.QuantumGroup.RootDatumExamples
import Canon.Lemmas.Links3.QuantumGroup.WeightRepLusztig
import Canon.Lemmas.Links3.QuantumGroup.WeightRepModels
import Canon.Lemmas.QuantumGroup.GlVectorRep
import Canon.Published3.QuantumGroup.WeightRep
import Canon.QuantumGroup.Hopf

/-!
# Tests for `Published3.QuantumGroup.WeightRep`

* Over a field with `q_i ^ 2 ≠ 1` the weight representations are the modules over the quantum
  group `QuantumGroup.Uq` with a decomposition into weight spaces: `existsUnique_algHom` and
  `exists_of_algHom`.  The weight modules of Lusztig's integral form, `QuantumGroup.LusztigRep`, are
  weight representations: `exists_of_lusztigRep`.
* Examples: representations of `SL₂` of every dimension (`exists_rankOne`) and the vector
  representation of `GL_N` (`exists_gl_vector`).
* Values: `E_i F_i` on a vector that `E_i` kills (`E_F_apply_of_two`), the commutator at `q = 1`
  (`lie_apply_of_one`), the operators of orthogonal roots (`E_comm_of_cartan_eq_zero`), the
  conjugation by the elements `K_μ` (`K_E_K`, `K_F_K`).
* Non-examples: `SL₂` has no nonzero weight representation of the single weight `1`
  (`subsingleton_of_weight_one`).
* Morphisms: two representations without a common weight have no nonzero morphism
  (`hom_eq_zero`); morphisms commute with the elements `K_μ` (`hom_apply_K`) and preserve the
  vectors that `F_i` kills (`F_hom_apply_eq_zero`); a family of linear maps of the weight spaces
  that commutes with the `E_i` and the `F_i` is one morphism (`existsUnique_hom`).
* Tensor products: the operators on tensors of weight vectors (`tensorE_tmul`, `tensorF_tmul`), on
  the tensor square of the vector representation of `SL₂` (`exists_tensor_square`), and their
  comparison with the coproduct of `QuantumGroup.Uq` (`tensorE_eq_comul`, `tensorF_eq_comul`).
-/

noncomputable section

namespace Published3.QuantumGroup.WeightRep

universe u

open CategoryTheory TensorProduct _root_.QuantumGroup

section General

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}
  {D : ∀ i j, h i (α j) = C.cartan i j} {k : Type u} [CommRing k] {q : kˣ}

/-- A vector of two different weights is zero. -/
theorem eq_zero_of_mem_weight (M : WeightRep D k q) {x y : X} (hxy : x ≠ y) {v : M.V}
    (hx : v ∈ M.weight x) (hy : v ∈ M.weight y) : v = 0 :=
  Submodule.disjoint_def.mp (M.iSupIndep_weight.pairwiseDisjoint hxy) v hx hy

/-- On a vector of weight `x` with `⟨h i, x⟩ = 2` that `E_i` kills, `E_i F_i` is multiplication by
`q_i + q_i⁻¹`, where `q_i = q ^ d i`. -/
theorem E_F_apply_of_two (M : WeightRep D k q) (i : I) {x : X} (hx : h i x = 2) {v : M.V}
    (hv : v ∈ M.weight x) (hE : M.E i v = 0) :
    M.E i (M.F i v) = ((q ^ C.d i : kˣ) : k) • v + (((q ^ C.d i)⁻¹ : kˣ) : k) • v := by
  have e := M.lie_self i x v hv
  rwa [hE, map_zero, sub_zero, hx, qInt_two, add_smul] at e

/-- At `q = 1` the commutator of `E_i` and `F_i` multiplies the vectors of weight `x` by the integer
`⟨h i, x⟩`, as for the Lie algebra. -/
theorem lie_apply_of_one (M : WeightRep D k 1) (i : I) {x : X} {v : M.V} (hv : v ∈ M.weight x) :
    M.E i (M.F i v) - M.F i (M.E i v) = h i x • v := by
  rw [M.lie_self i x v hv, one_pow, qInt_one_unit, Int.cast_smul_eq_zsmul]

/-- The operators `E_i` and `E_j` of two orthogonal simple roots commute. -/
theorem E_comm_of_cartan_eq_zero (M : WeightRep D k q) {i j : I} (hij : i ≠ j)
    (h0 : C.cartan i j = 0) : M.E i * M.E j = M.E j * M.E i := by
  have e := M.serre_E i j hij
  rw [CartanDatum.serreExp, h0] at e
  simpa [qSerre, Finset.sum_range_succ, add_neg_eq_zero] using e

/-- The relation `K_μ E_i K_μ⁻¹ = q ^ ⟨μ, α i⟩ E_i`. -/
theorem K_E_K (M : WeightRep D k q) (μ : X →+ ℤ) (i : I) :
    M.K μ * M.E i * M.K (-μ) = ((q ^ μ (α i) : kˣ) : k) • M.E i := by
  rw [K_mul_E, smul_mul_assoc, mul_assoc, K_mul_K, add_neg_cancel, K_zero, mul_one]

/-- The relation `K_μ F_i K_μ⁻¹ = q ^ (-⟨μ, α i⟩) F_i`. -/
theorem K_F_K (M : WeightRep D k q) (μ : X →+ ℤ) (i : I) :
    M.K μ * M.F i * M.K (-μ) = ((q ^ (-μ (α i)) : kˣ) : k) • M.F i := by
  rw [K_mul_F, smul_mul_assoc, mul_assoc, K_mul_K, add_neg_cancel, K_zero, mul_one]

variable {M N : WeightRep D k q}

/-- Two weight representations without a common weight have no nonzero morphism. -/
theorem hom_eq_zero (hMN : ∀ x, M.weight x = ⊥ ∨ N.weight x = ⊥) (f : category.Hom M N) :
    f.1 = 0 :=
  M.linearMap_ext fun x v hv => by
    rcases hMN x with hx | hx
    · rw [hx, Submodule.mem_bot] at hv
      rw [hv, map_zero, map_zero]
    · have hf := f.2.2.2 x v hv
      rw [hx, Submodule.mem_bot] at hf
      exact hf

/-- A morphism sends a vector that `F_i` kills to a vector that `F_i` kills. -/
theorem F_hom_apply_eq_zero (f : category.Hom M N) (i : I) {v : M.V} (hv : M.F i v = 0) :
    N.F i (f.1 v) = 0 := by
  have e := LinearMap.congr_fun (f.2.2.1 i) v
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hv, map_zero] at e
  exact e.symm

/-- A morphism of weight representations commutes with the elements `K_μ`. -/
theorem hom_apply_K (f : category.Hom M N) (μ : X →+ ℤ) (v : M.V) :
    f.1 (M.K μ v) = N.K μ (f.1 v) :=
  LinearMap.congr_fun (f := f.1 ∘ₗ M.K μ) (g := N.K μ ∘ₗ f.1)
    (M.linearMap_ext fun x v hv => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, M.K_apply μ hv, map_smul,
        N.K_apply μ (f.2.2.2 x v hv)]) v

/-- Morphisms are composed as maps. -/
theorem category_comp_apply {P : WeightRep D k q} (f : category.Hom M N) (g : category.Hom N P)
    (v : M.V) : (category.comp f g).1 v = g.1 (f.1 v) :=
  rfl

/-- A natural transformation: linear maps `φ x` from the weight space of `M` to that of `N`, one
for each weight `x`, that commute with the `E_i` and the `F_i`, are the restrictions of exactly one
morphism. -/
theorem existsUnique_hom (φ : ∀ x, M.weight x →ₗ[k] N.weight x)
    (hE : ∀ i x (v : M.weight x),
      (φ (x + α i) ⟨M.E i v, M.E_mem i x v v.2⟩ : N.V) = N.E i (φ x v))
    (hF : ∀ i x (v : M.weight x),
      (φ (x - α i) ⟨M.F i v, M.F_mem i x v v.2⟩ : N.V) = N.F i (φ x v)) :
    ∃! f : category.Hom M N, ∀ x (v : M.weight x), f.1 v = φ x v := by
  classical
  obtain ⟨g, hg⟩ : ∃ g : M.V →ₗ[k] N.V, ∀ x (v : M.weight x), g v = φ x v := by
    let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap M.weight) M.isInternal
    refine ⟨DirectSum.toModule k X N.V (fun x => (N.weight x).subtype ∘ₗ φ x) ∘ₗ
      e.symm.toLinearMap, fun x v => ?_⟩
    have he : e.symm v = DirectSum.lof k X (fun x => M.weight x) x v := by
      rw [LinearEquiv.symm_apply_eq]
      exact (DirectSum.coeLinearMap_of M.weight x v).symm
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, he, DirectSum.toModule_lof,
      LinearMap.comp_apply, Submodule.subtype_apply]
  refine ⟨⟨g, fun i => M.linearMap_ext fun x v hv => ?_, fun i => M.linearMap_ext fun x v hv => ?_,
    fun x v hv => ?_⟩, hg, fun f hf => hom_ext (M.linearMap_ext fun x v hv => ?_)⟩
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, hg x ⟨v, hv⟩, ← hE i x ⟨v, hv⟩]
    exact hg (x + α i) ⟨M.E i v, M.E_mem i x v hv⟩
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, hg x ⟨v, hv⟩, ← hF i x ⟨v, hv⟩]
    exact hg (x - α i) ⟨M.F i v, M.F_mem i x v hv⟩
  · rw [hg x ⟨v, hv⟩]
    exact (φ x ⟨v, hv⟩).2
  · exact (hf x ⟨v, hv⟩).trans (hg x ⟨v, hv⟩).symm

/-- The operator of `E_i` on a tensor of vectors of weights `x` and `y`. -/
theorem tensorE_tmul (i : I) {y : X} (v : M.V) {w : N.V} (hw : w ∈ N.weight y) :
    tensorE M N i (v ⊗ₜ w) =
      (((q ^ C.d i) ^ h i y : kˣ) : k) • (M.E i v ⊗ₜ[k] w) + v ⊗ₜ[k] N.E i w :=
  tensorE_apply_tmul M N i v hw

/-- The operator of `F_i` on a tensor of vectors of weights `x` and `y`. -/
theorem tensorF_tmul (i : I) {x : X} {v : M.V} (hv : v ∈ M.weight x) (w : N.V) :
    tensorF M N i (v ⊗ₜ w) =
      M.F i v ⊗ₜ[k] w + (((q ^ C.d i) ^ (-h i x) : kˣ) : k) • (v ⊗ₜ[k] N.F i w) :=
  tensorF_apply_tmul M N i hv w

/-- The vector representation of `SL₂`, with the basis `e₀`, `e₁` of weights `1`, `-1`: on its
tensor square `E (e₁ ⊗ e₀) = q e₀ ⊗ e₀`, `E (e₀ ⊗ e₁) = e₀ ⊗ e₀`, `F (e₁ ⊗ e₀) = q e₁ ⊗ e₁` and
`F (e₀ ⊗ e₁) = e₁ ⊗ e₁`. -/
theorem exists_tensor_square (k : Type u) [CommRing k] (q : kˣ) :
    ∃ (M : WeightRep (rankOne_pairing 1 one_pos) k q) (e : Module.Basis (Fin 2) k M.V),
      (e 0 ∈ M.weight 1 ∧ e 1 ∈ M.weight (-1)) ∧
      (M.E () (e 0) = 0 ∧ M.E () (e 1) = e 0 ∧ M.F () (e 0) = e 1 ∧ M.F () (e 1) = 0) ∧
      (tensorE M M () (e 1 ⊗ₜ e 0) = (q : k) • (e 0 ⊗ₜ[k] e 0) ∧
        tensorE M M () (e 0 ⊗ₜ e 1) = e 0 ⊗ₜ[k] e 0) ∧
      tensorF M M () (e 1 ⊗ₜ e 0) = (q : k) • (e 1 ⊗ₜ[k] e 1) ∧
        tensorF M M () (e 0 ⊗ₜ e 1) = e 1 ⊗ₜ[k] e 1 := by
  obtain ⟨e, ⟨h0, h1⟩, hE0, hE1, hF0, hF1⟩ := exists_basis_vectorRep k q
  refine ⟨vectorRep k q, e, ⟨h0, h1⟩, ⟨hE0, hE1, hF0, hF1⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [tensorE_tmul () _ h0, hE1, hE0, tmul_zero, add_zero]
    simp [CartanDatum.rankOne]
  · rw [tensorE_tmul () _ h1, hE0, hE1, zero_tmul, smul_zero, zero_add]
  · rw [tensorF_tmul () h1, hF1, hF0, zero_tmul, zero_add]
    simp [CartanDatum.rankOne]
  · rw [tensorF_tmul () h0, hF0, hF1, tmul_zero, smul_zero, add_zero]

end General

section Field

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}
  {D : ∀ i j, h i (α j) = C.cartan i j} {k : Type u} [Field k] {q : kˣ}

/-- A weight representation over a field with `q_i ^ 2 ≠ 1` for all `i` is a module over the quantum
group, in exactly one way such that `E_i`, `F_i` and `K_μ` act by the operators of the same name. -/
theorem existsUnique_algHom (M : WeightRep D k q) (hq : ∀ i, (q ^ C.d i) ^ 2 ≠ 1) :
    ∃! ρ : Uq k q (coweightLattice D) →ₐ[k] Module.End k M.V,
      (∀ i, ρ (Uq.E k q (coweightLattice D) i) = M.E i) ∧
        (∀ i, ρ (Uq.F k q (coweightLattice D) i) = M.F i) ∧
          ∀ μ, ρ (Uq.K k q (coweightLattice D) μ) = M.K μ :=
  ⟨M.toUq hq, ⟨M.toUq_E hq, M.toUq_F hq, M.toUq_K hq⟩, fun _ hρ =>
    Uq.hom_ext (fun i => (hρ.1 i).trans (M.toUq_E hq i).symm)
      (fun i => (hρ.2.1 i).trans (M.toUq_F hq i).symm)
      (fun μ => (hρ.2.2 μ).trans (M.toUq_K hq μ).symm)⟩

/-- Conversely, a module over the quantum group that is the direct sum of weight spaces `W x` is a
weight representation, if `K_i` acts on `W x` by `q_i ^ ⟨h i, x⟩` and `E_i`, `F_i` map `W x` to
`W (x + α i)` and `W (x - α i)`. -/
theorem exists_of_algHom {Λ : Type*} [AddCommGroup Λ] (R : LatticeDatum C Λ)
    (hq : ∀ i, (q ^ C.d i) ^ 2 ≠ 1) {V : Type u} [AddCommGroup V] [Module k V]
    (ρ : Uq k q R →ₐ[k] Module.End k V) (W : X → Submodule k V) (hW : iSupIndep W)
    (hW' : ⨆ x, W x = ⊤)
    (hK : ∀ i x, ∀ v ∈ W x, ρ (Uq.K k q R (R.root i)) v = (((q ^ C.d i) ^ h i x : kˣ) : k) • v)
    (hE : ∀ i x, ∀ v ∈ W x, ρ (Uq.E k q R i) v ∈ W (x + α i))
    (hF : ∀ i x, ∀ v ∈ W x, ρ (Uq.F k q R i) v ∈ W (x - α i)) :
    ∃ (M : WeightRep D k q) (e : M.V ≃ₗ[k] V), (∀ i v, e (M.E i v) = ρ (Uq.E k q R i) (e v)) ∧
      (∀ i v, e (M.F i v) = ρ (Uq.F k q R i) (e v)) ∧ ∀ x v, v ∈ M.weight x ↔ e v ∈ W x :=
  ⟨ofUq R hq ρ W hW hW' hK hE hF, LinearEquiv.refl k V, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => Iff.rfl⟩

/-- A weight module `V` of Lusztig's integral form of the quantum group of a reductive group is a
weight representation, in which the divided powers of order one and the elements `K_μ` of the
integral form act by `E_i`, `F_i` and `K_μ`. -/
theorem exists_of_lusztigRep {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ]
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k]
    {q : kˣ} (V : LusztigRep G k q) :
    ∃ (M : WeightRep G.coroot_root k q) (e : M.V ≃ₗ[k] V.V),
      (∀ i v, e (M.E i v) = V.ρ (RestrictedUq.E G.latticeDatum k q i 1) (e v)) ∧
        (∀ i v, e (M.F i v) = V.ρ (RestrictedUq.F G.latticeDatum k q i 1) (e v)) ∧
          (∀ μ v, e (M.K μ v) = V.ρ (RestrictedUq.K G.latticeDatum k q μ) (e v)) ∧
            ∀ x v, v ∈ M.weight x ↔ e v ∈ V.weight x :=
  ⟨ofLusztig V, LinearEquiv.refl k V.V, fun _ _ => rfl, fun _ _ => rfl,
    fun μ => LinearMap.congr_fun (ofLusztig_K V μ), fun _ _ => Iff.rfl⟩

/-- The operator of `E_i` on a tensor product is the action of the coproduct of the generator `E_i`
of the quantum group. -/
theorem tensorE_eq_comul (M N : WeightRep D k q) (hq : ∀ i, (q ^ C.d i) ^ 2 ≠ 1) (i : I) :
    tensorE M N i = homTensorHomMap (RingHom.id k) M.V N.V M.V N.V
      (TensorProduct.map (M.toUq hq).toLinearMap (N.toUq hq).toLinearMap
        (Coalgebra.comul (Uq.E k q (coweightLattice D) i))) := by
  have e : Coalgebra.comul (R := k) (Uq.E k q (coweightLattice D) i) = _ :=
    ((Uq.uniqueHopfAlgebra k q (coweightLattice D)).default.2.2.2 i).1
  rw [e, map_add, map_tmul, map_tmul, map_add, homTensorHomMap_apply, homTensorHomMap_apply,
    AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply,
    AlgHom.toLinearMap_apply, toUq_E, toUq_K, toUq_E, map_one]
  rfl

/-- The operator of `F_i` on a tensor product is the action of the coproduct of the generator `F_i`
of the quantum group. -/
theorem tensorF_eq_comul (M N : WeightRep D k q) (hq : ∀ i, (q ^ C.d i) ^ 2 ≠ 1) (i : I) :
    tensorF M N i = homTensorHomMap (RingHom.id k) M.V N.V M.V N.V
      (TensorProduct.map (M.toUq hq).toLinearMap (N.toUq hq).toLinearMap
        (Coalgebra.comul (Uq.F k q (coweightLattice D) i))) := by
  have e : Coalgebra.comul (R := k) (Uq.F k q (coweightLattice D) i) = _ :=
    ((Uq.uniqueHopfAlgebra k q (coweightLattice D)).default.2.2.2 i).2.1
  rw [e, map_add, map_tmul, map_tmul, map_add, homTensorHomMap_apply, homTensorHomMap_apply,
    AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply,
    AlgHom.toLinearMap_apply, toUq_F, toUq_K, toUq_F, map_one]
  rfl

/-- For every `n` the quantum group of `SL₂`, with a symmetrizer `d`, has a weight representation of
dimension `n + 1` with a vector `v` of weight `n` such that `E v = 0`, `E F v = [n] v` at `q ^ d`,
`K v = q ^ n v`, and `F ^ n` does not kill `v`. -/
theorem exists_rankOne (k : Type u) [Field k] (q : kˣ) {d : ℕ} (hd : 0 < d) (n : ℕ) :
    ∃ (M : WeightRep (rankOne_pairing d hd) k q) (v : M.V), Module.finrank k M.V = n + 1 ∧
      v ∈ M.weight n ∧ M.E () v = 0 ∧ M.E () (M.F () v) = qInt (q ^ d) n • v ∧
        M.K (AddMonoidHom.id ℤ) v = ((q ^ n : kˣ) : k) • v ∧ (M.F () ^ n) v ≠ 0 := by
  obtain ⟨M, v, hM, h0, hE, hF, hne⟩ :
      ∃ (M : WeightRep (rankOne_pairing d hd) k q) (v : Fin (n + 1) → M.V),
        Module.finrank k M.V = n + 1 ∧ v 0 ∈ M.weight n ∧ M.E () (v 0) = 0 ∧
        (∀ m (hm : m + 1 < n + 1), M.F () (v ⟨m, by omega⟩) = v ⟨m + 1, hm⟩) ∧
        v (Fin.last n) ≠ 0 := by
    let W := QuantumSl2.vermaQuotient (q ^ d) n
    refine ⟨ofMatrix hd W, fun m => (Pi.single m 1 : Fin (n + 1) → k), Module.finrank_fin_fun k,
      ?_, ?_, fun m hm => ?_, fun e => ?_⟩
    · have e : W.wt (0 : Fin (n + 1)) = n := by
        change (n : ℤ) - 2 * ((0 : ℕ) : ℤ) = n
        rw [Nat.cast_zero, mul_zero, sub_zero]
      exact e ▸ single_mem_coordDegree k W.wt (0 : Fin (n + 1)) 1
    · exact (Matrix.mulVec_single_one W.E (0 : Fin (n + 1))).trans rfl
    · refine (Matrix.mulVec_single_one W.F (⟨m, by omega⟩ : Fin (n + 1))).trans ?_
      ext j
      exact (if_congr Fin.ext_iff.symm rfl rfl).trans
        (Pi.single_apply (⟨m + 1, hm⟩ : Fin (n + 1)) (1 : k) j).symm
    · exact one_ne_zero ((Pi.single_eq_same (M := fun _ => k) (Fin.last n) 1).symm.trans
        (congrFun e (Fin.last n)))
  have hpow : ∀ m (hm : m < n + 1), (M.F () ^ m) (v 0) = v ⟨m, hm⟩ := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ', Module.End.mul_apply, ih (by omega), hF m hm]
  refine ⟨M, v 0, hM, h0, hE, ?_, ?_, ?_⟩
  · have e := M.lie_self () n (v 0) h0
    rw [hE, map_zero, sub_zero] at e
    exact e
  · rw [M.K_apply _ h0, AddMonoidHom.id_apply, zpow_natCast]
  · rw [hpow n n.lt_succ_self]
    exact hne

/-- The vector representation of the quantum group of `GL_N`: a basis `e_a` of vectors of weight
`ε_a` with `E_i e_(i+1) = e_i` and `F_i e_i = e_(i+1)`. -/
theorem exists_gl_vector (N : ℕ) (hq : q ^ 2 ≠ 1) :
    ∃ (M : WeightRep (gl_pairing N) k q) (e : Module.Basis (Fin N) k M.V),
      (∀ a, e a ∈ M.weight (Pi.single a 1)) ∧ ∀ i : Fin (N - 1),
        M.E i (e ⟨i + 1, by omega⟩) = e ⟨i, by omega⟩ ∧
          M.F i (e ⟨i, by omega⟩) = e ⟨i + 1, by omega⟩ := by
  let f : Fin N → Fin N → ℤ := fun a => Pi.single a 1
  have hb : ∀ a, Pi.basisFun k (Fin N) a = Pi.single a 1 := Pi.basisFun_apply k (Fin N)
  have hroot : ∀ (i : Fin (N - 1)),
      f ⟨i, by omega⟩ = f ⟨i + 1, by omega⟩ + (glLattice N).root i := fun i => by
    rw [glLattice, LatticeDatum.root_mk]
    exact (add_sub_cancel _ _).symm
  have hE : ∀ i : Fin (N - 1), glVectorRep q N hq (Uq.E k q (glLattice N) i)
      (Pi.basisFun k (Fin N) ⟨i + 1, by omega⟩) = Pi.basisFun k (Fin N) ⟨i, by omega⟩ := fun i => by
    rw [hb, hb, GlVectorRep.vector_E, Pi.single_eq_same]
  have hF : ∀ i : Fin (N - 1), glVectorRep q N hq (Uq.F k q (glLattice N) i)
      (Pi.basisFun k (Fin N) ⟨i, by omega⟩) = Pi.basisFun k (Fin N) ⟨i + 1, by omega⟩ := fun i => by
    rw [hb, hb, GlVectorRep.vector_F, Pi.single_eq_same]
  refine ⟨ofUq (glLattice N) (fun i => ?_) (glVectorRep q N hq) (coordDegree k f)
    (iSupIndep_coordDegree k f) (iSup_coordDegree k f) ?_ ?_ ?_, Pi.basisFun k (Fin N), ?_, ?_⟩
  · exact (pow_one q).symm ▸ hq
  · intro i x v hv
    ext b
    have e : glVectorRep q N hq (Uq.K k q (glLattice N) ((glLattice N).root i)) v b =
        ((q ^ (glLattice N).root i b : kˣ) : k) * v b := by
      simp [glVectorRep, Uq.lift_K, Matrix.mulVec_diagonal]
    rw [e, Pi.smul_apply, smul_eq_mul]
    by_cases hx : f b = x
    · have e2 : (glLattice N).root i b = (glLattice N).pairing i x := by
        rw [← hx]
        simp [glLattice, f, Pi.single_apply, eq_comm]
      rw [e2]
      exact congrArg (fun u : kˣ => ((u ^ (glLattice N).pairing i x : kˣ) : k) * v b)
        (pow_one q).symm
    · rw [hv b hx, mul_zero, mul_zero]
  · intro i x v hv
    rw [GlVectorRep.vector_E]
    by_cases hx : f ⟨i + 1, by omega⟩ = x
    · rw [← hx, ← hroot]
      exact single_mem_coordDegree k f _ _
    · rw [hv _ hx, Pi.single_zero]
      exact zero_mem _
  · intro i x v hv
    rw [GlVectorRep.vector_F]
    by_cases hx : f ⟨i, by omega⟩ = x
    · rw [← hx, hroot, add_sub_cancel_right]
      exact single_mem_coordDegree k f _ _
    · rw [hv _ hx, Pi.single_zero]
      exact zero_mem _
  · intro a
    have ha := single_mem_coordDegree k f a 1
    rw [← hb a] at ha
    exact ha
  · exact fun i => ⟨hE i, hF i⟩

/-- The quantum group of `SL₂` has no nonzero weight representation in which every vector has the
weight `1`. -/
theorem subsingleton_of_weight_one {d : ℕ} {hd : 0 < d} (M : WeightRep (rankOne_pairing d hd) k q)
    (hM : M.weight 1 = ⊤) : Subsingleton M.V := by
  have h1 : ∀ v : M.V, v ∈ M.weight 1 := fun v => hM ▸ Submodule.mem_top
  have h0 : ∀ v : M.V, v = 0 := fun v => by
    have e := M.lie_self () 1 v (h1 v)
    rw [M.eq_zero_of_mem_weight (by decide) (h1 (M.F () v)) (M.F_mem () 1 v (h1 v)),
      M.eq_zero_of_mem_weight (by decide) (h1 (M.E () v)) (M.E_mem () 1 v (h1 v)), map_zero,
      map_zero, sub_zero, AddMonoidHom.id_apply, qInt_one, one_smul] at e
    exact e.symm
  exact ⟨fun v w => by rw [h0 v, h0 w]⟩

end Field

end Published3.QuantumGroup.WeightRep

end
