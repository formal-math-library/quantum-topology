import Canon.Lemmas.QuantumGroup.QuantumAffine.ExampleModules
import Canon.Published2.QuantumLoop.Node
import Mathlib.Algebra.Category.ModuleCat.Algebra

/-!
# Tests for the restriction to a node

* The values of the homomorphism, which determine it, and its range.
* Restriction keeps type 1 modules, and the weight at the node.
* The homomorphism is onto for one node only.
-/

namespace Published2.QuantumLoop.NodeSanity

open CategoryTheory QuantumGroup QuantumGroup.QuantumAffine

section Values

variable {I : Type*} (C : CartanDatum I) (q : ℂˣ) (i : I)

/-- `x^±_r` goes to `x^±_{i,r}`. -/
theorem nodeHom_x (s : ℤˣ) (r : ℤ) : nodeHom C q i (x _ _ s 0 r) = x C q s i r := by
  rw [nodeHom, x, lift_mk, lift_nodeValue, nodeFree_freeX]
  rfl

/-- `φ^±_r` goes to `φ^±_{i,r}`. -/
theorem nodeHom_phi (s : ℤˣ) (r : ℤ) : nodeHom C q i (phi _ _ s 0 r) = phi C q s i r := by
  rw [nodeHom, phi, lift_mk, lift_nodeValue, nodeFree_freePhi]
  rfl

/-- `h_r` goes to `h_{i,r}`. -/
theorem nodeHom_h (r : {r : ℤ // r ≠ 0}) : nodeHom C q i (h _ _ 0 r) = h C q i r := by
  rw [nodeHom, h, lift_mk, lift_nodeValue, nodeFree_freeH]
  rfl

/-- `k^{±1}` goes to `k_i^{±1}`. -/
theorem nodeHom_k (s : ℤˣ) : nodeHom C q i (k _ _ s 0) = k C q s i := by
  rw [nodeHom, k, lift_mk, lift_nodeValue, nodeFree_freeK]
  rfl

/-- `c^{±1/2}` goes to `c^{±1/2}`. -/
theorem nodeHom_cHalf (s : ℤˣ) : nodeHom C q i (cHalf _ _ s) = cHalf C q s := by
  rw [nodeHom, cHalf, lift_mk, lift_nodeValue, nodeFree_freeC]
  rfl

/-- The range is the subalgebra that the generators at the node and `c^{±1/2}` generate. -/
theorem range_nodeHom : (nodeHom C q i).range = Algebra.adjoin ℂ
    ({a | ∃ s r, a = x C q s i r} ∪ {a | ∃ r, a = h C q i r} ∪ {a | ∃ s, a = k C q s i} ∪
      {a | ∃ s, a = cHalf C q s}) := by
  have h : (nodeHom C q i).range = (FreeAlgebra.lift ℂ (nodeValue C q i)).range := by
    ext a
    constructor
    · rintro ⟨b, rfl⟩
      obtain ⟨u, rfl⟩ := mk_surjective b
      exact ⟨u, (lift_mk _ _ u).symm⟩
    · rintro ⟨u, rfl⟩
      exact ⟨mk _ _ u, lift_mk _ _ u⟩
  rw [h, ← Algebra.adjoin_range_eq_range_freeAlgebra_lift]
  congr 1
  ext a
  constructor
  · rintro ⟨⟨s, _, r⟩ | ⟨_, r⟩ | ⟨s, _⟩ | s, rfl⟩
    exacts [.inl (.inl (.inl ⟨s, r, rfl⟩)), .inl (.inl (.inr ⟨r, rfl⟩)), .inl (.inr ⟨s, rfl⟩),
      .inr ⟨s, rfl⟩]
  · rintro (((⟨s, r, rfl⟩ | ⟨r, rfl⟩) | ⟨s, rfl⟩) | ⟨s, rfl⟩)
    exacts [⟨.inl (s, 0, r), rfl⟩, ⟨.inr (.inl (0, r)), rfl⟩, ⟨.inr (.inr (.inl (s, 0))), rfl⟩,
      ⟨.inr (.inr (.inr s)), rfl⟩]

end Values

section Modules

open scoped ModuleCat

variable {I : Type*} (C : CartanDatum I) (q : ℂˣ) (i : I) {V : ModuleCat (QuantumAffine C q)}

/-- A vector of a module as one of the restriction. -/
def res (v : V) : (nodeRestriction C q i).obj V :=
  v

/-- The action on the restriction. -/
theorem smul_res (z : QuantumAffine CartanDatum.slTwo (qPow C q i)) (v : V) :
    z • res C q i v = res C q i (nodeHom C q i z • v) :=
  rfl

/-- The complex numbers act on the restriction as before. -/
theorem complex_smul_res (c : ℂ) (v : V) : c • res C q i v = res C q i (c • v) :=
  (smul_res C q i (algebraMap ℂ _ c) v).trans
    (congrArg (fun z : QuantumAffine C q => res C q i (z • v)) ((nodeHom C q i).commutes c))

/-- A vector of weight `y` has the weight `y i` in the restriction to the node `i`. -/
theorem res_mem_weightSpace {y : I → ℤ} {v : V} (hv : v ∈ weightSpace C q V y) :
    res C q i v ∈ weightSpace CartanDatum.slTwo (qPow C q i) ((nodeRestriction C q i).obj V)
      fun _ => y i := fun j => by
  rw [complex_smul_res, smul_res, Subsingleton.elim j 0, nodeHom_k, qPow_slTwo]
  exact congrArg (res C q i) (hv i)

/-- The restriction of a module of type 1 is of type 1. -/
theorem isTypeOne_nodeRestriction (hV : IsTypeOne C q V) :
    IsTypeOne CartanDatum.slTwo (qPow C q i) ((nodeRestriction C q i).obj V) := by
  refine ⟨fun v => ?_, eq_top_iff.2 fun v _ => ?_⟩
  · exact (smul_res C q i _ v).trans (congrArg (res C q i)
      ((congrArg (fun z : QuantumAffine C q => z • (show V from v)) (nodeHom_cHalf C q i 1)).trans
        (hV.1 v)))
  · have hv : (show V from v) ∈ ⨆ y, weightSpace C q V y := hV.2 ▸ Submodule.mem_top
    refine Submodule.iSup_induction _
      (motive := fun v : V => res C q i v ∈ ⨆ y, weightSpace CartanDatum.slTwo (qPow C q i)
        ((nodeRestriction C q i).obj V) y) hv (fun y v hv => ?_) (zero_mem _) fun v w hv hw =>
        add_mem hv hw
    exact Submodule.mem_iSup_of_mem _ (res_mem_weightSpace C q i hv)

end Modules

section Onto

open QuantumAffineExampleModules

variable {I : Type} (C : CartanDatum I) (q : ℂˣ)

/-- With a second node `j` the homomorphism of the node `i` is not onto: the characters with
`k_j ↦ 1` and `k_j ↦ -1` agree on the generators at `i`. -/
theorem not_surjective_nodeHom {i j : I} (hij : i ≠ j) : ¬ Function.Surjective (nodeHom C q i) := by
  classical
  intro h
  have key : (signHom C q 1).comp (nodeHom C q i) =
      (signHom C q (Function.update 1 j (-1))).comp (nodeHom C q i) := by
    refine algHom_ext fun g => ?_
    simp only [AlgHom.comp_apply, nodeHom, lift_mk, FreeAlgebra.lift_ι_apply]
    rcases g with ⟨s, l, r⟩ | ⟨l, r⟩ | ⟨s, l⟩ | s
    · simp [nodeValue, (signHom_values C q _ s i r).1]
    · simp [nodeValue, QuantumAffineExampleModules.signHom, QuantumAffine.h, freeH, signGen]
    · simp [nodeValue, (signHom_values C q _ s i 0).2, hij]
    · simp [nodeValue, QuantumAffineExampleModules.signHom, cHalf, freeC, signGen]
  obtain ⟨z, hz⟩ := h (k C q 1 j)
  have e := AlgHom.congr_fun key z
  rw [AlgHom.comp_apply, AlgHom.comp_apply, hz, (signHom_values C q _ 1 j 0).2,
    (signHom_values C q _ 1 j 0).2] at e
  norm_num at e

end Onto

end Published2.QuantumLoop.NodeSanity
