/-
Weight modules of the semi-restricted quantum group of `sl(2)` at a root of unity.
-/
import Canon.QuantumGroup.QuantumSlTwo.Hopf
import Canon.QuantumGroup.UnrolledSimple
import Canon.Hopf.FDRep.Pivotal
import Canon.Lemmas.QuantumGroup.UnrolledClosure
import Canon.Lemmas.QuantumGroup.PrimitiveRootBinomial
import Canon.Lemmas.QuantumGroup.SemiRestricted.Lift
import Canon.Lemmas.QuantumGroup.SemiRestricted.Degree
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Weight modules of `U_q sl(2)` with `E ^ r = F ^ r = 0`

Let `r` be a natural number and `q` a complex number whose square is a primitive `r`-th root
of unity, for example `q = exp (k π i / r)` with `k` prime to `r`; when no `q` is given it is
`exp (π i / r)`. The semi-restricted quantum group is the quotient of the Hopf algebra
`U_q sl(2)` by `E ^ r` and `F ^ r`; its weight modules are its finite-dimensional modules on
which `K` acts diagonalisably. They are taken as the representations of
`QuantumGroup.QuantumSlTwo q` with these two properties, and form a `ℂ`-linear pivotal monoidal
category. At `q = exp (π i / r)` it is graded by `ℂ / 2ℤ` through the action of the central
element `K ^ r`.

## Main definitions

* `QuantumGroup.SemiRestricted.isWeightRep r`: the property of being such a module.
* `QuantumGroup.SemiRestricted.WeightRep r q`: the category of these modules.
* `QuantumGroup.SemiRestricted.WeightRep.instPivotalCategory`: the pivotal structure of the
  element `K ^ (1 - r)`.
* `QuantumGroup.SemiRestricted.WeightRep.hasDegree r g`: the modules of degree `g` in `ℂ / 2ℤ`.
* `QuantumGroup.SemiRestricted.WeightRep.typical r α`: the module `V_α`.
-/

open CategoryTheory MonoidalCategory TensorProduct HopfAlgebra

namespace QuantumGroup

namespace SemiRestricted

open UnrolledSl2 (rootQ)

/-- The weight modules of the semi-restricted quantum group of `sl(2)` at a parameter `q`, as
a property of finite-dimensional representations `ρ` of the algebra `QuantumSlTwo q` with
generators `E`, `F`, `K`, `K⁻¹`: the space is the sum of the eigenspaces of `ρ K`, and
`ρ E ^ r = 0` and `ρ F ^ r = 0`. These are the finite-dimensional modules over the quotient of
`U_q sl(2)` by `E ^ r = F ^ r = 0` on which `K` acts diagonalisably. The parameter of the source is
`exp (k π i / r)` with `k` odd and prime to `r`; `q` is read off from the representation.

See more: gpt-modified-6j-symbols p.20
Convention: defined for every unit `q` and natural `r` (source: `r` odd and `q = exp (k π i / r)`, `k` odd prime to `r`): for `r = 0` only the zero module, for `r = 1` `E` and `F` act by zero; a module over the quotient algebra is one over `U_q sl(2)` on which `E ^ r` and `F ^ r` act by zero. -/
def isWeightRep (r : ℕ) {q : ℂˣ} : ObjectProperty (Hopf.FDRep ℂ (QuantumSlTwo q)) := fun M =>
  (⨆ μ : ℂ, Module.End.eigenspace (M.ρ (QuantumSlTwo.K _)) μ = ⊤) ∧
    M.ρ (QuantumSlTwo.E _) ^ r = 0 ∧ M.ρ (QuantumSlTwo.F _) ^ r = 0

section Closure

open Hopf Module Module.End

variable {r : ℕ} {q : ℂˣ}

/-- For `r ≠ 0` the square of `exp (π i / r)` is a primitive `r`-th root of unity. -/
instance fact_isPrimitiveRoot_rootQ_sq (r : ℕ) [NeZero r] :
    Fact (IsPrimitiveRoot ((rootQ r : ℂ) ^ 2) r) where
  out := by
    have h : (rootQ r : ℂ) ^ 2 = Complex.exp (2 * Real.pi * Complex.I / r) := by
      change Complex.exp (Real.pi * Complex.I * 1 / r) ^ 2 = _
      rw [← Complex.exp_nat_mul]
      push_cast
      ring_nf
    rw [h]
    exact Complex.isPrimitiveRoot_exp r (NeZero.ne r)

/-- The trivial module is a weight module, for `r ≠ 0`. -/
theorem isWeightRep_trivial (r : ℕ) [NeZero r] (q : ℂˣ := rootQ r) :
    isWeightRep r (FDRep.trivial ℂ (QuantumSlTwo q)) := by
  have hK : trivialRep ℂ (QuantumSlTwo q) (QuantumSlTwo.K _) = 1 := by
    ext; simp
  have hE : trivialRep ℂ (QuantumSlTwo q) (QuantumSlTwo.E _) = 0 := by
    ext; simp
  have hF : trivialRep ℂ (QuantumSlTwo q) (QuantumSlTwo.F _) = 0 := by
    ext; simp
  refine ⟨top_unique fun v _ => Submodule.mem_iSup_of_mem 1 (mem_eigenspace_iff.2 ?_), ?_, ?_⟩
  · rw [hK, one_smul, Module.End.one_apply]
  · rw [hE, zero_pow (NeZero.ne r)]
  · rw [hF, zero_pow (NeZero.ne r)]

/-- The tensor product of two weight modules is a weight module. -/
theorem isWeightRep_tensor [hq : Fact (IsPrimitiveRoot ((q : ℂ) ^ 2) r)]
    {M N : Hopf.FDRep ℂ (QuantumSlTwo q)}
    (hM : isWeightRep r M) (hN : isWeightRep r N) : isWeightRep r (FDRep.tensor M N) := by
  obtain ⟨ι, _, b, s, hb⟩ := exists_basis_of_iSup_eigenspace _ hM.1
  obtain ⟨κ, _, c, t, hc⟩ := exists_basis_of_iSup_eigenspace _ hN.1
  have hE : tensorRep M.ρ N.ρ (QuantumSlTwo.E _) =
      TensorProduct.map LinearMap.id (N.ρ (QuantumSlTwo.E _)) +
        TensorProduct.map (M.ρ (QuantumSlTwo.E _)) (N.ρ (QuantumSlTwo.K _)) := by
    ext x y
    simp [tensorRep_apply, Module.endTensorEndAlgHom_apply]
  have hF : tensorRep M.ρ N.ρ (QuantumSlTwo.F _) =
      TensorProduct.map (M.ρ (QuantumSlTwo.Kinv _)) (N.ρ (QuantumSlTwo.F _)) +
        TensorProduct.map (M.ρ (QuantumSlTwo.F _)) LinearMap.id := by
    ext x y
    simp [tensorRep_apply, Module.endTensorEndAlgHom_apply]
  have hK : tensorRep M.ρ N.ρ (QuantumSlTwo.K _) =
      TensorProduct.map (M.ρ (QuantumSlTwo.K _)) (N.ρ (QuantumSlTwo.K _)) := by
    ext x y
    simp [tensorRep_apply, Module.endTensorEndAlgHom_apply]
  refine ⟨iSup_eigenspace_eq_top_of_basis _ (b.tensorProduct c) (fun p => s p.1 * t p.2)
    fun p => ?_, ?_, ?_⟩
  · change tensorRep M.ρ N.ρ (QuantumSlTwo.K _) _ = _
    rw [hK]
    exact map_tensorProduct_basis _ _ b c s t hb hc p
  · change tensorRep M.ρ N.ρ (QuantumSlTwo.E _) ^ r = 0
    rw [hE]
    refine add_pow_eq_zero_of_isPrimitiveRoot hq.out ?_ ?_ ?_
    · have h1 : N.ρ (QuantumSlTwo.K _) * N.ρ (QuantumSlTwo.E _) = ((q : ℂ) ^ 2) •
          (N.ρ (QuantumSlTwo.E _) * N.ρ (QuantumSlTwo.K _)) := by
        rw [← map_mul, QuantumSlTwo.K_mul_E, map_smul, map_mul]
      rw [← TensorProduct.map_mul, ← TensorProduct.map_mul, h1, TensorProduct.map_smul_right]
      congr 2
    · rw [TensorProduct.map_pow, hN.2.1, TensorProduct.map_zero_right]
    · rw [TensorProduct.map_pow, hM.2.1, TensorProduct.map_zero_left]
  · change tensorRep M.ρ N.ρ (QuantumSlTwo.F _) ^ r = 0
    rw [hF, add_comm]
    refine add_pow_eq_zero_of_isPrimitiveRoot hq.out ?_ ?_ ?_
    · have h0 : QuantumSlTwo.Kinv q * QuantumSlTwo.F _ = ((q : ℂ) ^ 2) •
          (QuantumSlTwo.F _ * QuantumSlTwo.Kinv _) := by
        have h := congrArg (fun x => QuantumSlTwo.Kinv q * x * QuantumSlTwo.Kinv _)
          (QuantumSlTwo.K_mul_F q)
        simp only [← mul_assoc, QuantumSlTwo.Kinv_mul_K, one_mul, mul_smul_comm,
          smul_mul_assoc] at h
        rw [mul_assoc (QuantumSlTwo.Kinv _ * QuantumSlTwo.F _), QuantumSlTwo.K_mul_Kinv,
          mul_one] at h
        rw [h, smul_smul, mul_comm, QuantumSlTwo.zpow_neg_two_mul_sq, one_smul]
      have h1 : M.ρ (QuantumSlTwo.Kinv _) * M.ρ (QuantumSlTwo.F _) = ((q : ℂ) ^ 2) •
          (M.ρ (QuantumSlTwo.F _) * M.ρ (QuantumSlTwo.Kinv _)) := by
        rw [← map_mul, h0, map_smul, map_mul]
      rw [← TensorProduct.map_mul, ← TensorProduct.map_mul, h1, TensorProduct.map_smul_left]
      congr 2
    · rw [TensorProduct.map_pow, hM.2.2, TensorProduct.map_zero_left]
    · rw [TensorProduct.map_pow, hN.2.2, TensorProduct.map_zero_right]

/-- The dual of a weight module is a weight module. -/
theorem isWeightRep_dual {M : Hopf.FDRep ℂ (QuantumSlTwo q)} (hM : isWeightRep r M) :
    isWeightRep r (FDRep.dual M) := by
  classical
  obtain ⟨ι, _, b, s, hb⟩ := exists_basis_of_iSup_eigenspace _ hM.1
  refine ⟨iSup_eigenspace_eq_top_of_basis _ b.dualBasis (fun i => (s i)⁻¹) fun i => ?_, ?_, ?_⟩
  · change dualRep M.ρ (QuantumSlTwo.K _) (b.dualBasis i) = _
    rw [dualRep_apply]
    refine dualBasis_comp _ b (fun j => (s j)⁻¹) (fun j => ?_) i
    have h1 : M.ρ (QuantumSlTwo.Kinv _) (M.ρ (QuantumSlTwo.K _) (b j)) = b j := by
      rw [← Module.End.mul_apply, ← map_mul, QuantumSlTwo.Kinv_mul_K, map_one,
        Module.End.one_apply]
    rw [hb, map_smul] at h1
    have hs : s j ≠ 0 := fun h => b.ne_zero j (by rw [← h1, h, zero_smul])
    have hS : antipode ℂ (QuantumSlTwo.K q) = QuantumSlTwo.Kinv _ :=
      congrArg MulOpposite.unop (QuantumSlTwo.antipodeAlgHom_K _)
    rw [hS]
    conv_rhs => rw [← h1, smul_smul, inv_mul_cancel₀ hs, one_smul]
  · have hq : QuantumSlTwo.Kinv q * QuantumSlTwo.E _ = ((q⁻¹ : ℂˣ) : ℂ) ^ 2 •
        (QuantumSlTwo.E _ * QuantumSlTwo.Kinv _) := by
      rw [QuantumSlTwo.E_mul_Kinv_eq, smul_smul, ← mul_pow, Units.inv_mul, one_pow, one_smul]
    have hS : antipode ℂ (QuantumSlTwo.E q ^ r) =
        (-(QuantumSlTwo.E _ * QuantumSlTwo.Kinv _)) ^ r := by
      change (QuantumSlTwo.antipodeAlgHom _ (QuantumSlTwo.E _ ^ r)).unop = _
      rw [map_pow, QuantumSlTwo.antipodeAlgHom_E, ← MulOpposite.op_pow, MulOpposite.unop_op]
    change dualRep M.ρ (QuantumSlTwo.E _) ^ r = 0
    rw [← map_pow]
    ext φ : 1
    rw [dualRep_apply, hS, neg_pow, mul_pow_of_qcomm _ hq, map_mul, map_smul, map_mul,
      map_pow M.ρ (QuantumSlTwo.E _), hM.2.1, zero_mul, smul_zero, mul_zero,
      LinearMap.comp_zero, LinearMap.zero_apply]
  · have hq : QuantumSlTwo.F q * QuantumSlTwo.K _ = (q : ℂ) ^ 2 •
        (QuantumSlTwo.K _ * QuantumSlTwo.F _) := by
      rw [QuantumSlTwo.K_mul_F, smul_smul, mul_comm, QuantumSlTwo.zpow_neg_two_mul_sq, one_smul]
    have hS : antipode ℂ (QuantumSlTwo.F q ^ r) =
        (-(QuantumSlTwo.K _ * QuantumSlTwo.F _)) ^ r := by
      change (QuantumSlTwo.antipodeAlgHom _ (QuantumSlTwo.F _ ^ r)).unop = _
      rw [map_pow, QuantumSlTwo.antipodeAlgHom_F, ← MulOpposite.op_pow, MulOpposite.unop_op]
    change dualRep M.ρ (QuantumSlTwo.F _) ^ r = 0
    rw [← map_pow]
    ext φ : 1
    rw [dualRep_apply, hS, neg_pow, mul_pow_of_qcomm _ hq, map_mul, map_smul, map_mul,
      map_pow M.ρ (QuantumSlTwo.F _), hM.2.2, mul_zero, smul_zero, mul_zero,
      LinearMap.comp_zero, LinearMap.zero_apply]

end Closure

/-- The weight modules contain the trivial module, for `r ≠ 0`, and the tensor product of any two
of them. -/
instance isWeightRep_isMonoidal (r : ℕ) [NeZero r] (q : ℂˣ)
    [Fact (IsPrimitiveRoot ((q : ℂ) ^ 2) r)] : (isWeightRep r (q := q)).IsMonoidal where
  prop_unit := isWeightRep_trivial r q
  prop_tensor _ _ h₁ h₂ := isWeightRep_tensor h₁ h₂

noncomputable section

/-- The category of weight modules of the semi-restricted quantum group of `sl(2)` at `q`,
by default `exp (π i / r)`: the full subcategory of `Hopf.FDRep ℂ (QuantumSlTwo q)` on the
representations with `isWeightRep r`, with the sums and multiples of morphisms and, where
`q ^ 2` is a primitive `r`-th root of unity, `r ≠ 0`, the tensor product, unit object and
structure isomorphisms that it inherits. The algebra acts on
`V ⊗ W` through the coproduct `Δ E = 1 ⊗ E + E ⊗ K`, `Δ F = K⁻¹ ⊗ F + F ⊗ 1`, `Δ K = K ⊗ K`.

See more: gpt-modified-6j-symbols p.20
Convention: defined for every `r` and unit `q` (source: `r` odd and `q = exp (k π i / r)`, `k` odd prime to `r`; the default is `k = 1`); the monoidal structure is given when `r ≠ 0` and `q ^ 2` is a primitive `r`-th root of unity, as it is in the source's range. -/
abbrev WeightRep (r : ℕ) (q : ℂˣ := rootQ r) : Type 1 :=
  (isWeightRep r (q := q)).FullSubcategory

/-- The representation underlying a weight module, seen as an object of the category. -/
abbrev WeightRep.toRep {r : ℕ} {q : ℂˣ} (X : WeightRep r q) : Hopf.FDRep ℂ (QuantumSlTwo q) :=
  X.obj

namespace WeightRep

variable {r : ℕ} [NeZero r] {q : ℂˣ} [Fact (IsPrimitiveRoot ((q : ℂ) ^ 2) r)]

/-- The category of weight modules has right duals: the dual of `V` is the dual space, on which
`x` acts by the transpose of the action of `S x`, with the coevaluation `1 ↦ ∑ vᵢ ⊗ vᵢ*` and the
evaluation `φ ⊗ v ↦ φ v`. -/
instance instRightRigidCategory : RightRigidCategory (WeightRep r q) where
  rightDual X :=
    { rightDual :=
        ⟨{ V := Module.Dual ℂ X.obj.V, ρ := Hopf.dualRep X.obj.ρ }, isWeightRep_dual X.property⟩
      exact :=
        { coevaluation' := ObjectProperty.homMk
            ⟨_root_.coevaluation ℂ X.obj.V, Hopf.isRepHom_coevaluation X.obj.ρ⟩
          evaluation' := ObjectProperty.homMk
            ⟨TensorProduct.lift LinearMap.id, Hopf.FDRep.evaluation_isRepHom X.obj⟩
          coevaluation_evaluation' := by
            ext1
            exact Hopf.FDRep.hom_ext (Hopf.FDRep.coevaluation_evaluation X.obj)
          evaluation_coevaluation' := by
            ext1
            exact Hopf.FDRep.hom_ext (Hopf.FDRep.evaluation_coevaluation X.obj) } }

/-- The element `K ^ (1 - r) = (K⁻¹) ^ (r - 1)` is pivotal: it is group-like and conjugation by
it is the square of the antipode, because `q ^ (2 r) = 1`. -/
theorem isPivotalElem_Kinv_pow :
    Hopf.IsPivotalElem ℂ (QuantumSlTwo.Kinv q ^ (r - 1)) := by
  have hg : IsGroupLikeElem ℂ (QuantumSlTwo.Kinv q) :=
    ⟨QuantumSlTwo.counitAlgHom_Kinv _, QuantumSlTwo.comulAlgHom_Kinv _⟩
  let u : (QuantumSlTwo q)ˣ :=
    ⟨QuantumSlTwo.Kinv _, QuantumSlTwo.K _, QuantumSlTwo.Kinv_mul_K _, QuantumSlTwo.K_mul_Kinv _⟩
  have hS : antipode ℂ (QuantumSlTwo.Kinv q ^ (r - 1)) =
      QuantumSlTwo.K _ ^ (r - 1) := by
    change (QuantumSlTwo.antipodeAlgHom _ (QuantumSlTwo.Kinv _ ^ (r - 1))).unop = _
    rw [map_pow, QuantumSlTwo.antipodeAlgHom_Kinv, ← MulOpposite.op_pow, MulOpposite.unop_op]
  refine ⟨hg.pow, ?_⟩
  let sq : QuantumSlTwo q →ₐ[ℂ] QuantumSlTwo q := AlgHom.ofLinearMap
    (antipode ℂ ∘ₗ antipode ℂ) (by simp) (fun a b => by simp [antipode_mul_antidistrib])
  let conj : QuantumSlTwo q →ₐ[ℂ] QuantumSlTwo q := AlgHom.ofLinearMap
    (LinearMap.mulLeft ℂ (QuantumSlTwo.Kinv q ^ (r - 1)) ∘ₗ
      LinearMap.mulRight ℂ (QuantumSlTwo.K _ ^ (r - 1)))
    (by
      change QuantumSlTwo.Kinv _ ^ (r - 1) * (1 * QuantumSlTwo.K _ ^ (r - 1)) = 1
      rw [one_mul]; exact (u ^ (r - 1)).val_inv)
    (fun a b => by
      have key : ∀ {M : Type} [Monoid M] (g h a b : M), h * g = 1 →
          g * (a * b * h) = g * (a * h) * (g * (b * h)) := by
        intro M _ g h a b hgh
        simp only [mul_assoc]
        rw [← mul_assoc h g, hgh, one_mul]
      exact key _ _ a b (u ^ (r - 1)).inv_val)
  intro x
  rw [hS, mul_assoc]
  refine AlgHom.congr_fun (φ₁ := sq) (φ₂ := conj) ?_ x
  have hq2r : ((q : ℂ) ^ 2) ^ r = 1 := (Fact.out : IsPrimitiveRoot ((q : ℂ) ^ 2) r).pow_eq_one
  have hr : r - 1 + 1 = r := Nat.sub_add_cancel (NeZero.pos r)
  have hconj : ∀ (y : QuantumSlTwo q) (c : ℂ),
      QuantumSlTwo.K _ * y * QuantumSlTwo.Kinv _ = c • y → c ^ r = 1 →
      conj y = c • y := by
    intro y c hy hc
    have h1 : c • (QuantumSlTwo.Kinv _ * y * QuantumSlTwo.K _) = y := by
      have h := congrArg (fun z => QuantumSlTwo.Kinv q * z * QuantumSlTwo.K _) hy
      simp only [mul_smul_comm, smul_mul_assoc, mul_assoc, QuantumSlTwo.Kinv_mul_K, mul_one] at h
      rw [← mul_assoc, QuantumSlTwo.Kinv_mul_K, one_mul] at h
      rw [mul_assoc]
      exact h.symm
    have h2 : ∀ n : ℕ,
        c ^ n • (QuantumSlTwo.Kinv _ ^ n * (y * QuantumSlTwo.K _ ^ n)) = y := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        conv_rhs => rw [← ih, ← h1]
        rw [pow_succ c, pow_succ (QuantumSlTwo.Kinv q),
          pow_succ' (QuantumSlTwo.K q)]
        simp only [mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc]
    change QuantumSlTwo.Kinv _ ^ (r - 1) * (y * QuantumSlTwo.K _ ^ (r - 1)) = c • y
    conv_rhs => rw [← h2 (r - 1), smul_smul, ← pow_succ', hr, hc, one_smul]
  refine QuantumSlTwo.algHom_ext ?_ ?_ ?_
  · rw [hconj _ _ (QuantumSlTwo.K_mul_E_mul_Kinv _) hq2r]
    change (QuantumSlTwo.antipodeAlgHom _ (QuantumSlTwo.antipodeAlgHom _
      (QuantumSlTwo.E _)).unop).unop = _
    simp [← mul_assoc, QuantumSlTwo.K_mul_E_mul_Kinv]
  · rw [hconj _ _ (QuantumSlTwo.K_mul_F_mul_Kinv _)
      (by rw [zpow_neg, zpow_ofNat, inv_pow, hq2r, inv_one])]
    change (QuantumSlTwo.antipodeAlgHom _ (QuantumSlTwo.antipodeAlgHom _
      (QuantumSlTwo.F _)).unop).unop = _
    simp [QuantumSlTwo.K_mul_F_mul_Kinv]
  · rw [hconj _ 1 (by rw [mul_assoc, QuantumSlTwo.K_mul_Kinv, mul_one, one_smul]) (one_pow r)]
    change (QuantumSlTwo.antipodeAlgHom _ (QuantumSlTwo.antipodeAlgHom _
      (QuantumSlTwo.K _)).unop).unop = _
    simp

/-- The category of weight modules is pivotal through the element `g = K ^ (1 - r)`, written
`(K⁻¹) ^ (r - 1)`: the isomorphism `V ≅ V**` is `Hopf.FDRep.pivotalIso` of this `g`, which sends
`v` to the functional `φ ↦ φ (g v)`, so that the evaluation on `V ⊗ V*` is
`v ⊗ φ ↦ φ (K ^ (1 - r) v)`.

See more: gpt-modified-6j-symbols p.18
Convention: the duality morphisms of p.18, which p.20 takes for the semi-restricted category; the one on `V ⊗ V*` is the pivotal isomorphism followed by the evaluation of `V*`. -/
instance instPivotalCategory : PivotalCategoryB (WeightRep r q) where
  pivotalIso X := ObjectProperty.isoMk _
    (Hopf.FDRep.pivotalIso (g := QuantumSlTwo.Kinv q ^ (r - 1)) isPivotalElem_Kinv_pow
      X.obj)
  pivotalIso_naturality f := by
    ext1
    exact Hopf.FDRep.pivotalIso_hom_naturality isPivotalElem_Kinv_pow f.hom
  pivotalIso_tensor X Y := by
    ext1
    exact Hopf.FDRep.pivotalIso_hom_tensor isPivotalElem_Kinv_pow X.obj Y.obj

/-- The weight modules of degree `g`, a class of `ℂ / 2ℤ`: those on which the central element
`K ^ r` acts as the scalar `exp (π i x)` for the representatives `x` of `g`; this scalar is the
same for all of them. The zero module has every degree.

See more: gpt-modified-6j-symbols p.27 -/
def hasDegree (r : ℕ) (g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    ObjectProperty (WeightRep r) := fun X =>
  ∀ x : ℂ, (QuotientAddGroup.mk x : ℂ ⧸ _) = g →
    X.obj.ρ (QuantumSlTwo.K _) ^ r =
      Complex.exp (Real.pi * Complex.I * x) • (1 : Module.End ℂ X.obj.V)

/-- In the restriction to `U_q sl(2)` of the module `V_α` of `U_q^H sl(2)` the standard basis
consists of eigenvectors of `K`, the `j`-th one for the eigenvalue `q ^ (α + r - 1 - 2 j)`. -/
theorem typical_K_basisFun (r : ℕ) (α : ℂ) (j : Fin r) :
    (UnrolledSl2.typicalModule r α).obj.ρ.comp (toUnrolled (rootQ r)) (QuantumSlTwo.K _)
        (Pi.basisFun ℂ (Fin r) j) =
      CGP.qPow r (α + r - 1 - 2 * (j : ℕ)) • Pi.basisFun ℂ (Fin r) j := by
  rw [AlgHom.comp_apply, show toUnrolled (rootQ r) (QuantumSlTwo.K _) = UnrolledSl2.K from
    QuantumSlTwo.lift_K .., Pi.basisFun_apply]
  exact UnrolledSl2.highestWeightRep_K_single _ j

/-- In the restriction to `U_q sl(2)` of the module `V_α` of `U_q^H sl(2)` the `r`-th powers of
`E` and `F` act by zero. -/
theorem typical_E_pow_F_pow (r : ℕ) (α : ℂ) :
    (UnrolledSl2.typicalModule r α).obj.ρ.comp (toUnrolled (rootQ r)) (QuantumSlTwo.E _) ^ r =
        0 ∧
      (UnrolledSl2.typicalModule r α).obj.ρ.comp (toUnrolled (rootQ r)) (QuantumSlTwo.F _) ^ r =
        0 := by
  refine ⟨?_, ?_⟩
  · simpa [toUnrolled] using (UnrolledSl2.typicalModule r α).property.2.2.1
  · simpa [toUnrolled] using (UnrolledSl2.typicalModule r α).property.2.2.2

/-- The restriction to `U_q sl(2)` of the module `V_α` of `U_q^H sl(2)` is a weight module as soon
as its `K` is diagonalisable: the `r`-th powers of `E` and `F` act by zero. -/
theorem isWeightRep_typical_of_diagonal (r : ℕ) (α : ℂ)
    (h : (⨆ μ : ℂ, Module.End.eigenspace
      ((UnrolledSl2.typicalModule r α).obj.ρ.comp (toUnrolled (rootQ r)) (QuantumSlTwo.K _)) μ) =
        ⊤) :
    isWeightRep r
      { V := Fin r → ℂ
        ρ := (UnrolledSl2.typicalModule r α).obj.ρ.comp (toUnrolled (rootQ r)) } :=
  ⟨h, typical_E_pow_F_pow r α⟩

/-- The module `V_α` of the semi-restricted quantum group: the highest weight module with
highest weight the class of `α + r - 1` modulo `2 r`. It has a basis `v_0, …, v_(r-1)` with
`K v_j = q ^ (α + r - 1 - 2 j) v_j`, so that `K` acts diagonally with these weights, `E v_0 = 0`,
`F v_j = v_(j+1)`, `F v_(r-1) = 0` and `E v_j = ({j}{α + r - j} / {1}²) v_(j-1)`. Every highest
weight module of that highest weight is a quotient of it; for a typical class, that is for `α` not
an integer or a multiple of `r`, it is simple, so the only one, and then it is a typical module.
It is constructed on `ℂ ^ r` by forgetting `H` in the module of `U_q^H sl(2)` with the same
formulas; the standard basis is the basis `v_j`, and witnesses that `K` acts diagonally.

See more: gpt-modified-6j-symbols p.20
Convention: `α` is a class mod `2r` by a lift. On the labels `I = (ℂ ∖ ℤ)/2rℤ` of p.20 this is the one highest weight module. At integers off `rℤ` several share the weight (p.20 needs simplicity): a stated extension. Any `r` (source: odd; `r = 0` gives `0`), `q = exp (π i/r)` (source: `exp (k π i/r)`). -/
def typical (r : ℕ) (α : ℂ) : WeightRep r :=
  ⟨{ V := Fin r → ℂ
     ρ := (UnrolledSl2.typicalModule r α).obj.ρ.comp (toUnrolled (rootQ r)) },
    isWeightRep_typical_of_diagonal r α
      (Module.End.iSup_eigenspace_eq_top_of_basis _ (Pi.basisFun ℂ (Fin r))
        (fun j => CGP.qPow r (α + r - 1 - 2 * (j : ℕ))) (typical_K_basisFun r α))⟩

end WeightRep

end

end SemiRestricted

end QuantumGroup
