/-
Tests for the category `O_int` and the completions of a quantum group.
-/
import Canon.QuantumGroup.IntegrableRep
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.Sl2WeylRep
import Canon.Lemmas.QuantumGroup.Presentation
import Canon.Lemmas.QuantumGroup.KMatrix.Basic
import Canon.Lemmas.QuantumGroup.KMatrix.Finite
import Canon.Lemmas.QuantumGroup.IntegrableRep.FinitelyGenerated
import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Data.Finsupp.Encodable

/-!
# Tests for `O_int` and the completions

* In finite type a representation that is the sum of its weight spaces is finite-dimensional if
  and only if it is an integrable module of category `O`: finite-dimensional weight spaces,
  weights bounded above by finitely many, locally nilpotent `E_i` and `F_i`.  So the objects are
  those of the source's `O_int`, and so are the finitely generated integrable modules.
* The natural representation of `U_q(𝔰𝔩₂)` at `q = 2` over `ℚ` is an object, with weights `1` and
  `-1`; the trivial representation is one, on which `E_i`, `F_i` are `0` and `K_μ` is `1`.
* Non-examples: the character `K ↦ -1`, not of type 1; an infinite-dimensional space.
* The tensor product: the action of `E` and `F` on a tensor, the weights add; it is the tensor
  product of the Hopf algebra followed by the exchange of the factors.
* The completion: the scalars `f x` on the weight spaces belong, uniquely, and for `U_q(𝔰𝔩₂)`
  are not all actions of elements of `U`; likewise `κ` in two variables, whose square for
  `U_q(𝔰𝔩₂)` is no finite sum of products `f ⊗ g`; actions of elements belong and are faithful, a
  family that does not commute with the endomorphisms of one object does not, and neither does the
  family that is the identity on one object and zero on another one connected to it by a nonzero
  homomorphism; the same in two variables; `Δ` extends the comultiplication of `U`.
* Multiplication of every object by its dimension commutes with all isomorphisms and is not in the
  completion.  A family `Y` is in it exactly when `Y ⊗ 1`, or `1 ⊗ Y`, is in that of `U ⊗ U`.
-/

namespace QuantumGroup.IntegrableRepSanity

universe u

open scoped TensorProduct

open OIntRep

section General

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type u} [Field k]
  {q : kˣ} [hfin : Fact C.IsFiniteType] [hq : Fact (∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)]

omit [DecidableEq I] in
/-- Every finite-dimensional representation spanned by its weight spaces is an object of
`O_int`. -/
theorem exists_of_finiteDimensional (V : Type u) [AddCommGroup V] [Module k V]
    [hV' : FiniteDimensional k V] (ρ : Uq k q (RootDatum.rootLattice C) →ₐ[k] Module.End k V)
    (hV : ⨆ x : I → ℤ, weightSpace q (RootDatum.rootLattice C) (RepModule ρ) (C.weight x) = ⊤) :
    ∃ (M : OIntRep C q) (e : V ≃ₗ[k] M.V), Hopf.IsRepHom ρ M.ρ e.toLinearMap :=
  ⟨OIntRep.mk V ρ hV hV', LinearEquiv.refl k V, fun _ => rfl⟩

/-- A finitely generated representation spanned by weight spaces with locally nilpotent `E_i` and
`F_i` is finite-dimensional, so finitely generated integrable modules are objects. -/
theorem finiteDimensional_of_finitelyGenerated (V : Type u) [AddCommGroup V] [Module k V]
    (ρ : Uq k q (RootDatum.rootLattice C) →ₐ[k] Module.End k V)
    [Module.Finite (Uq k q (RootDatum.rootLattice C)) (RepModule ρ)]
    (hV : ⨆ x : I → ℤ, weightSpace q (RootDatum.rootLattice C) (RepModule ρ) (C.weight x) = ⊤)
    (hnil : ∀ i (v : RepModule ρ), (∃ n : ℕ, Uq.E k q (RootDatum.rootLattice C) i ^ n • v = 0) ∧
      ∃ n : ℕ, Uq.F k q (RootDatum.rootLattice C) i ^ n • v = 0) :
    FiniteDimensional k V := by
  have h : FiniteDimensional k (RepModule ρ) :=
    Uq.finiteDimensional_of_finite (V := RepModule ρ) hfin.out hq.out hV
      (fun i v => (hnil i v).1) (fun i v => (hnil i v).2)
  exact h

omit [DecidableEq I] in
/-- In finite type a representation spanned by weight spaces is finite-dimensional if and only if
it is an integrable module of category `O`. -/
theorem finiteDimensional_iff_integrable (V : Type u) [AddCommGroup V] [Module k V]
    (ρ : Uq k q (RootDatum.rootLattice C) →ₐ[k] Module.End k V)
    (hV : ⨆ x : I → ℤ, weightSpace q (RootDatum.rootLattice C) (RepModule ρ) (C.weight x) = ⊤) :
    FiniteDimensional k V ↔
      (∀ x : I → ℤ, FiniteDimensional k
        (weightSpace q (RootDatum.rootLattice C) (RepModule ρ) (C.weight x))) ∧
      (∃ T : Finset (I → ℤ), ∀ x : I → ℤ,
        weightSpace q (RootDatum.rootLattice C) (RepModule ρ) (C.weight x) ≠ ⊥ →
          ∃ y ∈ T, ∃ β : I → ℕ, x = y - C.toWeight fun i => (β i : ℤ)) ∧
      ∀ i (v : V), (∃ n : ℕ, (ρ (Uq.E k q (RootDatum.rootLattice C) i) ^ n) v = 0) ∧
        ∃ n : ℕ, (ρ (Uq.F k q (RootDatum.rootLattice C) i) ^ n) v = 0 := by
  classical
  refine ⟨fun h => ⟨fun x => finite_weightSpace (OIntRep.mk V ρ hV h) x,
    exists_bound (OIntRep.mk V ρ hV h), fun i v =>
      ⟨nilpotent_E (OIntRep.mk V ρ hV h) i v, nilpotent_F (OIntRep.mk V ρ hV h) i v⟩⟩, ?_⟩
  rintro ⟨hfd, ⟨T, hT⟩, hnil⟩
  have hC := hfin.out
  let P : (I → ℤ) → Submodule k (RepModule ρ) :=
    fun x => weightSpace q (RootDatum.rootLattice C) (RepModule ρ) (C.weight x)
  have hreflect : ∀ (i : I) (x : I → ℤ), P x ≠ ⊥ → P (C.simpleReflection i x) ≠ ⊥ := by
    intro i x hx hbot
    have := hfd x
    have hE : Uq.nilE q (RootDatum.rootLattice C) (RepModule ρ) i = ⊤ :=
      eq_top_iff.2 fun v _ => by
        obtain ⟨n, hn⟩ := (hnil i v).1
        exact ⟨n, by rw [RepModule.smul_def, map_pow]; exact hn⟩
    have hF : Uq.nilF q (RootDatum.rootLattice C) (RepModule ρ) i = ⊤ :=
      eq_top_iff.2 fun v _ => by
        obtain ⟨n, hn⟩ := (hnil i v).2
        exact ⟨n, by rw [RepModule.smul_def, map_pow]; exact hn⟩
    have h := Uq.finrank_weightSpace_simpleReflection (V := RepModule ρ) hq.out i hE hF x
    rw [show weightSpace q (RootDatum.rootLattice C) (RepModule ρ)
      (C.weight (C.simpleReflection i x)) = ⊥ from hbot, finrank_bot] at h
    exact hx ((Submodule.finrank_eq_zero (S := P x)).1 h.symm)
  have hfinite : {x | P x ≠ ⊥}.Finite := by
    have hbd : ∀ x, P x ≠ ⊥ → ∃ y ∈ T, ∃ γ : I → ℤ, 0 ≤ γ ∧
        x = y - C.toWeight γ := fun x hx => by
      obtain ⟨y, hy, β, rfl⟩ := hT x hx
      exact ⟨y, hy, _, fun i => Int.natCast_nonneg (β i), rfl⟩
    -- the dominant weights
    set D := {z | P z ≠ ⊥ ∧ ∀ i, 0 ≤ z i}
    have hD : D.Finite := by
      refine (T.finite_toSet.biUnion fun y _ =>
        (hC.finite_setOf_rootNorm_le y 0).image fun γ => y - C.toWeight γ).subset ?_
      rintro z ⟨hz, hdom⟩
      obtain ⟨y, hy, γ, hγ, rfl⟩ := hbd z hz
      refine Set.mem_biUnion (Finset.mem_coe.2 hy) ⟨γ, ?_, rfl⟩
      have h1 := C.form_nonneg hγ hdom
      rw [C.form_sub_right, ← CartanDatum.rootNorm] at h1
      have h2 := hC.rootNorm_nonneg γ
      change C.rootNorm γ ≤ 2 * C.form γ y + 0
      linarith
    -- the weights above a weight
    have hA : ∀ x, {β : I → ℤ | 0 ≤ β ∧ P (x + C.toWeight β) ≠ ⊥}.Finite := by
      intro x
      refine (T.finite_toSet.biUnion fun y _ =>
        Set.finite_Icc 0 (Function.invFun C.toWeight (y - x))).subset ?_
      rintro β ⟨hβ, hw⟩
      obtain ⟨y, hy, γ, hγ, he⟩ := hbd _ hw
      refine Set.mem_biUnion (Finset.mem_coe.2 hy) ⟨hβ, ?_⟩
      have e : y - x = C.toWeight (β + γ) := by
        rw [eq_add_of_sub_eq he.symm, CartanDatum.toWeight_add]
        abel
      rw [e, Function.leftInverse_invFun hC.toWeight_injective]
      exact le_add_of_nonneg_right hγ
    -- every weight is in the orbit of a dominant one
    have key : ∀ (n : ℕ) (x : I → ℤ), P x ≠ ⊥ →
        {β : I → ℤ | 0 ≤ β ∧ P (x + C.toWeight β) ≠ ⊥}.ncard < n →
        ∃ z ∈ D, ∃ ν, x = z - C.toWeight ν ∧ C.defect z ν = 0 := by
      intro n
      induction n with
      | zero => intro x _ h; exact absurd h (Nat.not_lt_zero _)
      | succ n ih =>
        intro x hx hn
        by_cases hdom : ∀ i, 0 ≤ x i
        · exact ⟨x, ⟨hx, hdom⟩, 0, by rw [CartanDatum.toWeight_zero, sub_zero], C.defect_zero x⟩
        obtain ⟨i, hi⟩ := not_forall.1 hdom
        set b : I → ℤ := (-x i) • Pi.single i 1 with hb
        have hb0 : 0 ≤ b := by
          rw [hb]
          exact smul_nonneg (by omega) (Pi.single_nonneg.2 zero_le_one)
        have hrefl : C.simpleReflection i x = x + C.toWeight b := by
          rw [CartanDatum.simpleReflection, hb, CartanDatum.toWeight_smul,
            CartanDatum.toWeight_single, neg_smul, sub_eq_add_neg]
        have hlt : {β : I → ℤ | 0 ≤ β ∧
            P (C.simpleReflection i x + C.toWeight β) ≠ ⊥}.ncard <
            {β : I → ℤ | 0 ≤ β ∧ P (x + C.toWeight β) ≠ ⊥}.ncard := by
          rw [← Set.ncard_image_of_injective _ (add_left_injective b)]
          refine Set.ncard_lt_ncard (Set.ssubset_iff_of_subset ?_ |>.2 ⟨0, ?_, ?_⟩) (hA x)
          · rintro _ ⟨β, ⟨hβ, hw⟩, rfl⟩
            refine ⟨add_nonneg hβ hb0, ?_⟩
            rw [hrefl, add_assoc, ← CartanDatum.toWeight_add, add_comm b] at hw
            exact hw
          · exact ⟨le_rfl, by rwa [CartanDatum.toWeight_zero, add_zero]⟩
          · rintro ⟨β, ⟨hβ, -⟩, hβ0⟩
            have h := congrFun hβ0 i
            have h' := hβ i
            simp only [hb, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
              Pi.zero_apply] at h h'
            omega
        obtain ⟨z, hz, ν, hν, hd⟩ := ih _ (hreflect i _ hx) (by omega)
        refine ⟨z, hz, ν + (z i - C.toWeight ν i) • Pi.single i 1, ?_,
          by rw [C.defect_reflect, hd]⟩
        rw [← C.simpleReflection_sub_toWeight, ← hν]
        exact (C.simpleReflection_involutive i x).symm
    refine (hD.biUnion fun z _ =>
      (hC.finite_setOf_defect_eq z 0).image fun ν => z - C.toWeight ν).subset fun x hx => ?_
    obtain ⟨z, hz, ν, hν, hd⟩ := key _ x hx (Nat.lt_succ_self _)
    exact Set.mem_biUnion hz ⟨ν, hd, hν.symm⟩
  refine finiteDimensional_of_iSup_weightSpace (q := q) (R := RootDatum.rootLattice C)
    (V := RepModule ρ) (hfinite.image C.weight) ?_ ?_
  · rw [eq_top_iff, ← hV]
    refine iSup_le fun x => ?_
    by_cases hx : P x = ⊥
    · exact (le_of_eq hx).trans bot_le
    · exact le_iSup₂_of_le (C.weight x) ⟨x, hx, rfl⟩ le_rfl
  · rintro _ ⟨x, -, rfl⟩
    exact hfd x

omit [DecidableEq I] in
/-- No object lives on an infinite-dimensional space. -/
theorem not_infinite (M : OIntRep C q) (e : M.V ≃ₗ[k] (ℕ →₀ k)) : False := by
  have : FiniteDimensional k M.V := M.finiteDimensional
  have hN : FiniteDimensional k (ℕ →₀ k) := Module.Finite.equiv e
  exact not_finite_iff_infinite.2 (inferInstance : Infinite ℕ)
    (Module.Finite.finite_basis (Finsupp.basisSingleOne (R := k) (ι := ℕ)))

omit [DecidableEq I] in
/-- A representation in which every `K_i` acts as `-1` gives no nonzero object when no power of
`q` is `-1`: it is not of type 1. -/
theorem subsingleton_of_K_eq_neg (hneg : ∀ n : ℤ, q ^ n ≠ -1) (i : I)
    (M : OIntRep C q)
    (h : ∀ v, M.ρ (Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i 1)) v = -v) :
    ∀ v : M.V, v = 0 := by
  intro v
  have hv : v ∈ ⨆ x : I → ℤ, M.weightPiece x := by
    rw [show ⨆ x, M.weightPiece x = ⊤ from M.iSup_weightSpace]; exact Submodule.mem_top
  induction hv using Submodule.iSup_induction' with
  | zero => rfl
  | add a b _ _ ha hb => rw [ha, hb, add_zero]
  | mem x v hv =>
    by_contra hne
    refine hneg (C.weight x (Finsupp.single i 1)) (Units.ext ?_)
    have h1 := (mem_weightPiece.1 hv (Finsupp.single i 1)).symm.trans (h v)
    rw [← neg_one_smul k v] at h1
    rw [Units.val_neg, Units.val_one]
    exact smul_left_injective k hne h1

omit [DecidableEq I] in
/-- On the trivial representation `E_i` and `F_i` act as `0` and `K_μ` as `1`. -/
theorem unit_apply (i : I) (μ : I →₀ ℤ) (c : k) :
    (unit (C := C) (q := q)).ρ (Uq.E k q (RootDatum.rootLattice C) i) c = (0 : k) ∧
      (unit (C := C) (q := q)).ρ (Uq.F k q (RootDatum.rootLattice C) i) c = (0 : k) ∧
      (unit (C := C) (q := q)).ρ (Uq.K k q (RootDatum.rootLattice C) μ) c = c := by
  refine ⟨?_, ?_, ?_⟩
  · change Coalgebra.counit (R := k) (Uq.E k q (RootDatum.rootLattice C) i) * c = 0
    rw [show Coalgebra.counit (R := k) (Uq.E k q (RootDatum.rootLattice C) i) = (0 : k) from
      Uq.counit_E i, zero_mul]
  · change Coalgebra.counit (R := k) (Uq.F k q (RootDatum.rootLattice C) i) * c = 0
    rw [show Coalgebra.counit (R := k) (Uq.F k q (RootDatum.rootLattice C) i) = (0 : k) from
      Uq.counit_F i, zero_mul]
  · change Coalgebra.counit (R := k) (Uq.K k q (RootDatum.rootLattice C) μ) * c = c
    rw [show Coalgebra.counit (R := k) (Uq.K k q (RootDatum.rootLattice C) μ) = (1 : k) from
      Uq.counit_K μ, one_mul]

omit [DecidableEq I] in
/-- The weights of a tensor add. -/
theorem tensor_weight (M N : OIntRep C q) {x y : I → ℤ} {v : M.V} {w : N.V}
    (hv : v ∈ M.weightPiece x) (hw : w ∈ N.weightPiece y) :
    v ⊗ₜ[k] w ∈ weightSpace q (RootDatum.rootLattice C) (RepModule (tensorRho M.ρ N.ρ))
      (C.weight (x + y)) :=
  tmul_mem_weightSpace hv hw

omit [DecidableEq I] in
/-- The elements of `U` act faithfully on `O_int`. -/
theorem ofUq_injective (h2 : (2 : k) ≠ 0) : Function.Injective (ofUq C q) :=
  OIntRep.ofUq_injective h2 hfin.out

omit [DecidableEq I] in
/-- On a tensor of vectors, `E_i` acts as `E_i ⊗ 1 + K_i ⊗ E_i` and `F_i` as
`F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`. -/
theorem tensor_apply
    (M N : OIntRep C q) (i : I) (v : M.V) (w : N.V) :
    (M.tensor N).ρ (Uq.E k q (RootDatum.rootLattice C) i) (v ⊗ₜ[k] w) =
        M.ρ (Uq.E k q (RootDatum.rootLattice C) i) v ⊗ₜ[k] w +
          M.ρ (Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i 1)) v ⊗ₜ[k]
            N.ρ (Uq.E k q (RootDatum.rootLattice C) i) w ∧
      (M.tensor N).ρ (Uq.F k q (RootDatum.rootLattice C) i) (v ⊗ₜ[k] w) =
        M.ρ (Uq.F k q (RootDatum.rootLattice C) i) v ⊗ₜ[k]
            N.ρ (Uq.K k q (RootDatum.rootLattice C) (-Finsupp.single i 1)) w +
          v ⊗ₜ[k] N.ρ (Uq.F k q (RootDatum.rootLattice C) i) w := by
  constructor
  · change tensorRho M.ρ N.ρ _ (v ⊗ₜ[k] w) = _
    rw [tensorRho_apply, Uq.comulOp_E,
      show (RootDatum.rootLattice C).root i = Finsupp.single i 1 from rfl]
    simp [Module.endTensorEndAlgHom_apply]
  · change tensorRho M.ρ N.ρ _ (v ⊗ₜ[k] w) = _
    rw [tensorRho_apply, Uq.comulOp_F,
      show (RootDatum.rootLattice C).root i = Finsupp.single i 1 from rfl]
    simp [Module.endTensorEndAlgHom_apply]

omit [DecidableEq I] in
/-- The exchange of the factors carries the tensor product of the Hopf algebra to that of
`O_int`. -/
theorem comm_tensorRep (M N : OIntRep C q) :
    Hopf.IsRepHom (Hopf.tensorRep M.ρ N.ρ) (tensorRho N.ρ M.ρ)
      (TensorProduct.comm k M.V N.V).toLinearMap := by
  intro u
  have hflip : Uq.comulOp k q (RootDatum.rootLattice C) u =
      TensorProduct.comm k _ _ (Coalgebra.comul (R := k) u) :=
    DFunLike.congr_fun (Uq.comulOp_eq (k := k) (q := q) (R := RootDatum.rootLattice C)) u
  rw [tensorRho_apply, hflip]
  refine TensorProduct.ext' fun v w => ?_
  change TensorProduct.comm k M.V N.V ((Hopf.tensorRep M.ρ N.ρ u) (v ⊗ₜ[k] w)) = _
  rw [Hopf.tensorRep, AlgHom.comp_apply, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
    LinearMap.comp_apply]
  induction Coalgebra.comul (R := k) u using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul a b => simp [Module.endTensorEndAlgHom_apply]

omit [DecidableEq I] in
/-- The action of an element of `U` is natural, and the comultiplication of the completion
extends that of `U`. -/
theorem ofUq_comul
    (u : Uq k q (RootDatum.rootLattice C)) (M N : OIntRep C q) :
    (ofUq C q u).1 M = M.ρ u ∧
      (comul C q (ofUq C q u)).1 M N =
        Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
          (Algebra.TensorProduct.map M.ρ N.ρ (Uq.comulOp k q (RootDatum.rootLattice C) u)) :=
  ⟨rfl, rfl⟩

omit [DecidableEq I] in
open _root_.Classical in
/-- A family that at one object fails to commute with an endomorphism of it is not in the
completion. -/
theorem update_notMem_completion (M : OIntRep C q) (A : Module.End k M.V)
    (f : Module.End k M.V) (hf : Hopf.IsRepHom M.ρ M.ρ f) (hA : f * A ≠ A * f) :
    (Function.update (0 : ∀ N : OIntRep C q, Module.End k N.V) M A) ∉ completion C q :=
  fun h => hA (by simpa [Module.End.mul_eq_comp] using h M M f hf)

omit [DecidableEq I] in
open _root_.Classical in
/-- The same in two variables. -/
theorem update_notMem_completionTwo (M : OIntRep C q) (A : Module.End k (M.V ⊗[k] M.V))
    (f : Module.End k M.V) (hf : Hopf.IsRepHom M.ρ M.ρ f)
    (hA : TensorProduct.map f f * A ≠ A * TensorProduct.map f f) :
    (Function.update (0 : ∀ N N' : OIntRep C q, Module.End k (N.V ⊗[k] N'.V)) M
      (Function.update 0 M A)) ∉ completionTwo C q :=
  fun h => hA (by simpa [Module.End.mul_eq_comp] using h M M M M f f hf hf)

omit [DecidableEq I] in
/-- The actions of a pair of elements of `U` are in the completion of `U ⊗ U`. -/
theorem map_tensor_mem_completionTwo (a b : Uq k q (RootDatum.rootLattice C)) :
    (fun M N : OIntRep C q => TensorProduct.map (M.ρ a) (N.ρ b)) ∈ completionTwo C q := by
  intro M N M' N' f g hf hg
  rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, hf a, hg b]

omit [DecidableEq I] in
open _root_.Classical in
/-- The family that is the identity on `M` and zero on the other objects is not in the completion
when a nonzero homomorphism joins `M` to a second object. -/
theorem update_one_notMem_completion (M N : OIntRep C q) (hNM : N ≠ M) (f : M.V →ₗ[k] N.V)
    (hf : Hopf.IsRepHom M.ρ N.ρ f) (hf0 : f ≠ 0) :
    (Function.update (0 : ∀ L : OIntRep C q, Module.End k L.V) M 1) ∉ completion C q := by
  intro h
  refine hf0 ?_
  simpa [Function.update_of_ne hNM, Module.End.one_eq_id] using h M N f hf

omit [DecidableEq I] in
open _root_.Classical in
/-- The same in two variables. -/
theorem update_one_notMem_completionTwo (M N : OIntRep C q) (hNM : N ≠ M) (f : M.V →ₗ[k] N.V)
    (hf : Hopf.IsRepHom M.ρ N.ρ f) (hf0 : TensorProduct.map f f ≠ 0) :
    (Function.update (0 : ∀ L L' : OIntRep C q, Module.End k (L.V ⊗[k] L'.V)) M
      (Function.update 0 M 1)) ∉ completionTwo C q := by
  intro h
  refine hf0 ?_
  simpa [Function.update_of_ne hNM, Module.End.one_eq_id] using h M M N N f f hf hf

omit [DecidableEq I] in
/-- For every function `f` on the weight lattice exactly one element `ξ` of the completion
multiplies the vectors of weight `x` by `f x`. -/
theorem existsUnique_xi (f : (I → ℤ) → k) :
    ∃! X : completion C q, ∀ (M : OIntRep C q) (x : I → ℤ), ∀ v ∈ M.weightPiece x,
      X.1 M v = f x • v :=
  ⟨diagonal C q f, fun _ _ _ hv => diag_apply f hv, fun _ hX =>
    Subtype.ext (funext fun M => ext_weightPiece fun x v hv =>
      (hX M x v hv).trans (diag_apply f hv).symm)⟩

omit [DecidableEq I] in
/-- For every function `g` of two weights, for instance `q ^ (x, y)`, exactly one element `κ` of
the completion of `U ⊗ U` multiplies the tensors of vectors of weights `x` and `y` by `g x y`. -/
theorem existsUnique_kappa (g : (I → ℤ) → (I → ℤ) → k) :
    ∃! X : completionTwo C q, ∀ (M N : OIntRep C q) (x y : I → ℤ),
      ∀ v ∈ M.weightPiece x, ∀ w ∈ N.weightPiece y,
        X.1 M N (v ⊗ₜ[k] w) = g x y • (v ⊗ₜ[k] w) :=
  ⟨diagonalTwo C q g, fun _ _ _ _ _ hv _ hw => diagTwo_apply g hv hw, fun _ hX =>
    Subtype.ext (funext fun M => funext fun N => ext_tmul fun x y v hv w hw =>
      (hX M N x y v hv w hw).trans (diagTwo_apply g hv hw).symm)⟩

omit [DecidableEq I] in
/-- Example: two copies of the trivial representation, with the first coordinate, which is a
homomorphism to the trivial representation. -/
theorem exists_plane : ∃ (M : OIntRep C q) (f : M.V →ₗ[k] (unit (C := C) (q := q)).V),
    Module.finrank k M.V = 2 ∧ f ≠ 0 ∧ Hopf.IsRepHom M.ρ (unit (C := C) (q := q)).ρ f := by
  let ρ : Uq k q (RootDatum.rootLattice C) →ₐ[k] Module.End k (k × k) :=
    (Algebra.ofId k _).comp (Bialgebra.counitAlgHom k _)
  have hρ : ∀ u (v : k × k), ρ u v = Coalgebra.counit (R := k) u • v := fun u v => rfl
  have hK : ∀ μ, Coalgebra.counit (R := k) (Uq.K k q (RootDatum.rootLattice C) μ) =
      ((q ^ C.weight 0 μ : kˣ) : k) := fun μ => by
    have h0 : C.weight 0 = 0 := Finsupp.addHom_ext fun i n => by simp [CartanDatum.weight]
    rw [h0, AddMonoidHom.zero_apply, zpow_zero, Units.val_one]
    exact Uq.counit_K μ
  exact ⟨OIntRep.mk (k × k) ρ (eq_top_iff.2 fun v _ => Submodule.mem_iSup_of_mem 0 fun μ =>
      (hρ _ v).trans (congrArg (· • (v : k × k)) (hK μ)))
    (inferInstanceAs (FiniteDimensional k (k × k))), LinearMap.fst k k k,
    (Module.finrank_prod (R := k) (M := k) (M' := k)).trans (by rw [Module.finrank_self]),
    fun h => one_ne_zero (α := k) (LinearMap.congr_fun h ((1, 0) : k × k)), fun _ => rfl⟩

omit [DecidableEq I] in
/-- The family that multiplies every object by its dimension commutes with all isomorphisms, but
it is not in the completion: a homomorphism may change the dimension. -/
theorem finrank_notMem_completion :
    (fun M : OIntRep C q => (Module.finrank k M.V : k) • (1 : Module.End k M.V)) ∉
      completion C q := fun h => by
  obtain ⟨M, f, hM, hf, hhom⟩ := exists_plane (C := C) (q := q)
  have h1 := h M unit f hhom
  have h2 : Module.finrank k (unit (C := C) (q := q)).V = 1 := Module.finrank_self k
  refine hf (LinearMap.ext fun v => ?_)
  have h3 := LinearMap.congr_fun h1 v
  simp only [hM, h2, LinearMap.comp_apply, LinearMap.smul_apply, Module.End.one_apply,
    map_smul] at h3
  rw [Nat.cast_ofNat, Nat.cast_one, one_smul, two_smul] at h3
  exact add_eq_left.1 h3

omit [DecidableEq I] in
/-- Natural endomorphisms of one factor: a family `Y` of linear maps is in the completion exactly
when `Y ⊗ 1` is in the completion of `U ⊗ U`, and exactly when `1 ⊗ Y` is. -/
theorem map_mem_completionTwo_iff (Y : ∀ M : OIntRep C q, Module.End k M.V) :
    ((fun M N : OIntRep C q => TensorProduct.map (Y M) (1 : Module.End k N.V)) ∈
        completionTwo C q ↔ Y ∈ completion C q) ∧
      ((fun M N : OIntRep C q => TensorProduct.map (1 : Module.End k M.V) (Y N)) ∈
        completionTwo C q ↔ Y ∈ completion C q) := by
  have hid : ∀ M : OIntRep C q, Hopf.IsRepHom M.ρ M.ρ LinearMap.id := fun _ _ => rfl
  refine ⟨⟨fun h M M' f hf => ?_, fun h M N M' N' f g hf hg => ?_⟩,
    ⟨fun h M M' f hf => ?_, fun h M N M' N' f g hf hg => ?_⟩⟩
  · ext v
    have h1 : f (Y M v) ⊗ₜ[k] (1 : k) = Y M' (f v) ⊗ₜ[k] (1 : k) :=
      LinearMap.congr_fun (h M unit M' unit f LinearMap.id hf (hid _)) (v ⊗ₜ[k] (1 : k))
    simpa using congrArg (TensorProduct.rid k M'.V) h1
  · simp only [← TensorProduct.map_comp, h M M' f hf]
    rfl
  · ext v
    have h1 : (1 : k) ⊗ₜ[k] f (Y M v) = (1 : k) ⊗ₜ[k] Y M' (f v) :=
      LinearMap.congr_fun (h unit M unit M' LinearMap.id f (hid _) hf) ((1 : k) ⊗ₜ[k] v)
    simpa using congrArg (TensorProduct.lid k M'.V) h1
  · simp only [← TensorProduct.map_comp, h N N' g hg]
    rfl

end General

section Countable

/-- Over a countable field the quantum group of a countable set of generators is countable. -/
theorem countable_uq {I Λ : Type} [AddCommGroup Λ] [Countable I] [Countable Λ] {C : CartanDatum I}
    {k : Type} [Field k] [Countable k] {q : kˣ} {R : LatticeDatum C Λ} :
    Countable (Uq k q R) := by
  have : Countable (FreeMonoid (I ⊕ I ⊕ Λ)) := inferInstanceAs (Countable (List (I ⊕ I ⊕ Λ)))
  have : Countable (FreeMonoid (I ⊕ I ⊕ Λ) →₀ k) := inferInstance
  have : Countable (MonoidAlgebra k (FreeMonoid (I ⊕ I ⊕ Λ))) :=
    Function.Injective.countable (f := MonoidAlgebra.coeff) MonoidAlgebra.coeff_injective
  have : Countable (FreeAlgebra k (I ⊕ I ⊕ Λ)) :=
    Function.Injective.countable
      (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := k) (X := I ⊕ I ⊕ Λ)).injective
  exact (RingQuot.mkAlgHom_surjective k (Uq.Rel k q R)).countable

end Countable

/-- The sequences of truth values are uncountable. -/
theorem not_countable_sequences : ¬ Countable (ℕ → Bool) := fun _ => by
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := he fun m => !(e m m)
  have := congrFun hn n
  cases h : e n n <;> simp [h] at this

/-- A tensor of nonzero vectors is not zero. -/
theorem tmul_ne_zero {k M N : Type} [Field k] [AddCommGroup M] [Module k M] [AddCommGroup N]
    [Module k N] {v : M} {w : N} (hv : v ≠ 0) (hw : w ≠ 0) : v ⊗ₜ[k] w ≠ 0 := fun h => by
  obtain ⟨φ, hφ⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff k v).1 hv)
  have h1 := congrArg ((TensorProduct.lid k N).toLinearMap ∘ₗ φ.rTensor N) h
  simp [hφ, hw] at h1

section Natural

/-- The parameter `q = 2` over `ℚ`. -/
def two : ℚˣ := Units.mk0 2 two_ne_zero

/-- `2` is not a root of unity. -/
theorem two_pow_ne_one (n : ℕ) (hn : n ≠ 0) : two ^ n ≠ 1 := fun h => by
  have h1 := congrArg (fun u : ℚˣ => (u : ℚ)) h
  simp only [two, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] at h1
  exact absurd h1 (ne_of_gt (one_lt_pow₀ (by norm_num) hn))

/-- The datum `A₁` is of finite type. -/
theorem fact_rankOne : Fact (CartanDatum.rankOne 1 Nat.one_pos).IsFiniteType := ⟨fun β hβ => by
  have h : β () ≠ 0 := fun h => hβ (funext fun _ => h)
  simp [CartanDatum.rootNorm, CartanDatum.form, CartanDatum.toWeight, CartanDatum.simpleRoot,
    CartanDatum.rankOne]
  nlinarith [mul_self_pos.2 h]⟩

/-- The parameter `2` is admitted. -/
theorem fact_two : Fact (∀ n : ℕ, n ≠ 0 → two ^ n ≠ 1) := ⟨two_pow_ne_one⟩

attribute [local instance] fact_rankOne fact_two

/-- The natural representation of `U_q(𝔰𝔩₂)`, `q = 2`, is an object of `O_int` on which `E` is
not zero, with vectors of weights `1` and `-1`, `E` sending the lower to the higher. -/
theorem exists_natural :
    ∃ (M : OIntRep (CartanDatum.rankOne 1 Nat.one_pos) two) (v w : M.V),
      v ≠ 0 ∧ w ≠ 0 ∧ v ∈ M.weightPiece (fun _ => 1) ∧ w ∈ M.weightPiece (fun _ => -1) ∧
        M.ρ (Uq.E ℚ two (RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos)) ()) w = v := by
  set C := CartanDatum.rankOne 1 Nat.one_pos with hC
  set R := RootDatum.rootLattice C
  let s : (Unit →₀ ℤ) →+ ℤ := Finsupp.applyAddHom ()
  have hv : ((two ^ C.d default : ℚˣ) : ℚ) - (((two ^ C.d default)⁻¹ : ℚˣ) : ℚ) ≠ 0 := by
    simp [two, C, CartanDatum.rankOne]
    norm_num
  let f := Sl2Weyl.rep two R s 1 hv (by simp [s, R, C, RootDatum.rootLattice, CartanDatum.rankOne])
  let ρ : Uq ℚ two R →ₐ[ℚ] Module.End ℚ (Fin 2 → ℚ) :=
    (Matrix.toLinAlgEquiv' (R := ℚ) (n := Fin 2)).toAlgHom.comp f
  have hK : ∀ (μ : Unit →₀ ℤ) (j : Fin 2), ρ (Uq.K ℚ two R μ) (Pi.single j 1) =
      ((two ^ (μ () * (1 - 2 * (j : ℤ))) : ℚˣ) : ℚ) • Pi.single j 1 := by
    intro μ j
    funext a
    fin_cases j <;> fin_cases a <;>
      simp [ρ, f, Sl2Weyl.rep, Sl2Weyl.torus, Matrix.mulVec_diagonal, s, R, C,
        LatticeDatum.rootLattice_rankOne_pairing] <;>
      (ring_nf; simp [zpow_neg])
  have hwt : ∀ j : Fin 2, Pi.single j 1 ∈ weightSpace two R (RepModule ρ)
      (C.weight fun _ => 1 - 2 * (j : ℤ)) := fun j μ => by
    change ρ _ _ = _
    rw [hK]
    congr 3
    rw [show μ = Finsupp.single () (μ ()) from Finsupp.ext fun a => by simp]
    simp [C, CartanDatum.weight, CartanDatum.rankOne]
  obtain ⟨M, e, he⟩ := exists_of_finiteDimensional (C := C) (q := two) (Fin 2 → ℚ) ρ
    (eq_top_iff.2 fun v _ => by
      rw [pi_eq_sum_univ (show Fin 2 → ℚ from v)]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
        (Submodule.mem_iSup_of_mem _ (by
          have hj : (fun a => if j = a then (1 : ℚ) else 0) = Pi.single j 1 := by
            funext a; simp [Pi.single_apply, eq_comm]
          rw [hj]; exact hwt j)))
  have hmem : ∀ j : Fin 2, e (Pi.single j 1) ∈ M.weightPiece fun _ => 1 - 2 * (j : ℤ) :=
    fun j => mem_weightPiece.2 fun μ => by
      refine (LinearMap.congr_fun (he (Uq.K ℚ two R μ)) (Pi.single j 1)).symm.trans ?_
      exact (congrArg e (hwt j μ)).trans (e.map_smul _ _)
  refine ⟨M, e (Pi.single 0 1), e (Pi.single 1 1), ?_, ?_, by simpa using hmem 0,
    by simpa using hmem 1, ?_⟩
  · simp
  · simp
  · rw [show M.ρ (Uq.E ℚ two R ()) (e (Pi.single 1 1)) = e (ρ (Uq.E ℚ two R ()) (Pi.single 1 1))
      from (LinearMap.congr_fun (he _) _).symm]
    congr 1
    funext a
    fin_cases a <;> simp [ρ, f, Sl2Weyl.rep, Sl2Weyl.E, Sl2Weyl.up]

/-- For `U_q(𝔰𝔩₂)` at `q = 2` the image of `E` in the completion is neither zero nor a scalar. -/
theorem ofUq_E_ne (c : ℚ) :
    ofUq (CartanDatum.rankOne 1 Nat.one_pos) two
        (Uq.E ℚ two (RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos)) ()) ≠
      algebraMap ℚ _ c := by
  intro h
  obtain ⟨M, v, w, hv, -, hwv, hww, hE⟩ := exists_natural
  have h1 := LinearMap.congr_fun (congrFun (congrArg Subtype.val h) M) w
  change M.ρ _ w = _ at h1
  rw [hE, Subalgebra.coe_algebraMap, Pi.algebraMap_apply,
    Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply] at h1
  refine hv ?_
  have h2 := mem_weightPiece.1 hwv (Finsupp.single () 1)
  have h3 := mem_weightPiece.1 (Submodule.smul_mem _ c hww) (Finsupp.single () 1)
  rw [← h1, h2] at h3
  rw [← sub_eq_zero, ← sub_smul, smul_eq_zero] at h3
  refine h3.resolve_left ?_
  simp [CartanDatum.weight, CartanDatum.rankOne, two]
  norm_num

/-- Every natural number is a weight of an object: the tensor powers of the natural
representation. -/
theorem exists_weight (n : ℕ) :
    ∃ (M : OIntRep (CartanDatum.rankOne 1 Nat.one_pos) two) (v : M.V),
      v ≠ 0 ∧ v ∈ M.weightPiece fun _ => (n : ℤ) := by
  induction n with
  | zero =>
    obtain ⟨V, u, -, hu, -, -, -, -⟩ := exists_natural
    refine ⟨unit, (1 : ℚ), (one_ne_zero : (1 : ℚ) ≠ 0), mem_weightPiece.2 fun μ => ?_⟩
    refine (unit_apply () μ (1 : ℚ)).2.2.trans ?_
    have h0 : (CartanDatum.rankOne 1 Nat.one_pos).weight (fun _ => ((0 : ℕ) : ℤ)) = 0 :=
      Finsupp.addHom_ext fun i n => by simp [CartanDatum.weight]
    rw [h0, AddMonoidHom.zero_apply, zpow_zero, Units.val_one]
    exact (one_mul (1 : ℚ)).symm
  | succ n ih =>
    obtain ⟨M, v, hv0, hv⟩ := ih
    obtain ⟨V, u, -, hu0, -, hu, -, -⟩ := exists_natural
    refine ⟨M.tensor V, v ⊗ₜ[ℚ] u, ?_, mem_weightPiece.2 fun μ => ?_⟩
    · exact tmul_ne_zero hv0 hu0
    · exact (tensor_weight M V hv hu μ).trans (by rw [Nat.cast_succ]; rfl)

/-- The completion is strictly bigger than `U`: the scalars on the weight spaces are not all
actions of elements of `U_q(𝔰𝔩₂)`, of which there are countably many at `q = 2` over `ℚ`. -/
theorem ofUq_not_surjective :
    ¬ Function.Surjective (ofUq (CartanDatum.rankOne 1 Nat.one_pos) two) := by
  intro h
  have : Countable (Unit →₀ ℤ) := DFunLike.coe_injective.countable
  have : Countable (Uq ℚ two (RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos))) :=
    countable_uq
  have : Countable (completion (CartanDatum.rankOne 1 Nat.one_pos) two) := h.countable
  refine not_countable_sequences ?_
  refine Function.Injective.countable (f := fun f : ℕ → Bool =>
    diagonal (CartanDatum.rankOne 1 Nat.one_pos) two fun x => if f (x ()).toNat then 1 else 0)
    fun f g hfg => funext fun n => ?_
  obtain ⟨M, v, hv0, hv⟩ := exists_weight n
  have h1 : diag M _ v = diag M _ v :=
    LinearMap.congr_fun (congrFun (congrArg Subtype.val hfg) M) v
  rw [diag_apply _ hv, diag_apply _ hv, Int.toNat_natCast] at h1
  have h2 := smul_left_injective ℚ hv0 h1
  cases hf : f n <;> cases hg : g n <;> simp [hf, hg] at h2 ⊢

/-- **Example.**  The square of the source's `κ`, `v ⊗ w ↦ q ^ (2 (μ, ν)) • v ⊗ w` on vectors of
weights `μ` and `ν`, is not a finite sum of products `f ⊗ g` with `f` and `g` in the completion: its
values on the weights `0, …, n` form a Vandermonde matrix. -/
theorem exists_completionTwo_ne_sum :
    ∃ X : completionTwo (CartanDatum.rankOne 1 Nat.one_pos) two,
      (∀ (M N : OIntRep (CartanDatum.rankOne 1 Nat.one_pos) two) (x y : Unit → ℤ),
        ∀ v ∈ M.weightPiece x, ∀ w ∈ N.weightPiece y,
          X.1 M N (v ⊗ₜ[ℚ] w) = (2 : ℚ) ^ (x () * y ()) • (v ⊗ₜ[ℚ] w)) ∧
      ∀ (n : ℕ) (f g : Fin n → completion (CartanDatum.rankOne 1 Nat.one_pos) two),
        X.1 ≠ fun M N => ∑ i, TensorProduct.map ((f i).1 M) ((g i).1 N) := by
  obtain ⟨X, hX, -⟩ := existsUnique_kappa (C := CartanDatum.rankOne 1 Nat.one_pos) (q := two)
    fun x y => (2 : ℚ) ^ (x () * y ())
  refine ⟨X, hX, fun n f g h => ?_⟩
  choose M v hv0 hv using exists_weight
  choose φ hφ using fun i => Module.Projective.exists_dual_eq_one ℚ (hv0 i)
  have e : (Matrix.of fun (i : Fin (n + 1)) k => φ i ((f k).1 (M i) (v i))) *
      (Matrix.of fun k (j : Fin (n + 1)) => φ j ((g k).1 (M j) (v j))) =
      Matrix.vandermonde fun i : Fin (n + 1) => (2 : ℚ) ^ (i : ℕ) := by
    ext i j
    have := congrArg (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map (φ i) (φ j))
      ((hX (M i) (M j) _ _ _ (hv i) _ (hv j)).symm.trans
        (LinearMap.congr_fun (congrFun₂ h (M i) (M j)) _))
    simp [hφ, LinearMap.sum_apply] at this
    simp [Matrix.mul_apply, Matrix.vandermonde_apply, ← this, ← pow_mul]
    norm_cast
  have hr := (Matrix.rank_of_det_ne_zero (Matrix.det_vandermonde_ne_zero_iff.2
    fun (i j : Fin (n + 1)) (hij : (2 : ℚ) ^ (i : ℕ) = 2 ^ (j : ℕ)) =>
      Fin.ext (pow_right_injective₀ two_pos (by norm_num) hij))).symm
  rw [← e, Fintype.card_fin] at hr
  exact absurd (hr.trans_le ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)))
    n.lt_succ_self.not_ge

end Natural

end QuantumGroup.IntegrableRepSanity
