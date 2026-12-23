import Canon.Other.Proofs.Lemmas.QuantumGroup.IdempotentedOfModule
import Canon.Other.Proofs.Lemmas.QuantumGroup.IdempotentedTriangular
import Canon.Other.Proofs.Lemmas.QuantumGroup.Serre
import Canon.Other.Proofs.Lemmas.QuantumGroup.Triangular.Model

/-!
# Sorted words are as free as `f ⊗ f` in `U̇ 1_λ`

On the model of the triangular decomposition over the root lattice, translations of the lattice
commute with the operators. Identifying translates through a character of the lattice gives a
linear map on `U̇ 1_λ` that sends `F_u E_v 1_λ` to `θ_u ⊗ θ_v`.

## Main statements

* `Canon.RootDatum.exists_sortedRetraction`: such a map exists.
-/

noncomputable section

open Finsupp TensorProduct

namespace Canon

namespace RootDatum

open TriangularModel

variable {I : Type*} {D : CartanDatum I}

section model

variable (D) in
/-- The scalar `q_i ^ ⟨h_i, γ⟩` of a point of the root lattice. -/
def latticeScalar (γ : I →₀ ℤ) (i : I) : RatFunc ℚ :=
  ((qVar ^ ((D.d i : ℤ) * D.rootLattice.coroot i γ) : (RatFunc ℚ)ˣ) : RatFunc ℚ)

lemma latticeScalar_add (γ δ : I →₀ ℤ) (i : I) :
    latticeScalar D (γ + δ) i = latticeScalar D γ i * latticeScalar D δ i := by
  simp [latticeScalar, mul_add, zpow_add]

variable (D) in
/-- The automorphism of `U⁺` by the scalars of a point of the lattice. -/
def posTwist (γ : I →₀ ℤ) : Pos D qVar →ₐ[RatFunc ℚ] Pos D qVar :=
  RingQuot.liftAlgHom (RatFunc ℚ)
    ⟨FreeAlgebra.lift (RatFunc ℚ) fun i => latticeScalar D γ i • theta D qVar i, fun a b h => by
      obtain ⟨i, j, hij, rfl, rfl⟩ := h
      simp [CartanDatum.map_quantumSerre, D.quantumSerre_smul_family,
        TriangularModel.quantumSerre_theta qVar hij]⟩

@[simp] lemma posTwist_theta (γ : I →₀ ℤ) (i : I) :
    posTwist D γ (theta D qVar i) = latticeScalar D γ i • theta D qVar i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply (RatFunc ℚ) _ _ _).trans (by simp)

variable (D) in
/-- The identification of `U⁺` with `f`. -/
def posToNegativeHalf : Pos D qVar →ₐ[RatFunc ℚ] NegativeHalf D :=
  RingQuot.liftAlgHom (RatFunc ℚ)
    ⟨FreeAlgebra.lift (RatFunc ℚ) (NegativeHalf.theta (D := D)), fun a b h => by
      obtain ⟨i, j, hij, rfl, rfl⟩ := h
      simp [CartanDatum.map_quantumSerre, NegativeHalf.quantumSerre_theta hij]⟩

@[simp] lemma posToNegativeHalf_theta (i : I) :
    posToNegativeHalf D (theta D qVar i) = NegativeHalf.theta i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply (RatFunc ℚ) _ _ _).trans (by simp)

lemma posAlgHom_ext {A : Type*} [Semiring A] [Algebra (RatFunc ℚ) A]
    {φ ψ : Pos D qVar →ₐ[RatFunc ℚ] A} (h : ∀ i, φ (theta D qVar i) = ψ (theta D qVar i)) :
    φ = ψ :=
  RingQuot.ringQuot_ext' (RatFunc ℚ) φ ψ (FreeAlgebra.hom_ext (funext h))

lemma posTwist_zero : posTwist D (0 : I →₀ ℤ) = AlgHom.id _ _ :=
  posAlgHom_ext fun i => by simp [latticeScalar]

lemma posTwist_posTwist (γ δ : I →₀ ℤ) (y : Pos D qVar) :
    posTwist D γ (posTwist D δ y) = posTwist D (γ + δ) y :=
  AlgHom.congr_fun (φ₁ := (posTwist D γ).comp (posTwist D δ))
    (posAlgHom_ext fun i => by
      simp [smul_smul, latticeScalar_add, mul_comm]) y

variable (D) in
/-- The operators of the model over the root lattice. -/
abbrev LatticeModel : Type _ := Carrier D.rootLattice qVar

/-- Translation of the model by `μ`. -/
def translate (μ : I →₀ ℤ) : LatticeModel D →ₗ[RatFunc ℚ] LatticeModel D :=
  lsum (RatFunc ℚ) fun t => lsingle (t.1, t.2 + μ) ∘ₗ (posTwist D (-μ)).toLinearMap

@[simp] lemma translate_single (μ : I →₀ ℤ) (w : List I) (γ : I →₀ ℤ) (y : Pos D qVar) :
    translate μ (single (w, γ) y : LatticeModel D) = single (w, γ + μ) (posTwist D (-μ) y) := by
  simp [translate]

lemma translate_opF (μ : I →₀ ℤ) (i : I) (z : LatticeModel D) :
    translate μ (opF D.rootLattice qVar i z) = opF D.rootLattice qVar i (translate μ z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single t y => obtain ⟨w, γ⟩ := t; simp

lemma translate_opK (μ ν : I →₀ ℤ) (z : LatticeModel D) :
    translate μ (opK D.rootLattice qVar ν z) = opK D.rootLattice qVar ν (translate μ z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single t y => obtain ⟨w, γ⟩ := t; simp [add_assoc]

lemma translate_opE (μ : I →₀ ℤ) (i : I) (z : LatticeModel D) :
    translate μ (opE D.rootLattice qVar i z) = opE D.rootLattice qVar i (translate μ z) := by
  classical
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single t y =>
    obtain ⟨w, γ⟩ := t
    induction w generalizing γ y with
    | nil =>
      rw [opE_nil, map_smul, translate_single, translate_single, opE_nil, map_mul, posTwist_theta,
        smul_mul_assoc, ← Finsupp.smul_single, smul_smul, latticeScalar, ← Units.val_mul,
        ← zpow_add]
      congr 3
      rw [map_neg, map_add]
      ring
    | cons j w ih =>
      rw [← opF_single, translate_opF, opE_opF, opE_opF, map_add, translate_opF, ih]
      split_ifs <;> simp [add_assoc]

lemma translate_opFWord (μ : I →₀ ℤ) (w : List I) (z : LatticeModel D) :
    translate μ (opFWord D.rootLattice qVar w z) =
      opFWord D.rootLattice qVar w (translate μ z) := by
  induction w with
  | nil => rfl
  | cons l w ih => simp [translate_opF, ih]

lemma translate_preserves (μ : I →₀ ℤ) :
    serreSpan D.rootLattice qVar ≤
      (serreSpan D.rootLattice qVar).comap (translate (D := D) μ) :=
  serreSpan_le_comap fun w i j z h => by
    rw [translate_opFWord]
    have hc : ∀ (l : I), Commute (translate (D := D) μ) (opF D.rootLattice qVar l) := fun l =>
      LinearMap.ext fun x => translate_opF μ l x
    have h' : Commute (translate (D := D) μ) (D.quantumSerre qVar (opF D.rootLattice qVar) i j) :=
      Commute.sum_right _ _ _ fun s _ =>
        ((((hc i).pow_right _).mul_right (hc j)).mul_right ((hc i).pow_right _)).smul_right _
    rw [← Module.End.mul_apply (translate (D := D) μ), h'.eq, Module.End.mul_apply]
    exact serre_mem h _

variable (D) in
/-- The representation of the quantum group of the root lattice on the model. -/
abbrev latticeRepr := repr D.rootLattice (qVar : (RatFunc ℚ)ˣ)

/-- Translations commute with the representation. -/
lemma commute_translate (μ : I →₀ ℤ) (x : QuantumGroup D.rootLattice qVar) :
    Commute (onQuotient D.rootLattice qVar (translate (D := D) μ) (translate_preserves μ))
      (latticeRepr D x) := by
  let C := Subalgebra.centralizer (RatFunc ℚ)
    {onQuotient D.rootLattice qVar (translate (D := D) μ) (translate_preserves μ)}
  suffices h : ∀ T ∈ (Set.range fun i => latticeRepr D (QuantumGroup.E i)) ∪
      (Set.range fun i => latticeRepr D (QuantumGroup.F i)) ∪
      (Set.range fun γ => latticeRepr D (QuantumGroup.K γ)), T ∈ C by
    have hx : latticeRepr D x ∈ C := by
      obtain ⟨a, rfl⟩ : ∃ a, QuantumGroup.mk D.rootLattice qVar a = x :=
        RingQuot.mkAlgHom_surjective (RatFunc ℚ) _ x
      induction a using FreeAlgebra.induction with
      | grade0 r => exact (AlgHom.commutes ((latticeRepr D).comp
          (QuantumGroup.mk D.rootLattice qVar)) r).symm ▸ C.algebraMap_mem r
      | grade1 s =>
        rcases s with i | i | γ
        exacts [h _ (.inl (.inl ⟨i, rfl⟩)), h _ (.inl (.inr ⟨i, rfl⟩)), h _ (.inr ⟨γ, rfl⟩)]
      | mul a b ha hb => rw [map_mul, map_mul]; exact C.mul_mem ha hb
      | add a b ha hb => rw [map_add, map_add]; exact C.add_mem ha hb
    exact Subalgebra.mem_centralizer_iff _ |>.1 hx _ rfl
  intro T hT
  refine (Subalgebra.mem_centralizer_iff _).2 fun S hS => ?_
  rw [Set.mem_singleton_iff.1 hS]
  refine Submodule.linearMap_qext _ (LinearMap.ext fun z => ?_)
  rcases hT with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨γ, rfl⟩ <;>
    simp [translate_opE, translate_opF, translate_opK]

end model

variable {X : Type*} [AddCommGroup X] (R : RootDatum D X) (lam : X)

/-- The character `α_i ↦ q_i ^ ⟨h_i, λ⟩` of the root lattice, by its exponent. -/
def weightExp : (I →₀ ℤ) →ₗ[ℤ] ℤ :=
  linearCombination ℤ fun i => (D.d i : ℤ) * R.coroot i lam

/-- The value of the character. -/
def weightChar (γ : I →₀ ℤ) : RatFunc ℚ :=
  ((qVar ^ R.weightExp lam γ : (RatFunc ℚ)ˣ) : RatFunc ℚ)

lemma weightChar_add (γ δ : I →₀ ℤ) :
    R.weightChar lam (γ + δ) = R.weightChar lam γ * R.weightChar lam δ := by
  simp [weightChar, zpow_add]

/-- The model, with translations identified through the character. -/
def modelToTensor : LatticeModel D →ₗ[RatFunc ℚ] NegativeHalf D ⊗[RatFunc ℚ] NegativeHalf D :=
  lsum (RatFunc ℚ) fun t => R.weightChar lam t.2 •
    (TensorProduct.mk (RatFunc ℚ) _ _ (t.1.map NegativeHalf.theta).prod ∘ₗ
      (posToNegativeHalf D).toLinearMap ∘ₗ (posTwist D t.2).toLinearMap)

@[simp] lemma modelToTensor_single (w : List I) (γ : I →₀ ℤ) (y : Pos D qVar) :
    R.modelToTensor lam (single (w, γ) y) = R.weightChar lam γ •
      (w.map NegativeHalf.theta).prod ⊗ₜ[RatFunc ℚ] posToNegativeHalf D (posTwist D γ y) := by
  simp [modelToTensor]

lemma modelToTensor_opF (i : I) (z : LatticeModel D) :
    R.modelToTensor lam (opF D.rootLattice qVar i z) =
      (LinearMap.mulLeft (RatFunc ℚ) (NegativeHalf.theta i)).rTensor (NegativeHalf D)
        (R.modelToTensor lam z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single t y => obtain ⟨w, γ⟩ := t; simp

lemma serreSpan_le_ker_modelToTensor :
    serreSpan D.rootLattice qVar ≤ LinearMap.ker (R.modelToTensor lam) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨w, i, j, z, hij, rfl⟩
  simp only [SetLike.mem_coe, LinearMap.mem_ker]
  induction w with
  | cons l w ih => rw [opFWord_cons, modelToTensor_opF, ih, map_zero]
  | nil =>
    let ρ : NegativeHalf D →ₐ[RatFunc ℚ]
        Module.End (RatFunc ℚ) (NegativeHalf D ⊗[RatFunc ℚ] NegativeHalf D) :=
      (Module.End.rTensorAlgHom (RatFunc ℚ) (NegativeHalf D) (NegativeHalf D)).comp
        (Algebra.lmul (RatFunc ℚ) (NegativeHalf D))
    have hp : ∀ (l : I) (m : ℕ) (y : LatticeModel D),
        R.modelToTensor lam ((opF D.rootLattice qVar l ^ m) y) =
          ρ (NegativeHalf.theta l ^ m) (R.modelToTensor lam y) := by
      intro l m y
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', Module.End.mul_apply, modelToTensor_opF, ih, pow_succ', map_mul,
          Module.End.mul_apply]
        rfl
    have h1 : ∀ (l : I) (y : LatticeModel D), R.modelToTensor lam (opF D.rootLattice qVar l y) =
        ρ (NegativeHalf.theta l) (R.modelToTensor lam y) := fun l y => R.modelToTensor_opF lam l y
    have h : R.modelToTensor lam (D.quantumSerre qVar (opF D.rootLattice qVar) i j z) =
        ρ (D.quantumSerre qVar (NegativeHalf.theta (D := D)) i j) (R.modelToTensor lam z) := by
      simp only [CartanDatum.quantumSerre, LinearMap.sum_apply, map_sum, LinearMap.smul_apply,
        map_smul, map_mul, Module.End.mul_apply, hp, h1]
    rw [opFWord_nil, h, NegativeHalf.quantumSerre_theta hij, map_zero, LinearMap.zero_apply]

/-- The functional on the quantum group: apply to the base vector and identify translations. -/
def tensorValue :
    QuantumGroup D.rootLattice qVar →ₗ[RatFunc ℚ] NegativeHalf D ⊗[RatFunc ℚ] NegativeHalf D :=
  (serreSpan D.rootLattice qVar).liftQ (R.modelToTensor lam)
      (R.serreSpan_le_ker_modelToTensor lam) ∘ₗ
    LinearMap.applyₗ (Submodule.Quotient.mk (single (([] : List I), (0 : I →₀ ℤ)) 1)) ∘ₗ
      (latticeRepr D).toLinearMap

lemma tensorValue_apply (x : QuantumGroup D.rootLattice qVar) :
    R.tensorValue lam x = (serreSpan D.rootLattice qVar).liftQ (R.modelToTensor lam)
      (R.serreSpan_le_ker_modelToTensor lam)
      (latticeRepr D x (Submodule.Quotient.mk (single (([] : List I), (0 : I →₀ ℤ)) 1))) :=
  rfl

/-- `K μ` acts on the right through the character. -/
lemma tensorValue_mul_K (x : QuantumGroup D.rootLattice qVar) (μ : I →₀ ℤ) :
    R.tensorValue lam (x * QuantumGroup.K μ) = R.weightChar lam μ • R.tensorValue lam x := by
  simp only [tensorValue_apply, map_mul, Module.End.mul_apply, repr_K_mk]
  have e : opK D.rootLattice qVar μ (single (([] : List I), (0 : I →₀ ℤ)) (1 : Pos D qVar)) =
      translate μ (single (([] : List I), (0 : I →₀ ℤ)) 1) := by simp [wordExp]
  have h := DFunLike.congr_fun (commute_translate μ x).eq
    (Submodule.Quotient.mk (single (([] : List I), (0 : I →₀ ℤ)) 1))
  rw [Module.End.mul_apply, Module.End.mul_apply, onQuotient_mk] at h
  rw [e, ← h]
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (latticeRepr D x
    (Submodule.Quotient.mk (single (([] : List I), (0 : I →₀ ℤ)) 1)))
  rw [← hy, onQuotient_mk, Submodule.liftQ_apply, Submodule.liftQ_apply]
  clear hy
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb, smul_add]
  | single t y =>
    obtain ⟨w, γ⟩ := t
    simp [posTwist_posTwist, weightChar_add, smul_smul, mul_comm]

/-- The value on a sorted monomial. -/
lemma tensorValue_sorted (u v : List I) :
    R.tensorValue lam ((u.map QuantumGroup.F).prod * (v.map QuantumGroup.E).prod) =
      (u.map NegativeHalf.theta).prod ⊗ₜ (v.map NegativeHalf.theta).prod := by
  have hv : latticeRepr D (v.map QuantumGroup.E).prod
      (Submodule.Quotient.mk (single (([] : List I), (0 : I →₀ ℤ)) 1)) =
      Submodule.Quotient.mk (single (([] : List I), (0 : I →₀ ℤ)) (v.map (theta D qVar)).prod) := by
    induction v with
    | nil => simp
    | cons i v ih => simp [Module.End.mul_apply, ih]
  have hu : ∀ y, latticeRepr D (u.map QuantumGroup.F).prod
      (Submodule.Quotient.mk (single (([] : List I), (0 : I →₀ ℤ)) y)) =
      Submodule.Quotient.mk (single (u, (0 : I →₀ ℤ)) y) := fun y => by
    induction u with
    | nil => simp
    | cons i u ih => simp [Module.End.mul_apply, ih]
  rw [tensorValue_apply, map_mul, Module.End.mul_apply, hv, hu, Submodule.liftQ_apply,
    modelToTensor_single, posTwist_zero]
  simp [weightChar, map_list_prod, Function.comp_def]

/-- The left ideal of the elements all of whose left multiples have value zero. -/
def valueIdeal : Submodule (RatFunc ℚ) (QuantumGroup D.rootLattice qVar) where
  carrier := {x | ∀ y, R.tensorValue lam (y * x) = 0}
  add_mem' ha hb y := by simp [mul_add, ha y, hb y]
  zero_mem' y := by simp
  smul_mem' c x hx y := by simp [hx y]

/-- Left multiplication on the quotient by the left ideal. -/
def valueAction : QuantumGroup D.rootLattice qVar →ₐ[RatFunc ℚ]
    Module.End (RatFunc ℚ) (QuantumGroup D.rootLattice qVar ⧸ R.valueIdeal lam) :=
  AlgHom.ofLinearMap
    { toFun := fun z => Submodule.mapQ _ _ (LinearMap.mulLeft (RatFunc ℚ) z)
        fun x hx y => by simpa [mul_assoc] using hx (y * z)
      map_add' := fun a b => Submodule.linearMap_qext _ (LinearMap.ext fun y =>
        congrArg Submodule.Quotient.mk (add_mul a b y))
      map_smul' := fun c a => Submodule.linearMap_qext _ (LinearMap.ext fun y =>
        congrArg Submodule.Quotient.mk (smul_mul_assoc c a y)) }
    (Submodule.linearMap_qext _ (LinearMap.ext fun y => by simp))
    fun a b => Submodule.linearMap_qext _ (LinearMap.ext fun y =>
      congrArg Submodule.Quotient.mk (mul_assoc a b y))

lemma valueAction_mk (z x : QuantumGroup D.rootLattice qVar) :
    R.valueAction lam z (Submodule.Quotient.mk x) = Submodule.Quotient.mk (z * x) := rfl

lemma one_mem_kEigenspace :
    (Submodule.Quotient.mk (1 : QuantumGroup D.rootLattice qVar) :
        QuantumGroup D.rootLattice qVar ⧸ R.valueIdeal lam) ∈
      R.kEigenspace (R.valueAction lam) lam := by
  rw [mem_kEigenspace]
  intro i
  rw [valueAction_mk, mul_one, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
  intro y
  rw [mul_sub, map_sub, mul_smul_comm, mul_one, map_smul, QuantumGroup.Ki_eq, tensorValue_mul_K,
    sub_eq_zero]
  congr 1
  simp [weightChar, weightExp, CartanDatum.rootLattice, zpow_mul]

/-- There is a linear map on `U̇ 1_λ` that sends `F_u E_v 1_λ` to `θ_u ⊗ θ_v`. -/
theorem exists_sortedRetraction :
    ∃ Φ : FreeWord I ⧸ R.relationSpan lam →ₗ[RatFunc ℚ]
        NegativeHalf D ⊗[RatFunc ℚ] NegativeHalf D,
      ∀ u v : List I, Φ (R.residue lam (word (u.map SignedIndex.neg ++ v.map SignedIndex.pos))) =
        (u.map NegativeHalf.theta).prod ⊗ₜ (v.map NegativeHalf.theta).prod := by
  let A := R.ofModule (R.valueAction lam)
  let e := (R.valueIdeal lam).liftQ (R.tensorValue lam) fun x hx => by simpa using hx 1
  refine ⟨Submodule.liftQ _ (e ∘ₗ LinearMap.applyₗ (Submodule.Quotient.mk 1) ∘ₗ
    (evalWord A.op).toLinearMap) fun x hx => ?_, fun u v => ?_⟩
  · simp only [LinearMap.mem_ker, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      LinearMap.applyₗ_apply_apply]
    rw [A.eval_eq_zero hx (R.one_mem_kEigenspace lam), map_zero]
  · have key : ∀ w : SignedSequence I,
        ((w.map A.op).prod) (Submodule.Quotient.mk 1) =
          Submodule.Quotient.mk ((w.map fun s => match s with
            | .pos i => QuantumGroup.E i
            | .neg i => QuantumGroup.F i).prod) := by
      intro w
      induction w with
      | nil => rfl
      | cons s w ih =>
        rw [List.map_cons, List.prod_cons, Module.End.mul_apply, ih, List.map_cons, List.prod_cons]
        cases s <;> rfl
    show e (evalWord A.op (word _) (Submodule.Quotient.mk 1)) = _
    rw [evalWord_word, key, Submodule.liftQ_apply]
    simpa [Function.comp_def] using R.tensorValue_sorted lam u v

end RootDatum

end Canon

end
