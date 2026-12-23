import Canon.RepresentationTheory.Soergel.TypeA.QuotientRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace SoergelTypeA.QuotientRingSanity

open MvPolynomial TensorProduct

variable {n : ℕ}

/-- Value: through layer `i` the variable `x_j` acts as the class of `x_{i,j}`. -/
theorem layer_X (w : List (Fin n)) (i : Fin (w.length + 1)) (j : Fin (n + 1)) :
    layer w i (X j) = Ideal.Quotient.mk (tensorIdeal w) (X (i, j)) := by
  simp [layer]

/-- Across the wide edge of layer `i` the sum of the two variables at its position is the same
seen from below and from above. -/
theorem layer_succ_add (w : List (Fin n)) (i : Fin w.length) :
    layer w i.succ (X (w.get i).castSucc + X (w.get i).succ) =
      layer w i.castSucc (X (w.get i).castSucc + X (w.get i).succ) := by
  rw [map_add, map_add, layer_X, layer_X, layer_X, layer_X, ← map_add, ← map_add,
    Ideal.Quotient.eq]
  refine Ideal.subset_span ⟨i, Or.inl ?_⟩
  ring

/-- Across the wide edge of layer `i` the product of the two variables at its position is the
same seen from below and from above. -/
theorem layer_succ_mul (w : List (Fin n)) (i : Fin w.length) :
    layer w i.succ (X (w.get i).castSucc * X (w.get i).succ) =
      layer w i.castSucc (X (w.get i).castSucc * X (w.get i).succ) := by
  rw [map_mul, map_mul, layer_X, layer_X, layer_X, layer_X, ← map_mul, ← map_mul,
    Ideal.Quotient.eq]
  exact Ideal.subset_span ⟨i, Or.inr (Or.inl rfl)⟩

/-- A strand away from the wide edge of layer `i` carries the same variable below and above. -/
theorem layer_succ_of_ne (w : List (Fin n)) (i : Fin w.length) (j : Fin (n + 1))
    (h₁ : j ≠ (w.get i).castSucc) (h₂ : j ≠ (w.get i).succ) :
    layer w i.succ (X j) = layer w i.castSucc (X j) := by
  rw [layer_X, layer_X, Ideal.Quotient.eq]
  exact Ideal.subset_span ⟨i, Or.inr (Or.inr ⟨j, h₁, h₂, rfl⟩)⟩

/-- Degenerate case: for the empty word the ideal is zero. -/
theorem tensorIdeal_nil : tensorIdeal ([] : List (Fin n)) = ⊥ := by
  refine (Ideal.span_eq_bot).2 ?_
  rintro p ⟨i, -⟩
  exact i.elim0

/-- Degenerate case: with no wide edge the single layer identifies the polynomial ring in the
strand variables with the quotient ring. -/
theorem layer_nil_bijective : Function.Bijective (layer ([] : List (Fin n)) 0) := by
  have hr : Function.Bijective (rename fun j : Fin (n + 1) ↦ ((0 : Fin 1), j) :
      MvPolynomial (Fin (n + 1)) ℚ → MvPolynomial (Fin 1 × Fin (n + 1)) ℚ) := by
    exact ⟨rename_injective _ fun a b h => (Prod.ext_iff.1 h).2,
      rename_surjective _ fun p => ⟨p.2, Prod.ext (Subsingleton.elim _ _) rfl⟩⟩
  have hq : Function.Bijective (Ideal.Quotient.mk (tensorIdeal ([] : List (Fin n)))) := by
    rw [tensorIdeal_nil]
    exact (RingEquiv.quotientBot _).symm.bijective
  exact hq.comp hr

/-- The word with one wide edge on two strands: `m = 2`, `r = 1`. -/
abbrev one : List (Fin 1) := [0]

/-- The evaluation `x_{0,1} ↦ 0`, `x_{0,2} ↦ 1`, `x_{1,1} ↦ 1`, `x_{1,2} ↦ 0`, which exchanges
the two strands across the wide edge, kills the ideal of the word `one`. -/
noncomputable def swapEval : TensorRing one →+* ℚ :=
  Ideal.Quotient.lift (tensorIdeal one)
    (eval fun p : Fin 2 × Fin 2 => if p.1 = p.2 then (0 : ℚ) else 1) (by
      intro p hp
      refine Submodule.span_induction (p := fun q _ => eval _ q = 0) ?_ (map_zero _)
        (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
        (fun a b _ hb => by rw [smul_eq_mul, map_mul, hb, mul_zero]) hp
      rintro q ⟨i, h | h | ⟨j, h₁, h₂, -⟩⟩
      · fin_cases i
        subst h
        simp
      · fin_cases i
        subst h
        simp
      · fin_cases i
        fin_cases j <;> simp at h₁ h₂)

/-- Non-example: on two strands with one wide edge the variable `x_1` does not act in the same
way through the two layers, so the quotient is not the polynomial ring of one layer. -/
theorem layer_one_ne : layer one 1 (X 0) ≠ layer one 0 (X 0) := by
  intro h
  have h1 := congrArg swapEval h
  rw [layer_X, layer_X] at h1
  simp [swapEval] at h1

/-- The evaluation `x_{0,1}, x_{1,1} ↦ 0`, `x_{0,2}, x_{1,2} ↦ 1`, which keeps the two strands in
place across the wide edge, kills the ideal of the word `one`. -/
noncomputable def keepEval : TensorRing one →+* ℚ :=
  Ideal.Quotient.lift (tensorIdeal one)
    (eval fun p : Fin 2 × Fin 2 => if p.2 = 0 then (0 : ℚ) else 1) (by
      intro p hp
      refine Submodule.span_induction (p := fun q _ => eval _ q = 0) ?_ (map_zero _)
        (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
        (fun a b _ hb => by rw [smul_eq_mul, map_mul, hb, mul_zero]) hp
      rintro q ⟨i, h | h | ⟨j, h₁, h₂, -⟩⟩
      · fin_cases i
        subst h
        simp
      · fin_cases i
        subst h
        simp
      · fin_cases i
        fin_cases j <;> simp at h₁ h₂)

/-- Non-example: the wide edge does not exchange the two strands either: `x_1` seen from above is
not `x_2` seen from below, so the quotient is not the polynomial ring twisted by the
transposition. -/
theorem layer_one_ne_swap : layer one 1 (X 0) ≠ layer one 0 (X 1) := by
  intro h
  have h1 := congrArg keepEval h
  rw [layer_X, layer_X] at h1
  simp [keepEval] at h1

/-- The word `s_1 s_2` on three strands: `m = 3`, `r = 2`, the first wide edge at positions
`1, 2` and the second at positions `2, 3`. -/
abbrev two : List (Fin 2) := [0, 1]

/-- The values `x_{0,·} = (0, 1, 2)`, `x_{1,·} = (1, 0, 2)`, `x_{2,·} = (1, 2, 0)`: the strands
are exchanged at positions `1, 2` across the first wide edge and at `2, 3` across the second. -/
def braidValue (p : Fin 3 × Fin 3) : ℚ :=
  if p.1 = 0 then (if p.2 = 0 then 0 else if p.2 = 1 then 1 else 2)
  else if p.1 = 1 then (if p.2 = 0 then 1 else if p.2 = 1 then 0 else 2)
  else (if p.2 = 0 then 1 else if p.2 = 1 then 2 else 0)

/-- The evaluation at `braidValue` kills the ideal of the word `two`. -/
noncomputable def braidEval : TensorRing two →+* ℚ :=
  Ideal.Quotient.lift (tensorIdeal two) (eval braidValue) (by
    intro p hp
    refine Submodule.span_induction (p := fun q _ => eval _ q = 0) ?_ (map_zero _)
      (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
      (fun a b _ hb => by rw [smul_eq_mul, map_mul, hb, mul_zero]) hp
    rintro q ⟨i, h | h | ⟨j, h₁, h₂, h⟩⟩
    · fin_cases i <;> subst h <;> simp [braidValue]
    · fin_cases i <;> subst h <;> simp [braidValue]
    · fin_cases i <;> fin_cases j <;> first
        | (exfalso; revert h₁ h₂; decide)
        | (subst h; simp [braidValue]))

/-- Three strands and two wide edges, `m = 3`, `r = 2`: the first wide edge lies between the
layers `0` and `1` and the second between the layers `1` and `2`. The third strand is away from
the first wide edge, so `x_3` acts in the same way through the layers `0` and `1`, and the first
strand is away from the second, so `x_1` acts in the same way through the layers `1` and `2`;
but `x_3` changes across the second wide edge and `x_1` across the first. -/
theorem layer_two :
    layer two 0 (X 2) = layer two 1 (X 2) ∧ layer two 1 (X 0) = layer two 2 (X 0) ∧
      layer two 1 (X 2) ≠ layer two 2 (X 2) ∧ layer two 0 (X 0) ≠ layer two 1 (X 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (layer_succ_of_ne two ⟨0, by decide⟩ 2 (by decide) (by decide)).symm
  · exact (layer_succ_of_ne two ⟨1, by decide⟩ 0 (by decide) (by decide)).symm
  · intro h
    have h1 := congrArg braidEval h
    rw [layer_X, layer_X] at h1
    simp [braidEval, braidValue] at h1
  · intro h
    have h1 := congrArg braidEval h
    rw [layer_X, layer_X] at h1
    simp [braidEval, braidValue] at h1

/-- The first elementary symmetric polynomial in two variables. -/
theorem esymm_two_one : esymm (Fin 2) ℚ 1 = X 0 + X 1 := by
  rw [esymm_one, Fin.sum_univ_two]

/-- The second elementary symmetric polynomial in two variables. -/
theorem esymm_two_two : esymm (Fin 2) ℚ 2 = X 0 * X 1 := by
  have h : Finset.powersetCard 2 (Finset.univ : Finset (Fin 2)) = {Finset.univ} :=
    Finset.powersetCard_self _
  rw [esymm, h, Finset.sum_singleton, Fin.prod_univ_two]

/-- Across the wide edge of the word `one` a symmetric polynomial in the two strand variables acts
in the same way through the two layers. -/
theorem layer_one_of_isSymmetric (p : MvPolynomial (Fin 2) ℚ) (hp : p.IsSymmetric) :
    layer one 1 p = layer one 0 p := by
  obtain ⟨q, hq⟩ := esymmAlgHom_surjective (σ := Fin 2) ℚ (n := 2) (by simp) ⟨p, hp⟩
  have hp' : p = aeval (fun i : Fin 2 => esymm (Fin 2) ℚ (i + 1)) q := by
    have h := congrArg Subtype.val hq
    rw [esymmAlgHom_apply] at h
    exact h.symm
  have h1 : layer one 1 (esymm (Fin 2) ℚ 1) = layer one 0 (esymm (Fin 2) ℚ 1) := by
    rw [esymm_two_one]
    exact layer_succ_add one 0
  have h2 : layer one 1 (esymm (Fin 2) ℚ 2) = layer one 0 (esymm (Fin 2) ℚ 2) := by
    rw [esymm_two_two]
    exact layer_succ_mul one 0
  rw [hp', ← AlgHom.comp_apply, ← AlgHom.comp_apply, comp_aeval, comp_aeval]
  congr 2
  funext i
  fin_cases i
  · exact h1
  · exact h2

/-- The images of the variables in `R' ⊗_{R'^s} R'`: `x_{0,j} ↦ x_j ⊗ 1` (the bottom layer
is the left factor) and `x_{1,j} ↦ 1 ⊗ x_j` (the top layer is the right factor). -/
noncomputable def tensorVar (p : Fin 2 × Fin 2) :
    MvPolynomial (Fin 2) ℚ ⊗[symmetricSubalgebra (Fin 2) ℚ] MvPolynomial (Fin 2) ℚ :=
  if p.1 = 0 then X p.2 ⊗ₜ 1 else 1 ⊗ₜ X p.2

/-- A symmetric polynomial passes across the tensor sign of `R' ⊗_{R'^s} R'`. -/
theorem tmul_one_eq_one_tmul (p : MvPolynomial (Fin 2) ℚ) (hp : p.IsSymmetric) :
    p ⊗ₜ[symmetricSubalgebra (Fin 2) ℚ] (1 : MvPolynomial (Fin 2) ℚ) =
      (1 : MvPolynomial (Fin 2) ℚ) ⊗ₜ[symmetricSubalgebra (Fin 2) ℚ] p := by
  have h := TensorProduct.smul_tmul (R := symmetricSubalgebra (Fin 2) ℚ)
    (⟨p, hp⟩ : symmetricSubalgebra (Fin 2) ℚ) (1 : MvPolynomial (Fin 2) ℚ)
    (1 : MvPolynomial (Fin 2) ℚ)
  have e : (⟨p, hp⟩ : symmetricSubalgebra (Fin 2) ℚ) • (1 : MvPolynomial (Fin 2) ℚ) = p :=
    mul_one p
  rwa [e] at h

/-- The ring map `ℚ[x_{i,j}] → R' ⊗_{R'^s} R'` on the variables `tensorVar`. -/
noncomputable def toTensorAux : MvPolynomial (Fin 2 × Fin 2) ℚ →+*
    MvPolynomial (Fin 2) ℚ ⊗[symmetricSubalgebra (Fin 2) ℚ] MvPolynomial (Fin 2) ℚ :=
  eval₂Hom ((Algebra.TensorProduct.includeLeftRingHom :
    MvPolynomial (Fin 2) ℚ →+* MvPolynomial (Fin 2) ℚ ⊗[symmetricSubalgebra (Fin 2) ℚ]
      MvPolynomial (Fin 2) ℚ).comp C) tensorVar

/-- `toTensorAux` sends `x_{0,j}` to `x_j ⊗ 1`. -/
theorem toTensorAux_X_zero (j : Fin 2) : toTensorAux (X (0, j)) = X j ⊗ₜ 1 := by
  rw [toTensorAux, eval₂Hom_X', tensorVar, if_pos rfl]

/-- `toTensorAux` sends `x_{1,j}` to `1 ⊗ x_j`. -/
theorem toTensorAux_X_one (j : Fin 2) : toTensorAux (X (1, j)) = 1 ⊗ₜ X j := by
  rw [toTensorAux, eval₂Hom_X', tensorVar, if_neg (show ¬ ((1 : Fin 2), j).1 = 0 from one_ne_zero)]

/-- `toTensorAux` kills the ideal of the word `one`. -/
theorem toTensorAux_eq_zero (q : MvPolynomial (Fin 2 × Fin 2) ℚ) (hq : q ∈ tensorIdeal one) :
    toTensorAux q = 0 := by
  refine Submodule.span_induction (p := fun q _ => toTensorAux q = 0) ?_ (map_zero _)
    (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
    (fun a b _ hb => by rw [smul_eq_mul, map_mul, hb, mul_zero]) hq
  rintro q ⟨i, h | h | ⟨j, h₁, h₂, -⟩⟩
  · fin_cases i
    subst h
    have hs : (X 0 + X 1 : MvPolynomial (Fin 2) ℚ).IsSymmetric := by
      rw [← esymm_two_one]; exact esymm_isSymmetric _ _ _
    have key := tmul_one_eq_one_tmul _ hs
    rw [TensorProduct.add_tmul, TensorProduct.tmul_add] at key
    show toTensorAux (X (1, 0) + X (1, 1) - X (0, 0) - X (0, 1)) = 0
    rw [map_sub, map_sub, map_add, toTensorAux_X_one, toTensorAux_X_one, toTensorAux_X_zero,
      toTensorAux_X_zero, ← key]
    abel
  · fin_cases i
    subst h
    have hs : (X 0 * X 1 : MvPolynomial (Fin 2) ℚ).IsSymmetric := by
      rw [← esymm_two_two]; exact esymm_isSymmetric _ _ _
    have key := tmul_one_eq_one_tmul _ hs
    show toTensorAux (X (1, 0) * X (1, 1) - X (0, 0) * X (0, 1)) = 0
    rw [map_sub, map_mul, map_mul, toTensorAux_X_one, toTensorAux_X_one, toTensorAux_X_zero,
      toTensorAux_X_zero, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, ← key, sub_self]
  · fin_cases i
    fin_cases j <;> simp at h₁ h₂

/-- The ring map from the quotient ring of the word `one` to `R' ⊗_{R'^s} R'`. -/
noncomputable def toTensor : TensorRing one →+*
    MvPolynomial (Fin 2) ℚ ⊗[symmetricSubalgebra (Fin 2) ℚ] MvPolynomial (Fin 2) ℚ :=
  Ideal.Quotient.lift (tensorIdeal one) toTensorAux toTensorAux_eq_zero

/-- Through the bottom layer `toTensor` is `p ↦ p ⊗ 1`. -/
theorem toTensor_layer_zero (p : MvPolynomial (Fin 2) ℚ) :
    toTensor (layer one 0 p) = p ⊗ₜ 1 := by
  have h : (toTensor.comp (layer one 0).toRingHom) =
      (Algebra.TensorProduct.includeLeftRingHom : MvPolynomial (Fin 2) ℚ →+*
        MvPolynomial (Fin 2) ℚ ⊗[symmetricSubalgebra (Fin 2) ℚ] MvPolynomial (Fin 2) ℚ) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun j => ?_)
    · simp [toTensor, layer, toTensorAux]
    · simp [toTensor, layer, toTensorAux_X_zero]
  exact congrArg (fun f => f p) h

/-- Through the top layer `toTensor` is `p ↦ 1 ⊗ p`. -/
theorem toTensor_layer_one (p : MvPolynomial (Fin 2) ℚ) :
    toTensor (layer one 1 p) = 1 ⊗ₜ p := by
  have h : (toTensor.comp (layer one 1).toRingHom) =
      (Algebra.TensorProduct.includeRight : MvPolynomial (Fin 2) ℚ →ₐ[symmetricSubalgebra (Fin 2) ℚ]
        MvPolynomial (Fin 2) ℚ ⊗[symmetricSubalgebra (Fin 2) ℚ] MvPolynomial (Fin 2) ℚ).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun j => ?_)
    · simp [toTensor, layer, toTensorAux]
      exact tmul_one_eq_one_tmul _ (IsSymmetric.C r)
    · simp [toTensor, layer, toTensorAux_X_one]
  exact congrArg (fun f => f p) h

/-- The case `m = 2`, `r = 1` of the source: the quotient ring
`ℚ[x_{0,1}, x_{0,2}, x_{1,1}, x_{1,2}] / (x_{1,1} + x_{1,2} - x_{0,1} - x_{0,2},
x_{1,1} x_{1,2} - x_{0,1} x_{0,2})` is the Soergel bimodule `B'_1 = R' ⊗_{R'^s} R'`, the tensor
product of two copies of `R' = ℚ[x_1, x_2]` over the subalgebra of symmetric polynomials
(those invariant under exchanging `x_1` and `x_2`), by a ring isomorphism under which the bottom
layer, the left action, is the left factor and the top layer, the right action, is the right
factor. -/
theorem exists_ringEquiv_tensorRing_one :
    ∃ e : TensorRing one ≃+*
        MvPolynomial (Fin 2) ℚ ⊗[symmetricSubalgebra (Fin 2) ℚ] MvPolynomial (Fin 2) ℚ,
      (∀ p, e (layer one 0 p) = p ⊗ₜ 1) ∧ ∀ p, e (layer one 1 p) = 1 ⊗ₜ p := by
  let alg : Algebra (symmetricSubalgebra (Fin 2) ℚ) (TensorRing one) :=
    ((layer one 0).toRingHom.comp (algebraMap (symmetricSubalgebra (Fin 2) ℚ)
      (MvPolynomial (Fin 2) ℚ))).toAlgebra
  let f₀ : MvPolynomial (Fin 2) ℚ →ₐ[symmetricSubalgebra (Fin 2) ℚ] TensorRing one :=
    { (layer one 0).toRingHom with commutes' := fun _ => rfl }
  let f₁ : MvPolynomial (Fin 2) ℚ →ₐ[symmetricSubalgebra (Fin 2) ℚ] TensorRing one :=
    { (layer one 1).toRingHom with commutes' := fun s => layer_one_of_isSymmetric s.1 s.2 }
  let G : MvPolynomial (Fin 2) ℚ ⊗[symmetricSubalgebra (Fin 2) ℚ] MvPolynomial (Fin 2) ℚ →ₐ[
      symmetricSubalgebra (Fin 2) ℚ] TensorRing one :=
    Algebra.TensorProduct.lift f₀ f₁ fun _ _ => Commute.all _ _
  have hG : ∀ p q, G (p ⊗ₜ q) = layer one 0 p * layer one 1 q := fun p q =>
    Algebra.TensorProduct.lift_tmul _ _ _ p q
  have h₁ : toTensor.comp G.toRingHom = RingHom.id _ := by
    refine RingHom.ext fun b => ?_
    induction b using TensorProduct.induction_on with
    | zero => simp
    | tmul p q =>
      change toTensor (G (p ⊗ₜ q)) = p ⊗ₜ q
      rw [hG, map_mul, toTensor_layer_zero, toTensor_layer_one,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add x y hx hy =>
      change toTensor (G (x + y)) = x + y
      change toTensor (G x) = x at hx
      change toTensor (G y) = y at hy
      rw [map_add, map_add, hx, hy]
  have h₂ : G.toRingHom.comp toTensor = RingHom.id _ := by
    refine Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun r => ?_) fun p => ?_)
    · change G (toTensor (Ideal.Quotient.mk (tensorIdeal one) (C r))) =
        Ideal.Quotient.mk (tensorIdeal one) (C r)
      have hC : Ideal.Quotient.mk (tensorIdeal one) (C r) = layer one 0 (C r) := by
        rw [layer, AlgHom.comp_apply, rename_C]
        rfl
      rw [hC, toTensor_layer_zero, hG, map_one, mul_one]
    · obtain ⟨i, j⟩ := p
      fin_cases i
      · change G (toTensor (Ideal.Quotient.mk (tensorIdeal one) (X (0, j)))) =
          Ideal.Quotient.mk (tensorIdeal one) (X (0, j))
        rw [← layer_X one 0 j, toTensor_layer_zero, hG, map_one, mul_one]
      · change G (toTensor (Ideal.Quotient.mk (tensorIdeal one) (X (1, j)))) =
          Ideal.Quotient.mk (tensorIdeal one) (X (1, j))
        rw [← layer_X one 1 j, toTensor_layer_one, hG, map_one, one_mul]
  exact ⟨RingEquiv.ofRingHom toTensor G.toRingHom h₁ h₂, toTensor_layer_zero, toTensor_layer_one⟩

/-- The left action of `x_j` on the quotient is multiplication by `x_{0,j}`. -/
theorem left_smul (w : List (Fin n)) (j : Fin (n + 1)) (b : TensorRing w) :
    ((X j : MvPolynomial (Fin (n + 1)) ℚ) ⊗ₜ[ℚ] (1 : MvPolynomial (Fin (n + 1)) ℚ)) • b =
      Ideal.Quotient.mk (tensorIdeal w) (X (0, j)) * b := by
  show Algebra.TensorProduct.productMap (layer w 0) (layer w (Fin.last w.length))
    (X j ⊗ₜ 1) * b = _
  rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one, layer_X]

/-- The right action of `x_j` on the quotient is multiplication by `x_{r,j}`, `r` the number of
wide edges. -/
theorem right_smul (w : List (Fin n)) (j : Fin (n + 1)) (b : TensorRing w) :
    ((1 : MvPolynomial (Fin (n + 1)) ℚ) ⊗ₜ[ℚ] (X j : MvPolynomial (Fin (n + 1)) ℚ)) • b =
      Ideal.Quotient.mk (tensorIdeal w) (X (Fin.last w.length, j)) * b := by
  show Algebra.TensorProduct.productMap (layer w 0) (layer w (Fin.last w.length))
    (1 ⊗ₜ X j) * b = _
  rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, one_mul, layer_X]

end SoergelTypeA.QuotientRingSanity
