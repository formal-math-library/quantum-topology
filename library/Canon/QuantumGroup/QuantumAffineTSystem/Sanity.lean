/-
Tests for iterated tensor products and the factors of the T-system.
-/
import Canon.QuantumGroup.QuantumAffineModule.Sanity
import Canon.QuantumGroup.QuantumAffineRepGroup.Sanity
import Canon.QuantumGroup.QuantumAffineTSystem

/-!
# Tests for the T-system

The parameters in the types `A₂`, `B₂`, `B₃` and `G₂`, tensor products of short lists, among them one
of two evaluation modules at `q = 2`, and the module `S` in the types `A₁`, `A₂`, `B₂`, `C₃` and `G₂`.
-/

namespace QuantumGroup

namespace QuantumAffineTSystemSanity

open QuantumGroup.QuantumAffine QuantumAffineRepGroupSanity TensorProduct

variable (q a : ℂˣ)

/-- Value. In `A₂` the factor at the neighbour is `W_{k, a q}`. -/
theorem tSystemParameters_A2 (k : ℕ) :
    tSystemParameters (CartanDatum.typeA 2) q 0 1 k a = [(k, a * q)] := by
  simp [tSystemParameters, qPow, CartanDatum.typeA, CartanDatum.ofSymm, CartanMatrix.A]

/-- Values. In `B₂` at the long neighbour of the short node: `k = 1`, `2`, `5`, and the sum of
the lengths is `k`. -/
theorem tSystemParameters_B2_short :
    tSystemParameters CartanDatum.typeB2 q 0 1 1 a = [(1, a * q), (0, a * q ^ 3)] ∧
      tSystemParameters CartanDatum.typeB2 q 0 1 2 a = [(1, a * q), (1, a * q ^ 3)] ∧
      tSystemParameters CartanDatum.typeB2 q 0 1 5 a = [(3, a * q), (2, a * q ^ 3)] ∧
      ∀ k, ((tSystemParameters CartanDatum.typeB2 q 0 1 k a).map Prod.fst).sum = k := by
  refine ⟨?_, ?_, ?_, fun k => ?_⟩ <;>
    simp [tSystemParameters, qPow, CartanDatum.typeB2, CartanMatrix.B] <;> omega

/-- Value. In `B₂` at the short neighbour of the long node: `W_{2k, a q}`. -/
theorem tSystemParameters_B2_long (k : ℕ) :
    tSystemParameters CartanDatum.typeB2 q 1 0 k a = [(2 * k, a * q)] := by
  simp [tSystemParameters, qPow, CartanDatum.typeB2, CartanMatrix.B]

/-- Values. In `G₂` at the long neighbour of the short node: the three residues of `k` mod 3. -/
theorem tSystemParameters_G2_short :
    tSystemParameters CartanDatum.typeG2 q 0 1 3 a =
        [(1, a * q), (1, a * q ^ 3), (1, a * q ^ 5)] ∧
      tSystemParameters CartanDatum.typeG2 q 0 1 4 a =
        [(2, a * q), (1, a * q ^ 3), (1, a * q ^ 5)] ∧
      tSystemParameters CartanDatum.typeG2 q 0 1 5 a =
        [(2, a * q), (2, a * q ^ 3), (1, a * q ^ 5)] := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [tSystemParameters, qPow, CartanDatum.typeG2, CartanMatrix.G₂]

/-- Value. In `G₂` at the short neighbour of the long node: `W_{3k, a q}`, with `q` and not
`q³`. -/
theorem tSystemParameters_G2_long (k : ℕ) :
    tSystemParameters CartanDatum.typeG2 q 1 0 k a = [(3 * k, a * q)] := by
  simp [tSystemParameters, qPow, CartanDatum.typeG2, CartanMatrix.G₂]

/-- Value. Between the two long nodes of `B₃` the factor is `W_{k, a q²}`: the spectral shift is
`q_i = q^{d_i}`; at the short node next to them it is `W_{2k, a q}`. -/
theorem tSystemParameters_B3_long :
    ∃ C : CartanDatum (Fin 3), C.cartan = !![2, -1, 0; -1, 2, -1; 0, -2, 2] ∧
      C.d = ![2, 2, 1] ∧ ∀ (q a : ℂˣ) (k : ℕ),
        tSystemParameters C q 0 1 k a = [(k, a * q ^ 2)] ∧
        tSystemParameters C q 1 0 k a = [(k, a * q ^ 2)] ∧
        tSystemParameters C q 1 2 k a = [(2 * k, a * q)] := by
  refine ⟨{ cartan := !![2, -1, 0; -1, 2, -1; 0, -2, 2], d := ![2, 2, 1],
            cartan_diag := by decide, d_pos := by decide,
            cartan_nonpos := fun i j h => by
              fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | decide,
            symm := by decide }, rfl, rfl, fun q a k => ?_⟩
  simp [tSystemParameters, qPow]

/-- The tensor product of the empty list is the trivial module, and is not the evaluation
module. -/
theorem isTensorProductList_nil
    (hv : (qPow (CartanDatum.typeA 1) q 0 : ℂ) -
      ((qPow (CartanDatum.typeA 1) q 0)⁻¹ : ℂˣ) ≠ 0) :
    IsTensorProductList _ q [] (trivialModule (CartanDatum.typeA 1) q) ∧
      ¬ IsTensorProductList _ q [] (evalModule q a hv) :=
  ⟨isTrivialModule_trivialModule _ q, not_isTrivialModule_evalModule q a hv⟩

/-- A list of length one gives the tensor product with the trivial module, of length two the
iterated one. -/
theorem isTensorProductList_cons {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I)
    (V W U T T' : TypeOneModule C q) (hU : IsTrivialModule C q U)
    (h : IsTensorProduct C q W U T) (h' : IsTensorProduct C q V T T') :
    IsTensorProductList C q [W] T ∧ IsTensorProductList C q [V, W] T' :=
  ⟨⟨U, hU, h⟩, ⟨T, ⟨U, hU, h⟩, h'⟩⟩

/-- The dimension of the tensor product of a list is the product of the dimensions. -/
theorem finrank_of_isTensorProductList {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I)
    (l : List (TypeOneModule C q)) (T : TypeOneModule C q) (h : IsTensorProductList C q l T) :
    Module.finrank ℂ T = (l.map fun V : TypeOneModule C q => Module.finrank ℂ V).prod := by
  induction l generalizing T with
  | nil => simpa using h.1
  | cons V l ih =>
    obtain ⟨U, hU, hT⟩ := h
    rw [finrank_of_isTensorProduct hT, ih U hU, List.map_cons, List.prod_cons]

variable (hv : (qPow (CartanDatum.typeA 1) q 0 : ℂ) -
  ((qPow (CartanDatum.typeA 1) q 0)⁻¹ : ℂˣ) ≠ 0)

/-- The trivial module is a unit on the right for the tensor product. -/
theorem isTensorProduct_trivial_right :
    IsTensorProduct _ q (evalModule q a hv) (trivialModule (CartanDatum.typeA 1) q)
      (evalModule q a hv) := by
  let T := trivialModule (CartanDatum.typeA 1) q
  let E := evalModule q a hv
  let val : T ≃ₗ[ℂ] ℂ := LinearEquiv.refl ℂ ℂ
  let φ : E ⊗[ℂ] T ≃ₗ[ℂ] E :=
    (TensorProduct.congr (LinearEquiv.refl ℂ E) val).trans (TensorProduct.rid ℂ E)
  refine ⟨[], 0, isHighestRootPath_A1.1, φ, fun w v => ?_⟩
  have hval : ∀ (z : QuantumAffine (CartanDatum.typeA 1) q) (v : T),
      val (z • v) = trivialHom (CartanDatum.typeA 1) q z * val v :=
    fun z v => QuantumAffineModuleSanity.trivial_smul _ q z v
  have hφ : ∀ (u : E) (v : T), φ (u ⊗ₜ v) = val v • u := fun u v => by simp [φ]
  have hcomm : ∀ (z : QuantumAffine (CartanDatum.typeA 1) q) (c : ℂ) (u : E),
      z • (c • u) = c • z • u := fun z c u => smul_comm z c u
  have hk : ∀ s : ℤˣ, trivialHom (CartanDatum.typeA 1) q
      (kTheta (CartanDatum.typeA 1) q [] 0 s) = 1 := by
    intro s
    have hμ : (Finsupp.equivFunOnFinite.symm fun x : Fin 1 =>
        (s : ℤ) * pathSum ([] : List (Fin 1)) 0 x) = Finsupp.single 0 (s : ℤ) := by
      refine Finsupp.ext fun j => ?_
      simp [Fin.eq_zero j, pathSum]
    rw [kTheta, hμ, kMonomial_single]
    rcases Int.units_eq_one_or s with rfl | rfl
    · simp [kUnit, trivialHom, k, freeK, trivialGen]
    · rw [Units.val_neg, Units.val_one, zpow_neg_one]
      simp [kUnit, trivialHom, k, freeK, trivialGen]
  refine ⟨fun i => ?_, fun i => ?_, fun s i => ?_, ?_, ?_⟩ <;>
    simp only [hφ, hcomm, map_add, hval, hk, eZero_A1 q, map_mul] <;>
    simp [trivialHom, k, x, freeK, freeX, trivialGen]

/-- Example. The evaluation module is the tensor product of the list of itself, and of the list
of the trivial module and itself; it is not that of two trivial modules. -/
theorem isTensorProductList_eval :
    IsTensorProductList _ q [evalModule q a hv] (evalModule q a hv) ∧
      IsTensorProductList _ q [trivialModule (CartanDatum.typeA 1) q, evalModule q a hv]
        (evalModule q a hv) ∧
      ¬ IsTensorProductList _ q [trivialModule (CartanDatum.typeA 1) q,
        trivialModule (CartanDatum.typeA 1) q] (evalModule q a hv) := by
  have h := isTensorProductList_cons q _ _ _ _ _ _ (isTrivialModule_trivialModule _ q)
    (isTensorProduct_trivial_right q a hv) (isTensorProduct_trivial_left q a hv)
  refine ⟨h.1, h.2, fun h' => ?_⟩
  have h1 := finrank_of_isTensorProductList q _ _ _ h'
  simp [(isTrivialModule_trivialModule (CartanDatum.typeA 1) q).1,
    show Module.finrank ℂ (evalModule q a hv) = 2 from
      (Module.finrank_fin_fun ℂ : Module.finrank ℂ (Fin 2 → ℂ) = 2)] at h1

section Unit

variable {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I) (q : ℂˣ)

/-- On the trivial module every `w^s_i` gives zero. -/
theorem trivialHom_wOperator_foldr (s : ℤˣ) (l : List I) (j : I) (r : ℤ) :
    trivialHom C q (l.foldr (wOperator C q s) (x C q s j r)) = 0 := by
  induction l with
  | nil => simp [trivialHom, x, freeX, trivialGen]
  | cons i l ih => rw [List.foldr_cons, wOperator, map_sub, map_mul, map_mul, map_mul, map_mul, ih]; simp

/-- The trivial module acts by one on `k_θ^{±1}`. -/
theorem trivialHom_kTheta (l : List I) (j : I) (s : ℤˣ) :
    trivialHom C q (kTheta C q l j s) = 1 := by
  have hu : ∀ μ : I →₀ ℤ, Units.map (trivialHom C q).toRingHom.toMonoidHom (kMonomial C q μ) = 1 := by
    intro μ
    induction μ using Finsupp.induction_linear with
    | zero => simp
    | add μ ν hμ hν => rw [kMonomial_add, map_mul, hμ, hν, one_mul]
    | single i n =>
      rw [kMonomial_single, map_zpow,
        show Units.map (trivialHom C q).toRingHom.toMonoidHom (kUnit C q i) = 1 from
          Units.ext (by simp [kUnit, trivialHom, k, freeK, trivialGen]), one_zpow]
  exact congrArg Units.val (hu _)

/-- Property. For any datum with a path to the highest root the trivial module is a unit on the
right: a list with one module has that module as its product. -/
theorem isTensorProductList_singleton {l : List I} {j : I} (hl : IsHighestRootPath C l j)
    (V : TypeOneModule C q) : IsTensorProductList C q [V] V := by
  refine ⟨trivialModule C q, isTrivialModule_trivialModule C q, l, j, hl, ?_⟩
  let T := trivialModule C q
  let val : T ≃ₗ[ℂ] ℂ := LinearEquiv.refl ℂ ℂ
  let φ : V ⊗[ℂ] T ≃ₗ[ℂ] V :=
    (TensorProduct.congr (LinearEquiv.refl ℂ V) val).trans (TensorProduct.rid ℂ V)
  refine ⟨φ, fun v w => ?_⟩
  have hval : ∀ (z : QuantumAffine C q) (v : T), val (z • v) = trivialHom C q z * val v :=
    fun z v => QuantumAffineModuleSanity.trivial_smul _ q z v
  have hφ : ∀ (u : V) (v : T), φ (u ⊗ₜ v) = val v • u := fun u v => by simp [φ]
  have hcomm : ∀ (z : QuantumAffine C q) (c : ℂ) (u : V), z • (c • u) = c • z • u :=
    fun z c u => smul_comm z c u
  refine ⟨fun i => ?_, fun i => ?_, fun s i => ?_, ?_, ?_⟩ <;>
    simp only [hφ, hcomm, map_add, hval, eZero, fZero, map_mul, trivialHom_kTheta,
      trivialHom_wOperator_foldr] <;>
    simp [trivialHom, k, x, freeK, freeX, trivialGen]

/-- Property. Without neighbours the module `S` is the trivial module, and no module of another
dimension. -/
theorem tSystemFactors_of_isolated (i : I) (hi : ∀ j, j ≠ i → C.cartan j i = 0) (m : ℕ) (b : ℂˣ) :
    tSystemFactors C q i m b (trivialModule C q) ∧
      ∀ S, tSystemFactors C q i m b S → Module.finrank ℂ S = 1 := by
  refine ⟨⟨[], fun _ _ _ => trivialModule C q, List.nodup_nil, fun j => ?_, by simp,
    isTrivialModule_trivialModule C q⟩, fun S ⟨L, W, _, hL, _, hS⟩ => ?_⟩
  · simpa using hi j
  · have h : L = [] := List.eq_nil_iff_forall_not_mem.2 fun j hj =>
      ((hL j).1 hj).2 (hi j ((hL j).1 hj).1)
    subst h
    exact hS.1

/-- A Kirillov–Reshetikhin module of length one is not one-dimensional, if no power of `q_i` is
`±1`. -/
theorem finrank_ne_one_of_isKirillovReshetikhin (i : I) (hq : (qPow C q i : ℂ) ^ 2 ≠ 1) (b : ℂˣ)
    (V : TypeOneModule C q) (hV : IsKirillovReshetikhin C q V i 1 b) :
    Module.finrank ℂ V ≠ 1 := by
  intro h1
  obtain ⟨-, -, -, v, hv0, hc, hx, hΨ⟩ := hV
  obtain ⟨-, Ψ, hphi, e, -⟩ := hΨ i
  simp only [if_true] at e
  have hq0 : (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) ≠ 0 := fun h => hq (by
    rw [sub_eq_zero] at h
    nth_rewrite 1 [pow_two]
    nth_rewrite 2 [h]
    exact Units.mul_inv _)
  obtain ⟨c, hcv⟩ := exists_smul_eq_of_finrank_eq_one h1 hv0 (x C q (-1) i 0 • v)
  have h := congrArg (fun z => z • v) (x_zero_commutator (C := C) (q := q) i)
  simp only [sub_smul, mul_smul, smul_assoc] at h
  rw [hx i 0, smul_zero, sub_zero, ← hcv, smul_comm, hx i 0, smul_zero] at h
  have hk : k C q 1 i • v = k C q (-1) i • v :=
    sub_eq_zero.1 ((smul_eq_zero_iff_right (inv_ne_zero hq0)).1 h.symm)
  have hkk : k C q 1 i • k C q 1 i • v = v := by
    refine (congrArg (k C q 1 i • ·) hk).trans ?_
    rw [← mul_smul, k_mul_k_neg, one_smul]
  have hphi0 : phi C q 1 i 0 = k C q 1 i := by
    simp [phi, freePhi, k, expCoeff_zero]
  have h0 := hphi 1 0
  rw [Nat.cast_zero, mul_zero, hphi0] at h0
  rw [h0, smul_comm, h0, smul_smul] at hkk
  have h2 : PowerSeries.coeff 0 (Ψ 1) * PowerSeries.coeff 0 (Ψ 1) = 1 :=
    smul_left_injective ℂ hv0 (hkk.trans (one_smul ℂ v).symm)
  have hc0 := congrArg (PowerSeries.coeff 0) e
  simp [krPolynomial] at hc0 h2
  have hdeg : (1 - Polynomial.C (b : ℂ) * Polynomial.X).natDegree = 1 := by
    rw [Polynomial.natDegree_sub_eq_right_of_natDegree_lt
      (by simp [Polynomial.natDegree_C_mul_X _ b.ne_zero]),
      Polynomial.natDegree_C_mul_X _ b.ne_zero]
  simp [hdeg] at hc0
  exact hq (by rw [pow_two]; rw [hc0] at h2; exact h2)

end Unit

section Generic

open QuantumGroup.QuantumAffine.EvalTensor

/-- Example. At `q = 2` the module given by the currents is the product of the list of the
evaluation modules at `3` and at `1`. -/
theorem isTensorProductList_generic :
    IsTensorProductList _ two [evalThree, evalOne] productModule :=
  ⟨evalOne, isTensorProductList_singleton CartanDatum.slTwo two isHighestRootPath_A1.1 evalOne,
    isTensorProduct_generic⟩

end Generic

section SlThree

variable (hv : (q : ℂ) - (q⁻¹ : ℂˣ) ≠ 0)

/-- The vector module of quantum affine `sl(3)`. -/
noncomputable def vectorModule : TypeOneModule (CartanDatum.typeA 2) q :=
  @TypeOneModule.mk _ _ q (RepModule (slThreeEnd a hv)) _ _ _ _
    (inferInstanceAs (Module.Finite ℂ (Fin 3 → ℂ))) (QuantumAffineModuleSanity.vector_isTypeOne a hv)

/-- The neighbours in `A₂`. -/
theorem neighbours_A2 (j : Fin 2) :
    (j ≠ 1 ∧ (CartanDatum.typeA 2).cartan j 1 ≠ 0) ↔ j = 0 := by
  fin_cases j <;> simp [CartanDatum.typeA, CartanDatum.ofSymm, CartanMatrix.A]

/-- The parameters at the first node for the second node of `A₂`. -/
theorem tSystemParameters_A2' (m : ℕ) :
    tSystemParameters (CartanDatum.typeA 2) q 1 0 m a = [(m, a * q)] := by
  simp [tSystemParameters, qPow, CartanDatum.typeA, CartanDatum.ofSymm, CartanMatrix.A]

/-- Example. In `A₂` the module `S^{(2)}_{1,a}` is the vector module at `a q²`, that is
`W^{(1)}_{1,a q}`. -/
theorem tSystemFactors_A2_module :
    tSystemFactors (CartanDatum.typeA 2) q 1 1 a (vectorModule q (a * q ^ 2) hv) := by
  refine ⟨[0], fun _ _ _ => vectorModule q (a * q ^ 2) hv, List.nodup_singleton _,
    fun j => by rw [List.mem_singleton]; exact (neighbours_A2 j).symm, fun j hj p hp => ?_, ?_⟩
  · obtain rfl := List.mem_singleton.1 hj
    rw [tSystemParameters_A2', List.mem_singleton] at hp
    subst hp
    have h := QuantumAffineModuleSanity.vector_isKirillovReshetikhin (q := q) (a * q ^ 2) hv
    rwa [show a * q ^ 2 * q⁻¹ = a * q by rw [pow_two, ← mul_assoc, mul_inv_cancel_right]] at h
  · simp only [List.flatMap_cons, List.flatMap_nil, tSystemParameters_A2', List.map_cons,
      List.map_nil, List.append_nil]
    exact isTensorProductList_singleton _ q isHighestRootPath_A2.1 _

/-- Non-example. For `q² ≠ 1` the trivial module is not `S^{(2)}_{1,a}` in `A₂`: the factor at the
neighbour is there, and is a Kirillov–Reshetikhin module. -/
theorem not_tSystemFactors_A2_trivial (hq : (q : ℂ) ^ 2 ≠ 1) :
    ¬ tSystemFactors (CartanDatum.typeA 2) q 1 1 a (trivialModule _ q) := by
  rintro ⟨L, W, hnd, hL, hW, hS⟩
  have hmem : (0 : Fin 2) ∈ L := (hL 0).2 ((neighbours_A2 0).2 rfl)
  have hone : ∀ j ∈ L, j = 0 := fun j hj => (neighbours_A2 j).1 ((hL j).1 hj)
  have hLe : L = [0] := by
    rcases L with _ | ⟨j, _ | ⟨j', L⟩⟩
    · simp at hmem
    · rw [hone j (by simp)]
    · exact absurd ((hone j' (by simp)).trans (hone j (by simp)).symm)
        (fun h => (List.nodup_cons.1 hnd).1 (by simp [h]))
  subst hLe
  simp only [List.flatMap_cons, List.flatMap_nil, tSystemParameters_A2', List.map_cons,
    List.map_nil, List.append_nil] at hS
  have h := finrank_of_isTensorProductList q _ _ _ hS
  rw [(isTrivialModule_trivialModule (CartanDatum.typeA 2) q).1] at h
  have hq' : (qPow (CartanDatum.typeA 2) q 0 : ℂ) ^ 2 ≠ 1 := by
    simpa [qPow, CartanDatum.typeA, CartanDatum.ofSymm] using hq
  refine finrank_ne_one_of_isKirillovReshetikhin _ q 0 hq' (a * q) (W 0 1 (a * q))
    (hW 0 hmem (1, a * q) (by rw [tSystemParameters_A2']; exact List.mem_singleton_self _)) ?_
  simpa using h.symm

/-- The vector module has a basis of eigenvectors of `k_0` and `k_1`. -/
theorem exists_eigenBasis_vectorModule :
    ∃ b : Module.Basis (Fin 3) ℂ (vectorModule q a hv), ∀ (i : Fin 2) (p : Fin 3),
      k (CartanDatum.typeA 2) q 1 i • b p = ((q ^ slThreeWeight i p : ℂˣ) : ℂ) • b p := by
  refine ⟨(Pi.basisFun ℂ (Fin 3)).map
    (show (Fin 3 → ℂ) ≃ₗ[ℂ] vectorModule q a hv from RepModule.of (slThreeEnd a hv)), fun i p => ?_⟩
  have h := slThree_k_single (q := q) a hv i p 1
  rw [qPow_typeA_two] at h
  rw [Module.Basis.map_apply, Pi.basisFun_apply]
  exact h

/-- Non-example. For `q² ≠ 1` and `q⁵ ≠ 1` the product of two copies of the vector module is not
`S^{(2)}_{1,a}` in `A₂`: each neighbour is taken once. -/
theorem not_tSystemFactors_A2_square (h2 : (q : ℂ) ^ 2 ≠ 1) (h5 : (q : ℂ) ^ 5 ≠ 1)
    (T : TypeOneModule (CartanDatum.typeA 2) q)
    (hT : IsTensorProductList _ q
      [vectorModule q (a * q ^ 2) hv, vectorModule q (a * q ^ 2) hv] T) :
    ¬ tSystemFactors (CartanDatum.typeA 2) q 1 1 a T := by
  rintro ⟨L, W, hnd, hL, hW, hS⟩
  have hmem : (0 : Fin 2) ∈ L := (hL 0).2 ((neighbours_A2 0).2 rfl)
  have hLe : L = [0] := by
    have hone : ∀ j ∈ L, j = 0 := fun j hj => (neighbours_A2 j).1 ((hL j).1 hj)
    rcases L with _ | ⟨j, _ | ⟨j', L⟩⟩
    · simp at hmem
    · rw [hone j (by simp)]
    · exact absurd ((hone j' (by simp)).trans (hone j (by simp)).symm)
        (fun h => (List.nodup_cons.1 hnd).1 (by simp [h]))
  subst hLe
  obtain ⟨-, -, -, v, hv0, -, -, hΨ⟩ := hW 0 hmem (1, a * q)
    (by rw [tSystemParameters_A2']; exact List.mem_singleton_self _)
  simp only [List.flatMap_cons, List.flatMap_nil, tSystemParameters_A2', List.map_cons,
    List.map_nil, List.append_nil] at hS
  obtain ⟨U, hU, _, _, -, φ, hφ⟩ := hS
  -- the eigenvalues of the two `k`s at the highest vector
  have hkv : ∀ i : Fin 2, k (CartanDatum.typeA 2) q 1 i • v =
      (if i = 0 then (q : ℂ) else 1) • v := fun i => by
    obtain ⟨-, Ψ, hphi, e, -⟩ := hΨ i
    have h0 := hphi 1 0
    have hphi0 : phi (CartanDatum.typeA 2) q 1 i 0 = k (CartanDatum.typeA 2) q 1 i := by
      simp [phi, freePhi, k, expCoeff_zero]
    rw [Nat.cast_zero, mul_zero, hphi0] at h0
    have hc0 := congrArg (PowerSeries.coeff 0) e
    rcases eq_or_ne i 0 with rfl | hi
    · have hdeg : (1 - Polynomial.C ((a * q : ℂˣ) : ℂ) * Polynomial.X).natDegree = 1 := by
        rw [Polynomial.natDegree_sub_eq_right_of_natDegree_lt
          (by simp [Polynomial.natDegree_C_mul_X _ (a * q).ne_zero]),
          Polynomial.natDegree_C_mul_X _ (a * q).ne_zero]
      rw [Units.val_mul, map_mul] at hdeg
      simp [krPolynomial, hdeg, qPow_typeA_two] at hc0
      simp [h0, hc0]
    · simp [hi] at hc0
      simp [h0, hc0, hi]
  obtain ⟨o, ho⟩ : ∃ o : U, o ≠ 0 := by
    have : Nontrivial U := Module.nontrivial_of_finrank_eq_succ (n := 0) hU.1
    exact exists_ne 0
  have hne : φ (v ⊗ₜ o) ≠ 0 := φ.map_ne_zero_iff.2 fun h => by
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero ℂ hv0
    obtain ⟨g, hg⟩ := Module.Projective.exists_dual_ne_zero ℂ ho
    have := congrArg (fun x => TensorProduct.lid ℂ ℂ (TensorProduct.map f g x)) h
    simp at this
    exact this.elim hf hg
  have hkt : ∀ i : Fin 2, k (CartanDatum.typeA 2) q 1 i • φ (v ⊗ₜ o) =
      (if i = 0 then (q : ℂ) else 1) • φ (v ⊗ₜ o) := fun i => by
    exact ((hφ v o).2.2.1 1 i).trans (by rw [hkv, (hU.2 o i).1, ← TensorProduct.smul_tmul', map_smul])
  -- every eigenvalue of `k_0 k_1²` on the product is another
  let V := vectorModule q (a * q ^ 2) hv
  let z := k (CartanDatum.typeA 2) q 1 0 * (k (CartanDatum.typeA 2) q 1 1 *
    k (CartanDatum.typeA 2) q 1 1)
  let Z : T →ₗ[ℂ] T :=
    { toFun := fun t => z • t, map_add' := smul_add z, map_smul' := fun r t => smul_comm z r t }
  let F : T →ₗ[ℂ] T := (Z - ((q : ℂ) ^ 2) • LinearMap.id) ∘ₗ
    (Z - ((q : ℂ)⁻¹) • LinearMap.id) ∘ₗ (Z - (((q : ℂ) ^ 4)⁻¹) • LinearMap.id)
  have hF : ∀ (t : T) (c : ℂ), z • t = c • t →
      F t = ((c - (q : ℂ) ^ 2) * (c - (q : ℂ)⁻¹) * (c - ((q : ℂ) ^ 4)⁻¹)) • t := fun t c ht => by
    have h1 : ∀ r s : ℂ, (Z - r • LinearMap.id : T →ₗ[ℂ] T) (s • t) = ((c - r) * s) • t :=
      fun r s => by
        rw [map_smul, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
          show Z t = c • t from ht, ← sub_smul, smul_smul, mul_comm]
    simp only [F, LinearMap.comp_apply]
    rw [← one_smul ℂ t, h1, h1, h1, one_smul]
    congr 1
    ring
  have hz : ∀ (t : T) (c₀ c₁ : ℂ), k (CartanDatum.typeA 2) q 1 0 • t = c₀ • t →
      k (CartanDatum.typeA 2) q 1 1 • t = c₁ • t → z • t = (c₁ * c₁ * c₀) • t :=
    fun t c₀ c₁ h₀ h₁ => by
      rw [mul_smul, mul_smul, h₁, smul_comm (k _ q 1 1) c₁ t, h₁, smul_smul,
        smul_comm (k _ q 1 0) (c₁ * c₁) t, h₀, smul_smul]
  have hFne : F (φ (v ⊗ₜ o)) ≠ 0 := by
    rw [hF _ (q : ℂ) (by simpa using hz _ _ _ (hkt 0) (hkt 1))]
    refine smul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) hne
    · intro h
      apply h2
      have hq0 := q.ne_zero
      have : (q : ℂ) = 1 := mul_left_cancel₀ hq0 (by linear_combination -h)
      simp [this]
    · intro h
      apply h2
      field_simp at h
      linear_combination h
    · intro h
      apply h5
      field_simp at h
      linear_combination h
  apply hFne
  obtain ⟨U', ⟨U'', hU'', _, _, -, φ', hφ'⟩, _, _, -, ψ, hψ⟩ := hT
  suffices h : F ∘ₗ ψ.toLinearMap = 0 by
    simpa using LinearMap.congr_fun h (ψ.symm (φ (v ⊗ₜ o)))
  obtain ⟨b, hb⟩ := exists_eigenBasis_vectorModule q (a * q ^ 2) hv
  refine TensorProduct.ext' fun u w => ?_
  obtain ⟨x, rfl⟩ := φ'.surjective w
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, TensorProduct.tmul_add, map_add, hx, hy, map_add]
  | tmul u' o' =>
    refine LinearMap.congr_fun (?_ : F ∘ₗ ψ.toLinearMap ∘ₗ
      (TensorProduct.mk ℂ V U').flip (φ' (u' ⊗ₜ o')) = 0) u
    refine Module.Basis.ext b fun p => ?_
    refine LinearMap.congr_fun (?_ : F ∘ₗ ψ.toLinearMap ∘ₗ TensorProduct.mk ℂ V U' (b p) ∘ₗ
      φ'.toLinearMap ∘ₗ (TensorProduct.mk ℂ V U'').flip o' = 0) u'
    refine Module.Basis.ext b fun p' => ?_
    have hk : ∀ i, k (CartanDatum.typeA 2) q 1 i • ψ (b p ⊗ₜ φ' (b p' ⊗ₜ o')) =
        ((q ^ (slThreeWeight i p + slThreeWeight i p') : ℂˣ) : ℂ) •
          ψ (b p ⊗ₜ φ' (b p' ⊗ₜ o')) := fun i => by
      rw [(hψ _ _).2.2.1 1 i, (hφ' _ _).2.2.1 1 i, hb, hb, (hU''.2 o' i).1,
        ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul', map_smul, map_smul,
        TensorProduct.tmul_smul, map_smul, smul_smul, zpow_add, Units.val_mul]
    change F (ψ (b p ⊗ₜ φ' (b p' ⊗ₜ o'))) = 0
    rw [hF _ _ (hz _ _ _ (hk 0) (hk 1))]
    fin_cases p <;> fin_cases p' <;> simp [slThreeWeight] <;> ring_nf <;> simp

end SlThree

section Branches

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- A list without repetitions of the elements `0` and `2` of `Fin 3` is `[0, 2]` or `[2, 0]`. -/
theorem eq_pair_or_eq_pair_swap {L : List (Fin 3)} (hnd : L.Nodup)
    (h : ∀ l, l ∈ L ↔ l = 0 ∨ l = 2) : L = [0, 2] ∨ L = [2, 0] := by
  have hp : L.Perm [0, 2] :=
    (List.perm_ext_iff_of_nodup hnd (by decide)).2 fun l => by simp [h]
  obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 hp.length_eq
  rcases (h x).1 List.mem_cons_self with rfl | rfl <;>
    rcases (h y).1 (List.mem_cons_of_mem _ List.mem_cons_self) with rfl | rfl <;> simp at hnd ⊢

/-- Equal modules are Kirillov–Reshetikhin modules alike. -/
theorem isKirillovReshetikhin_congr {X Y : TypeOneModule C q} (e : X = Y) {j : I} {m : ℕ}
    {b : ℂˣ} (h : IsKirillovReshetikhin C q Y j m b) : IsKirillovReshetikhin C q X j m b := by
  subst e
  exact h

/-- With a single neighbour `j` the module `S` is the product of the factors at `j`. -/
theorem tSystemFactors_iff_of_unique {i j : I}
    (hj : ∀ l, l ≠ i ∧ C.cartan l i ≠ 0 ↔ l = j) {k : ℕ} {a : ℂˣ} {S : TypeOneModule C q} :
    tSystemFactors C q i k a S ↔ ∃ W : ℕ → ℂˣ → TypeOneModule C q,
      (∀ p ∈ tSystemParameters C q i j k a,
        IsKirillovReshetikhin C q (W p.1 p.2) j p.1 p.2) ∧
      IsTensorProductList C q ((tSystemParameters C q i j k a).map fun p => W p.1 p.2) S := by
  constructor
  · rintro ⟨L, W, hnd, hL, hW, hS⟩
    have hmem : ∀ l, l ∈ L ↔ l = j := fun l => (hL l).trans (hj l)
    have hLe : L = [j] := List.perm_singleton.1
      ((List.perm_ext_iff_of_nodup hnd (List.nodup_singleton j)).2 fun l => by simp [hmem])
    subst hLe
    exact ⟨W j, hW j (List.mem_singleton_self j), by simpa using hS⟩
  · rintro ⟨W, hW, hS⟩
    refine ⟨[j], fun _ => W, List.nodup_singleton j,
      fun l => by rw [List.mem_singleton]; exact (hj l).symm, fun l hl => ?_, by simpa using hS⟩
    obtain rfl := List.mem_singleton.1 hl
    exact hW

/-- Value. In `B₂` the short node `i` has two factors at the long node: the rounded-up half of `k`
at `a q` and the rounded-down half at `a q³`. -/
theorem tSystemFactors_B2_short (q a : ℂˣ) (hq : q ^ 2 ≠ 1) (k : ℕ)
    (S : TypeOneModule CartanDatum.typeB2 q) :
    tSystemFactors CartanDatum.typeB2 q 0 k a S ↔ ∃ V V' : TypeOneModule _ q,
      IsKirillovReshetikhin CartanDatum.typeB2 q V 1 ((k + 1) / 2) (a * q) ∧
        IsKirillovReshetikhin CartanDatum.typeB2 q V' 1 (k / 2) (a * q ^ 3) ∧
          IsTensorProductList CartanDatum.typeB2 q [V, V'] S := by
  classical
  have hne : a * q ^ 3 ≠ a * q := fun h => hq (by
    rw [mul_right_inj, pow_succ] at h
    exact mul_eq_right.1 h)
  have hp : tSystemParameters CartanDatum.typeB2 q 0 1 k a =
      [((k + 1) / 2, a * q), (k / 2, a * q ^ 3)] := by
    simp [tSystemParameters, qPow, CartanDatum.typeB2, CartanMatrix.B]
  rw [tSystemFactors_iff_of_unique (j := 1)
    (fun l => by fin_cases l <;> simp [CartanDatum.typeB2, CartanMatrix.B]), hp]
  constructor
  · rintro ⟨W, hW, hS⟩
    exact ⟨W ((k + 1) / 2) (a * q), W (k / 2) (a * q ^ 3), hW ((k + 1) / 2, a * q) List.mem_cons_self,
      hW (k / 2, a * q ^ 3) (List.mem_cons_of_mem _ List.mem_cons_self), hS⟩
  · rintro ⟨V, V', hV, hV', hS⟩
    refine ⟨fun _ b => if b = a * q then V else V', fun p hp => ?_, ?_⟩
    · rcases List.mem_pair.1 hp with rfl | rfl
      · exact isKirillovReshetikhin_congr (if_pos rfl) hV
      · exact isKirillovReshetikhin_congr (if_neg hne) hV'
    · simp only [List.map_cons, List.map_nil, if_pos, if_neg hne]; exact hS

/-- Value. In `B₂` the long node has the single factor `W_{2k, a q}` at the short one. -/
theorem tSystemFactors_B2_long (q a : ℂˣ) (k : ℕ) (S : TypeOneModule CartanDatum.typeB2 q) :
    tSystemFactors CartanDatum.typeB2 q 1 k a S ↔ ∃ V : TypeOneModule _ q,
      IsKirillovReshetikhin CartanDatum.typeB2 q V 0 (2 * k) (a * q) ∧
        IsTensorProductList CartanDatum.typeB2 q [V] S := by
  rw [tSystemFactors_iff_of_unique (j := 0)
    (fun l => by fin_cases l <;> simp [CartanDatum.typeB2, CartanMatrix.B]),
    show tSystemParameters CartanDatum.typeB2 q 1 0 k a = [(2 * k, a * q)] by
      simp [tSystemParameters, qPow, CartanDatum.typeB2, CartanMatrix.B]]
  exact ⟨fun ⟨W, hW, hS⟩ => ⟨W (2 * k) (a * q), hW (2 * k, a * q) List.mem_cons_self, hS⟩,
    fun ⟨V, hV, hS⟩ => ⟨fun _ _ => V,
      fun p hp => by rw [List.mem_singleton.1 hp]; exact hV, hS⟩⟩

/-- Value. In `G₂` the short node has three factors at the long node: `k` is split in thirds, the
larger ones first, at `a q`, `a q³`, `a q⁵`. -/
theorem tSystemFactors_G2_short (q a : ℂˣ) (hq : q ^ 2 ≠ 1) (hq' : q ^ 4 ≠ 1) (k : ℕ)
    (S : TypeOneModule CartanDatum.typeG2 q) :
    tSystemFactors CartanDatum.typeG2 q 0 k a S ↔ ∃ V V' V'' : TypeOneModule _ q,
      IsKirillovReshetikhin CartanDatum.typeG2 q V 1 ((k + 2) / 3) (a * q) ∧
        IsKirillovReshetikhin CartanDatum.typeG2 q V' 1 ((k + 1) / 3) (a * q ^ 3) ∧
          IsKirillovReshetikhin CartanDatum.typeG2 q V'' 1 (k / 3) (a * q ^ 5) ∧
            IsTensorProductList CartanDatum.typeG2 q [V, V', V''] S := by
  classical
  have h31 : a * q ^ 3 ≠ a * q := fun h => hq (by
    rw [mul_right_inj, pow_succ] at h
    exact mul_eq_right.1 h)
  have h51 : a * q ^ 5 ≠ a * q := fun h => hq' (by
    rw [mul_right_inj, pow_succ] at h
    exact mul_eq_right.1 h)
  have h53 : a * q ^ 5 ≠ a * q ^ 3 := fun h => hq (by
    rw [mul_right_inj, show 5 = 2 + 3 by rfl, pow_add] at h
    exact mul_eq_right.1 h)
  have hp : tSystemParameters CartanDatum.typeG2 q 0 1 k a =
      [((k + 2) / 3, a * q), ((k + 1) / 3, a * q ^ 3), (k / 3, a * q ^ 5)] := by
    simp [tSystemParameters, qPow, CartanDatum.typeG2, CartanMatrix.G₂]
  rw [tSystemFactors_iff_of_unique (j := 1)
    (fun l => by fin_cases l <;> simp [CartanDatum.typeG2, CartanMatrix.G₂]), hp]
  constructor
  · rintro ⟨W, hW, hS⟩
    exact ⟨W ((k + 2) / 3) (a * q), W ((k + 1) / 3) (a * q ^ 3), W (k / 3) (a * q ^ 5),
      hW ((k + 2) / 3, a * q) List.mem_cons_self,
      hW ((k + 1) / 3, a * q ^ 3) (List.mem_cons_of_mem _ List.mem_cons_self),
      hW (k / 3, a * q ^ 5) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),
      hS⟩
  · rintro ⟨V, V', V'', hV, hV', hV'', hS⟩
    refine ⟨fun _ b => if b = a * q then V else if b = a * q ^ 3 then V' else V'',
      fun p hp => ?_, ?_⟩
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact isKirillovReshetikhin_congr (if_pos rfl) hV
      rcases List.mem_pair.1 hp with rfl | rfl
      · exact isKirillovReshetikhin_congr ((if_neg h31).trans (if_pos rfl)) hV'
      · exact isKirillovReshetikhin_congr ((if_neg h51).trans (if_neg h53)) hV''
    · simp only [List.map_cons, List.map_nil, if_pos, if_neg h31, if_neg h51, if_neg h53]; exact hS

/-- Value. In `G₂` the long node has the single factor `W_{3k, a q}` at the short one. -/
theorem tSystemFactors_G2_long (q a : ℂˣ) (k : ℕ) (S : TypeOneModule CartanDatum.typeG2 q) :
    tSystemFactors CartanDatum.typeG2 q 1 k a S ↔ ∃ V : TypeOneModule _ q,
      IsKirillovReshetikhin CartanDatum.typeG2 q V 0 (3 * k) (a * q) ∧
        IsTensorProductList CartanDatum.typeG2 q [V] S := by
  rw [tSystemFactors_iff_of_unique (j := 0)
    (fun l => by fin_cases l <;> simp [CartanDatum.typeG2, CartanMatrix.G₂]),
    show tSystemParameters CartanDatum.typeG2 q 1 0 k a = [(3 * k, a * q)] by
      simp [tSystemParameters, qPow, CartanDatum.typeG2, CartanMatrix.G₂]]
  exact ⟨fun ⟨W, hW, hS⟩ => ⟨W (3 * k) (a * q), hW (3 * k, a * q) List.mem_cons_self, hS⟩,
    fun ⟨V, hV, hS⟩ => ⟨fun _ _ => V,
      fun p hp => by rw [List.mem_singleton.1 hp]; exact hV, hS⟩⟩

/-- Value. In `C₃`, with long last node, the middle node has both neighbours, in either order: the
short one with `W_{k, a q}`, the long one with the two halves of `k`. -/
theorem tSystemFactors_C3_middle (C : CartanDatum (Fin 3))
    (hC : C.cartan = !![2, -1, 0; -1, 2, -2; 0, -1, 2]) (hd : C.d = ![1, 1, 2]) (q a : ℂˣ)
    (k : ℕ) (S : TypeOneModule C q) (h : tSystemFactors C q 1 k a S) :
    ∃ U V V' : TypeOneModule C q, IsKirillovReshetikhin C q U 0 k (a * q) ∧
      IsKirillovReshetikhin C q V 2 ((k + 1) / 2) (a * q) ∧
        IsKirillovReshetikhin C q V' 2 (k / 2) (a * q ^ 3) ∧
          (IsTensorProductList C q [U, V, V'] S ∨ IsTensorProductList C q [V, V', U] S) := by
  obtain ⟨L, W, hnd, hL, hW, hS⟩ := h
  have hmem : ∀ l, l ∈ L ↔ l = 0 ∨ l = 2 := fun l => (hL l).trans (by
    fin_cases l <;> simp [hC] <;> decide)
  have h0 : tSystemParameters C q 1 0 k a = [(k, a * q)] := by
    simp [tSystemParameters, qPow, hC, hd]
  have h2 : tSystemParameters C q 1 2 k a = [((k + 1) / 2, a * q), (k / 2, a * q ^ 3)] := by
    simp [tSystemParameters, qPow, hC, hd]
  have hU := hW 0 ((hmem 0).2 (Or.inl rfl))
  have hV := hW 2 ((hmem 2).2 (Or.inr rfl))
  rw [h0] at hU
  rw [h2] at hV
  refine ⟨W 0 k (a * q), W 2 ((k + 1) / 2) (a * q), W 2 (k / 2) (a * q ^ 3),
    hU (k, a * q) List.mem_cons_self, hV ((k + 1) / 2, a * q) List.mem_cons_self,
    hV (k / 2, a * q ^ 3) (List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩
  rcases eq_pair_or_eq_pair_swap hnd hmem with rfl | rfl
  · rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, h0, h2] at hS
    exact Or.inl hS
  · rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, h0, h2] at hS
    exact Or.inr hS

/-- Example. The datum of type `C₃` used above exists. -/
theorem exists_typeC3 : ∃ C : CartanDatum (Fin 3),
    C.cartan = !![2, -1, 0; -1, 2, -2; 0, -1, 2] ∧ C.d = ![1, 1, 2] :=
  ⟨{ cartan := !![2, -1, 0; -1, 2, -2; 0, -1, 2], d := ![1, 1, 2],
     cartan_diag := by decide, d_pos := by decide,
     cartan_nonpos := fun i j h => by
       fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | decide,
     symm := by decide }, rfl, rfl⟩

end Branches

end QuantumAffineTSystemSanity

end QuantumGroup
