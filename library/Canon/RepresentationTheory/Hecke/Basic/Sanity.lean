import Canon.Lemmas.Coxeter.HeckeBraid
import Canon.Lemmas.Coxeter.SymmetricGroup
import Canon.RepresentationTheory.Hecke.BraidHom

/-!
# Tests for the Hecke algebra of a Coxeter system and its standard generators

The standard generators `h_s` are identified by what they do to the basis `δ_w` of the regular
module: `h_s δ_w = δ_{sw}` when `sw` is longer than `w`, and `h_s δ_w = δ_{sw} + (v⁻¹ - v) δ_w`
when it is shorter. The tests then give the relations that present the Hecke algebra (the
quadratic relation, also in the form `(h_s + v)(h_s - v⁻¹) = 0`, and the braid relations), the
inverse of `h_s`, and what distinguishes the `h_s` from the simple reflections of the Coxeter
group: `h_s` is not an involution. For the algebra itself they prove that an element is
determined by its value on `δ_1`, that every vector of the regular module is such a value, and
hence that the products of the `h_s` along reduced words form a basis indexed by `W`. The
symmetric group on three letters is the example: there `h_1 h_2 h_1 = h_2 h_1 h_2`,
`h_1 h_2 ≠ h_2 h_1`, and the Hecke algebra has rank six.
-/

namespace CoxeterSystem.HeckeBasicSanity

open LaurentPolynomial

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-! ### The generators on the regular module -/

/-- When `sw` is longer than `w`, the generator `h_s` sends `δ_w` to `δ_{sw}`. -/
theorem heckeUnit_apply_single_of_lt (i : B) (w : W)
    (h : cs.length w < cs.length (cs.simple i * w)) :
    ((cs.heckeUnit i : cs.heckeAlgebra) : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹]))
        (Finsupp.single w 1) =
      Finsupp.single (cs.simple i * w) 1 := by
  have h' : ¬cs.IsLeftDescent w i := fun hd => absurd h (Nat.lt_asymm hd)
  rw [heckeUnit_apply_single, if_neg h']

/-- When `sw` is shorter than `w`, the generator `h_s` sends `δ_w` to
`δ_{sw} + (v⁻¹ - v) δ_w`. -/
theorem heckeUnit_apply_single_of_gt (i : B) (w : W)
    (h : cs.length (cs.simple i * w) < cs.length w) :
    ((cs.heckeUnit i : cs.heckeAlgebra) : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹]))
        (Finsupp.single w 1) =
      Finsupp.single (cs.simple i * w) 1 +
        (T (-1) - T 1 : ℤ[T;T⁻¹]) • Finsupp.single w (1 : ℤ[T;T⁻¹]) := by
  have h' : cs.IsLeftDescent w i := h
  rw [heckeUnit_apply_single, if_pos h']

/-- `h_s δ_1 = δ_s`. -/
theorem heckeUnit_apply_single_one (i : B) :
    ((cs.heckeUnit i : cs.heckeAlgebra) : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹]))
        (Finsupp.single 1 1) =
      Finsupp.single (cs.simple i) 1 :=
  cs.heckeUnit_apply_single_one i

/-- `h_s δ_s = δ_1 + (v⁻¹ - v) δ_s`. -/
theorem heckeUnit_apply_single_simple (i : B) :
    ((cs.heckeUnit i : cs.heckeAlgebra) : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹]))
        (Finsupp.single (cs.simple i) 1) =
      Finsupp.single 1 1 +
        (T (-1) - T 1 : ℤ[T;T⁻¹]) • Finsupp.single (cs.simple i) (1 : ℤ[T;T⁻¹]) := by
  have h := heckeUnit_apply_single_of_gt cs i (cs.simple i)
    (by rw [simple_mul_simple_self, length_one, length_simple]; exact Nat.zero_lt_one)
  rwa [simple_mul_simple_self] at h

/-- The inverse of `h_s` sends `δ_1` to `δ_s + (v - v⁻¹) δ_1`. -/
theorem heckeUnit_inv_apply_single_one (i : B) :
    ((((cs.heckeUnit i)⁻¹ : cs.heckeAlgebraˣ) : cs.heckeAlgebra) :
        Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹])) (Finsupp.single 1 1) =
      Finsupp.single (cs.simple i) 1 +
        (T 1 - T (-1) : ℤ[T;T⁻¹]) • Finsupp.single (1 : W) (1 : ℤ[T;T⁻¹]) :=
  cs.heckeUnit_inv_apply_single_one i

/-! ### The relations -/

/-- The quadratic relation `h_s² = (v⁻¹ - v) h_s + 1`. -/
theorem heckeUnit_sq (i : B) :
    ((cs.heckeUnit i ^ 2 : cs.heckeAlgebraˣ) : cs.heckeAlgebra) =
      (T (-1) - T 1 : ℤ[T;T⁻¹]) • (cs.heckeUnit i : cs.heckeAlgebra) + 1 := by
  rw [sq, Units.val_mul, heckeUnit_mul_self, Algebra.smul_def, add_comm]

/-- The quadratic relation in factored form, `(h_s + v)(h_s - v⁻¹) = 0`. -/
theorem heckeUnit_add_mul_add_neg (i : B) :
    ((cs.heckeUnit i : cs.heckeAlgebra) + algebraMap ℤ[T;T⁻¹] cs.heckeAlgebra (T 1)) *
      ((cs.heckeUnit i : cs.heckeAlgebra) + algebraMap ℤ[T;T⁻¹] cs.heckeAlgebra (-T (-1))) = 0 := by
  have hq := cs.heckeUnit_mul_self i
  have hT : algebraMap ℤ[T;T⁻¹] cs.heckeAlgebra (T 1) *
      algebraMap ℤ[T;T⁻¹] cs.heckeAlgebra (-T (-1)) = algebraMap ℤ[T;T⁻¹] cs.heckeAlgebra (-1) := by
    rw [← map_mul, mul_neg, ← T_add, add_neg_cancel, T_zero]
  have hc := Algebra.commutes (-T (-1) : ℤ[T;T⁻¹]) (cs.heckeUnit i : cs.heckeAlgebra)
  rw [add_mul, mul_add, mul_add, hq, hT, ← hc]
  simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  module

/-- The inverse of `h_s` is `h_s + (v - v⁻¹)`: the product of the two is `1`. -/
theorem heckeUnit_mul_add (i : B) :
    (cs.heckeUnit i : cs.heckeAlgebra) *
      ((cs.heckeUnit i : cs.heckeAlgebra) +
        algebraMap ℤ[T;T⁻¹] cs.heckeAlgebra (T 1 - T (-1))) = 1 := by
  rw [← heckeUnit_inv_val, Units.mul_inv]

/-- The braid relations: for all `s`, `r` the alternating products of `h_s` and `h_r` with
`m_sr` factors agree, `⋯ h_s h_r = ⋯ h_r h_s`. -/
theorem heckeUnit_braid (i i' : B) :
    ((braidWord M i i').map cs.heckeUnit).prod = ((braidWord M i' i).map cs.heckeUnit).prod :=
  cs.braidRelationsHold_heckeUnit i i'

/-- When `m_sr = 2`, the generators `h_s` and `h_r` commute. -/
theorem heckeUnit_mul_comm_of_eq_two {i i' : B} (h : M i i' = 2) :
    cs.heckeUnit i * cs.heckeUnit i' = cs.heckeUnit i' * cs.heckeUnit i := by
  have hb := heckeUnit_braid cs i i'
  have h' : M i' i = 2 := by rw [M.symmetric, h]
  simpa [braidWord, h, h', alternatingWord] using hb

/-- When `m_sr = 3`, the generators satisfy `h_s h_r h_s = h_r h_s h_r`. -/
theorem heckeUnit_braid_of_eq_three {i i' : B} (h : M i i' = 3) :
    cs.heckeUnit i * cs.heckeUnit i' * cs.heckeUnit i =
      cs.heckeUnit i' * cs.heckeUnit i * cs.heckeUnit i' := by
  have hb := heckeUnit_braid cs i' i
  have h' : M i' i = 3 := by rw [M.symmetric, h]
  simpa [braidWord, h, h', alternatingWord, mul_assoc] using hb

/-! ### What the generators are not -/

/-- `h_s` is not the identity. -/
theorem heckeUnit_ne_one (i : B) : cs.heckeUnit i ≠ 1 :=
  cs.heckeUnit_ne_one i

/-- `h_s` is not an involution, unlike the simple reflection `s`. -/
theorem heckeUnit_sq_ne_one (i : B) : cs.heckeUnit i ^ 2 ≠ 1 :=
  cs.heckeUnit_sq_ne_one i

/-- `h_s` is not its own inverse. -/
theorem heckeUnit_inv_ne (i : B) : (cs.heckeUnit i)⁻¹ ≠ cs.heckeUnit i :=
  cs.heckeUnit_inv_ne i

/-- Distinct simple reflections have distinct generators. -/
theorem heckeUnit_ne_of_simple_ne {i j : B} (h : cs.simple i ≠ cs.simple j) :
    cs.heckeUnit i ≠ cs.heckeUnit j := by
  intro e
  have h1 := cs.heckeUnit_apply_single_one i
  rw [e, CoxeterSystem.heckeUnit_apply_single_one] at h1
  exact h (Finsupp.single_left_injective one_ne_zero h1).symm

/-! ### The standard basis -/

/-- The product of the `h_s` along a reduced word of `w` sends `δ_1` to `δ_w`. -/
theorem prod_heckeUnit_apply_single_one (ω : List B) (hω : cs.IsReduced ω) :
    ((((ω.map cs.heckeUnit).prod : cs.heckeAlgebraˣ) : cs.heckeAlgebra) :
        Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹])) (Finsupp.single 1 1) =
      Finsupp.single (cs.wordProd ω) 1 :=
  cs.prod_map_heckeUnit_apply_single_one ω hω

/-- The Hecke algebra is the Iwahori–Hecke algebra of the Coxeter system at the parameters
`a_s = v⁻¹ - v`, `b_s = 1` of the quadratic relation `T_s² = a_s T_s + b_s`. -/
theorem heckeAlgebra_eq_iwahoriHeckeAlgebra :
    cs.heckeAlgebra =
      cs.iwahoriHeckeAlgebra ⟨fun _ ↦ T (-1) - T 1, fun _ ↦ 1, fun _ _ _ ↦ ⟨rfl, rfl⟩⟩ := by
  unfold heckeAlgebra iwahoriHeckeAlgebra
  exact congrArg _ (congrArg _
    (funext fun i => HeckeBraid.heckeOperator_eq_iwahoriHeckeOperator cs i))

/-- An element of the Hecke algebra is determined by its value on `δ_1`. -/
theorem eq_of_apply_single_one_eq {a b : cs.heckeAlgebra}
    (h : (a : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹])) (Finsupp.single 1 1) =
      (b : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹])) (Finsupp.single 1 1)) : a = b := by
  have hle := (heckeAlgebra_eq_iwahoriHeckeAlgebra cs).le
  have h' : cs.evalOne ⟨fun _ ↦ T (-1) - T 1, fun _ ↦ 1, fun _ _ _ ↦ ⟨rfl, rfl⟩⟩ ⟨a.1, hle a.2⟩ =
      cs.evalOne ⟨fun _ ↦ T (-1) - T 1, fun _ ↦ 1, fun _ _ _ ↦ ⟨rfl, rfl⟩⟩ ⟨b.1, hle b.2⟩ := h
  exact Subtype.ext (Subtype.mk.inj (cs.evalOne_injective _ h'))

/-- Every vector of the regular module is the value on `δ_1` of an element of the Hecke
algebra. -/
theorem exists_apply_single_one_eq (f : W →₀ ℤ[T;T⁻¹]) :
    ∃ a : cs.heckeAlgebra, (a : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹])) (Finsupp.single 1 1) = f := by
  obtain ⟨x, hx⟩ := (cs.evalOne_bijective
    ⟨fun _ ↦ T (-1) - T 1, fun _ ↦ 1, fun _ _ _ ↦ ⟨rfl, rfl⟩⟩).2 f
  exact ⟨⟨x.1, (heckeAlgebra_eq_iwahoriHeckeAlgebra cs).ge x.2⟩, hx⟩

/-- The standard basis: the Hecke algebra has a basis `h_w`, `w ∈ W`, over `ℤ[v, v⁻¹]` in which
`h_w` is the product of the `h_s` along any reduced word of `w`. -/
theorem exists_basis_prod_heckeUnit :
    ∃ b : Module.Basis W ℤ[T;T⁻¹] cs.heckeAlgebra, ∀ ω : List B, cs.IsReduced ω →
      b (cs.wordProd ω) = ((ω.map cs.heckeUnit).prod : cs.heckeAlgebraˣ) := by
  let ev : cs.heckeAlgebra →ₗ[ℤ[T;T⁻¹]] (W →₀ ℤ[T;T⁻¹]) :=
    LinearMap.applyₗ (Finsupp.single 1 1) ∘ₗ cs.heckeAlgebra.val.toLinearMap
  have hev : Function.Bijective ev :=
    ⟨fun a b h => eq_of_apply_single_one_eq cs h, fun f => exists_apply_single_one_eq cs f⟩
  refine ⟨.ofRepr (LinearEquiv.ofBijective ev hev), fun ω hω => ?_⟩
  rw [Module.Basis.coe_ofRepr, LinearEquiv.symm_apply_eq]
  exact (prod_heckeUnit_apply_single_one cs ω hω).symm

/-- For a finite Coxeter group `W`, the Hecke algebra is free of rank the order of `W`. -/
theorem finrank_heckeAlgebra [Finite W] : Module.finrank ℤ[T;T⁻¹] cs.heckeAlgebra = Nat.card W := by
  obtain ⟨b, -⟩ := exists_basis_prod_heckeUnit cs
  exact Module.finrank_eq_nat_card_basis b

/-- A word in two distinct simple reflections is reduced. -/
theorem isReduced_pair {i j : B} (h : cs.simple i ≠ cs.simple j) : cs.IsReduced [i, j] := by
  have h1 : cs.wordProd [i, j] = cs.simple i * cs.simple j := by
    rw [wordProd_cons, wordProd_singleton]
  rw [IsReduced, h1, List.length_cons, List.length_singleton]
  rcases cs.length_mul_simple (cs.simple i) j with h2 | h2
  · rw [h2, length_simple]
  · exfalso
    rw [length_simple] at h2
    have h3 : cs.simple i * cs.simple j = 1 := cs.length_eq_zero_iff.1 (Nat.succ_injective h2)
    apply h
    rw [eq_comm, ← inv_simple, eq_comm]
    exact eq_inv_of_mul_eq_one_left h3

/-- If `s` and `r` do not commute in `W`, then `h_s` and `h_r` do not commute. -/
theorem heckeUnit_mul_ne {i j : B}
    (h : cs.simple i * cs.simple j ≠ cs.simple j * cs.simple i) :
    cs.heckeUnit i * cs.heckeUnit j ≠ cs.heckeUnit j * cs.heckeUnit i := by
  have hij : cs.simple i ≠ cs.simple j := fun e => h (by rw [e])
  intro he
  have h1 := prod_heckeUnit_apply_single_one cs [i, j] (isReduced_pair cs hij)
  have h2 := prod_heckeUnit_apply_single_one cs [j, i] (isReduced_pair cs hij.symm)
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h1 h2
  rw [he, h2, wordProd_cons, wordProd_singleton, wordProd_cons, wordProd_singleton] at h1
  exact h (Finsupp.single_left_injective one_ne_zero h1).symm

/-- The Hecke algebra is free on elements `H_w` with `H_1 = 1`, `H_s = h_s` and, on the right,
`H_w H_s = H_{ws}` when `ws` is longer than `w` and `H_w H_s = (v⁻¹ - v) H_w + H_{ws}` when it is
shorter. -/
theorem exists_basis_mul_heckeUnit :
    ∃ b : Module.Basis W ℤ[T;T⁻¹] cs.heckeAlgebra,
      b 1 = 1 ∧ (∀ i, b (cs.simple i) = cs.heckeUnit i) ∧
      ∀ w i, b w * cs.heckeUnit i =
        if cs.length w < cs.length (w * cs.simple i) then b (w * cs.simple i)
        else (T (-1) - T 1 : ℤ[T;T⁻¹]) • b w + b (w * cs.simple i) := by
  obtain ⟨b, hb⟩ := exists_basis_prod_heckeUnit cs
  have up : ∀ w i, cs.length w < cs.length (w * cs.simple i) →
      b w * cs.heckeUnit i = b (w * cs.simple i) := by
    intro w i h
    obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
    have hadd : cs.length (cs.wordProd ω * cs.simple i) = cs.length (cs.wordProd ω) + 1 := by
      rcases cs.length_mul_simple (cs.wordProd ω) i with e | e
      · exact e
      · omega
    have hr : cs.IsReduced (ω ++ [i]) := by
      rw [IsReduced, wordProd_append, wordProd_singleton, hadd, hω, List.length_append,
        List.length_singleton]
    have h2 := hb (ω ++ [i]) hr
    rw [wordProd_append, wordProd_singleton] at h2
    rw [h2, hb ω hω, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
      Units.val_mul]
  refine ⟨b, ?_, fun i => ?_, fun w i => ?_⟩
  · have h1 := hb [] (by simp [IsReduced])
    simpa using h1
  · have h1 := hb [i] (by simp [IsReduced])
    simpa using h1
  · split_ifs with h
    · exact up w i h
    · have hlt : cs.length (w * cs.simple i) < cs.length w := by
        rcases cs.length_mul_simple w i with e | e <;> omega
      have hup := up (w * cs.simple i) i (by rwa [simple_mul_simple_cancel_right])
      rw [simple_mul_simple_cancel_right] at hup
      rw [← hup, mul_assoc, heckeUnit_mul_self, mul_add, mul_one, Algebra.smul_def]
      rw [← mul_assoc, ← mul_assoc, Algebra.commutes]
      abel

/-! ### The braid group -/

/-- The `h_s` are the values of a homomorphism from the braid group `B_W` to the units of the
Hecke algebra, and of exactly one. -/
theorem existsUnique_braidGroupHom :
    ∃! φ : M.BraidGroup →* cs.heckeAlgebraˣ, ∀ i, φ (M.braidGenerator i) = cs.heckeUnit i := by
  refine ⟨cs.braidHeckeHom, fun i => PresentedGroup.toGroup.of _, fun φ hφ => ?_⟩
  exact CoxeterMatrix.BraidGroup.hom_ext fun i =>
    (hφ i).trans (PresentedGroup.toGroup.of _).symm

/-- The canonical homomorphism `B_W → H(W)` takes `σ_s` to `h_s`. -/
theorem braidHeckeHom_generator_eq_heckeUnit (i : B) :
    cs.braidHeckeHom (M.braidGenerator i) = cs.heckeUnit i :=
  PresentedGroup.toGroup.of _

/-! ### The symmetric group on three letters -/

/-- In the Hecke algebra of the symmetric group on three letters, the two generators satisfy
the braid relation `h₁ h₂ h₁ = h₂ h₁ h₂`. -/
theorem perm_heckeUnit_braid :
    (Equiv.Perm.coxeterSystem 2).heckeUnit 0 * (Equiv.Perm.coxeterSystem 2).heckeUnit 1 *
        (Equiv.Perm.coxeterSystem 2).heckeUnit 0 =
      (Equiv.Perm.coxeterSystem 2).heckeUnit 1 * (Equiv.Perm.coxeterSystem 2).heckeUnit 0 *
        (Equiv.Perm.coxeterSystem 2).heckeUnit 1 :=
  heckeUnit_braid_of_eq_three _ (by decide)

/-- In the Hecke algebra of the symmetric group on three letters, the two generators do not
commute. -/
theorem perm_heckeUnit_mul_ne :
    (Equiv.Perm.coxeterSystem 2).heckeUnit 0 * (Equiv.Perm.coxeterSystem 2).heckeUnit 1 ≠
      (Equiv.Perm.coxeterSystem 2).heckeUnit 1 * (Equiv.Perm.coxeterSystem 2).heckeUnit 0 := by
  apply heckeUnit_mul_ne
  rw [Equiv.Perm.coxeterSystem_simple, Equiv.Perm.coxeterSystem_simple]
  decide

/-- The Hecke algebra of the symmetric group on three letters has rank six. -/
theorem perm_finrank_heckeAlgebra :
    Module.finrank ℤ[T;T⁻¹] (Equiv.Perm.coxeterSystem 2).heckeAlgebra = 6 := by
  rw [finrank_heckeAlgebra, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  rfl

/-! ### The Kazhdan–Lusztig generators -/

/-- `b_s δ_1 = δ_s + v δ_1`. -/
theorem klGenerator_apply_single_one (i : B) :
    (cs.klGenerator i : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹])) (Finsupp.single 1 1) =
      Finsupp.single (cs.simple i) 1 + Finsupp.single 1 (T 1) := by
  rw [show cs.klGenerator i = (cs.heckeUnit i : cs.heckeAlgebra) + algebraMap _ _ (T 1) from rfl]
  simp only [Subalgebra.coe_add, Subalgebra.coe_algebraMap, LinearMap.add_apply,
    Module.algebraMap_end_apply, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [heckeUnit_apply_single_one cs i]

/-- `b_s² = (v + v⁻¹) b_s`. -/
theorem klGenerator_mul_self (i : B) :
    cs.klGenerator i * cs.klGenerator i = (T 1 + T (-1) : ℤ[T;T⁻¹]) • cs.klGenerator i := by
  have hq := cs.heckeUnit_mul_self i
  rw [show cs.klGenerator i = (cs.heckeUnit i : cs.heckeAlgebra) + algebraMap _ _ (T 1) from rfl]
  simp only [Algebra.algebraMap_eq_smul_one, add_mul, mul_add, hq, smul_mul_assoc,
    mul_smul_comm, one_mul]
  have hT : (T (-1) : ℤ[T;T⁻¹]) * T 1 = 1 := by rw [← T_add, neg_add_cancel, T_zero]
  match_scalars
  all_goals ring_nf
  all_goals linear_combination -hT

/-- The Hecke algebra is generated by the `b_s` as an algebra. -/
theorem adjoin_range_klGenerator :
    Algebra.adjoin ℤ[T;T⁻¹] (Set.range cs.klGenerator) = ⊤ := by
  let S := (Algebra.adjoin ℤ[T;T⁻¹] (Set.range cs.klGenerator)).map cs.heckeAlgebra.val
  have hle : cs.heckeAlgebra ≤ S := Algebra.adjoin_le fun y ⟨i, hi⟩ => by
    refine ⟨cs.klGenerator i + algebraMap _ _ (-T 1),
      add_mem (Algebra.subset_adjoin ⟨i, rfl⟩) (Subalgebra.algebraMap_mem _ _), ?_⟩
    have e : cs.klGenerator i + algebraMap ℤ[T;T⁻¹] _ (-T 1) = cs.heckeGenerator i := by
      rw [klGenerator, add_assoc, ← map_add, add_neg_cancel, map_zero, add_zero]
    exact (congrArg Subtype.val e).trans hi
  refine top_le_iff.1 fun x _ => ?_
  obtain ⟨y, hy, hxy⟩ := hle x.2
  rwa [← Subtype.val_injective hxy]

/-- The empty monomial is `1`. -/
theorem klMonomial_nil : cs.klMonomial [] = 1 := rfl

/-- The monomial multiplies the generators in the order of the word. -/
theorem klMonomial_pair (i j : B) :
    cs.klMonomial [i, j] = cs.klGenerator i * cs.klGenerator j := by
  simp [klMonomial]

/-- A word followed by another gives the product of their monomials. -/
theorem klMonomial_append (l l' : List B) :
    cs.klMonomial (l ++ l') = cs.klMonomial l * cs.klMonomial l' := by
  simp [klMonomial]

end CoxeterSystem.HeckeBasicSanity
