import Canon.Skein.QuantumTrace.ChekhovFock
import Canon.Lemmas.QuantumTorus.Presentation
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

noncomputable section

open CombinatorialTriangulation LinearMap.BilinForm.QuantumTorus

variable (R : Type*) [CommRing R]

/-- The standard pairing `det` on `ℤ²`. -/
def stdForm : LinearMap.BilinForm ℤ (ℤ × ℤ) :=
  (LinearMap.mul ℤ ℤ).compl₁₂ (LinearMap.fst ℤ ℤ ℤ) (LinearMap.snd ℤ ℤ ℤ) -
    (LinearMap.mul ℤ ℤ).compl₁₂ (LinearMap.snd ℤ ℤ ℤ) (LinearMap.fst ℤ ℤ ℤ)

theorem stdForm_apply (x y : ℤ × ℤ) : stdForm x y = x.1 * y.2 - x.2 * y.1 := by simp [stdForm]

/-- A quadratic pair's form vanishes on the diagonal. -/
theorem QuadraticPair.form_self (P : QuadraticPair) (x : P.carrier) : P.form x x = 0 := by
  have := P.skew x x; omega

/-- The pairing of `E ⊕ F` is the sum of the pairings. -/
theorem QuadraticPair.sum_form (P Q : QuadraticPair) (x y : P.carrier × Q.carrier) :
    (P.sum Q).form x y = P.form x.1 y.1 + Q.form x.2 y.2 :=
  rfl

/-- The symplectic lattice `(ℤ², det)` as a quadratic pair. -/
def stdPair : QuadraticPair where
  carrier := ℤ × ℤ
  form := stdForm
  skew x y := by rw [stdForm_apply, stdForm_apply]; ring

/-- `(ℤ, 0)`, the rank-one lattice with the zero pairing. -/
def intZeroPair : QuadraticPair where
  carrier := ℤ
  form := 0
  skew _ _ := rfl

/-- In the symplectic quadratic pair `ℤ²`, `((1,0), (0,1)) = 1`. -/
theorem stdPair_form : stdPair.form (1, 0) (0, 1) = 1 := by
  change stdForm _ _ = _; rw [stdForm_apply]; rfl

open CategoryTheory in
/-- No morphism of quadratic pairs `(ℤ², det) → (ℤ, 0)`: it would have to kill the pairing. -/
theorem isEmpty_hom_stdPair_intZeroPair : IsEmpty (stdPair ⟶ intZeroPair) :=
  ⟨fun f => absurd ((f.2 (1, 0) (0, 1)).trans stdPair_form) zero_ne_one⟩

open CategoryTheory MonoidalCategory in
/-- Degenerate case: the zero pair, the unit of `⊕`, is initial in `QP`. -/
theorem QuadraticPair.zero_hom_unique (P : QuadraticPair) :
    Nonempty (𝟙_ QuadraticPair ⟶ P) ∧ Subsingleton (𝟙_ QuadraticPair ⟶ P) := by
  refine ⟨⟨⟨0, fun _ _ => ?_⟩⟩, ⟨fun f g => QuadraticPair.hom_ext fun x => ?_⟩⟩
  · rw [LinearMap.zero_apply, map_zero, LinearMap.zero_apply]; rfl
  · rw [show x = 0 from Subsingleton.elim (α := PUnit) _ _, map_zero, map_zero]

/-- `e ∈ E_N` iff `N` divides every `(e, e')`. -/
theorem mem_leftKernelMod {E : Type*} [AddCommGroup E] (B : LinearMap.BilinForm ℤ E) (N : ℕ)
    (e : E) : e ∈ B.leftKernelMod N ↔ ∀ e', (N : ℤ) ∣ B e e' := by
  simp [LinearMap.BilinForm.leftKernelMod, AddSubgroup.mem_iInf, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- For `det` on `ℤ²`, `(2,0) ∈ E_2` and `(1,0) ∉ E_2`. -/
theorem leftKernelMod_std :
    ((2, 0) : ℤ × ℤ) ∈ stdForm.leftKernelMod 2 ∧ ((1, 0) : ℤ × ℤ) ∉ stdForm.leftKernelMod 2 := by
  rw [mem_leftKernelMod, mem_leftKernelMod]
  refine ⟨fun e => ⟨e.2, by rw [stdForm_apply]; ring⟩, fun h => absurd (h (0, 1)) ?_⟩
  rw [stdForm_apply]; decide

/-- `E_1 = E`: every pairing vanishes mod 1. -/
theorem leftKernelMod_one {E : Type*} [AddCommGroup E] (B : LinearMap.BilinForm ℤ E) :
    B.leftKernelMod 1 = ⊤ :=
  eq_top_iff.2 fun e _ => (mem_leftKernelMod B 1 e).2 fun _ => by simp

variable {R} {E : Type*} [AddCommGroup E] {ω : Rˣ} {B : LinearMap.BilinForm ℤ E}

/-- `Z_a Z_b = ω^{(a,b)} Z_{a+b}` in `T_ω(E)`. -/
theorem LinearMap.BilinForm.QuantumTorus.monomial_mul (a b : E) :
    monomial R ω B a * monomial R ω B b = algebraMap R _ ↑(ω ^ B a b) * monomial R ω B (a + b) := by
  simp only [monomial]
  rw [← map_mul, ← AlgHom.commutes (RingQuot.mkAlgHom R _), ← map_mul]
  exact RingQuot.mkAlgHom_rel R (Or.inl ⟨a, b, rfl, rfl⟩)

/-- `Z_0 = 1` in `T_ω(E)`. -/
theorem LinearMap.BilinForm.QuantumTorus.monomial_zero_chekhovFock : monomial R ω B 0 = 1 :=
  Eq.trans (RingQuot.mkAlgHom_rel R (Or.inr ⟨rfl, rfl⟩)) (map_one _)

/-- `map f (Z_a) = Z_{f a}`. -/
theorem LinearMap.BilinForm.QuantumTorus.map_monomial {F : Type*} [AddCommGroup F] {ω' : Rˣ}
    {B' : LinearMap.BilinForm ℤ F} (f : E →+ F) (hf : ∀ a b, ω' ^ B' (f a) (f b) = ω ^ B a b)
    (a : E) : map f hf (monomial R ω B a) = monomial R ω' B' (f a) := by
  simp [map, monomial]

/-- `Fr_ω(Z_a) = Z_{Na}`. -/
theorem LinearMap.BilinForm.QuantumTorus.frobenius_monomial (N : ℕ) (a : E) :
    frobenius ω B N (monomial R _ B a) = monomial R ω B (N • a) :=
  map_monomial _ _ a

/-- For an alternating form, `Fr_ω(Z_a) = Z_a^N`. -/
theorem LinearMap.BilinForm.QuantumTorus.frobenius_monomial_eq_pow (hB : ∀ a, B a a = 0) (N : ℕ)
    (a : E) :
    frobenius ω B N (monomial R _ B a) = monomial R ω B a ^ N := by
  rw [frobenius_monomial]
  induction N with
  | zero => simp [monomial_zero_chekhovFock]
  | succ n ih => rw [pow_succ, ← ih, monomial_mul, succ_nsmul]; simp [map_nsmul, hB]

/-- If `ω^{2N} = 1` and the form is skew, `Fr_ω(Z_a)` commutes with every `Z_b`. -/
theorem LinearMap.BilinForm.QuantumTorus.frobenius_monomial_comm (hB : ∀ a b, B a b = -B b a)
    (N : ℕ) (hω : ω ^ (2 * (N : ℤ)) = 1) (a b : E) :
    frobenius ω B N (monomial R _ B a) * monomial R ω B b =
      monomial R ω B b * frobenius ω B N (monomial R _ B a) := by
  have h : ω ^ B (N • a) b = ω ^ B b (N • a) := by
    rw [hB b (N • a), zpow_neg, eq_inv_iff_mul_eq_one, ← zpow_add, ← two_mul, map_nsmul,
      LinearMap.smul_apply, nsmul_eq_mul, ← mul_assoc, zpow_mul, hω, one_zpow]
  rw [frobenius_monomial, monomial_mul, monomial_mul, add_comm, h]

/-- `Fr_ω` for `N = 0` (degenerate case): every `Z_a` goes to `1`. -/
theorem LinearMap.BilinForm.QuantumTorus.frobenius_zero_monomial (a : E) :
    frobenius ω B 0 (monomial R _ B a) = 1 := by
  rw [frobenius_monomial, zero_smul, monomial_zero_chekhovFock]

namespace LinearMap.BilinForm.QuantumTorus

variable (ω B) in
/-- The operator `δ_c ↦ ω^{(a,c)} δ_{a+c}` on `R[E]`. -/
def regularOp (a : E) : Module.End R (AddMonoidAlgebra R E) :=
  (AddMonoidAlgebra.basis E R).constr R fun c => .single (a + c) ↑(ω ^ B a c)

theorem regularOp_single (a c : E) (r : R) :
    regularOp ω B a (.single c r) = .single (a + c) (r * ↑(ω ^ B a c)) := by
  rw [← mul_one r, ← AddMonoidAlgebra.smul_single', map_smul, ← AddMonoidAlgebra.basis_apply,
    regularOp, Module.Basis.constr_basis, AddMonoidAlgebra.smul_single', mul_one]

variable (ω B) in
/-- The twisted regular representation `T_ω(E) → End_R R[E]`, `Z_a δ_c = ω^{(a,c)} δ_{a+c}`. -/
def regularRep : B.QuantumTorus R ω →ₐ[R] Module.End R (AddMonoidAlgebra R E) :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R (regularOp ω B), by
    rintro x y (⟨a, b, rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp only [map_mul, AlgHom.commutes, FreeAlgebra.lift_ι_apply]
      refine (AddMonoidAlgebra.basis E R).ext fun c => ?_
      rw [AddMonoidAlgebra.basis_apply, Module.End.mul_apply, Module.End.mul_apply,
        Module.algebraMap_end_apply, regularOp_single, regularOp_single, regularOp_single,
        AddMonoidAlgebra.smul_single', ← add_assoc]
      congr 1
      simp only [one_mul, ← Units.val_mul, ← zpow_add, map_add,
        LinearMap.add_apply]
      ring_nf
    · simp only [FreeAlgebra.lift_ι_apply, map_one]
      refine (AddMonoidAlgebra.basis E R).ext fun c => ?_
      rw [AddMonoidAlgebra.basis_apply, regularOp_single, zero_add, map_zero,
        LinearMap.zero_apply, zpow_zero, Units.val_one, mul_one, Module.End.one_apply]⟩

/-- `Z_a δ_0 = δ_a` in the regular representation. -/
theorem regularRep_monomial_single_zero (a : E) :
    regularRep ω B (monomial R ω B a) (.single 0 1) = .single a 1 := by
  rw [monomial, regularRep, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply,
    regularOp_single, add_zero, map_zero, zpow_zero, Units.val_one, mul_one]

/-- The monomials `Z_a` are linearly independent in `T_ω(E)`. -/
theorem linearIndependent_monomial : LinearIndependent R (monomial R ω B) := by
  refine LinearIndependent.of_comp
    ((LinearMap.applyₗ (AddMonoidAlgebra.single (0 : E) (1 : R))).comp
      (regularRep ω B).toLinearMap) ?_
  convert (AddMonoidAlgebra.basis E R).linearIndependent using 1
  funext a
  rw [Function.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    LinearMap.applyₗ_apply_apply, regularRep_monomial_single_zero, AddMonoidAlgebra.basis_apply]

/-- Over a nontrivial ring, `Z_a = Z_b` only if `a = b`. -/
theorem monomial_injective [Nontrivial R] : Function.Injective (monomial R ω B) :=
  linearIndependent_monomial.injective

/-- The monomials `Z_a` span `T_ω(E)`. -/
theorem span_monomial : Submodule.span R (Set.range (monomial R ω B)) = ⊤ := by
  refine eq_top_iff.2 ?_
  rintro x -
  obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective R _ x
  induction x using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, ← monomial_zero_chekhovFock]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  | grade1 a => exact Submodule.subset_span ⟨a, rfl⟩
  | mul x y hx hy =>
    have h := Submodule.mul_mem_mul hx hy
    rw [Submodule.span_mul_span, ← map_mul] at h
    refine Submodule.span_le.2 ?_ h
    rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    dsimp only
    rw [SetLike.mem_coe, monomial_mul, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy

variable (ω B) in
/-- The monomial basis `{Z_a}` of `T_ω(E)`. -/
def monomialBasis : Module.Basis E R (B.QuantumTorus R ω) :=
  .mk linearIndependent_monomial span_monomial.ge

/-- `map f` is injective when `f` is. -/
theorem map_injective {F : Type*} [AddCommGroup F] {ω' : Rˣ} {B' : LinearMap.BilinForm ℤ F}
    (f : E →+ F) (hf : ∀ a b, ω' ^ B' (f a) (f b) = ω ^ B a b) (hfi : Function.Injective f) :
    Function.Injective (map f hf) := by
  have hli : LinearIndependent R (map f hf ∘ monomial R ω B) := by
    rw [show map f hf ∘ monomial R ω B = monomial R ω' B' ∘ f from funext (map_monomial f hf)]
    exact linearIndependent_monomial.comp f hfi
  have hb : ∀ z, map f hf z =
      Finsupp.linearCombination R (map f hf ∘ monomial R ω B) ((monomialBasis ω B).repr z) :=
    fun z => by
      conv_lhs => rw [← (monomialBasis ω B).linearCombination_repr z]
      rw [monomialBasis, Module.Basis.coe_mk]
      exact Finsupp.apply_linearCombination R (map f hf).toLinearMap _ _
  intro x y h
  rw [hb, hb] at h
  exact (monomialBasis ω B).repr.injective (hli h)

/-- `Fr_ω` is injective for `N > 0` on a torsion-free lattice. -/
theorem frobenius_injective [IsAddTorsionFree E] {N : ℕ} (hN : 0 < N) :
    Function.Injective (frobenius ω B N) :=
  map_injective _ _ (nsmul_right_injective hN.ne')

/-- `Fr_ω(Z_a) = Z_{Na}` with `N` the order of `ω²`. -/
theorem frobeniusOfOrder_monomial (h : ∀ a b, ω ^ ((orderOf (ω ^ 2) : ℤ) ^ 2 * B a b) = 1)
    (a : E) : frobeniusOfOrder ω B h (monomial R 1 B a) = monomial R ω B (orderOf (ω ^ 2) • a) :=
  map_monomial _ _ a

/-- Over `ZMod 5` with `ω = 2` (`ω²` of order `2`, `ω` of order `4`) on `(ℤ², det)`:
`Fr_ω(Z_{(1,0)}) = Z_{(2,0)}`, and `Z_{(2,0)} ≠ Z_{(4,0)}`. The exponent is `2`, the order of `ω²`,
not `4`, the order of `ω`. -/
theorem frobeniusOfOrder_zmodFive_std :
    ∀ h, frobeniusOfOrder (⟨2, 3, by decide, by decide⟩ : (ZMod 5)ˣ)
        ((LinearMap.mul ℤ ℤ).compl₁₂ (LinearMap.fst ℤ ℤ ℤ) (LinearMap.snd ℤ ℤ ℤ) -
          (LinearMap.mul ℤ ℤ).compl₁₂ (LinearMap.snd ℤ ℤ ℤ) (LinearMap.fst ℤ ℤ ℤ)) h
        (monomial (ZMod 5) 1
          ((LinearMap.mul ℤ ℤ).compl₁₂ (LinearMap.fst ℤ ℤ ℤ) (LinearMap.snd ℤ ℤ ℤ) -
            (LinearMap.mul ℤ ℤ).compl₁₂ (LinearMap.snd ℤ ℤ ℤ) (LinearMap.fst ℤ ℤ ℤ)) (1, 0)) =
        monomial (ZMod 5) ⟨2, 3, by decide, by decide⟩
          ((LinearMap.mul ℤ ℤ).compl₁₂ (LinearMap.fst ℤ ℤ ℤ) (LinearMap.snd ℤ ℤ ℤ) -
            (LinearMap.mul ℤ ℤ).compl₁₂ (LinearMap.snd ℤ ℤ ℤ) (LinearMap.fst ℤ ℤ ℤ)) (2, 0) ∧
      monomial (ZMod 5) ⟨2, 3, by decide, by decide⟩
          ((LinearMap.mul ℤ ℤ).compl₁₂ (LinearMap.fst ℤ ℤ ℤ) (LinearMap.snd ℤ ℤ ℤ) -
            (LinearMap.mul ℤ ℤ).compl₁₂ (LinearMap.snd ℤ ℤ ℤ) (LinearMap.fst ℤ ℤ ℤ)) (2, 0) ≠
        monomial (ZMod 5) ⟨2, 3, by decide, by decide⟩
          ((LinearMap.mul ℤ ℤ).compl₁₂ (LinearMap.fst ℤ ℤ ℤ) (LinearMap.snd ℤ ℤ ℤ) -
            (LinearMap.mul ℤ ℤ).compl₁₂ (LinearMap.snd ℤ ℤ ℤ) (LinearMap.fst ℤ ℤ ℤ)) (4, 0) := by
  intro h
  have hN : orderOf ((⟨2, 3, by decide, by decide⟩ : (ZMod 5)ˣ) ^ 2) = 2 :=
    orderOf_eq_prime (by decide) (by decide)
  have : Fact (1 < 5) := ⟨by decide⟩
  refine ⟨?_, fun he => absurd (monomial_injective he) (by decide)⟩
  refine (map_monomial _ _ _).trans ?_
  rw [AddMonoidHom.mk'_apply, hN]
  rfl

end LinearMap.BilinForm.QuantumTorus

/-- `{[x],[y]} = 2(x,y)[x+y]`. -/
theorem AddMonoidAlgebra.poissonBracket_single (B : LinearMap.BilinForm ℤ E) (x y : E) :
    poissonBracket R B (single x 1) (single y 1) = single (x + y) (2 * B x y : R) := by
  simp [poissonBracket, ← AddMonoidAlgebra.basis_apply]

/-- For `det` on `ℤ²`, `{[(1,0)],[(0,1)]} = 2[(1,1)]`. -/
theorem AddMonoidAlgebra.poissonBracket_single_std :
    AddMonoidAlgebra.poissonBracket ℤ stdForm (.single (1, 0) 1) (.single (0, 1) 1) =
      .single (1, 1) 2 := by
  rw [AddMonoidAlgebra.poissonBracket_single, stdForm_apply]; norm_num

/-- For an alternating form, `{[x],[x]} = 0`. -/
theorem AddMonoidAlgebra.poissonBracket_single_self (hB : ∀ a, B a a = 0) (x : E) :
    poissonBracket R B (single x 1) (single x 1) = 0 := by
  rw [poissonBracket_single, hB]; simp

/-- One triangle with sides `0, 1, 2` counter-clockwise. -/
abbrev triangle : CombinatorialTriangulation where
  Edge := Fin 3
  Face := Unit
  side _ i := i
  card_side e := by rw [Nat.card_eq_fintype_card]; revert e; decide

/-- Every edge of a triangulation is a side of some face. -/
theorem CombinatorialTriangulation.exists_side (Δ : CombinatorialTriangulation) (e : Δ.Edge) :
    ∃ T i, Δ.side T i = e := by
  have h := Δ.card_side e
  have : 0 < Nat.card {p : Δ.Face × Fin 3 // Δ.side p.1 p.2 = e} := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; omega
  obtain ⟨⟨⟨T, i⟩, hp⟩⟩ := Nat.card_pos_iff.1 this |>.1
  exact ⟨T, i, hp⟩

/-- `δ₀` is not balanced on the triangle. -/
theorem triangle_single_not_mem : (Pi.single 0 1 : Fin 3 → ℤ) ∉ triangle.balancedMaps := fun h => by
  have := h (); revert this; decide

/-- `δ₀ + δ₁` is balanced on the triangle. -/
theorem triangle_pair_mem : (Pi.single 0 1 + Pi.single 1 1 : Fin 3 → ℤ) ∈ triangle.balancedMaps :=
  fun T => by cases T; decide

/-- On the triangle, `(δ₀, δ₁)^{WP} = 1`: `e₁` follows `e₀` counter-clockwise. -/
theorem triangle_weilPetersson : triangle.weilPetersson (Pi.single 0 1) (Pi.single 1 1) = 1 := by
  decide

/-- The Weil–Petersson form is alternating. -/
theorem weilPetersson_self (Δ : CombinatorialTriangulation) (k : Δ.Edge → ℤ) :
    Δ.weilPetersson k k = 0 := by
  simp [weilPetersson, mul_comm]

/-- On the triangle, `X₀ X₁ = ω⁸ X₁ X₀` (Bonahon–Wong). -/
theorem triangle_edgeGenerator_comm (ω : Rˣ) :
    triangle.edgeGenerator R ω 0 * triangle.edgeGenerator R ω 1 =
      algebraMap R _ ↑(ω ^ (8 : ℤ)) *
        (triangle.edgeGenerator R ω 1 * triangle.edgeGenerator R ω 0) := by
  simp only [edgeGenerator, balancedMonomial, monomial_mul]
  rw [add_comm (triangle.edgeBalanced 1), ← mul_assoc, ← map_mul, ← Units.val_mul, ← zpow_add]
  rw [show (triangle.weilPetersson.compl₁₂ triangle.balancedMaps.subtype
      triangle.balancedMaps.subtype) (triangle.edgeBalanced 0) (triangle.edgeBalanced 1) =
    8 + (triangle.weilPetersson.compl₁₂ triangle.balancedMaps.subtype
      triangle.balancedMaps.subtype) (triangle.edgeBalanced 1) (triangle.edgeBalanced 0) by
    decide]

/-- `Z^0 = 1` (degenerate case). -/
theorem balancedMonomial_zero (Δ : CombinatorialTriangulation) (ω : Rˣ) :
    Δ.balancedMonomial R ω 0 = 1 :=
  monomial_zero_chekhovFock

/-- The balanced monomials of the triangle are linearly independent. -/
theorem triangle_linearIndependent_balancedMonomial (ω : Rˣ) :
    LinearIndependent R (triangle.balancedMonomial R ω) :=
  linearIndependent_monomial

/-- On the triangle, `X₀ ≠ X₁` over a nontrivial ring. -/
theorem triangle_edgeGenerator_ne [Nontrivial R] (ω : Rˣ) :
    triangle.edgeGenerator R ω 0 ≠ triangle.edgeGenerator R ω 1 := fun h =>
  absurd (congrArg (fun k : triangle.balancedMaps => k.1 0) (monomial_injective h)) (by decide)

/-- `X_e` is a unit: `X_e Z^{-k_e} = 1`. -/
theorem edgeGenerator_mul_inv (Δ : CombinatorialTriangulation) (ω : Rˣ) (e : Δ.Edge) :
    Δ.edgeGenerator R ω e * Δ.balancedMonomial R ω (-Δ.edgeBalanced e) = 1 := by
  rw [edgeGenerator, balancedMonomial, balancedMonomial, monomial_mul, add_neg_cancel,
    monomial_zero_chekhovFock]
  simp [weilPetersson_self]

/-- `[k_e] = 0`. -/
theorem gradingClass_edgeBalanced (Δ : CombinatorialTriangulation) (e : Δ.Edge) :
    Δ.gradingClass (Δ.edgeBalanced e) = 0 := by
  apply Subtype.ext; funext e'
  by_cases h : e' = e <;> simp [gradingClass, edgeBalanced, h]
  rfl

/-- On the triangle, `[δ₀ + δ₁] ≠ 0`. -/
theorem triangle_gradingClass_ne_zero :
    triangle.gradingClass ⟨_, triangle_pair_mem⟩ ≠ 0 := by
  intro h
  have := congrArg (fun χ : triangle.gradingGroup => (χ : Fin 3 → ZMod 2) 0) h
  revert this; decide

/-- `X_e` lies in the degree-`0` piece. -/
theorem edgeGenerator_mem_gradedPiece_zero (Δ : CombinatorialTriangulation) (ω : Rˣ) (e : Δ.Edge) :
    Δ.edgeGenerator R ω e ∈ Δ.gradedPiece R ω 0 :=
  Submodule.subset_span ⟨_, gradingClass_edgeBalanced Δ e, rfl⟩

/-- `1` lies in the degree-`0` piece. -/
theorem one_mem_gradedPiece_zero (Δ : CombinatorialTriangulation) (ω : Rˣ) :
    (1 : Δ.BalancedChekhovFock R ω) ∈ Δ.gradedPiece R ω 0 := by
  rw [← monomial_zero_chekhovFock]
  exact Submodule.subset_span ⟨0, map_zero _, rfl⟩

/-- On the triangle, `Z^{δ₀+δ₁} ∉ Z_ω^{(0)}` over a nontrivial ring. -/
theorem triangle_pair_not_mem_gradedPiece_zero [Nontrivial R] (ω : Rˣ) :
    triangle.balancedMonomial R ω ⟨_, triangle_pair_mem⟩ ∉ triangle.gradedPiece R ω 0 :=
  linearIndependent_monomial.notMem_span_image triangle_gradingClass_ne_zero

/-- The graded pieces are multiplicative: `Z^{(χ)} Z^{(χ')} ⊆ Z^{(χ+χ')}`. -/
theorem gradedPiece_mul_le (Δ : CombinatorialTriangulation) (ω : Rˣ) (χ χ' : Δ.gradingGroup) :
    Δ.gradedPiece R ω χ * Δ.gradedPiece R ω χ' ≤ Δ.gradedPiece R ω (χ + χ') := by
  rw [gradedPiece, gradedPiece, Submodule.span_mul_span]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨_, ⟨k, hk, rfl⟩, _, ⟨l, hl, rfl⟩, rfl⟩
  dsimp only
  rw [SetLike.mem_coe, balancedMonomial, balancedMonomial, monomial_mul, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨k + l, ?_, rfl⟩)
  change Δ.gradingClass (k + l) = χ + χ'
  rw [map_add, show Δ.gradingClass k = χ from hk, show Δ.gradingClass l = χ' from hl]

/-- Two disjoint triangles, sides `3T, 3T+1, 3T+2`. -/
abbrev twoTriangles : CombinatorialTriangulation where
  Edge := Fin 6
  Face := Fin 2
  side T i := ⟨3 * T.1 + i.1, by omega⟩
  card_side e := by rw [Nat.card_eq_fintype_card]; revert e; decide

/-- The edge `5` glued onto `2`. -/
def squareEdge (e : Fin 6) : Fin 5 := if h : e.1 < 5 then ⟨e.1, h⟩ else 2

/-- The square: the two triangles glued along their third sides. -/
abbrev square : CombinatorialTriangulation where
  Edge := Fin 5
  Face := Fin 2
  side T i := squareEdge ⟨3 * T.1 + i.1, by omega⟩
  card_side e := by rw [Nat.card_eq_fintype_card]; revert e; decide

/-- The gluing of the boundary arcs `2` and `5`. -/
def squareGluing : twoTriangles.Gluing square (2 : Fin 6) (5 : Fin 6) where
  a_ne_b := by decide
  card_eq_one e he := by rw [Nat.card_eq_fintype_card]; revert e; decide
  edgeMap := squareEdge
  faceEquiv := Equiv.refl _
  side_faceEquiv _ _ := rfl
  edgeMap_eq_iff := by decide

/-- `θ_{a#b}(X_c) = X_a X_b`. -/
theorem squareGluing_theta (ω : Rˣ) :
    squareGluing.theta R ω (square.edgeGenerator R ω 2) =
      twoTriangles.edgeGenerator R ω 2 * twoTriangles.edgeGenerator R ω 5 := by
  simp only [Gluing.theta, edgeGenerator, balancedMonomial, map_monomial,
    monomial_mul]
  rw [show (twoTriangles.weilPetersson.compl₁₂ twoTriangles.balancedMaps.subtype
      twoTriangles.balancedMaps.subtype) (twoTriangles.edgeBalanced 2)
      (twoTriangles.edgeBalanced 5) = 0 by
    decide,
    zpow_zero, Units.val_one, map_one, one_mul]
  congr 1
  decide

/-- The edge map of a gluing is onto: every edge of `Δ_{a#b}` is a side of a face. -/
theorem CombinatorialTriangulation.Gluing.edgeMap_surjective {Δ Δ' : CombinatorialTriangulation}
    {a b : Δ.Edge} (g : Δ.Gluing Δ' a b) : Function.Surjective g.edgeMap := fun e' => by
  obtain ⟨T, i, h⟩ := Δ'.exists_side e'
  exact ⟨Δ.side (g.faceEquiv.symm T) i, by rw [← g.side_faceEquiv, Equiv.apply_symm_apply, h]⟩

/-- The gluing map `θ_{a#b}` is injective. -/
theorem CombinatorialTriangulation.Gluing.theta_injective {Δ Δ' : CombinatorialTriangulation}
    {a b : Δ.Edge} (g : Δ.Gluing Δ' a b) (ω : Rˣ) : Function.Injective (g.theta R ω) :=
  map_injective _ _ fun _ _ h =>
    Subtype.ext (g.edgeMap_surjective.injective_comp_right (congrArg Subtype.val h))

namespace CombinatorialTriangulation.Gluing

/-- A gluing identifies the two distinct edges `a`, `b` and no others: `Δ_{a#b}` has exactly one
edge fewer than `Δ`. -/
theorem card_edge_add_one {Δ Δ' : CombinatorialTriangulation}
    {a b : Δ.Edge} (g : Δ.Gluing Δ' a b) : Fintype.card Δ'.Edge + 1 = Fintype.card Δ.Edge := by
  classical
  have hab : g.edgeMap a = g.edgeMap b := (g.edgeMap_eq_iff a b).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hbij : Function.Bijective fun e : {e : Δ.Edge // e ≠ b} => g.edgeMap e.1 := by
    refine ⟨fun e e' h => Subtype.ext ?_, fun e' => ?_⟩
    · rcases (g.edgeMap_eq_iff e.1 e'.1).1 h with h | ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · exact absurd h e'.2
      · exact absurd h e.2
    · obtain ⟨e, rfl⟩ := g.edgeMap_surjective e'
      by_cases he : e = b
      · exact ⟨⟨a, g.a_ne_b⟩, by rw [he]; exact hab⟩
      · exact ⟨⟨e, he⟩, rfl⟩
  rw [← Fintype.card_congr (Equiv.ofBijective _ hbij), Fintype.card_subtype_compl,
    Fintype.card_subtype_eq]
  have := Fintype.card_pos_iff.2 ⟨a⟩
  omega

end CombinatorialTriangulation.Gluing

/-- The once-punctured torus `Σ_{1,1}` triangulated by two triangles on the three edges
`a = 0, b = 1, c = 2`: face `0` reads `(a, b, c)` and face `1` reads `(c, a, b)` counter-clockwise,
so every edge is a side twice and each ordered pair of distinct edges meets at two corners. -/
abbrev puncturedTorus : CombinatorialTriangulation where
  Edge := Fin 3
  Face := Fin 2
  side T i := ⟨(i.1 + 2 * T.1) % 3, Nat.mod_lt _ (by decide)⟩
  card_side e := by rw [Nat.card_eq_fintype_card]; revert e; decide

/-- The punctured torus has no boundary — every edge is a side of exactly two faces. -/
theorem puncturedTorus_card_side (e : Fin 3) :
    Nat.card {p : Fin 2 × Fin 3 // puncturedTorus.side p.1 p.2 = e} = 2 := by
  rw [Nat.card_eq_fintype_card]; revert e; decide

/-- On the punctured torus `(δ₀, δ₁)^{WP} = 2`: `a, b` share two corners, `a` before `b`. -/
theorem puncturedTorus_weilPetersson :
    puncturedTorus.weilPetersson (Pi.single 0 1) (Pi.single 1 1) = 2 := by
  decide

/-- `δ₀ + δ₁` is balanced on the punctured torus. -/
theorem puncturedTorus_pair_mem :
    (Pi.single 0 1 + Pi.single 1 1 : Fin 3 → ℤ) ∈ puncturedTorus.balancedMaps :=
  fun T => by revert T; decide

/-- On the punctured torus, `X₀ X₁ = ω¹⁶ X₁ X₀` (two corners per pair of edges). -/
theorem puncturedTorus_edgeGenerator_comm (ω : Rˣ) :
    puncturedTorus.edgeGenerator R ω 0 * puncturedTorus.edgeGenerator R ω 1 =
      algebraMap R _ ↑(ω ^ (16 : ℤ)) *
        (puncturedTorus.edgeGenerator R ω 1 * puncturedTorus.edgeGenerator R ω 0) := by
  simp only [edgeGenerator, balancedMonomial, monomial_mul]
  rw [add_comm (puncturedTorus.edgeBalanced 1), ← mul_assoc, ← map_mul, ← Units.val_mul,
    ← zpow_add]
  rw [show (puncturedTorus.weilPetersson.compl₁₂ puncturedTorus.balancedMaps.subtype
      puncturedTorus.balancedMaps.subtype) (puncturedTorus.edgeBalanced 0)
        (puncturedTorus.edgeBalanced 1) =
    16 + (puncturedTorus.weilPetersson.compl₁₂ puncturedTorus.balancedMaps.subtype
      puncturedTorus.balancedMaps.subtype) (puncturedTorus.edgeBalanced 1)
        (puncturedTorus.edgeBalanced 0) by
    decide]

/-- Some quadratic pair has `(x, y) = 1` and `(y, x) = -1` (the lattice `(ℤ², det)`), so the form
of a quadratic pair is skew-symmetric and not symmetric. Catches a `QuadraticPair` whose pairing
field is stated with the symmetric convention `(x, y) = (y, x)` (on rank one, and on the zero pair,
the two conventions agree: both force the zero form).
Catalogue: qt-def-quadratic-pair. -/
theorem exists_quadraticPair_form_eq_one_neg_one :
    ∃ K : QuadraticPair, ∃ x y : K.carrier, K.form x y = 1 ∧ K.form y x = -1 :=
  ⟨stdPair, (1, 0), (0, 1), stdPair_form, by change stdForm _ _ = _; rw [stdForm_apply]; rfl⟩

namespace LinearMap.BilinForm.QuantumTorus

/-- `Z_{n a} = Z_a^n` in `T_ω(E)` for an alternating form.
Catalogue: qt-def-frobenius-morphism-of-a-quantum-torus. -/
theorem monomial_nsmul (hB : ∀ x, B x x = 0) (n : ℕ) (a : E) :
    monomial R ω B (n • a) = monomial R ω B a ^ n := by
  induction n with
  | zero => rw [zero_smul, pow_zero, monomial_zero_chekhovFock]
  | succ n ih =>
    rw [pow_succ, ← ih, monomial_mul, succ_nsmul, map_nsmul, LinearMap.smul_apply, hB, smul_zero,
      zpow_zero, Units.val_one, map_one, one_mul]

/-- With `N` the order of `ω²`, `Fr_ω(Z_a) = Z_a^N` whenever `(a, a) = 0`.
Catalogue: qt-def-frobenius-morphism-of-a-quantum-torus. -/
theorem frobeniusOfOrder_monomial_eq_pow
    (h : ∀ a b, ω ^ ((orderOf (ω ^ 2) : ℤ) ^ 2 * B a b) = 1) (a : E) (ha : B a a = 0) :
    frobeniusOfOrder ω B h (monomial R 1 B a) = monomial R ω B a ^ orderOf (ω ^ 2) := by
  rw [frobeniusOfOrder_monomial]
  generalize orderOf (ω ^ 2) = N
  induction N with
  | zero => rw [zero_smul, pow_zero, monomial_zero_chekhovFock]
  | succ n ih =>
    rw [pow_succ, ← ih, monomial_mul, succ_nsmul, map_nsmul, LinearMap.smul_apply, ha, smul_zero,
      zpow_zero, Units.val_one, map_one, one_mul]

/-- Over `ℤ` with `ω = -1` (so `ω²` has order `1`) on `ℤ²` with the form `det`: no algebra map
`T_{+1}(ℤ²) → T_{-1}(ℤ²)` sends every `Z_e` to `Z_e`. In `T_{+1}` the product
`Z_{(1,0)} Z_{(0,1)}` is `Z_{(1,1)}`; in `T_{-1}` it is `-Z_{(1,1)}`.
Catalogue: qt-def-frobenius-morphism-of-a-quantum-torus. -/
theorem not_exists_algHom_one_negOne_det :
    ∀ D : LinearMap.BilinForm ℤ (ℤ × ℤ), (∀ x y, D x y = x.1 * y.2 - x.2 * y.1) →
      ¬ ∃ φ : QuantumTorus ℤ 1 D →ₐ[ℤ] QuantumTorus ℤ (-1) D,
        ∀ e, φ (monomial ℤ 1 D e) = monomial ℤ (-1) D e := by
  rintro D hD ⟨φ, hφ⟩
  have hs : ((1, 0) : ℤ × ℤ) + (0, 1) = (1, 1) := rfl
  have hD1 : D (1, 0) (0, 1) = 1 := by rw [hD]; rfl
  have h1 : monomial ℤ 1 D (1, 0) * monomial ℤ 1 D (0, 1) = monomial ℤ 1 D (1, 1) := by
    rw [monomial_mul, one_zpow, Units.val_one, map_one, one_mul, hs]
  have h2 := congrArg φ h1
  rw [map_mul, hφ, hφ, hφ, monomial_mul, hD1, hs, ← Algebra.smul_def] at h2
  have hb : ∀ e, monomial ℤ (-1) D e = monomialBasis (-1 : ℤˣ) D e := fun e =>
    (Module.Basis.mk_apply _ _ e).symm
  have h3 := congrArg (fun x => (monomialBasis (-1 : ℤˣ) D).repr x (1, 1)) h2
  simp only [hb, map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
    smul_eq_mul, zpow_one, Units.val_neg, Units.val_one, mul_one] at h3
  omega

/-- The product rule in the form `Z_a Z_b = ω^{(a,b)} • Z_{a+b}`.
Catalogue: qt-def-quantum-torus-of-a-lattice-with-skew-symmetric-form. -/
theorem monomial_mul_eq_smul (a b : E) :
    monomial R ω B a * monomial R ω B b = (↑(ω ^ B a b) : R) • monomial R ω B (a + b) := by
  rw [monomial_mul, Algebra.smul_def]

/-- In `T_{ω⁻¹}(E)`, `Z_{a+b} = ω^{(a,b)} Z_a Z_b`.
Catalogue: qt-def-quantum-torus-of-a-lattice-with-skew-symmetric-form. -/
theorem monomial_inv_add (a b : E) :
    monomial R ω⁻¹ B (a + b) =
      algebraMap R _ ↑(ω ^ B a b) * (monomial R ω⁻¹ B a * monomial R ω⁻¹ B b) := by
  rw [monomial_mul, ← mul_assoc, ← map_mul, ← Units.val_mul, inv_zpow', ← zpow_add,
    add_neg_cancel, zpow_zero, Units.val_one, map_one, one_mul]

/-- `map` along the identity, with `ω` and the form unchanged, is the identity.
Catalogue: qt-def-quantum-torus-of-a-lattice-with-skew-symmetric-form. -/
theorem map_id_algHom :
    map (AddMonoidHom.id E) (fun _ _ => rfl) = AlgHom.id R (QuantumTorus R ω B) := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext a
  exact map_monomial (AddMonoidHom.id E) (fun _ _ => rfl) a

/-- `map g ∘ map f = map (g ∘ f)`.
Catalogue: qt-def-quantum-torus-of-a-lattice-with-skew-symmetric-form. -/
theorem map_comp_map {F G : Type*} [AddCommGroup F] [AddCommGroup G] {ω' ω'' : Rˣ}
    {B' : LinearMap.BilinForm ℤ F} {B'' : LinearMap.BilinForm ℤ G} (f : E →+ F) (g : F →+ G)
    (hf : ∀ a b, ω' ^ B' (f a) (f b) = ω ^ B a b)
    (hg : ∀ a b, ω'' ^ B'' (g a) (g b) = ω' ^ B' a b) :
    (map g hg).comp (map f hf) = map (g.comp f) fun a b => (hg (f a) (f b)).trans (hf a b) := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext a
  change map g hg (map f hf (monomial R ω B a)) = map _ _ (monomial R ω B a)
  rw [map_monomial, map_monomial, map_monomial]
  rfl

end LinearMap.BilinForm.QuantumTorus

/-- The Weil–Petersson form is antisymmetric: `(k, l)^{WP} = -(l, k)^{WP}`.
Catalogue: qt-def-weil-petersson-form-combinatorial-chekhov-fock-version. -/
theorem CombinatorialTriangulation.weilPetersson_antisymm (Δ : CombinatorialTriangulation)
    (k l : Δ.Edge → ℤ) : Δ.weilPetersson k l = -Δ.weilPetersson l k := by
  simp only [weilPetersson, Fin.isValue, Finset.sum_sub_distrib, LinearMap.sub_apply,
    LinearMap.coe_sum, Finset.sum_apply, LinearMap.compl₁₂_apply, LinearMap.coe_proj,
    Function.eval, LinearMap.mul_apply_apply, mul_comm, neg_sub]

/-- Reversal: if the faces of `Δ'` are those of `Δ` read backwards (`side' (f T) i` is the edge of
`side T (-i)`), then the form of `Δ` pulled back along the edge map is minus the form of `Δ'`.
Catalogue: qt-def-chekhov-fock-square-root-algebra. -/
theorem CombinatorialTriangulation.weilPetersson_comp_reverse {Δ Δ' : CombinatorialTriangulation}
    (f : Δ.Face ≃ Δ'.Face) (g : Δ.Edge → Δ'.Edge)
    (h : ∀ T i, Δ'.side (f T) i = g (Δ.side T (-i))) (k l : Δ'.Edge → ℤ) :
    Δ.weilPetersson (k ∘ g) (l ∘ g) = -Δ'.weilPetersson k l := by
  simp only [weilPetersson, LinearMap.coe_sum, Finset.sum_apply, LinearMap.sub_apply,
    LinearMap.compl₁₂_apply, LinearMap.coe_proj, Function.eval, LinearMap.mul_apply_apply]
  rw [← Equiv.sum_comp f, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun T _ => ?_
  have e1 : ((0 : Fin 3) + 1) = 1 := rfl
  have e2 : ((1 : Fin 3) + 1) = 2 := rfl
  have e3 : ((2 : Fin 3) + 1) = 0 := rfl
  have n0 : (-(0 : Fin 3)) = 0 := rfl
  have n1 : (-(1 : Fin 3)) = 2 := rfl
  have n2 : (-(2 : Fin 3)) = 1 := rfl
  simp only [Fin.sum_univ_three, h, Function.comp_apply, e1, e2, e3, n0, n1, n2]
  ring

/-- Reversal with an edge bijection `e`: the form of `Δ'` is minus the form of `Δ` pulled back
along `e`, when each face of `Δ'` reads the matching face of `Δ` backwards.
Catalogue: qt-def-chekhov-fock-square-root-algebra. -/
theorem CombinatorialTriangulation.weilPetersson_reverse {Δ Δ' : CombinatorialTriangulation}
    (e : Δ.Edge ≃ Δ'.Edge) (f : Δ.Face ≃ Δ'.Face)
    (h : ∀ T i, Δ'.side (f T) i = e (Δ.side T (-i))) (k l : Δ'.Edge → ℤ) :
    Δ'.weilPetersson k l = -Δ.weilPetersson (k ∘ e) (l ∘ e) := by
  rw [CombinatorialTriangulation.weilPetersson_comp_reverse f e h, neg_neg]

/-! ## Quadratic pairs, their morphisms, direct sums, the zero pair and isomorphisms -/

namespace QuadraticPair

open CategoryTheory MonoidalCategory

/-! ### Quadratic pairs: free of finite rank, skew -/

/-- The lattice of a quadratic pair is free of finite rank: it is isomorphic to some `ℤⁿ`. So
torsion groups and lattices of infinite rank carry no quadratic pair. -/
theorem exists_linearEquiv_fin (P : QuadraticPair) :
    ∃ n : ℕ, Nonempty (P.carrier ≃ₗ[ℤ] (Fin n → ℤ)) :=
  ⟨_, ⟨(Module.finBasis ℤ P.carrier).equivFun⟩⟩

/-- The dot product on `ℤ²` is symmetric and nonzero, so it is not the form of a quadratic
pair. -/
theorem not_exists_form_eq_dotProduct :
    ¬ ∃ (P : QuadraticPair) (e : P.carrier ≃ₗ[ℤ] ℤ × ℤ),
      ∀ x y, P.form x y = (e x).1 * (e y).1 + (e x).2 * (e y).2 := by
  rintro ⟨P, e, h⟩
  have h1 := P.form_self (e.symm (1, 0))
  rw [h] at h1
  simp at h1

/-- On a lattice of rank one every skew form vanishes: a quadratic pair on `ℤ` is `(ℤ, 0)`. -/
theorem form_eq_zero_of_linearEquiv_int (P : QuadraticPair) (e : P.carrier ≃ₗ[ℤ] ℤ)
    (x y : P.carrier) : P.form x y = 0 := by
  have hx : x = e x • e.symm 1 := by
    apply e.injective; simp
  have hy : y = e y • e.symm 1 := by
    apply e.injective; simp
  rw [hx, hy, map_smul, map_smul, LinearMap.smul_apply, P.form_self]
  simp

/-! ### Morphisms: the endomorphisms of `(ℤ², det)` are the matrices of determinant one -/

/-- The linear map of `ℤ²` with matrix `(a b; c d)`. -/
def matMap (a b c d : ℤ) : ℤ × ℤ →ₗ[ℤ] ℤ × ℤ :=
  (a • LinearMap.fst ℤ ℤ ℤ + b • LinearMap.snd ℤ ℤ ℤ).prod
    (c • LinearMap.fst ℤ ℤ ℤ + d • LinearMap.snd ℤ ℤ ℤ)

theorem matMap_apply (a b c d : ℤ) (v : ℤ × ℤ) :
    matMap a b c d v = (a * v.1 + b * v.2, c * v.1 + d * v.2) := by
  simp [matMap]

/-- A matrix of determinant one preserves `det`. -/
theorem stdForm_matMap {a b c d : ℤ} (h : a * d - b * c = 1) (x y : ℤ × ℤ) :
    stdForm (matMap a b c d x) (matMap a b c d y) = stdForm x y := by
  rw [stdForm_apply, stdForm_apply, matMap_apply, matMap_apply]
  linear_combination (x.1 * y.2 - x.2 * y.1) * h

/-- An integer matrix of determinant one is an endomorphism of `(ℤ², det)`. -/
theorem exists_hom_stdPair_of_det_eq_one (a b c d : ℤ) (h : a * d - b * c = 1) :
    ∃ f : stdPair ⟶ stdPair, ∀ v : ℤ × ℤ, f.1 v = (a * v.1 + b * v.2, c * v.1 + d * v.2) :=
  ⟨⟨matMap a b c d, stdForm_matMap h⟩, matMap_apply a b c d⟩

/-- Conversely every endomorphism of `(ℤ², det)` has determinant one: as a set of matrices,
`End(ℤ², det) = SL₂(ℤ)`. -/
theorem det_eq_one_of_hom_stdPair (f : stdPair ⟶ stdPair) :
    (f.1 (1, 0) : ℤ × ℤ).1 * (f.1 (0, 1) : ℤ × ℤ).2 -
      (f.1 (1, 0) : ℤ × ℤ).2 * (f.1 (0, 1) : ℤ × ℤ).1 = 1 :=
  (stdForm_apply _ _).symm.trans ((f.2 (1, 0) (0, 1)).trans stdPair_form)

/-- The shear `(x, y) ↦ (x + y, y)` is an endomorphism of `(ℤ², det)`. -/
theorem exists_hom_stdPair_shear :
    ∃ f : stdPair ⟶ stdPair, ∀ v : ℤ × ℤ, f.1 v = (v.1 + v.2, v.2) :=
  ⟨⟨matMap 1 1 0 1, stdForm_matMap (by norm_num)⟩,
    fun v => (matMap_apply 1 1 0 1 v).trans (by simp)⟩

/-- The swap `(x, y) ↦ (y, x)` has determinant `-1`: it reverses the sign of the form and is not
a morphism. -/
theorem not_exists_hom_stdPair_swap :
    ¬ ∃ f : stdPair ⟶ stdPair, ∀ v : ℤ × ℤ, f.1 v = (v.2, v.1) := by
  rintro ⟨f, hf⟩
  have h := det_eq_one_of_hom_stdPair f
  rw [hf, hf] at h
  norm_num at h

/-- Doubling multiplies the form by four and is not a morphism. -/
theorem not_exists_hom_stdPair_double :
    ¬ ∃ f : stdPair ⟶ stdPair, ∀ v : ℤ × ℤ, f.1 v = (2 * v.1, 2 * v.2) := by
  rintro ⟨f, hf⟩
  have h := det_eq_one_of_hom_stdPair f
  rw [hf, hf] at h
  norm_num at h

/-- A morphism out of a pair whose form is nondegenerate is injective. -/
theorem hom_injective_of_nondegenerate {P Q : QuadraticPair}
    (hP : ∀ x, (∀ y, P.form x y = 0) → x = 0) (f : P ⟶ Q) : Function.Injective f.1 := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  refine hP x fun y => ?_
  rw [← f.2 x y, hx, map_zero, LinearMap.zero_apply]

/-- A pair has a morphism to the zero pair exactly when its form vanishes; the morphism is then
the zero map, which is not injective unless the lattice is zero. -/
theorem nonempty_hom_zero_iff (P : QuadraticPair) :
    Nonempty (P ⟶ QuadraticPair.zero) ↔ ∀ x y, P.form x y = 0 :=
  ⟨fun ⟨f⟩ x y => (f.2 x y).symm, fun h => ⟨⟨0, fun x y => (h x y).symm⟩⟩⟩

/-- Morphisms need not be invertible: doubling is an endomorphism of `(ℤ, 0)` and is not
surjective. -/
theorem exists_hom_intZeroPair_not_surjective :
    ∃ f : intZeroPair ⟶ intZeroPair, ¬ Function.Surjective f.1 := by
  refine ⟨⟨(2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ), fun _ _ => rfl⟩, fun h => ?_⟩
  obtain ⟨x, hx⟩ := h (1 : ℤ)
  have hx' : (2 : ℤ) * (show ℤ from x) = 1 := hx
  omega

/-! ### The direct sum -/

/-- The two inclusions into a direct sum are morphisms. -/
theorem exists_hom_sum_inl_inr (P Q : QuadraticPair) :
    (∃ f : P ⟶ P.sum Q, ∀ x, f.1 x = (x, 0)) ∧ ∃ g : Q ⟶ P.sum Q, ∀ y, g.1 y = (0, y) := by
  refine ⟨⟨⟨LinearMap.inl ℤ _ _, fun x y => ?_⟩, fun _ => rfl⟩,
    ⟨⟨LinearMap.inr ℤ _ _, fun x y => ?_⟩, fun _ => rfl⟩⟩
  · exact (sum_form P Q (x, 0) (y, 0)).trans (by simp)
  · exact (sum_form P Q (0, x) (0, y)).trans (by simp)

/-- The two summands of a direct sum are orthogonal. -/
theorem sum_form_inl_inr (P Q : QuadraticPair) (x : P.carrier) (y : Q.carrier) :
    (P.sum Q).form (x, 0) (0, y) = 0 := by
  rw [sum_form]; simp

/-- Values in `(ℤ², det) ⊕ (ℤ², det)`: each summand carries `det` with its own sign, and vectors
of different summands pair to zero. -/
theorem sum_stdPair_form_values :
    (stdPair.sum stdPair).form ((1, 0), (0, 0)) ((0, 1), (0, 0)) = 1 ∧
    (stdPair.sum stdPair).form ((0, 0), (1, 0)) ((0, 0), (0, 1)) = 1 ∧
    (stdPair.sum stdPair).form ((1, 0), (1, 0)) ((0, 1), (0, 1)) = 2 ∧
    (stdPair.sum stdPair).form ((1, 0), (0, 0)) ((0, 0), (0, 1)) = 0 := by
  have h0 : ∀ x y : ℤ × ℤ, stdPair.form x y = x.1 * y.2 - x.2 * y.1 := stdForm_apply
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · refine (sum_form stdPair stdPair _ _).trans ?_
    simp only [h0]
    norm_num

/-- The rank of a direct sum is the sum of the ranks. -/
theorem finrank_sum (P Q : QuadraticPair) :
    Module.finrank ℤ (P.sum Q).carrier = Module.finrank ℤ P.carrier + Module.finrank ℤ Q.carrier :=
  Module.finrank_prod

/-- The direct sum is the tensor product of the monoidal structure, and the braiding exchanges the
two summands; the braiding is symmetric. -/
theorem tensorObj_eq_sum_and_braiding (P Q : QuadraticPair) :
    P ⊗ Q = P.sum Q ∧ (∀ v : P.carrier × Q.carrier, (β_ P Q).hom.1 v = (v.2, v.1)) ∧
      (β_ P Q).hom ≫ (β_ Q P).hom = 𝟙 (P ⊗ Q) :=
  ⟨rfl, fun _ => rfl, SymmetricCategory.symmetry P Q⟩

/-- The tensor product of two morphisms acts summand by summand, and the associator rebrackets. -/
theorem tensorHom_apply_and_associator {P P' Q Q' : QuadraticPair} (f : P ⟶ P') (g : Q ⟶ Q')
    (R : QuadraticPair) :
    (∀ v : P.carrier × Q.carrier, (f ⊗ₘ g).1 v = (f.1 v.1, g.1 v.2)) ∧
      ∀ v : (P.carrier × Q.carrier) × R.carrier, (α_ P Q R).hom.1 v = (v.1.1, (v.1.2, v.2)) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-! ### The zero pair -/

/-- The zero pair has rank zero: its lattice is a single point. -/
theorem zero_carrier_subsingleton : Subsingleton QuadraticPair.zero.carrier :=
  inferInstanceAs (Subsingleton PUnit)

/-- The zero pair is the unit of the direct sum. -/
theorem tensorUnit_eq_zero : 𝟙_ QuadraticPair = QuadraticPair.zero :=
  rfl

/-- Adding the zero pair changes nothing: `P ⊕ 0 ≅ P` and `0 ⊕ P ≅ P`, by the projections. -/
theorem sum_zero_iso (P : QuadraticPair) :
    (∃ i : P.sum QuadraticPair.zero ≅ P, ∀ v, i.hom.1 v = v.1) ∧
      ∃ j : QuadraticPair.zero.sum P ≅ P, ∀ v, j.hom.1 v = v.2 :=
  ⟨⟨ρ_ P, fun _ => rfl⟩, ⟨λ_ P, fun _ => rfl⟩⟩

/-- The zero pair is initial but not terminal: a pair with nonzero form has no morphism to it. -/
theorem isEmpty_hom_stdPair_zero : IsEmpty (stdPair ⟶ QuadraticPair.zero) :=
  ⟨fun f => absurd ((f.2 (1, 0) (0, 1)).trans stdPair_form) zero_ne_one⟩

/-- Every pair receives exactly one morphism from the zero pair. -/
theorem zero_hom_nonempty_unique (P : QuadraticPair) :
    Nonempty (Unique (QuadraticPair.zero ⟶ P)) := by
  obtain ⟨⟨f⟩, hs⟩ := zero_hom_unique P
  exact ⟨⟨⟨f⟩, fun g => Subsingleton.elim (h := hs) g f⟩⟩

/-! ### Isomorphisms from isometric linear equivalences -/

/-- The isomorphism built from an isometric equivalence `e` acts by `e`, its inverse by `e⁻¹`. -/
theorem isoMk_hom_inv_apply {P Q : QuadraticPair} (e : P.carrier ≃ₗ[ℤ] Q.carrier)
    (he : ∀ x y, Q.form (e x) (e y) = P.form x y) (x : P.carrier) (y : Q.carrier) :
    (isoMk e he).hom.1 x = e x ∧ (isoMk e he).inv.1 y = e.symm y :=
  ⟨rfl, rfl⟩

/-- The identity equivalence gives the identity isomorphism. -/
theorem isoMk_refl (P : QuadraticPair) :
    isoMk (LinearEquiv.refl ℤ P.carrier) (fun _ _ => rfl) = Iso.refl P := by
  ext x; rfl

/-- Composites of equivalences give composites of isomorphisms. -/
theorem isoMk_trans {P Q R : QuadraticPair} (e : P.carrier ≃ₗ[ℤ] Q.carrier)
    (he : ∀ x y, Q.form (e x) (e y) = P.form x y) (e' : Q.carrier ≃ₗ[ℤ] R.carrier)
    (he' : ∀ x y, R.form (e' x) (e' y) = Q.form x y) :
    isoMk e he ≪≫ isoMk e' he' =
      isoMk (e.trans e') fun x y => (he' (e x) (e y)).trans (he x y) := by
  ext x; rfl

/-- Every isomorphism of quadratic pairs arises from an isometric linear equivalence. -/
theorem exists_isoMk_eq {P Q : QuadraticPair} (i : P ≅ Q) :
    ∃ (e : P.carrier ≃ₗ[ℤ] Q.carrier) (he : ∀ x y, Q.form (e x) (e y) = P.form x y),
      isoMk e he = i := by
  refine ⟨LinearEquiv.ofLinearMap i.hom.1 i.inv.1 ?_ ?_, i.hom.2, ?_⟩
  · exact congrArg Subtype.val i.inv_hom_id
  · exact congrArg Subtype.val i.hom_inv_id
  · ext x; rfl

/-- The shear `(x, y) ↦ (x + y, y)` of `ℤ²` as a linear equivalence. -/
def shearEquiv : (ℤ × ℤ) ≃ₗ[ℤ] (ℤ × ℤ) :=
  LinearEquiv.ofLinearMap (matMap 1 1 0 1) (matMap 1 (-1) 0 1)
    (LinearMap.ext fun v => by
      rw [LinearMap.comp_apply, matMap_apply, matMap_apply]; ext <;> simp)
    (LinearMap.ext fun v => by
      rw [LinearMap.comp_apply, matMap_apply, matMap_apply]; ext <;> simp)

/-- The shear of `(ℤ², det)` as an automorphism: it sends `(0, 1)` to `(1, 1)` and its inverse
sends `(0, 1)` to `(-1, 1)`. -/
theorem exists_isoMk_shear :
    ∃ (e : stdPair.carrier ≃ₗ[ℤ] stdPair.carrier)
      (he : ∀ x y, stdPair.form (e x) (e y) = stdPair.form x y),
      (isoMk e he).hom.1 ((0, 1) : ℤ × ℤ) = ((1, 1) : ℤ × ℤ) ∧
        (isoMk e he).inv.1 ((0, 1) : ℤ × ℤ) = ((-1, 1) : ℤ × ℤ) :=
  ⟨shearEquiv, stdForm_matMap (by norm_num),
    (matMap_apply 1 1 0 1 (0, 1)).trans (by norm_num),
    (matMap_apply 1 (-1) 0 1 (0, 1)).trans (by norm_num)⟩

end QuadraticPair

/-! ## The presentation of the quantum torus, the based quantum torus, direct sums -/

namespace LinearMap.BilinForm.QuantumTorus

/-- At `ω = 1` the symbols commute: `T_1(E)` is the group algebra of `E`. -/
theorem monomial_mul_comm_one (a b : E) :
    monomial R 1 B a * monomial R 1 B b = monomial R 1 B b * monomial R 1 B a := by
  rw [monomial_mul_eq_smul, monomial_mul_eq_smul, one_zpow, one_zpow, add_comm]

/-- The quantum torus of `(ℤ², det)` over `ℚ` at `ω = 2` is not commutative:
`[(1,0)][(0,1)] = 2 [(1,1)]` and `[(0,1)][(1,0)] = 2⁻¹ [(1,1)]`. -/
theorem monomial_mul_ne_comm_std :
    monomial ℚ (Units.mk0 2 two_ne_zero) stdForm (1, 0) *
        monomial ℚ (Units.mk0 2 two_ne_zero) stdForm (0, 1) ≠
      monomial ℚ (Units.mk0 2 two_ne_zero) stdForm (0, 1) *
        monomial ℚ (Units.mk0 2 two_ne_zero) stdForm (1, 0) := by
  intro h
  rw [monomial_mul_eq_smul, monomial_mul_eq_smul, stdForm_apply, stdForm_apply] at h
  have hb : ∀ e, monomial ℚ (Units.mk0 2 two_ne_zero) stdForm e =
      monomialBasis (Units.mk0 (2 : ℚ) two_ne_zero) stdForm e := fun e =>
    (Module.Basis.mk_apply _ _ e).symm
  have h3 := congrArg (fun x => (monomialBasis (Units.mk0 (2 : ℚ) two_ne_zero) stdForm).repr x
    (1, 1)) h
  have hs : ((1, 0) : ℤ × ℤ) + (0, 1) = (1, 1) := rfl
  have hs' : ((0, 1) : ℤ × ℤ) + (1, 0) = (1, 1) := rfl
  simp only [hb, hs, hs', map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
    Finsupp.single_eq_same, smul_eq_mul, mul_one] at h3
  norm_num at h3

/-- Every `[a]` is invertible in `T_ω(E)`: `[a][-a]` and `[-a][a]` are units of `R`. -/
theorem isUnit_monomial (a : E) : IsUnit (monomial R ω B a) := by
  refine isUnit_iff_exists.2 ⟨(↑(ω ^ B a (-a))⁻¹ : R) • monomial R ω B (-a), ?_, ?_⟩
  · rw [mul_smul_comm, monomial_mul_eq_smul, smul_smul, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, one_smul, add_neg_cancel, monomial_zero_chekhovFock]
  · rw [smul_mul_assoc, monomial_mul_eq_smul, smul_smul, ← Units.val_mul, neg_add_cancel,
      monomial_zero_chekhovFock, map_neg, map_neg, LinearMap.neg_apply, inv_mul_cancel,
      Units.val_one, one_smul]

/-- For a skew-symmetric form the symbols `ω²`-commute: `[a][b] = ω^{2(a,b)} [b][a]`. -/
theorem monomial_mul_comm (hB : ∀ a b, B a b = -B b a) (a b : E) :
    monomial R ω B a * monomial R ω B b =
      (↑(ω ^ (2 * B a b)) : R) • (monomial R ω B b * monomial R ω B a) := by
  rw [monomial_mul_eq_smul, monomial_mul_eq_smul, smul_smul, ← Units.val_mul, ← zpow_add,
    add_comm b a, hB b a]
  congr 3
  ring

section Presentation

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Type*} [Ring A] [Algebra R A]

omit [DecidableEq ι] in
/-- Two algebra maps out of `T_ω(E)` that agree on the symbols `[e_i]` of a basis `e` of `E` are
equal: the `[e_i]` and their inverses generate the algebra. -/
theorem algHom_ext_basis (b : Module.Basis ι ℤ E) {φ ψ : QuantumTorus R ω B →ₐ[R] A}
    (h : ∀ i, φ (monomial R ω B (b i)) = ψ (monomial R ω B (b i))) : φ = ψ := by
  let S : AddSubgroup E :=
    { carrier := {a | φ (monomial R ω B a) = ψ (monomial R ω B a)}
      zero_mem' := by
        change φ (monomial R ω B 0) = ψ (monomial R ω B 0)
        rw [monomial_zero_chekhovFock, map_one, map_one]
      add_mem' := fun {a c} ha hc => by
        change φ (monomial R ω B (a + c)) = ψ (monomial R ω B (a + c))
        have h1 : monomial R ω B (a + c) =
            (↑(ω ^ B a c)⁻¹ : R) • (monomial R ω B a * monomial R ω B c) := by
          rw [monomial_mul_eq_smul, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
            one_smul]
        rw [h1, map_smul, map_smul, map_mul, map_mul, ha, hc]
      neg_mem' := fun {a} ha => by
        change φ (monomial R ω B (-a)) = ψ (monomial R ω B (-a))
        have hu : IsUnit (φ (monomial R ω B a)) := (isUnit_monomial a).map φ
        have h1 : φ (monomial R ω B (-a)) * φ (monomial R ω B a) =
            ψ (monomial R ω B (-a)) * φ (monomial R ω B a) := by
          nth_rewrite 2 [ha]
          rw [← map_mul, ← map_mul, monomial_mul_eq_smul, map_smul, map_smul, neg_add_cancel,
            monomial_zero_chekhovFock, map_one, map_one]
        exact hu.mul_right_cancel h1 }
  have hS : ∀ a, a ∈ S := fun a => by
    rw [← b.sum_repr a]
    exact sum_mem fun i _ => zsmul_mem (h i) _
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext a
  exact hS a

/-- The presentation of `T_ω(E)` for a skew-symmetric form and a basis `e` of `E`: the symbols
`Z_i = [e_i]` are invertible with `Z_i Z_j = ω^{2(e_i,e_j)} Z_j Z_i` (`isUnit_monomial`,
`monomial_mul_comm`), and for units `u_i` of an `R`-algebra `A` with
`u_i u_j = ω^{2(e_i,e_j)} u_j u_i` exactly one algebra map `T_ω(E) → A` sends every `Z_i` to
`u_i`. -/
theorem existsUnique_algHom_basis (hB : ∀ a c, B a c = -B c a) (b : Module.Basis ι ℤ E)
    (u : ι → Aˣ) (hu : ∀ i j, (u i : A) * u j =
      (↑(ω ^ (2 * B (b i) (b j))) : R) • ((u j : A) * u i)) :
    ∃! φ : QuantumTorus R ω B →ₐ[R] A, ∀ i, φ (monomial R ω B (b i)) = u i := by
  let ω' : (ι → ℤ) →+ (ι → ℤ) →+ ℤ := LinearMap.toAddMonoidHom'.comp
    (B.compl₁₂ (b.equivFun.symm : (ι → ℤ) →ₗ[ℤ] E) (b.equivFun.symm : (ι → ℤ) →ₗ[ℤ] E)).toAddMonoidHom
  have hω' : ∀ k l, ω' k l = B (b.equivFun.symm k) (b.equivFun.symm l) := fun _ _ => rfl
  have hself : ∀ i, b.equivFun (b i) = Pi.single i 1 := fun i => funext fun j => by
    rw [b.equivFun_self, Pi.single_apply]
    exact if_congr eq_comm rfl rfl
  have hsingle : ∀ i, b.equivFun.symm (Pi.single i 1) = b i := fun i => by
    rw [← hself i, LinearEquiv.symm_apply_apply]
  obtain ⟨χ, hχ⟩ := Skein.QuantumTorus.exists_algHom_single ω ω'
    (fun k l => by rw [hω', hω', hB]) u
    (fun i j => by rw [hω', hsingle, hsingle]; exact hu i j)
  let κ : QuantumTorus R ω B →ₐ[R] Skein.QuantumTorus R ω ω' :=
    RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R fun a => Skein.QuantumTorus.e ω ω' (b.equivFun a), by
      rintro x y (⟨a, c, rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · simp only [map_mul, AlgHom.commutes, FreeAlgebra.lift_ι_apply, map_add]
        rw [Skein.QuantumTorus.e_mul_e, hω', LinearEquiv.symm_apply_apply,
          LinearEquiv.symm_apply_apply, Algebra.smul_def]
      · simp only [FreeAlgebra.lift_ι_apply, map_zero, map_one]
        exact Skein.QuantumTorus.e_zero⟩
  have hκ : ∀ i, κ (monomial R ω B (b i)) = Skein.QuantumTorus.e ω ω' (Pi.single i 1) :=
    fun i => by
      rw [monomial, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply, hself]
  exact ⟨χ.comp κ, fun i => by rw [AlgHom.comp_apply, hκ, hχ],
    fun ψ hψ => algHom_ext_basis b fun i => by rw [hψ, AlgHom.comp_apply, hκ, hχ]⟩

end Presentation

/-- `T_ω(E)` is the quantum torus `Skein.QuantumTorus` of the group `E` with the same form, read
as a biadditive map: an isomorphism of algebras sends every `[a]` to the generator `e a`. -/
theorem exists_algEquiv_skeinQuantumTorus :
    ∃ φ : QuantumTorus R ω B ≃ₐ[R]
        Skein.QuantumTorus R ω (LinearMap.toAddMonoidHom'.comp B.toAddMonoidHom),
      ∀ a, φ (monomial R ω B a) =
        Skein.QuantumTorus.e ω (LinearMap.toAddMonoidHom'.comp B.toAddMonoidHom) a := by
  let ω' : E →+ E →+ ℤ := LinearMap.toAddMonoidHom'.comp B.toAddMonoidHom
  have hω' : ∀ a c, ω' a c = B a c := fun _ _ => rfl
  let κ : QuantumTorus R ω B →ₐ[R] Skein.QuantumTorus R ω ω' :=
    RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R fun a => Skein.QuantumTorus.e ω ω' a, by
      rintro x y (⟨a, c, rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · simp only [map_mul, AlgHom.commutes, FreeAlgebra.lift_ι_apply]
        rw [Skein.QuantumTorus.e_mul_e, hω', Algebra.smul_def]
      · simp only [FreeAlgebra.lift_ι_apply, map_one]
        exact Skein.QuantumTorus.e_zero⟩
  let μ : Skein.QuantumTorus R ω ω' →ₐ[R] QuantumTorus R ω B :=
    RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R fun a => monomial R ω B a, by
      rintro x y (⟨a, c, rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply]
        rw [monomial_mul_eq_smul, hω']
      · simp only [FreeAlgebra.lift_ι_apply, map_one]
        exact monomial_zero_chekhovFock⟩
  have hκ : ∀ a, κ (monomial R ω B a) = Skein.QuantumTorus.e ω ω' a := fun a => by
    rw [monomial, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
  have hμ : ∀ a, μ (Skein.QuantumTorus.e ω ω' a) = monomial R ω B a := fun a => by
    rw [Skein.QuantumTorus.e, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
  refine ⟨AlgEquiv.ofAlgHom κ μ ?_ ?_, hκ⟩
  · apply RingQuot.ringQuot_ext'
    apply FreeAlgebra.hom_ext
    funext a
    exact (congrArg κ (hμ a)).trans (hκ a)
  · apply RingQuot.ringQuot_ext'
    apply FreeAlgebra.hom_ext
    funext a
    exact (congrArg μ (hκ a)).trans (hμ a)

section Based

open LaurentPolynomial

/-- The unit `q^{1/2}` of the ring `ℤ[q^{±1/2}]` of Laurent polynomials in `q^{1/2}`: its
variable. -/
def sqrtQ : ℤ[T;T⁻¹]ˣ where
  val := T 1
  inv := T (-1)
  val_inv := by rw [← T_add, add_neg_cancel, T_zero]
  inv_val := by rw [← T_add, neg_add_cancel, T_zero]

/-- The powers of `q^{1/2}`: `(q^{1/2})^n = T^n`. -/
theorem val_sqrtQ_zpow (n : ℤ) : ((sqrtQ ^ n : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T n := by
  induction n using Int.induction_on with
  | zero => rw [zpow_zero, Units.val_one, T_zero]
  | succ n ih => rw [zpow_add_one, Units.val_mul, ih, T_add]; rfl
  | pred n ih => rw [zpow_sub_one, Units.val_mul, ih, sub_eq_add_neg, T_add]; rfl

/-- The based quantum torus of Berenstein and Zelevinsky: over `ℤ[q^{±1/2}]` with `ω = q^{1/2}`
the symbols `X^e = [e]` of a lattice `L` with a form `Λ` multiply by
`X^e X^f = q^{Λ(e,f)/2} X^{e+f}`, the scalar being `T^{Λ(e,f)}` in the variable `T = q^{1/2}`. -/
theorem sqrtQ_monomial_mul {L : Type*} [AddCommGroup L] (Λ : LinearMap.BilinForm ℤ L) (e f : L) :
    monomial ℤ[T;T⁻¹] sqrtQ Λ e * monomial ℤ[T;T⁻¹] sqrtQ Λ f =
      (T (Λ e f) : ℤ[T;T⁻¹]) • monomial ℤ[T;T⁻¹] sqrtQ Λ (e + f) := by
  rw [monomial_mul_eq_smul, val_sqrtQ_zpow]

/-- The based quantum torus is free over `ℤ[q^{±1/2}]` on the symbols `X^e`, `e ∈ L`. -/
theorem exists_basis_sqrtQ {L : Type*} [AddCommGroup L] (Λ : LinearMap.BilinForm ℤ L) :
    ∃ b : Module.Basis L ℤ[T;T⁻¹] (QuantumTorus ℤ[T;T⁻¹] sqrtQ Λ),
      ∀ e, b e = monomial ℤ[T;T⁻¹] sqrtQ Λ e :=
  ⟨monomialBasis sqrtQ Λ, fun e => Module.Basis.mk_apply _ _ e⟩

end Based

section Tensor

open TensorProduct

variable {F : Type*} [AddCommGroup F] {B' : LinearMap.BilinForm ℤ F}

variable (B B') in
/-- The form of the orthogonal direct sum `E ⊕ F`, `((x, y), (x', y')) = (x, x') + (y, y')`: the
form of `QuadraticPair.sum`. -/
def sumForm : LinearMap.BilinForm ℤ (E × F) :=
  B.compl₁₂ (LinearMap.fst ℤ E F) (LinearMap.fst ℤ E F) +
    B'.compl₁₂ (LinearMap.snd ℤ E F) (LinearMap.snd ℤ E F)

theorem sumForm_apply (p p' : E × F) : sumForm B B' p p' = B p.1 p'.1 + B' p.2 p'.2 := rfl

variable (ω B B') in
/-- The algebra map `T_ω(E ⊕ F) → T_ω(E) ⊗ T_ω(F)` with `[(x, y)] ↦ [x] ⊗ [y]`. -/
def toTensor :
    QuantumTorus R ω (sumForm B B') →ₐ[R] QuantumTorus R ω B ⊗[R] QuantumTorus R ω B' :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R fun p : E × F =>
      monomial R ω B p.1 ⊗ₜ[R] monomial R ω B' p.2, by
    rintro x y (⟨a, c, rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp only [map_mul, AlgHom.commutes, FreeAlgebra.lift_ι_apply,
        Algebra.TensorProduct.tmul_mul_tmul, monomial_mul_eq_smul, Prod.fst_add, Prod.snd_add]
      rw [TensorProduct.smul_tmul_smul, ← Units.val_mul, ← zpow_add, ← Algebra.smul_def,
        sumForm_apply]
    · simp only [FreeAlgebra.lift_ι_apply, Prod.fst_zero, Prod.snd_zero, monomial_zero_chekhovFock,
        map_one]
      rfl⟩

theorem toTensor_monomial (x : E) (y : F) :
    toTensor ω B B' (monomial R ω (sumForm B B') (x, y)) =
      monomial R ω B x ⊗ₜ[R] monomial R ω B' y := by
  rw [monomial, toTensor, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

theorem toTensor_bijective : Function.Bijective (toTensor ω B B') := by
  have h : (toTensor ω B B').toLinearMap =
      ((monomialBasis ω (sumForm B B')).equiv
        ((monomialBasis ω B).tensorProduct (monomialBasis ω B')) (Equiv.refl _)).toLinearMap := by
    refine (monomialBasis ω (sumForm B B')).ext fun p => ?_
    rw [AlgHom.toLinearMap_apply, LinearEquiv.coe_coe, Module.Basis.equiv_apply,
      Module.Basis.tensorProduct_apply', monomialBasis, Module.Basis.mk_apply, monomialBasis,
      Module.Basis.mk_apply, monomialBasis, Module.Basis.mk_apply]
    exact toTensor_monomial p.1 p.2
  have h2 : ⇑(toTensor ω B B') = ⇑((monomialBasis ω (sumForm B B')).equiv
        ((monomialBasis ω B).tensorProduct (monomialBasis ω B')) (Equiv.refl _)) :=
    funext fun x => congrArg (fun f : _ →ₗ[R] _ => f x) h
  rw [h2]
  exact LinearEquiv.bijective _

variable (ω B B') in
/-- The isomorphism `T_ω(E ⊕ F) ≃ T_ω(E) ⊗ T_ω(F)` of algebras. -/
def tensorEquiv :
    QuantumTorus R ω (sumForm B B') ≃ₐ[R] QuantumTorus R ω B ⊗[R] QuantumTorus R ω B' :=
  AlgEquiv.ofBijective (toTensor ω B B') toTensor_bijective

theorem tensorEquiv_monomial (x : E) (y : F) :
    tensorEquiv ω B B' (monomial R ω (sumForm B B') (x, y)) =
      monomial R ω B x ⊗ₜ[R] monomial R ω B' y :=
  toTensor_monomial x y

theorem tensorEquiv_map {E' F' : Type*} [AddCommGroup E'] [AddCommGroup F'] {ω' : Rˣ}
    {C : LinearMap.BilinForm ℤ E'} {C' : LinearMap.BilinForm ℤ F'} (f : E →+ E') (g : F →+ F')
    (hf : ∀ a b, ω' ^ C (f a) (f b) = ω ^ B a b) (hg : ∀ a b, ω' ^ C' (g a) (g b) = ω ^ B' a b)
    (x : QuantumTorus R ω (sumForm B B')) :
    tensorEquiv ω' C C' (map (f.prodMap g) (fun a b => by
        rw [sumForm_apply, sumForm_apply, zpow_add, zpow_add]
        exact congrArg₂ (· * ·) (hf a.1 b.1) (hg a.2 b.2)) x) =
      Algebra.TensorProduct.map (map f hf) (map g hg) (tensorEquiv ω B B' x) := by
  have h : ∀ (h' : ∀ a b, ω' ^ sumForm C C' (f.prodMap g a) (f.prodMap g b) =
      ω ^ sumForm B B' a b), (toTensor ω' C C').comp (map (f.prodMap g) h') =
      (Algebra.TensorProduct.map (map f hf) (map g hg)).comp (toTensor ω B B') := by
    intro h'
    apply RingQuot.ringQuot_ext'
    apply FreeAlgebra.hom_ext
    funext p
    change toTensor ω' C C' (map (f.prodMap g) h' (monomial R ω (sumForm B B') (p.1, p.2))) =
      Algebra.TensorProduct.map (map f hf) (map g hg)
        (toTensor ω B B' (monomial R ω (sumForm B B') (p.1, p.2)))
    rw [map_monomial, toTensor_monomial p.1 p.2, Algebra.TensorProduct.map_tmul, map_monomial,
      map_monomial]
    exact toTensor_monomial (f p.1) (g p.2)
  exact congrArg (fun φ : _ →ₐ[R] _ => φ x) (h _)

/-- On the zero lattice the quantum torus is the ring of scalars. -/
theorem algebraMap_bijective_of_subsingleton [Subsingleton E] :
    Function.Bijective (algebraMap R (QuantumTorus R ω B)) := by
  have h1 : ∀ a : E, monomial R ω B a = 1 := fun a => by
    rw [Subsingleton.elim a 0, monomial_zero_chekhovFock]
  constructor
  · intro r s h
    have hb : monomialBasis ω B 0 = 1 := by rw [monomialBasis, Module.Basis.mk_apply, h1]
    have h2 := congrArg (fun x => (monomialBasis ω B).repr x 0) h
    simp only [Algebra.algebraMap_eq_smul_one] at h2
    rw [← hb] at h2
    simpa only [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
      smul_eq_mul, mul_one] using h2
  · intro x
    have hx : x ∈ Submodule.span R (Set.range (monomial R ω B)) := by
      rw [span_monomial]
      exact Submodule.mem_top
    have hr : Set.range (monomial R ω B) = {1} :=
      Set.eq_singleton_iff_unique_mem.2 ⟨⟨0, h1 0⟩, by rintro _ ⟨a, rfl⟩; exact h1 a⟩
    rw [hr] at hx
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx
    exact ⟨r, Algebra.algebraMap_eq_smul_one r⟩

end Tensor

end LinearMap.BilinForm.QuantumTorus

namespace QuadraticPair

open CategoryTheory MonoidalCategory TensorProduct LinearMap.BilinForm

variable (ω) in
/-- The algebra map `T_ω(f) : T_ω(P) → T_ω(Q)` with `[x] ↦ [f x]` of a morphism `f : P ⟶ Q` of
quadratic pairs. -/
def torusMap {P Q : QuadraticPair} (f : P ⟶ Q) :
    QuantumTorus R ω P.form →ₐ[R] QuantumTorus R ω Q.form :=
  QuantumTorus.map f.1.toAddMonoidHom fun a b => congrArg (ω ^ ·) (f.2 a b)

/-- `T_ω(f)` sends `[x]` to `[f x]`. -/
theorem torusMap_monomial {P Q : QuadraticPair} (f : P ⟶ Q) (x : P.carrier) :
    torusMap ω f (monomial R ω P.form x) = monomial R ω Q.form (f.1 x) :=
  map_monomial _ _ x

/-- `T_ω` is a functor on quadratic pairs: it preserves identities and composition. -/
theorem torusMap_id_and_comp {P Q S : QuadraticPair} (f : P ⟶ Q) (g : Q ⟶ S) :
    torusMap ω (𝟙 P) = AlgHom.id R (QuantumTorus R ω P.form) ∧
      torusMap ω (f ≫ g) = (torusMap ω g).comp (torusMap ω f) :=
  ⟨map_id_algHom, (map_comp_map f.1.toAddMonoidHom g.1.toAddMonoidHom
    (fun a b => congrArg (ω ^ ·) (f.2 a b)) (fun a b => congrArg (ω ^ ·) (g.2 a b))).symm⟩

/-- `T_ω` is monoidal on objects: `T_ω(P ⊕ Q) ≅ T_ω(P) ⊗ T_ω(Q)` as algebras, by
`[(x, y)] ↦ [x] ⊗ [y]`. -/
theorem exists_algEquiv_tensorObj (P Q : QuadraticPair) :
    ∃ e : QuantumTorus R ω (P ⊗ Q).form ≃ₐ[R]
        QuantumTorus R ω P.form ⊗[R] QuantumTorus R ω Q.form,
      ∀ x y, e (monomial R ω (P ⊗ Q).form (x, y)) =
        monomial R ω P.form x ⊗ₜ[R] monomial R ω Q.form y :=
  ⟨tensorEquiv ω P.form Q.form, tensorEquiv_monomial⟩

/-- The isomorphism `T_ω(P ⊕ Q) ≅ T_ω(P) ⊗ T_ω(Q)` is natural: it carries `T_ω(f ⊕ g)` to
`T_ω(f) ⊗ T_ω(g)`. -/
theorem tensorEquiv_torusMap_tensorHom {P P' Q Q' : QuadraticPair} (f : P ⟶ P') (g : Q ⟶ Q')
    (x : QuantumTorus R ω (P ⊗ Q).form) :
    tensorEquiv ω P'.form Q'.form (torusMap ω (f ⊗ₘ g) x) =
      Algebra.TensorProduct.map (torusMap ω f) (torusMap ω g) (tensorEquiv ω P.form Q.form x) :=
  tensorEquiv_map f.1.toAddMonoidHom g.1.toAddMonoidHom _ _ x

/-- `T_ω` sends the unit of the direct sum, the zero pair, to the unit `R` of the tensor
product. -/
theorem algebraMap_tensorUnit_bijective :
    Function.Bijective (algebraMap R (QuantumTorus R ω (𝟙_ QuadraticPair).form)) :=
  haveI : Subsingleton (𝟙_ QuadraticPair).carrier := inferInstanceAs (Subsingleton PUnit)
  algebraMap_bijective_of_subsingleton

end QuadraticPair

/-! ## Counting the sides of a triangulation -/

namespace CombinatorialTriangulation

/-- The `3 · #F` sides of the faces are distributed over the edges:
`3 · #F = Σ_e #{sides carrying e}`. -/
theorem three_mul_card_face (Δ : CombinatorialTriangulation) :
    3 * Fintype.card Δ.Face = ∑ e, Nat.card {p : Δ.Face × Fin 3 // Δ.side p.1 p.2 = e} := by
  classical
  have h : Fintype.card (Δ.Face × Fin 3) = 3 * Fintype.card Δ.Face := by
    rw [Fintype.card_prod, Fintype.card_fin, mul_comm]
  rw [← h, ← Fintype.card_congr (Equiv.sigmaFiberEquiv fun p : Δ.Face × Fin 3 => Δ.side p.1 p.2),
    Fintype.card_sigma]
  exact Finset.sum_congr rfl fun e _ => Nat.card_eq_fintype_card.symm

/-- Sides are glued in pairs at most, so a triangulation with `#F` faces has at least `3 · #F / 2`
edges: `3 · #F ≤ 2 · #E`. Three triangles around one edge, or a face with one edge on all three
sides, are excluded. -/
theorem three_mul_card_face_le (Δ : CombinatorialTriangulation) :
    3 * Fintype.card Δ.Face ≤ 2 * Fintype.card Δ.Edge := by
  rw [three_mul_card_face, mul_comm, ← smul_eq_mul, ← Finset.card_univ]
  refine Finset.sum_le_card_nsmul _ _ _ fun e _ => ?_
  have h := Δ.card_side e
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
  omega

/-- Every edge is a side, so a triangulation has at most `3 · #F` edges. -/
theorem card_edge_le (Δ : CombinatorialTriangulation) :
    Fintype.card Δ.Edge ≤ 3 * Fintype.card Δ.Face := by
  rw [three_mul_card_face, ← Finset.card_univ, ← mul_one (Finset.card _), ← smul_eq_mul]
  refine Finset.card_nsmul_le_sum _ _ _ fun e _ => ?_
  have h := Δ.card_side e
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
  omega

/-- No face of a triangulation carries one edge on all three of its sides. -/
theorem not_side_eq_side_eq_side (Δ : CombinatorialTriangulation) (T : Δ.Face) :
    ¬(Δ.side T 0 = Δ.side T 1 ∧ Δ.side T 1 = Δ.side T 2) := by
  rintro ⟨h01, h12⟩
  have hall : ∀ i : Fin 3, Δ.side T i = Δ.side T 0 := by
    intro i
    fin_cases i
    exacts [rfl, h01.symm, (h01.trans h12).symm]
  have h := Δ.card_side (Δ.side T 0)
  have hinj : Function.Injective (fun i : Fin 3 =>
      (⟨(T, i), hall i⟩ : {p : Δ.Face × Fin 3 // Δ.side p.1 p.2 = Δ.side T 0})) :=
    fun i j hij => congrArg (fun p => p.1.2) hij
  have h3 := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h3
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
  omega

/-- A boundary edge exists in some triangulation: the sides of the single triangle are sides of
one face only. -/
theorem exists_card_side_eq_one : ∃ (Δ : CombinatorialTriangulation) (e : Δ.Edge),
    Nat.card {p : Δ.Face × Fin 3 // Δ.side p.1 p.2 = e} = 1 :=
  ⟨triangle, 0, by rw [Nat.card_eq_fintype_card]; decide⟩

/-- An inner edge exists in some triangulation: on the once-punctured torus every edge is a side
twice. -/
theorem exists_card_side_eq_two : ∃ (Δ : CombinatorialTriangulation) (e : Δ.Edge),
    Nat.card {p : Δ.Face × Fin 3 // Δ.side p.1 p.2 = e} = 2 :=
  ⟨puncturedTorus, 0, puncturedTorus_card_side 0⟩

/-- The count of sides on the two examples: the triangle has `3 · 1` sides on `3` boundary edges,
the once-punctured torus `3 · 2` sides on `3` inner edges, where `3 · #F = 2 · #E`. -/
theorem card_face_edge_triangle_puncturedTorus :
    (Fintype.card triangle.Face = 1 ∧ Fintype.card triangle.Edge = 3) ∧
      Fintype.card puncturedTorus.Face = 2 ∧ Fintype.card puncturedTorus.Edge = 3 :=
  ⟨⟨rfl, rfl⟩, rfl, rfl⟩

end CombinatorialTriangulation

/-! ## The Weil–Petersson form through the numbers `a e e'` -/

namespace CombinatorialTriangulation

/-- A sum over pairs of edges weighted by the number of corners with a given pair of edges is a
sum over the corners. -/
theorem sum_mul_card_corner (Δ : CombinatorialTriangulation) (k l : Δ.Edge → ℤ)
    (f g : Δ.Face × Fin 3 → Δ.Edge) :
    ∑ e, ∑ e', k e * l e' * (Fintype.card {p : Δ.Face × Fin 3 // f p = e ∧ g p = e'} : ℤ) =
      ∑ p, k (f p) * l (g p) := by
  classical
  have h : ∀ e e', (Fintype.card {p : Δ.Face × Fin 3 // f p = e ∧ g p = e'} : ℤ) =
      ∑ p, if f p = e then (if g p = e' then 1 else 0) else 0 := by
    intro e e'
    rw [Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h1 : f p = e <;> by_cases h2 : g p = e' <;> simp [h1, h2]
  simp only [h, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Finset.sum_comm (s := (Finset.univ : Finset Δ.Edge))
    (t := (Finset.univ : Finset (Δ.Face × Fin 3)))]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp

/-- The Weil–Petersson form in the source's form: its value on `k` and `l` is the sum over all
pairs of edges `e`, `e'` of `k e * l e' * (a e e' - a e' e)`, where `a e e'` is the number of
corners `(T, i)` of the faces at which the side `e' = side T (i + 1)` follows the side
`e = side T i`. -/
theorem weilPetersson_eq_sum_card (Δ : CombinatorialTriangulation) (k l : Δ.Edge → ℤ) :
    Δ.weilPetersson k l = ∑ e, ∑ e', k e * l e' *
      ((Fintype.card {p : Δ.Face × Fin 3 // Δ.side p.1 p.2 = e ∧ Δ.side p.1 (p.2 + 1) = e'} : ℤ) -
        Fintype.card {p : Δ.Face × Fin 3 // Δ.side p.1 p.2 = e' ∧ Δ.side p.1 (p.2 + 1) = e}) := by
  have h1 := sum_mul_card_corner Δ k l (fun p => Δ.side p.1 p.2) (fun p => Δ.side p.1 (p.2 + 1))
  have h2 := sum_mul_card_corner Δ k l (fun p => Δ.side p.1 (p.2 + 1)) (fun p => Δ.side p.1 p.2)
  have hswap : ∀ e e', Fintype.card
        {p : Δ.Face × Fin 3 // Δ.side p.1 p.2 = e' ∧ Δ.side p.1 (p.2 + 1) = e} =
      Fintype.card {p : Δ.Face × Fin 3 // Δ.side p.1 (p.2 + 1) = e ∧ Δ.side p.1 p.2 = e'} :=
    fun e e' => Fintype.card_congr (Equiv.subtypeEquivRight fun p => and_comm)
  have h3 : ∑ e, ∑ e', k e * l e' *
      ((Fintype.card {p : Δ.Face × Fin 3 // Δ.side p.1 p.2 = e ∧ Δ.side p.1 (p.2 + 1) = e'} : ℤ) -
        Fintype.card {p : Δ.Face × Fin 3 // Δ.side p.1 p.2 = e' ∧ Δ.side p.1 (p.2 + 1) = e}) =
      ∑ p : Δ.Face × Fin 3, k (Δ.side p.1 p.2) * l (Δ.side p.1 (p.2 + 1)) -
        ∑ p : Δ.Face × Fin 3, k (Δ.side p.1 (p.2 + 1)) * l (Δ.side p.1 p.2) := by
    rw [← h1, ← h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e' _ => ?_
    rw [hswap e e', mul_sub]
  rw [h3, ← Finset.sum_sub_distrib, Fintype.sum_prod_type]
  simp only [weilPetersson, LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.compl₁₂_apply,
    LinearMap.mul_apply', LinearMap.proj_apply]

/-- At most one corner of a face has a given side followed by a given other side, so the corners
at which `e'` follows `e` are as many as the faces in which `e'` follows `e`: the number
`a e e'` of the source counts faces. -/
theorem card_corner_eq_card_face (Δ : CombinatorialTriangulation) (e e' : Δ.Edge) :
    Nat.card {p : Δ.Face × Fin 3 // Δ.side p.1 p.2 = e ∧ Δ.side p.1 (p.2 + 1) = e'} =
      Nat.card {T : Δ.Face // ∃ i : Fin 3, Δ.side T i = e ∧ Δ.side T (i + 1) = e'} := by
  refine Nat.card_congr (Equiv.ofBijective (fun p => ⟨p.1.1, p.1.2, p.2⟩) ⟨?_, ?_⟩)
  · rintro ⟨⟨T, i⟩, hi⟩ ⟨⟨T', j⟩, hj⟩ h
    obtain rfl : T = T' := congrArg Subtype.val h
    have h1 : Δ.side T i = Δ.side T j := hi.1.trans hj.1.symm
    have h2 : Δ.side T (i + 1) = Δ.side T (j + 1) := hi.2.trans hj.2.symm
    have hij : i = j := by
      by_contra hij
      refine not_side_eq_side_eq_side Δ T ?_
      fin_cases i <;> fin_cases j <;> simp_all
    subst hij
    rfl
  · rintro ⟨T, i, hi⟩
    exact ⟨⟨(T, i), hi⟩, rfl⟩

end CombinatorialTriangulation

/-! ## Balance face by face, the sign of the edge exponent, existence of gluings -/

section FaceByFace

/-- Balance is asked face by face: on two disjoint triangles `δ₀ + δ₃` has an even sum over all
the edges, but an odd sum on each face, and is not balanced. -/
theorem twoTriangles_pair_not_mem :
    (Pi.single 0 1 + Pi.single 3 1 : Fin 6 → ℤ) ∉ twoTriangles.balancedMaps ∧
      Even (∑ e, (Pi.single 0 1 + Pi.single 3 1 : Fin 6 → ℤ) e) :=
  ⟨fun h => by have := h 0; revert this; decide, by decide⟩

/-- The edge generator has the exponent `2 δ_e`, not `-2 δ_e`: on the triangle
`X₀ Z^{δ₀ + δ₁} = ω² Z^{3 δ₀ + δ₁}`. -/
theorem triangle_edgeGenerator_mul_pair (ω : Rˣ) :
    triangle.edgeGenerator R ω 0 *
        triangle.balancedMonomial R ω ⟨Pi.single 0 1 + Pi.single 1 1, triangle_pair_mem⟩ =
      algebraMap R _ ↑(ω ^ (2 : ℤ)) *
        triangle.balancedMonomial R ω
          ⟨Pi.single 0 3 + Pi.single 1 1, fun T => by cases T; decide⟩ := by
  simp only [edgeGenerator, balancedMonomial, monomial_mul]
  congr 2
  exact Subtype.ext (by decide)

/-- Two disjoint triangles cannot be glued to the punctured torus along any two edges: a gluing
removes exactly one edge, and the punctured torus has three edges fewer. -/
theorem isEmpty_gluing_twoTriangles_puncturedTorus (a b : Fin 6) :
    IsEmpty (twoTriangles.Gluing puncturedTorus a b) :=
  ⟨fun g => by have := g.card_edge_add_one; revert this; decide⟩

end FaceByFace

namespace CombinatorialTriangulation

/-- The edge `b` sent to `a`, every other edge to itself. -/
def glueEdge (Δ : CombinatorialTriangulation) (a b : Δ.Edge) (hab : a ≠ b) (e : Δ.Edge) :
    {e : Δ.Edge // e ≠ b} :=
  if h : e = b then ⟨a, hab⟩ else ⟨e, h⟩

/-- Gluings exist: two distinct boundary edges `a`, `b` of a triangulation, each a side of
exactly one face, can be glued. The glued triangulation has the edges other than `b` and the
same faces, with `b` replaced by `a` in every side. -/
theorem exists_gluing (Δ : CombinatorialTriangulation) (a b : Δ.Edge) (hab : a ≠ b)
    (ha : Nat.card {p : Δ.Face × Fin 3 // Δ.side p.1 p.2 = a} = 1)
    (hb : Nat.card {p : Δ.Face × Fin 3 // Δ.side p.1 p.2 = b} = 1) :
    ∃ Δ' : CombinatorialTriangulation, Nonempty (Δ.Gluing Δ' a b) := by
  classical
  have key : ∀ e e' : Δ.Edge, Δ.glueEdge a b hab e = Δ.glueEdge a b hab e' ↔
      e = e' ∨ (e = a ∧ e' = b) ∨ (e = b ∧ e' = a) := by
    intro e e'
    unfold glueEdge
    by_cases h : e = b <;> by_cases h' : e' = b
    · subst h; subst h'; simp
    · subst h
      simp only [dif_pos, dif_neg h', Subtype.mk.injEq]
      constructor
      · intro h; exact Or.inr (Or.inr ⟨trivial, h.symm⟩)
      · rintro (h | ⟨h, -⟩ | ⟨-, h⟩)
        · exact absurd h.symm h'
        · exact absurd h.symm hab
        · exact h.symm
    · subst h'
      simp only [dif_pos, dif_neg h, Subtype.mk.injEq]
      constructor
      · intro h; exact Or.inr (Or.inl ⟨h, trivial⟩)
      · rintro (h' | ⟨h', -⟩ | ⟨h', -⟩)
        · exact absurd h' h
        · exact h'
        · exact absurd h' h
    · simp only [dif_neg h, dif_neg h', Subtype.mk.injEq]
      constructor
      · intro h; exact Or.inl h
      · rintro (h'' | ⟨-, h''⟩ | ⟨h'', -⟩)
        · exact h''
        · exact absurd h'' h'
        · exact absurd h'' h
  refine ⟨{ Edge := {e : Δ.Edge // e ≠ b}
            Face := Δ.Face
            side := fun T i => Δ.glueEdge a b hab (Δ.side T i)
            card_side := ?_ }, ⟨{ a_ne_b := hab
                                  card_eq_one := ?_
                                  edgeMap := Δ.glueEdge a b hab
                                  faceEquiv := Equiv.refl _
                                  side_faceEquiv := fun _ _ => rfl
                                  edgeMap_eq_iff := key }⟩⟩
  · rintro ⟨e, he⟩
    by_cases hea : e = a
    · subst hea
      have h2 : Nat.card {p : Δ.Face × Fin 3 // Δ.glueEdge e b hab (Δ.side p.1 p.2) = ⟨e, he⟩} =
          2 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at ha hb
        have : (Finset.univ.filter fun p : Δ.Face × Fin 3 =>
            Δ.glueEdge e b hab (Δ.side p.1 p.2) = ⟨e, he⟩) =
            (Finset.univ.filter fun p : Δ.Face × Fin 3 => Δ.side p.1 p.2 = e) ∪
              (Finset.univ.filter fun p : Δ.Face × Fin 3 => Δ.side p.1 p.2 = b) := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          have := key (Δ.side p.1 p.2) e
          rw [show Δ.glueEdge e b hab e = ⟨e, he⟩ from dif_neg he] at this
          rw [this]
          constructor
          · rintro (h | ⟨h, -⟩ | ⟨h, -⟩)
            · exact Or.inl h
            · exact Or.inl h
            · exact Or.inr h
          · rintro (h | h)
            · exact Or.inl h
            · exact Or.inr (Or.inr ⟨h, rfl⟩)
        rw [this, Finset.card_union_of_disjoint, ha, hb]
        rw [Finset.disjoint_filter]
        intro p _ h h'
        exact hab (h.symm.trans h')
      rw [h2]; simp
    · have h1 : Nat.card {p : Δ.Face × Fin 3 // Δ.glueEdge a b hab (Δ.side p.1 p.2) = ⟨e, he⟩} =
          Nat.card {p : Δ.Face × Fin 3 // Δ.side p.1 p.2 = e} := by
        refine Nat.card_congr (Equiv.subtypeEquivRight fun p => ?_)
        have := key (Δ.side p.1 p.2) e
        rw [show Δ.glueEdge a b hab e = ⟨e, he⟩ from dif_neg he] at this
        rw [this]
        constructor
        · rintro (h | ⟨-, h⟩ | ⟨-, h⟩)
          · exact h
          · exact absurd h he
          · exact absurd h hea
        · exact Or.inl
      rw [h1]; exact Δ.card_side e
  · intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl
    · exact ha
    · exact hb

end CombinatorialTriangulation
