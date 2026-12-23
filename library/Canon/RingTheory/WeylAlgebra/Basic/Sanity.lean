import Canon.Lemmas.Algebra.PolynomialDiffOperator
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Operators
import Canon.RingTheory.WeylAlgebra.Basic
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.SimpleRing.Basic

noncomputable section

open CategoryTheory MulOpposite MvPolynomial

universe u v w

namespace AlgCat

variable (R : Type u) [CommRing R]

/-- The opposite algebra `B°` has the underlying `R`-module of `B` (via `op`), with the
multiplication reversed: `op (s * t) = op t * op s`. -/
theorem opEquivalence_reverses_mul (B : AlgCat.{w} R) :
    ∃ e : B ≃ (opEquivalence R).functor.obj B,
      (∀ s t : B, e (s * t) = e t * e s) ∧ ∀ (r : R) (s : B), e (r • s) = r • e s :=
  ⟨MulOpposite.opEquiv, fun _ _ => rfl, fun _ _ => rfl⟩

/-- The opposite of an algebra map `f` is `f` itself on underlying elements. -/
theorem opEquivalence_map_op {B B' : AlgCat.{w} R} (f : B ⟶ B') (b : B) :
    ((opEquivalence R).functor.map f).hom (op b) = op (f.hom b) := rfl

/-- Degenerate case: the opposite of a commutative algebra is isomorphic to it, by `unop`. -/
theorem opEquivalence_obj_iso_of_comm (B : AlgCat.{w} R) (h : ∀ s t : B, s * t = t * s) :
    Nonempty ((opEquivalence R).functor.obj B ≅ B) :=
  ⟨AlgEquiv.toAlgebraIso (R := R) (X₁ := Bᵐᵒᵖ) (X₂ := B)
    { toFun := unop, invFun := op, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_mul' := fun _ _ => h _ _, map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }⟩

end AlgCat

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Type w} [CommRing R]

/-- The sections of `A°` over `U` are those of `A` (via `op`), with the same `R`-action and the
same restriction maps, and with multiplication reversed. -/
theorem algebraOp_sections (A : Sheaf J (AlgCat.{w} R)) :
    ∃ e : ∀ U : Cᵒᵖ, A.obj.obj U ≃ A.algebraOp.obj.obj U,
      (∀ U (s t : A.obj.obj U), e U (s * t) = e U t * e U s) ∧
      (∀ U (r : R) (s : A.obj.obj U), e U (r • s) = r • e U s) ∧
      ∀ (U V : Cᵒᵖ) (f : U ⟶ V) (s : A.obj.obj U),
        e V ((A.obj.map f).hom s) = (A.algebraOp.obj.map f).hom (e U s) :=
  ⟨fun _ => MulOpposite.opEquiv, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- `A°° ≅ A`: the op autoequivalence of `AlgCat R` is its own inverse. -/
theorem algebraOp_algebraOp (A : Sheaf J (AlgCat.{w} R)) :
    Nonempty (A.algebraOp.algebraOp ≅ A) :=
  ⟨(sheafToPresheaf J _).preimageIso (Functor.isoWhiskerLeft A.obj
      (NatIso.ofComponents (fun B => (AlgEquiv.opOp R B).symm.toAlgebraIso) fun _ => rfl :
        (AlgCat.opEquivalence R).functor ⋙ (AlgCat.opEquivalence R).functor ≅ 𝟭 _) ≪≫
    A.obj.rightUnitor)⟩

/-- Degenerate case: `A° ≅ A` when every algebra of sections of `A` is commutative. -/
theorem algebraOp_iso_of_comm (A : Sheaf J (AlgCat.{w} R))
    (h : ∀ U (s t : A.obj.obj U), s * t = t * s) : Nonempty (A.algebraOp ≅ A) :=
  ⟨(sheafToPresheaf J _).preimageIso (NatIso.ofComponents (fun U =>
      AlgEquiv.toAlgebraIso (R := R) (X₁ := (A.obj.obj U)ᵐᵒᵖ) (X₂ := A.obj.obj U)
        { toFun := unop, invFun := op, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
          map_mul' := fun _ _ => h U _ _, map_add' := fun _ _ => rfl,
          commutes' := fun _ => rfl }) fun _ => rfl)⟩

end CategoryTheory.Sheaf

namespace WeylAlgebra

variable (R : Type u) [CommRing R] (ι : Type v)

/-- `∂_i X_i = X_i ∂_i + 1` in `D(n)`. -/
theorem D_mul_X (i : ι) : (D i * X i : WeylAlgebra R ι) = X i * D i + 1 := by
  simpa only [map_mul, map_add, map_one, X, D] using RingQuot.mkAlgHom_rel R (Rel.DXSelf (R := R) i)

/-- The coordinates commute, the derivations commute, and a derivation commutes with the other
coordinates. -/
theorem X_comm_D_comm (i j : ι) :
    (X i * X j : WeylAlgebra R ι) = X j * X i ∧ (D i * D j : WeylAlgebra R ι) = D j * D i ∧
      (i ≠ j → (D i * X j : WeylAlgebra R ι) = X j * D i) :=
  ⟨by simpa only [map_mul, X] using RingQuot.mkAlgHom_rel R (Rel.XX (R := R) i j),
    by simpa only [map_mul, D] using RingQuot.mkAlgHom_rel R (Rel.DD (R := R) i j),
    fun h => by simpa only [map_mul, X, D] using RingQuot.mkAlgHom_rel R (Rel.DX (R := R) i j h)⟩

/-- The universal property: elements `x_i`, `d_i` of an algebra with the canonical commutation
relations are the images of `X_i`, `∂_i` under exactly one map of algebras. -/
theorem existsUnique_algHom {A : Type w} [Ring A] [Algebra R A] (x d : ι → A)
    (hx : ∀ i j, x i * x j = x j * x i) (hd : ∀ i j, d i * d j = d j * d i)
    (hdx : ∀ i j, i ≠ j → d i * x j = x j * d i) (hdx' : ∀ i, d i * x i = x i * d i + 1) :
    ∃! f : WeylAlgebra R ι →ₐ[R] A, (∀ i, f (X i) = x i) ∧ ∀ i, f (D i) = d i := by
  refine ⟨RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R (Sum.elim x d), ?_⟩, ⟨fun i => ?_, fun i => ?_⟩,
    fun g hg => RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext fun a => ?_))⟩
  · rintro _ _ (⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j, h⟩ | ⟨i⟩) <;>
      simp only [map_mul, map_add, map_one, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr]
    exacts [hx i j, hd i j, hdx i j h, hdx' i]
  · simp only [X, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply, Sum.elim_inl]
  · simp only [D, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply, Sum.elim_inr]
  · rcases a with i | i
    · refine (hg.1 i).trans ?_
      simp
    · refine (hg.2 i).trans ?_
      simp

/-- The coordinates and the derivations generate the Weyl algebra. -/
theorem adjoin_X_D_eq_top :
    Algebra.adjoin R (Set.range X ∪ Set.range D : Set (WeylAlgebra R ι)) = ⊤ := by
  refine Algebra.eq_top_iff.2 fun a => ?_
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective R _ a
  induction a using FreeAlgebra.induction with
  | grade0 c => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ c
  | grade1 a =>
    rcases a with i | i
    exacts [Algebra.subset_adjoin (.inl ⟨i, rfl⟩), Algebra.subset_adjoin (.inr ⟨i, rfl⟩)]
  | mul a b ha hb => rw [map_mul]; exact mul_mem ha hb
  | add a b ha hb => rw [map_add]; exact add_mem ha hb

/-- `D(n)` acts on the polynomial ring `R[X_i]`, `X_i` by multiplication and `∂_i` by `∂/∂X_i`. -/
theorem exists_polynomial_representation :
    ∃ ρ : WeylAlgebra R ι →ₐ[R] Module.End R (MvPolynomial ι R),
      (∀ i, ρ (X i) = LinearMap.mulLeft R (MvPolynomial.X i)) ∧
      ∀ i, ρ (D i) = (MvPolynomial.pderiv (R := R) i).toLinearMap := by
  refine (existsUnique_algHom R ι _ _ (fun i j => ?_) (fun i j => ?_) (fun i j h => ?_)
    fun i => ?_).exists
  · exact LinearMap.ext fun p => mul_left_comm _ _ p
  · exact LinearMap.ext fun p => MvPolynomial.pderiv_pderiv_swap i j p
  · exact LinearMap.ext fun p => by
      simp [Derivation.leibniz, MvPolynomial.pderiv_X_of_ne (Ne.symm h)]
  · exact LinearMap.ext fun p => by simp [Derivation.leibniz]

/-- Over a nontrivial ring `D(n)` is not commutative: `∂_i X_i ≠ X_i ∂_i`. -/
theorem D_mul_X_ne_X_mul_D [Nontrivial R] (i : ι) :
    (D i * X i : WeylAlgebra R ι) ≠ X i * D i := by
  obtain ⟨ρ, hX, hD⟩ := exists_polynomial_representation R ι
  intro h
  have e1 : ρ (D i * X i) 1 = ρ (D i) (ρ (X i) 1) :=
    congrArg (fun f : Module.End R (MvPolynomial ι R) => f 1) (map_mul ρ (D i) (X i))
  have e2 : ρ (X i * D i) 1 = ρ (X i) (ρ (D i) 1) :=
    congrArg (fun f : Module.End R (MvPolynomial ι R) => f 1) (map_mul ρ (X i) (D i))
  have h1 : ρ (D i) (ρ (X i) 1) = ρ (X i) (ρ (D i) 1) :=
    e1.symm.trans ((congrArg (fun a => ρ a 1) h).trans e2)
  rw [hX, hD] at h1
  simp only [LinearMap.mulLeft_apply, Derivation.coeFn_coe, mul_one, MvPolynomial.pderiv_X_self,
    Derivation.map_one_eq_zero, mul_zero] at h1
  exact one_ne_zero h1

/-- No relation equates `∂_i X_i` with `X_i ∂_i`: the two differ by `1`. -/
theorem not_rel_D_mul_X_self [Nontrivial R] (i : ι) :
    ¬ Rel R ι (FreeAlgebra.ι R (.inr i) * FreeAlgebra.ι R (.inl i))
      (FreeAlgebra.ι R (.inl i) * FreeAlgebra.ι R (.inr i)) := fun h =>
  D_mul_X_ne_X_mul_D R ι i <| by
    simpa only [map_mul, X, D] using RingQuot.mkAlgHom_rel R h

/-- The principal antiautomorphism fixes `X_i` and negates `∂_i`. -/
theorem principalAntiautomorphism_X_D (i : ι) :
    principalAntiautomorphism R ι (op (X i)) = X i ∧
      principalAntiautomorphism R ι (op (D i)) = -D i := by
  constructor
  · rw [principalAntiautomorphism_apply, unop_op]
    simp only [transposeHom, X, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply,
      Sum.elim_inl, unop_op]
  · rw [principalAntiautomorphism_apply, unop_op]
    simp only [transposeHom, D, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply,
      Sum.elim_inr, unop_op]

/-- Uniqueness: an algebra map `D(n)° → D(n)` with `X_i ↦ X_i` and `∂_i ↦ -∂_i` is `φ`. -/
theorem principalAntiautomorphism_unique (f : (WeylAlgebra R ι)ᵐᵒᵖ →ₐ[R] WeylAlgebra R ι)
    (hX : ∀ i, f (op (X i)) = X i) (hD : ∀ i, f (op (D i)) = -D i) :
    f = (principalAntiautomorphism R ι : (WeylAlgebra R ι)ᵐᵒᵖ →ₐ[R] WeylAlgebra R ι) := by
  have key : AlgHom.opComm.symm f = transposeHom R ι := by
    refine RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext fun a => ?_))
    rcases a with i | i
    · change op (f (op (X i))) = transposeHom R ι (X i)
      rw [hX]
      simp only [transposeHom, X, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply,
        Sum.elim_inl]
    · change op (f (op (D i))) = transposeHom R ι (D i)
      rw [hD]
      simp only [transposeHom, D, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply,
        Sum.elim_inr]
  refine AlgHom.ext fun x => ?_
  change f x = unop (transposeHom R ι (unop x))
  rw [← key]
  rfl

/-- `φ` is an involution: `φ(φ(x)°) = x`. -/
theorem principalAntiautomorphism_involutive (x : WeylAlgebra R ι) :
    principalAntiautomorphism R ι (op (principalAntiautomorphism R ι (op x))) = x :=
  (principalAntiautomorphism R ι).apply_symm_apply x

/-- Pairwise commuting elements of an algebra are values of a map from polynomials. -/
theorem exists_algHom_of_commute {σ : Type*} {A : Type*} [Ring A] [Algebra R A] (T : σ → A)
    (h : ∀ i j, Commute (T i) (T j)) :
    ∃ f : MvPolynomial σ R →ₐ[R] A, ∀ i, f (MvPolynomial.X i) = T i :=
  haveI := Algebra.isMulCommutative_adjoin R (s := Set.range T)
    (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact h i j)
  open scoped IsMulCommutative in
  ⟨(Algebra.adjoin R (Set.range T)).val.comp
    (MvPolynomial.aeval fun i => ⟨T i, Algebra.subset_adjoin ⟨i, rfl⟩⟩), fun i => by simp⟩

/-- Moving the derivation past a power of the coordinate. -/
theorem D_mul_X_pow (i : ι) (n : ℕ) :
    (D i * X i ^ n : WeylAlgebra R ι) = X i ^ n * D i + n • X i ^ (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, add_mul, mul_assoc, D_mul_X, mul_add, ← mul_assoc, mul_one,
      smul_mul_assoc]
    rcases n with _ | n
    · simp
    · rw [Nat.add_sub_cancel, Nat.add_sub_cancel, ← pow_succ, ← pow_succ, add_assoc,
        ← succ_nsmul']

/-- Moving a power of the derivation past the coordinate. -/
theorem D_pow_mul_X (i : ι) (n : ℕ) :
    (D i ^ n * X i : WeylAlgebra R ι) = X i * D i ^ n + n • D i ^ (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, ih, mul_add, ← mul_assoc, D_mul_X, add_mul, one_mul, mul_assoc,
      mul_smul_comm]
    rcases n with _ | n
    · simp
    · rw [Nat.add_sub_cancel, Nat.add_sub_cancel, ← pow_succ', ← pow_succ', add_assoc,
        ← succ_nsmul']

/-- **Symbols**: with the coordinates written to the left of the derivations, the elements of the
Weyl algebra are the polynomials in coordinates `x_i` and momenta `ξ_i`, and a generator is
multiplied by these rules. -/
theorem exists_symbol :
    ∃ S : WeylAlgebra R ι ≃ₗ[R] MvPolynomial (ι ⊕ ι) R, S 1 = 1 ∧
      (∀ i a, S (X i * a) = MvPolynomial.X (.inl i) * S a) ∧
      (∀ i a, S (D i * a) = MvPolynomial.X (.inr i) * S a + pderiv (.inl i) (S a)) ∧
      (∀ i a, S (a * X i) = MvPolynomial.X (.inl i) * S a + pderiv (.inr i) (S a)) ∧
      ∀ i a, S (a * D i) = MvPolynomial.X (.inr i) * S a := by
  classical
  obtain ⟨s, ⟨hX, hD⟩, -⟩ := existsUnique_algHom R ι
    (fun i => LinearMap.mulLeft R (MvPolynomial.X (.inl i) : MvPolynomial (ι ⊕ ι) R))
    (fun i => LinearMap.mulLeft R (MvPolynomial.X (.inr i)) + (pderiv (.inl i)).toLinearMap)
    (fun i j => LinearMap.ext fun p => mul_left_comm _ _ p)
    (fun i j => LinearMap.ext fun p => by
      simp [Derivation.leibniz, pderiv_pderiv_swap (.inl i) (.inl j) p, pderiv_X]; ring)
    (fun i j h => LinearMap.ext fun p => by simp [Derivation.leibniz, pderiv_X, h.symm]; ring)
    (fun i => LinearMap.ext fun p => by simp [Derivation.leibniz, mul_add]; ring)
  obtain ⟨N, hN⟩ := exists_algHom_of_commute R
    (Sum.elim (fun i => LinearMap.mulLeft R (X i : WeylAlgebra R ι))
      fun i => LinearMap.mulRight R (D i)) (by
      rintro (i | i) (j | j)
      · exact LinearMap.ext fun a => by simp [← mul_assoc, (X_comm_D_comm R ι i j).1]
      · exact LinearMap.commute_mulLeft_right _ _
      · exact (LinearMap.commute_mulLeft_right _ _).symm
      · exact LinearMap.ext fun a => by simp [mul_assoc, (X_comm_D_comm R ι i j).2.1])
  -- operators that commute with the generators commute with everything
  have hs (T : Module.End R (MvPolynomial (ι ⊕ ι) R)) (hT : ∀ i, Commute (s (X i)) T)
      (hT' : ∀ i, Commute (s (D i)) T) (a : WeylAlgebra R ι) : s a (T 1) = T (s a 1) := by
    have h : Algebra.adjoin R (Set.range X ∪ Set.range D) ≤
        (Subalgebra.centralizer R {T}).comap s := Algebra.adjoin_le <| by
      rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩) _ rfl
      exacts [(hT i).eq.symm, (hT' i).eq.symm]
    have h' := h (adjoin_X_D_eq_top R ι ▸ Algebra.mem_top : a ∈ _) T rfl
    exact (LinearMap.congr_fun h' 1).symm
  -- the symbol of `a` is `s a 1`, and `N p 1` is the element with the symbol `p`
  have hsN (p : MvPolynomial (ι ⊕ ι) R) (a : WeylAlgebra R ι) : s (N p a) 1 = p * s a 1 := by
    induction p using MvPolynomial.induction_on generalizing a with
    | C r => simp [← MvPolynomial.algebraMap_eq, Module.algebraMap_end_apply, Algebra.smul_def]
    | add p q hp hq => simp [hp, hq, add_mul]
    | mul_X p j hp =>
      rw [map_mul, Module.End.mul_apply, hp, mul_assoc]
      rcases j with j | j
      · simp [hN, hX]
      · have h := hs (LinearMap.mulLeft R (MvPolynomial.X (.inr j)))
          (fun i => hX i ▸ LinearMap.ext fun p => mul_left_comm _ _ p)
          (fun i => hD i ▸ LinearMap.ext fun p => by simp [Derivation.leibniz, pderiv_X]; ring) a
        simpa [hN, hD] using congrArg (p * ·) h
  have hDN (i : ι) (p : MvPolynomial (ι ⊕ ι) R) (b : WeylAlgebra R ι) :
      D i * N p b = N p (D i * b) + N (pderiv (.inl i) p) b := by
    induction p using MvPolynomial.induction_on generalizing b with
    | C r => simp [← MvPolynomial.algebraMap_eq, Module.algebraMap_end_apply]
    | add p q hp hq => simp [hp, hq, mul_add]; abel
    | mul_X p j hp =>
      have hj : D i * N (MvPolynomial.X j) b =
          N (MvPolynomial.X j) (D i * b) + N (pderiv (.inl i) (MvPolynomial.X j)) b := by
        rcases j with j | j
        · rcases eq_or_ne i j with rfl | h
          · simp [hN, ← mul_assoc, D_mul_X, add_mul]
          · simp [hN, ← mul_assoc, (X_comm_D_comm R ι i j).2.2 h, pderiv_X, h.symm]
        · simp [hN, mul_assoc, pderiv_X]
      simp only [map_mul, Module.End.mul_apply, hp, hj, map_add, pderiv_mul, LinearMap.add_apply]
      abel
  have hNs (a : WeylAlgebra R ι) (p : MvPolynomial (ι ⊕ ι) R) : N (s a p) 1 = a * N p 1 := by
    have ha : a ∈ Algebra.adjoin R (Set.range X ∪ Set.range D) :=
      adjoin_X_D_eq_top R ι ▸ Algebra.mem_top
    induction ha using Algebra.adjoin_induction generalizing p with
    | mem a ha =>
      rcases ha with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · simp [hX, hN]
      · have h : N p (N (MvPolynomial.X (.inr i)) 1) = N (MvPolynomial.X (.inr i)) (N p 1) := by
          rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, mul_comm, map_mul]
        simpa [hD, hDN, hN] using h.symm
    | algebraMap r => simp [Module.algebraMap_end_apply, Algebra.smul_def]
    | add a b _ _ ha hb => simp [ha, hb, add_mul]
    | mul a b _ _ ha hb => simp [ha, hb, mul_assoc]
  let S : WeylAlgebra R ι ≃ₗ[R] MvPolynomial (ι ⊕ ι) R :=
    .ofLinearMap ((LinearMap.applyₗ 1).comp s.toLinearMap) ((LinearMap.applyₗ 1).comp N.toLinearMap)
      (LinearMap.ext fun p => by simpa using hsN p 1)
      (LinearMap.ext fun a => by simpa using hNs a 1)
  have hS (a : WeylAlgebra R ι) : S a = s a 1 := rfl
  refine ⟨S, ?_, fun i a => ?_, fun i a => ?_, fun i a => ?_, fun i a => ?_⟩
  · simp [hS]
  · simp [hS, hX]
  · simp [hS, hD]
  · have h := hs (LinearMap.mulLeft R (MvPolynomial.X (.inl i)) + (pderiv (.inr i)).toLinearMap)
      (fun j => hX j ▸ LinearMap.ext fun p => by simp [Derivation.leibniz, pderiv_X]; ring)
      (fun j => hD j ▸ LinearMap.ext fun p => by
        simp [Derivation.leibniz, pderiv_X, pderiv_pderiv_swap (.inl j) (.inr i) p,
          Pi.single_apply, @eq_comm _ j]; ring) a
    simpa [hS, hX] using h
  · have h := hs (LinearMap.mulLeft R (MvPolynomial.X (.inr i)))
      (fun j => hX j ▸ LinearMap.ext fun p => mul_left_comm _ _ p)
      (fun j => hD j ▸ LinearMap.ext fun p => by simp [Derivation.leibniz, pderiv_X]; ring) a
    simpa [hS, hD] using h

/-- The relations are consistent: over a nonzero ring the Weyl algebra is not zero. -/
theorem nontrivial [Nontrivial R] : Nontrivial (WeylAlgebra R ι) :=
  let ⟨S, _⟩ := exists_symbol R ι
  S.symm.injective.nontrivial

/-- **Poincaré–Birkhoff–Witt**: the subalgebras of the coordinates and of the derivations are
polynomial rings and the products `X^α ∂^β` of their monomials are a basis of the Weyl algebra. -/
theorem exists_monomial_basis :
    ∃ (px pd : MvPolynomial ι R →ₐ[R] WeylAlgebra R ι),
      (∀ i, px (MvPolynomial.X i) = X i) ∧ (∀ i, pd (MvPolynomial.X i) = D i) ∧
      ∃ b : Module.Basis ((ι →₀ ℕ) × (ι →₀ ℕ)) R (WeylAlgebra R ι),
        ∀ α β, b (α, β) = px (monomial α 1) * pd (monomial β 1) := by
  obtain ⟨S, h1, hX, -, -, hD⟩ := exists_symbol R ι
  obtain ⟨px, hpx⟩ := exists_algHom_of_commute R (X : ι → WeylAlgebra R ι) fun i j =>
    (X_comm_D_comm R ι i j).1
  obtain ⟨pd, hpd⟩ := exists_algHom_of_commute R (D : ι → WeylAlgebra R ι) fun i j =>
    (X_comm_D_comm R ι i j).2.1
  have hx (p : MvPolynomial ι R) (a : WeylAlgebra R ι) : S (px p * a) = rename .inl p * S a := by
    induction p using MvPolynomial.induction_on generalizing a with
    | C r => simp [← MvPolynomial.algebraMap_eq, ← Algebra.smul_def, smul_eq_C_mul]
    | add p q hp hq => simp [hp, hq, add_mul]
    | mul_X p i hp => simp [hp, hpx, hX, mul_assoc]
  have hd (p : MvPolynomial ι R) : S (pd p) = rename .inr p := by
    induction p using MvPolynomial.induction_on with
    | C r => simp [← MvPolynomial.algebraMap_eq, Algebra.algebraMap_eq_smul_one, h1]
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp, hpd, hD, mul_comm]
  refine ⟨px, pd, hpx, hpd, ((basisMonomials (ι ⊕ ι) R).map S.symm).reindex
    Finsupp.sumFinsuppEquivProdFinsupp, fun α β => ?_⟩
  rw [Module.Basis.reindex_apply, Module.Basis.map_apply, LinearEquiv.symm_apply_eq, hx, hd,
    rename_monomial, rename_monomial, monomial_mul, one_mul, coe_basisMonomials]
  congr 2
  ext (i | i) <;> simp [Finsupp.mapDomain_apply Sum.inl_injective,
    Finsupp.mapDomain_apply Sum.inr_injective, Finsupp.mapDomain_of_notMem_range]

section Field

variable (k : Type u) [Field k] {κ : Type v}

/-- In characteristic zero the centre of the Weyl algebra is the field of scalars. -/
theorem center_eq_bot [CharZero k] : Subalgebra.center k (WeylAlgebra k κ) = ⊥ := by
  obtain ⟨S, h1, hX, hD, hX', hD'⟩ := exists_symbol k κ
  refine eq_bot_iff.2 fun a ha => ?_
  rw [Subalgebra.mem_center_iff] at ha
  have h (i : κ ⊕ κ) : pderiv i (S a) = 0 := by
    rcases i with i | i
    · simpa [hD, hD'] using congrArg S (ha (D i))
    · simpa [hX, hX'] using congrArg S (ha (X i))
  refine Algebra.mem_bot.2 ⟨coeff 0 (S a), S.injective ?_⟩
  rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_eq_C_mul, mul_one,
    ← WeylAction.eq_C_of_pderiv_eq_zero h]

/-- In characteristic zero the Weyl algebra is simple. -/
theorem isSimpleRing [CharZero k] : IsSimpleRing (WeylAlgebra k κ) := by
  classical
  obtain ⟨S, h1, hX, hD, hX', hD'⟩ := exists_symbol k κ
  have := nontrivial k κ
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I => or_iff_not_imp_left.2 fun hI => ?_
  -- the symbols of the elements of an ideal are closed under partial derivatives
  have hd (i : κ ⊕ κ) (a : WeylAlgebra k κ) (ha : a ∈ I) : S.symm (pderiv i (S a)) ∈ I := by
    rcases i with i | i
    · have h : S.symm (pderiv (.inl i) (S a)) = D i * a - a * D i :=
        S.symm_apply_eq.2 (by simp [hD, hD'])
      exact h ▸ I.sub_mem (I.mul_mem_left _ _ ha) (I.mul_mem_right _ _ ha)
    · have h : S.symm (pderiv (.inr i) (S a)) = a * X i - X i * a :=
        S.symm_apply_eq.2 (by simp [hX, hX'])
      exact h ▸ I.sub_mem (I.mul_mem_right _ _ ha) (I.mul_mem_left _ _ ha)
  obtain ⟨a, ha, ha0⟩ : ∃ a ∈ I, a ≠ 0 := by
    by_contra! h
    exact hI (eq_bot_iff.2 fun a ha => (TwoSidedIdeal.mem_bot _).2 (h a ha))
  induction hn : (S a).totalDegree using Nat.strong_induction_on generalizing a with
  | _ n ih =>
    by_cases h : ∀ i, pderiv i (S a) = 0
    · have h' : a = algebraMap k _ (coeff 0 (S a)) := S.injective <| by
        rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_eq_C_mul, mul_one,
          ← WeylAction.eq_C_of_pderiv_eq_zero h]
      have hc : coeff 0 (S a) ≠ 0 := fun h0 => ha0 (by rw [h', h0, map_zero])
      have h1 := I.mul_mem_left (algebraMap k _ (coeff 0 (S a))⁻¹) _ ha
      rwa [h', ← map_mul, ← h', inv_mul_cancel₀ hc, map_one, I.one_mem_iff] at h1
    · push Not at h
      obtain ⟨i, hi⟩ := h
      refine ih _ ?_ _ (hd i a ha) (by simpa using hi) rfl
      obtain ⟨s, hs, hdeg⟩ := (pderiv i (S a)).support.exists_mem_eq_sup (support_nonempty.2 hi)
        fun t => t.sum fun _ e => e
      have hmem : s + Finsupp.single i 1 ∈ (S a).support := mem_support_iff.2 <|
        left_ne_zero_of_mul (coeff_pderiv (S a) s ▸ mem_support_iff.1 hs)
      have hle := le_totalDegree hmem
      rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl,
        Finsupp.sum_single_index rfl] at hle
      rw [S.apply_symm_apply, totalDegree, hdeg]
      omega

/-- The Weyl algebra of a field has no zero divisors. -/
theorem isDomain : IsDomain (WeylAlgebra k κ) := by
  classical
  obtain ⟨S, h1, hX, hD, -, hD'⟩ := exists_symbol k κ
  have := nontrivial k κ
  -- polynomials of degree less than `n`
  let L (n : ℕ) : Submodule k (MvPolynomial (κ ⊕ κ) k) := restrictSupport k {s | s.degree < n}
  have hL {n : ℕ} {p : MvPolynomial (κ ⊕ κ) k} : p ∈ L n ↔ ∀ s ∈ p.support, s.degree < n := Iff.rfl
  have hmul {m n : ℕ} {p q : MvPolynomial (κ ⊕ κ) k} (hp : p ∈ L (m + 1)) (hq : q ∈ L n) :
      p * q ∈ L (m + n) := hL.2 fun s hs => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul p q hs)
    have := hL.1 hp a ha
    have := hL.1 hq b hb
    rw [map_add]
    omega
  have hmono {m n : ℕ} (h : m ≤ n) : L m ≤ L n := fun p hp s hs => (hL.1 hp s hs).trans_le h
  have hx (j : κ ⊕ κ) : (MvPolynomial.X j : MvPolynomial (κ ⊕ κ) k) ∈ L 2 := hL.2 fun s hs => by
    simp [Finset.mem_singleton.1 (support_X (R := k) ▸ hs)]
  have hpd (j : κ ⊕ κ) {n : ℕ} {p : MvPolynomial (κ ⊕ κ) k} (hp : p ∈ L (n + 1)) :
      pderiv j p ∈ L n := hL.2 fun s hs => by
    have h := hL.1 hp (s + Finsupp.single j 1) <| mem_support_iff.2 <|
      left_ne_zero_of_mul (coeff_pderiv p s ▸ mem_support_iff.1 hs)
    simpa using h
  -- the symbol of a product is the product of the symbols up to terms of lower degree
  have key (m : ℕ) : ∀ s : κ ⊕ κ →₀ ℕ, s.degree = m → ∀ (n : ℕ) (b : WeylAlgebra k κ),
      S b ∈ L (n + 1) → S (S.symm (monomial s 1) * b) - monomial s 1 * S b ∈ L (n + m) := by
    induction m with
    | zero =>
      intro s hs n b hb
      obtain rfl := (Finsupp.degree_eq_zero_iff s).1 hs
      simp [show monomial (0 : κ ⊕ κ →₀ ℕ) (1 : k) = 1 from rfl, S.symm_apply_eq.2 h1.symm]
    | succ m ih =>
      intro s hs n b hb
      obtain ⟨j, hj⟩ : ∃ j, s j ≠ 0 := by
        by_contra! h
        simp [show s = 0 from Finsupp.ext h] at hs
      obtain ⟨s, rfl⟩ : ∃ t, s = t + Finsupp.single j 1 :=
        ⟨s - Finsupp.single j 1,
          (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hj))).symm⟩
      have hs' : s.degree = m := by simpa using hs
      rw [monomial_add_single, pow_one]
      rcases j with i | i
      · have h : S.symm (monomial s 1 * MvPolynomial.X (.inl i)) = X i * S.symm (monomial s 1) :=
          S.symm_apply_eq.2 (by simp [hX, mul_comm])
        have := hmul (hx (.inl i)) (ih s hs' n b hb)
        rw [h, mul_assoc, hX]
        convert this using 1 <;> ring_nf
      · have h : S.symm (monomial s 1 * MvPolynomial.X (.inr i)) = S.symm (monomial s 1) * D i :=
          S.symm_apply_eq.2 (by simp [hD', mul_comm])
        have hb' : S (D i * b) ∈ L (n + 1 + 1) := hD i b ▸ add_mem
          (hmono (by omega) (hmul (hx (.inr i)) hb)) (hmono (by omega) (hpd (.inl i) hb))
        have h2 := hmul (hL.2 fun t ht => by
          rw [Finset.mem_singleton.1 (support_monomial_subset ht), hs']
          exact m.lt_succ_self : monomial s 1 ∈ L (m + 1)) (hpd (.inl i) hb)
        have := add_mem (hmono (by omega : n + 1 + m ≤ n + (m + 1)) (ih s hs' (n + 1) _ hb'))
          (hmono (by omega : m + n ≤ n + (m + 1)) h2)
        rw [h, mul_assoc]
        convert this using 1
        rw [hD]
        ring
  have hab {m n : ℕ} {a b : WeylAlgebra k κ} (ha : S a ∈ L (m + 1)) (hb : S b ∈ L (n + 1)) :
      S (a * b) - S a * S b ∈ L (n + m) := by
    have h : L (m + 1) ≤ (L (n + m)).comap (S.toLinearMap ∘ₗ LinearMap.mulRight k b ∘ₗ
        S.symm.toLinearMap - LinearMap.mulRight k (S b)) := by
      rw [show L (m + 1) = _ from restrictSupport_eq_span k _, Submodule.span_le]
      rintro _ ⟨s, hs, rfl⟩
      exact hmono (by simp at hs; omega) (key _ s rfl n b hb)
    simpa using h ha
  have hdeg (p : MvPolynomial (κ ⊕ κ) k) : p ∈ L (p.totalDegree + 1) :=
    hL.2 fun s hs => Nat.lt_succ_of_le (le_totalDegree hs)
  have : NoZeroDivisors (WeylAlgebra k κ) := by
    refine ⟨fun {a b} h => ?_⟩
    by_contra! h0
    have ha : S a ≠ 0 := by simpa using h0.1
    have hb : S b ≠ 0 := by simpa using h0.2
    obtain ⟨s, hs, hs'⟩ := (S a * S b).support.exists_mem_eq_sup
      (support_nonempty.2 (mul_ne_zero ha hb)) fun t => t.sum fun _ e => e
    have h1 := hab (hdeg (S a)) (hdeg (S b))
    rw [h, map_zero, zero_sub, neg_mem_iff] at h1
    have h2 := hL.1 h1 s hs
    have h3 : s.degree = _ := hs'.symm.trans (totalDegree_mul_of_isDomain ha hb)
    omega
  exact NoZeroDivisors.to_isDomain _

/-- In characteristic zero the representation on polynomials is faithful, as is any other. -/
theorem polynomial_representation_injective [CharZero k]
    (ρ : WeylAlgebra k κ →ₐ[k] Module.End k (MvPolynomial κ k)) : Function.Injective ρ :=
  have := isSimpleRing k (κ := κ)
  ρ.toRingHom.injective

/-- In characteristic zero the Weyl algebra in finitely many variables is the algebra of
differential operators of affine space. -/
theorem exists_algEquiv_differentialOperators [CharZero k] [Finite κ] :
    ∃ e : WeylAlgebra k κ ≃ₐ[k] DerivedGeometry.differentialOperators k (MvPolynomial κ k),
      ∀ i, (e (X i) : Module.End k (MvPolynomial κ k)) = LinearMap.mulLeft k (MvPolynomial.X i) ∧
        (e (D i) : Module.End k (MvPolynomial κ k)) = (pderiv i).toLinearMap := by
  obtain ⟨ρ, hX, hD⟩ := exists_polynomial_representation k κ
  let c : DerivedGeometry.CoordinateSystem k (MvPolynomial κ k) κ :=
    { coord := MvPolynomial.X
      basis := KaehlerDifferential.mvPolynomialBasis k κ
      basis_apply := fun i => (KaehlerDifferential.mvPolynomialBasis k κ).repr.injective (by simp) }
  have hc (i : κ) : c.deriv i = pderiv i := derivation_ext fun j => by
    classical
    rw [pderiv_X, Pi.single_apply]
    exact (c.deriv_coord i j).trans (by simp [eq_comm])
  have hf (f : MvPolynomial κ k →ₐ[k] Module.End k (MvPolynomial κ k))
      (h : ∀ i, f (MvPolynomial.X i) ∈ ρ.range) (p : MvPolynomial κ k) : f p ∈ ρ.range := by
    induction p using MvPolynomial.induction_on with
    | C r => exact ⟨algebraMap k _ r, by simp [← MvPolynomial.algebraMap_eq]⟩
    | add p q hp hq => exact map_add f p q ▸ add_mem hp hq
    | mul_X p i hp => exact map_mul f p _ ▸ mul_mem hp (h i)
  have h : ρ.range = DerivedGeometry.differentialOperators k (MvPolynomial κ k) := by
    refine le_antisymm ?_ fun P hP => ?_
    · rw [← Algebra.map_top, ← adjoin_X_D_eq_top, AlgHom.map_adjoin, Algebra.adjoin_le_iff]
      rintro _ ⟨_, ⟨i, rfl⟩ | ⟨i, rfl⟩, rfl⟩ <;> refine c.mem_differentialOperators_iff.2 ?_
      · exact ⟨C (MvPolynomial.X i), LinearMap.ext fun p => by simp [c.operator_C_apply, hX]⟩
      · exact ⟨MvPolynomial.X i, by simp [MvPolynomial.X, c.operator_monomial, hc, hD]⟩
    · obtain ⟨p, rfl⟩ := c.mem_differentialOperators_iff.1 hP
      clear hP
      induction p using MvPolynomial.induction_on' with
      | monomial m a =>
        exact c.operator_monomial m a ▸ mul_mem (hf (Algebra.lmul k _) (fun i => ⟨X i, hX i⟩) a)
          (hf c.derivEval (fun i => ⟨D i, by simp [hD, hc]⟩) (monomial m 1))
      | add p q hp hq => exact map_add c.operator p q ▸ add_mem hp hq
  exact ⟨(AlgEquiv.ofInjective ρ (polynomial_representation_injective k ρ)).trans
    (Subalgebra.equivOfEq _ _ h), fun i => ⟨hX i, hD i⟩⟩

/-- With infinitely many variables there are more differential operators: the derivation that
sends every coordinate to `1` comes from no element of the Weyl algebra. -/
theorem exists_differentialOperator_notMem_range [Infinite κ]
    (ρ : WeylAlgebra k κ →ₐ[k] Module.End k (MvPolynomial κ k))
    (hX : ∀ i, ρ (X i) = LinearMap.mulLeft k (MvPolynomial.X i)) :
    ∃ T ∈ DerivedGeometry.differentialOperators k (MvPolynomial κ k), T ∉ ρ.range := by
  classical
  obtain ⟨S, -, hS, -, hS', -⟩ := exists_symbol k κ
  refine ⟨_, ⟨1, DerivedGeometry.Derivation.isDifferentialOperatorLE_one
    (mkDerivation k fun _ : κ => (1 : MvPolynomial κ k))⟩, ?_⟩
  rintro ⟨a, ha⟩
  obtain ⟨j, hj⟩ :=
    ((S a).vars.finite_toSet.preimage Sum.inr_injective.injOn).infinite_compl.nonempty
  have h : a * X j = X j * a := S.injective <| by
    rw [hS, hS', pderiv_eq_zero_of_notMem_vars hj, add_zero]
  have h1 := LinearMap.congr_fun (congrArg ρ h) 1
  change ρ a = (mkDerivation k fun _ : κ => (1 : MvPolynomial κ k)).toLinearMap at ha
  simp [hX, ha] at h1

/-- In characteristic `p` the centre is larger: it contains the `p`-th powers of the generators,
and these are no scalars. -/
theorem pow_mem_center (p : ℕ) [Fact p.Prime] [CharP k p] (i : κ) :
    X i ^ p ∈ Subalgebra.center k (WeylAlgebra k κ) ∧
      D i ^ p ∈ Subalgebra.center k (WeylAlgebra k κ) ∧
      X i ^ p ∉ (⊥ : Subalgebra k (WeylAlgebra k κ)) := by
  have hp (a : WeylAlgebra k κ) : p • a = 0 := by
    rw [← Nat.cast_smul_eq_nsmul k, CharP.cast_eq_zero, zero_smul]
  have hmem (a : WeylAlgebra k κ) (h : ∀ j, Commute a (X j)) (h' : ∀ j, Commute a (D j)) :
      a ∈ Subalgebra.center k (WeylAlgebra k κ) := by
    have hb : Algebra.adjoin k (Set.range X ∪ Set.range D) ≤ Subalgebra.centralizer k {a} :=
      Algebra.adjoin_le <| by
        rintro _ (⟨j, rfl⟩ | ⟨j, rfl⟩) _ rfl
        exacts [h j, h' j]
    exact Subalgebra.mem_center_iff.2 fun b =>
      (hb (adjoin_X_D_eq_top k κ ▸ Algebra.mem_top : b ∈ _) a rfl).symm
  refine ⟨hmem _ (fun j => Commute.pow_left (X_comm_D_comm k κ i j).1 p) fun j => ?_,
    hmem _ (fun j => ?_) fun j => Commute.pow_left (X_comm_D_comm k κ i j).2.1 p, fun h => ?_⟩
  · rcases eq_or_ne j i with rfl | h
    · exact ((D_mul_X_pow k κ j p).trans (by rw [hp, add_zero])).symm
    · exact Commute.pow_left ((X_comm_D_comm k κ j i).2.2 h).symm p
  · rcases eq_or_ne i j with rfl | h
    · exact (D_pow_mul_X k κ i p).trans (by rw [hp, add_zero])
    · exact Commute.pow_left ((X_comm_D_comm k κ i j).2.2 h) p
  · obtain ⟨c, hc⟩ := Algebra.mem_bot.1 h
    obtain ⟨S, h1, hX, -⟩ := exists_symbol k κ
    have hS (n : ℕ) : S (X i ^ n) = MvPolynomial.X (.inl i) ^ n := by
      induction n with
      | zero => simpa using h1
      | succ n ih => rw [pow_succ', hX, ih, pow_succ']
    have h2 := congrArg (fun a => (S a).totalDegree) hc
    simp only [Algebra.algebraMap_eq_smul_one, map_smul, h1, hS, smul_eq_C_mul, mul_one,
      totalDegree_C, totalDegree_X_pow] at h2
    exact (Fact.out : p.Prime).ne_zero h2.symm

end Field

end WeylAlgebra

end
