import Canon.Algebra.Lie.Bialgebra.QuasiPoisson
import Canon.Algebra.Lie.Bialgebra.QuasiPoisson.Sanity
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra


noncomputable section

open CategoryTheory Opposite TensorProduct HopfAlgebra LaurentPolynomial

namespace QT.Witnesses.Algebra.Lie.Bialgebra.QuasiPoisson

abbrev Gm : Grp (CommAlgCat.{0} ℚ)ᵒᵖ := Grp.mk (op (CommAlgCat.of ℚ ℚ[T;T⁻¹]))

abbrev O : Type := FunctionAlgebra ℚ Gm

theorem comul_T' (n : ℤ) : Coalgebra.comul (R := ℚ) (A := O) (T n) = T n ⊗ₜ T n :=
  comul_T n

theorem counit_T' (n : ℤ) : Coalgebra.counit (R := ℚ) (A := O) (T n) = 1 :=
  counit_T n

theorem antipode_T' (n : ℤ) : antipode ℚ (A := O) (T n) = T (-n) :=
  antipode_T n


theorem O_induction {motive : O → Prop} (f : O)
    (add : ∀ p q, motive p → motive q → motive (p + q))
    (smul : ∀ (c : ℚ) (n : ℤ), motive (c • T n)) : motive f := by
  refine LaurentPolynomial.induction_on' (R := ℚ) f add fun n c => ?_
  have : (LaurentPolynomial.C c * T n : ℚ[T;T⁻¹]) = c • T n := by
    rw [← LaurentPolynomial.smul_eq_C_mul]
  rw [this]; exact smul c n

theorem O_lhom_ext {M : Type*} [AddCommGroup M] [Module ℚ M] {φ ψ : O →ₗ[ℚ] M}
    (h : ∀ n : ℤ, φ (T n) = ψ (T n)) : φ = ψ := by
  refine LinearMap.ext fun f => ?_
  induction f using O_induction with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | smul c n => rw [map_smul, map_smul, h]

def leftRegular : GVariety Gm O where
  coaction := Bialgebra.comulAlgHom ℚ O
  coassoc := (Coalgebra.coassoc_symm (R := ℚ) (A := O)).symm
  counit := LinearMap.ext fun f => by
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
      Bialgebra.comulAlgHom_apply, LinearEquiv.coe_coe, LinearMap.id_apply]
    erw [Coalgebra.rTensor_counit_comul]
    simp

def derivOne : O →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (fun n : ℤ => (n : ℚ)) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

@[simp] theorem derivOne_T (n : ℤ) : derivOne (T n) = n := by
  show Finsupp.linearCombination ℚ (fun n : ℤ => (n : ℚ)) (Finsupp.single n 1) = n
  simp

theorem derivOne_mul (a b : O) : derivOne (a * b) =
    Coalgebra.counit (R := ℚ) a * derivOne b + derivOne a * Coalgebra.counit (R := ℚ) b := by
  induction a using O_induction with
  | add p q hp hq => simp only [add_mul, map_add, hp, hq]; ring
  | smul c m =>
    induction b using O_induction with
    | add p q hp hq => simp only [mul_add, map_add, hp, hq]; ring
    | smul d n =>
      rw [smul_mul_smul_comm, ← T_add (R := ℚ)]
      simp only [map_smul, derivOne_T, counit_T', smul_eq_mul]
      push_cast; ring

def x : TangentLieAlgebra ℚ Gm := ⟨WithConv.toConv derivOne, derivOne_mul⟩

@[simp] theorem toDual_x (f : O) : TangentLieAlgebra.toDual ℚ Gm x f = derivOne f := rfl

theorem tangent_T (X : TangentLieAlgebra ℚ Gm) (n : ℤ) :
    TangentLieAlgebra.toDual ℚ Gm X (T n) = n * TangentLieAlgebra.toDual ℚ Gm X (T 1) := by
  have hD : ∀ a b : O, TangentLieAlgebra.toDual ℚ Gm X (a * b) =
      Coalgebra.counit (R := ℚ) a * TangentLieAlgebra.toDual ℚ Gm X b +
        TangentLieAlgebra.toDual ℚ Gm X a * Coalgebra.counit (R := ℚ) b := X.2
  induction n using Int.induction_on with
  | zero => have := hD 1 1; simp only [mul_one, Bialgebra.counit_one, one_mul] at this
            simp [T_zero]; linarith
  | succ k ih =>
    rw [T_add, hD, counit_T', counit_T', ih]; push_cast; ring
  | pred k ih =>
    have h := hD (T (-(k : ℤ) - 1)) (T 1)
    rw [← T_add, counit_T', counit_T', show -(k : ℤ) - 1 + 1 = -k by ring, ih] at h
    push_cast at h ⊢; linarith

theorem tangent_eq (X : TangentLieAlgebra ℚ Gm) :
    X = TangentLieAlgebra.toDual ℚ Gm X (T 1) • x := by
  have hinj : Function.Injective (TangentLieAlgebra.toDual ℚ Gm) := by
    intro a b h
    exact Subtype.ext (congrArg WithConv.toConv h)
  apply hinj
  rw [map_smul]
  refine O_lhom_ext fun n => ?_
  rw [LinearMap.smul_apply, toDual_x, derivOne_T, tangent_T, smul_eq_mul, mul_comm]


def rGm : TangentLieAlgebra ℚ Gm ⊗[ℚ] TangentLieAlgebra ℚ Gm := (-(1 / 2) : ℚ) • (x ⊗ₜ x)

def uGm : O ⊗[ℚ] O := T 1 ⊗ₜ T 1 - 1

theorem counit_uGm : Coalgebra.counit (R := ℚ) uGm = 0 := by
  simp only [uGm, map_sub, TensorProduct.counit_tmul, counit_T',
    Algebra.TensorProduct.one_def, smul_eq_mul, mul_one]
  erw [Bialgebra.counit_one]; simp

theorem counit_mul_uGm (g : O ⊗[ℚ] O) : Coalgebra.counit (R := ℚ) (g * uGm) = 0 := by
  exact (Bialgebra.counit_mul (R := ℚ) g uGm).trans
    ((congrArg _ counit_uGm).trans (mul_zero _))

theorem comul_uGm : Coalgebra.comul (R := ℚ) uGm =
    (T 1 ⊗ₜ[ℚ] T 1 : O ⊗[ℚ] O) ⊗ₜ[ℚ] (T 1 ⊗ₜ[ℚ] T 1 : O ⊗[ℚ] O) - 1 := by
  rw [uGm, map_sub, TensorProduct.comul_tmul]
  erw [comul_T']
  rw [show Coalgebra.comul (R := ℚ) (1 : O ⊗[ℚ] O) = 1 from
    Bialgebra.comul_one (R := ℚ) (A := O ⊗[ℚ] O)]
  rfl

abbrev pairF (X Y : TangentLieAlgebra ℚ Gm) : O ⊗[ℚ] O →ₗ[ℚ] ℚ :=
  TensorProduct.lift ((LinearMap.mul ℚ ℚ).compl₁₂ (TangentLieAlgebra.toDual ℚ Gm X)
      Coalgebra.counit + (LinearMap.mul ℚ ℚ).compl₁₂ Coalgebra.counit
        (TangentLieAlgebra.toDual ℚ Gm Y))

theorem toDual_mul (X : TangentLieAlgebra ℚ Gm) (a b : O) :
    TangentLieAlgebra.toDual ℚ Gm X (a * b) =
      Coalgebra.counit (R := ℚ) a * TangentLieAlgebra.toDual ℚ Gm X b +
        TangentLieAlgebra.toDual ℚ Gm X a * Coalgebra.counit (R := ℚ) b := X.2 a b

theorem pairF_mul_uGm (X Y : TangentLieAlgebra ℚ Gm) (g : O ⊗[ℚ] O) :
    pairF X Y (g * uGm) = Coalgebra.counit (R := ℚ) g *
      (TangentLieAlgebra.toDual ℚ Gm X (T 1) + TangentLieAlgebra.toDual ℚ Gm Y (T 1)) := by
  induction g using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => rw [add_mul, map_add, map_add, hp, hq, add_mul]
  | tmul a b =>
    simp only [uGm, mul_sub, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      Algebra.TensorProduct.one_def, map_sub, pairF, TensorProduct.lift.tmul,
      LinearMap.add_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
      TensorProduct.counit_tmul, smul_eq_mul]
    rw [toDual_mul, toDual_mul, Bialgebra.counit_mul, Bialgebra.counit_mul, counit_T']
    ring

def evT : Module.Dual ℚ (TangentLieAlgebra ℚ Gm) :=
  LinearMap.applyₗ (T 1 : O) ∘ₗ TangentLieAlgebra.toDual ℚ Gm

theorem evT_apply (X : TangentLieAlgebra ℚ Gm) :
    evT X = TangentLieAlgebra.toDual ℚ Gm X (T 1) := rfl

theorem rplus (ξ : Module.Dual ℚ (TangentLieAlgebra ℚ Gm)) :
    TensorProduct.lid ℚ _ (ξ.rTensor _ rGm) = (-(1 / 2) * ξ x) • x := by
  simp [rGm, mul_smul]

theorem rminus (ξ : Module.Dual ℚ (TangentLieAlgebra ℚ Gm)) :
    TensorProduct.rid ℚ _ (ξ.lTensor _ rGm) = (-(1 / 2) * ξ x) • x := by
  simp [rGm, mul_smul]

/-- A closed subgroup of `G × G` with Lie algebra `{(r₊ξ, r₋ξ)}`. This is only the subgroup part of
`HopfAlgebra.DualPoissonLieGroup`, which now also asks for conditions on `r` and for a Poisson
structure with a given linear part. -/
structure DualSubgroup {R : Type} [CommRing R] (G : Grp (CommAlgCat.{0} R)ᵒᵖ)
    (r : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G) where
  ideal : Ideal (FunctionAlgebra R G ⊗[R] FunctionAlgebra R G)
  counit_eq_zero : ∀ f ∈ ideal, Coalgebra.counit (R := R) f = 0
  comul_mem : ∀ f ∈ ideal, TensorProduct.map (Ideal.Quotient.mkₐ R ideal).toLinearMap
    (Ideal.Quotient.mkₐ R ideal).toLinearMap (Coalgebra.comul (R := R) f) = 0
  antipode_mem : ∀ f ∈ ideal, antipode R f ∈ ideal
  lie_iff : ∀ X Y : TangentLieAlgebra R G, (∀ f ∈ ideal, TensorProduct.lift
      ((LinearMap.mul R R).compl₁₂ (TangentLieAlgebra.toDual R G X) Coalgebra.counit +
        (LinearMap.mul R R).compl₁₂ Coalgebra.counit (TangentLieAlgebra.toDual R G Y)) f = 0) ↔
    ∃ ξ : Module.Dual R (TangentLieAlgebra R G),
      X = TensorProduct.lid R _ (ξ.rTensor _ r) ∧ Y = -TensorProduct.rid R _ (ξ.lTensor _ r)

/-- The subgroup `{(p, p⁻¹)}` of `𝔾_m × 𝔾_m` that underlies the dual group of `(𝔾_m, rGm)`. This does
not witness the full `HopfAlgebra.DualPoissonLieGroup`: the Poisson structure is not given here. -/
def dualGm : DualSubgroup Gm rGm where
  ideal := Ideal.span {uGm}
  counit_eq_zero f hf := by
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.mp hf
    exact counit_mul_uGm g
  comul_mem f hf := by
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.mp hf
    set q := Ideal.Quotient.mkₐ ℚ (Ideal.span {uGm})
    have hq : q (T 1 ⊗ₜ T 1) = 1 := by
      rw [← sub_eq_zero, ← map_one q, ← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    have hmap : TensorProduct.map q.toLinearMap q.toLinearMap =
        (Algebra.TensorProduct.map q q).toLinearMap := rfl
    rw [hmap, AlgHom.toLinearMap_apply]
    rw [show Coalgebra.comul (R := ℚ) (g * uGm) =
      Coalgebra.comul g * Coalgebra.comul uGm from
        Bialgebra.comul_mul (R := ℚ) g uGm]
    rw [map_mul]
    convert mul_zero _
    erw [comul_uGm]
    rw [map_sub, map_one, Algebra.TensorProduct.map_tmul, hq]
    exact sub_eq_zero.mpr rfl
  antipode_mem f hf := by
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.mp hf
    erw [antipode_mul_distrib]
    refine Ideal.mul_mem_left _ _ ?_
    have : antipode ℚ uGm = -(T (-1) ⊗ₜ T (-1)) * uGm := by
      have h1 : antipode ℚ (T 1 ⊗ₜ[ℚ] T 1 : O ⊗[ℚ] O) = T (-1) ⊗ₜ T (-1) := by
        rw [TensorProduct.antipode_def, TensorProduct.AlgebraTensorModule.map_tmul, antipode_T']
      have h2 : antipode ℚ (1 : O ⊗[ℚ] O) = 1 := by erw [antipode_one]
      have h3 : (T (-1) ⊗ₜ[ℚ] T (-1) : O ⊗[ℚ] O) * (T 1 ⊗ₜ T 1) = 1 := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, ← T_add, show (-1 : ℤ) + 1 = 0 by norm_num,
          T_zero, ← Algebra.TensorProduct.one_def]
      rw [uGm, map_sub, h1, h2]
      linear_combination h3
    rw [this]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  lie_iff X Y := by
    have key : (∀ f ∈ Ideal.span {uGm}, pairF X Y f = 0) ↔
        TangentLieAlgebra.toDual ℚ Gm X (T 1) + TangentLieAlgebra.toDual ℚ Gm Y (T 1) = 0 := by
      constructor
      · intro h
        have := h (1 * uGm) (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
        erw [pairF_mul_uGm] at this
        rwa [show Coalgebra.counit (R := ℚ) (1 : O ⊗[ℚ] O) = 1 from
            Bialgebra.counit_one (R := ℚ) (A := O ⊗[ℚ] O), one_mul] at this
      · intro h f hf
        obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.mp hf
        rw [pairF_mul_uGm, h, mul_zero]
    refine key.trans
      ⟨fun h => ⟨(-2 * TangentLieAlgebra.toDual ℚ Gm X (T 1)) • evT, ?_, ?_⟩, ?_⟩
    · rw [rplus, LinearMap.smul_apply, evT_apply, toDual_x, derivOne_T]
      conv_lhs => rw [tangent_eq X]
      congr 1; push_cast; ring
    · rw [rminus, LinearMap.smul_apply, evT_apply, toDual_x, derivOne_T]
      conv_lhs => rw [tangent_eq Y]
      rw [← neg_smul]; congr 1; simp only [smul_eq_mul] at *; push_cast; linarith
    · rintro ⟨ξ, rfl, rfl⟩
      rw [rplus, rminus]
      simp



abbrev A2 : Type := AddMonoidAlgebra ℚ (ℤ × ℤ)

def omega (α β : ℤ × ℤ) : ℚ := ((α.1 * β.2 - α.2 * β.1 : ℤ) : ℚ)

theorem omega_add_right (α β γ : ℤ × ℤ) : omega α (β + γ) = omega α β + omega α γ := by
  simp only [omega, Prod.fst_add, Prod.snd_add]; push_cast; ring

theorem omega_add_left (α β γ : ℤ × ℤ) : omega (α + β) γ = omega α γ + omega β γ := by
  simp only [omega, Prod.fst_add, Prod.snd_add]; push_cast; ring

theorem omega_swap (α β : ℤ × ℤ) : omega β α = -omega α β := by
  simp only [omega]; push_cast; ring

def A2lift {M : Type*} [AddCommGroup M] [Module ℚ M] (v : ℤ × ℤ → M) : A2 →ₗ[ℚ] M :=
  Finsupp.linearCombination ℚ v ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

theorem A2lift_single {M : Type*} [AddCommGroup M] [Module ℚ M] (v : ℤ × ℤ → M) (α : ℤ × ℤ)
    (a : ℚ) : A2lift v (AddMonoidAlgebra.single α a) = a • v α := by
  show Finsupp.linearCombination ℚ v (Finsupp.single α a) = _
  simp

def logBracket : A2 →ₗ[ℚ] A2 →ₗ[ℚ] A2 :=
  A2lift fun α => A2lift fun β => AddMonoidAlgebra.single (α + β) (omega α β)

theorem logBracket_single (α β : ℤ × ℤ) (a b : ℚ) :
    logBracket (AddMonoidAlgebra.single α a) (AddMonoidAlgebra.single β b) =
      AddMonoidAlgebra.single (α + β) (omega α β * a * b) := by
  simp only [logBracket, A2lift_single, LinearMap.smul_apply, AddMonoidAlgebra.smul_single']
  congr 1; ring

theorem logBracket_skew (f g : A2) : logBracket f g = -logBracket g f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq, neg_add]
  | single α a =>
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq, neg_add]
    | single β b =>
      rw [logBracket_single, logBracket_single, ← AddMonoidAlgebra.single_neg, add_comm β,
        omega_swap]
      congr 1; ring

theorem logBracket_self (f : A2) : logBracket f f = 0 := by
  have h := logBracket_skew f f
  have h2 : (2 : ℚ) • logBracket f f = 0 := by
    rw [two_smul]; nth_rewrite 1 [h]; exact neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

theorem logBracket_leibniz (f g h : A2) :
    logBracket f (g * h) = logBracket f g * h + g * logBracket f h := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq, add_mul, mul_add]; abel
  | single α a =>
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq => simp only [map_add, add_mul, hp, hq]; abel
    | single β b =>
      induction h using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add p q hp hq => simp only [map_add, mul_add, hp, hq]; abel
      | single γ c =>
        simp only [AddMonoidAlgebra.single_mul_single, logBracket_single]
        rw [show α + (β + γ) = α + β + γ by abel, show β + (α + γ) = α + β + γ by abel,
          ← AddMonoidAlgebra.single_add, omega_add_right]
        congr 1; ring

theorem logBracket_jacobi (f g h : A2) : logBracket f (logBracket g h) =
    logBracket (logBracket f g) h + logBracket g (logBracket f h) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]; abel
  | single α a =>
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]; abel
    | single β b =>
      induction h using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add p q hp hq => simp only [map_add, hp, hq]; abel
      | single γ c =>
        simp only [logBracket_single]
        rw [show α + (β + γ) = α + β + γ by abel, show β + (α + γ) = α + β + γ by abel,
          ← AddMonoidAlgebra.single_add, omega_add_right, omega_add_right,
          omega_add_left]
        congr 1
        have := omega_swap α β
        linear_combination (-(a * b * c * omega α γ)) * this


theorem A2_lhom_ext {M : Type*} [AddCommGroup M] [Module ℚ M] {φ ψ : A2 →ₗ[ℚ] M}
    (h : ∀ α, φ (AddMonoidAlgebra.single α 1) = ψ (AddMonoidAlgebra.single α 1)) : φ = ψ := by
  refine LinearMap.ext fun f => ?_
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | single α a =>
    rw [show AddMonoidAlgebra.single α a = a • AddMonoidAlgebra.single α (1 : ℚ) by
      rw [AddMonoidAlgebra.smul_single', mul_one], map_smul, map_smul, h]

def scaleHom : Multiplicative (ℤ × ℤ) →* O ⊗[ℚ] A2 where
  toFun m := T m.toAdd.1 ⊗ₜ AddMonoidAlgebra.single m.toAdd 1
  map_one' := by
    simp only [toAdd_one, Prod.fst_zero, T_zero]
    rfl
  map_mul' m n := by
    simp only [toAdd_mul, Prod.fst_add, T_add, Algebra.TensorProduct.tmul_mul_tmul,
      AddMonoidAlgebra.single_mul_single, mul_one]

def scaleCoaction : A2 →ₐ[ℚ] O ⊗[ℚ] A2 := AddMonoidAlgebra.lift ℚ (O ⊗[ℚ] A2) (ℤ × ℤ) scaleHom

theorem scaleCoaction_single (α : ℤ × ℤ) (a : ℚ) :
    scaleCoaction (AddMonoidAlgebra.single α a) = T α.1 ⊗ₜ AddMonoidAlgebra.single α a := by
  rw [scaleCoaction, AddMonoidAlgebra.lift_single]
  show a • (T α.1 ⊗ₜ AddMonoidAlgebra.single α 1) = _
  rw [← TensorProduct.tmul_smul, AddMonoidAlgebra.smul_single', mul_one]

def scaleVariety : GVariety Gm A2 where
  coaction := scaleCoaction
  coassoc := A2_lhom_ext fun α => by
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
      scaleCoaction_single, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearEquiv.coe_coe]
    erw [comul_T']
    rfl
  counit := A2_lhom_ext fun α => by
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
      scaleCoaction_single, LinearMap.rTensor_tmul, LinearEquiv.coe_coe, LinearMap.id_apply]
    erw [counit_T']
    simp

theorem scaleCoaction_logBracket (f g : A2) : scaleCoaction (logBracket f g) =
    TensorProduct.map (LinearMap.mul' ℚ O) (TensorProduct.lift logBracket)
      (tensorTensorTensorComm ℚ _ _ _ _ (scaleCoaction f ⊗ₜ scaleCoaction g)) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq =>
    simp only [map_add, LinearMap.add_apply, TensorProduct.add_tmul, hp, hq]
  | single α a =>
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq => simp only [map_add, TensorProduct.tmul_add, hp, hq]
    | single β b =>
      simp only [logBracket_single, scaleCoaction_single, tensorTensorTensorComm_tmul,
        TensorProduct.map_tmul, LinearMap.mul'_apply, TensorProduct.lift.tmul, Prod.fst_add,
        T_add]

def zeroPoissonGm : PoissonGroup ℚ Gm where
  bracket := 0
  bracket_self _ := rfl
  jacobi _ _ _ := by simp
  leibniz _ _ _ := by simp
  comul_bracket _ _ := by
    have h0 : TensorProduct.lift (0 : O →ₗ[ℚ] O →ₗ[ℚ] O) = 0 :=
      TensorProduct.ext' fun _ _ => by simp
    simp [PoissonAlgebra.tensorBracket, h0, TensorProduct.map_zero_left,
      TensorProduct.map_zero_right]

def logPoisson : PoissonGVariety Gm A2 zeroPoissonGm where
  toGVariety := scaleVariety
  bracket := logBracket
  bracket_self := logBracket_self
  jacobi := logBracket_jacobi
  leibniz := logBracket_leibniz
  poissonAction f g := by
    have h0 : TensorProduct.lift zeroPoissonGm.bracket = 0 :=
      TensorProduct.ext' fun _ _ => by simp [zeroPoissonGm]
    rw [h0, TensorProduct.map_zero_left, add_zero]
    exact scaleCoaction_logBracket f g

theorem logBracket_cyclic (f g h : A2) :
    logBracket f (logBracket g h) + logBracket g (logBracket h f) +
      logBracket h (logBracket f g) = 0 := by
  rw [logBracket_jacobi f g h, logBracket_skew (logBracket f g) h, logBracket_skew f h,
    map_neg]
  abel

def logQuasiPoisson :
    QuasiPoissonGVariety Gm A2 (LieAlgebra.cartanTrivector ℚ (x ⊗ₜ x)) where
  toGVariety := scaleVariety
  bracket := logBracket
  bracket_self := logBracket_self
  leibniz := logBracket_leibniz
  invariant := scaleCoaction_logBracket
  jacobi f g h := by
    rw [cartanTrivector_tmul, logBracket_cyclic]
    simp [trivectorBracket]


def momentHom : Multiplicative ℤ →* A2 where
  toFun n := AddMonoidAlgebra.single ((0 : ℤ), n.toAdd) 1
  map_one' := rfl
  map_mul' m n := by
    rw [AddMonoidAlgebra.single_mul_single, mul_one, Prod.mk_add_mk, add_zero, toAdd_mul]

def momentGm : O →ₐ[ℚ] A2 := AddMonoidAlgebra.lift ℚ A2 ℤ momentHom

theorem momentGm_T (n : ℤ) : momentGm (T n) = AddMonoidAlgebra.single ((0 : ℤ), n) 1 := by
  show AddMonoidAlgebra.lift ℚ A2 ℤ momentHom (AddMonoidAlgebra.single n 1) = _
  rw [AddMonoidAlgebra.lift_single, one_smul]
  rfl

theorem conjCoaction_Gm (n : ℤ) : conjCoaction (R := ℚ) (H := O) (T n) = 1 ⊗ₜ T n :=
  conjCoaction_T n

theorem action_x_single (β : ℤ × ℤ) (b : ℚ) :
    coactionField scaleCoaction.toLinearMap (TangentLieAlgebra.toDual ℚ Gm x)
      (AddMonoidAlgebra.single β b) = AddMonoidAlgebra.single β ((β.1 : ℚ) * b) := by
  simp only [coactionField, LinearMap.mk₂_apply, AlgHom.toLinearMap_apply, scaleCoaction_single,
    LinearMap.rTensor_tmul, toDual_x, derivOne_T, TensorProduct.lid_tmul,
    AddMonoidAlgebra.smul_single']

theorem rightField_x_T (n : ℤ) : rightInvariantField Gm x (T n) = (n : ℚ) • T n := by
  simp only [rightInvariantField, LinearMap.coe_comp, Function.comp_apply, coactionField,
    LinearMap.mk₂_apply]
  erw [comul_T']
  simp

theorem leftField_x_T (n : ℤ) : leftInvariantField Gm x (T n) = (n : ℚ) • T n := by
  simp only [leftInvariantField, LinearMap.coe_comp, Function.comp_apply, coactionField,
    LinearMap.mk₂_apply, LinearEquiv.coe_coe]
  erw [comul_T']
  simp

def logHamiltonian : HamiltonianGPoissonVariety A2 zeroPoissonGm rGm where
  toPoissonGVariety := logPoisson
  moment := momentGm
  isMomentMap := by
    refine ⟨O_lhom_ext fun n => ?_, fun h f => ?_⟩
    · simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply]
      erw [conjCoaction_Gm]
      rw [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, momentGm_T]
      show scaleCoaction _ = _
      rw [scaleCoaction_single, T_zero]
    · show logBracket (momentGm h) f = _
      rw [rGm, map_smul, TensorProduct.lift.tmul]
      simp only [LinearMap.add_apply, LinearMap.compl₁₂_apply, LinearMap.coe_comp,
        Function.comp_apply, LinearMap.flip_apply, LinearMap.mul_apply', AlgHom.toLinearMap_apply]
      show logBracket (momentGm h) f = (-(1 / 2) : ℚ) • (coactionField scaleCoaction.toLinearMap
          (TangentLieAlgebra.toDual ℚ Gm x) f * momentGm (rightInvariantField Gm x h) +
        momentGm (leftInvariantField Gm x h) *
          coactionField scaleCoaction.toLinearMap (TangentLieAlgebra.toDual ℚ Gm x) f)
      induction h using O_induction with
      | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq, mul_add, add_mul]; module
      | smul c n =>
        induction f using AddMonoidAlgebra.induction_linear with
        | zero => simp
        | add p q hp hq => simp only [map_add, hp, hq, mul_add, add_mul]; module
        | single β b =>
          simp only [map_smul, rightField_x_T, leftField_x_T, momentGm_T,
            action_x_single, AddMonoidAlgebra.smul_single', AddMonoidAlgebra.single_mul_single,
            logBracket_single, smul_add]
          rw [add_comm ((0 : ℤ), n) β, ← AddMonoidAlgebra.single_add]
          congr 1
          simp only [omega]; push_cast; ring

end QT.Witnesses.Algebra.Lie.Bialgebra.QuasiPoisson
