import Canon.Other.Proofs.Lemmas.QuantumGroup.IdempotentedEnveloping.SerreCommutator
import Canon.Other.Proofs.QuantumGroup.IdempotentedEnveloping
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Sorted words are as free as `U⁺ ⊗ U⁺` in `U 1_λ`

On `U⁻ ⊗ U⁺`, with both halves presented by the Serre relations, an `F` multiplies the first factor,
a coroot acts by the weight and an `E` is pushed to the right by the commutation rule. These
operators satisfy the relations of the idempotented enveloping algebra, so a sorted word
`F_u E_v 1_λ` goes to `e_u ⊗ e_v`.

## Main definitions

* `Canon.PositiveEnvelopingAlgebra.weightDerivation`: the derivation `e l ↦ a k l • e l`.

## Main statements

* `Canon.GeneralizedRootDatum.exists_sortedRetraction`: the linear map on `U 1_λ`.
-/

noncomputable section

open TrivSqZeroExt
open scoped TensorProduct

namespace Canon

variable {I : Type*} {C : GeneralizedCartanMatrix I}

namespace GeneralizedCartanMatrix

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

variable (C) in
/-- A map that intertwines the letters intertwines their Serre elements. -/
lemma serre_intertwine (j₀ : V →ₗ[ℚ] W) {f : I → Module.End ℚ W} {g : I → Module.End ℚ V}
    (h : ∀ l c, f l (j₀ c) = j₀ (g l c)) (i j : I) (c : V) :
    C.serre f i j (j₀ c) = j₀ (C.serre g i j c) := by
  have hp : ∀ (n : ℕ) c, (f i ^ n) (j₀ c) = j₀ ((g i ^ n) c) := fun n => by
    induction n with
    | zero => simp
    | succ n ih => intro c; simp [pow_succ', h, ih]
  simp only [serre, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply, map_sum,
    map_zsmul, hp, h]

end GeneralizedCartanMatrix

namespace PositiveEnvelopingAlgebra

/-- Two families of scalars deform the generators into a derivation. -/
lemma serre_scaled (c : I → ℚ) {i j : I} (h : i ≠ j) :
    C.serre (fun l => inl (e (C := C) l) + inr (c l • e l) :
      I → TrivSqZeroExt (PositiveEnvelopingAlgebra C) (PositiveEnvelopingAlgebra C)) i j = 0 := by
  let A := PositiveEnvelopingAlgebra C
  let u : I → TrivSqZeroExt A A := fun l => inl 1 + inr (c l • 1)
  have hu : ∀ l (z : TrivSqZeroExt A A), Commute (u l) z := fun l z => by
    refine TrivSqZeroExt.ext ?_ ?_ <;> simp [u, add_comm]
  have hpow : ∀ l (n : ℕ), (inl (e (C := C) l) + inr (c l • e l) : TrivSqZeroExt A A) ^ n =
      u l ^ n * (inl (e l) : TrivSqZeroExt A A) ^ n := by
    intro l n
    rw [← (hu l _).mul_pow]
    congr 1
    refine TrivSqZeroExt.ext ?_ ?_ <;> simp [u]
  have key : C.serre (fun l => inl (e (C := C) l) + inr (c l • e l) : I → TrivSqZeroExt A A) i j =
      u i ^ (1 - C.a i j).toNat * u j * inl (C.serre (e (C := C)) i j) := by
    simp only [GeneralizedCartanMatrix.serre]
    rw [show (inl (∑ s ∈ Finset.range ((1 - C.a i j).toNat + 1),
        ((-1 : ℤ) ^ s * ((1 - C.a i j).toNat.choose s : ℤ)) •
          (e (C := C) i ^ ((1 - C.a i j).toNat - s) * e j * e i ^ s)) : TrivSqZeroExt A A) =
      ∑ s ∈ Finset.range ((1 - C.a i j).toNat + 1),
        ((-1 : ℤ) ^ s * ((1 - C.a i j).toNat.choose s : ℤ)) •
          (inl (e i) ^ ((1 - C.a i j).toNat - s) * inl (e j) * inl (e i) ^ s) from by
        rw [← inlHom_apply, map_sum]
        simp only [map_zsmul, map_mul, map_pow, inlHom_apply], Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.mem_range] at hs
    have e1 := pow_one (inl (e (C := C) j) + inr (c j • e j) : TrivSqZeroExt A A)
    rw [← e1, hpow, hpow, hpow, pow_one, pow_one, mul_smul_comm]
    congr 1
    obtain ⟨r, hr⟩ : ∃ r, (1 - C.a i j).toNat = r + s := ⟨_, (Nat.sub_add_cancel (by omega)).symm⟩
    rw [hr, Nat.add_sub_cancel, pow_add]
    have h1 := ((hu j (inl (e (C := C) i) ^ r)))
    have h2 := ((hu i (inl (e (C := C) i) ^ r * inl (e j))).pow_left s)
    have h3 := ((hu i (u j)).pow_left s)
    calc u i ^ r * inl (e i) ^ r * (u j * inl (e j)) * (u i ^ s * inl (e i) ^ s)
        = u i ^ r * (u j * (inl (e i) ^ r * inl (e j))) * (u i ^ s * inl (e i) ^ s) := by
          rw [← mul_assoc (u j), h1.eq]; simp only [mul_assoc]
      _ = u i ^ r * u j * (u i ^ s * (inl (e i) ^ r * inl (e j))) * inl (e i) ^ s := by
          rw [h2.eq]; simp only [mul_assoc]
      _ = _ := by
          rw [← mul_assoc (u i ^ r * u j), mul_assoc (u i ^ r), ← h3.eq]; simp only [mul_assoc]
  rw [key, serre_e h, inl_zero, mul_zero]

variable (C) in
/-- The deformation of the generators by the coroot `k`. -/
def weightDeformation (k : I) : PositiveEnvelopingAlgebra C →ₐ[ℚ]
    TrivSqZeroExt (PositiveEnvelopingAlgebra C) (PositiveEnvelopingAlgebra C) :=
  lift (fun l => inl (e l) + inr ((C.a k l : ℚ) • e l)) fun _ _ h => serre_scaled _ h

variable (C) in
/-- The derivation `e l ↦ a k l • e l`: the coroot `k` on the positive part. -/
def weightDerivation (k : I) :
    PositiveEnvelopingAlgebra C →ₗ[ℚ] PositiveEnvelopingAlgebra C where
  toFun x := (weightDeformation C k x).snd
  map_add' x y := by rw [map_add, snd_add]
  map_smul' c x := by rw [map_smul, snd_smul]; rfl

lemma fst_weightDeformation (k : I) (x : PositiveEnvelopingAlgebra C) :
    (weightDeformation C k x).fst = x :=
  AlgHom.congr_fun (φ₁ := (fstHom ℚ _ _).comp (weightDeformation C k))
    (φ₂ := AlgHom.id ℚ _) (algHom_ext fun i => by simp [weightDeformation]) x

@[simp] lemma weightDerivation_e (k l : I) :
    weightDerivation C k (e l) = (C.a k l : ℚ) • e l := by
  simp [weightDerivation, weightDeformation]

@[simp] lemma weightDerivation_one (k : I) :
    weightDerivation C k (1 : PositiveEnvelopingAlgebra C) = 0 := by
  simp [weightDerivation]

lemma weightDerivation_mul (k : I) (x y : PositiveEnvelopingAlgebra C) :
    weightDerivation C k (x * y) = x * weightDerivation C k y + weightDerivation C k x * y := by
  show (weightDeformation C k (x * y)).snd = _
  rw [map_mul, snd_mul, fst_weightDeformation, fst_weightDeformation]
  rfl

lemma weightDerivation_comm (k l : I) (x : PositiveEnvelopingAlgebra C) :
    weightDerivation C k (weightDerivation C l x) =
      weightDerivation C l (weightDerivation C k x) := by
  obtain ⟨x, rfl⟩ := mk_surjective x
  induction x using FreeAlgebra.induction with
  | grade0 r => simp [Algebra.algebraMap_eq_smul_one]
  | grade1 i =>
    show weightDerivation C k (weightDerivation C l (e i)) =
      weightDerivation C l (weightDerivation C k (e i))
    simp [smul_smul, mul_comm]
  | mul a b ha hb =>
    simp only [map_mul, weightDerivation_mul, map_add, ha, hb]
    abel
  | add a b ha hb => simp only [map_add, ha, hb]

variable (C) in
/-- An element acting on the first factor of `U⁻ ⊗ U⁺`. -/
def lowerOp : PositiveEnvelopingAlgebra C →ₐ[ℚ]
    Module.End ℚ (PositiveEnvelopingAlgebra C ⊗[ℚ] PositiveEnvelopingAlgebra C) :=
  (Module.End.rTensorAlgHom ℚ (PositiveEnvelopingAlgebra C) (PositiveEnvelopingAlgebra C)).comp
    (Algebra.lmul ℚ (PositiveEnvelopingAlgebra C))

@[simp] lemma lowerOp_tmul (x b c : PositiveEnvelopingAlgebra C) :
    lowerOp C x (b ⊗ₜ c) = (x * b) ⊗ₜ[ℚ] c := rfl

variable (C) in
/-- The coroot `k` on `U⁻ ⊗ U⁺ 1_λ`, with `l k` its value at `λ`. -/
def corootOp (l : I → ℚ) (k : I) :
    Module.End ℚ (PositiveEnvelopingAlgebra C ⊗[ℚ] PositiveEnvelopingAlgebra C) :=
  (weightDerivation C k).lTensor _ - (weightDerivation C k).rTensor _ + l k • 1

variable (l : I → ℚ)

@[simp] lemma corootOp_tmul (k : I) (b c : PositiveEnvelopingAlgebra C) :
    corootOp C l k (b ⊗ₜ c) = b ⊗ₜ[ℚ] weightDerivation C k c -
      weightDerivation C k b ⊗ₜ c + l k • b ⊗ₜ c := by
  simp [corootOp]

lemma corootOp_lowerOp (k j : I) :
    corootOp C l k * lowerOp C (e j) =
      lowerOp C (e j) * corootOp C l k - (C.a k j : ℚ) • lowerOp C (e j) :=
  TensorProduct.ext' fun b c => by
    simp [weightDerivation_mul, TensorProduct.add_tmul, TensorProduct.smul_tmul',
      map_sub, map_add]
    abel

lemma corootOp_comm (k i : I) (v : PositiveEnvelopingAlgebra C ⊗[ℚ] PositiveEnvelopingAlgebra C) :
    corootOp C l k (corootOp C l i v) = corootOp C l i (corootOp C l k v) := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | tmul b c =>
    simp only [corootOp_tmul, map_add, map_sub, map_smul, weightDerivation_comm k i]
    module

open scoped Classical in
lemma serre_deformed_lowerOp (i : I) {a b : I} (hab : a ≠ b) :
    C.serre (fun j => inl (lowerOp C (e j)) + inr (if j = i then corootOp C l i else 0) :
      I → TrivSqZeroExt
        (Module.End ℚ (PositiveEnvelopingAlgebra C ⊗[ℚ] PositiveEnvelopingAlgebra C))
        (Module.End ℚ (PositiveEnvelopingAlgebra C ⊗[ℚ] PositiveEnvelopingAlgebra C))) a b = 0 := by
  let M := Module.End ℚ (PositiveEnvelopingAlgebra C ⊗[ℚ] PositiveEnvelopingAlgebra C)
  refine TrivSqZeroExt.ext ?_ ((C.snd_serre_deformation (x := fun j => lowerOp C (e j))
    (h := corootOp C l) (corootOp_lowerOp l) i hab).trans snd_zero.symm)
  have h := C.map_serre (fstHom ℚ M M).toRingHom
    (fun j => inl (lowerOp C (e j)) + inr (if j = i then corootOp C l i else 0)) a b
  have h' := C.map_serre (lowerOp C).toRingHom (e (C := C)) a b
  rw [serre_e hab, map_zero] at h'
  rw [fst_zero]
  refine h.trans (Eq.trans ?_ h'.symm)
  exact congrArg (fun f => C.serre f a b) (funext fun j => by simp)

open scoped Classical in
/-- Lowering, deformed by the coroot in the colour `i`. -/
def raisingDeformation (i : I) : PositiveEnvelopingAlgebra C →ₐ[ℚ]
    TrivSqZeroExt (Module.End ℚ (PositiveEnvelopingAlgebra C ⊗[ℚ] PositiveEnvelopingAlgebra C))
      (Module.End ℚ (PositiveEnvelopingAlgebra C ⊗[ℚ] PositiveEnvelopingAlgebra C)) :=
  lift (fun j => inl (lowerOp C (e j)) + inr (if j = i then corootOp C l i else 0))
    fun _ _ hab => serre_deformed_lowerOp l i hab

lemma fst_raisingDeformation (i : I) (x : PositiveEnvelopingAlgebra C) :
    (raisingDeformation l i x).fst = lowerOp C x :=
  AlgHom.congr_fun (φ₁ := (fstHom ℚ _ _).comp (raisingDeformation l i)) (φ₂ := lowerOp C)
    (algHom_ext fun j => by simp [raisingDeformation]) x

/-- The generator `e i` on `U⁻ ⊗ U⁺ 1_λ`. -/
def raisingOp (i : I) :
    Module.End ℚ (PositiveEnvelopingAlgebra C ⊗[ℚ] PositiveEnvelopingAlgebra C) :=
  TensorProduct.lift <| LinearMap.mk₂ ℚ
    (fun b c => b ⊗ₜ[ℚ] (e i * c) + (raisingDeformation l i b).snd (1 ⊗ₜ c))
    (fun a b c => by simp [TensorProduct.add_tmul]; abel)
    (fun r a c => by simp [TensorProduct.smul_tmul'])
    (fun a b c => by simp [TensorProduct.tmul_add, mul_add]; abel)
    (fun r a c => by simp [TensorProduct.tmul_smul])

lemma raisingOp_tmul (i : I) (b c : PositiveEnvelopingAlgebra C) :
    raisingOp l i (b ⊗ₜ c) = b ⊗ₜ[ℚ] (e i * c) + (raisingDeformation l i b).snd (1 ⊗ₜ c) :=
  rfl

@[simp] lemma raisingOp_one_tmul (i : I) (c : PositiveEnvelopingAlgebra C) :
    raisingOp l i (1 ⊗ₜ c) = (1 : PositiveEnvelopingAlgebra C) ⊗ₜ[ℚ] (e i * c) := by
  simp [raisingOp_tmul]

open scoped Classical in
lemma raisingOp_lowerOp (i j : I) :
    raisingOp l i * lowerOp C (e j) =
      lowerOp C (e j) * raisingOp l i + if j = i then corootOp C l i else 0 := by
  refine TensorProduct.ext' fun b c => ?_
  have h : (raisingDeformation l i (e j * b)).snd = lowerOp C (e j) * (raisingDeformation l i b).snd
      + (if j = i then corootOp C l i else 0) * lowerOp C b := by
    rw [map_mul, snd_mul, fst_raisingDeformation, fst_raisingDeformation]
    simp [raisingDeformation]
  rw [Module.End.mul_apply, lowerOp_tmul, raisingOp_tmul, h]
  split_ifs with hji <;> simp [hji, raisingOp_tmul, add_assoc]

/-- An operator that commutes with lowering and kills `1 ⊗ U⁺` is zero. -/
lemma eq_zero_of_commute_lowerOp
    {D : Module.End ℚ (PositiveEnvelopingAlgebra C ⊗[ℚ] PositiveEnvelopingAlgebra C)}
    (h : ∀ j, D * lowerOp C (e j) = lowerOp C (e j) * D)
    (h1 : ∀ c : PositiveEnvelopingAlgebra C, D (1 ⊗ₜ c) = 0) : D = 0 := by
  refine TensorProduct.ext' fun b c => ?_
  have hc : D * lowerOp C b = lowerOp C b * D := by
    obtain ⟨b, rfl⟩ := mk_surjective b
    induction b using FreeAlgebra.induction with
    | grade0 r => rw [AlgHom.commutes, AlgHom.commutes]; exact Algebra.commutes' r D |>.symm
    | grade1 i => exact h i
    | mul x y hx hy => rw [map_mul, map_mul, ← mul_assoc, hx, mul_assoc, hy, mul_assoc]
    | add x y hx hy => rw [map_add, map_add, mul_add, add_mul, hx, hy]
  calc D (b ⊗ₜ c) = (D * lowerOp C b) (1 ⊗ₜ c) := by simp
    _ = 0 := by simp [hc, h1]

lemma corootOp_raisingOp (k i : I) :
    corootOp C l k * raisingOp l i =
      raisingOp l i * corootOp C l k + (C.a k i : ℚ) • raisingOp l i := by
  rw [← sub_eq_zero]
  refine eq_zero_of_commute_lowerOp (fun j => ?_) fun c => ?_
  · have hH : corootOp C l k * corootOp C l i = corootOp C l i * corootOp C l k :=
      LinearMap.ext (corootOp_comm l k i)
    have hL := corootOp_lowerOp (C := C) l k j
    have hE := raisingOp_lowerOp (C := C) l i j
    set H := corootOp C l k
    set L := lowerOp C (e j)
    set R := raisingOp l i
    by_cases hij : j = i
    · subst hij
      rw [if_pos rfl] at hE
      simp only [sub_mul, add_mul, mul_sub, mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc, hE,
        hL, smul_add]
      simp only [← mul_assoc, hL, hE, hH, sub_mul, add_mul, smul_mul_assoc]
      simp only [mul_assoc]
      module
    · rw [if_neg hij, add_zero] at hE
      simp only [sub_mul, add_mul, mul_sub, mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc, hE,
        hL]
      simp only [← mul_assoc, hL, hE, sub_mul, smul_mul_assoc]
      simp only [mul_assoc]
      module
  · simp [weightDerivation_mul, TensorProduct.tmul_add, TensorProduct.tmul_smul]
    module

/-- The raising operators satisfy the Serre relations. -/
lemma serre_raisingOp {i j : I} (h : i ≠ j) : C.serre (raisingOp (C := C) l) i j = 0 := by
  refine eq_zero_of_commute_lowerOp (fun k => ?_) fun c => ?_
  · let E' := Module.End ℚ (PositiveEnvelopingAlgebra C ⊗[ℚ] PositiveEnvelopingAlgebra C)
    let L : E' := lowerOp C (e k)
    let Φ : E' →+* TrivSqZeroExt E' E' :=
      { toFun := fun a => inl a + inr (L * a - a * L)
        map_one' := by simp
        map_mul' := fun a b => by
          refine TrivSqZeroExt.ext ?_ ?_ <;> simp [mul_sub, sub_mul, mul_assoc]
        map_zero' := by simp
        map_add' := fun a b => by
          refine TrivSqZeroExt.ext (by simp; abel) ?_
          simp [mul_add, add_mul]
          abel }

    classical
    have hΦ : ∀ m, Φ (raisingOp l m) =
        inl (raisingOp l m) + inr (if m = k then -corootOp C l k else 0) := fun m => by
      simp only [Φ, L, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, raisingOp_lowerOp l m k]
      by_cases hm : m = k
      · subst hm
        refine TrivSqZeroExt.ext ?_ ?_ <;> simp
      · refine TrivSqZeroExt.ext (by simp [hm, Ne.symm hm]) ?_
        simp [hm, Ne.symm hm]
        exact sub_self (G := E') _
    have h0 := C.map_serre Φ (raisingOp (C := C) l) i j
    simp only [hΦ] at h0
    have hh : ∀ a b : I, -corootOp C l a * raisingOp l b =
        raisingOp l b * -corootOp C l a - (C.a a b : ℚ) • raisingOp l b := fun a b => by
      refine LinearMap.ext fun v => ?_
      have := LinearMap.congr_fun (corootOp_raisingOp l a b) v
      simp only [Module.End.mul_apply, LinearMap.neg_apply, LinearMap.sub_apply,
        LinearMap.add_apply, LinearMap.smul_apply, map_neg] at this ⊢
      rw [this]
      abel
    have h1 := (congrArg snd h0).trans
      (C.snd_serre_deformation (x := raisingOp l) (h := fun a => -corootOp C l a) hh k h)
    exact (sub_eq_zero.1 (by simpa [Φ, L] using h1)).symm
  · have := C.serre_intertwine (TensorProduct.mk ℚ _ _ (1 : PositiveEnvelopingAlgebra C))
      (f := raisingOp l) (g := fun m => Algebra.lmul ℚ _ (e m))
      (fun m c => raisingOp_one_tmul l m c) i j c
    refine this.trans ?_
    rw [← AlgHom.coe_toRingHom, ← C.map_serre, serre_e h, map_zero]
    simp

end PositiveEnvelopingAlgebra

namespace GeneralizedRootDatum

open PositiveEnvelopingAlgebra

variable {X : Type*} [AddCommGroup X] (R : GeneralizedRootDatum C X) (lam : X)

/-- The operator of a signed letter on `U⁻ ⊗ U⁺ 1_λ`. -/
def sortedOp (l : I → ℚ) : SignedIndex I →
    Module.End ℚ (PositiveEnvelopingAlgebra C ⊗[ℚ] PositiveEnvelopingAlgebra C)
  | .pos i => raisingOp l i
  | .neg i => lowerOp C (e i)

/-- The evaluation of a combination of words in the operators of the letters. -/
def sortedEval (l : I → ℚ) : RationalWord I →ₐ[ℚ]
    Module.End ℚ (PositiveEnvelopingAlgebra C ⊗[ℚ] PositiveEnvelopingAlgebra C) :=
  MonoidAlgebra.lift ℚ _ _ (FreeMonoid.lift (sortedOp l))

lemma sortedEval_word (l : I → ℚ) (w : SignedSequence I) :
    sortedEval (C := C) l (rationalWord w) = (w.map (sortedOp l)).prod := by
  simp [sortedEval, rationalWord, FreeMonoid.lift_apply]

/-- A coroot acts on the image of a word by the weight that the word reaches. -/
lemma corootOp_word (k : I) : ∀ w : SignedSequence I,
    corootOp C (fun j => (R.coroot j lam : ℚ)) k
        ((w.map (sortedOp fun j => (R.coroot j lam : ℚ))).prod (1 ⊗ₜ 1)) =
      (R.coroot k (lam + R.seqWeight w) : ℚ) •
        (w.map (sortedOp fun j => (R.coroot j lam : ℚ))).prod
          ((1 : PositiveEnvelopingAlgebra C) ⊗ₜ[ℚ] (1 : PositiveEnvelopingAlgebra C))
  | [] => by simp
  | s :: w => by
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, ← Module.End.mul_apply]
    cases s with
    | pos i =>
      rw [sortedOp, corootOp_raisingOp, LinearMap.add_apply, Module.End.mul_apply,
        LinearMap.smul_apply, corootOp_word k w, map_smul, ← add_smul, seqWeight_cons,
        signedRoot_pos, map_add, map_add, map_add, R.coroot_root]
      congr 1
      push_cast
      ring
    | neg i =>
      rw [sortedOp, corootOp_lowerOp, LinearMap.sub_apply, Module.End.mul_apply,
        LinearMap.smul_apply, corootOp_word k w, map_smul, ← sub_smul, seqWeight_cons,
        signedRoot_neg, map_add, map_add, map_add, map_neg, R.coroot_root]
      congr 1
      push_cast
      ring

/-- There is a linear map on `U 1_λ` that sends `F_u E_v 1_λ` to `e_u ⊗ e_v`. -/
theorem exists_sortedRetraction :
    ∃ Φ : RationalWord I ⧸ R.envelopingRelationSpan lam →ₗ[ℚ]
        PositiveEnvelopingAlgebra C ⊗[ℚ] PositiveEnvelopingAlgebra C,
      ∀ u v : List I, Φ (Submodule.Quotient.mk
          (rationalWord (u.map SignedIndex.neg ++ v.map SignedIndex.pos))) =
        (u.map e).prod ⊗ₜ (v.map e).prod := by
  let l : I → ℚ := fun j => (R.coroot j lam : ℚ)
  refine ⟨(R.envelopingRelationSpan lam).liftQ
    (LinearMap.applyₗ (1 ⊗ₜ 1) ∘ₗ (sortedEval l).toLinearMap) ?_, fun u v => ?_⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨u, w, r, hr, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, LinearMap.applyₗ_apply_apply, map_mul, Module.End.mul_apply,
      sortedEval_word]
    have hH : ∀ k, corootOp C l k ((w.map (sortedOp l)).prod (1 ⊗ₜ 1)) =
        (R.coroot k (lam + R.seqWeight w) : ℚ) • (w.map (sortedOp l)).prod (1 ⊗ₜ 1) :=
      fun k => R.corootOp_word lam k w
    generalize (w.map (sortedOp (C := C) l)).prod (1 ⊗ₜ 1) = z at hH ⊢
    suffices h : sortedEval l r z = 0 by rw [h, map_zero]
    have hS : ∀ (x : I → SignedIndex I) {i j : I},
        C.serre (fun m => sortedOp (C := C) l (x m)) i j = 0 →
        sortedEval (C := C) l (serreElement C (fun m => rationalWord [x m]) i j) = 0 := by
      intro x i j h0
      rw [← h0]
      simp [serreElement, GeneralizedCartanMatrix.serre, sortedEval_word,
        ← Int.cast_smul_eq_zsmul ℚ]
    cases hr with
    | commute i j hij =>
      simp [map_sub, sortedEval_word, sortedOp, Module.End.mul_apply]
      rw [← Module.End.mul_apply, raisingOp_lowerOp l i j, if_neg (Ne.symm hij)]
      simp
    | commutator i =>
      simp [map_sub, map_smul, sortedEval_word, sortedOp, Module.End.mul_apply]
      rw [← Module.End.mul_apply, raisingOp_lowerOp l i i, if_pos rfl]
      simp [hH]
    | serrePos i j hij =>
      have h0 : C.serre (fun m => sortedOp (C := C) l (SignedIndex.pos m)) i j = 0 :=
        serre_raisingOp l hij
      exact LinearMap.congr_fun (hS SignedIndex.pos h0) z
    | serreNeg i j hij =>
      have h0 : C.serre (fun m => sortedOp (C := C) l (SignedIndex.neg m)) i j = 0 := by
        have h := C.map_serre (lowerOp C).toRingHom (e (C := C)) i j
        rw [serre_e hij, map_zero] at h
        exact h.symm
      exact LinearMap.congr_fun (hS SignedIndex.neg h0) z
  · refine (Submodule.liftQ_apply _ _ _).trans ?_
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.applyₗ_apply_apply,
      sortedEval_word, List.map_append, List.prod_append, Module.End.mul_apply, List.map_map]
    have hv : (v.map (sortedOp (C := C) l ∘ SignedIndex.pos)).prod (1 ⊗ₜ 1) =
        (1 : PositiveEnvelopingAlgebra C) ⊗ₜ[ℚ] (v.map e).prod := by
      induction v with
      | nil => simp
      | cons i v ih => simp [ih, sortedOp]
    rw [hv]
    induction u with
    | nil => simp
    | cons i u ih => simp [ih, sortedOp]

end GeneralizedRootDatum

end Canon

end
