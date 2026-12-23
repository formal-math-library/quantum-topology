import Canon.RingTheory.HopfAlgebra.Nichols.TypeA
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.AdjoinRoot

open BraidedVectorSpace TypeAData TensorProduct

namespace NicholsTypeASanity

variable {k : Type*} [Field k]

/-- Remark 6.1: over `Γ = (ℤ/P)^n` with `gᵢ` the canonical basis, any `qᵢⱼ` with
`qᵢⱼ^P = 1` is realized. -/
theorem exists_realization_zmod {n P : ℕ} (d : TypeAData k n) (hP : ∀ i j, d.scalar i j ^ P = 1) :
    ∃ R : d.Realization (Multiplicative (Fin n → ZMod P)),
      ∀ i, R.g i = Multiplicative.ofAdd (Pi.single i 1) := by
  let χ : Fin n → Multiplicative (Fin n → ZMod P) →* kˣ := fun j =>
    AddMonoidHom.toMultiplicativeLeft (∑ ℓ, (ZMod.lift P ⟨zmultiplesHom (Additive kˣ)
      (Additive.ofMul (d.scalar ℓ j)), by simp [← ofMul_pow, hP]⟩).comp
        (Pi.evalAddMonoidHom (fun _ => ZMod P) ℓ))
  refine ⟨⟨fun i => Multiplicative.ofAdd (Pi.single i 1), χ,
    fun i => Subgroup.mem_center_iff.mpr fun _ => mul_comm _ _, fun i j => ?_⟩, fun i => rfl⟩
  simp only [χ, AddMonoidHom.coe_toMultiplicativeLeft, Function.comp_apply, toAdd_ofAdd,
    AddMonoidHom.finsetSum_apply, AddMonoidHom.coe_comp, Pi.evalAddMonoidHom_apply]
  rw [Finset.sum_eq_single i (fun ℓ _ hℓ => by simp [hℓ]) (by simp), Pi.single_eq_same,
    show (1 : ZMod P) = ((1 : ℤ) : ZMod P) by simp, ZMod.lift_coe]
  simp

/-- The realization induces the braiding of `V_n`: `c(xᵢ ⊗ xⱼ) = gᵢ·xⱼ ⊗ xᵢ = qᵢⱼ xⱼ ⊗ xᵢ`. -/
theorem braiding_single {n : ℕ} {d : TypeAData k n} {Γ : Type*} [Group Γ] (R : d.Realization Γ)
    (i j : Fin n) :
    R.yetterDrinfeldModule.braiding R.yetterDrinfeldModule
        (Finsupp.single i 1 ⊗ₜ Finsupp.single j 1) =
      Finsupp.single j (d.scalar i j : k) ⊗ₜ Finsupp.single i 1 := by
  simp [YetterDrinfeldModule.braiding, Realization.yetterDrinfeldModule, R.scalar_eq]

/-- The base case (6.7): the simple root vector is the generator, `e_{i,i+1} = xᵢ`, for all `n`. -/
theorem rootVector_simple {n : ℕ} {A : Type*} [Ring A] [Algebra k A] (d : TypeAData k n)
    (x : Fin n → A) (i : Fin n) :
    d.rootVector x ⟨(i.castSucc, i.succ), Fin.castSucc_lt_succ⟩ = x i := by
  have hw : ∀ (m ℓ : ℕ) (h : m + ℓ < n), ℓ = 0 → m = i →
      PositiveRoot.wordAux m ℓ h = FreeMagma.of i := by
    rintro m ℓ h rfl rfl
    rfl
  rw [rootVector, PositiveRoot.word, hw]
  · rfl
  · simp
  · simp

/-- `e_{1,3} = [x₁, x₂]_c = x₁x₂ − q₁₂ x₂x₁` for `A₂` (0-indexed `e_{0,2}`). -/
theorem rootVector_two {A : Type*} [Ring A] [Algebra k A] (d : TypeAData k 2) (x : Fin 2 → A) :
    d.rootVector x ⟨(0, 2), by decide⟩ = x 0 * x 1 - (d.scalar 0 1 : k) • (x 1 * x 0) := by
  have hw : PositiveRoot.word (⟨(0, 2), by decide⟩ : PositiveRoot 2) =
      FreeMagma.of 0 * FreeMagma.of 1 := rfl
  simp [rootVector, hw, ← FreeMagma.mul_eq, FreeMagma.braidedBracket, Matrix.diagonalChar,
    FreeMagma.degree, Fin.prod_univ_two, braidingMatrix]

/-- The highest root vector of `A₃` is left-nested: `e_{1,4} = [e_{1,3}, x₃]_c` with scalar
`χ(α₁ + α₂, α₃) = q₁₃q₂₃`. -/
theorem rootVector_three {A : Type*} [Ring A] [Algebra k A] (d : TypeAData k 3) (x : Fin 3 → A) :
    d.rootVector x ⟨(0, 3), by decide⟩ = d.rootVector x ⟨(0, 2), by decide⟩ * x 2 -
      ((d.scalar 0 2 * d.scalar 1 2 : kˣ) : k) • (x 2 * d.rootVector x ⟨(0, 2), by decide⟩) := by
  have h2 : PositiveRoot.word (⟨(0, 2), by decide⟩ : PositiveRoot 3) =
      FreeMagma.of 0 * FreeMagma.of 1 := rfl
  have h3 : PositiveRoot.word (⟨(0, 3), by decide⟩ : PositiveRoot 3) =
      FreeMagma.of 0 * FreeMagma.of 1 * FreeMagma.of 2 := rfl
  simp [rootVector, h2, h3, ← FreeMagma.mul_eq, FreeMagma.braidedBracket, Matrix.diagonalChar,
    FreeMagma.degree, Fin.prod_univ_three, braidingMatrix]

/-- The grading and the scalars agree: `χ_{p,r}(g_{i,j}) = B^{i,j}_{p,r}`. -/
theorem rootCharacter_rootGroupElement {n : ℕ} {d : TypeAData k n} {Γ : Type*} [Group Γ]
    (R : d.Realization Γ) (r s : PositiveRoot n) :
    R.rootCharacter s (R.rootGroupElement r) = d.rootScalar r s := by
  simp only [Realization.rootCharacter, Realization.rootGroupElement, rootScalar,
    MonoidHom.finsetProd_apply, map_list_prod, List.map_map, Finset.prod_map_toList,
    Function.comp_def, R.scalar_eq]

/-- `g_{1,2} = g₁`: a simple root vector `xᵢ` has degree `gᵢ`. -/
theorem rootGroupElement_simple {d : TypeAData k 2} {Γ : Type*} [Group Γ] (R : d.Realization Γ) :
    R.rootGroupElement ⟨(0, 1), by decide⟩ = R.g 0 := by
  have h : PositiveRoot.support (⟨(0, 1), by decide⟩ : PositiveRoot 2) = {0} := by decide
  simp [Realization.rootGroupElement, h]

/-- `B^{1,2}_{2,3} = q₁₂` for `A₂`. -/
theorem rootScalar_simple (d : TypeAData k 2) :
    d.rootScalar ⟨(0, 1), by decide⟩ ⟨(1, 2), by decide⟩ = d.scalar 0 1 := by
  have h₁ : PositiveRoot.support (⟨(0, 1), by decide⟩ : PositiveRoot 2) = {0} := by decide
  have h₂ : PositiveRoot.support (⟨(1, 2), by decide⟩ : PositiveRoot 2) = {1} := by decide
  simp [rootScalar, h₁, h₂]

/-- `B^{1,3}_{1,3} = q₁₁q₁₂q₂₁q₂₂ = q` for `A₂`, by (6.1). -/
theorem rootScalar_self (d : TypeAData k 2) :
    d.rootScalar ⟨(0, 2), by decide⟩ ⟨(0, 2), by decide⟩ = d.q := by
  have h : PositiveRoot.support (⟨(0, 2), by decide⟩ : PositiveRoot 2) = Finset.univ := by decide
  have hq := d.scalar_mul_adjacent 0 1 (by decide)
  simp only [rootScalar, h, Fin.prod_univ_two, d.scalar_self]
  rw [mul_assoc, ← mul_assoc (d.scalar 0 1), hq, inv_mul_cancel, mul_one]

/-- (6.12) in `B̂(V)` of `A₃`: `x₁x₃ = q₁₃ x₃x₁`. -/
theorem serreAlgebra_far (d : TypeAData k 3) :
    d.serreGen 0 * d.serreGen 2 = (d.scalar 0 2 : k) • (d.serreGen 2 * d.serreGen 0) := by
  have h : (RingQuot.mkAlgHom k _ (FreeMagma.braidedBracket d.braidingMatrix
      (fun l => TensorAlgebra.ι k (Finsupp.basisSingleOne l))
        (FreeMagma.of 0 * FreeMagma.of 2 : FreeMagma (Fin 3))) : d.SerreAlgebra) = 0 :=
    (RingQuot.mkAlgHom_rel k ⟨rfl, 0, 2, by decide, rfl⟩).trans (map_zero _)
  have hb : (FreeMagma.of 0 * FreeMagma.of 2 : FreeMagma (Fin 3)).braidedBracket d.braidingMatrix
      (fun l => TensorAlgebra.ι k (Finsupp.basisSingleOne l)) =
      TensorAlgebra.ι k (Finsupp.single 0 1) * TensorAlgebra.ι k (Finsupp.single 2 1) -
        (d.scalar 0 2 : k) • (TensorAlgebra.ι k (Finsupp.single 2 1) *
          TensorAlgebra.ι k (Finsupp.single 0 (1 : k))) := by
    simp [-FreeMagma.mul_eq, FreeMagma.braidedBracket, Matrix.diagonalChar, FreeMagma.degree,
      Fin.prod_univ_three, braidingMatrix]
  rw [hb, map_sub, map_smul, map_mul, map_mul, sub_eq_zero] at h
  exact h

/-- (6.13) in `B̂(V)` of `A₂`: `[x₁, [x₁, x₂]_c]_c = 0`. -/
theorem serreAlgebra_adjacent (d : TypeAData k 2) :
    (RingQuot.mkAlgHom k _ ((FreeMagma.of 0 * (FreeMagma.of 0 * FreeMagma.of 1) :
      FreeMagma (Fin 2)).braidedBracket d.braidingMatrix fun l =>
        TensorAlgebra.ι k (Finsupp.basisSingleOne l)) : d.SerreAlgebra) = 0 := by
  refine (RingQuot.mkAlgHom_rel k ?_).trans (map_zero _)
  exact ⟨rfl, 0, 1, by decide, rfl⟩

/-- `B̂(V) ≠ B(V)`: for `A₁`, `B̂(V) = k[x₁]`, `x₁^m ≠ 0` for every `m` (in `B(V)`, `x₁^N = 0`). -/
theorem serreAlgebra_pow_ne_zero (d : TypeAData k 1) (m : ℕ) : d.serreGen 0 ^ m ≠ 0 := by
  let φ : TensorAlgebra k (Fin 1 →₀ k) →ₐ[k] Polynomial k :=
    TensorAlgebra.lift k (Finsupp.linearCombination k fun _ => Polynomial.X)
  intro h
  have key := congrArg (RingQuot.liftAlgHom k ⟨φ, ?_⟩) h
  · simp [φ, serreGen, RingQuot.liftAlgHom_mkAlgHom_apply, TensorAlgebra.lift_ι_apply,
      Finsupp.linearCombination_single] at key
  rintro u v ⟨-, i, j, hij, -⟩
  exact absurd (Subsingleton.elim i j) hij

theorem lexList_one : PositiveRoot.lexList 1 = [⟨(0, 1), by decide⟩] := by decide

/-- The positive roots of `A₂` in lexicographic order: `(1,2), (1,3), (2,3)` (0-indexed); the
colexicographic order would put `(2,3)` before `(1,3)`. -/
theorem lexList_two : PositiveRoot.lexList 2 =
    [⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(1, 2), by decide⟩] := by decide

/-- The degenerate case `a = 0`: `e^0 = 1` (every factor `e_{i,j}^0`), for all `n`. -/
theorem pbwMonomial_zero {n : ℕ} {A : Type*} [Ring A] [Algebra k A] (d : TypeAData k n)
    (x : Fin n → A) : d.pbwMonomial x 0 = 1 := by
  simp only [pbwMonomial, Pi.zero_apply, pow_zero, List.map_const', List.prod_replicate, one_pow]

/-- For `A₂`, `e^a = e_{1,2}^{a_{1,2}} e_{1,3}^{a_{1,3}} e_{2,3}^{a_{2,3}}` (lexicographic). -/
theorem pbwMonomial_two {A : Type*} [Ring A] [Algebra k A] (d : TypeAData k 2) (x : Fin 2 → A)
    (a : PositiveRoot 2 → ℕ) :
    d.pbwMonomial x a = x 0 ^ a ⟨(0, 1), by decide⟩ *
      d.rootVector x ⟨(0, 2), by decide⟩ ^ a ⟨(0, 2), by decide⟩ *
        x 1 ^ a ⟨(1, 2), by decide⟩ := by
  have h01 : d.rootVector x ⟨(0, 1), by decide⟩ = x 0 := rfl
  have h12 : d.rootVector x ⟨(1, 2), by decide⟩ = x 1 := rfl
  rw [pbwMonomial, lexList_two]
  simp [h01, h12, mul_assoc]

/-- The case `n = 1`: in `k[X]/(X^N)`, `x₁ = X` gives the PBW basis `1, x₁, …, x₁^{N-1}`. -/
theorem isPBWBasis_adjoinRoot (d : TypeAData k 1) :
    d.IsPBWBasis fun _ => AdjoinRoot.root (Polynomial.X ^ d.order : Polynomial k) := by
  let pb := AdjoinRoot.powerBasis' (Polynomial.monic_X_pow (R := k) d.order)
  have hdim : pb.dim = d.order := Polynomial.natDegree_X_pow d.order
  have hr : ∀ r : PositiveRoot 1, r = ⟨(0, 1), by decide⟩ := by decide
  have he : ∀ a : PositiveRoot 1 → Fin d.order,
      d.pbwMonomial (fun _ => AdjoinRoot.root (Polynomial.X ^ d.order : Polynomial k))
        (fun r => a r) = pb.basis (Fin.cast hdim.symm (a ⟨(0, 1), by decide⟩)) := fun a => by
    rw [pb.basis_eq_pow, pbwMonomial, lexList_one]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, Fin.val_cast]
    rfl
  have hinj : Function.Injective fun a : PositiveRoot 1 → Fin d.order =>
      Fin.cast hdim.symm (a ⟨(0, 1), by decide⟩) := fun a b h => by
    funext r
    rw [hr r]
    simpa using h
  refine ⟨?_, ?_⟩
  · convert pb.basis.linearIndependent.comp _ hinj using 1
    · funext a
      exact he a
    · rfl
  · rw [← pb.basis.span_eq]
    refine Submodule.span_mono ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨fun _ => Fin.cast hdim i, (he _).trans (by simp)⟩

/-- A non-example: `x₁ = 0` in `k` gives no PBW basis (`e^{(1)} = 0`). -/
theorem not_isPBWBasis_zero (d : TypeAData k 1) : ¬ d.IsPBWBasis fun _ => (0 : k) := by
  intro h
  refine h.1.ne_zero (fun _ => ⟨1, by have := d.two_lt_order; omega⟩) ?_
  rw [pbwMonomial, lexList_one]
  show (0 : k) ^ 1 * 1 = 0
  simp

/-- The rank-zero structure: `P = 0` on `R = k`, with basis `y^∅ = 1`. -/
def pbwModuleAlgebraRankZero (Γ : Type*) [CommGroup Γ] [MulSemiringAction Γ k]
    [SMulCommClass Γ k k] : PBWModuleAlgebra k Γ k :=
  ⟨0, Fin.elim0, fun i => i.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun _ i => i.elim0,
    fun i => i.elim0, by rw [linearIndependent_unique_iff]; simp, fun c _ => by simp⟩

/-- The degenerate case `P = 0`: `R = k` with basis `y^∅ = 1`. -/
theorem exists_pbwModuleAlgebra_rank_zero (Γ : Type*) [CommGroup Γ] [MulSemiringAction Γ k]
    [SMulCommClass Γ k k] : ∃ A : PBWModuleAlgebra k Γ k, A.P = 0 :=
  ⟨pbwModuleAlgebraRankZero Γ, rfl⟩

/-- A non-example: `k` has no structure with `P = 1` (`1, y₁` would be independent in `k`). -/
theorem not_exists_pbwModuleAlgebra_rank_one (Γ : Type*) [CommGroup Γ] [MulSemiringAction Γ k]
    [SMulCommClass Γ k k] : ¬ ∃ A : PBWModuleAlgebra k Γ k, A.P = 1 := by
  rintro ⟨A, hA⟩
  have i₀ : Fin A.P := ⟨0, by omega⟩
  have hinj : Function.Injective fun t : Fin 2 => (fun _ => (t : ℕ) : Fin A.P → ℕ) :=
    fun s t h => Fin.ext (by simpa using congrFun h i₀)
  have := (A.linearIndependent.comp _ hinj).fintype_card_le_finrank
  simp at this

section

variable {Γ R : Type*} [CommGroup Γ] [Ring R] [Algebra k R] [MulSemiringAction Γ R]
  [SMulCommClass Γ k R] (A : PBWModuleAlgebra k Γ R) (u : Fin A.P → MonoidAlgebra k Γ)
  (hli : LinearIndependent k A.splitMonomial)
  (hsp : ⊤ ≤ Submodule.span k (Set.range A.splitMonomial))

/-- `φ(y^l y^{a^N} # 1) = m(l) u^a`. -/
theorem detectingMap_splitMonomial (p : (∀ i, Fin (A.N i)) × (Fin A.P → ℕ)) :
    A.detectingMap u hli hsp (SkewMonoidAlgebra.single 1 (A.splitMonomial p)) =
      Finsupp.single p.1 (∏ i, u i ^ p.2 i) := by
  simp [PBWModuleAlgebra.detectingMap, SkewMonoidAlgebra.coeffLinearEquiv,
    ← MonoidAlgebra.one_def]
  rw [← Module.Basis.mk_apply hli hsp p, Module.Basis.constr_basis]

/-- `φ` is right `kΓ`-linear on group-likes: `φ(r # g) = φ(r # 1) g`. -/
theorem detectingMap_single (g : Γ) (r : R) :
    A.detectingMap u hli hsp (SkewMonoidAlgebra.single g r) =
      Finsupp.mapRange (· * MonoidAlgebra.single g 1) (zero_mul _)
        (A.detectingMap u hli hsp (SkewMonoidAlgebra.single 1 r)) := by
  ext l
  simp [PBWModuleAlgebra.detectingMap, SkewMonoidAlgebra.coeffLinearEquiv,
    ← MonoidAlgebra.one_def]

end

/-- The degenerate case `P = 0` on `R = k`: `L` is a point, `M = kΓ` and `φ(c # g) = m(∅) c g`,
so `φ` is an isomorphism `k#kΓ ≅ kΓ`. -/
theorem detectingMap_rankZero {Γ : Type*} [CommGroup Γ] [MulSemiringAction Γ k]
    [SMulCommClass Γ k k] (u : Fin (pbwModuleAlgebraRankZero (k := k) Γ).P → MonoidAlgebra k Γ)
    (hli : LinearIndependent k (pbwModuleAlgebraRankZero Γ).splitMonomial)
    (hsp : ⊤ ≤ Submodule.span k (Set.range (pbwModuleAlgebraRankZero Γ).splitMonomial))
    (g : Γ) (c : k) :
    (pbwModuleAlgebraRankZero Γ).detectingMap u hli hsp (SkewMonoidAlgebra.single g c) =
      Finsupp.single (fun i => i.elim0) (MonoidAlgebra.single g c) := by
  have hp : (pbwModuleAlgebraRankZero (k := k) Γ).splitMonomial
      (fun i => i.elim0, fun i => i.elim0) = 1 := by
    simp [PBWModuleAlgebra.splitMonomial, pbwModuleAlgebraRankZero]
  have h1 := detectingMap_splitMonomial _ u hli hsp (fun i => i.elim0, fun i => i.elim0)
  rw [hp] at h1
  have hc : (SkewMonoidAlgebra.single 1 c : SkewMonoidAlgebra k Γ) =
      c • SkewMonoidAlgebra.single 1 1 := by
    rw [SkewMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  have : IsEmpty (Fin (pbwModuleAlgebraRankZero (k := k) Γ).P) := inferInstanceAs (IsEmpty (Fin 0))
  rw [detectingMap_single, hc, map_smul, h1]
  simp

noncomputable section

open Polynomial

/-- Remark 6.1's characters on `(ℤ/P)^n`: `χⱼ(a) = ∏_ℓ q_{ℓj}^{a_ℓ}`. -/
def zmodCharacter {n P : ℕ} (d : TypeAData k n) (hP : ∀ i j, d.scalar i j ^ P = 1)
    (j : Fin n) : Multiplicative (Fin n → ZMod P) →* kˣ :=
  AddMonoidHom.toMultiplicativeLeft (∑ ℓ, (ZMod.lift P ⟨zmultiplesHom (Additive kˣ)
    (Additive.ofMul (d.scalar ℓ j)), by simp [← ofMul_pow, hP]⟩).comp
      (Pi.evalAddMonoidHom (fun _ => ZMod P) ℓ))

/-- Remark 6.1's realization of `V_n` over `Γ = (ℤ/P)^n`, `gᵢ` the canonical basis. -/
def realizationZMod {n P : ℕ} (d : TypeAData k n) (hP : ∀ i j, d.scalar i j ^ P = 1) :
    d.Realization (Multiplicative (Fin n → ZMod P)) where
  g i := Multiplicative.ofAdd (Pi.single i 1)
  χ := zmodCharacter d hP
  central _ := Subgroup.mem_center_iff.mpr fun _ => mul_comm _ _
  scalar_eq i j := by
    simp only [zmodCharacter, AddMonoidHom.coe_toMultiplicativeLeft, Function.comp_apply,
      toAdd_ofAdd, AddMonoidHom.finsetSum_apply, AddMonoidHom.coe_comp,
      Pi.evalAddMonoidHom_apply]
    rw [Finset.sum_eq_single i (fun ℓ _ hℓ => by simp [hℓ]) (by simp), Pi.single_eq_same,
      show (1 : ZMod P) = ((1 : ℤ) : ZMod P) by simp, ZMod.lift_coe]
    simp

instance fact_prime_seven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- `2 ∈ 𝔽₇ˣ`, a primitive cube root of unity. -/
def two7 : (ZMod 7)ˣ := Units.mk0 2 (by decide)

theorem two7_isPrimitiveRoot : IsPrimitiveRoot two7 3 := by
  refine IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime ?_ ?_)
  · ext; simp [two7]; decide
  · intro h; have := congrArg Units.val h; simp [two7] at this; exact absurd this (by decide)

/-- The `A₁` datum over `𝔽₇` with `q = 2` (`N = 3`). -/
def dataA1 : TypeAData (ZMod 7) 1 where
  order := 3
  two_lt_order := by norm_num
  q := two7
  isPrimitiveRoot := two7_isPrimitiveRoot
  scalar _ _ := two7
  exists_pow_eq_one _ _ := ⟨3, by norm_num, two7_isPrimitiveRoot.pow_eq_one⟩
  scalar_self _ := rfl
  scalar_mul_adjacent i j h := by omega
  scalar_mul_far i j h := by omega

/-- The `A₂` datum over `𝔽₇` with `q = 2` (`N = 3`) and `q₁₂ = q₂₁ = 2` (`2 · 2 = 4 = 2⁻¹`). -/
def dataA2 : TypeAData (ZMod 7) 2 where
  order := 3
  two_lt_order := by norm_num
  q := two7
  isPrimitiveRoot := two7_isPrimitiveRoot
  scalar _ _ := two7
  exists_pow_eq_one _ _ := ⟨3, by norm_num, two7_isPrimitiveRoot.pow_eq_one⟩
  scalar_self _ := rfl
  scalar_mul_adjacent _ _ _ := eq_inv_of_mul_eq_one_left (Units.ext (by simp [two7]; decide))
  scalar_mul_far i j h := by omega

/-- Remark 6.1's example for `A₂`: `V₂` realized over `Γ = (ℤ/3)²`, `g₁, g₂` the canonical
basis, `χⱼ(a) = 2^{a₁ + a₂}`.
See more: andruskiewitsch-schneider-pointed-hopf, Remark 6.1, pdf p. 46. -/
def realizationA2 : dataA2.Realization (Multiplicative (Fin 2 → ZMod 3)) :=
  realizationZMod dataA2 fun _ _ => two7_isPrimitiveRoot.pow_eq_one

/-- `Γ` acting on `k[X]` through a character: `g • p = p(χ(g) X)`, so `g • X = χ(g) X`. -/
@[reducible] def characterAction {K Γ : Type*} [CommRing K] [CommGroup Γ] (χ : Γ →* Kˣ) :
    MulSemiringAction Γ K[X] where
  smul g p := p.comp (C (χ g : K) * X)
  one_smul p := by change p.comp _ = p; simp
  mul_smul g h p := by
    change p.comp _ = (p.comp _).comp _
    rw [comp_assoc, C_mul_comp, X_comp, map_mul, Units.val_mul, map_mul, mul_comm (C _),
      mul_assoc]
  smul_zero _ := zero_comp
  smul_add _ _ _ := add_comp
  smul_one _ := one_comp
  smul_mul _ p q := mul_comp p q _

/-- The `A₁` realization over `ℤ/3`: `χ₁(a) = 2^a`. -/
def realizationA1 : dataA1.Realization (Multiplicative (Fin 1 → ZMod 3)) :=
  realizationZMod dataA1 fun _ _ => two7_isPrimitiveRoot.pow_eq_one

/-- `ℤ/3` acting on `𝔽₇[x]` by `g • x = χ₁(g) x`, `χ₁` from `realizationA1`. -/
@[reducible] def actionA1 : MulSemiringAction (Multiplicative (Fin 1 → ZMod 3)) (ZMod 7)[X] :=
  characterAction (realizationA1.χ 0)

theorem actionA1_smulCommClass :
    letI := actionA1; SMulCommClass (Multiplicative (Fin 1 → ZMod 3)) (ZMod 7) (ZMod 7)[X] :=
  letI := actionA1
  ⟨fun _ c p => smul_comp c p _⟩

attribute [local instance] actionA1 actionA1_smulCommClass in
/-- `B̂(V) = 𝔽₇[x]` for `A₁` (`q = 2`, `N = 3`) as the source's module algebra over `Γ = ℤ/3`
acting by `g·x = χ₁(g)x`: `P = 1`, `y₁ = x`, `N₁ = 3`, `h₁ = g₁`, `η₁ = χ₁`; (6.46) is
`χ₁(g₁)³ = q³ = 1` and (6.47) is the monomial basis `xᵃ`.
See more: andruskiewitsch-schneider-pointed-hopf, §6.3 (6.45)-(6.47), pdf p. 61. -/
def pbwModuleAlgebraA1 : PBWModuleAlgebra (ZMod 7) (Multiplicative (Fin 1 → ZMod 3))
    (ZMod 7)[X] where
  P := 1
  N _ := 3
  one_lt _ := by norm_num
  y _ := X
  h _ := realizationA1.g 0
  η _ := realizationA1.χ 0
  smul_y g _ := by
    change X.comp _ = _
    rw [X_comp, smul_eq_C_mul]
  y_mul_pow _ _ := by
    rw [← realizationA1.scalar_eq]
    change X * X ^ 3 = ((two7 ^ 3 : (ZMod 7)ˣ) : ZMod 7) • (X ^ 3 * X)
    rw [two7_isPrimitiveRoot.pow_eq_one, Units.val_one, one_smul, ← pow_succ, ← pow_succ']
  linearIndependent := by
    have h : (fun a : Fin 1 → ℕ => (List.ofFn fun i => (X : (ZMod 7)[X]) ^ a i).prod) =
        (basisMonomials (ZMod 7)) ∘ fun a => a 0 := by
      funext a; simp [X_pow_eq_monomial, coe_basisMonomials]
    rw [h]
    exact (basisMonomials (ZMod 7)).linearIndependent.comp _
      fun a b hab => funext fun i => by rw [Subsingleton.elim i 0]; exact hab
  span_eq := by
    rw [← (basisMonomials (ZMod 7)).span_eq]
    refine Submodule.span_mono ?_
    rintro _ ⟨m, rfl⟩
    exact ⟨fun _ => m, by simp [X_pow_eq_monomial, coe_basisMonomials]⟩

end

end NicholsTypeASanity
