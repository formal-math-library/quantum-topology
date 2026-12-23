/-
Tests for `Canon.QuantumSl2.Verlinde`: the Verlinde category of quantum `sl₂`, the quotient of the
tilting modules of Lusztig's form by the negligible morphisms.
-/
import Canon.QuantumSl2.Verlinde
import Canon.Lemmas.FurtherTheorems.VerlindeTilting.Ribbon
import Canon.Lemmas.QuantumSl2.NegligibleIdeal
import Canon.Lemmas.QuantumSl2.TiltingAssociator
import Canon.Lemmas.QuantumSl2.TiltingComparison
import Canon.Lemmas.QuantumSl2.TiltingEnd
import Canon.Lemmas.QuantumSl2.TiltingFiltration
import Canon.Lemmas.QuantumSl2.TiltingFunctor
import Canon.Lemmas.QuantumSl2.TiltingFundamental
import Canon.Lemmas.QuantumSl2.TiltingGaussSum
import Canon.Lemmas.QuantumSl2.TiltingGenuine
import Canon.Lemmas.QuantumSl2.TiltingInvertible
import Canon.Lemmas.QuantumSl2.TiltingModular
import Canon.Lemmas.QuantumSl2.TiltingNotFull
import Canon.Lemmas.QuantumSl2.TiltingRibbon
import Canon.Lemmas.QuantumSl2.TiltingSimples
import Canon.Lemmas.QuantumSl2.TiltingTwistForced
import Canon.Lemmas.QuantumSl2.TiltingTwistWeyl
import Canon.Lemmas.QuantumSl2.TiltingWeylSeq

/-!
# Tests: the Verlinde category of quantum `sl₂`

Let `q = s ^ 2`, let `V` be the fundamental module, with basis `v₀`, `v₁`, and for an object `A`
of the Verlinde category let `A.as` be the tilting module of which `A` is the class.

* The objects are tilting modules of Lusztig's form: on `A.as` the divided powers satisfy
  `[r]! E^(r) = E ^ r` and `[r]! F^(r) = F ^ r` and shift the weights by `2 r`; on a tensor
  product they act through the coproduct of Lusztig's form; their values on `V` and the unit
  object; on `V ⊗ V` the divided power `E^(2)` sends `v₁ ⊗ v₁` to `v₀ ⊗ v₀`, for every `q`;
  `E^(n)` does not vanish on the `n`-th tensor power of `V`; the module `V` with
  `E^(r) = F^(r) = 0` for all `r ≥ 1` is not the module of an object.
* Over a field of characteristic zero and for every `q`, the tilting modules are the modules of
  Lusztig's form with a Weyl filtration and a dual Weyl filtration; `V ⊗ V` has both, and the Weyl
  module `V_2` of Lusztig's form at `q ^ 2 = -1` is not a tilting module.
* Over a field of characteristic zero and for every `s`, the category with its braiding and twist
  is ribbon equivalent to the category of the quantum group of type `A₁` at `q`, the tilting
  modules of the restricted quantum group modulo the negligible morphisms, with the braiding and
  the twist of the R-matrix.
* The morphisms are the classes of the matrices that commute with `E`, `F`, `K` and with all the
  divided powers; at `q ^ 2 = -1` some tilting module has an endomorphism over `E`, `F`, `K`
  that is not a morphism of tilting modules.
* The braiding is the R-matrix braiding of the underlying modules: on `V ⊗ V` it multiplies
  `v₀ ⊗ v₀` by `s`; all its sixteen entries there; its form `s + s⁻¹ U` of the Kauffman bracket;
  the skein relation `s c - s⁻¹ c⁻¹ = (q - q⁻¹) id`; when `q ^ 2` is a primitive cube root of
  unity it is the scalar `-s⁻³`, which is `i` for `s = e^{πi/6}`.
* The twist is a balancing of the braiding; it is `s ^ 3` on `V` and
  `s ^ (n (n + 2)) = q ^ (n (n + 2) / 2)` on the class `W_n` of the Weyl module `V_n` with its
  divided powers; for the square root `s⁻¹` of `q⁻¹` it is `q ^ (-n (n + 2) / 2)`; every
  balancing `θ` of the braiding has `θ_V ∘ θ_V = q ^ 3`, so none is `q ^ (-3 / 2)` on `V` at the
  same `q`, for either square root of `q`, when `s ^ 12 ≠ 1` and `V` is not zero.
* The quotient functor from the tilting modules kills exactly the negligible morphisms; the unit
  object is not zero and its endomorphisms are the scalars; `V` is a zero object exactly when
  `s ^ 4 = -1`, that is, when its quantum dimension `q + q⁻¹` vanishes; its endomorphisms are the
  scalars, and it is simple when it is not zero; the loop has the value `-(q + q⁻¹)`; there is no
  non-zero morphism from the unit object to `V`; the morphism spaces are finite-dimensional.
* For every `s` the category is a ribbon category: the duals are the classes of the dual modules,
  on which `E^(r)`, `F^(r)` act by the transposes of `S E^(r) = (-1)^r q^{-r(r-1)} E^(r) K^{-r}`,
  `S F^(r) = (-1)^r q^{r(r-1)} K^r F^(r)`, these matrices satisfy the laws of an antipode, the
  twist is a ribbon structure, and the trace that it defines is `Tr(f K)`.
* When `q ^ 2` is a primitive root of unity of order `ℓ ≥ 2`: the Verlinde category is a fusion
  category; the Weyl modules `V_0, …, V_{ℓ-1}` are tilting, with classes `W_0 ≅ 𝟙`, `W_1 ≅ V`, …;
  `W_0, …, W_{ℓ-2}` are simple, pairwise non-isomorphic, and every simple object is isomorphic
  to one of them, while `W_{ℓ-1}`, the class of the Steinberg module, is zero; the endomorphisms
  of `W_n` are the scalars and there are no morphisms between different ones; every object is a
  direct sum of `W_0, …, W_{ℓ-2}`; the fusion rule `V ⊗ W_{n+1} = W_{n+2} ⊕ W_n` and its
  truncation `V ⊗ W_{ℓ-2} = W_{ℓ-3}`; the last simple object is invertible,
  `W_{ℓ-2} ⊗ W_j = W_{ℓ-2-j}` and `W_{ℓ-2} ⊗ W_{ℓ-2} = 𝟙`; for `ℓ = 4` the fusion rules are
  those of the Ising categories, and for `ℓ = 5` the object `X = W_2` has the Yang–Lee fusion
  rule `X ⊗ X = X ⊕ 𝟙`; the rank is `ℓ - 1`, which is `7` for `q = e^{πi/8}`.
* In the same case: the Frobenius–Perron dimension of `W_n` is `sin ((n + 1) π / ℓ) / sin (π / ℓ)`
  and that of `V` is `2 cos (π / ℓ)`, which is `√2` for `ℓ = 4` and `√3` for `ℓ = 6`; the
  Frobenius–Perron dimension of the category is `ℓ / (2 sin² (π / ℓ))`; the category is weakly
  integral exactly for `ℓ = 2, 3, 4, 6`; for `ℓ = 3` one has `V ⊗ V ≅ 𝟙`, and the two
  contractions of `(V ⊗ V) ⊗ V` onto `V` differ by the sign `-(q + q⁻¹)`, which is `-1` for
  `q = e^{πi/3}`: the associativity constraint is the non-trivial 3-cocycle of the group of order
  two; the endomorphisms of the tensor powers of `V` are generated by the Temperley–Lieb
  elements.
* In the same case the category is rigid, and for every choice of duals: the twist is a ribbon
  structure; the trace that it defines is the quantum trace `Tr(f K)`; the dimension of `W_n`
  is the quantum integer `[n + 1]_q`; the trace of the double braiding of `W_{n+1}` with `V`, an
  entry of the S-matrix, is `[2 (n + 2)]_q`; the category is modular exactly when `q ^ ℓ ≠ 1`;
  the Gauss sums are `∑ s ^ (± n (n + 2)) [n + 1]_q ^ 2`.
* In the same case, forgetting the divided powers is an equivalence, of braided categories with
  twist, with the quotient of the category generated by `V` over `E`, `F`, `K`, and a morphism
  of tilting modules is negligible exactly when it is negligible among the maps commuting with
  `E`, `F`, `K`, that is, when it belongs to the negligible tensor ideal of the pivotal category
  that `V` generates.
* Over the complex numbers: for `q = e^{πi/ℓ}` the category is a fusion category with `ℓ - 1`
  simple objects, and it is modular; for `q = e^{πi/4}` and `s = e^{πi/8}` its central charge is
  `e^{2πi c/8}` with `c = 3/2 = (ℓ - 2) · 3 / ℓ`, the source's value, and for `s = e^{-πi/8}` it
  is the inverse; when `q ^ 2` is a primitive root of unity of order `ℓ ≥ 5` other than `6` and
  `10` it does not have property F; the case `ℓ = 5`.
-/

namespace QuantumSl2.Verlinde.Sanity

open CategoryTheory MonoidalCategory WeightModuleB QuantumGroup

universe u

variable {k : Type u} [Field k]

/-! ### The objects and the morphisms: tilting modules of Lusztig's form -/

/-- **The objects are tilting modules of Lusztig's form.** Every object `A` of the Verlinde
category is the class of a tilting module `A.as`, a weight module with divided powers; on it
`[r]! E^(r) = E ^ r` and `[r]! F^(r) = F ^ r` for all `r`. -/
theorem obj_divE_divF (s : kˣ) (A : VerlindeCat s) (r : ℕ) :
    (VerlindeCat.functor s).obj A.as = A ∧
      QuantumGroup.qFactorial (s ^ 2) r • A.as.obj.divE r = A.as.obj.obj.E ^ r ∧
      QuantumGroup.qFactorial (s ^ 2) r • A.as.obj.divF r = A.as.obj.obj.F ^ r :=
  ⟨rfl, A.as.property.isGenuine.1 r, A.as.property.isGenuine.2.1 r⟩

/-- On the tilting module `A.as` of an object `A` the divided powers `E^(r)` and `F^(r)` raise
and lower the weights by `2 r`. -/
theorem wt_eq_of_obj_divE_divF_ne_zero (s : kˣ) (A : VerlindeCat s) (r : ℕ) (i j : A.as.obj.obj.ι) :
    (A.as.obj.divE r i j ≠ 0 → A.as.obj.obj.wt i = A.as.obj.obj.wt j + 2 * r) ∧
      (A.as.obj.divF r i j ≠ 0 → A.as.obj.obj.wt i = A.as.obj.obj.wt j - 2 * r) :=
  ⟨A.as.property.isGenuine.2.2.1 r i j, A.as.property.isGenuine.2.2.2 r i j⟩

/-- **The coproduct of the divided powers.** The tensor product of two objects is the class of
the tensor product of the tilting modules, on which the divided powers act by
`Δ E^(r) = ∑ q ^ (a b) E^(a) ⊗ E^(b) K ^ a` and `Δ F^(r) = ∑ q ^ (a b) F^(a) K ^ (-b) ⊗ F^(b)`,
the sums over `a + b = r`. -/
theorem tensor_divE_divF (s : kˣ) (A B : VerlindeCat s) (r : ℕ) :
    (A ⊗ B).as = A.as ⊗ B.as ∧
      (A ⊗ B).as.obj.divE r = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal r,
        ((s ^ 2 : kˣ) : k) ^ (p.1 * p.2) • Matrix.kroneckerMap (· * ·) (A.as.obj.divE p.1)
          (B.as.obj.divE p.2 * B.as.obj.obj.K ^ p.1) ∧
      (A ⊗ B).as.obj.divF r = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal r,
        ((s ^ 2 : kˣ) : k) ^ (p.1 * p.2) • Matrix.kroneckerMap (· * ·)
          (A.as.obj.divF p.1 * A.as.obj.obj.Kinv ^ p.2) (B.as.obj.divF p.2) :=
  ⟨rfl, rfl, rfl⟩

/-- The fundamental object is the class of the two-dimensional module `V` with `E^(1) = E`,
`F^(1) = F` and `E^(r) = F^(r) = 0` for `r ≥ 2`; the unit object is the class of the
one-dimensional module of weight `0`. -/
theorem fundamental_divE_divF (s : kˣ) (r : ℕ) :
    (VerlindeCat.fundamental s).as.obj.obj = stdModule (s ^ 2) ∧
      (VerlindeCat.fundamental s).as.obj.divE r =
        (if r = 0 then 1 else if r = 1 then (stdModule (s ^ 2)).E else 0) ∧
      (VerlindeCat.fundamental s).as.obj.divF r =
        (if r = 0 then 1 else if r = 1 then (stdModule (s ^ 2)).F else 0) ∧
      (𝟙_ (VerlindeCat s)).as.obj.obj = 𝟙_ (WeightModuleB (s ^ 2)) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **A value of the coproduct of the divided powers.** On `V ⊗ V` the divided power `E^(2)`
sends `v₁ ⊗ v₁` to `v₀ ⊗ v₀` and the other basis vectors to `0`, and `F^(2)` sends `v₀ ⊗ v₀` to
`v₁ ⊗ v₁` and the other basis vectors to `0`, for every `q`: this is `E ^ 2 / [2]` where
`[2] = q + q⁻¹` is not zero, and it does not vanish where `[2] = 0`. -/
theorem divE_divF_two_fundamental_tensor_fundamental_apply (s : kˣ) (i j a b : Fin 2) :
    (VerlindeCat.fundamental s ⊗ VerlindeCat.fundamental s).as.obj.divE 2 (i, j) (a, b) =
        (if i = 0 ∧ j = 0 ∧ a = 1 ∧ b = 1 then 1 else 0) ∧
      (VerlindeCat.fundamental s ⊗ VerlindeCat.fundamental s).as.obj.divF 2 (i, j) (a, b) =
        (if i = 1 ∧ j = 1 ∧ a = 0 ∧ b = 0 then 1 else 0) := by
  constructor
  · have h := congrFun (congrFun (LusztigModule.tensorDivE_std_two (s ^ 2)) (i, j)) (a, b)
    have h2 := LusztigModule.stdModule_E_kronecker_E_mul_K_apply (s ^ 2) i j a b
    refine h.trans ?_
    rw [Matrix.smul_apply]
    refine (congrArg (fun x => ((s ^ 2 : kˣ) : k) • x) h2).trans ?_
    split_ifs <;> simp
  · have h := congrFun (congrFun (LusztigModule.tensorDivF_std_two (s ^ 2)) (i, j)) (a, b)
    have h2 := LusztigModule.stdModule_F_mul_Kinv_kronecker_F_apply (s ^ 2) i j a b
    refine h.trans ?_
    rw [Matrix.smul_apply]
    refine (congrArg (fun x => ((s ^ 2 : kˣ) : k) • x) h2).trans ?_
    split_ifs <;> simp

/-- **The divided powers are not determined by `E`, `F`, `K`.** For every `q` the divided power
`E^(n)` does not vanish on the `n`-th tensor power of the fundamental object (while
`[n]! E^(n) = E ^ n` vanishes there when `[n]! = 0`). -/
theorem divE_tensorPow_fundamental_ne_zero (s : kˣ) (n : ℕ) :
    (BraidRep.tensorPow (VerlindeCat.fundamental s) n).as.obj.divE n ≠ 0 :=
  VerlindeCat.divE_tensorPow_fundamental_ne_zero s n

/-- **Not every family of matrices is a family of divided powers.** No object of the Verlinde
category is the class of the fundamental module over `E`, `F`, `K` with `E^(0) = F^(0) = 1` and
`E^(r) = F^(r) = 0` for all `r ≥ 1`: on a tilting module `E^(1)` is `E`. -/
theorem as_obj_ne_mk_stdModule (s : kˣ) (A : VerlindeCat s) :
    A.as.obj ≠ LusztigModule.mk (stdModule (s ^ 2)) (fun r => if r = 0 then 1 else 0)
      (fun r => if r = 0 then 1 else 0) := by
  have key : ∀ X : LusztigModule (s ^ 2), X.IsGenuine →
      X ≠ LusztigModule.mk (stdModule (s ^ 2)) (fun r => if r = 0 then 1 else 0)
        (fun r => if r = 0 then 1 else 0) := by
    rintro X hX rfl
    have h1 : (QuantumGroup.qFactorial (s ^ 2) 1 • (0 : Matrix (Fin 2) (Fin 2) k)) 0 1 =
        ((stdModule (s ^ 2)).E ^ 1) (0 : Fin 2) (1 : Fin 2) :=
      congrFun (congrFun (hX.1 1) (0 : Fin 2)) (1 : Fin 2)
    rw [pow_one] at h1
    simp [stdModule] at h1
  exact key _ A.as.property.isGenuine

/-- **The morphisms commute with the divided powers.** Every morphism of the Verlinde category
is the class of a morphism `f` of tilting modules, a matrix that commutes with `E`, `F`, `K` and
with all the divided powers `E^(r)`, `F^(r)`. -/
theorem exists_functor_map_eq (s : kˣ) {X Y : TiltingCat (s ^ 2)}
    (φ : (VerlindeCat.functor s).obj X ⟶ (VerlindeCat.functor s).obj Y) :
    ∃ f : X ⟶ Y, (VerlindeCat.functor s).map f = φ ∧
      ∀ r, f.hom.1.1 * X.obj.divE r = Y.obj.divE r * f.hom.1.1 ∧
        f.hom.1.1 * X.obj.divF r = Y.obj.divF r * f.hom.1.1 := by
  obtain ⟨f, rfl⟩ := VerlindeCat.functor_map_surjective X Y φ
  exact ⟨f, rfl, f.hom.2⟩

/-- **Not every map commuting with `E`, `F`, `K` is a morphism of tilting modules.** At
`q ^ 2 = -1` some object of the Verlinde category is the class of a tilting module `A.as` with an
endomorphism `φ` of the underlying module over `E`, `F`, `K` that is not a morphism of tilting
modules: on `V ⊗ V ⊗ V` the projection onto the summand generated by `v₀ ⊗ v₀ ⊗ v₀` over `E`,
`F`, `K` does not commute with `E^(3)`. -/
theorem exists_hom_ne (s : kˣ) (hs : (s : k) ^ 4 = -1) :
    ∃ (A : VerlindeCat s) (φ : A.as.obj.obj ⟶ A.as.obj.obj), ∀ f : A.as ⟶ A.as, f.hom.1 ≠ φ := by
  obtain ⟨φ, hφ⟩ := LusztigModule.exists_hom_mul_divE_ne s hs
  refine ⟨(VerlindeCat.functor s).obj ⟨BraidRep.tensorPow (LusztigModule.std (s ^ 2)) 3,
    isTilting_tensorPow (s ^ 2) 3⟩, φ, fun f hf => hφ ?_⟩
  rw [← hf]
  exact (f.hom.2 3).1

/-! ### The tilting modules by their filtrations -/

/-- The Weyl module `V_2` of Lusztig's form, with basis `v₀`, `v₁`, `v₂` of weights `2`, `0`, `-2`:
`E v₁ = [2] v₀`, `E v₂ = v₁`, `F v₀ = v₁`, `F v₁ = [2] v₂`, `E^(2) v₂ = v₀` and `F^(2) v₀ = v₂`. -/
noncomputable def weylTwo (q : kˣ) : LusztigModule q :=
  LusztigModule.mk
    { ι := Fin 3
      wt := ![2, 0, -2]
      E := !![0, QuantumGroup.qInt q 2, 0; 0, 0, 1; 0, 0, 0]
      F := !![0, 0, 0; 1, 0, 0; 0, QuantumGroup.qInt q 2, 0]
      E_wt := by
        intro i j h
        fin_cases i <;> fin_cases j <;> simp at h ⊢
      F_wt := by
        intro i j h
        fin_cases i <;> fin_cases j <;> simp at h ⊢
      comm := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [qInt_neg] }
    (fun r => if r = 0 then 1 else if r = 1 then !![0, QuantumGroup.qInt q 2, 0; 0, 0, 1; 0, 0, 0]
      else if r = 2 then !![0, 0, 1; 0, 0, 0; 0, 0, 0] else 0)
    (fun r => if r = 0 then 1 else if r = 1 then !![0, 0, 0; 1, 0, 0; 0, QuantumGroup.qInt q 2, 0]
      else if r = 2 then !![0, 0, 0; 0, 0, 0; 1, 0, 0] else 0)

/-- `weylTwo q` consists of the matrices of the Weyl module of highest weight `2` of Lusztig's
form. -/
theorem isRealization_weylTwo (q : kˣ) : LusztigModule.IsRealization (weylTwo q)
    (Tilting.rankOneWeyl (CartanDatum.typeA 1) q 2) (LusztigModule.weylBasis q 2) where
  toMatrix_E r := by
    refine Matrix.ext fun (i j : Fin 3) =>
      (LusztigModule.toMatrix_weylBasis_E q 2 r i j).trans ?_
    change _ = (if r = 0 then (1 : Matrix (Fin 3) (Fin 3) k) else if r = 1 then
      !![0, QuantumGroup.qInt q 2, 0; 0, 0, 1; 0, 0, 0]
      else if r = 2 then !![0, 0, 1; 0, 0, 0; 0, 0, 0] else 0) i j
    rcases r with _ | _ | _ | r
    · fin_cases i <;> fin_cases j <;> simp
    · fin_cases i <;> fin_cases j <;> simp [qBinomial_one_right]
    · fin_cases i <;> fin_cases j <;> simp
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      rfl
  toMatrix_F r := by
    refine Matrix.ext fun (i j : Fin 3) =>
      (LusztigModule.toMatrix_weylBasis_F q 2 r i j).trans ?_
    change _ = (if r = 0 then (1 : Matrix (Fin 3) (Fin 3) k) else if r = 1 then
      !![0, 0, 0; 1, 0, 0; 0, QuantumGroup.qInt q 2, 0]
      else if r = 2 then !![0, 0, 0; 0, 0, 0; 1, 0, 0] else 0) i j
    rcases r with _ | _ | _ | r
    · fin_cases i <;> fin_cases j <;> simp
    · fin_cases i <;> fin_cases j <;> simp [qBinomial_one_right]
    · fin_cases i <;> fin_cases j <;> simp
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      rfl
  divE_one := rfl
  divF_one := rfl
  mem_weightSpace (i : Fin 3) := by
    have e : (![2, 0, -2] : Fin 3 → ℤ) i = ((2 : ℕ) : ℤ) - 2 * ((i : ℕ) : ℤ) := by
      fin_cases i <;> rfl
    change LusztigModule.weylBasis q 2 i ∈
      RestrictedUq.weightSpace _ fun _ => (![2, 0, -2] : Fin 3 → ℤ) i
    rw [e]
    exact LusztigModule.weylBasis_mem_weightSpace q 2 i

section Filtrations

variable [CharZero k] (q : kˣ)

/-- **The tilting modules are the modules with a Weyl filtration and a dual Weyl filtration.**
Over a field of characteristic zero and for every `q`, a weight module `X` with divided powers is
a direct summand of a finite direct sum of tensor powers of the fundamental module if and only if
its matrices are those of a representation of Lusztig's form of quantum `sl₂`, the restricted
quantum group of type `A₁`, on the coordinate space of `X`, the basis vectors have the weights of
`X`, and the representation has a Weyl filtration and a dual Weyl filtration. -/
theorem isTilting_iff_filtrations (X : LusztigModule q) :
    IsTilting q X ↔
      ∃ ρ : RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) k q →ₐ[k]
          Module.End k (X.obj.ι → k),
        (∀ r, LinearMap.toMatrix' (ρ (RestrictedUq.E _ k q 0 r)) = X.divE r ∧
          LinearMap.toMatrix' (ρ (RestrictedUq.F _ k q 0 r)) = X.divF r) ∧
        X.divE 1 = X.obj.E ∧ X.divF 1 = X.obj.F ∧
        (∀ i, Pi.single i 1 ∈ RestrictedUq.weightSpace ρ fun _ => X.obj.wt i) ∧
        letI : Module (RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) k q)
          (X.obj.ι → k) := Module.compHom _ ρ.toRingHom
        Tilting.HasWeylFiltration (CartanDatum.typeA 1) k q (X.obj.ι → k) ∧
          Tilting.HasDualWeylFiltration (CartanDatum.typeA 1) k q (X.obj.ι → k) := by
  rw [isTilting_iff_exists_rep]
  refine exists_congr fun ρ => ⟨fun ⟨h, h'⟩ => ⟨fun r => ?_, h.divE_one, h.divF_one, fun i => ?_,
    h'⟩, fun ⟨h1, h2, h3, h4, h5⟩ => ⟨⟨fun r => (h1 r).1, fun r => (h1 r).2, h2, h3, fun i => ?_⟩,
      h5⟩⟩
  · rw [← h.toMatrix_E, ← h.toMatrix_F]
    exact ⟨rfl, rfl⟩
  · have := h.mem_weightSpace i
    rwa [Pi.basisFun_apply] at this
  · rw [Pi.basisFun_apply]
    exact h4 i

/-- **A tilting module.** For every `q`, also where `q ^ 2 = -1`, the tensor square `V ⊗ V` of the
fundamental module is a module of Lusztig's form with a Weyl filtration and a dual Weyl
filtration. -/
theorem exists_filtrations_std_tensor_std :
    ∃ ρ : RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) k q →ₐ[k]
        Module.End k (Fin 2 × Fin 2 → k),
      (∀ r, LinearMap.toMatrix' (ρ (RestrictedUq.E _ k q 0 r)) =
          (LusztigModule.std q ⊗ LusztigModule.std q).divE r ∧
        LinearMap.toMatrix' (ρ (RestrictedUq.F _ k q 0 r)) =
          (LusztigModule.std q ⊗ LusztigModule.std q).divF r) ∧
      letI : Module (RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) k q)
        (Fin 2 × Fin 2 → k) := Module.compHom _ ρ.toRingHom
      Tilting.HasWeylFiltration (CartanDatum.typeA 1) k q (Fin 2 × Fin 2 → k) ∧
        Tilting.HasDualWeylFiltration (CartanDatum.typeA 1) k q (Fin 2 × Fin 2 → k) := by
  obtain ⟨ρ, h1, -, -, -, h5⟩ :=
    (isTilting_iff_filtrations q _).1 (isTilting_std.tensor (isTilting_std (q := q)))
  exact ⟨ρ, h1, h5⟩

/-- **A module with a Weyl filtration that is not a tilting module.** At `q ^ 2 = -1` the Weyl
module `V_2` of Lusztig's form is not a tilting module: it has no dual Weyl filtration. -/
theorem not_isTilting_weylTwo (hq : (q : k) ^ 2 = -1) : ¬ IsTilting q (weylTwo q) := by
  rw [(isRealization_weylTwo q).isTilting_iff]
  rintro ⟨-, h⟩
  refine Tilting.not_isTilting_weylModule_two (CartanDatum.typeA 1) k q
    (fun _ => ((2 : ℕ) : ℤ)) rfl ?_ h
  have e : q ^ (CartanDatum.typeA 1).d default = q := pow_one q
  rw [e, hq]

end Filtrations

/-! ### The category of the quantum group of type `A₁` -/

section QuantumGroup

variable [CharZero k] (s : kˣ)

/-- **The category of the quantum group of type `A₁`, as a monoidal category.** Over a field of
characteristic zero and for every `s`, the Verlinde category is equivalent, as a linear monoidal
category, to the category of the tilting modules of the restricted quantum group of type `A₁` at
`q = s ^ 2` modulo the negligible morphisms. -/
theorem isTensorEquivalent_quantumGroupCategory :
    TensorCat.IsTensorEquivalent k (VerlindeCat s)
      (Tilting.quantumGroupCategory (k := k) (CartanDatum.typeA 1) (s ^ 2)) :=
  FurtherTheorems.VerlindeTilting.isTensorEquivalent_quantumGroupCategory s

/-- **The category of the quantum group of type `A₁`, as a ribbon category.** Over a field of
characteristic zero and for every `s`, the Verlinde category with its braiding and twist is ribbon
equivalent to the category of the quantum group of type `A₁` at `q = s ^ 2`, where `2` is the index
of connection, with every braiding and twist `θ` that are those of the R-matrix. -/
theorem isRibbonEquivalent_quantumGroupCategory
    [BraidedCategory (Tilting.quantumGroupCategory (k := k) (CartanDatum.typeA 1)
      (s ^ (CartanDatum.typeA 1).index))]
    [RightRigidCategory (Tilting.quantumGroupCategory (k := k) (CartanDatum.typeA 1)
      (s ^ (CartanDatum.typeA 1).index))]
    {θ : 𝟭 (Tilting.quantumGroupCategory (k := k) (CartanDatum.typeA 1)
        (s ^ (CartanDatum.typeA 1).index)) ≅
      𝟭 (Tilting.quantumGroupCategory (k := k) (CartanDatum.typeA 1)
        (s ^ (CartanDatum.typeA 1).index))}
    (hθ : Tilting.quantumGroupCategory.IsRMatrixRibbon (CartanDatum.typeA 1) s θ) :
    TensorCat.IsRibbonEquivalent k (VerlindeCat.twist s) θ :=
  FurtherTheorems.VerlindeTilting.isRibbonEquivalent_quantumGroupCategory hθ

end QuantumGroup

/-! ### The braiding and the twist -/

/-- The braiding of the tilting modules is the R-matrix braiding of the underlying weight
modules. -/
theorem toFundamental_map_braiding (s : kˣ) (X Y : TiltingCat (s ^ 2)) :
    (TiltingCat.toFundamental (s ^ 2)).map (β_ X Y).hom =
      (β_ ((TiltingCat.toFundamental (s ^ 2)).obj X)
        ((TiltingCat.toFundamental (s ^ 2)).obj Y)).hom :=
  rfl

/-- The braiding of the fundamental tilting module with itself multiplies `v₀ ⊗ v₀` by `s`. -/
theorem braiding_fundamental_apply_zero (s : kˣ) :
    (β_ (TiltingCat.fundamental (s ^ 2)) (TiltingCat.fundamental (s ^ 2))).hom.hom.1.1
      ((0 : Fin 2), (0 : Fin 2)) ((0 : Fin 2), (0 : Fin 2)) = (s : k) :=
  (braidingMatrix_stdModule_apply s 0 0 0 0).trans (by simp)

/-- All sixteen entries of the braiding `c` of the fundamental tilting module with itself in the
basis `vᵢ ⊗ vⱼ`: `c (v₀ ⊗ v₀) = s v₀ ⊗ v₀`, `c (v₁ ⊗ v₁) = s v₁ ⊗ v₁`,
`c (v₀ ⊗ v₁) = s⁻¹ v₁ ⊗ v₀` and `c (v₁ ⊗ v₀) = s⁻¹ v₀ ⊗ v₁ + s⁻¹ (q - q⁻¹) v₁ ⊗ v₀`. -/
theorem braiding_fundamental_apply (s : kˣ) (i j a b : Fin 2) :
    (β_ (TiltingCat.fundamental (s ^ 2)) (TiltingCat.fundamental (s ^ 2))).hom.hom.1.1
        (i, j) (a, b) =
      if i = b ∧ j = a then (if i = j then (s : k) else (s : k)⁻¹)
      else if i = 1 ∧ j = 0 ∧ a = 1 ∧ b = 0 then
        (s : k)⁻¹ * ((s : k) ^ 2 - ((s : k) ^ 2)⁻¹) else 0 :=
  TiltingCat.braiding_fundamental_apply s i j a b

/-- The braiding of the fundamental object has the form `s + s⁻¹ U` of the Kauffman bracket,
where `U` is the cap followed by the cup. -/
theorem braiding_fundamental (s : kˣ) :
    (β_ (VerlindeCat.fundamental s) (VerlindeCat.fundamental s)).hom =
      (s : k) • 𝟙 (VerlindeCat.fundamental s ⊗ VerlindeCat.fundamental s) +
        (s : k)⁻¹ • (VerlindeCat.cap s ≫ VerlindeCat.cup s) :=
  VerlindeCat.braiding_fundamental s

/-- The skein relation: for the braiding `c` of the fundamental object with itself,
`s c - s⁻¹ c⁻¹ = (q - q⁻¹) id`, `q = s ^ 2`. -/
theorem braiding_fundamental_skein (s : kˣ) :
    (s : k) • (β_ (VerlindeCat.fundamental s) (VerlindeCat.fundamental s)).hom -
      (s : k)⁻¹ • (β_ (VerlindeCat.fundamental s) (VerlindeCat.fundamental s)).inv =
      ((s : k) ^ 2 - ((s : k) ^ 2)⁻¹) •
        𝟙 (VerlindeCat.fundamental s ⊗ VerlindeCat.fundamental s) :=
  VerlindeCat.braiding_fundamental_skein s

/-- **The braiding at a cube root of unity.** When `q ^ 2 = s ^ 4` is a primitive cube root of
unity, so that `ℓ = 3` and `V ⊗ V ≅ 𝟙`, the braiding of the fundamental object with itself is the
scalar `-s⁻³`: only the eigenvalue of the invariant vector survives. -/
theorem braiding_fundamental_of_three (s : kˣ) (h : (s : k) ^ 8 + (s : k) ^ 4 + 1 = 0) :
    (β_ (VerlindeCat.fundamental s) (VerlindeCat.fundamental s)).hom =
      (-((s : k)⁻¹) ^ 3) • 𝟙 (VerlindeCat.fundamental s ⊗ VerlindeCat.fundamental s) :=
  VerlindeCat.braiding_fundamental_of_three s h

/-- For `s = e^{πi/6}`, so that `q = e^{πi/3}` and `ℓ = 3`, the braiding of the non-trivial simple
object of `C(sl₂, q, 3)` with itself is the scalar `i`. -/
theorem braiding_fundamental_of_eq_exp (s : ℂˣ)
    (hs : (s : ℂ) = Complex.exp (2 * Real.pi * Complex.I / 12)) :
    (β_ (VerlindeCat.fundamental s) (VerlindeCat.fundamental s)).hom =
      Complex.I • 𝟙 (VerlindeCat.fundamental s ⊗ VerlindeCat.fundamental s) :=
  VerlindeCat.braiding_fundamental_of_eq_exp s hs

/-- **The twist is a balancing of the braiding**, for every `s`. -/
theorem isTwist_twist (s : kˣ) : TensorCat.IsTwist (VerlindeCat.twist (k := k) s) :=
  VerlindeCat.isTwist_twist s

/-- The twist of the fundamental object is the scalar `s ^ 3 = q ^ (3 / 2)`. -/
theorem twist_hom_app_fundamental (s : kˣ) :
    (VerlindeCat.twist s).hom.app (VerlindeCat.fundamental s) =
      (s : k) ^ 3 • 𝟙 (VerlindeCat.fundamental s) :=
  VerlindeCat.twist_hom_app_fundamental s

/-- **The twists of the Weyl objects.** On the class `W_n` of the Weyl module `V_n` with its
divided powers the twist is the scalar `s ^ (n (n + 2)) = q ^ (n (n + 2) / 2)`. -/
theorem twist_hom_app_weyl (s : kˣ) (n : ℕ)
    (h : IsTilting (s ^ 2) (LusztigModule.weyl (s ^ 2) n)) :
    (VerlindeCat.twist s).hom.app
        ((VerlindeCat.functor s).obj ⟨LusztigModule.weyl (s ^ 2) n, h⟩) =
      (s : k) ^ (n * (n + 2)) •
        𝟙 ((VerlindeCat.functor s).obj ⟨LusztigModule.weyl (s ^ 2) n, h⟩) :=
  VerlindeCat.twist_hom_app_functor_obj_weyl s h

/-- **The twist at the inverse parameter.** The Verlinde category of the square root `s⁻¹` of
`q⁻¹` has the inverse twists `s ^ (-n (n + 2))` on `W_n`. -/
theorem twist_inv_hom_app_weyl (s : kˣ) (n : ℕ)
    (h : IsTilting (s⁻¹ ^ 2) (LusztigModule.weyl (s⁻¹ ^ 2) n)) :
    (VerlindeCat.twist s⁻¹).hom.app
        ((VerlindeCat.functor s⁻¹).obj ⟨LusztigModule.weyl (s⁻¹ ^ 2) n, h⟩) =
      ((s : k) ^ (n * (n + 2)))⁻¹ •
        𝟙 ((VerlindeCat.functor s⁻¹).obj ⟨LusztigModule.weyl (s⁻¹ ^ 2) n, h⟩) :=
  VerlindeCat.twist_inv_hom_app_functor_obj_weyl s h

/-- **The exponent of the twist is forced by the braiding.** Every balancing `θ` of the braiding
of the Verlinde category satisfies `θ_V ∘ θ_V = s ^ 6 = q ^ 3` on `V`: by the balancing axiom on
`V ⊗ V`, read against the cap, which the braiding multiplies by `-s⁻³`. -/
theorem app_fundamental_comp_self_of_isTwist (s : kˣ)
    (θ : 𝟭 (VerlindeCat s) ≅ 𝟭 (VerlindeCat s)) (hθ : TensorCat.IsTwist θ) :
    θ.hom.app (VerlindeCat.fundamental s) ≫ θ.hom.app (VerlindeCat.fundamental s) =
      (s : k) ^ 6 • 𝟙 (VerlindeCat.fundamental s) :=
  VerlindeCat.app_fundamental_comp_self_of_isTwist s θ hθ

/-- No balancing of this braiding takes the value `q ^ (-3 / 2)` on `V`, for either square root
`s` or `-s` of `q`: it is not a scalar `c` with `c ^ 2 = q⁻³` there, when `s ^ 12 ≠ 1` and `V` is
not zero. -/
theorem app_fundamental_ne_of_sq_eq_inv (s : kˣ) (h12 : (s : k) ^ 12 ≠ 1)
    (hs : (s : k) ^ 4 ≠ -1) (θ : 𝟭 (VerlindeCat s) ≅ 𝟭 (VerlindeCat s))
    (hθ : TensorCat.IsTwist θ) (c : k) (hc : c ^ 2 = ((s : k) ^ 6)⁻¹) :
    θ.hom.app (VerlindeCat.fundamental s) ≠ c • 𝟙 (VerlindeCat.fundamental s) :=
  VerlindeCat.app_fundamental_ne_of_sq_eq_inv s h12 hs θ hθ c hc

/-! ### The quotient by the negligible morphisms -/

/-- **The quotient functor kills exactly the negligible morphisms**: those `f : X ⟶ Y` of tilting
modules for which the quantum trace `Tr(g f K)` vanishes for every morphism `g : Y ⟶ X` of
tilting modules. -/
theorem functor_map_eq_zero_iff (s : kˣ) {X Y : TiltingCat (s ^ 2)} (f : X ⟶ Y) :
    (VerlindeCat.functor s).map f = 0 ↔
      ∀ g : Y ⟶ X, Matrix.trace ((f ≫ g).hom.1.1 * X.obj.obj.K) = 0 :=
  VerlindeCat.functor_map_eq_zero_iff f

/-- The unit object of the Verlinde category is not zero. -/
theorem id_unit_ne_zero (s : kˣ) : 𝟙 (𝟙_ (VerlindeCat s)) ≠ 0 :=
  VerlindeCat.id_tensorUnit_ne_zero s

/-- Every endomorphism of the unit object of the Verlinde category is a scalar. -/
theorem end_unit (s : kˣ) (f : 𝟙_ (VerlindeCat s) ⟶ 𝟙_ (VerlindeCat s)) :
    ∃ c : k, f = c • 𝟙 (𝟙_ (VerlindeCat s)) :=
  VerlindeCat.end_tensorUnit s f

/-- The fundamental object is a zero object exactly when `s ^ 4 = -1`, that is, when its quantum
dimension `q + q⁻¹` vanishes. -/
theorem isZero_fundamental_iff (s : kˣ) :
    Limits.IsZero (VerlindeCat.fundamental s) ↔ (s : k) ^ 4 = -1 :=
  ⟨fun h => by
    by_contra hs
    exact VerlindeCat.id_fundamental_ne_zero s hs ((Limits.IsZero.iff_id_eq_zero _).1 h),
    VerlindeCat.isZero_fundamental s⟩

/-- Every endomorphism of the fundamental object is a scalar. -/
theorem end_fundamental (s : kˣ)
    (f : VerlindeCat.fundamental s ⟶ VerlindeCat.fundamental s) :
    ∃ c : k, f = c • 𝟙 (VerlindeCat.fundamental s) :=
  VerlindeCat.end_fundamental s f

/-- The fundamental object is simple when its quantum dimension `q + q⁻¹` does not vanish, that
is, when `s ^ 4 ≠ -1`. -/
theorem simple_fundamental (s : kˣ) (hs : (s : k) ^ 4 ≠ -1) :
    Simple (VerlindeCat.fundamental s) :=
  VerlindeCat.simple_fundamental s hs

/-- The loop value: the cup followed by the cap of the fundamental object is `-(q + q⁻¹)`. -/
theorem cup_comp_cap (s : kˣ) :
    VerlindeCat.cup s ≫ VerlindeCat.cap s =
      (-((s : k) ^ 2) - (s : k)⁻¹ ^ 2) • 𝟙 (𝟙_ (VerlindeCat s)) :=
  VerlindeCat.cup_comp_cap s

/-- There is no non-zero morphism from the unit object to the fundamental object. -/
theorem hom_unit_fundamental_eq_zero (s : kˣ)
    (f : 𝟙_ (VerlindeCat s) ⟶ VerlindeCat.fundamental s) : f = 0 :=
  VerlindeCat.hom_unit_fundamental_eq_zero s f

/-- The morphism spaces of the Verlinde category are finite-dimensional. -/
theorem finite_hom (s : kˣ) (A B : VerlindeCat s) : Module.Finite k (A ⟶ B) :=
  VerlindeCat.finite_hom s A B

/-! ### Duals, pivotal structure and ribbon laws, for every parameter -/

/-- **The duality passes to the classes.** The dual of an object is the class of the dual module:
the weights are negated and the divided powers act by the transposes of the antipodes
`(-1)^r q^{-r(r-1)} E^(r) K^{-r}` and `(-1)^r q^{r(r-1)} K^r F^(r)`. -/
theorem rightDual_wt_divE_divF (s : kˣ) (A : VerlindeCat s) (r : ℕ) :
    (Aᘁ).as.obj.obj.wt = (fun i => -A.as.obj.obj.wt i) ∧
      (Aᘁ).as.obj.divE r = (((-1) ^ r * (((s ^ 2)⁻¹ : kˣ) : k) ^ (r * (r - 1))) •
          (A.as.obj.divE r * A.as.obj.obj.Kinv ^ r)).transpose ∧
      (Aᘁ).as.obj.divF r = (((-1) ^ r * ((s ^ 2 : kˣ) : k) ^ (r * (r - 1))) •
          (A.as.obj.obj.K ^ r * A.as.obj.divF r)).transpose :=
  ⟨rfl, rfl, rfl⟩

/-- **The antipode.** On the module of every object `∑ h₁ S(h₂) = ε(h)` for `h = E^(r)` and for
`h = F^(r)`: the sums over `a + b = r` of `q^{ab} E^(a) K^{-a} S E^(b)` and of
`q^{ab} F^(a) K^{-b} S F^(b)` vanish for `r > 0`. -/
theorem sum_antipode_eq_zero (s : kˣ) (A : VerlindeCat s) (r : ℕ) (hr : r ≠ 0) :
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal r, ((s ^ 2 : kˣ) : k) ^ (p.1 * p.2) •
        (A.as.obj.divE p.1 * A.as.obj.obj.Kinv ^ p.1 *
          (((-1) ^ p.2 * (((s ^ 2)⁻¹ : kˣ) : k) ^ (p.2 * (p.2 - 1))) •
            (A.as.obj.divE p.2 * A.as.obj.obj.Kinv ^ p.2)))) = 0 ∧
      (∑ p ∈ Finset.HasAntidiagonal.antidiagonal r, ((s ^ 2 : kˣ) : k) ^ (p.1 * p.2) •
        (A.as.obj.divF p.1 * A.as.obj.obj.Kinv ^ p.2 *
          (((-1) ^ p.2 * ((s ^ 2 : kˣ) : k) ^ (p.2 * (p.2 - 1))) •
            (A.as.obj.obj.K ^ p.2 * A.as.obj.divF p.2)))) = 0 :=
  ⟨(A.as.property.isAntipodal.sumE r).trans (if_neg hr),
    (A.as.property.isAntipodal.sumF r).trans (if_neg hr)⟩

/-- **A ribbon category.** For every unit `s` the twist `θ` is a balancing of the braiding and
satisfies `(θ_X)^* = θ_{X^*}` for the duals of the Verlinde category. -/
theorem isRibbon_twist_of_any (s : kˣ) : TensorCat.IsRibbon (VerlindeCat.twist s) :=
  (VerlindeCat s).2.2.2.2

/-- The trace that braiding, twist and duals of the tilting modules define is `Tr(f K)`. -/
theorem ribbonTrace_tilting_twist (s : kˣ) {X : TiltingCat (s ^ 2)} (f : X ⟶ X) :
    TensorCat.ribbonTrace (TiltingCat.twist s) f =
      Matrix.trace (f.hom.1.1 * X.obj.obj.K) • 𝟙 (𝟙_ (TiltingCat (s ^ 2))) := by
  apply TensorCat.eq_smul_id_unit_of_map (TiltingCat.toFundamental (s ^ 2))
  rw [← TensorCat.ribbonTrace_map (θ' := FundamentalCat.twist s)
      (TiltingCat.toFundamental (s ^ 2)) (fun _ => rfl), FundamentalCat.twist,
    TensorCat.ribbonTrace_eq_rightTrace, TensorCat.rightTrace_twistedPairing_pivotalTwist,
    FundamentalCat.rightTrace_eq_qTrace]
  rfl

/-- **The pivotal structure passes to the classes.** For every unit `s` the trace that braiding,
twist and duals of the Verlinde category define sends the class of an endomorphism `f` to the
quantum trace `Tr(f K)`. -/
theorem ribbonTrace_twist_functor_map_of_any (s : kˣ) {X : TiltingCat (s ^ 2)} (f : X ⟶ X) :
    TensorCat.ribbonTrace (VerlindeCat.twist s) ((VerlindeCat.functor s).map f) =
      Matrix.trace (f.hom.1.1 * X.obj.obj.K) • 𝟙 (𝟙_ (VerlindeCat s)) := by
  have h : (tiltingNegligibleIdeal s).quotientFunctor.map
      (TensorCat.ribbonTrace (TiltingCat.twist s) f) =
      TensorCat.ribbonTrace (VerlindeCat.twist s) ((VerlindeCat.functor s).map f) := by
    simp only [TensorCat.ribbonTrace, TensorCat.drinfeldMorphism, quantumTraceB, Functor.map_comp]
    rfl
  rw [← h, ribbonTrace_tilting_twist, Functor.map_smul]
  exact congrArg _ ((tiltingNegligibleIdeal s).quotientFunctor.map_id _)

/-! ### At a root of unity: the simple objects and the fusion rules -/

section RootOfUnity

variable (s : kˣ) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hs : IsPrimitiveRoot ((s : k) ^ 4) ℓ)

include hℓ hs in
/-- **`C(sl₂, q, ℓ)` is a fusion category.** -/
theorem isFusion : TensorCat.IsFusion k (VerlindeCat s) :=
  VerlindeCat.isFusion hℓ hs

include hℓ hs in
/-- The Weyl modules `V_0, …, V_{ℓ-1}` with the divided powers `E ^ r / [r]!`, `F ^ r / [r]!`
are tilting modules; their classes are the first `ℓ` members `W_0, …, W_{ℓ-1}` of the sequence
`VerlindeCat.weylSeq`. -/
theorem weylSeq_eq {n : ℕ} (hn : n < ℓ) :
    ∃ h : IsTilting (s ^ 2) (LusztigModule.weyl (s ^ 2) n),
      VerlindeCat.weylSeq hℓ hs n =
        (VerlindeCat.functor s).obj ⟨LusztigModule.weyl (s ^ 2) n, h⟩ :=
  ⟨QuantumSl2.isTilting_weyl hℓ hs hn, VerlindeCat.weylSeq_eq hℓ hs hn _⟩

/-- `W_0` is the unit object and `W_1` is the fundamental object. -/
theorem nonempty_weylSeq_zero_one_iso :
    Nonempty (VerlindeCat.weylSeq hℓ hs 0 ≅ 𝟙_ (VerlindeCat s)) ∧
      Nonempty (VerlindeCat.fundamental s ≅ VerlindeCat.weylSeq hℓ hs 1) :=
  ⟨VerlindeCat.nonempty_weylSeq_zero_iso hℓ hs,
    VerlindeCat.nonempty_fundamental_iso_weylSeq_one hℓ hs⟩

/-- **The simple objects.** The objects `W_0, …, W_{ℓ-2}` are simple. -/
theorem simple_weylSeq (n : ℕ) (hn : n + 1 < ℓ) : Simple (VerlindeCat.weylSeq hℓ hs n) :=
  VerlindeCat.simple_weylSeq hℓ hs n hn

/-- For `n < ℓ` the object `W_n` is a zero object exactly for `n = ℓ - 1`: the Steinberg module,
whose quantum dimension `[ℓ]_q` vanishes, is negligible. -/
theorem isZero_weylSeq_iff {n : ℕ} (hn : n < ℓ) :
    Limits.IsZero (VerlindeCat.weylSeq hℓ hs n) ↔ n + 1 = ℓ :=
  VerlindeCat.isZero_weylSeq_iff hℓ hs hn

/-- The objects `W_0, …, W_{ℓ-2}` are pairwise non-isomorphic. -/
theorem eq_of_nonempty_weylSeq_iso (m n : ℕ) (hm : m + 1 < ℓ) (hn : n + 1 < ℓ)
    (h : Nonempty (VerlindeCat.weylSeq hℓ hs m ≅ VerlindeCat.weylSeq hℓ hs n)) : m = n :=
  VerlindeCat.eq_of_nonempty_weylSeq_iso hℓ hs m n hm hn h

/-- Every simple object is isomorphic to one of `W_0, …, W_{ℓ-2}`. -/
theorem exists_weylSeq_iso_of_simple (X : VerlindeCat s) (hX : Simple X) :
    ∃ n, n + 1 < ℓ ∧ Nonempty (X ≅ VerlindeCat.weylSeq hℓ hs n) :=
  VerlindeCat.exists_weylSeq_iso_of_simple hℓ hs X hX

/-- Every endomorphism of `W_n` is a scalar. -/
theorem end_weylSeq (n : ℕ) (f : VerlindeCat.weylSeq hℓ hs n ⟶ VerlindeCat.weylSeq hℓ hs n) :
    ∃ c : k, f = c • 𝟙 (VerlindeCat.weylSeq hℓ hs n) :=
  VerlindeCat.end_weylSeq hℓ hs n f

/-- There are no non-zero morphisms from `W_n` to `W_m` for `n ≠ m`, `n, m < ℓ`. -/
theorem hom_weylSeq_eq_zero {n m : ℕ} (hnm : n ≠ m) (hn : n < ℓ) (hm : m < ℓ)
    (f : VerlindeCat.weylSeq hℓ hs n ⟶ VerlindeCat.weylSeq hℓ hs m) : f = 0 :=
  VerlindeCat.hom_weylSeq_eq_zero hℓ hs hnm hn hm f

/-- **Every object is a finite direct sum of `W_0, …, W_{ℓ-2}`**: its identity is a finite sum
of morphisms that factor through them. -/
theorem exists_sum_comp_eq_id (A : VerlindeCat s) :
    ∃ (J : Type) (_ : Fintype J) (n : J → ℕ) (u : ∀ j, A ⟶ VerlindeCat.weylSeq hℓ hs (n j))
      (v : ∀ j, VerlindeCat.weylSeq hℓ hs (n j) ⟶ A),
      (∀ j, n j + 1 < ℓ) ∧ ∑ j, u j ≫ v j = 𝟙 A :=
  VerlindeCat.exists_sum_comp_eq_id hℓ hs A

/-- **The fusion rule** `V ⊗ W_{n+1} ≅ W_{n+2} ⊕ W_n` for `n + 2 < ℓ`. -/
theorem nonempty_fundamental_tensor_weylSeq_iso {n : ℕ} (hn : n + 2 < ℓ) :
    Nonempty (VerlindeCat.fundamental s ⊗ VerlindeCat.weylSeq hℓ hs (n + 1) ≅
      VerlindeCat.weylSeq hℓ hs (n + 2) ⊞ VerlindeCat.weylSeq hℓ hs n) :=
  VerlindeCat.nonempty_fundamental_tensor_weylSeq_iso hℓ hs hn

/-- **The truncated fusion rule** `V ⊗ W_{ℓ-2} ≅ W_{ℓ-3}`: the Steinberg summand `W_{ℓ-1}` of
the tensor product is negligible (the source's example `V_1 ⊗ V_k = V_{k-1}`, `k = ℓ - 2`). -/
theorem nonempty_fundamental_tensor_weylSeq_iso_of_add_three_eq {n : ℕ} (hn : n + 3 = ℓ) :
    Nonempty (VerlindeCat.fundamental s ⊗ VerlindeCat.weylSeq hℓ hs (n + 1) ≅
      VerlindeCat.weylSeq hℓ hs n) :=
  VerlindeCat.nonempty_fundamental_tensor_weylSeq_iso_of_add_three_eq hℓ hs hn

/-- **The last simple object is invertible.** For `ℓ = m + 2`, tensoring with `W_m` reverses the
sequence of the simple objects: `W_m ⊗ W_j ≅ W_i` for `i + j = m`, and in particular
`W_m ⊗ W_m ≅ 𝟙` (the source's `V_k ⊗ V_k = 1`, `k = ℓ - 2`). -/
theorem nonempty_weylSeq_tensor_weylSeq_iso_of_add_eq {m i j : ℕ} (hm : m + 2 = ℓ)
    (hij : i + j = m) :
    Nonempty (VerlindeCat.weylSeq hℓ hs m ⊗ VerlindeCat.weylSeq hℓ hs j ≅
        VerlindeCat.weylSeq hℓ hs i) ∧
      Nonempty (VerlindeCat.weylSeq hℓ hs m ⊗ VerlindeCat.weylSeq hℓ hs m ≅
        𝟙_ (VerlindeCat s)) :=
  ⟨VerlindeCat.nonempty_weylSeq_tensor_weylSeq_iso_of_add_eq hℓ hs hm j i hij,
    VerlindeCat.nonempty_weylSeq_tensor_self_iso_unit hℓ hs hm⟩

/-- **The Ising fusion rules.** For `ℓ = 4` the simple objects are `𝟙`, `σ = V` and `ψ = W_2`,
and `σ ⊗ σ ≅ ψ ⊕ 𝟙`, `σ ⊗ ψ ≅ σ`, `ψ ⊗ ψ ≅ 𝟙`: the category `C_2(q)` of the source has the
fusion rules of the Ising categories. -/
theorem nonempty_tensor_iso_of_four (h4 : IsPrimitiveRoot ((s : k) ^ 4) 4) :
    Nonempty (VerlindeCat.fundamental s ⊗ VerlindeCat.fundamental s ≅
        VerlindeCat.weylSeq (by decide : 2 ≤ 4) h4 2 ⊞ 𝟙_ (VerlindeCat s)) ∧
      Nonempty (VerlindeCat.fundamental s ⊗ VerlindeCat.weylSeq (by decide : 2 ≤ 4) h4 2 ≅
        VerlindeCat.fundamental s) ∧
      Nonempty (VerlindeCat.weylSeq (by decide : 2 ≤ 4) h4 2 ⊗
        VerlindeCat.weylSeq (by decide : 2 ≤ 4) h4 2 ≅ 𝟙_ (VerlindeCat s)) := by
  have h2 : 2 ≤ 4 := by decide
  obtain ⟨e0⟩ := VerlindeCat.nonempty_weylSeq_zero_iso h2 h4
  obtain ⟨e1⟩ := VerlindeCat.nonempty_fundamental_iso_weylSeq_one h2 h4
  obtain ⟨f⟩ := VerlindeCat.nonempty_fundamental_tensor_weylSeq_iso h2 h4 (n := 0) (by omega)
  obtain ⟨t⟩ := VerlindeCat.nonempty_fundamental_tensor_weylSeq_iso_of_add_three_eq h2 h4
    (n := 1) rfl
  exact ⟨⟨whiskerLeftIso _ e1 ≪≫ f ≪≫ Limits.biprod.mapIso (Iso.refl _) e0⟩, ⟨t ≪≫ e1.symm⟩,
    VerlindeCat.nonempty_weylSeq_tensor_self_iso_unit h2 h4 rfl⟩

/-- **The Yang–Lee fusion rule.** For `ℓ = 5`, in the category `C_3(q)` of the source, the simple
object `X = W_2` satisfies `X ⊗ X ≅ X ⊕ 𝟙`: the objects `𝟙` and `X` have the fusion rule of the
Yang–Lee categories. -/
theorem nonempty_weylSeq_two_tensor_self_iso_of_five (h5 : IsPrimitiveRoot ((s : k) ^ 4) 5) :
    Nonempty (VerlindeCat.weylSeq (by decide : 2 ≤ 5) h5 2 ⊗
        VerlindeCat.weylSeq (by decide : 2 ≤ 5) h5 2 ≅
      VerlindeCat.weylSeq (by decide : 2 ≤ 5) h5 2 ⊞ 𝟙_ (VerlindeCat s)) :=
  VerlindeCat.nonempty_weylSeq_two_tensor_self_iso_of_five _ h5

include hℓ hs in
/-- **The rank.** `C(sl₂, q, ℓ)` has `ℓ - 1` isomorphism classes of simple objects. -/
theorem rank_eq : TensorCat.rank (VerlindeCat s) = ℓ - 1 :=
  VerlindeCat.rank_eq hℓ hs

/-- The Frobenius–Perron dimension of `W_n`, `n < ℓ`, is `sin ((n + 1) π / ℓ) / sin (π / ℓ)`,
the quantum integer `[n + 1]` at `q = e^{πi/ℓ}`. -/
theorem FPdim_weylSeq {n : ℕ} (hn : n < ℓ) :
    TensorCat.FPdim (VerlindeCat.weylSeq hℓ hs n) =
      Real.sin ((n + 1 : ℕ) * Real.pi / ℓ) / Real.sin (Real.pi / ℓ) :=
  VerlindeCat.FPdim_weylSeq hℓ hs hn

include hℓ hs in
/-- The Frobenius–Perron dimension of the fundamental object is `2 cos (π / ℓ)`. -/
theorem FPdim_fundamental :
    TensorCat.FPdim (VerlindeCat.fundamental s) = 2 * Real.cos (Real.pi / ℓ) :=
  VerlindeCat.FPdim_fundamental hℓ hs

/-- `C(sl₂, e^{πi/8})` has `7` simple objects: for `s = e^{πi/16}`, so that `q = e^{πi/8}` and
`q ^ 2` is a primitive eighth root of unity, the rank is `7`. -/
theorem rank_eq_seven :
    TensorCat.rank (VerlindeCat (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / 32))
      (Complex.exp_ne_zero _))) = 7 :=
  VerlindeCat.rank_eq_seven

/-- For `ℓ = 4` the fundamental object has Frobenius–Perron dimension `√2`. -/
theorem FPdim_fundamental_of_four (h4 : IsPrimitiveRoot ((s : k) ^ 4) 4) :
    TensorCat.FPdim (VerlindeCat.fundamental s) = √2 :=
  VerlindeCat.FPdim_fundamental_of_four h4

/-- For `ℓ = 6` the fundamental object has Frobenius–Perron dimension `√3`. -/
theorem FPdim_fundamental_of_six (h6 : IsPrimitiveRoot ((s : k) ^ 4) 6) :
    TensorCat.FPdim (VerlindeCat.fundamental s) = √3 :=
  VerlindeCat.FPdim_fundamental_of_six h6

include hℓ hs in
/-- **The Frobenius–Perron dimension of `C(sl₂, q, ℓ)`** is `ℓ / (2 sin² (π / ℓ))`. -/
theorem FPdimCat_eq [IsAlgClosed k] [TensorCat.IsFusion k (VerlindeCat s)] :
    TensorCat.FPdimCat k (VerlindeCat s) = ℓ / (2 * Real.sin (Real.pi / ℓ) ^ 2) :=
  VerlindeCat.FPdimCat_eq hℓ hs

include hℓ hs in
/-- **`C(sl₂, q, ℓ)` is weakly integral exactly for `ℓ = 2, 3, 4, 6`.** -/
theorem isWeaklyIntegral_iff [IsAlgClosed k] :
    TensorCat.IsWeaklyIntegral k (VerlindeCat s) ↔ ℓ ∈ ({2, 3, 4, 6} : Set ℕ) :=
  VerlindeCat.isWeaklyIntegral_iff hℓ hs

/-- When `q ^ 2 = s ^ 4` is a primitive cube root of unity, the fundamental object `V` satisfies
`V ⊗ V ≅ 𝟙`: the three-dimensional summand of the tensor square has quantum dimension
`[3]_q = 0` and is negligible, which is the fusion rule `V_1 ⊗ V_1 = V_0` of `C(sl₂, q, 3)`. -/
theorem nonempty_fundamental_tensor_fundamental_iso_unit
    (h : (s : k) ^ 8 + (s : k) ^ 4 + 1 = 0) :
    Nonempty (VerlindeCat.fundamental s ⊗ VerlindeCat.fundamental s ≅ 𝟙_ (VerlindeCat s)) :=
  VerlindeCat.nonempty_fundamental_tensor_fundamental_iso_unit s h

/-- **The associativity constraint of `C(sl₂, q, 3)`.** When `q ^ 2 = s ^ 4` is a primitive cube
root of unity, the cap `V ⊗ V ⟶ 𝟙` of the fundamental object is an isomorphism, and the two
contractions `(V ⊗ V) ⊗ V ⟶ V`, of the first two factors and of the last two, differ by the sign
`-(q + q⁻¹)`. -/
theorem cap_whiskerRight_of_three (h : (s : k) ^ 8 + (s : k) ^ 4 + 1 = 0) :
    IsIso (VerlindeCat.cap s) ∧ ((s : k) ^ 2 + ((s : k) ^ 2)⁻¹) ^ 2 = 1 ∧
      VerlindeCat.cap s ▷ VerlindeCat.fundamental s ≫ (λ_ (VerlindeCat.fundamental s)).hom =
        (-((s : k) ^ 2 + ((s : k) ^ 2)⁻¹)) •
          ((α_ (VerlindeCat.fundamental s) (VerlindeCat.fundamental s)
              (VerlindeCat.fundamental s)).hom ≫
            VerlindeCat.fundamental s ◁ VerlindeCat.cap s ≫
              (ρ_ (VerlindeCat.fundamental s)).hom) :=
  ⟨VerlindeCat.isIso_cap_of_three s h, VerlindeCat.sq_add_inv_sq_of_three s h,
    VerlindeCat.cap_whiskerRight_of_three s h⟩

/-- For `s = e^{πi/6}`, so that `q = e^{πi/3}` and `ℓ = 3`, the sign is `-1`, for the contractions
along any morphism `f : V ⊗ V ⟶ 𝟙`, in particular along every isomorphism: the associativity
constraint of the group `{𝟙, V}` of order two of invertible objects of `C(sl₂, q, 3)` is the
non-trivial 3-cocycle. -/
theorem whiskerRight_of_eq_exp (s : ℂˣ)
    (hs : (s : ℂ) = Complex.exp (2 * Real.pi * Complex.I / 12))
    (f : VerlindeCat.fundamental s ⊗ VerlindeCat.fundamental s ⟶ 𝟙_ (VerlindeCat s)) :
    f ▷ VerlindeCat.fundamental s ≫ (λ_ (VerlindeCat.fundamental s)).hom =
      -((α_ (VerlindeCat.fundamental s) (VerlindeCat.fundamental s)
          (VerlindeCat.fundamental s)).hom ≫
        VerlindeCat.fundamental s ◁ f ≫ (ρ_ (VerlindeCat.fundamental s)).hom) :=
  VerlindeCat.whiskerRight_of_eq_exp s hs f

include hℓ hs in
/-- **The endomorphisms of the tensor powers are generated by the Temperley–Lieb elements.** The
endomorphism algebra of every tensor power `V^{⊗(n+1)}` of the fundamental object is generated by
`U_1, …, U_n`, where `U_i` is the cap followed by the cup on the tensor factors `i`, `i + 1`. -/
theorem adjoin_range_tlEnd_eq_top (n : ℕ) :
    letI := VerlindeCat.exactPairing s
    Algebra.adjoin k (Set.range (BraidRep.tlEnd (VerlindeCat.fundamental s) n)) = ⊤ :=
  VerlindeCat.adjoin_range_tlEnd_eq_top hℓ hs n

/-! ### At a root of unity: duals, traces, the S-matrix, modularity -/

include hℓ hs in
/-- The Verlinde category is rigid. -/
theorem nonempty_rigidCategory : Nonempty (RigidCategory (VerlindeCat s)) := by
  obtain ⟨_⟩ := VerlindeCat.nonempty_rightRigidCategory hℓ hs
  exact ⟨BraidedCategory.rigidCategoryOfRightRigidCategory⟩

section Duals

variable [RightRigidCategory (VerlindeCat s)]

include hℓ hs in
/-- **The twist is a ribbon structure**, for every choice of duals. -/
theorem isRibbon_twist : TensorCat.IsRibbon (VerlindeCat.twist s) :=
  VerlindeCat.isRibbon_twist hℓ hs

include hℓ hs in
/-- **The trace of the twist is the quantum trace** `Tr(f K)`. -/
theorem ribbonTrace_twist_functor_map {X : TiltingCat (s ^ 2)} (f : X ⟶ X) :
    TensorCat.ribbonTrace (VerlindeCat.twist s) ((VerlindeCat.functor s).map f) =
      Matrix.trace (f.hom.1.1 * X.obj.obj.K) • 𝟙 (𝟙_ (VerlindeCat s)) :=
  VerlindeCat.ribbonTrace_twist_functor_map hℓ hs f

include hℓ hs in
/-- **The quantum dimensions**: the dimension of `W_n` is the quantum integer `[n + 1]_q`. -/
theorem ribbonDim_twist_weyl {n : ℕ} (h : IsTilting (s ^ 2) (LusztigModule.weyl (s ^ 2) n)) :
    TensorCat.ribbonDim (VerlindeCat.twist s)
        ((VerlindeCat.functor s).obj ⟨LusztigModule.weyl (s ^ 2) n, h⟩) =
      QuantumGroup.qInt (s ^ 2) ((n : ℤ) + 1) • 𝟙 (𝟙_ (VerlindeCat s)) :=
  VerlindeCat.ribbonDim_twist_functor_obj_weyl hℓ hs h

include hℓ hs in
/-- **An entry of the S-matrix**: the trace of the double braiding of `W_{n+1}` with the
fundamental object is `[2 (n + 2)]_q`, when `[n + 2]_q ≠ 0`. -/
theorem sPairing_twist_weyl_fundamental (n : ℕ)
    (h₀ : IsTilting (s ^ 2) (LusztigModule.weyl (s ^ 2) n))
    (h₁ : IsTilting (s ^ 2) (LusztigModule.weyl (s ^ 2) (n + 1)))
    (h₂ : IsTilting (s ^ 2) (LusztigModule.weyl (s ^ 2) (n + 2)))
    (hq : QuantumGroup.qInt (s ^ 2) ((n : ℤ) + 2) ≠ 0) :
    TensorCat.sPairing (VerlindeCat.twist s)
        ((VerlindeCat.functor s).obj ⟨LusztigModule.weyl (s ^ 2) (n + 1), h₁⟩)
        (VerlindeCat.fundamental s) =
      QuantumGroup.qInt (s ^ 2) (2 * (n : ℤ) + 4) • 𝟙 (𝟙_ (VerlindeCat s)) :=
  VerlindeCat.sPairing_twist_functor_obj_weyl_std hℓ hs n h₀ h₁ h₂ hq

include hℓ hs in
/-- **Modular exactly when `q ^ ℓ ≠ 1`**, as for `q = e^{πi/ℓ}`, where `q ^ ℓ = -1`. -/
theorem isModular_twist_iff :
    TensorCat.IsModular k (VerlindeCat.twist s) ↔ (s : k) ^ (2 * ℓ) ≠ 1 :=
  VerlindeCat.isModular_twist_iff hℓ hs

include hℓ hs in
/-- **The Gauss sums** `τ^± = ∑ θ_n ^ (± 1) dim(W_n) ^ 2`, over the simple objects `W_0, …,
W_{ℓ-2}`, are `∑ s ^ (± n (n + 2)) [n + 1]_q ^ 2`. -/
theorem gaussSum_twist (ε : ℤˣ) :
    TensorCat.gaussSum k (VerlindeCat.twist s) ε =
      ∑ i ∈ Finset.range (ℓ - 1),
        ((s : k) ^ (i * (i + 2))) ^ (ε : ℤ) * QuantumGroup.qInt (s ^ 2) ((i : ℤ) + 1) ^ 2 :=
  VerlindeCat.gaussSum_twist hℓ hs ε

end Duals

/-! ### At a root of unity: the comparison with the modules over `E`, `F`, `K` -/

include hℓ hs in
/-- **Forgetting the divided powers.** At a root of unity the Verlinde category is equivalent, as
a braided category with twist, to the quotient of the category generated by the fundamental
module over `E`, `F`, `K` by its negligible morphisms. -/
theorem isRibbonEquivalent [RightRigidCategory (VerlindeCat s)] :
    TensorCat.IsRibbonEquivalent k (VerlindeCat.twist s) (FundamentalQuotient.twist s) :=
  VerlindeCat.isRibbonEquivalent hℓ hs

include hℓ hs in
/-- At a root of unity a morphism of tilting modules is negligible among the morphisms of tilting
modules exactly when it is negligible among all maps commuting with `E`, `F`, `K`. -/
theorem functor_map_eq_zero_iff_toFundamentalQuotient {X Y : TiltingCat (s ^ 2)} (f : X ⟶ Y) :
    (VerlindeCat.functor s).map f = 0 ↔ (TiltingCat.toFundamentalQuotient s).map f = 0 :=
  ((tiltingNegligibleIdeal s).quotientFunctor_map_eq_zero_iff f).trans
    (TiltingCat.toFundamentalQuotient_map_eq_zero_iff hℓ hs f).symm

include hℓ hs in
/-- **The negligible tensor ideal of a pivotal category.** The category generated by `V` over
`E`, `F`, `K` is pivotal, the isomorphism from a module to its double dual being the action of
`K`.  At a root of unity the quotient functor kills a morphism of tilting modules exactly when
the underlying map belongs to the negligible tensor ideal of this pivotal category, the ideal of
the morphisms whose composites to endomorphisms all have trace zero. -/
theorem functor_map_eq_zero_iff_mem_negligible {X Y : TiltingCat (s ^ 2)} (f : X ⟶ Y) :
    (VerlindeCat.functor s).map f = 0 ↔
      (TiltingCat.toFundamental (s ^ 2)).map f ∈
        (TensorIdeal.negligible k (FundamentalCat (s ^ 2))).hom _ _ := by
  rw [← negligibleIdeal_eq_negligible]
  exact (functor_map_eq_zero_iff_toFundamentalQuotient s hℓ hs f).trans
    (TiltingCat.toFundamentalQuotient_map_eq_zero_iff_negligible f)

end RootOfUnity

/-! ### Over the complex numbers: modularity and property F -/

/-- **The source's category.** For `q = e^{πi/ℓ}`, with the square root `s = e^{πi/(2ℓ)}` and
`ℓ ≥ 2`, the Verlinde category is the fusion category `C(sl₂, q, ℓ)`, with `ℓ - 1` simple objects
up to isomorphism. -/
theorem isFusion_and_rank_eq_of_eq_exp (s : ℂˣ) {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (hs : (s : ℂ) = Complex.exp (2 * Real.pi * Complex.I / (4 * ℓ))) :
    TensorCat.IsFusion ℂ (VerlindeCat s) ∧ TensorCat.rank (VerlindeCat s) = ℓ - 1 := by
  have hℓ0 : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h4 : (s : ℂ) ^ 4 = Complex.exp (2 * Real.pi * Complex.I / ℓ) := by
    rw [hs, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have hω := Complex.isPrimitiveRoot_exp ℓ (by omega)
  rw [← h4] at hω
  exact ⟨VerlindeCat.isFusion hℓ hω, VerlindeCat.rank_eq hℓ hω⟩

/-- **The Verlinde modular category.** For `q = e^{πi/ℓ}`, with the square root
`s = e^{πi/(2ℓ)}` and `ℓ ≥ 2`, the category `C(sl₂, q, ℓ)` with its twist is a modular category,
for every choice of duals. -/
theorem isModular_twist_of_eq_exp (s : ℂˣ) {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (hs : (s : ℂ) = Complex.exp (2 * Real.pi * Complex.I / (4 * ℓ)))
    [RightRigidCategory (VerlindeCat s)] : TensorCat.IsModular ℂ (VerlindeCat.twist s) :=
  VerlindeCat.isModular_twist_of_eq_exp s hℓ hs

/-- **The central charge for `ℓ = 4`.** For `q = e^{πi/4}`, with the square root `s = e^{πi/8}`,
the central charge `τ^+ / √(dim C)` of `C(sl₂, q, 4)` is `e^{2πi c/8}` with `c = 3/2`: the
source's `c = (ℓ - h) dim(g) / ℓ` for `ℓ = 4`, `h = 2` and `dim(sl₂) = 3`. -/
theorem centralCharge_twist_of_eq_exp (s : ℂˣ) [RightRigidCategory (VerlindeCat s)]
    (hs : (s : ℂ) = Complex.exp (2 * Real.pi * Complex.I / 16)) :
    TensorCat.centralCharge (RingHom.id ℂ) (VerlindeCat.twist s) =
      Complex.exp (2 * Real.pi * Complex.I * (3 / 2) / 8) := by
  have h := VerlindeCat.centralCharge_twist_of_eq_exp (s := s) (a := 1) odd_one
    (by rw [hs, Nat.cast_one, mul_one])
  rw [h]
  congr 1
  push_cast
  ring

/-- For the inverse square root `s = e^{-πi/8}`, whose twists are `q ^ (-n (n + 2) / 2)` for
`q = e^{πi/4}`, the central charge is the inverse `e^{-2πi c/8}`, `c = 3/2`: the mirror image. -/
theorem centralCharge_twist_of_eq_exp_neg (s : ℂˣ) [RightRigidCategory (VerlindeCat s)]
    (hs : (s : ℂ) = Complex.exp (-(2 * Real.pi * Complex.I / 16))) :
    TensorCat.centralCharge (RingHom.id ℂ) (VerlindeCat.twist s) =
      Complex.exp (-(2 * Real.pi * Complex.I * (3 / 2) / 8)) := by
  have e : ∀ (x : ℂ) (n : ℕ), Complex.exp (x + n * (2 * Real.pi * Complex.I)) = Complex.exp x :=
    fun x n => by rw [Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  have h := VerlindeCat.centralCharge_twist_of_eq_exp (s := s) (a := 15) (by decide) (by
    rw [hs, ← e _ 1]
    congr 1
    push_cast
    ring)
  rw [h, ← e (-(2 * Real.pi * Complex.I * (3 / 2) / 8)) 3]
  congr 1
  push_cast
  ring

/-- **No property F for `ℓ = 5, 7, 8, 9, 11, 12, …`.** When `q ^ 2 = s ^ 4` is a primitive root
of unity of order `ℓ ≥ 5` other than `6` and `10`, the braid group on three strands has infinite
image on `Hom(V, V^{⊗3})` for the fundamental object `V`, so `C(sl₂, q, ℓ)` has neither property F
nor finite braid group images. -/
theorem not_hasPropertyF (s : ℂˣ) {ℓ : ℕ} (h5 : 5 ≤ ℓ) (h6 : ℓ ≠ 6) (h10 : ℓ ≠ 10)
    (hs : IsPrimitiveRoot ((s : ℂ) ^ 4) ℓ) :
    ¬ (Set.range (BraidRep.homRep ℂ (VerlindeCat.fundamental s)
        (VerlindeCat.fundamental s) 3)).Finite ∧
      ¬ PropertyF.HasPropertyF ℂ (VerlindeCat s) ∧
      ¬ PropertyF.HasFiniteBraidGroupImages (VerlindeCat s) :=
  ⟨VerlindeCat.not_finite_range_homRep_fundamental s h5 h6 h10 hs,
    VerlindeCat.not_hasPropertyF s h5 h6 h10 hs,
    VerlindeCat.not_hasFiniteBraidGroupImages s h5 h6 h10 hs⟩

/-- The Fibonacci case `ℓ = 5`: for `s = e^{πi/10}`, so that `q = e^{πi/5}` and `q ^ 2` is a
primitive fifth root of unity, `C(sl₂, q, 5)` does not have property F. -/
theorem not_hasPropertyF_five :
    ¬ PropertyF.HasPropertyF ℂ
      (VerlindeCat (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / 20))
        (Complex.exp_ne_zero _))) :=
  VerlindeCat.not_hasPropertyF_five

end QuantumSl2.Verlinde.Sanity
