import Canon.RingTheory.FormalGroup.FormalAModule.Frobenius
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.Data.Nat.Log
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Basic

noncomputable section

open MvPowerSeries

universe u v

namespace InfiniteDimFormalAModule

/-- `P(a, b)`: the `I`-tuple obtained by substituting `a` for `X` and `b` for `Y` in `P(X, Y)`.
See more: Hazewinkel, Formal Groups and Applications, (29.1.1).
Catalogue: ht-def-formal-a-module-3. -/
def subst₂ {B I τ : Type*} [CommRing B] (P : I → MvPowerSeries (Fin 2 × I) B)
    (a b : I → MvPowerSeries τ B) : I → MvPowerSeries τ B :=
  fun i ↦ (P i).subst fun p ↦ ![a, b] p.1 p.2

end InfiniteDimFormalAModule

open InfiniteDimFormalAModule in
/-- A (possibly infinite-dimensional) formal `A`-module over the `A`-algebra `B` with index set
`I`: a commutative formal group law `F(X, Y)` with index set `I` (9.6.2)–(9.6.5) with a ring
homomorphism `ρ_F : A → End_B(F)`, `a ↦ [a]_F(X)`, with `[a]_F(X)_i ≡ aX_i` modulo degree
`2`; `F` and every `[a]_F(X)` have compact support (9.6.3), (27.1.3). The source's standing
assumption that `A` is a discrete valuation ring is not needed to state the notion and is dropped.
See more: Hazewinkel, Formal Groups and Applications, (29.1.1).
Catalogue: ht-def-formal-a-module-3. -/
structure InfiniteDimFormalAModule (A B I : Type*) [CommRing A] [CommRing B] [Algebra A B] where
  /-- The components `F(i)(X, Y)`. -/
  law : I → MvPowerSeries (Fin 2 × I) B
  /-- `F(i)(X, Y) ≡ X_i + Y_i` modulo degree `2`. -/
  coeff_law (i : I) (e : Fin 2 × I →₀ ℕ) (he : e.degree < 2) :
    coeff e (law i) = coeff e (X (0, i) + X (1, i))
  /-- Each monomial occurs in only finitely many `F(i)` (9.6.3). -/
  hasSubst_law : HasSubst law
  /-- `F(F(X, Y), Z) = F(X, F(Y, Z))`, with `Z_j = X (2, j)`. -/
  assoc : subst₂ law (subst₂ law (fun i ↦ (X (0, i) : MvPowerSeries (Fin 3 × I) B))
      fun i ↦ X (1, i)) (fun i ↦ X (2, i)) =
    subst₂ law (fun i ↦ (X (0, i) : MvPowerSeries (Fin 3 × I) B))
      (subst₂ law (fun i ↦ X (1, i)) fun i ↦ X (2, i))
  /-- `F(Y, X) = F(X, Y)`. -/
  comm :
    subst₂ law (fun i ↦ (X (1, i) : MvPowerSeries (Fin 2 × I) B)) (fun i ↦ X (0, i)) = law
  /-- The endomorphisms `[a]_F(X) = ρ_F(a)(X)`. -/
  smul : A → I → MvPowerSeries I B
  /-- `[a]_F(0) = 0`. -/
  constantCoeff_smul (a : A) (i : I) : constantCoeff (smul a i) = 0
  /-- `[a]_F(X)` has compact support (27.1.3). -/
  hasSubst_smul (a : A) : HasSubst (smul a)
  /-- `[a]_F(F(X, Y)) = F([a]_F(X), [a]_F(Y))`. -/
  smul_map_add (a : A) : (fun i ↦ (smul a i).subst law) = subst₂ law
    (fun i ↦ (smul a i).subst fun j ↦ (X (0, j) : MvPowerSeries (Fin 2 × I) B))
    fun i ↦ (smul a i).subst fun j ↦ (X (1, j) : MvPowerSeries (Fin 2 × I) B)
  /-- `[a + b]_F(X) = F([a]_F(X), [b]_F(X))`. -/
  smul_add (a b : A) : smul (a + b) = subst₂ law (smul a) (smul b)
  /-- `[ab]_F(X) = [a]_F([b]_F(X))`. -/
  smul_mul (a b : A) : smul (a * b) = fun i ↦ (smul a i).subst (smul b)
  /-- `[1]_F(X) = X`. -/
  smul_one : smul 1 = X
  /-- `[a]_F(X)_i ≡ a X_i` modulo degree `2`. -/
  coeff_smul (a : A) (i : I) (e : I →₀ ℕ) (he : e.degree < 2) :
    coeff e (smul a i) = coeff e (C (algebraMap A B a) * X i)

namespace InfiniteDimFormalAModule

variable {A R : Type*} {I : Type v} [CommRing A] [CommRing R] [Algebra A R]

variable (A R I) in
/-- The additive formal `A`-module `F(X, Y) = X + Y`, `[a](X) = aX`, with index set `I`.
See more: Hazewinkel, Formal Groups and Applications, (29.1.1).
Catalogue: ht-def-formal-a-module-3. -/
def additive : InfiniteDimFormalAModule A R I := by
  have hX (k : Fin 2) : HasSubst fun i : I ↦ (X (k, i) : MvPowerSeries (Fin 2 × I) R) :=
    ⟨fun _ ↦ by simp only [constantCoeff_X, IsNilpotent.zero],
      fun d ↦ (HasSubst.X.coeff_zero d).preimage (Prod.mk_right_injective k).injOn⟩
  have hs {τ : Type v} (b : R) (s : I) (g : I → MvPowerSeries τ R) :
      (C b * X s : MvPowerSeries I R).subst g = C b * g s := by
    rw [← MvPolynomial.coe_C, ← MvPolynomial.coe_X, ← MvPolynomial.coe_mul, subst_coe]
    simp only [map_mul, MvPolynomial.algHom_C, algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, MvPolynomial.aeval_X]
  have ha {τ : Type v} (a b : I → MvPowerSeries τ R) :
      subst₂ (fun i ↦ X (0, i) + X (1, i)) a b = a + b := by
    funext i
    rw [subst₂, ← MvPolynomial.coe_X, ← MvPolynomial.coe_X, ← MvPolynomial.coe_add,
      subst_coe]
    simp only [Fin.isValue, map_add, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.add_apply]
  exact
  { law := fun i ↦ X (0, i) + X (1, i)
    coeff_law := fun _ _ _ ↦ rfl
    hasSubst_law := (hX 0).add (hX 1)
    assoc := by rw [ha, ha, ha, ha, add_assoc]
    comm := by rw [ha, add_comm]; rfl
    smul := fun a i ↦ C (algebraMap A R a) * X i
    constantCoeff_smul := fun _ _ ↦ by
      simp only [map_mul, constantCoeff_C, constantCoeff_X, mul_zero]
    hasSubst_smul := fun a ↦ ⟨fun _ ↦ by
      simp only [map_mul, constantCoeff_C, constantCoeff_X, mul_zero, IsNilpotent.zero],
      fun d ↦ (HasSubst.X.coeff_zero d).subset
        fun i hi h ↦ hi (by rw [coeff_C_mul, h, mul_zero])⟩
    smul_map_add := fun a ↦ by funext i; rw [hs, ha, Pi.add_apply, hs, hs, mul_add]
    smul_add := fun a b ↦ by funext i; simp only [ha, map_add, add_mul, Pi.add_apply]
    smul_mul := fun a b ↦ by funext i; rw [hs, map_mul, map_mul, mul_assoc]
    smul_one := by funext i; simp only [map_one, one_mul]
    coeff_smul := fun _ _ _ _ ↦ rfl }

/-- A curve `γ(t)` in `F` with coefficients in an `R`-algebra `B`: an `I`-tuple of power series
in `t` without constant terms and with compact support (27.1.3), an element of `𝒞(F; B)`.
See more: Hazewinkel, Formal Groups and Applications, (29.1.5).
Catalogue: ht-def-a-module-structure-on-the-group-of-curves-of-a-formal-a-modu. -/
@[ext]
structure Curve (M : InfiniteDimFormalAModule A R I) (B : Type*) [CommRing B] [Algebra R B] where
  /-- The components `γ_i(t)`. -/
  toFun : I → PowerSeries B
  /-- `γ(0) = 0`. -/
  constantCoeff_toFun (i : I) : PowerSeries.constantCoeff (toFun i) = 0
  /-- Compact support: each `tⁿ` occurs in finitely many `γ_i(t)`. -/
  hasSubst : HasSubst toFun

variable (M : InfiniteDimFormalAModule A R I) (B : Type*) [CommRing B] [Algebra R B]

/-- The zero curve of `𝒞(F; B)`.
See more: Hazewinkel, Formal Groups and Applications, (29.1.5).
Catalogue: ht-def-a-module-structure-on-the-group-of-curves-of-a-formal-a-modu. -/
instance : Zero (M.Curve B) := ⟨⟨fun _ ↦ 0, fun _ ↦ map_zero _, HasSubst.zero⟩⟩

/-- The group law `γ +_F δ = F(γ(t), δ(t))` of `𝒞(F; B)` (`F` pushed to `B`).
See more: Hazewinkel, Formal Groups and Applications, (29.1.5).
Catalogue: ht-def-a-module-structure-on-the-group-of-curves-of-a-formal-a-modu. -/
instance : Add (M.Curve B) where
  add γ δ := ⟨subst₂ (fun i ↦ map (algebraMap R B) (M.law i)) γ.toFun δ.toFun,
    fun i ↦ by
      have h : ∀ k, HasSubst (![γ.toFun, δ.toFun] k) :=
        Fin.forall_fin_two.2 ⟨γ.hasSubst, δ.hasSubst⟩
      have hp : HasSubst fun p : Fin 2 × I ↦ ![γ.toFun, δ.toFun] p.1 p.2 :=
        ⟨fun p ↦ (h p.1).const_coeff p.2, fun d ↦
          (Set.finite_iUnion fun k ↦ ((h k).coeff_zero d).image (Prod.mk k)).subset
            fun ⟨k, s⟩ hs ↦ Set.mem_iUnion.2 ⟨k, s, hs, rfl⟩⟩
      exact constantCoeff_subst_eq_zero hp
        (fun ⟨k, j⟩ ↦ by fin_cases k; exacts [γ.constantCoeff_toFun j, δ.constantCoeff_toFun j])
        (by rw [constantCoeff_map, ← coeff_zero_eq_constantCoeff_apply,
          M.coeff_law i 0 (by rw [map_zero]; exact two_pos), map_add, coeff_zero_X, coeff_zero_X,
          add_zero, map_zero]),
    by
      have h : ∀ k, HasSubst (![γ.toFun, δ.toFun] k) :=
        Fin.forall_fin_two.2 ⟨γ.hasSubst, δ.hasSubst⟩
      have hp : HasSubst fun p : Fin 2 × I ↦ ![γ.toFun, δ.toFun] p.1 p.2 :=
        ⟨fun p ↦ (h p.1).const_coeff p.2, fun d ↦
          (Set.finite_iUnion fun k ↦ ((h k).coeff_zero d).image (Prod.mk k)).subset
            fun ⟨k, s⟩ hs ↦ Set.mem_iUnion.2 ⟨k, s, hs, rfl⟩⟩
      have hc := (M.hasSubst_law.map (algebraMap R B)).comp hp
      simp only [substAlgHom_apply] at hc
      exact hc⟩

/-- The scalar action `a · γ(t) = [a]_F(γ(t))` of `A` on `𝒞(F; B)`.
See more: Hazewinkel, Formal Groups and Applications, (29.1.5).
Catalogue: ht-def-a-module-structure-on-the-group-of-curves-of-a-formal-a-modu. -/
instance : SMul A (M.Curve B) where
  smul a γ := ⟨fun i ↦ (map (algebraMap R B) (M.smul a i)).subst γ.toFun,
    fun i ↦ constantCoeff_subst_eq_zero γ.hasSubst γ.constantCoeff_toFun
      (by rw [constantCoeff_map, M.constantCoeff_smul, map_zero]),
    by
      have hc := ((M.hasSubst_smul a).map (algebraMap R B)).comp γ.hasSubst
      simp only [substAlgHom_apply] at hc
      exact hc⟩

/-- The inverse `-γ(t) = [-1]_F(γ(t))` in `𝒞(F; B)`.
See more: Hazewinkel, Formal Groups and Applications, (29.1.5).
Catalogue: ht-def-a-module-structure-on-the-group-of-curves-of-a-formal-a-modu. -/
instance : Neg (M.Curve B) := ⟨fun γ ↦ (-1 : A) • γ⟩

variable {M B}

/-- Unfolding `γ +_F δ`.
See more: Hazewinkel, Formal Groups and Applications, (29.1.5).
Catalogue: ht-def-a-module-structure-on-the-group-of-curves-of-a-formal-a-modu. -/
@[simp] theorem Curve.add_toFun (γ δ : M.Curve B) :
    (γ + δ).toFun = subst₂ (fun i ↦ map (algebraMap R B) (M.law i)) γ.toFun δ.toFun :=
  rfl

/-- Unfolding `a · γ`.
See more: Hazewinkel, Formal Groups and Applications, (29.1.5).
Catalogue: ht-def-a-module-structure-on-the-group-of-curves-of-a-formal-a-modu. -/
@[simp] theorem Curve.smul_toFun (a : A) (γ : M.Curve B) :
    (a • γ).toFun = fun i ↦ (map (algebraMap R B) (M.smul a i)).subst γ.toFun :=
  rfl

/-- The group `𝒞(F; B)` (commutative), with `-γ = [-1]_F(γ)`; the `ℕ`- and `ℤ`-multiples are
the `A`-multiples by the images of `n`.
See more: Hazewinkel, Formal Groups and Applications, (29.1.5).
Catalogue: ht-def-a-module-structure-on-the-group-of-curves-of-a-formal-a-modu. -/
instance : AddCommGroup (M.Curve B) := by
  have hX {κ : Type} (k : κ) : HasSubst fun i : I ↦ (X (k, i) : MvPowerSeries (κ × I) R) :=
    ⟨fun _ ↦ by simp only [constantCoeff_X, IsNilpotent.zero],
      fun d ↦ (HasSubst.X.coeff_zero d).preimage (Prod.mk_right_injective k).injOn⟩
  have hu {κ : Type} [Finite κ] {a : κ → I → PowerSeries B} (ha : ∀ k, HasSubst (a k)) :
      HasSubst fun p : κ × I ↦ a p.1 p.2 :=
    ⟨fun p ↦ (ha p.1).const_coeff p.2, fun d ↦
      (Set.finite_iUnion fun k ↦ ((ha k).coeff_zero d).image (Prod.mk k)).subset
        fun ⟨k, s⟩ h ↦ Set.mem_iUnion.2 ⟨k, s, h, rfl⟩⟩
  have hpR {T : Type v} {a b : I → MvPowerSeries T R} (ha : HasSubst a) (hb : HasSubst b) :
      HasSubst fun p : Fin 2 × I ↦ ![a, b] p.1 p.2 := by
    have h : ∀ k, HasSubst (![a, b] k) := Fin.forall_fin_two.2 ⟨ha, hb⟩
    exact ⟨fun p ↦ (h p.1).const_coeff p.2, fun d ↦
      (Set.finite_iUnion fun k ↦ ((h k).coeff_zero d).image (Prod.mk k)).subset
        fun ⟨k, s⟩ hs ↦ Set.mem_iUnion.2 ⟨k, s, hs, rfl⟩⟩
  have hpB {a b : I → PowerSeries B} (ha : HasSubst a) (hb : HasSubst b) :
      HasSubst fun p : Fin 2 × I ↦ ![a, b] p.1 p.2 :=
    hu (a := ![a, b]) (Fin.forall_fin_two.2 ⟨ha, hb⟩)
  have hsR {T : Type v} {a b : I → MvPowerSeries T R} (ha : HasSubst a) (hb : HasSubst b) :
      HasSubst (subst₂ M.law a b) := by
    have hc := M.hasSubst_law.comp (hpR ha hb)
    simp only [substAlgHom_apply] at hc
    exact hc
  have hm {T : Type v} {a b : I → MvPowerSeries T R} (ha : HasSubst a) (hb : HasSubst b)
      {c : T → PowerSeries B} (hc : HasSubst c) (i : I) :
      (map (algebraMap R B) (subst₂ M.law a b i)).subst c =
        subst₂ (fun j ↦ map (algebraMap R B) (M.law j))
          (fun j ↦ (map (algebraMap R B) (a j)).subst c)
          (fun j ↦ (map (algebraMap R B) (b j)).subst c) i := by
    have hab := hpR ha hb
    rw [subst₂, map_subst hab, subst_comp_subst_apply (hab.map _) hc, subst₂]
    congr 1
    funext ⟨k, j⟩
    fin_cases k <;> rfl
  have one_smul' (γ : M.Curve B) : (1 : A) • γ = γ :=
    Curve.ext (funext fun i ↦ by
      simp only [Curve.smul_toFun]
      rw [M.smul_one, map_X, subst_X γ.hasSubst])
  have mul_smul' (a b : A) (γ : M.Curve B) : (a * b) • γ = a • b • γ :=
    Curve.ext (funext fun i ↦ by
      simp only [Curve.smul_toFun]
      rw [congrFun (M.smul_mul a b) i, map_subst (M.hasSubst_smul b),
        subst_comp_subst_apply ((M.hasSubst_smul b).map _) γ.hasSubst])
  have add_smul' (a b : A) (γ : M.Curve B) : (a + b) • γ = a • γ + b • γ :=
    Curve.ext (funext fun i ↦ by
      simp only [Curve.smul_toFun]
      rw [congrFun (M.smul_add a b) i, hm (M.hasSubst_smul a) (M.hasSubst_smul b) γ.hasSubst]
      rfl)
  have add_assoc' (γ δ ε : M.Curve B) : γ + δ + ε = γ + (δ + ε) := by
    have ht := hu (a := ![γ.toFun, δ.toFun, ε.toFun])
      fun k ↦ by fin_cases k; exacts [γ.hasSubst, δ.hasSubst, ε.hasSubst]
    have hXt (k : Fin 3) (j : I) : (map (algebraMap R B) (X (k, j))).subst
        (fun p : Fin 3 × I ↦ ![γ.toFun, δ.toFun, ε.toFun] p.1 p.2) =
        ![γ.toFun, δ.toFun, ε.toFun] k j := by
      rw [map_X, subst_X ht]
    have h := congrArg (fun P ↦ fun i ↦ (map (algebraMap R B) (P i)).subst
      fun p : Fin 3 × I ↦ ![γ.toFun, δ.toFun, ε.toFun] p.1 p.2) M.assoc
    simp only [hm (hsR (hX 0) (hX 1)) (hX 2) ht, hm (hX 0) (hsR (hX 1) (hX 2)) ht,
      hm (hX 0) (hX 1) ht, hm (hX 1) (hX 2) ht, hXt] at h
    exact Curve.ext h
  have add_comm' (γ δ : M.Curve B) : γ + δ = δ + γ := by
    have hp := hpB γ.hasSubst δ.hasSubst
    have h := congrArg (fun P ↦ fun i ↦ (map (algebraMap R B) (P i)).subst
      fun p : Fin 2 × I ↦ ![γ.toFun, δ.toFun] p.1 p.2) M.comm
    simp only [hm (hX 1) (hX 0) hp, map_X, subst_X hp] at h
    exact Curve.ext h.symm
  have eq_zero_of_add_self {z : M.Curve B} (h : z + z = z) : z = 0 := by
    have hp := hpB z.hasSubst z.hasSubst
    refine Curve.ext (funext fun i ↦ PowerSeries.ext fun n ↦ ?_)
    induction n using Nat.strong_induction_on generalizing i with
    | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, z.constantCoeff_toFun]
      rfl
    · have hd (d : Fin 2 × I →₀ ℕ) (hd : 2 ≤ d.degree) :
          coeff (Finsupp.single () n) (d.prod fun p e ↦ ![z.toFun, z.toFun] p.1 p.2 ^ e) = 0 := by
        have hdvd : (PowerSeries.X ^ n) ^ d.degree ∣
            d.prod fun p e ↦ ![z.toFun, z.toFun] p.1 p.2 ^ e := by
          rw [Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum, Finsupp.prod]
          refine Finset.prod_dvd_prod_of_dvd _ _ fun p _ ↦ pow_dvd_pow_of_dvd ?_ _
          refine PowerSeries.X_pow_dvd_iff.2 fun m hm ↦ ?_
          obtain ⟨k, j⟩ := p
          fin_cases k <;> exact ih m hm j
        rw [← pow_mul] at hdvd
        exact PowerSeries.X_pow_dvd_iff.mp hdvd n (by nlinarith)
      have hc : PowerSeries.coeff n ((map (algebraMap R B) (M.law i)).subst
            fun p : Fin 2 × I ↦ ![z.toFun, z.toFun] p.1 p.2) =
          PowerSeries.coeff n ((X (0, i) + X (1, i) : MvPowerSeries (Fin 2 × I) B).subst
            fun p : Fin 2 × I ↦ ![z.toFun, z.toFun] p.1 p.2) := by
        change coeff (Finsupp.single () n) _ = coeff (Finsupp.single () n) _
        rw [coeff_subst hp, coeff_subst hp]
        refine finsum_congr fun d ↦ ?_
        rcases lt_or_ge d.degree 2 with hlt | hge
        · rw [coeff_map, M.coeff_law i d hlt, ← coeff_map, map_add, map_X, map_X]
        · rw [hd d hge, smul_zero, smul_zero]
      have h1 := congrArg (fun w : M.Curve B ↦ PowerSeries.coeff n (w.toFun i)) h
      simp only [Curve.add_toFun, subst₂] at h1
      rw [hc, subst_add hp, subst_X hp, subst_X hp, map_add] at h1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1
      change PowerSeries.coeff n (z.toFun i) = PowerSeries.coeff n 0
      rw [map_zero]
      linear_combination h1
  have zero_smul' (γ : M.Curve B) : (0 : A) • γ = 0 :=
    eq_zero_of_add_self (by rw [← add_smul', add_zero])
  have add_zero' (γ : M.Curve B) : γ + 0 = γ :=
    calc γ + 0 = (1 : A) • γ + (0 : A) • γ := by rw [one_smul', zero_smul']
      _ = γ := by rw [← add_smul', _root_.add_zero, one_smul']
  exact
  { add_assoc := add_assoc'
    zero_add := fun γ ↦ by rw [add_comm', add_zero']
    add_zero := add_zero'
    add_comm := add_comm'
    nsmul := fun n γ ↦ (n : A) • γ
    nsmul_zero := fun γ ↦ by
      change ((0 : ℕ) : A) • γ = 0
      rw [Nat.cast_zero, zero_smul']
    nsmul_succ := fun n γ ↦ by
      change ((n + 1 : ℕ) : A) • γ = (n : A) • γ + γ
      rw [Nat.cast_succ, add_smul', one_smul']
    zsmul := fun n γ ↦ (n : A) • γ
    zsmul_zero' := fun γ ↦ by
      change ((0 : ℤ) : A) • γ = 0
      rw [Int.cast_zero, zero_smul']
    zsmul_succ' := fun n γ ↦ by
      change ((n.succ : ℤ) : A) • γ = ((n : ℤ) : A) • γ + γ
      rw [Int.cast_natCast, Int.cast_natCast, Nat.cast_succ, add_smul', one_smul']
    zsmul_neg' := fun n γ ↦ by
      change ((Int.negSucc n : ℤ) : A) • γ = (-1 : A) • ((n.succ : ℤ) : A) • γ
      rw [← mul_smul', Int.cast_negSucc, Int.cast_natCast, neg_one_mul]
    neg_add_cancel := fun γ ↦ by
      change (-1 : A) • γ + γ = 0
      nth_rw 2 [← one_smul' γ]
      rw [← add_smul', neg_add_cancel, zero_smul'] }

/-- The `A`-module structure `a · γ(t) = [a]_F(γ(t))` on `𝒞(F; B)`.
See more: Hazewinkel, Formal Groups and Applications, (29.1.5).
Catalogue: ht-def-a-module-structure-on-the-group-of-curves-of-a-formal-a-modu. -/
instance : Module A (M.Curve B) := by
  have hX (k : Fin 2) : HasSubst fun i : I ↦ (X (k, i) : MvPowerSeries (Fin 2 × I) R) :=
    ⟨fun _ ↦ by simp only [constantCoeff_X, IsNilpotent.zero],
      fun d ↦ (HasSubst.X.coeff_zero d).preimage (Prod.mk_right_injective k).injOn⟩
  have hpR {T : Type v} {a b : I → MvPowerSeries T R} (ha : HasSubst a) (hb : HasSubst b) :
      HasSubst fun p : Fin 2 × I ↦ ![a, b] p.1 p.2 := by
    have h : ∀ k, HasSubst (![a, b] k) := Fin.forall_fin_two.2 ⟨ha, hb⟩
    exact ⟨fun p ↦ (h p.1).const_coeff p.2, fun d ↦
      (Set.finite_iUnion fun k ↦ ((h k).coeff_zero d).image (Prod.mk k)).subset
        fun ⟨k, s⟩ hs ↦ Set.mem_iUnion.2 ⟨k, s, hs, rfl⟩⟩
  have hpB {a b : I → PowerSeries B} (ha : HasSubst a) (hb : HasSubst b) :
      HasSubst fun p : Fin 2 × I ↦ ![a, b] p.1 p.2 := by
    have h : ∀ k, HasSubst (![a, b] k) := Fin.forall_fin_two.2 ⟨ha, hb⟩
    exact ⟨fun p ↦ (h p.1).const_coeff p.2, fun d ↦
      (Set.finite_iUnion fun k ↦ ((h k).coeff_zero d).image (Prod.mk k)).subset
        fun ⟨k, s⟩ hs ↦ Set.mem_iUnion.2 ⟨k, s, hs, rfl⟩⟩
  have hm {T : Type v} {a b : I → MvPowerSeries T R} (ha : HasSubst a) (hb : HasSubst b)
      {c : T → PowerSeries B} (hc : HasSubst c) (i : I) :
      (map (algebraMap R B) (subst₂ M.law a b i)).subst c =
        subst₂ (fun j ↦ map (algebraMap R B) (M.law j))
          (fun j ↦ (map (algebraMap R B) (a j)).subst c)
          (fun j ↦ (map (algebraMap R B) (b j)).subst c) i := by
    have hab := hpR ha hb
    rw [subst₂, map_subst hab, subst_comp_subst_apply (hab.map _) hc, subst₂]
    congr 1
    funext ⟨k, j⟩
    fin_cases k <;> rfl
  have hsX (a : A) (k : Fin 2) :
      HasSubst fun i ↦ (M.smul a i).subst fun j ↦ (X (k, j) : MvPowerSeries (Fin 2 × I) R) := by
    have hc := (M.hasSubst_smul a).comp (hX k)
    simp only [substAlgHom_apply] at hc
    exact hc
  have add_smul' (a b : A) (γ : M.Curve B) : (a + b) • γ = a • γ + b • γ :=
    Curve.ext (funext fun i ↦ by
      simp only [Curve.smul_toFun]
      rw [congrFun (M.smul_add a b) i, hm (M.hasSubst_smul a) (M.hasSubst_smul b) γ.hasSubst]
      rfl)
  have smul_add' (a : A) (γ δ : M.Curve B) : a • (γ + δ) = a • γ + a • δ := by
    have hp := hpB γ.hasSubst δ.hasSubst
    have hXp (k : Fin 2) (f : MvPowerSeries I R) :
        (map (algebraMap R B) (f.subst fun j ↦ (X (k, j) : MvPowerSeries (Fin 2 × I) R))).subst
          (fun p : Fin 2 × I ↦ ![γ.toFun, δ.toFun] p.1 p.2) =
        (map (algebraMap R B) f).subst (![γ.toFun, δ.toFun] k) := by
      rw [map_subst (hX k), subst_comp_subst_apply ((hX k).map _) hp]
      congr 1
      funext j
      rw [map_X, subst_X hp]
    refine Curve.ext (funext fun i ↦ ?_)
    simp only [Curve.smul_toFun, Curve.add_toFun]
    unfold subst₂
    rw [← subst_comp_subst_apply (M.hasSubst_law.map _) hp, ← map_subst M.hasSubst_law,
      congrFun (M.smul_map_add a) i, hm (hsX a 0) (hsX a 1) hp]
    simp only [hXp]
    rfl
  exact
  { one_smul := fun γ ↦ Curve.ext (funext fun i ↦ by
      simp only [Curve.smul_toFun]
      rw [M.smul_one, map_X, subst_X γ.hasSubst])
    mul_smul := fun a b γ ↦ Curve.ext (funext fun i ↦ by
      simp only [Curve.smul_toFun]
      rw [congrFun (M.smul_mul a b) i, map_subst (M.hasSubst_smul b),
        subst_comp_subst_apply ((M.hasSubst_smul b).map _) γ.hasSubst])
    smul_zero := fun a ↦ by
      have h := smul_add' a (0 : M.Curve B) 0
      rw [add_zero] at h
      exact left_eq_add.mp h
    smul_add := smul_add'
    add_smul := add_smul'
    zero_smul := fun γ ↦ by
      have h : (0 : A) • γ + (0 : A) • γ = (0 : A) • γ := by rw [← add_smul', add_zero]
      exact add_eq_left.mp h }

/-- The base change `ψ_* γ(t)` of a curve of `F` along an `R`-algebra map `ψ : B → B'`: `ψ`
applied to the coefficients of every `γ_i(t)`, the action of `𝒞(F; −)` on ring maps, with which
`e_q` commutes (`e_q ψ_* = ψ_* e_q`).
See more: Hazewinkel, Formal Groups and Applications, (29.1.8)-(29.1.16).
Catalogue: ht-con-q-typification. -/
def Curve.map {B' : Type*} [CommRing B'] [Algebra R B'] (ψ : B →ₐ[R] B') (γ : M.Curve B) :
    M.Curve B' where
  toFun i := PowerSeries.map ψ.toRingHom (γ.toFun i)
  constantCoeff_toFun i := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, γ.constantCoeff_toFun, map_zero]
  hasSubst := γ.hasSubst.map ψ.toRingHom

variable {J : Type*}

/-- A homomorphism `α(X) : F → G` of formal `A`-modules over `R` with index sets `I`, `J`: a
`J`-tuple of power series in `X_i, i ∈ I`, without constant terms and with compact support, with
`α(F(X, Y)) = G(α(X), α(Y))` and `α([a]_F(X)) = [a]_G(α(X))`.
See more: Hazewinkel, Formal Groups and Applications, Definition (29.1.19).
Catalogue: ht-def-category-of-formal-a-modules. -/
@[ext]
structure Hom (M : InfiniteDimFormalAModule A R I) (N : InfiniteDimFormalAModule A R J) where
  /-- The components `α_j(X)`. -/
  toFun : J → MvPowerSeries I R
  /-- `α(0) = 0`. -/
  constantCoeff_toFun (j : J) : constantCoeff (toFun j) = 0
  /-- Compact support (27.1.3). -/
  hasSubst : HasSubst toFun
  /-- `α(F(X, Y)) = G(α(X), α(Y))`. -/
  map_add : (fun j ↦ (toFun j).subst M.law) = subst₂ N.law
    (fun j ↦ (toFun j).subst fun i ↦ (X (0, i) : MvPowerSeries (Fin 2 × I) R))
    fun j ↦ (toFun j).subst fun i ↦ (X (1, i) : MvPowerSeries (Fin 2 × I) R)
  /-- `α([a]_F(X)) = [a]_G(α(X))`. -/
  map_smul (a : A) : (fun j ↦ (toFun j).subst (M.smul a)) = fun j ↦ (N.smul a j).subst toFun

/-- The pushforward `α_* γ(t) = α(γ(t))` of a curve of `F` along a homomorphism `α : F → G`,
the action of the functor `𝒞(−; B)` on morphisms.
See more: Hazewinkel, Formal Groups and Applications, Definition (29.1.20).
Catalogue: ht-def-q-typical-curves. -/
def Hom.mapCurve {N : InfiniteDimFormalAModule A R J} (α : Hom M N) (γ : M.Curve B) :
    N.Curve B where
  toFun j := (map (algebraMap R B) (α.toFun j)).subst γ.toFun
  constantCoeff_toFun j := constantCoeff_subst_eq_zero γ.hasSubst γ.constantCoeff_toFun
    (by rw [constantCoeff_map, α.constantCoeff_toFun, map_zero])
  hasSubst := by
    have hc := (α.hasSubst.map (algebraMap R B)).comp γ.hasSubst
    simp only [substAlgHom_apply] at hc
    exact hc

end InfiniteDimFormalAModule

variable (A R : Type*) [CommRing A] [CommRing R] [Algebra A R] in
/-- An object of `FG^A_R`: an index set `I` with a formal `A`-module over `R` with index set `I`.
See more: Hazewinkel, Formal Groups and Applications, Definition (29.1.19).
Catalogue: ht-def-category-of-formal-a-modules. -/
structure FormalAModuleCat where
  /-- The index set `I`. -/
  Idx : Type u
  /-- The formal `A`-module. -/
  toModule : InfiniteDimFormalAModule A R Idx

open InfiniteDimFormalAModule in
/-- The category `FG^A_R` of formal `A`-modules over `R`:
morphisms are homomorphisms of formal `A`-modules, `α ≫ β = β(α(X))`, identities `X`.
See more: Hazewinkel, Formal Groups and Applications, Definition (29.1.19).
Catalogue: ht-def-category-of-formal-a-modules. -/
instance {A R : Type*} [CommRing A] [CommRing R] [Algebra A R] :
    CategoryTheory.Category (FormalAModuleCat.{u} A R) where
  Hom M N := Hom M.toModule N.toModule
  id M := by
    have hX (k : Fin 2) :
        HasSubst fun i : M.Idx ↦ (X (k, i) : MvPowerSeries (Fin 2 × M.Idx) R) :=
      ⟨fun _ ↦ by simp only [constantCoeff_X, IsNilpotent.zero],
        fun d ↦ (HasSubst.X.coeff_zero d).preimage (Prod.mk_right_injective k).injOn⟩
    refine ⟨X, constantCoeff_X, HasSubst.X, ?_, fun a ↦ ?_⟩
    · funext j
      simp only [subst₂, subst_X M.toModule.hasSubst_law, subst_X (hX 0), subst_X (hX 1)]
      conv_lhs => rw [show M.toModule.law j = (M.toModule.law j).subst X from
        (congrFun subst_self _).symm]
      congr 1; funext ⟨k, i⟩; fin_cases k <;> rfl
    · funext j; rw [subst_X (M.toModule.hasSubst_smul a), subst_self]; rfl
  comp {M N P} α β := by
    have hX {T : Type u} (k : Fin 2) :
        HasSubst fun i : T ↦ (X (k, i) : MvPowerSeries (Fin 2 × T) R) :=
      ⟨fun _ ↦ by simp only [constantCoeff_X, IsNilpotent.zero],
        fun d ↦ (HasSubst.X.coeff_zero d).preimage (Prod.mk_right_injective k).injOn⟩
    have hp {S T : Type u} (a b : S → MvPowerSeries T R) (ha : HasSubst a) (hb : HasSubst b) :
        HasSubst fun p : Fin 2 × S ↦ ![a, b] p.1 p.2 := by
      have h : ∀ k, HasSubst (![a, b] k) := Fin.forall_fin_two.2 ⟨ha, hb⟩
      exact ⟨fun p ↦ (h p.1).const_coeff p.2, fun d ↦
        (Set.finite_iUnion fun k ↦ ((h k).coeff_zero d).image (Prod.mk k)).subset
          fun ⟨k, s⟩ hs ↦ Set.mem_iUnion.2 ⟨k, s, hs, rfl⟩⟩
    have hs {S T U : Type u} {a : S → MvPowerSeries T R} {b : T → MvPowerSeries U R}
        (ha : HasSubst a) (hb : HasSubst b) : HasSubst fun s ↦ (a s).subst b := by
      have hc := ha.comp hb
      simp only [substAlgHom_apply] at hc
      exact hc
    have hd {S T : Type u} {U V : InfiniteDimFormalAModule A R _}
        (γ : Hom (I := T) (J := S) U V) :=
      hp _ _ (hs γ.hasSubst (hX 0)) (hs γ.hasSubst (hX 1))
    refine ⟨fun k ↦ (β.toFun k).subst α.toFun,
      fun k ↦ constantCoeff_subst_eq_zero α.hasSubst α.constantCoeff_toFun
        (β.constantCoeff_toFun k),
      hs β.hasSubst α.hasSubst, ?_, fun a ↦ ?_⟩
    · funext k
      have hβ := congrFun β.map_add k
      rw [subst_comp_subst_apply α.hasSubst M.toModule.hasSubst_law, α.map_add]
      simp only [subst₂] at hβ
      unfold subst₂
      rw [← subst_comp_subst_apply N.toModule.hasSubst_law (hd α), hβ,
        subst_comp_subst_apply (hd β) (hd α)]
      congr 1; funext ⟨c, l⟩
      fin_cases c <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one] <;>
      rw [subst_comp_subst_apply (hX _) (hd α), subst_comp_subst_apply α.hasSubst (hX _)] <;>
      simp only [subst_X (hd α), Matrix.cons_val_zero, Matrix.cons_val_one]
    · funext k
      rw [subst_comp_subst_apply α.hasSubst (M.toModule.hasSubst_smul a), α.map_smul,
        ← subst_comp_subst_apply (N.toModule.hasSubst_smul a) α.hasSubst,
        congrFun (β.map_smul a) k, subst_comp_subst_apply β.hasSubst α.hasSubst]
  id_comp α := Hom.ext (by funext k; exact congrFun subst_self _)
  comp_id α := Hom.ext (by funext k; exact subst_X α.hasSubst k)
  assoc α β γ :=
    Hom.ext (by funext k; exact (subst_comp_subst_apply β.hasSubst α.hasSubst _).symm)

open InfiniteDimFormalAModule in
/-- An `m`-dimensional formal `A`-module (21.1.2) as a formal `A`-module with index set `Fin m`:
the law `F` and the `[a]_F` are kept; compact support is automatic for a finite index set.
See more: Hazewinkel, Formal Groups and Applications, (29.1.1).
Catalogue: ht-def-formal-a-module-3. -/
def MvFormalAModule.toInfiniteDimFormalAModule {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] {m : ℕ} (F : MvFormalAModule A B m) : InfiniteDimFormalAModule A B (Fin m) :=
  have hc (i : Fin m) (e : Fin 2 × Fin m →₀ ℕ) (he : e.degree < 2) :
      coeff e (F.law.toFun i) = coeff e (X (0, i) + X (1, i)) := by
    rw [← coeff_truncTotal (F.law.toFun i) he, F.law.truncTotal_two i, coeff_truncTotal _ he]
  { law := F.law.toFun
    coeff_law := hc
    hasSubst_law := hasSubst_of_constantCoeff_zero fun i ↦ by
      rw [← coeff_zero_eq_constantCoeff_apply, hc i 0 (by rw [map_zero]; exact two_pos),
        map_add, coeff_zero_X, coeff_zero_X, add_zero]
    assoc := F.law.assoc
    comm := F.comm.comm
    smul := F.smul
    constantCoeff_smul := F.constantCoeff_smul
    hasSubst_smul := fun a ↦ hasSubst_of_constantCoeff_zero (F.constantCoeff_smul a)
    smul_map_add := F.smul_map_add
    smul_add := F.smul_add
    smul_mul := F.smul_mul
    smul_one := F.smul_one
    coeff_smul := fun a i e he ↦ by
      classical
      rcases Nat.lt_succ_iff_lt_or_eq.1 he with h0 | h1
      · rw [(Finsupp.degree_eq_zero_iff e).1 (Nat.lt_one_iff.1 h0),
          coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
          F.constantCoeff_smul, map_mul, constantCoeff_X, mul_zero]
      ·
        obtain ⟨j, rfl⟩ : ∃ j, e = Finsupp.single j 1 := by
          obtain ⟨j, hj⟩ : ∃ j, e j ≠ 0 := by
            by_contra! h
            rw [show e = 0 from Finsupp.ext h, map_zero] at h1
            exact zero_ne_one h1
          have hle : Finsupp.single j 1 ≤ e :=
            Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hj)
          have h := congrArg Finsupp.degree (tsub_add_cancel_of_le hle)
          rw [map_add, Finsupp.degree_single, h1] at h
          refine ⟨j, ?_⟩
          rw [← tsub_add_cancel_of_le hle,
            (Finsupp.degree_eq_zero_iff (e - Finsupp.single j 1)).1 (by omega), zero_add]
        rw [F.coeff_smul, coeff_C_mul, coeff_X]
        by_cases hij : i = j
        · rw [if_pos hij, if_pos (by rw [hij]), mul_one]
        · rw [if_neg hij, if_neg fun h ↦ hij (Finsupp.single_left_injective one_ne_zero h).symm,
            mul_zero] }

namespace InfiniteDimFormalAModule

variable {A R I : Type*} [CommRing A] [CommRing R] [Algebra A R]

/-- `g` is an `A`-logarithm of `F` over the `R`-algebra `L`: an `I`-tuple with compact support,
`g(X) ≡ X` modulo degree `2`, `g(F(X, Y)) = g(X) + g(Y)` and `g([a]_F(X)) = a g(X)`.
See more: Hazewinkel, Formal Groups and Applications, (29.1.2)-(29.1.4).
Catalogue: ht-con-the-infinite-dimensional-formal-a-module-w-a-q-x-y. -/
def IsLogarithm (M : InfiniteDimFormalAModule A R I) {L : Type*} [CommRing L] [Algebra A L]
    [Algebra R L] (g : I → MvPowerSeries I L) : Prop :=
  HasSubst g ∧ (∀ i e, e.degree < 2 → coeff e (g i) = coeff e (X i)) ∧
  (∀ i, (g i).subst (fun j ↦ map (algebraMap R L) (M.law j)) =
    (g i).subst (fun j ↦ (X (0, j) : MvPowerSeries (Fin 2 × I) L)) +
      (g i).subst fun j ↦ (X (1, j) : MvPowerSeries (Fin 2 × I) L)) ∧
  ∀ a i, (g i).subst (fun j ↦ map (algebraMap R L) (M.smul a j)) = algebraMap A L a • g i

/-- The logarithm `w^A_q(X)_n = Σ_{i ≤ n} π^{-i} X_{n-i}^{q^i}` over `K`.
See more: Hazewinkel, Formal Groups and Applications, (29.1.2)-(29.1.4).
Catalogue: ht-con-the-infinite-dimensional-formal-a-module-w-a-q-x-y. -/
def wittLog {K : Type*} [Field K] (π : K) (q : ℕ) (n : ℕ) : MvPowerSeries ℕ K :=
  ∑ i ∈ Finset.range (n + 1), π⁻¹ ^ i • X (n - i) ^ q ^ i

variable (A) in
/-- `W^A_{q,∞}(X, Y)`: the formal `A`-module over `A` with index set `ℕ` and `A`-logarithm
`w^A_q` over the field of fractions `K` of `A` (chosen; it exists by the functional equation
lemma, and is unique since `A → K` is injective).
See more: Hazewinkel, Formal Groups and Applications, (29.1.2)-(29.1.4).
Catalogue: ht-con-the-infinite-dimensional-formal-a-module-w-a-q-x-y. -/
def wittModule [IsDomain A] (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K] (π : A)
    (q : ℕ) : InfiniteDimFormalAModule A A ℕ :=
  @Classical.epsilon _ ⟨additive A A ℕ⟩ fun M ↦ M.IsLogarithm (wittLog (algebraMap A K π) q)

variable [IsDomain A] (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K]

/-- `F_B = φ_* G` for `G` over `B'` with `A`-logarithm `g` over `L`, where `B' → L` is injective
and `L` is a `K`-algebra compatibly with `A`, `K` the field of fractions of `A` (so `B'` is
`A`-torsion free and `L` plays `B' ⊗_A K`).
See more: Hazewinkel, Formal Groups and Applications, Definition (29.1.21).
Catalogue: ht-def-a-typical-formal-a-module. -/
def IsLogPresentation (M : InfiniteDimFormalAModule A R I) {B B' L : Type*} [CommRing B]
    [Algebra R B] [CommRing B'] [Algebra A B'] [CommRing L] [Algebra A L] [Algebra B' L]
    [Algebra K L] (G : InfiniteDimFormalAModule A B' I) (g : I → MvPowerSeries I L)
    (φ : B' →+* B) : Prop :=
  Function.Injective (algebraMap B' L) ∧
  (∀ a, algebraMap A L a = algebraMap K L (algebraMap A K a)) ∧
  (∀ a, algebraMap B' L (algebraMap A B' a) = algebraMap A L a) ∧ G.IsLogarithm g ∧
  (∀ i, map φ (G.law i) = map (algebraMap R B) (M.law i)) ∧
  ∀ a i, map φ (G.smul a i) = map (algebraMap R B) (M.smul a i)

/-- `δ` comes from `γ` by `x_n ↦ c_n x_{s(n)}` on logarithms: for a presentation `(G, g, φ)`
and curves `γ' ↦ γ`, `δ' ↦ δ` of `G` over `B'`, `g(δ') = Σ c_n x_{s(n)} tⁿ` where
`g(γ') = Σ x_n tⁿ`.
See more: Hazewinkel, Formal Groups and Applications, (29.1.8)-(29.1.16).
Catalogue: ht-con-q-typification. -/
def IsLogTransform (M : InfiniteDimFormalAModule A R I) {B : Type u} [CommRing B] [Algebra R B]
    (c : ℕ → A) (s : ℕ → ℕ) (γ δ : M.Curve B) : Prop :=
  ∃ (B' L : Type u) (_ : CommRing B') (_ : Algebra A B') (_ : CommRing L) (_ : Algebra A L)
    (_ : Algebra B' L) (_ : Algebra K L) (G : InfiniteDimFormalAModule A B' I)
    (g : I → MvPowerSeries I L) (φ : B' →+* B) (γ' δ' : G.Curve B'),
    M.IsLogPresentation K G g φ ∧ (∀ i, PowerSeries.map φ (γ'.toFun i) = γ.toFun i) ∧
    (∀ i, PowerSeries.map φ (δ'.toFun i) = δ.toFun i) ∧
    ∀ i, (g i).subst (fun j ↦ PowerSeries.map (algebraMap B' L) (δ'.toFun j)) =
      PowerSeries.mk fun n ↦ algebraMap A L (c n) * PowerSeries.coeff (s n)
        ((g i).subst fun j ↦ PowerSeries.map (algebraMap B' L) (γ'.toFun j))

/-- The q-typification `e_q γ`: `g(e_q γ) = Σ_i x_{qⁱ} t^{qⁱ}` when `g(γ) = Σ x_n tⁿ`.
See more: Hazewinkel, Formal Groups and Applications, (29.1.8)-(29.1.16).
Catalogue: ht-con-q-typification. -/
def qTypification (M : InfiniteDimFormalAModule A R I) {B : Type u} [CommRing B] [Algebra R B]
    (q : ℕ) (γ : M.Curve B) : M.Curve B :=
  @Classical.epsilon _ ⟨0⟩
    (M.IsLogTransform K (fun n ↦ if q ^ Nat.log q n = n then 1 else 0) id γ)

/-- `𝒞_q(F; B)`, the q-typical curves: the `A`-submodule of `𝒞(F; B)` spanned by the image of
`e_q` (which is that image, `e_q` being `A`-linear and idempotent, (29.1.17)).
See more: Hazewinkel, Formal Groups and Applications, Definition (29.1.20).
Catalogue: ht-def-q-typical-curves. -/
def qTypicalCurves (M : InfiniteDimFormalAModule A R I) (B : Type u) [CommRing B] [Algebra R B]
    (q : ℕ) : Submodule A (M.Curve B) :=
  Submodule.span A (Set.range (M.qTypification K q))

/-- The Frobenius `f_π γ`: `g(f_π γ) = Σ π x_{qn} tⁿ` when `g(γ) = Σ x_n tⁿ`.
See more: Hazewinkel, Formal Groups and Applications, (29.1.25).
Catalogue: ht-con-frobenius-operator-on-curves-of-an-infinite-dimensional-form. -/
def frobenius (M : InfiniteDimFormalAModule A R I) {B : Type u} [CommRing B] [Algebra R B]
    (π : A) (q : ℕ) (γ : M.Curve B) : M.Curve B :=
  @Classical.epsilon _ ⟨0⟩ (M.IsLogTransform K (fun _ ↦ π) (q * ·) γ)

/-- `F` is A-typical: `F = φ_* G` for `G` over an `A`-torsion-free `B'` with a logarithm
`g(X) = X + Σ_{i ≥ 1} b_i X^{qⁱ}` (`b_i` matrices over `B' ⊗_A K`): every monomial of `g_j` is
some `X_k^{qⁱ}`.
See more: Hazewinkel, Formal Groups and Applications, Definition (29.1.21).
Catalogue: ht-def-a-typical-formal-a-module. -/
def IsATypical {R : Type u} [CommRing R] [Algebra A R] (M : InfiniteDimFormalAModule A R I)
    (q : ℕ) : Prop :=
  ∃ (B' L : Type u) (_ : CommRing B') (_ : Algebra A B') (_ : CommRing L) (_ : Algebra A L)
    (_ : Algebra B' L) (_ : Algebra K L) (G : InfiniteDimFormalAModule A B' I)
    (g : I → MvPowerSeries I L) (φ : B' →+* R), M.IsLogPresentation K (B := R) G g φ ∧
    ∀ j e, coeff e (g j) ≠ 0 → ∃ k n, e = Finsupp.single k (q ^ n)

end InfiniteDimFormalAModule
