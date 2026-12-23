import Canon.RingTheory.FormalGroup.Groupoid
import Canon.RingTheory.FormalGroup.Law
import Mathlib.Data.Matrix.Mul
import Mathlib.RingTheory.MvPowerSeries.Evaluation
import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology

noncomputable section

namespace FormalGroup

variable {R : Type*} [CommRing R]

/-- See more: Hazewinkel, Formal Groups and Applications, §1.2, unnumbered (eqn 1.2.1).
Catalogue: ht-def-group-of-curves. -/
def inverse (F : FormalGroup R) : {ι : PowerSeries R // ι.constantCoeff = 0} :=
  @Classical.epsilon _ ⟨⟨0, map_zero _⟩⟩ fun ι ↦
    F.toPowerSeries.subst ![PowerSeries.X, ι.1] = (0 : PowerSeries R)

/-- The negative `-x = ι(x)` of a point `x` of `F`, `ι` the formal inverse.
See more: Hazewinkel, Formal Groups and Applications, §1.2, unnumbered (eqn 1.2.1).
Catalogue: ht-def-group-of-curves. -/
instance Point.instNeg {σ : Type*} (F : FormalGroup R) : Neg (F.Point σ) where
  neg x := ⟨F.inverse.1.subst x.val, by
    have h0 : MvPowerSeries.constantCoeff F.inverse.1 = 0 := F.inverse.2
    rw [PowerSeries.HasSubst, PowerSeries.subst]
    exact MvPowerSeries.IsNilpotent_subst x.prop.const (by rw [h0]; exact IsNilpotent.zero)⟩

/-- The group of curves `𝒞(F)`: the series `γ(t) = b₁t + b₂t² + ⋯` without constant term, under
`γ₁ +_F γ₂ = F(γ₁, γ₂)`, zero `0` and negation `-γ = ι(γ)`; a submonoid of the points of `F`.
See more: Hazewinkel, Formal Groups and Applications, §1.2, unnumbered (eqn 1.2.1).
Catalogue: ht-def-group-of-curves. -/
def curves (F : FormalGroup R) : AddSubmonoid (F.Point Unit) where
  carrier := {γ | γ.val.constantCoeff = 0}
  zero_mem' := map_zero MvPowerSeries.constantCoeff
  add_mem' {γ δ} hγ hδ := by
    have hc : ∀ i, (![γ.val, δ.val] i).constantCoeff = 0 := fun i ↦ by fin_cases i <;> assumption
    exact MvPowerSeries.constantCoeff_subst_eq_zero
      (MvPowerSeries.hasSubst_of_constantCoeff_zero hc) hc F.zero_constantCoeff

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

/-- `x +_F y = F(x, y)` for `x, y` in a complete linearly topologized `A`-algebra `B`: the sum
of the series `F` (coefficients mapped to `B`) evaluated at `(x, y)`.
See more: Hazewinkel, Formal Groups and Applications, §1.3, unnumbered.
See more: Hazewinkel, Formal Groups and Applications, §1.3, unnumbered (paragraph beginning
'More generally').
See more: Rezk, Notes on the Hopkins–Miller theorem, Example 3.4.
See more: Rezk, Notes on the Hopkins–Miller theorem, Example 3.4, continued.
Catalogue: ht-con-group-structure-on-an-ideal-of-a-complete-topological-algebr. -/
def evalAdd [UniformSpace B] (F : FormalGroup A) (x y : B) : B :=
  MvPowerSeries.eval₂ (RingHom.id B) ![x, y] (F.map (algebraMap A B)).toPowerSeries

/-- The elements of an ideal `I` of `B`, to carry the operation `x +_F y` of `F`.
See more: Hazewinkel, Formal Groups and Applications, §1.3, unnumbered.
See more: Hazewinkel, Formal Groups and Applications, §1.3, unnumbered (paragraph beginning
'More generally').
See more: Rezk, Notes on the Hopkins–Miller theorem, Example 3.4.
See more: Rezk, Notes on the Hopkins–Miller theorem, Example 3.4, continued.
Catalogue: ht-con-group-structure-on-an-ideal-of-a-complete-topological-algebr. -/
@[ext]
structure IdealPoint (F : FormalGroup A) (I : Ideal B) where
  /-- The element `x ∈ B`. -/
  val : B
  /-- `x ∈ I`. -/
  mem : val ∈ I

/-- For `B` complete and Hausdorff with the `I`-adic topology, `F(x, y)` converges and lies in
`I` for `x, y ∈ I`: the operation `x +_F y` on `I`.
See more: Hazewinkel, Formal Groups and Applications, §1.3, unnumbered.
See more: Hazewinkel, Formal Groups and Applications, §1.3, unnumbered (paragraph beginning
'More generally').
See more: Rezk, Notes on the Hopkins–Miller theorem, Example 3.4.
See more: Rezk, Notes on the Hopkins–Miller theorem, Example 3.4, continued.
Catalogue: ht-con-group-structure-on-an-ideal-of-a-complete-topological-algebr. -/
instance IdealPoint.instAdd [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
    [IsLinearTopology B B] [CompleteSpace B] [T2Space B] (F : FormalGroup A) (I : Ideal B)
    [hI : Fact (IsAdic I)] : Add (F.IdealPoint I) where
  add x y := ⟨F.evalAdd x.val y.val, by
    have hI := isAdic_iff.mp hI.out
    have hc : IsClosed (I : Set B) := I.toAddSubgroup.isClosed_of_isOpen (by
      simpa only [AddSubgroup.coe_set_mk, Submodule.coe_toAddSubmonoid, pow_one] using hI.1 1)
    have key (a : Fin 2 → B) (hm : ∀ i, a i ∈ I) :
        MvPowerSeries.eval₂ (RingHom.id B) a (F.map (algebraMap A B)).toPowerSeries ∈ I := by
      have ha : MvPowerSeries.HasEval a := ⟨fun i ↦ Filter.tendsto_def.mpr fun s hs ↦
        (hI.2 s hs).elim fun n hn ↦ Filter.mem_atTop_sets.mpr ⟨n, fun m hnm ↦
          hn (Ideal.pow_le_pow_right hnm (Ideal.pow_mem_pow (hm i) m))⟩,
        by rw [Filter.cofinite_eq_bot]; exact Filter.tendsto_bot⟩
      rw [MvPowerSeries.eval₂_eq_tsum continuous_id ha]
      refine tsum_mem hc fun d ↦ ?_
      by_cases hd : d = 0
      · simp only [hd, map_toPowerSeries, MvPowerSeries.coeff_map,
          MvPowerSeries.coeff_zero_eq_constantCoeff, F.zero_constantCoeff, map_zero,
          Finsupp.prod_zero_index, mul_one, zero_mem]
      obtain ⟨s, hs⟩ := Finsupp.support_nonempty_iff.mpr hd
      exact I.mul_mem_left _ (I.prod_mem hs (I.pow_mem_of_mem (hm s) _
        (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hs))))
    exact key _ fun i ↦ by
      fin_cases i
      · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.isValue,
          Matrix.cons_val_zero, x.mem]
      · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.mk_one, Fin.isValue,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, y.mem]⟩

/-- The neutral element `0 ∈ I`.
See more: Hazewinkel, Formal Groups and Applications, §1.3, unnumbered.
See more: Hazewinkel, Formal Groups and Applications, §1.3, unnumbered (paragraph beginning
'More generally').
See more: Rezk, Notes on the Hopkins–Miller theorem, Example 3.4.
See more: Rezk, Notes on the Hopkins–Miller theorem, Example 3.4, continued.
Catalogue: ht-con-group-structure-on-an-ideal-of-a-complete-topological-algebr. -/
instance IdealPoint.instZero (F : FormalGroup A) (I : Ideal B) : Zero (F.IdealPoint I) :=
  ⟨⟨0, I.zero_mem⟩⟩

/-- A homomorphism `α : F → G` of formal group laws over `R`: a power series
`α(X) = b₁X + b₂X² + ⋯` without constant term with `α(F(X, Y)) = G(α(X), α(Y))`.
See more: Hazewinkel, Formal Groups and Applications, §1.4, (1.4.1).
See more: Hazewinkel, Formal Groups and Applications, §1.4, unnumbered.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Example 2.4.
See more: Behrens, Topological modular and automorphic forms, §1.2, unnumbered (p. 6).
See more: Rezk, Notes on the Hopkins–Miller theorem, §3.1, unnumbered.
See more: Yoshida, Local class field theory via Lubin-Tate theory, arXiv:math/0606108, Definition 3.2;
Sharifi, Algebraic Number Theory; Anschütz, Lecture notes on Lubin-Tate spaces, Definition 1.20.
Catalogue: ht-def-homomorphism-of-formal-group-laws. -/
@[ext]
structure Hom (F G : FormalGroup R) where
  /-- The power series `α(X)`. -/
  toPowerSeries : PowerSeries R
  /-- `α(0) = 0`. -/
  constantCoeff_eq_zero : toPowerSeries.constantCoeff = 0
  /-- `α(F(X, Y)) = G(α(X), α(Y))`. -/
  map_add : toPowerSeries.subst F.toPowerSeries = G.toPowerSeries.subst
    fun i ↦ toPowerSeries.subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) R)

/-- The identity homomorphism `α(X) = X`, the identity morphism of `F` in `FG_A`.
See more: Hazewinkel, Formal Groups and Applications, §18.1, unnumbered.
Catalogue: ht-not-the-category-fg-a-of-formal-group-laws-over-a. -/
def Hom.id (F : FormalGroup R) : F.Hom F where
  toPowerSeries := PowerSeries.X
  constantCoeff_eq_zero := PowerSeries.constantCoeff_X
  map_add := by
    rw [PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero F.zero_constantCoeff)]
    simp_rw [PowerSeries.subst_X (PowerSeries.HasSubst.X _)]
    exact (congrFun MvPowerSeries.subst_self _).symm

/-- The composite `F → G → H` of `α` and `β`, the power series `β(α(X))`.
See more: Hazewinkel, Formal Groups and Applications, §18.1, unnumbered.
Catalogue: ht-not-the-category-fg-a-of-formal-group-laws-over-a. -/
def Hom.comp {F G H : FormalGroup R} (α : F.Hom G) (β : G.Hom H) : F.Hom H where
  toPowerSeries := β.toPowerSeries.subst α.toPowerSeries
  constantCoeff_eq_zero :=
    PowerSeries.constantCoeff_subst_eq_zero α.constantCoeff_eq_zero _ β.constantCoeff_eq_zero
  map_add := by
    have hp := PowerSeries.HasSubst.of_constantCoeff_zero' α.constantCoeff_eq_zero
    have hX (r : PowerSeries R) (hr : r.constantCoeff = 0) : MvPowerSeries.HasSubst
        fun i ↦ r.subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) R) :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦
        PowerSeries.constantCoeff_subst_eq_zero (MvPowerSeries.constantCoeff_X i) r hr
    have hsub (a : MvPowerSeries (Fin 2) R) (r : PowerSeries R) (ha : a.constantCoeff = 0) :
        MvPowerSeries.subst (fun i ↦ α.toPowerSeries.subst (MvPowerSeries.X i :
          MvPowerSeries (Fin 2) R)) (r.subst a) = r.subst (MvPowerSeries.subst
            (fun i ↦ α.toPowerSeries.subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) R)) a) :=
      MvPowerSeries.subst_comp_subst_apply
        (MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ : Unit ↦ ha)
        (hX _ α.constantCoeff_eq_zero) r
    rw [PowerSeries.subst_comp_subst_apply hp
      (PowerSeries.HasSubst.of_constantCoeff_zero F.zero_constantCoeff), α.map_add,
      ← hsub _ _ G.zero_constantCoeff, β.map_add, MvPowerSeries.subst_comp_subst_apply
        (hX _ β.constantCoeff_eq_zero) (hX _ α.constantCoeff_eq_zero)]
    congr 1
    funext i
    rw [PowerSeries.subst_comp_subst_apply hp (PowerSeries.HasSubst.X i)]
    exact (hsub _ _ (MvPowerSeries.constantCoeff_X i)).trans (congrArg (PowerSeries.subst · _)
      (MvPowerSeries.subst_X (hX _ α.constantCoeff_eq_zero) i))

/-- The Jacobian `J(α) = b₁` of `α(X) = b₁X + b₂X² + ⋯`, so `α(X) ≡ J(α)X` modulo degree `2`: the
`n = 1` case of `MvFormalGroup.Hom.jacobian` (the entry of the `1 × 1` Jacobian matrix).
See more: Hazewinkel, Formal Groups and Applications, §1.4, unnumbered.
See more: Hazewinkel, Formal Groups and Applications, §1.4, unnumbered (end of section).
See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one, §11.3.1,
unnumbered.
See more: Rezk, Notes on the Hopkins–Miller theorem, §3.1, unnumbered.
Catalogue: ht-def-strict-isomorphism-of-formal-group-laws-2. -/
def Hom.jacobian {F G : FormalGroup R} (α : F.Hom G) : R := PowerSeries.coeff 1 α.toPowerSeries

/-- `α` is an isomorphism: its Jacobian `J(α)` is a unit of `R` (the `n = 1` case of
`MvFormalGroup.Hom.IsIsomorphism`).
See more: Hazewinkel, Formal Groups and Applications, §1.4, unnumbered.
See more: Hazewinkel, Formal Groups and Applications, §1.4, unnumbered (end of section).
See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one, §11.3.1,
unnumbered.
See more: Rezk, Notes on the Hopkins–Miller theorem, §3.1, unnumbered.
Catalogue: ht-def-strict-isomorphism-of-formal-group-laws-2. -/
def Hom.IsIsomorphism {F G : FormalGroup R} (α : F.Hom G) : Prop := IsUnit α.jacobian

/-- `α` is a strict isomorphism: `J(α) = b₁ = 1`, i.e. `α(X) ≡ X` modulo degree `2` (the `n = 1`
case of `MvFormalGroup.Hom.IsStrictIso`).
See more: Hazewinkel, Formal Groups and Applications, §1.4, unnumbered.
See more: Hazewinkel, Formal Groups and Applications, §1.4, unnumbered (end of section).
See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one, §11.3.1,
unnumbered.
See more: Rezk, Notes on the Hopkins–Miller theorem, §3.1, unnumbered.
Catalogue: ht-def-strict-isomorphism-of-formal-group-laws-2. -/
def Hom.IsStrictIso {F G : FormalGroup R} (α : F.Hom G) : Prop := α.jacobian = 1

variable (R) in
/-- An object of the full subcategory of `FG_A` (`MvFormalGroup.FGCat`) on the one-dimensional
laws: a commutative one-dimensional formal group law over `R` (the objects of `fgl(R)`, here with
all homomorphisms as morphisms).
See more: Hazewinkel, Formal Groups and Applications, §18.1, unnumbered.
Catalogue: ht-not-the-category-fg-a-of-formal-group-laws-over-a. -/
structure FGCat where
  /-- The underlying formal group law `F(X, Y)`. -/
  toFormalGroup : FormalGroup R
  /-- Commutativity `F(X, Y) = F(Y, X)`. -/
  [isComm : toFormalGroup.IsComm]

attribute [instance] FGCat.isComm

/-- The full subcategory of `FG_A` on the one-dimensional laws: morphisms `F ⟶ G` are the
homomorphisms `F → G`, `α ≫ β = β(α(X))`.
See more: Hazewinkel, Formal Groups and Applications, §18.1, unnumbered.
Catalogue: ht-not-the-category-fg-a-of-formal-group-laws-over-a. -/
instance : CategoryTheory.Category (FGCat R) where
  Hom F G := Hom F.toFormalGroup G.toFormalGroup
  id _ := Hom.id _
  comp α β := Hom.comp α β
  id_comp _ := Hom.ext (PowerSeries.X_subst _)
  comp_id α := Hom.ext (PowerSeries.subst_X
    (PowerSeries.HasSubst.of_constantCoeff_zero' α.constantCoeff_eq_zero))
  assoc α β _ := Hom.ext (PowerSeries.subst_comp_subst_apply
    (PowerSeries.HasSubst.of_constantCoeff_zero' β.constantCoeff_eq_zero)
    (PowerSeries.HasSubst.of_constantCoeff_zero' α.constantCoeff_eq_zero) _).symm

/-- `[n]_F(X)` for `n ∈ ℕ`: `[0]_F(X) = 0` and `[n]_F(X) = F(X, [n - 1]_F(X))` (so `[1]_F(X) = X`).
See more: Hazewinkel, Formal Groups and Applications, §1.4, unnumbered (eqn 1.4.5).
See more: Hazewinkel, Formal Groups and Applications, §1.4, (1.4.5).
See more: Rezk, Notes on the Hopkins–Miller theorem, §3.1, unnumbered.
See more: Ando–Hopkins–Strickland, The sigma orientation is an H∞ map, Example 9.3.
Catalogue: ht-def-n-series-n-f-of-a-formal-group-law. -/
def nsmulSeries (F : FormalGroup R) : ℕ → PowerSeries R
  | 0 => 0
  | n + 1 => F.toPowerSeries.subst ![PowerSeries.X, F.nsmulSeries n]

/-- The `n`-series `[n]_F(X)` for `n ∈ ℤ`: `F.nsmulSeries n` for `n ≥ 0`, `[-n]_F(X) = ι([n]_F(X))`.
See more: Hazewinkel, Formal Groups and Applications, §1.4, unnumbered (eqn 1.4.5).
See more: Hazewinkel, Formal Groups and Applications, §1.4, (1.4.5).
See more: Rezk, Notes on the Hopkins–Miller theorem, §3.1, unnumbered.
See more: Ando–Hopkins–Strickland, The sigma orientation is an H∞ map, Example 9.3.
Catalogue: ht-def-n-series-n-f-of-a-formal-group-law. -/
def zsmulSeries (F : FormalGroup R) : ℤ → PowerSeries R
  | .ofNat n => F.nsmulSeries n
  | .negSucc n => F.inverse.1.subst (F.nsmulSeries (n + 1))

end FormalGroup

namespace MvFormalGroup

open MvPowerSeries

variable {A : Type*} [CommRing A] {l m n : ℕ}

/-- A homomorphism from an `m`-dimensional formal group law `F` to an `n`-dimensional formal
group law `G` over `A`: an `n`-tuple `α(X)` of power series in `X_1, …, X_m` without constant
terms with `α(F(X, Y)) = G(α(X), α(Y))`. At `m = n = 1` it corresponds to `FormalGroup.Hom`
(with the indeterminates renamed as for one-dimensional formal group laws).
See more: Hazewinkel, Formal Groups and Applications, §18.1, unnumbered.
Catalogue: ht-not-the-category-fg-a-of-formal-group-laws-over-a. -/
@[ext]
structure Hom (F : MvFormalGroup A m) (G : MvFormalGroup A n) where
  /-- The components `α_i(X)`. -/
  toFun : Fin n → MvPowerSeries (Fin m) A
  /-- `α(0) = 0`. -/
  constantCoeff_eq_zero (i : Fin n) : (toFun i).constantCoeff = 0
  /-- `α(F(X, Y)) = G(α(X), α(Y))`, in `X_j = X (0, j)` and `Y_j = X (1, j)`. -/
  map_add : (fun i ↦ (toFun i).subst F.toFun) = subst₂ G.toFun
    (fun i ↦ (toFun i).subst fun j ↦ (X (0, j) : MvPowerSeries (Fin 2 × Fin m) A))
    fun i ↦ (toFun i).subst fun j ↦ (X (1, j) : MvPowerSeries (Fin 2 × Fin m) A)

/-- The identity homomorphism `α(X) = X`, the identity morphism of `F` in `FG_A`.
See more: Hazewinkel, Formal Groups and Applications, §18.1, unnumbered.
Catalogue: ht-not-the-category-fg-a-of-formal-group-laws-over-a. -/
def Hom.id (F : MvFormalGroup A n) : Hom F F where
  toFun := X
  constantCoeff_eq_zero := constantCoeff_X
  map_add := by
    have hF : HasSubst F.toFun :=
      hasSubst_of_constantCoeff_zero fun i ↦ by
        have hF := congrArg MvPolynomial.constantCoeff (F.truncTotal_two i)
        simp only [constantCoeff_truncTotal_eq_ite, Order.lt_two_iff, zero_le, ↓reduceIte,
          Fin.isValue, _root_.map_add, constantCoeff_X, add_zero] at hF
        exact hF
    have h2 : (fun p : Fin 2 × Fin n ↦ ![fun i ↦ (X i : MvPowerSeries (Fin n) A).subst
        fun j ↦ (X (0, j) : MvPowerSeries (Fin 2 × Fin n) A),
        fun i ↦ (X i : MvPowerSeries (Fin n) A).subst
        fun j ↦ (X (1, j) : MvPowerSeries (Fin 2 × Fin n) A)] p.1 p.2) = X := by
      funext ⟨k, j⟩
      fin_cases k <;> exact subst_X (hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_X _) j
    funext i
    simp only [subst₂, h2, subst_self, _root_.id, subst_X hF]

/-- The composite `F → G → H` of `α` and `β`, the tuple of power series `β(α(X))`.
See more: Hazewinkel, Formal Groups and Applications, §18.1, unnumbered.
Catalogue: ht-not-the-category-fg-a-of-formal-group-laws-over-a. -/
def Hom.comp {F : MvFormalGroup A l} {G : MvFormalGroup A m} {H : MvFormalGroup A n}
    (α : Hom F G) (β : Hom G H) : Hom F H where
  toFun k := (β.toFun k).subst α.toFun
  constantCoeff_eq_zero k := constantCoeff_subst_eq_zero
    (hasSubst_of_constantCoeff_zero α.constantCoeff_eq_zero) α.constantCoeff_eq_zero
    (β.constantCoeff_eq_zero k)
  map_add := by
    have hc {d : ℕ} (P : MvFormalGroup A d) (i : Fin d) : (P.toFun i).constantCoeff = 0 := by
      have h := congrArg MvPolynomial.constantCoeff (P.truncTotal_two i)
      simp only [constantCoeff_truncTotal_eq_ite, Order.lt_two_iff, zero_le, ↓reduceIte,
        Fin.isValue, _root_.map_add, constantCoeff_X, add_zero] at h
      exact h
    have hX {d : ℕ} (c : Fin 2) : HasSubst
        fun j : Fin d ↦ (X (c, j) : MvPowerSeries (Fin 2 × Fin d) A) :=
      hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_X _
    have hα := hasSubst_of_constantCoeff_zero α.constantCoeff_eq_zero
    let s : Fin 2 × Fin m → MvPowerSeries (Fin 2 × Fin l) A :=
      fun p ↦ (α.toFun p.2).subst fun j ↦ X (p.1, j)
    have hs : HasSubst s := hasSubst_of_constantCoeff_zero fun p ↦
      constantCoeff_subst_eq_zero (hX p.1) (fun _ ↦ constantCoeff_X _) (α.constantCoeff_eq_zero p.2)
    have hβ : HasSubst fun p : Fin 2 × Fin n ↦
        ![fun i ↦ (β.toFun i).subst fun j ↦ (X (0, j) : MvPowerSeries (Fin 2 × Fin m) A),
          fun i ↦ (β.toFun i).subst fun j ↦ (X (1, j) : MvPowerSeries (Fin 2 × Fin m) A)]
          p.1 p.2 :=
      hasSubst_of_constantCoeff_zero fun ⟨c, i⟩ ↦ by
        fin_cases c
        exacts [constantCoeff_subst_eq_zero (hX 0) (fun _ ↦ constantCoeff_X _)
          (β.constantCoeff_eq_zero i), constantCoeff_subst_eq_zero (hX 1)
          (fun _ ↦ constantCoeff_X _) (β.constantCoeff_eq_zero i)]
    have e : subst₂ G.toFun (fun i ↦ (α.toFun i).subst fun j ↦ X (0, j))
        (fun i ↦ (α.toFun i).subst fun j ↦ X (1, j)) = fun j ↦ (G.toFun j).subst s := by
      funext j
      simp only [subst₂]
      congr 1
      funext ⟨c, i⟩
      fin_cases c <;> rfl
    funext k
    rw [subst_comp_subst_apply hα (hasSubst_of_constantCoeff_zero (hc F)), α.map_add, e,
      ← subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (hc G)) hs,
      congrFun β.map_add k]
    simp only [subst₂]
    rw [subst_comp_subst_apply hβ hs]
    congr 1
    funext ⟨c, i⟩
    fin_cases c <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      rw [subst_comp_subst_apply (hX _) hs, subst_comp_subst_apply hα (hX _)]
      congr 1
      funext j
      exact subst_X hs _

/-- The Jacobian matrix `J(α)` of `α : F → G`, the `n × m` matrix of linear terms with
`α(X) ≡ J(α)X` modulo degree `2`: `J(α)ᵢⱼ` is the coefficient of `X_j` in `α_i(X)`.
See more: Hazewinkel, Formal Groups and Applications, §18.1, unnumbered.
Catalogue: ht-def-strict-isomorphism-of-formal-group-laws. -/
def Hom.jacobian {F : MvFormalGroup A m} {G : MvFormalGroup A n} (α : Hom F G) :
    Matrix (Fin n) (Fin m) A :=
  Matrix.of fun i j ↦ coeff (Finsupp.single j 1) (α.toFun i)

/-- `α : F → G` between `n`-dimensional laws is an isomorphism: its Jacobian matrix `J(α)` is
invertible.
See more: Hazewinkel, Formal Groups and Applications, §18.1, unnumbered.
Catalogue: ht-def-strict-isomorphism-of-formal-group-laws. -/
def Hom.IsIsomorphism {F G : MvFormalGroup A n} (α : Hom F G) : Prop := IsUnit α.jacobian

/-- `α : F → G` between `n`-dimensional laws is a strict isomorphism: `J(α)` is the identity
matrix, i.e. `α(X) ≡ X` modulo degree `2`.
See more: Hazewinkel, Formal Groups and Applications, §18.1, unnumbered.
Catalogue: ht-def-strict-isomorphism-of-formal-group-laws. -/
def Hom.IsStrictIso {F G : MvFormalGroup A n} (α : Hom F G) : Prop := α.jacobian = 1

variable (A) in
/-- An object of `FG_A`: a commutative formal group law over `A` of some finite dimension `n`.
See more: Hazewinkel, Formal Groups and Applications, §18.1, unnumbered.
Catalogue: ht-not-the-category-fg-a-of-formal-group-laws-over-a. -/
structure FGCat where
  /-- The dimension `n`. -/
  dim : ℕ
  /-- The underlying `n`-dimensional formal group law `F(X, Y)`. -/
  toMvFormalGroup : MvFormalGroup A dim
  /-- Commutativity `F(Y, X) = F(X, Y)`. -/
  [isComm : toMvFormalGroup.IsComm]

attribute [instance] FGCat.isComm

/-- The category `FG_A`: objects the commutative formal group laws over `A` of every finite
dimension, morphisms `F ⟶ G` the homomorphisms `F → G` (between any two dimensions), identity `X`
and `α ≫ β = β(α(X))`.
See more: Hazewinkel, Formal Groups and Applications, §18.1, unnumbered.
Catalogue: ht-not-the-category-fg-a-of-formal-group-laws-over-a. -/
instance : CategoryTheory.Category (FGCat A) where
  Hom F G := Hom F.toMvFormalGroup G.toMvFormalGroup
  id _ := Hom.id _
  comp α β := Hom.comp α β
  id_comp β := Hom.ext (funext fun k ↦ congrFun subst_self (β.toFun k))
  comp_id α := Hom.ext (funext (subst_X (hasSubst_of_constantCoeff_zero α.constantCoeff_eq_zero)))
  assoc α β γ := Hom.ext (funext fun k ↦ (subst_comp_subst_apply
    (hasSubst_of_constantCoeff_zero β.constantCoeff_eq_zero)
    (hasSubst_of_constantCoeff_zero α.constantCoeff_eq_zero) (γ.toFun k)).symm)

end MvFormalGroup
