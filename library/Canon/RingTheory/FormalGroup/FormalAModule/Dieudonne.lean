import Canon.RingTheory.FormalGroup.FormalAModule.GeneralizedLubinTate
import Mathlib.CategoryTheory.Functor.Category
import Mathlib.LinearAlgebra.FreeModule.Basic

noncomputable section

open MvPowerSeries CategoryTheory
open scoped Matrix

universe u v

namespace MvFormalAModule

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] {m : ℕ}

/-- `v(X)` lifts the Verschiebung: `v` is a homomorphism of formal `A`-modules from `σ_*G` to
`G` (`v(0) = 0` and `v(σ_*F(X, Y)) = F(v(X), v(Y))`, together with the remaining conditions
below), which reduces mod `πB` to the Verschiebung `𝒱` of `Ḡ`.
See more: Hazewinkel, Formal Groups and Applications, §30.2, (30.2.1).
Catalogue: ht-def-category-fg-h-b-of-formal-a-modules-with-verschiebung-type-h. -/
structure IsVerschiebungLift (G : MvFormalAModule A B m) (π : A) (q : ℕ) (σ : B →ₐ[A] B)
    (v : Fin m → MvPowerSeries (Fin m) B) : Prop where
  /-- `v(0) = 0`. -/
  constantCoeff_eq_zero (i : Fin m) : (v i).constantCoeff = 0
  /-- `v(σ_*F(X, Y)) = F(v(X), v(Y))`. -/
  map_add : (fun i ↦ (v i).subst fun j ↦ (G.law.toFun j).map (σ : B →+* B)) = fun i ↦
    (G.law.toFun i).subst fun p ↦ (v p.2).subst fun j ↦
      (X (p.1, j) : MvPowerSeries (Fin 2 × Fin m) B)
  /-- `v(σ_*ρ(a)(X)) = ρ(a)(v(X))`. -/
  map_smul (a : A) :
    (fun i ↦ (v i).subst fun j ↦ (G.smul a j).map (σ : B →+* B)) =
      fun i ↦ (G.smul a i).subst v
  /-- `v ≡ 𝒱` mod `πB`, where `[π]_Ḡ(X) = 𝒱(X^q)`. -/
  map_reduce (i : Fin m) : (v i).map (Ideal.Quotient.mk (Ideal.span {algebraMap A B π})) =
    FormalAModule.verschiebungSeries q
      ((G.smul π i).map (Ideal.Quotient.mk (Ideal.span {algebraMap A B π})))

end MvFormalAModule

namespace FormalAModule

variable {B : Type u} [CommRing B]

/-- An object `(M, η)` of `Mod_σ(B)`: a free `B`-module `M` of finite rank together with a
`σ`-semilinear endomorphism `η`, `η(bm) = σ(b)η(m)`.
See more: Hazewinkel, Formal Groups and Applications, §30.2, (30.2.1).
Catalogue: ht-def-category-mod-b-of-semilinear-pairs. -/
structure SemilinearPair (σ : B →+* B) where
  /-- The module `M`. -/ carrier : Type v
  [addCommGroup : AddCommGroup carrier]
  [module : Module B carrier]
  /-- `M` is free. -/ [free : Module.Free B carrier]
  /-- `M` has finite rank. -/ [finite : Module.Finite B carrier]
  /-- The σ-semilinear endomorphism `η`. -/ η : carrier →ₛₗ[σ] carrier

attribute [instance] SemilinearPair.addCommGroup SemilinearPair.module SemilinearPair.free
  SemilinearPair.finite

/-- A morphism `(M, η) → (M'', η'')` of `Mod_σ(B)`: a `B`-linear `μ` with `η'' μ = μ η`.
See more: Hazewinkel, Formal Groups and Applications, §30.2, (30.2.1).
Catalogue: ht-def-category-mod-b-of-semilinear-pairs. -/
@[ext]
structure SemilinearPair.Hom {σ : B →+* B} (P Q : SemilinearPair.{u, v} σ) where
  /-- The `B`-linear map `μ`. -/ toLinearMap : P.carrier →ₗ[B] Q.carrier
  /-- `η'' μ = μ η`. -/ comm (x : P.carrier) : Q.η (toLinearMap x) = toLinearMap (P.η x)

/-- The category `Mod_σ(B)`, composition that of linear maps.
See more: Hazewinkel, Formal Groups and Applications, §30.2, (30.2.1).
Catalogue: ht-def-category-mod-b-of-semilinear-pairs. -/
instance {σ : B →+* B} : Category (SemilinearPair.{u, v} σ) where
  Hom := SemilinearPair.Hom
  id _ := ⟨LinearMap.id, fun _ ↦ rfl⟩
  comp f g := ⟨g.toLinearMap ∘ₗ f.toLinearMap, fun x ↦ by
    simp only [LinearMap.comp_apply, g.comm, f.comm]⟩
  id_comp f := SemilinearPair.Hom.ext (LinearMap.comp_id _)
  comp_id f := SemilinearPair.Hom.ext (LinearMap.id_comp _)
  assoc f g h := SemilinearPair.Hom.ext (LinearMap.comp_assoc _ _ _).symm

variable (A : Type*) [CommRing A] [Algebra A B] (π : A) (q : ℕ)

/-- An object `(G, v)` of `FG^h_{B,σ}`: a finite-dimensional formal `A`-module `G` over `B` with
a homomorphism `v : σ*G → G` reducing mod `πB` to the Verschiebung of `Ḡ`.
See more: Hazewinkel, Formal Groups and Applications, §30.2, (30.2.1).
Catalogue: ht-def-category-fg-h-b-of-formal-a-modules-with-verschiebung-type-h. -/
structure VerschiebungPair (σ : B →ₐ[A] B) where
  /-- The dimension of `G`. -/ dim : ℕ
  /-- The formal `A`-module `G(X, Y)`. -/ toMvFormalAModule : MvFormalAModule A B dim
  /-- The homomorphism `v(X) : σ*G → G`. -/ v : Fin dim → MvPowerSeries (Fin dim) B
  /-- `v` is a homomorphism lifting `𝒱`. -/
  isVerschiebungLift : toMvFormalAModule.IsVerschiebungLift π q σ v

variable {A π q} {σ : B →ₐ[A] B}

/-- A morphism `(G, v) → (G', v')` of `FG^h_{B,σ}`: a homomorphism `α` of formal `A`-modules
(`α(F(X, Y)) = F'(α(X), α(Y))`, `α(ρ(a)(X)) = ρ'(a)(α(X))`) with `α(v(X)) = v'(σ_*α(X))`.
See more: Hazewinkel, Formal Groups and Applications, §30.2, (30.2.1).
Catalogue: ht-def-category-fg-h-b-of-formal-a-modules-with-verschiebung-type-h. -/
@[ext]
structure VerschiebungPair.Hom (P Q : VerschiebungPair A π q σ) where
  /-- The components `α_i(X)`. -/ toFun : Fin Q.dim → MvPowerSeries (Fin P.dim) B
  /-- `α(0) = 0`. -/ constantCoeff_eq_zero (i : Fin Q.dim) : (toFun i).constantCoeff = 0
  /-- `α(F(X, Y)) = F'(α(X), α(Y))`, with `X_j = X (0, j)`, `Y_j = X (1, j)`. -/
  map_add : (fun i ↦ (toFun i).subst P.toMvFormalAModule.law.toFun) = fun i ↦
    (Q.toMvFormalAModule.law.toFun i).subst fun p ↦
      (toFun p.2).subst fun j ↦ (X (p.1, j) : MvPowerSeries (Fin 2 × Fin P.dim) B)
  /-- `α(ρ(a)(X)) = ρ'(a)(α(X))`. -/
  map_smul (a : A) : (fun i ↦ (toFun i).subst (P.toMvFormalAModule.smul a)) =
    fun i ↦ (Q.toMvFormalAModule.smul a i).subst toFun
  /-- `α(v(X)) = v'(σ_*α(X))`. -/
  map_v : (fun i ↦ (toFun i).subst P.v) =
    fun i ↦ (Q.v i).subst fun j ↦ (toFun j).map (σ : B →+* B)

/-- The category `FG^h_{B,σ}`: identity `X`, composite `β(α(X))`.
See more: Hazewinkel, Formal Groups and Applications, §30.2, (30.2.1).
Catalogue: ht-def-category-fg-h-b-of-formal-a-modules-with-verschiebung-type-h. -/
instance : Category (VerschiebungPair A π q σ) where
  Hom := VerschiebungPair.Hom
  id P := {
    toFun := X
    constantCoeff_eq_zero := constantCoeff_X
    map_add := funext fun i ↦ by
      rw [subst_X (hasSubst_of_constantCoeff_zero fun i ↦ by
          have h := congrArg MvPolynomial.constantCoeff (P.toMvFormalAModule.law.truncTotal_two i)
          simp only [constantCoeff_truncTotal_eq_ite, Order.lt_two_iff, zero_le, ↓reduceIte,
            Fin.isValue, map_add, constantCoeff_X, add_zero] at h
          exact h),
        show (fun p : Fin 2 × Fin P.dim ↦ (X p.2 : MvPowerSeries (Fin P.dim) B).subst fun j ↦
          (X (p.1, j) : MvPowerSeries (Fin 2 × Fin P.dim) B)) = X from funext fun p ↦
          subst_X (hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_X _) p.2, subst_self]; rfl
    map_smul a := funext fun i ↦ by
      rw [subst_X (hasSubst_of_constantCoeff_zero (P.toMvFormalAModule.constantCoeff_smul a)),
        subst_self]; rfl
    map_v := funext fun i ↦ by
      simp only [map_X]
      rw [subst_X (hasSubst_of_constantCoeff_zero P.isVerschiebungLift.constantCoeff_eq_zero),
        subst_self]; rfl }
  comp {P Q R} α β :=
    have hα := hasSubst_of_constantCoeff_zero α.constantCoeff_eq_zero
    have hβ := hasSubst_of_constantCoeff_zero β.constantCoeff_eq_zero
    have gen {ι κ μ : Type} {sP : Fin P.dim → MvPowerSeries ι B}
        {tQ : Fin Q.dim → MvPowerSeries κ B} {uR : Fin R.dim → MvPowerSeries μ B}
        {φα : κ → MvPowerSeries ι B} {φβ : μ → MvPowerSeries κ B}
        {φβα : μ → MvPowerSeries ι B} (hs : HasSubst sP) (ht : HasSubst tQ)
        (hφα : HasSubst φα) (hφβ : HasSubst φβ)
        (hαl : (fun i ↦ (α.toFun i).subst sP) = fun i ↦ (tQ i).subst φα)
        (hβl : (fun i ↦ (β.toFun i).subst tQ) = fun i ↦ (uR i).subst φβ)
        (hφ : (fun r ↦ (φβ r).subst φα) = φβα) :
        (fun k ↦ ((β.toFun k).subst α.toFun).subst sP) = fun k ↦ (uR k).subst φβα := by
      funext k
      rw [subst_comp_subst_apply hα hs, hαl, ← subst_comp_subst_apply ht hφα,
        show (β.toFun k).subst tQ = (uR k).subst φβ from congrFun hβl k,
        subst_comp_subst_apply hφβ hφα, hφ]
    have hX {n : ℕ} (c : Fin 2) :
        HasSubst fun j : Fin n ↦ (X (c, j) : MvPowerSeries (Fin 2 × Fin n) B) :=
      hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_X _
    have hF (S : VerschiebungPair A π q σ) : HasSubst S.toMvFormalAModule.law.toFun :=
      hasSubst_of_constantCoeff_zero fun i ↦ by
        have h := congrArg MvPolynomial.constantCoeff (S.toMvFormalAModule.law.truncTotal_two i)
        simp only [constantCoeff_truncTotal_eq_ite, Order.lt_two_iff, zero_le, ↓reduceIte,
          Fin.isValue, map_add, constantCoeff_X, add_zero] at h
        exact h
    have hD {n l : ℕ} (γ : Fin n → MvPowerSeries (Fin l) B)
        (hγ : ∀ i, (γ i).constantCoeff = 0) :
        HasSubst fun p : Fin 2 × Fin n ↦ (γ p.2).subst fun j ↦
          (X (p.1, j) : MvPowerSeries (Fin 2 × Fin l) B) :=
      hasSubst_of_constantCoeff_zero fun p ↦
        constantCoeff_subst_eq_zero (hX p.1) (fun _ ↦ constantCoeff_X _) (hγ p.2)
    { toFun k := (β.toFun k).subst α.toFun
      constantCoeff_eq_zero k :=
        constantCoeff_subst_eq_zero hα α.constantCoeff_eq_zero (β.constantCoeff_eq_zero k)
      map_add := gen (hF P) (hF Q) (hD _ α.constantCoeff_eq_zero) (hD _ β.constantCoeff_eq_zero)
        α.map_add β.map_add (funext fun p ↦ by
          rw [subst_comp_subst_apply (hX p.1) (hD _ α.constantCoeff_eq_zero),
            subst_comp_subst_apply hα (hX p.1)]
          congr 1
          funext j
          exact subst_X (hD _ α.constantCoeff_eq_zero) (p.1, j))
      map_smul a := gen (hasSubst_of_constantCoeff_zero (P.toMvFormalAModule.constantCoeff_smul a))
        (hasSubst_of_constantCoeff_zero (Q.toMvFormalAModule.constantCoeff_smul a)) hα hβ
        (α.map_smul a) (β.map_smul a) rfl
      map_v := gen (hasSubst_of_constantCoeff_zero P.isVerschiebungLift.constantCoeff_eq_zero)
        (hasSubst_of_constantCoeff_zero Q.isVerschiebungLift.constantCoeff_eq_zero) (hα.map _)
        (hβ.map _) α.map_v β.map_v (funext fun r ↦ (map_subst hα _).symm) }
  id_comp α := VerschiebungPair.Hom.ext (funext fun k ↦ by
    change (α.toFun k).subst X = α.toFun k; rw [subst_self]; rfl)
  comp_id α := VerschiebungPair.Hom.ext (funext fun k ↦
    subst_X (hasSubst_of_constantCoeff_zero α.constantCoeff_eq_zero) k)
  assoc α β γ := VerschiebungPair.Hom.ext (funext fun k ↦ (subst_comp_subst_apply
    (hasSubst_of_constantCoeff_zero β.constantCoeff_eq_zero)
    (hasSubst_of_constantCoeff_zero α.constantCoeff_eq_zero) (γ.toFun k)).symm)

/-- The matrix `J(α)` of `Lie(α)`: entry `(i, j)` is the coefficient of `X_j` in `α_i(X)`.
See more: Hazewinkel, Formal Groups and Applications, §30.2, (30.2.1).
Catalogue: ht-con-functors-lt-and-lie-between-mod-b-and-fg-h-b. -/
def VerschiebungPair.Hom.lieMatrix {P Q : VerschiebungPair A π q σ}
    (α : VerschiebungPair.Hom P Q) : Matrix (Fin Q.dim) (Fin P.dim) B :=
  .of fun i j ↦ coeff (Finsupp.single j 1) (α.toFun i)

/-- The σ-semilinear endomorphism `x ↦ D σ(x)` of `Bⁿ` with matrix `D` (as in
`semilinearMatrix`).
See more: Hazewinkel, Formal Groups and Applications, §30.2, (30.2.1).
Catalogue: ht-con-functors-lt-and-lie-between-mod-b-and-fg-h-b. -/
def lieSemilinear (τ : B →+* B) {n : ℕ} (D : Matrix (Fin n) (Fin n) B) :
    (Fin n → B) →ₛₗ[τ] (Fin n → B) where
  toFun x := D *ᵥ fun i ↦ τ (x i)
  map_add' x y := by
    rw [← Matrix.mulVec_add]; congr 1; funext i; exact map_add τ _ _
  map_smul' b x := by
    rw [← Matrix.mulVec_smul]; congr 1; funext i; exact map_mul τ _ _

/-- The matrix `J(v)` of `Lie(v)`: entry `(i, j)` is the coefficient of `X_j` in `v_i(X)`.
See more: Hazewinkel, Formal Groups and Applications, §30.2, (30.2.1).
Catalogue: ht-con-functors-lt-and-lie-between-mod-b-and-fg-h-b. -/
def VerschiebungPair.lieMatrix (P : VerschiebungPair A π q σ) :
    Matrix (Fin P.dim) (Fin P.dim) B :=
  .of fun i j ↦ coeff (Finsupp.single j 1) (P.v i)

/-- `Lie(G, v) = (Bⁿ, Lie(v))`, `Lie(v)(x) = J(v) σ(x)`, `n` the dimension of `G`.
See more: Hazewinkel, Formal Groups and Applications, §30.2, (30.2.1).
Catalogue: ht-con-functors-lt-and-lie-between-mod-b-and-fg-h-b. -/
def VerschiebungPair.lie (P : VerschiebungPair A π q σ) :
    SemilinearPair.{u, u} (σ : B →+* B) :=
  ⟨Fin P.dim → B, lieSemilinear σ P.lieMatrix⟩

/-- The functor `Lie : FG^h_{B,σ} → Mod_σ(B)`, `(G, v) ↦ (Bⁿ, J(v) σ)`, `α ↦ J(α)`.
See more: Hazewinkel, Formal Groups and Applications, §30.2, (30.2.1).
Catalogue: ht-con-functors-lt-and-lie-between-mod-b-and-fg-h-b. -/
def VerschiebungPair.lieFunctor :
    VerschiebungPair A π q σ ⥤ SemilinearPair.{u, u} (σ : B →+* B) :=
  have chain : ∀ {m n : ℕ} (f : MvPowerSeries (Fin n) B)
      (a : Fin n → MvPowerSeries (Fin m) B), (∀ k, (a k).constantCoeff = 0) →
      ∀ j, coeff (Finsupp.single j 1) (f.subst a) =
        ∑ k, coeff (Finsupp.single k 1) f * coeff (Finsupp.single j 1) (a k) := by
    intro m n f a ha j
    classical
    have key (d : Fin n →₀ ℕ) :
        coeff d f • coeff (Finsupp.single j 1) (d.prod fun s e ↦ a s ^ e) =
        ∑ k, if d = Finsupp.single k 1 then
          coeff (Finsupp.single k 1) f * coeff (Finsupp.single j 1) (a k) else 0 := by
      by_cases hd : ∃ k, d = Finsupp.single k 1
      · obtain ⟨k, rfl⟩ := hd
        rw [Finsupp.prod_single_index (by simp only [pow_zero]), pow_one, smul_eq_mul,
          Finset.sum_eq_single k
            (fun l _ hl ↦ if_neg fun h ↦ hl ((Finsupp.single_left_inj one_ne_zero).mp h).symm)
            (by simp only [Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff]), if_pos rfl]
      rw [Finset.sum_eq_zero fun k _ ↦ if_neg fun h ↦ hd ⟨k, h⟩]
      by_cases h0 : d = 0
      · subst h0
        rw [Finsupp.prod_zero_index, coeff_one, if_neg (Finsupp.single_ne_zero.mpr one_ne_zero),
          smul_zero]
      obtain ⟨k, hk⟩ := Finsupp.support_nonempty_iff.mpr h0
      rw [Finsupp.mem_support_iff] at hk
      have e := congrArg Finsupp.degree (Finsupp.single_add_erase k d)
      rw [map_add, Finsupp.degree_single] at e
      have h2 : 1 < d.degree := by
        by_contra hlt
        have hdk : d k = 1 := by omega
        have he : (Finsupp.erase k d).degree = 0 := by omega
        rw [Finsupp.degree_eq_zero_iff] at he
        exact hd ⟨k, by rw [← Finsupp.single_add_erase k d, he, add_zero, hdk]⟩
      refine (congrArg _ (coeff_of_lt_order ?_)).trans (smul_zero _)
      rw [Finsupp.degree_single]
      calc ((1 : ℕ) : ℕ∞) < (d.degree : ℕ∞) := by exact_mod_cast h2
        _ = ∑ s ∈ d.support, ((d s : ℕ) : ℕ∞) := by
          rw [Finsupp.degree_apply, Nat.cast_sum]
        _ ≤ ∑ s ∈ d.support, (a s ^ d s).order :=
          Finset.sum_le_sum fun s _ ↦ le_order_pow_of_constantCoeff_eq_zero _ (ha s)
        _ ≤ _ := le_order_prod _ _
    rw [coeff_subst (hasSubst_of_constantCoeff_zero ha), finsum_congr key,
      finsum_eq_sum_of_support_subset _ (s := Finset.univ.image fun k ↦ Finsupp.single k 1),
      Finset.sum_comm]
    · simp only [Finset.sum_ite_eq', Finset.mem_image, Finset.mem_univ, true_and,
        exists_apply_eq_apply, ↓reduceIte]
    · intro d hd
      by_contra hn
      exact hd (Finset.sum_eq_zero fun k _ ↦ if_neg fun h ↦ hn (by
        simp only [h, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range,
          exists_apply_eq_apply]))
  { obj := VerschiebungPair.lie
    map {P Q} (α : VerschiebungPair.Hom P Q) :=
      ⟨⟨⟨(α.lieMatrix *ᵥ ·), Matrix.mulVec_add _⟩,
        fun b x ↦ Matrix.mulVec_smul _ b x⟩,
      fun x ↦ by
        have hσα : ∀ i, ((α.toFun i).map (σ : B →+* B)).constantCoeff = 0 := fun i ↦ by
          rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
            α.constantCoeff_eq_zero, map_zero]
        have hJ : Q.lieMatrix * α.lieMatrix.map (σ : B →+* B) = α.lieMatrix * P.lieMatrix := by
          ext k j
          have h := congrArg (coeff (Finsupp.single j 1)) (congrFun α.map_v k)
          beta_reduce at h
          rw [chain _ _ P.isVerschiebungLift.constantCoeff_eq_zero, chain _ _ hσα] at h
          simp only [Matrix.mul_apply, VerschiebungPair.lieMatrix, VerschiebungPair.Hom.lieMatrix,
            Matrix.map_apply, Matrix.of_apply]
          exact h.symm
        show Q.lieMatrix *ᵥ (fun i ↦ (σ : B →+* B) ((α.lieMatrix *ᵥ x) i)) =
          α.lieMatrix *ᵥ (P.lieMatrix *ᵥ fun i ↦ (σ : B →+* B) (x i))
        rw [show (fun i ↦ (σ : B →+* B) ((α.lieMatrix *ᵥ x) i)) =
            α.lieMatrix.map (σ : B →+* B) *ᵥ fun i ↦ (σ : B →+* B) (x i) from
          funext fun i ↦ RingHom.map_mulVec _ _ _ i, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
          hJ]⟩
    map_id P := SemilinearPair.Hom.ext (LinearMap.ext fun (x : Fin P.dim → B) ↦ by
      have h1 : VerschiebungPair.Hom.lieMatrix (𝟙 P) = 1 := by
        ext i j
        rw [Matrix.one_apply]
        change coeff (Finsupp.single j 1) (X i : MvPowerSeries (Fin P.dim) B) = _
        rw [coeff_X]
        by_cases h : i = j
        · subst h; simp only [↓reduceIte]
        · rw [if_neg h, if_neg fun e ↦ h ((Finsupp.single_left_inj one_ne_zero).mp e).symm]
      show VerschiebungPair.Hom.lieMatrix (𝟙 P) *ᵥ x = x
      rw [h1, Matrix.one_mulVec])
    map_comp {P Q R} α β := SemilinearPair.Hom.ext (LinearMap.ext fun (x : Fin P.dim → B) ↦ by
      have h2 : VerschiebungPair.Hom.lieMatrix (α ≫ β) =
          VerschiebungPair.Hom.lieMatrix β * VerschiebungPair.Hom.lieMatrix α := by
        ext k j
        simp only [VerschiebungPair.Hom.lieMatrix, Matrix.of_apply, Matrix.mul_apply]
        exact chain _ _ (VerschiebungPair.Hom.constantCoeff_eq_zero α) j
      show VerschiebungPair.Hom.lieMatrix (α ≫ β) *ᵥ x =
        VerschiebungPair.Hom.lieMatrix β *ᵥ (VerschiebungPair.Hom.lieMatrix α *ᵥ x)
      rw [h2, Matrix.mulVec_mulVec]) }

variable {K : Type*} [Field K] [Algebra A K] {M : Type*} [AddCommGroup M] [Module B M] {h : ℕ}

/-- `(M, η) ↦ (G(M, η), v(M, η))`: the generalized Lubin–Tate formal `A`-module of
`(M, η)` in the basis `e` with its Verschiebung lift `v(M, η) = g⁻¹(D σ_* g(X))`, given
that `v(M, η)` is a homomorphism `σ*G(M, η) → G(M, η)` reducing to `𝒱` (results of
§30.1). `(M, η)` is recovered as `Lie` of the pair (a result).
See more: Hazewinkel, Formal Groups and Applications, §30.1, (30.1.30) 'Summing up'.
Catalogue: ht-con-the-pair-g-m-v-m-recovers-m. -/
def GeneralizedLubinTate.toVerschiebungPair [IsDomain A] [IsFractionRing A K] [IsLocalRing B]
    [Module.IsTorsionFree A B] {S : LubinTateSetting A π q B} {e : Module.Basis (Fin h) B M}
    {η : M →ₛₗ[(S.σ : B →+* B)] M} (G : GeneralizedLubinTate K S e η)
    (hv : G.toMvFormalAModule.IsVerschiebungLift π q S.σ (lubinTateVerschiebung K S e η)) :
    VerschiebungPair A π q S.σ :=
  ⟨h, G.toMvFormalAModule, lubinTateVerschiebung K S e η, hv⟩

variable (K) in
/-- A functor `LT : Mod_σ(B) → FG^h_{B,σ}`, `(M, η) ↦ (G(M, η), v(M, η))` in some basis of
`M`, with `Lie ∘ LT ≅ id`.
See more: Hazewinkel, Formal Groups and Applications, §30.2, (30.2.1).
Catalogue: ht-con-functors-lt-and-lie-between-mod-b-and-fg-h-b. -/
structure LubinTateFunctor [IsDomain A] [IsFractionRing A K] [IsLocalRing B]
    [Module.IsTorsionFree A B] (S : LubinTateSetting A π q B) where
  /-- The functor `LT`. -/
  toFunctor : SemilinearPair.{u, u} (S.σ : B →+* B) ⥤ VerschiebungPair A π q S.σ
  /-- `LT(M, η) = (G(M, η), v(M, η))` for a basis `e` of `M`. -/
  exists_obj (P : SemilinearPair.{u, u} (S.σ : B →+* B)) :
    ∃ (e : Module.Basis (Fin (toFunctor.obj P).dim) B P.carrier)
      (G : GeneralizedLubinTate K S e P.η)
      (hv : G.toMvFormalAModule.IsVerschiebungLift π q S.σ (lubinTateVerschiebung K S e P.η)),
      G.toVerschiebungPair hv = toFunctor.obj P
  /-- `Lie ∘ LT ≅ id`. -/
  lieIso :
    toFunctor ⋙ VerschiebungPair.lieFunctor ≅ 𝟭 (SemilinearPair.{u, u} (S.σ : B →+* B))

end FormalAModule
