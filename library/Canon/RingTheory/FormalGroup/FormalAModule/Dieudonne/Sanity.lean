import Canon.RingTheory.FormalGroup.FormalAModule.Dieudonne
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.Localization.BaseChange

noncomputable section

open MvPowerSeries CategoryTheory
open scoped Matrix

namespace FormalAModule.DieudonneSanity

/-- `(r X_i)(a) = r a_i`. -/
theorem subst_smul_X {B τ : Type*} [CommRing B] {m : ℕ} (r : B) (i : Fin m)
    (a : Fin m → MvPowerSeries τ B) :
    (r • X i : MvPowerSeries (Fin m) B).subst a = r • a i := by
  have e : (r • X i : MvPowerSeries (Fin m) B) =
      ((MvPolynomial.C r * MvPolynomial.X i : MvPolynomial (Fin m) B) :
        MvPowerSeries (Fin m) B) := by
    rw [MvPolynomial.coe_mul, MvPolynomial.coe_C, MvPolynomial.coe_X, smul_eq_C_mul]
  rw [e, subst_coe]
  simp [MvPolynomial.aeval_X, smul_eq_C_mul]
  rfl

/-- `(X_i + Y_i)(a) = a_{(0, i)} + a_{(1, i)}`. -/
theorem subst_add_X {B τ : Type*} [CommRing B] {m : ℕ} (i : Fin m)
    (a : Fin 2 × Fin m → MvPowerSeries τ B) :
    (X (0, i) + X (1, i) : MvPowerSeries (Fin 2 × Fin m) B).subst a = a (0, i) + a (1, i) := by
  have e : (X (0, i) + X (1, i) : MvPowerSeries (Fin 2 × Fin m) B) =
      ((MvPolynomial.X (0, i) + MvPolynomial.X (1, i) : MvPolynomial (Fin 2 × Fin m) B) :
        MvPowerSeries (Fin 2 × Fin m) B) := by
    rw [MvPolynomial.coe_add, MvPolynomial.coe_X, MvPolynomial.coe_X]
  rw [e, subst_coe, map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_X]

/-- `G_a^m(a, b) = a + b`. -/
theorem subst₂_additive {B τ : Type*} [CommRing B] {m : ℕ}
    (a b : Fin m → MvPowerSeries τ B) :
    MvFormalGroup.subst₂ (MvFormalGroup.additive B m).toFun a b = a + b := by
  funext i
  change (X (0, i) + X (1, i) : MvPowerSeries (Fin 2 × Fin m) B).subst _ = _
  rw [subst_add_X]
  rfl

/-- The additive formal `A`-module `G_a^m`, `ρ(a)(X) = aX`. -/
def additiveModule (A B : Type*) [CommRing A] [CommRing B] [Algebra A B] (m : ℕ) :
    MvFormalAModule A B m where
  law := MvFormalGroup.additive B m
  comm := ⟨by rw [subst₂_additive]; funext i; exact add_comm _ _⟩
  smul a i := algebraMap A B a • X i
  constantCoeff_smul a i := by simp
  smul_map_add a := by
    rw [subst₂_additive]
    funext i
    simp only [subst_smul_X, Pi.add_apply]
    exact smul_add _ _ _
  smul_add a b := by
    rw [subst₂_additive]
    funext i
    simp [add_smul]
  smul_mul a b := by
    funext i
    rw [subst_smul_X, smul_smul, map_mul]
  smul_one := by funext i; simp
  coeff_smul a i j := by
    rw [MvPowerSeries.coeff_smul, coeff_X]
    by_cases h : i = j
    · subst h; simp
    · rw [if_neg (fun h' ↦ h ((Finsupp.single_left_inj one_ne_zero).mp h').symm), if_neg h,
        mul_zero]

/-- `v = cX` on `𝔾_a` is a Verschiebung lift whenever `c ∈ πB`. -/
theorem isVerschiebungLift_additive {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (π : A) (q : ℕ) (σ : B →ₐ[A] B) (c : B) (hc : c ∈ Ideal.span {algebraMap A B π}) :
    (additiveModule A B 1).IsVerschiebungLift π q σ (fun _ ↦ c • X 0) where
  constantCoeff_eq_zero _ := by rw [smul_eq_C_mul, map_mul, constantCoeff_X, mul_zero]
  map_add := by
    funext i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    show (c • X 0 : MvPowerSeries (Fin 1) B).subst (fun j ↦
        ((X (0, j) + X (1, j) : MvPowerSeries (Fin 2 × Fin 1) B)).map (σ : B →+* B)) =
      (X (0, 0) + X (1, 0) : MvPowerSeries (Fin 2 × Fin 1) B).subst fun p ↦
        (c • X 0 : MvPowerSeries (Fin 1) B).subst fun j ↦
          (X (p.1, j) : MvPowerSeries (Fin 2 × Fin 1) B)
    simp only [subst_smul_X, subst_add_X]
    simp only [map_add, map_X, smul_add]
  map_smul a := by
    funext i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    show (c • X 0 : MvPowerSeries (Fin 1) B).subst (fun j ↦
        (algebraMap A B a • X j : MvPowerSeries (Fin 1) B).map (σ : B →+* B)) =
      (algebraMap A B a • X 0 : MvPowerSeries (Fin 1) B).subst fun _ ↦ c • X 0
    simp only [subst_smul_X]
    simp only [smul_eq_C_mul, map_mul, map_C, map_X, RingHom.coe_coe, AlgHom.commutes]
    ring
  map_reduce i := by
    have h2 : Ideal.Quotient.mk (Ideal.span {algebraMap A B π}) (algebraMap A B π) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    have hc0 : Ideal.Quotient.mk (Ideal.span {algebraMap A B π}) c = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hc
    show (c • X 0 : MvPowerSeries (Fin 1) B).map
        (Ideal.Quotient.mk (Ideal.span {algebraMap A B π}))
      = verschiebungSeries q ((algebraMap A B π • X i : MvPowerSeries (Fin 1) B).map
        (Ideal.Quotient.mk (Ideal.span {algebraMap A B π})))
    simp only [smul_eq_C_mul, map_mul, map_C, hc0, h2, map_zero, zero_mul]
    funext n
    exact (map_zero (coeff (q • n))).symm

/-- The swap `(a, b) ↦ (b, a)` of `ℤ × ℤ`, as a `ℤ`-algebra map. -/
def swapAlg : ℤ × ℤ →ₐ[ℤ] ℤ × ℤ :=
  (RingEquiv.prodComm : ℤ × ℤ ≃+* ℤ × ℤ).toRingHom.toIntAlgHom

/-- The swap, evaluated. -/
theorem swapAlg_apply (x : ℤ × ℤ) : (swapAlg : ℤ × ℤ →+* ℤ × ℤ) x = x.swap := rfl

/-- `(𝔾_a, 2X)` over `ℤ`, `π = q = 2`, `σ = id`. -/
abbrev twoPair : VerschiebungPair ℤ 2 2 (AlgHom.id ℤ ℤ) :=
  ⟨1, additiveModule ℤ ℤ 1, fun _ ↦ algebraMap ℤ ℤ 2 • X 0,
    isVerschiebungLift_additive _ _ _ _
    (Ideal.subset_span (Set.mem_singleton _))⟩

/-- `(𝔾_a, (2, 0)X)` over `ℤ × ℤ`, `π = q = 2`, `σ` the swap. -/
abbrev swapPair : VerschiebungPair ℤ 2 2 swapAlg :=
  ⟨1, additiveModule ℤ (ℤ × ℤ) 1,
    fun _ ↦ ((1, 0) * algebraMap ℤ (ℤ × ℤ) 2) • X 0,
    isVerschiebungLift_additive _ _ _ _
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _)))⟩

/-- The identity of `ℤ` is not a morphism `(ℤ, id) → (ℤ, 0)` of `Mod_id(ℤ)`: morphisms
commute with `η`.
Catalogue: ht-def-category-mod-b-of-semilinear-pairs. -/
theorem not_hom_id_to_zero :
    ∀ f : SemilinearPair.Hom (⟨ℤ, LinearMap.id⟩ : SemilinearPair.{0, 0} (RingHom.id ℤ))
      ⟨ℤ, 0⟩,
      f.toLinearMap ≠ LinearMap.id := by
  intro f hf
  have h := f.comm 1
  rw [hf] at h
  simp at h

/-- Over `ℤ × ℤ` with `σ` the swap, `(ℤ × ℤ, swap)` is an object of `Mod_σ(ℤ × ℤ)`
whose `η` is σ-semilinear but not linear: `η((1, 0)(1, 1)) = (0, 1) ≠ (1, 0) = (1, 0)η(1, 1)`.
Catalogue: ht-def-category-mod-b-of-semilinear-pairs. -/
theorem exists_semilinearPair_not_linear :
    ∃ (P : SemilinearPair.{0, 0} (swapAlg : ℤ × ℤ →+* ℤ × ℤ)) (b : ℤ × ℤ)
      (x : P.carrier),
      P.η (b • x) ≠ b • P.η x :=
  ⟨⟨ℤ × ℤ,
    { toFun := Prod.swap, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }⟩,
    (1, 0), (1, 1), fun h ↦ absurd (congrArg Prod.fst h : (0 : ℤ) = 1) (by decide)⟩

/-- Over `B = ℤ × ℤ` (`σ = id`) no object of `Mod_σ(B)` has `(2, 2)`-torsion: its module is
free and `(2, 2)` is regular in `ℤ × ℤ`. (Stated over `ℤ × ℤ`, not `ℤ`, so that the
`Module ℤ` instance of the object is the only one in play.)
Catalogue: ht-def-category-mod-b-of-semilinear-pairs. -/
theorem eq_zero_of_two_two_smul (P : SemilinearPair.{0, 0} (RingHom.id (ℤ × ℤ)))
    (x : P.carrier) (hx : ((2, 2) : ℤ × ℤ) • x = 0) : x = 0 := by
  have hr : IsRegular ((2, 2) : ℤ × ℤ) :=
    ⟨fun a b hab ↦ Prod.ext (by simpa using congrArg Prod.fst hab)
        (by simpa using congrArg Prod.snd hab),
      fun a b hab ↦ Prod.ext (by simpa using congrArg Prod.fst hab)
        (by simpa using congrArg Prod.snd hab)⟩
  exact hr.isSMulRegular
    (by rw [hx, smul_zero] : ((2, 2) : ℤ × ℤ) • x = ((2, 2) : ℤ × ℤ) • 0)

/-- The rank-0 object `(Fin 0 → B, 0)` is a zero object of `Mod_σ(B)`, for every `B`, `σ`:
it has exactly one morphism to and from every object.
Catalogue: ht-def-category-mod-b-of-semilinear-pairs. -/
theorem isZero_finZero {B : Type*} [CommRing B] (σ : B →+* B) :
    Limits.IsZero (⟨Fin 0 → B, 0⟩ : SemilinearPair σ) := by
  refine ⟨fun P ↦ ⟨{ default := ⟨0, fun x ↦ ?_⟩, uniq := fun f ↦ ?_ }⟩,
    fun P ↦ ⟨{ default := ⟨0, fun _ ↦ Subsingleton.elim _ _⟩, uniq := fun f ↦ ?_ }⟩⟩
  · rw [LinearMap.zero_apply, map_zero, LinearMap.zero_apply]
  · refine SemilinearPair.Hom.ext (LinearMap.ext fun (x : Fin 0 → B) ↦ ?_)
    rw [Subsingleton.elim x 0, map_zero, map_zero]
  · exact SemilinearPair.Hom.ext (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)

/-- `(𝔾_a, 2X)` over `ℤ` (`π = q = 2`, `σ = id`) is an object: `2X` lifts `𝒱 = 0` of
`Ḡ_a`.
Catalogue: ht-def-category-fg-h-b-of-formal-a-modules-with-verschiebung-type-h. -/
theorem isVerschiebungLift_two :
    (additiveModule ℤ ℤ 1).IsVerschiebungLift 2 2 (AlgHom.id ℤ ℤ)
      (fun _ ↦ algebraMap ℤ ℤ 2 • X 0) :=
  twoPair.isVerschiebungLift

/-- `(𝔾_a, X)` over `ℤ` (`π = q = 2`) is not an object: `X` does not reduce mod `2` to
`𝒱 = 0`.
Catalogue: ht-def-category-fg-h-b-of-formal-a-modules-with-verschiebung-type-h. -/
theorem not_isVerschiebungLift_X :
    ¬ (additiveModule ℤ ℤ 1).IsVerschiebungLift 2 2 (AlgHom.id ℤ ℤ) (fun _ ↦ X 0) := by
  intro h
  have h2 : Ideal.Quotient.mk (Ideal.span {algebraMap ℤ ℤ 2}) (algebraMap ℤ ℤ 2) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hr := congrArg (coeff (Finsupp.single (0 : Fin 1) 1)) (h.map_reduce 0)
  change coeff (Finsupp.single (0 : Fin 1) 1) ((X 0 : MvPowerSeries (Fin 1) ℤ).map
      (Ideal.Quotient.mk (Ideal.span {algebraMap ℤ ℤ 2}))) =
    coeff (Finsupp.single (0 : Fin 1) 1) (verschiebungSeries 2
      ((algebraMap ℤ ℤ 2 • X 0 : MvPowerSeries (Fin 1) ℤ).map
        (Ideal.Quotient.mk (Ideal.span {algebraMap ℤ ℤ 2})))) at hr
  rw [smul_eq_C_mul, map_mul, map_C, h2, map_zero, zero_mul, coeff_map, coeff_X, if_pos rfl] at hr
  have h1 := Ideal.mem_span_singleton.mp
    (Ideal.Quotient.eq_zero_iff_mem.mp (hr.trans (map_zero (coeff (2 • Finsupp.single 0 1)))))
  exact absurd h1 (by norm_num)

/-- Over `ℤ × ℤ` with `σ` the swap, `(1, 0)X` is not an endomorphism of `(𝔾_a, (2, 0)X)`:
`α(v(X)) = (2, 0)X` but `v'(σ_*α(X)) = (2, 0)(0, 1)X = 0`.
Catalogue: ht-def-category-fg-h-b-of-formal-a-modules-with-verschiebung-type-h. -/
theorem not_hom_swapPair :
    ∀ f : VerschiebungPair.Hom swapPair swapPair,
      f.toFun ≠ fun _ ↦ ((1, 0) : ℤ × ℤ) • X 0 := by
  intro f hf
  have h := congrArg (coeff (Finsupp.single (0 : Fin 1) 1)) (congrFun f.map_v 0)
  simp [hf, swapPair, subst_smul_X, coeff_map, coeff_X, swapAlg_apply, Prod.ext_iff] at h

/-- The matrix (`semilinearMatrix`) of `x ↦ D σ(x)` in the standard basis of `Bⁿ` is `D`.
Catalogue: ht-con-functors-lt-and-lie-between-mod-b-and-fg-h-b. -/
theorem semilinearMatrix_lieSemilinear {B : Type*} [CommRing B] (τ : B →+* B) {n : ℕ}
    (D : Matrix (Fin n) (Fin n) B) :
    semilinearMatrix (Pi.basisFun B (Fin n)) (lieSemilinear τ D) = D := by
  ext i j
  have hs : (fun k ↦ τ ((Pi.single j (1 : B) : Fin n → B) k)) = Pi.single j 1 := by
    funext k
    by_cases h : k = j
    · subst h; simp
    · simp [h]
  simp only [semilinearMatrix, Matrix.of_apply, Pi.basisFun_repr, Pi.basisFun_apply]
  change (D *ᵥ fun k ↦ τ ((Pi.single j (1 : B) : Fin n → B) k)) i = D i j
  rw [hs, Matrix.mulVec_single_one]
  rfl

/-- `σ` acts before `D`: over `ℤ × ℤ` with the swap, `x ↦ (1, 0) σ(x)` kills `(1, 0)`
(whereas `σ((1, 0)(1, 0)) = (0, 1)`).
Catalogue: ht-con-functors-lt-and-lie-between-mod-b-and-fg-h-b. -/
theorem lieSemilinear_swap :
    lieSemilinear (swapAlg : ℤ × ℤ →+* ℤ × ℤ)
      (.of fun _ _ ↦ ((1, 0) : ℤ × ℤ) : Matrix (Fin 1) (Fin 1) _)
      (fun _ ↦ (1, 0)) = 0 := by
  change (Matrix.of fun _ _ ↦ ((1, 0) : ℤ × ℤ) : Matrix (Fin 1) (Fin 1) _) *ᵥ
    (fun k ↦ (swapAlg : ℤ × ℤ →+* ℤ × ℤ) ((fun _ ↦ ((1, 0) : ℤ × ℤ)) k)) = 0
  funext i
  simp [Matrix.mulVec, dotProduct, swapAlg_apply]

/-- `Lie(𝔾_a, 2X)` over `ℤ` is `(ℤ, x ↦ 2x)`: its `η` sends `1` to `2`.
Catalogue: ht-con-functors-lt-and-lie-between-mod-b-and-fg-h-b. -/
theorem lieFunctor_obj_twoPair :
    (VerschiebungPair.lieFunctor.obj twoPair).η
      (fun _ ↦ 1 : (VerschiebungPair.lieFunctor.obj twoPair).carrier) =
        (fun _ ↦ 2 : Fin 1 → ℤ) := by
  change VerschiebungPair.lieMatrix twoPair *ᵥ
      (fun k ↦ (AlgHom.id ℤ ℤ : ℤ →+* ℤ) ((fun _ ↦ (1 : ℤ)) k))
    = fun _ ↦ 2
  funext i
  simp [Matrix.mulVec, dotProduct, VerschiebungPair.lieMatrix, twoPair]
  rw [two_mul, map_add, coeff_X, if_pos rfl]
  rfl

section LT

variable {A K B : Type*} [CommRing A] [Field K] [Algebra A K] [CommRing B] [Algebra A B]
  [IsDomain A] [IsFractionRing A K] [IsLocalRing B] [Module.IsTorsionFree A B] {π : A} {q : ℕ}
  {S : LubinTateSetting A π q B}

/-- Catalogue: ht-con-functors-lt-and-lie-between-mod-b-and-fg-h-b. -/
theorem nonempty_lie_obj_iso (L : LubinTateFunctor K S) (P : SemilinearPair (S.σ : B →+* B)) :
    Nonempty (VerschiebungPair.lieFunctor.obj (L.toFunctor.obj P) ≅ P) :=
  ⟨L.lieIso.app P⟩

/-- Catalogue: ht-con-functors-lt-and-lie-between-mod-b-and-fg-h-b. -/
theorem nonempty_basis_LT_obj (L : LubinTateFunctor K S) (P : SemilinearPair (S.σ : B →+* B)) :
    Nonempty (Module.Basis (Fin (L.toFunctor.obj P).dim) B P.carrier) :=
  (L.exists_obj P).elim fun e _ ↦ ⟨e⟩

variable {M : Type*} [AddCommGroup M] [Module B M]

/-- At `M = 0` (`h = 0`), `Lie` of `(G(M, η), v(M, η))` is the zero module, as `M` is.
Catalogue: ht-con-the-pair-g-m-v-m-recovers-m. -/
theorem subsingleton_lie_toVerschiebungPair {e : Module.Basis (Fin 0) B M}
    {η : M →ₛₗ[(S.σ : B →+* B)] M} (G : GeneralizedLubinTate K S e η)
    (hv : G.toMvFormalAModule.IsVerschiebungLift π q S.σ (lubinTateVerschiebung K S e η)) :
    Subsingleton (G.toVerschiebungPair hv).lie.carrier :=
  inferInstanceAs (Subsingleton (Fin 0 → B))

/-- `G(M, η)` has dimension the rank of `M`.
Catalogue: ht-con-the-pair-g-m-v-m-recovers-m. -/
theorem dim_toVerschiebungPair {h : ℕ} {e : Module.Basis (Fin h) B M}
    {η : M →ₛₗ[(S.σ : B →+* B)] M} (G : GeneralizedLubinTate K S e η)
    (hv : G.toMvFormalAModule.IsVerschiebungLift π q S.σ (lubinTateVerschiebung K S e η)) :
    (G.toVerschiebungPair hv).dim = Module.finrank B M := by
  rw [Module.finrank_eq_card_basis e, Fintype.card_fin]
  rfl

end LT

/-- The Jacobian chain rule, `∂_j f(a) = Σ_k ∂_k f · ∂_j a_k` for `a(0) = 0`. -/
theorem coeff_single_subst {B : Type*} [CommRing B] {m n : ℕ} (f : MvPowerSeries (Fin n) B)
    (a : Fin n → MvPowerSeries (Fin m) B) (ha : ∀ k, (a k).constantCoeff = 0) (j : Fin m) :
    coeff (Finsupp.single j 1) (f.subst a) =
      ∑ k, coeff (Finsupp.single k 1) f * coeff (Finsupp.single j 1) (a k) := by
  classical
  have key (d : Fin n →₀ ℕ) :
      coeff d f • coeff (Finsupp.single j 1) (d.prod fun s e ↦ a s ^ e) =
      ∑ k, if d = Finsupp.single k 1 then
        coeff (Finsupp.single k 1) f * coeff (Finsupp.single j 1) (a k) else 0 := by
    by_cases hd : ∃ k, d = Finsupp.single k 1
    · obtain ⟨k, rfl⟩ := hd
      rw [Finsupp.prod_single_index (h := fun s e ↦ a s ^ e) (pow_zero (a k)), pow_one,
        smul_eq_mul, Finset.sum_eq_single k
          (fun l _ hl ↦ if_neg fun h ↦ hl ((Finsupp.single_left_inj one_ne_zero).mp h).symm)
          (fun h ↦ absurd (Finset.mem_univ k) h), if_pos rfl]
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
    refine hd (Finset.sum_eq_zero fun k _ ↦ if_neg fun h ↦ hn ?_)
    rw [h]
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ k))

/-- If `f` has linear part the identity, so has its compositional inverse `f⁻¹`. -/
theorem coeff_single_compInv {R : Type*} [CommRing R] {h : ℕ}
    (f : Fin h → MvPowerSeries (Fin h) R)
    (hf : ∀ i j, coeff (Finsupp.single j 1) (f i) = (1 : Matrix (Fin h) (Fin h) R) i j)
    (i k : Fin h) :
    coeff (Finsupp.single k 1) (compInv f i) = (1 : Matrix (Fin h) (Fin h) R) i k := by
  classical
  change coeff (Finsupp.single k 1) ((fun (g : Fin h → MvPowerSeries (Fin h) R) (j : Fin h) ↦
    (X j : MvPowerSeries (Fin h) R) - (f j - X j).subst g)^[(Finsupp.single k 1).degree] X i) = _
  rw [Finsupp.degree_single, Function.iterate_one, subst_self, id, map_sub, map_sub, hf, coeff_X,
    Matrix.one_apply]
  by_cases hik : i = k
  · subst hik; simp
  · rw [if_neg fun h ↦ hik ((Finsupp.single_left_inj one_ne_zero).mp h).symm, if_neg hik,
      sub_zero, sub_zero]

/-- The compositional inverse of `X` is `X`. -/
theorem compInv_X {R : Type*} [CommRing R] {m : ℕ} :
    compInv (X : Fin m → MvPowerSeries (Fin m) R) = X := by
  funext i
  ext n
  have hfix : (fun (g : Fin m → MvPowerSeries (Fin m) R) (j : Fin m) ↦
      (X j : MvPowerSeries (Fin m) R) - ((X j : MvPowerSeries (Fin m) R) - X j).subst g) =
      fun _ ↦ X := by
    funext g j
    rw [sub_self, ← MvPolynomial.coe_zero, subst_coe, map_zero, sub_zero]
  change coeff n ((fun (g : Fin m → MvPowerSeries (Fin m) R) (j : Fin m) ↦
    (X j : MvPowerSeries (Fin m) R) - ((X j : MvPowerSeries (Fin m) R) - X j).subst g)^[n.degree]
      X i) = _
  rw [hfix, Function.iterate_fixed rfl]

/-- The coefficient of `Xⁿ` in `𝒱_q(f)` is that of `X^{qn}` in `f`. -/
theorem coeff_verschiebungSeries {R : Type*} [CommRing R] {m : ℕ} (q : ℕ)
    (f : MvPowerSeries (Fin m) R) (n : Fin m →₀ ℕ) :
    coeff n (verschiebungSeries q f) = coeff (q • n) f := rfl

section LTRecovery

open scoped TensorProduct

universe u

variable {A B K : Type*} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [CommRing B] [Algebra A B] [IsLocalRing B] [Module.IsTorsionFree A B]

omit [IsLocalRing B] in
/-- `b ↦ b ⊗ 1` is injective on `B → B ⊗_A K` for `B` torsion free over the domain
`A` (`K ⊗_A B` is the localization of `B` at `A ∖ {0}`). -/
theorem includeLeft_injective_of_isTorsionFree :
    Function.Injective (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[A] K) := by
  rw [injective_iff_map_eq_zero]
  intro b hb
  have hloc : IsLocalizedModule (nonZeroDivisors A) (TensorProduct.mk A K B 1) :=
    (isLocalizedModule_iff_isBaseChange (nonZeroDivisors A) K _).mpr
      (TensorProduct.isBaseChange A B K)
  have h1 : (TensorProduct.mk A K B 1) b = 0 := by
    have := congrArg (TensorProduct.comm A B K) hb
    simpa [Algebra.TensorProduct.includeLeftRingHom_apply] using this
  obtain ⟨⟨s, hs⟩, hsb⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors A) _).mp h1
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  exact (Module.isTorsionFree_iff_smul_eq_zero.mp inferInstance s b hsb).resolve_left hs0

omit [IsDomain A] [IsFractionRing A K] [IsLocalRing B] [Module.IsTorsionFree A B] in
/-- The linear part of the logarithm `g` is the identity, for every `π` and `q`
(`a_0 = 1` at `X_j = X_j^{q^0}`). -/
theorem coeff_single_lubinTateLog {π : A} {q h : ℕ} (σ : B →ₐ[A] B)
    (D : Matrix (Fin h) (Fin h) B) (i j : Fin h) :
    coeff (Finsupp.single j 1) (lubinTateLog K π q σ D i) =
      (1 : Matrix (Fin h) (Fin h) (B ⊗[A] K)) i j := by
  classical
  change (∑ l : Fin h, _) = _
  rw [Finset.sum_eq_single j (fun l _ hl ↦ ?_) (fun h ↦ absurd (Finset.mem_univ j) h)]
  · rw [Finsupp.single_eq_same, Nat.log_one_right, pow_zero, if_pos rfl]
    rfl
  · rw [Finsupp.single_eq_of_ne hl, Nat.log_zero_right, pow_zero,
      if_neg fun h ↦ hl ((Finsupp.single_left_inj one_ne_zero).mp h).symm]

omit [IsDomain A] [IsFractionRing A K] [IsLocalRing B] [Module.IsTorsionFree A B] in
/-- The logarithm `g` has no constant term. -/
theorem constantCoeff_lubinTateLog {π : A} {q h : ℕ} (σ : B →ₐ[A] B)
    (D : Matrix (Fin h) (Fin h) B) (i : Fin h) :
    (lubinTateLog K π q σ D i).constantCoeff = 0 := by
  classical
  rw [← coeff_zero_eq_constantCoeff_apply]
  change (∑ l : Fin h, _) = _
  refine Finset.sum_eq_zero fun l _ ↦ if_neg fun h ↦ ?_
  rw [Finsupp.coe_zero, Pi.zero_apply, Nat.log_zero_right, pow_zero] at h
  exact Finsupp.single_ne_zero.mpr one_ne_zero h.symm

section Recovery

variable {π : A} {q : ℕ} {S : LubinTateSetting A π q B} {M : Type*} [AddCommGroup M]
  [Module B M]

/-- `η = Lie(v(M, η))`: when the defining property of `lubinTateVerschiebung` is satisfiable
(some `v` over `B` maps to `g⁻¹(D σ_* g(X))` over `B ⊗_A K`, a result of §30.1), the matrix
`J(v(M, η))` of `Lie(v(M, η))` is the matrix `D(η)` of `η` in the basis `e`, with the
convention of `semilinearMatrix` (`η(x)` has coordinates `D σ(x)`).
Catalogue: ht-con-the-pair-g-m-v-m-recovers-m. -/
theorem lieMatrix_toVerschiebungPair {h : ℕ} {e : Module.Basis (Fin h) B M}
    {η : M →ₛₗ[(S.σ : B →+* B)] M} (G : GeneralizedLubinTate K S e η)
    (hv : G.toMvFormalAModule.IsVerschiebungLift π q S.σ (lubinTateVerschiebung K S e η))
    (hex : ∃ v : Fin h → MvPowerSeries (Fin h) B, ∀ i,
      MvPowerSeries.map (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[A] K) (v i) =
        (compInv (lubinTateLog K π q S.σ (semilinearMatrix e η)) i).subst fun j ↦ ∑ k,
          (semilinearMatrix e η j k ⊗ₜ[A] (1 : K)) •
            MvPowerSeries.map (Algebra.TensorProduct.map S.σ (AlgHom.id A K)).toRingHom
              (lubinTateLog K π q S.σ (semilinearMatrix e η) k)) :
    VerschiebungPair.lieMatrix (G.toVerschiebungPair hv) = semilinearMatrix e η := by
  classical
  set D := semilinearMatrix e η
  set g := lubinTateLog K π q S.σ D
  set a : Fin h → MvPowerSeries (Fin h) (B ⊗[A] K) := fun j ↦
    ∑ k, (D j k ⊗ₜ[A] (1 : K)) •
      MvPowerSeries.map (Algebra.TensorProduct.map S.σ (AlgHom.id A K)).toRingHom (g k)
  have hs : ∀ i, MvPowerSeries.map (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[A] K)
      (lubinTateVerschiebung K S e η i) = (compInv g i).subst a :=
    Classical.epsilon_spec hex
  have ha : ∀ k j, coeff (Finsupp.single j 1) (a k) = D k j ⊗ₜ[A] (1 : K) := by
    intro k j
    simp only [a, map_sum, MvPowerSeries.coeff_smul, coeff_map, g, coeff_single_lubinTateLog,
      Matrix.one_apply, apply_ite, map_one, map_zero, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  have ha0 : ∀ k, (a k).constantCoeff = 0 := by
    intro k
    rw [map_sum]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [← coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_smul, coeff_map,
      coeff_zero_eq_constantCoeff_apply, constantCoeff_lubinTateLog, map_zero, mul_zero]
  refine Matrix.ext fun (i j : Fin h) ↦ ?_
  change coeff (Finsupp.single j 1) (lubinTateVerschiebung K S e η i) = D i j
  apply includeLeft_injective_of_isTorsionFree (A := A) (B := B) (K := K)
  rw [← coeff_map, hs, coeff_single_subst _ _ ha0,
    Finset.sum_congr rfl fun k _ ↦ by
      rw [coeff_single_compInv g (coeff_single_lubinTateLog S.σ D), ha],
    Finset.sum_eq_single i (fun k _ hk ↦ by rw [Matrix.one_apply_ne hk.symm, zero_mul])
      (fun h ↦ absurd (Finset.mem_univ i) h),
    Matrix.one_apply_eq, one_mul, Algebra.TensorProduct.includeLeftRingHom_apply]

end Recovery

omit [IsDomain A] [IsFractionRing A K] [IsLocalRing B] [Module.IsTorsionFree A B] in
/-- At `π = 0` the logarithm `g` is `X`, for every `q` (`a_{k+1} = 0⁻¹ ⋯ = 0`). -/
theorem lubinTateLog_zero_eq_X {q h : ℕ} (σ : B →ₐ[A] B) (D : Matrix (Fin h) (Fin h) B) :
    lubinTateLog K (0 : A) q σ D = X := by
  classical
  funext i
  ext n
  rw [coeff_X]
  change (∑ j : Fin h, _) = _
  have key : ∀ j, (if n = Finsupp.single j (q ^ Nat.log q (n j)) then
      lubinTateLogCoeff K (0 : A) σ D (Nat.log q (n j)) i j else 0) =
      if n = Finsupp.single j 1 then (1 : Matrix (Fin h) (Fin h) (B ⊗[A] K)) i j else 0 := by
    intro j
    rcases hk : Nat.log q (n j) with _ | k
    · rw [pow_zero]; rfl
    · rw [lubinTateLogCoeff, map_zero, inv_zero, TensorProduct.tmul_zero, zero_smul,
        Matrix.zero_apply, ite_self, if_neg]
      rintro rfl
      simp at hk
  rw [Finset.sum_congr rfl fun j _ ↦ key j, Finset.sum_eq_single i
    (fun j _ hj ↦ by rw [Matrix.one_apply_ne (Ne.symm hj), ite_self]) (by simp),
    Matrix.one_apply_eq]

omit [IsDomain A] [IsFractionRing A K] [IsLocalRing B] [Module.IsTorsionFree A B] in
/-- At `q = 1` the logarithm `g` is `X`, for every `π` (`Nat.log 1 = 0`). -/
theorem lubinTateLog_one_eq_X {π : A} {h : ℕ} (σ : B →ₐ[A] B)
    (D : Matrix (Fin h) (Fin h) B) :
    lubinTateLog K π 1 σ D = X := by
  classical
  funext i
  ext n
  rw [coeff_X]
  change (∑ j : Fin h, _) = _
  have key : ∀ j, (if n = Finsupp.single j (1 ^ Nat.log 1 (n j)) then
      lubinTateLogCoeff K π σ D (Nat.log 1 (n j)) i j else 0) =
      if n = Finsupp.single j 1 then (1 : Matrix (Fin h) (Fin h) (B ⊗[A] K)) i j else 0 := by
    intro j
    rw [Nat.log_one_left, pow_zero]; rfl
  rw [Finset.sum_congr rfl fun j _ ↦ key j, Finset.sum_eq_single i
    (fun j _ hj ↦ by rw [Matrix.one_apply_ne (Ne.symm hj), ite_self]) (by simp),
    Matrix.one_apply_eq]

/-- `x ↦ σ(x)` on `B¹`, a σ-semilinear endomorphism. -/
def sigmaSemilinear {B : Type u} [CommRing B] (σ : B →+* B) :
    (Fin 1 → B) →ₛₗ[σ] (Fin 1 → B) where
  toFun x i := σ (x i)
  map_add' x y := funext fun i ↦ map_add σ (x i) (y i)
  map_smul' b x := funext fun i ↦ map_mul σ b (x i)

/-- The object `(B, x ↦ σ(x))` of `Mod_σ(B)`. -/
def sigmaPair {B : Type u} [CommRing B] (σ : B →+* B) : SemilinearPair.{u, u} σ :=
  ⟨Fin 1 → B, sigmaSemilinear σ⟩

/-- If `g = X` for every `D`, there is no functor `LT`: at `(B, σ)` the lift
`v = D X ≡ 𝒱_q(π X)` mod `πB` puts `D` in `πB`, so `η(M) ⊆ πM`, but `η(1) = 1`. -/
theorem isEmpty_lubinTateFunctor_of_log_eq_X {B : Type u} [CommRing B] [Algebra A B]
    [IsLocalRing B] [Module.IsTorsionFree A B] {π : A} {q : ℕ} (S : LubinTateSetting A π q B)
    (hlog : ∀ {h : ℕ} (D : Matrix (Fin h) (Fin h) B), lubinTateLog K π q S.σ D = X) :
    IsEmpty (LubinTateFunctor K S) := by
  classical
  refine ⟨fun L ↦ ?_⟩
  have inj := includeLeft_injective_of_isTorsionFree (A := A) (B := B) (K := K)
  set P := sigmaPair (S.σ : B →+* B)
  obtain ⟨e, G, hv, -⟩ := L.exists_obj P
  set D := semilinearMatrix e P.η
  set I := Ideal.span {algebraMap A B π}
  have hρ : ∀ i, G.smul π i = algebraMap A B π • X i := by
    intro i
    have h := G.log_smul π i
    rw [hlog, subst_X (hasSubst_of_constantCoeff_zero fun j ↦ by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
        G.constantCoeff_smul, map_zero])] at h
    ext d
    apply inj
    rw [← coeff_map, h, MvPowerSeries.coeff_smul, MvPowerSeries.coeff_smul, map_mul, coeff_X,
      coeff_X]
    split_ifs <;> simp [Algebra.TensorProduct.algebraMap_apply,
      Algebra.TensorProduct.includeLeftRingHom_apply]
  have hrhs : ∀ i, (compInv (lubinTateLog K π q S.σ D) i).subst
      (fun j ↦ ∑ k, (D j k ⊗ₜ[A] (1 : K)) •
        MvPowerSeries.map (Algebra.TensorProduct.map S.σ (AlgHom.id A K)).toRingHom
          (lubinTateLog K π q S.σ D k)) = ∑ k, (D i k ⊗ₜ[A] (1 : K)) • X k := by
    intro i
    rw [hlog, compInv_X]
    simp only [map_X]
    exact subst_X (hasSubst_of_constantCoeff_zero fun j ↦ by simp) i
  have hs : ∀ i, MvPowerSeries.map (Algebra.TensorProduct.includeLeftRingHom :
        B →+* B ⊗[A] K) (lubinTateVerschiebung K S e P.η i) =
      ∑ k, (D i k ⊗ₜ[A] (1 : K)) • X k := by
    intro i
    rw [← hrhs i]
    refine Classical.epsilon_spec (p := fun v : Fin _ → MvPowerSeries (Fin _) B ↦
      ∀ i, MvPowerSeries.map (Algebra.TensorProduct.includeLeftRingHom :
        B →+* B ⊗[A] K) (v i) =
        (compInv (lubinTateLog K π q S.σ D) i).subst
          fun j ↦ ∑ k, (D j k ⊗ₜ[A] (1 : K)) •
            MvPowerSeries.map (Algebra.TensorProduct.map S.σ (AlgHom.id A K)).toRingHom
              (lubinTateLog K π q S.σ D k))
      ⟨fun i ↦ ∑ k, D i k • X k, fun i ↦ ?_⟩ i
    rw [hrhs i, map_sum]
    simp only [smul_eq_C_mul, map_mul, map_C, map_X,
      Algebra.TensorProduct.includeLeftRingHom_apply]
  have hc : ∀ i j, coeff (Finsupp.single j 1) (lubinTateVerschiebung K S e P.η i) = D i j := by
    intro i j
    apply inj
    rw [← coeff_map, hs, map_sum, Finset.sum_eq_single j (fun k _ hk ↦ by
        rw [MvPowerSeries.coeff_smul, coeff_X,
          if_neg fun h ↦ hk ((Finsupp.single_left_inj one_ne_zero).mp h).symm, mul_zero])
        (fun h ↦ absurd (Finset.mem_univ _) h),
      MvPowerSeries.coeff_smul, coeff_X, if_pos rfl, mul_one]
    rfl
  have hD : ∀ i j, D i j ∈ I := by
    intro i j
    have hr := congrArg (coeff (Finsupp.single j 1)) (hv.map_reduce i)
    rw [coeff_map, hc, coeff_verschiebungSeries, coeff_map, hρ, MvPowerSeries.coeff_smul,
      map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _),
      zero_mul] at hr
    exact Ideal.Quotient.eq_zero_iff_mem.mp hr
  have hη : ∀ x : Fin 1 → B, P.η x 0 ∈ I := by
    intro x
    let ev : P.carrier →+ B :=
      { toFun := fun y ↦ (y : Fin 1 → B) 0, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    change ev (P.η x) ∈ I
    rw [← e.sum_repr x, map_sum, map_sum]
    refine Ideal.sum_mem _ fun j _ ↦ ?_
    rw [LinearMap.map_smulₛₗ, ← e.sum_repr (P.η (e j)), Finset.smul_sum, map_sum]
    refine Ideal.sum_mem _ fun i _ ↦ ?_
    rw [smul_smul]
    change (_ * _) * ev (e i) ∈ I
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (hD i j))
  have h1 : (1 : B) ∈ IsLocalRing.maximalIdeal B := by
    have h := hη fun _ ↦ 1
    change (S.σ : B →+* B) 1 ∈ I at h
    rw [map_one] at h
    exact S.maximalIdeal_eq ▸ h
  exact (IsLocalRing.maximalIdeal.isMaximal B).ne_top ((Ideal.eq_top_iff_one _).mpr h1)

/-- There is no functor `LT` at any setting with `π = 0` (there `g = X`), for any `A`, `B`,
`q`: the lift `v(M, η) = D X` of `(B, σ)` must reduce mod `πB = 0` to `𝒱_q(0) = 0`.
Catalogue: ht-con-functors-lt-and-lie-between-mod-b-and-fg-h-b. -/
theorem isEmpty_lubinTateFunctor_of_pi_eq_zero {B : Type u} [CommRing B] [Algebra A B]
    [IsLocalRing B] [Module.IsTorsionFree A B] {q : ℕ} (S : LubinTateSetting A 0 q B) :
    IsEmpty (LubinTateFunctor K S) :=
  isEmpty_lubinTateFunctor_of_log_eq_X S fun D ↦ lubinTateLog_zero_eq_X S.σ D

/-- There is no functor `LT` at any setting with `q = 1` (there `g = X`), for any `A`, `B`,
`π`: the lift `v(M, η) = D X` of `(B, σ)` must reduce mod `πB` to `[π]_G = π X`.
Catalogue: ht-con-functors-lt-and-lie-between-mod-b-and-fg-h-b. -/
theorem isEmpty_lubinTateFunctor_of_q_eq_one {B : Type u} [CommRing B] [Algebra A B]
    [IsLocalRing B] [Module.IsTorsionFree A B] {π : A} (S : LubinTateSetting A π 1 B) :
    IsEmpty (LubinTateFunctor K S) :=
  isEmpty_lubinTateFunctor_of_log_eq_X S fun D ↦ lubinTateLog_one_eq_X S.σ D

end LTRecovery

/-- `1 + g` as a unit of `ℤ[[τ]]`, for `g` without constant term. -/
def onePlus {τ : Type*} (g : MvPowerSeries τ ℤ) (hg : g.constantCoeff = 0) :
    (MvPowerSeries τ ℤ)ˣ :=
  ((isUnit_iff_constantCoeff (φ := 1 + g)).mpr
    (by rw [map_add, hg, add_zero, map_one]; exact isUnit_one)).unit

/-- The value of `onePlus`. -/
theorem val_onePlus {τ : Type*} (g : MvPowerSeries τ ℤ) (hg : g.constantCoeff = 0) :
    (onePlus g hg : MvPowerSeries τ ℤ) = 1 + g := by
  unfold onePlus; exact IsUnit.unit_spec _

/-- `onePlus` depends only on `g`. -/
theorem onePlus_congr {τ : Type*} {g g' : MvPowerSeries τ ℤ} (hg : g.constantCoeff = 0)
    (hg' : g'.constantCoeff = 0) (h : g = g') : onePlus g hg = onePlus g' hg' := by
  subst h; rfl

/-- `f(X)` has `X`-coefficient the constant coefficient of `f` after multiplying by `X`. -/
theorem coeff_mul_X_single {τ : Type*} (f : MvPowerSeries τ ℤ) (i : τ) :
    coeff (Finsupp.single i 1) (f * X i) = f.constantCoeff := by
  rw [X_def, coeff_mul_monomial, if_pos le_rfl, tsub_self, mul_one,
    coeff_zero_eq_constantCoeff_apply]

/-- `(1 + g)^a` has constant coefficient `1`. -/
theorem constantCoeff_onePlus_zpow {τ : Type*} (g : MvPowerSeries τ ℤ)
    (hg : g.constantCoeff = 0) (a : ℤ) :
    (↑(onePlus g hg ^ a) : MvPowerSeries τ ℤ).constantCoeff = 1 := by
  have h :
      Units.map (constantCoeff : MvPowerSeries τ ℤ →+* ℤ).toMonoidHom (onePlus g hg) = 1 :=
    Units.ext (by simp [val_onePlus, hg])
  have h' := Units.coe_map (constantCoeff : MvPowerSeries τ ℤ →+* ℤ).toMonoidHom
    (onePlus g hg ^ a)
  rw [map_zpow, h, one_zpow, Units.val_one] at h'
  exact h'.symm

/-- Substitution sends `(1 + g)^a` to `(1 + g(b))^a`. -/
theorem subst_onePlus_zpow {σ τ : Type*} [Finite σ] {b : σ → MvPowerSeries τ ℤ}
    (hb : ∀ s, (b s).constantCoeff = 0) (g : MvPowerSeries σ ℤ) (hg : g.constantCoeff = 0)
    (a : ℤ) :
    (↑(onePlus g hg ^ a) : MvPowerSeries σ ℤ).subst b =
      ↑(onePlus (g.subst b)
        (constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hb) hb hg) ^ a) := by
  have hs := hasSubst_of_constantCoeff_zero hb
  have hu :
      Units.map (substAlgHom hs : MvPowerSeries σ ℤ →ₐ[ℤ] MvPowerSeries τ ℤ).toMonoidHom
      (onePlus g hg) = onePlus (g.subst b)
        (constantCoeff_subst_eq_zero hs hb hg) := by
    ext1
    rw [Units.coe_map, val_onePlus, val_onePlus]
    change (substAlgHom hs) (1 + g) = 1 + g.subst b
    rw [map_add, map_one, coe_substAlgHom]
  rw [← hu, ← map_zpow, Units.coe_map]
  exact (congrFun (coe_substAlgHom hs) _).symm

/-- `𝔾̂_m(a, b) = a + b + ab`. -/
theorem subst_mulLaw {τ : Type*} (a b : Fin 1 → MvPowerSeries τ ℤ)
    (ha : ∀ i, (a i).constantCoeff = 0) (hb : ∀ i, (b i).constantCoeff = 0) (i : Fin 1) :
    (X (0, i) + X (1, i) + X (0, i) * X (1, i) : MvPowerSeries (Fin 2 × Fin 1) ℤ).subst
      (fun p ↦ ![a, b] p.1 p.2) = a i + b i + a i * b i := by
  have h : HasSubst (fun p : Fin 2 × Fin 1 ↦ ![a, b] p.1 p.2) :=
    hasSubst_of_constantCoeff_zero fun p ↦ by
      rcases p with ⟨k, j⟩
      fin_cases k
      exacts [ha j, hb j]
  rw [subst_add h, subst_add h, subst_mul h, subst_X h, subst_X h]
  rfl

/-- `𝔾̂_m(a, b)` as `MvFormalGroup.subst₂`. -/
theorem subst₂_mulLaw {τ : Type*} (a b : Fin 1 → MvPowerSeries τ ℤ)
    (ha : ∀ i, (a i).constantCoeff = 0) (hb : ∀ i, (b i).constantCoeff = 0) :
    MvFormalGroup.subst₂ (fun i ↦ (X (0, i) + X (1, i) + X (0, i) * X (1, i) :
      MvPowerSeries (Fin 2 × Fin 1) ℤ)) a b = fun i ↦ a i + b i + a i * b i :=
  funext fun i ↦ subst_mulLaw a b ha hb i

/-- The product `XY` has no terms of total degree `< 2`. -/
theorem truncTotal_two_X_mul_X {σ : Type*} [Finite σ] (s t : σ) :
    truncTotal 2 (X s * X t : MvPowerSeries σ ℤ) = 0 := by
  classical
  refine MvPolynomial.ext _ _ fun d ↦ ?_
  rw [coeff_truncTotal_eq_ite, MvPolynomial.coeff_zero]
  split_ifs with h
  · rw [X_def, X_def, monomial_mul_monomial, coeff_monomial, if_neg]
    rintro rfl
    rw [map_add, Finsupp.degree_single, Finsupp.degree_single] at h
    exact absurd h (by decide)
  · rfl

/-- The gmModule formal group law `𝔾̂_m(X, Y) = X + Y + XY` over `ℤ`, one-dimensional. -/
def mulLaw : MvFormalGroup ℤ 1 where
  toFun i := X (0, i) + X (1, i) + X (0, i) * X (1, i)
  truncTotal_two i := by rw [map_add, truncTotal_two_X_mul_X, add_zero]
  assoc := by
    rw [subst₂_mulLaw _ _ (fun _ ↦ constantCoeff_X _) (fun _ ↦ constantCoeff_X _),
      subst₂_mulLaw _ _ (fun _ ↦ constantCoeff_X _) (fun _ ↦ constantCoeff_X _),
      subst₂_mulLaw _ _ (fun _ ↦ by simp) (fun _ ↦ constantCoeff_X _),
      subst₂_mulLaw _ _ (fun _ ↦ constantCoeff_X _) (fun _ ↦ by simp)]
    funext i
    ring

/-- `[a](X) = (1 + X)^a - 1`. -/
def mulSmul (a : ℤ) (i : Fin 1) : MvPowerSeries (Fin 1) ℤ :=
  ↑(onePlus (X i) (constantCoeff_X i) ^ a) - 1

/-- `[a](X)` has no constant term. -/
theorem constantCoeff_mulSmul (a : ℤ) (i : Fin 1) : (mulSmul a i).constantCoeff = 0 := by
  rw [mulSmul, map_sub, constantCoeff_onePlus_zpow, map_one, sub_self]

/-- `[a](b) = (1 + b)^a - 1`. -/
theorem subst_mulSmul {τ : Type*} {b : Fin 1 → MvPowerSeries τ ℤ}
    (hb : ∀ s, (b s).constantCoeff = 0) (a : ℤ) (i : Fin 1) :
    (mulSmul a i).subst b = ↑(onePlus (b i) (hb i) ^ a) - 1 := by
  have hs := hasSubst_of_constantCoeff_zero hb
  rw [mulSmul, ← coe_substAlgHom hs, map_sub, map_one, coe_substAlgHom,
    subst_onePlus_zpow hb]
  rw [onePlus_congr _ (hb i) (subst_X hs i)]

/-- The coefficient of `X` in `(1 + X)^a` is `a`. -/
theorem coeff_onePlus_zpow (a : ℤ) (i : Fin 1) :
    coeff (Finsupp.single i 1) (↑(onePlus (X i) (constantCoeff_X i) ^ a) :
      MvPowerSeries (Fin 1) ℤ) = a := by
  have step (b : ℤ) :
      coeff (Finsupp.single i 1) (↑(onePlus (X i) (constantCoeff_X i) ^ (b + 1)) :
      MvPowerSeries (Fin 1) ℤ) = coeff (Finsupp.single i 1)
        (↑(onePlus (X i) (constantCoeff_X i) ^ b) : MvPowerSeries (Fin 1) ℤ) + 1 := by
    rw [zpow_add_one, Units.val_mul, val_onePlus, mul_add, mul_one, map_add, coeff_mul_X_single,
      constantCoeff_onePlus_zpow]
  induction a using Int.induction_on with
  | zero => simp [coeff_one]
  | succ n ih => rw [step, ih]
  | pred n ih =>
    have h := step (-(n : ℤ) - 1)
    rw [sub_add_cancel, ih] at h
    omega

/-- The gmModule formal `ℤ`-module `𝔾̂_m` over `ℤ`: `F(X, Y) = X + Y + XY`,
`[a](X) = (1 + X)^a - 1` (`(1 + X)^a` in the unit group of `ℤ[[X]]`, so `a < 0` is allowed). -/
def gmModule : MvFormalAModule ℤ ℤ 1 where
  law := mulLaw
  comm := ⟨by
    rw [show mulLaw.toFun = fun i ↦ (X (0, i) + X (1, i) + X (0, i) * X (1, i) :
      MvPowerSeries (Fin 2 × Fin 1) ℤ) from rfl,
      subst₂_mulLaw _ _ (fun _ ↦ constantCoeff_X _) (fun _ ↦ constantCoeff_X _)]
    funext i
    ring⟩
  smul := mulSmul
  constantCoeff_smul := constantCoeff_mulSmul
  smul_map_add a := by
    rw [show mulLaw.toFun = fun i ↦ (X (0, i) + X (1, i) + X (0, i) * X (1, i) :
      MvPowerSeries (Fin 2 × Fin 1) ℤ) from rfl]
    have hF : ∀ i : Fin 1, (X (0, i) + X (1, i) + X (0, i) * X (1, i) :
        MvPowerSeries (Fin 2 × Fin 1) ℤ).constantCoeff = 0 := fun _ ↦ by simp
    have h0 (c : Fin 2) (j : Fin 1) : ((mulSmul a j).subst fun k ↦
        (X (c, k) : MvPowerSeries (Fin 2 × Fin 1) ℤ)).constantCoeff = 0 := by
      rw [subst_mulSmul (fun _ ↦ constantCoeff_X _), map_sub, constantCoeff_onePlus_zpow,
        map_one, sub_self]
    rw [subst₂_mulLaw _ _ (h0 0) (h0 1)]
    funext i
    rw [subst_mulSmul hF, subst_mulSmul (fun _ ↦ constantCoeff_X _),
      subst_mulSmul (fun _ ↦ constantCoeff_X _)]
    have hu : onePlus _ (hF i) = onePlus (X (0, i)) (constantCoeff_X _) *
        onePlus (X (1, i)) (constantCoeff_X _) :=
      Units.ext (by rw [Units.val_mul, val_onePlus, val_onePlus, val_onePlus]; ring)
    rw [hu, mul_zpow, Units.val_mul]
    ring
  smul_add a b := by
    rw [show mulLaw.toFun = fun i ↦ (X (0, i) + X (1, i) + X (0, i) * X (1, i) :
      MvPowerSeries (Fin 2 × Fin 1) ℤ) from rfl,
      subst₂_mulLaw _ _ (constantCoeff_mulSmul a) (constantCoeff_mulSmul b)]
    funext i
    simp only [mulSmul, zpow_add, Units.val_mul]
    ring
  smul_mul a b := by
    funext i
    rw [subst_mulSmul (constantCoeff_mulSmul b)]
    have hu : onePlus _ (constantCoeff_mulSmul b i) = onePlus (X i) (constantCoeff_X i) ^ b :=
      Units.ext (by rw [val_onePlus, mulSmul, add_sub_cancel])
    rw [hu, ← zpow_mul, mul_comm]
    rfl
  smul_one := by
    funext i
    rw [mulSmul, zpow_one, val_onePlus, add_sub_cancel_left]
  coeff_smul a i j := by
    obtain rfl : i = j := Subsingleton.elim i j
    rw [if_pos rfl, mulSmul, map_sub, coeff_onePlus_zpow, coeff_one,
      if_neg (Finsupp.single_ne_zero.mpr one_ne_zero), sub_zero]
    rfl

/-- `[2](X) = 2X + X²`. -/
theorem gmModule_smul_two (i : Fin 1) :
    gmModule.smul 2 i = C (2 : ℤ) * X i + X i ^ 2 := by
  show (↑(onePlus (X i) (constantCoeff_X i) ^ (2 : ℤ)) : MvPowerSeries (Fin 1) ℤ) - 1 = _
  rw [zpow_two, Units.val_mul, val_onePlus, map_ofNat]
  ring

/-- `(𝔾̂_m, v = X)` over `ℤ` at `π = q = 2`, `σ = id`: the identity is a homomorphism
`σ*𝔾̂_m = 𝔾̂_m → 𝔾̂_m` reducing mod `2` to the Verschiebung, as `[2](X) ≡ X²`
(height one).
See more: Hazewinkel, Formal Groups and Applications, §30.2, (30.2.1) (the object `LT(B, σ)` of
height one).
Catalogue: ht-def-category-fg-h-b-of-formal-a-modules-with-verschiebung-type-h. -/
theorem gmLift :
    gmModule.IsVerschiebungLift 2 2 (AlgHom.id ℤ ℤ) X where
  constantCoeff_eq_zero := constantCoeff_X
  map_add := by
    have hF : HasSubst gmModule.law.toFun :=
      hasSubst_of_constantCoeff_zero fun _ ↦ by
        show (X (0, _) + X (1, _) + X (0, _) * X (1, _) :
          MvPowerSeries (Fin 2 × Fin 1) ℤ).constantCoeff = 0
        simp
    have hF0 : ∀ j : Fin 1, (gmModule.law.toFun j).constantCoeff = 0 := fun _ ↦ by
      show (X (0, _) + X (1, _) + X (0, _) * X (1, _) :
        MvPowerSeries (Fin 2 × Fin 1) ℤ).constantCoeff = 0
      simp
    have h2 : (fun p : Fin 2 × Fin 1 ↦ (X p.2 : MvPowerSeries (Fin 1) ℤ).subst fun j ↦
        (X (p.1, j) : MvPowerSeries (Fin 2 × Fin 1) ℤ)) = X :=
      funext fun p ↦ subst_X (hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_X _) p.2
    funext i
    rw [subst_X (hasSubst_of_constantCoeff_zero fun j ↦ by
      rw [show ((AlgHom.id ℤ ℤ : ℤ →ₐ[ℤ] ℤ) : ℤ →+* ℤ) = RingHom.id ℤ from
        rfl, map_id]
      exact hF0 j), h2, subst_self]
    rw [show ((AlgHom.id ℤ ℤ : ℤ →ₐ[ℤ] ℤ) : ℤ →+* ℤ) = RingHom.id ℤ from
      rfl, map_id]
    rfl
  map_smul a := by
    funext i
    rw [show ((AlgHom.id ℤ ℤ : ℤ →ₐ[ℤ] ℤ) : ℤ →+* ℤ) = RingHom.id ℤ from
      rfl, map_id, subst_self]
    exact subst_X (hasSubst_of_constantCoeff_zero (gmModule.constantCoeff_smul a)) i
  map_reduce i := by
    have h2 : Ideal.Quotient.mk (Ideal.span {algebraMap ℤ ℤ 2}) 2 = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    rw [gmModule_smul_two, map_add, map_mul, map_C, h2, map_zero, zero_mul, zero_add,
      map_pow, map_X]
    classical
    ext n
    rw [show coeff n (FormalAModule.verschiebungSeries 2 (X i ^ 2 : MvPowerSeries (Fin 1)
      (ℤ ⧸ Ideal.span {algebraMap ℤ ℤ 2}))) = coeff (2 • n) (X i ^ 2) from rfl]
    rw [coeff_X, coeff_X_pow]
    by_cases h : n = Finsupp.single i 1
    · subst h; simp
    · rw [if_neg h, if_neg]
      intro h'
      apply h
      refine Finsupp.ext fun k ↦ ?_
      have := congrArg (· k) h'
      simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply] at this ⊢
      split_ifs at this ⊢ <;> omega

/-- The height-one object `(𝔾̂_m, X)` of `FG^h_{ℤ,id}` at `π = q = 2`.
See more: Hazewinkel, Formal Groups and Applications, §30.2, (30.2.1).
Catalogue: ht-def-category-fg-h-b-of-formal-a-modules-with-verschiebung-type-h. -/
def gmPair : VerschiebungPair ℤ 2 2 (AlgHom.id ℤ ℤ) :=
  ⟨1, gmModule, X, gmLift⟩

/-- The inversion `[-1](X) = (1 + X)⁻¹ - 1`, an automorphism of `(𝔾̂_m, X)` in
`FG^h_{ℤ,id}`.
See more: Hazewinkel, Formal Groups and Applications, §30.2, (30.2.1).
Catalogue: ht-def-category-fg-h-b-of-formal-a-modules-with-verschiebung-type-h. -/
def gmInverse :
    VerschiebungPair.Hom gmPair gmPair where
  toFun := gmModule.smul (-1)
  constantCoeff_eq_zero := gmModule.constantCoeff_smul (-1)
  map_add := by
    change (fun i : Fin 1 ↦ (gmModule.smul (-1) i).subst gmModule.law.toFun) =
      fun i : Fin 1 ↦ (gmModule.law.toFun i).subst fun p ↦
        (gmModule.smul (-1) p.2).subst fun j ↦
          (X (p.1, j) : MvPowerSeries (Fin 2 × Fin 1) ℤ)
    rw [gmModule.smul_map_add (-1)]
    funext i
    show (gmModule.law.toFun i).subst _ = (gmModule.law.toFun i).subst _
    congr 1
    funext p
    rcases p with ⟨k, j⟩
    fin_cases k <;> rfl
  map_smul a := by
    change (fun i : Fin 1 ↦ (gmModule.smul (-1) i).subst (gmModule.smul a)) =
      fun i : Fin 1 ↦ (gmModule.smul a i).subst (gmModule.smul (-1))
    rw [← gmModule.smul_mul, ← gmModule.smul_mul, mul_comm]
  map_v := by
    change (fun i : Fin 1 ↦ (gmModule.smul (-1) i).subst X) = fun i : Fin 1 ↦ _
    funext i
    show (gmModule.smul (-1) i).subst X =
      (X i : MvPowerSeries (Fin 1) ℤ).subst fun j ↦
        (gmModule.smul (-1) j).map ((AlgHom.id ℤ ℤ : ℤ →ₐ[ℤ] ℤ) : ℤ →+* ℤ)
    rw [show ((AlgHom.id ℤ ℤ : ℤ →ₐ[ℤ] ℤ) : ℤ →+* ℤ) = RingHom.id ℤ from
      rfl, map_id, subst_self]
    simp only [RingHom.id_apply]
    rw [subst_X (hasSubst_of_constantCoeff_zero (gmModule.constantCoeff_smul _))]
    rfl

/-- The swap `σ` of `ℤ × ℤ` as a σ-semilinear endomorphism of `B = ℤ × ℤ`. -/
def swapSemilinear :
    (ℤ × ℤ) →ₛₗ[(swapAlg : ℤ × ℤ →+* ℤ × ℤ)] (ℤ × ℤ) where
  toFun := Prod.swap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The object `(B, σ)` of `Mod_σ(B)` for `B = ℤ × ℤ`, `σ` the swap (`M = B`, free of rank
one, `η = σ`: the `Lie` of a height-one `(G, v)`).
See more: Hazewinkel, Formal Groups and Applications, §30.2, (30.2.1).
Catalogue: ht-def-category-mod-b-of-semilinear-pairs. -/
def swapSelf : SemilinearPair.{0, 0} (swapAlg : ℤ × ℤ →+* ℤ × ℤ) :=
  ⟨ℤ × ℤ, swapSemilinear⟩

/-- Multiplication by `3` on `(ℤ × ℤ, swap)`, an endomorphism in `Mod_σ(ℤ × ℤ)`.
See more: Hazewinkel, Formal Groups and Applications, §30.2, (30.2.1).
Catalogue: ht-def-category-mod-b-of-semilinear-pairs. -/
def swapSelfTriple : SemilinearPair.Hom swapSelf swapSelf where
  toLinearMap := (3 : ℤ × ℤ) • LinearMap.id
  comm x := by
    change ℤ × ℤ at x
    show Prod.swap ((3 : ℤ × ℤ) * x) = (3 : ℤ × ℤ) * Prod.swap x
    ext <;> simp

end FormalAModule.DieudonneSanity
