import Canon.RepresentationTheory.Categorification.KLR.BoxProd.Map
import Canon.Models.KlrOneVertexZero

noncomputable section

namespace BoxProdMapTests

open CategoryTheory TensorProduct QuiverHecke SimpleGraph SimpleGraph.GradedKlrModule
  KlrOneVertexZero

/-- `E = P_∅ = ℚ`, the one-dimensional module over `R(∅)`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
Proposition 3.3 (proof), pdf p. 36.

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
abbrev E : G₁.GradedKlrModule.{0} ℚ 0 := G₁.klrEmptyModule ℚ

/-- The element `1` of `E = ℚ`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
Proposition 3.3 (proof), pdf p. 36.

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
abbrev o : E.carrier := (1 : ℚ)

/-- The grading of `E`: `ℚ` in degree `0`, nothing elsewhere.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 36.

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem E_grading (d : ℤ) : E.grading d = if d = 0 then ⊤ else ⊥ := rfl

/-- `1 ∈ E₀`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 36.

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem one_mem_E_zero : o ∈ E.grading 0 := by
  rw [E_grading, if_pos rfl]; trivial

attribute [local instance] klrEmptyModuleK in
/-- Multiplication by `c`, an `R(∅)`-linear map `ℚ → ℚ`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 36.

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
def scalarLin (c : ℚ) : ℚ →ₗ[G₁.KlrHull ℚ (0 : Fin 1 →₀ ℕ).degree] ℚ where
  toFun x := c * x
  map_add' x y := mul_add c x y
  map_smul' a x := by
    change c * (G₁.klrEmptyAug ℚ a * x) = G₁.klrEmptyAug ℚ a * (c * x)
    ring

/-- The scalar map `c • id : E ⟶ E`, a grading-preserving `R(∅)`-module map.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 36.

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
def scalarEnd (c : ℚ) : E ⟶ E :=
  (⟨scalarLin c, fun d x hx => by
      rw [E_grading] at hx ⊢
      by_cases hd : d = 0
      · rw [if_pos hd]; trivial
      · rw [if_neg hd, Submodule.mem_bot] at hx
        rw [if_neg hd, Submodule.mem_bot, hx]
        exact mul_zero c⟩ : GradedKlrModule.Hom E E)

/-- The pair `(a • id, b • id) : (E, E) ⟶ (E, E)` in the product category.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 36.

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
def pairEnd (a b : ℚ) :
    ((E, E) : G₁.GradedKlrModule.{0} ℚ 0 × G₁.GradedKlrModule.{0} ℚ 0) ⟶ (E, E) :=
  (scalarEnd a, scalarEnd b)

/-- `1 ⊗ 1 ∈ (E ⊠ E)_d` only for `d = 0`: it is not in any other degree.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
Lemma 2.20, pdf p. 34 (`M ⊗ N` graded by total degree: the library's reading).

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem one_tmul_one_not_mem {d : ℤ} (hd : d ≠ 0) : o ⊗ₜ[ℚ] o ∉ boxGrading E E d := by
  intro h
  have h1 : boxProj E E d (o ⊗ₜ[ℚ] o) = o ⊗ₜ[ℚ] o :=
    (boxGrading_le_eqLocus E E d (boxProj E E d) LinearMap.id
      (fun a b m n hm hn hab => by rw [boxProj_tmul E E d hm hn, if_pos hab]; rfl)) h
  rw [boxProj_tmul E E d one_mem_E_zero one_mem_E_zero, if_neg (by omega)] at h1
  change (0 : ℚ ⊗[ℚ] ℚ) = (1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ) at h1
  have h2 := congrArg (TensorProduct.lid ℚ ℚ) h1
  rw [map_zero, TensorProduct.lid_tmul, one_smul] at h2
  exact zero_ne_one h2

/-- `f ⊗ g` on `1 ⊗ 1`, read through `ℚ ⊗ ℚ ≅ ℚ`: `2 • id ⊗ 3 • id` gives `6`
(`f ⊗ id` would give `2`, `f ⊗ f` would give `4`).
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 36.
Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem boxProdMapLin_two_three :
    TensorProduct.lid ℚ ℚ (boxProdMapLin (scalarEnd 2) (scalarEnd 3) (o ⊗ₜ[ℚ] o)) = 6 := by
  rw [boxProdMapLin_tmul]
  change TensorProduct.lid ℚ ℚ ((2 * 1 : ℚ) ⊗ₜ[ℚ] (3 * 1 : ℚ)) = 6
  rw [TensorProduct.lid_tmul, smul_eq_mul]
  norm_num

/-- `(2 • id) ⊠ (3 • id)` sends `1 ⊗ 1` to `2 ⊗ 3 = 6 • (1 ⊗ 1)`, read through `ℚ ⊗ ℚ ≅ ℚ`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 36.
Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem boxProdMap_two_three :
    TensorProduct.lid ℚ ℚ ((boxProdMap (scalarEnd 2) (scalarEnd 3)).hom (o ⊗ₜ[ℚ] o)) = 6 :=
  boxProdMapLin_two_three

/-- The bifunctor `⊠` on a composite: `(2, 3) ≫ (5, 7)` sends `1 ⊗ 1` to `210`, read through
`ℚ ⊗ ℚ ≅ ℚ`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 36.
Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem boxProdFunctor_comp_value :
    TensorProduct.lid ℚ ℚ (((boxProdFunctor G₁ ℚ 0 0).map (pairEnd 2 3 ≫ pairEnd 5 7)).hom
      (o ⊗ₜ[ℚ] o)) = 210 := by
  rw [Functor.map_comp]
  change TensorProduct.lid ℚ ℚ (boxProdMapLin (scalarEnd 5) (scalarEnd 7)
    (boxProdMapLin (scalarEnd 2) (scalarEnd 3) (o ⊗ₜ[ℚ] o))) = 210
  rw [boxProdMapLin_tmul, boxProdMapLin_tmul]
  change TensorProduct.lid ℚ ℚ ((5 * (2 * 1) : ℚ) ⊗ₜ[ℚ] (7 * (3 * 1) : ℚ)) = 210
  rw [TensorProduct.lid_tmul, smul_eq_mul]
  norm_num

/-- `⊠` is additive in the first variable, at a value: `5 • id = 2 • id + 3 • id` gives
`(2 • id) ⊠ id + (3 • id) ⊠ id = (5 • id) ⊠ id`, whose value on `1 ⊗ 1` is `5`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35 (`[Ind]` induces maps on Grothendieck groups: additivity).
Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem boxProdMap_add_left_value :
    TensorProduct.lid ℚ ℚ (((boxProdMap (scalarEnd 2) (scalarEnd 1)).hom +
      (boxProdMap (scalarEnd 3) (scalarEnd 1)).hom) (o ⊗ₜ[ℚ] o)) = 5 := by
  rw [← boxProdMap_add_left (scalarEnd 5) (scalarEnd 2) (scalarEnd 3)
    (LinearMap.ext fun x =>
      (show ∀ q : ℚ, (5 : ℚ) * q = 2 * q + 3 * q from fun q => by ring) x)]
  change TensorProduct.lid ℚ ℚ (boxProdMapLin (scalarEnd 5) (scalarEnd 1) (o ⊗ₜ[ℚ] o)) = 5
  rw [boxProdMapLin_tmul]
  change TensorProduct.lid ℚ ℚ ((5 * 1 : ℚ) ⊗ₜ[ℚ] (1 * 1 : ℚ)) = 5
  rw [TensorProduct.lid_tmul, smul_eq_mul]
  norm_num

/-- `M{1} ⊠ N ≅ (M ⊠ N){1}` moves `1 ⊗ 1` (degree `1` in `E{1} ⊠ E`) to degree `1` of
`(E ⊠ E){1}`, and not to degree `-1` (the wrong sign).
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.5,
eq. (2.41), pdf p. 25, and §3.1, pdf p. 35.
Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem boxProdShiftLeftIso_degree :
    (boxProdShiftLeftIso E E 1).hom.hom (o ⊗ₜ[ℚ] o) ∈ ((E.boxProd E).shift 1).grading 1 ∧
      (boxProdShiftLeftIso E E 1).hom.hom (o ⊗ₜ[ℚ] o) ∉
        ((E.boxProd E).shift 1).grading (-1) := by
  have hx : (o ⊗ₜ[ℚ] o : E.carrier ⊗[ℚ] E.carrier) ∈ ((E.shift 1).boxProd E).grading 1 :=
    tmul_mem_boxGrading (E.shift 1) E (a := 1) (b := 0) (by norm_num)
      (show o ∈ E.grading (1 - 1) from one_mem_E_zero) one_mem_E_zero
  refine ⟨(boxProdShiftLeftIso E E 1).hom.map_mem 1 _ hx, ?_⟩
  exact one_tmul_one_not_mem (d := -1 - 1) (by norm_num)

/-- `M ⊠ N{1} ≅ (M ⊠ N){1}` moves `1 ⊗ 1` (degree `1` in `E ⊠ E{1}`) to degree `1` of
`(E ⊠ E){1}`, and not to degree `-1` (the wrong sign).
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.5,
eq. (2.41), pdf p. 25, and §3.1, pdf p. 35.
Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem boxProdShiftRightIso_degree :
    (boxProdShiftRightIso E E 1).hom.hom (o ⊗ₜ[ℚ] o) ∈ ((E.boxProd E).shift 1).grading 1 ∧
      (boxProdShiftRightIso E E 1).hom.hom (o ⊗ₜ[ℚ] o) ∉
        ((E.boxProd E).shift 1).grading (-1) := by
  have hx : (o ⊗ₜ[ℚ] o : E.carrier ⊗[ℚ] E.carrier) ∈ (E.boxProd (E.shift 1)).grading 1 :=
    tmul_mem_boxGrading E (E.shift 1) (a := 0) (b := 1) (by norm_num) one_mem_E_zero
      (show o ∈ E.grading (1 - 1) from one_mem_E_zero)
  refine ⟨(boxProdShiftRightIso E E 1).hom.map_mem 1 _ hx, ?_⟩
  exact one_tmul_one_not_mem (d := -1 - 1) (by norm_num)

/-- `1_∅` is not zero: the augmentation sends it to `1`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
Proposition 3.3 (proof), pdf p. 36 (`R(∅) = k`).
Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem klrEmptyIdem_ne_zero : G₁.klrEmptyIdem ℚ ≠ 0 := by
  intro h
  have := congrArg (G₁.klrEmptyAug ℚ) h
  rw [klrEmptyIdem, klrEmptyAug_gen, map_zero] at this
  exact one_ne_zero this

/-- The augmentation at `5 · 1_∅ + 2`: the value `7` (`R(∅) = k`, `1_∅ ↦ 1`).
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
Proposition 3.3 (proof), pdf p. 36.
Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem klrEmptyAug_value :
    G₁.klrEmptyAug ℚ (algebraMap ℚ _ 5 * G₁.klrEmptyIdem ℚ + algebraMap ℚ _ 2) = 7 := by
  rw [map_add, map_mul, AlgHom.commutes, AlgHom.commutes, klrEmptyIdem, klrEmptyAug_gen]
  norm_num

/-- Through `klrEmptyModuleK`, `3 · 1_∅` acts on `2 ∈ ℚ` as `6`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
Proposition 3.3 (proof), pdf p. 36.
Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem klrEmptyModuleK_value :
    letI := G₁.klrEmptyModuleK ℚ
    (algebraMap ℚ (G₁.KlrHull ℚ (0 : Fin 1 →₀ ℕ).degree) 3 * G₁.klrEmptyIdem ℚ) • (2 : ℚ) = 6 := by
  change G₁.klrEmptyAug ℚ (algebraMap ℚ _ 3 * G₁.klrEmptyIdem ℚ) * 2 = 6
  rw [map_mul, AlgHom.commutes, klrEmptyIdem, klrEmptyAug_gen]
  norm_num

/-- `P_∅` is one-dimensional, in degree `0` only: `1 ∈ (P_∅)₀`, `1 ∉ (P_∅)₁`, `dim = 1`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 36.
Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem klrEmptyModule_one_dim :
    o ∈ E.grading 0 ∧ o ∉ E.grading 1 ∧ Module.finrank ℚ E.carrier = 1 := by
  refine ⟨one_mem_E_zero, fun h => ?_, Module.finrank_self ℚ⟩
  rw [E_grading, if_neg one_ne_zero, Submodule.mem_bot] at h
  exact one_ne_zero (show (1 : ℚ) = 0 from h)

/-- `1_∅` acts on `P_∅` as the identity, and `a` as its augmentation: `(5 · 1_∅) • 1 = 5`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
Proposition 3.3 (proof), pdf p. 36.
Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem klrEmptyModule_smul_value :
    (algebraMap ℚ (G₁.KlrHull ℚ (0 : Fin 1 →₀ ℕ).degree) 5 * G₁.klrEmptyIdem ℚ) • o =
      (show E.carrier from (5 : ℚ)) := by
  rw [GradedKlrModule.smul_eq_klrEmptyAug_smul, map_mul, AlgHom.commutes, klrEmptyIdem,
    klrEmptyAug_gen]
  change (5 * 1 : ℚ) * 1 = 5
  norm_num

/-- The object `P_∅` of `R(∅)-mod` and of `R(∅)-pmod` is one-dimensional over `ℚ`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
Proposition 3.3 (proof), pdf p. 36.
Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem klrEmptyMod_finrank :
    Module.finrank ℚ (G₁.klrEmptyMod ℚ).obj.carrier = 1 ∧
      Module.finrank ℚ (G₁.klrEmptyPMod ℚ).obj.obj.carrier = 1 :=
  ⟨Module.finrank_self ℚ, Module.finrank_self ℚ⟩

/-- **`1 = [P_∅] ≠ 0` in `K₀(R)`**: the total dimension over `ℚ` is additive on graded short
exact sequences of `R(∅)-pmod`, so it descends to `K₀(R(0))`, where it sends `[P_∅]` to `1`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1.
Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem klrK0One_ne_zero : G₁.klrK0One ℚ ≠ 0 := by
  have hfin (M : G₁.GradedKlrModule.{0} ℚ 0)
      [h : Module.Finite (G₁.KlrHull ℚ (0 : Fin 1 →₀ ℕ).degree) M.carrier] :
      Module.Finite ℚ M.carrier := by
    obtain ⟨s, hs⟩ := h.fg_top
    refine ⟨⟨s, Submodule.eq_top_iff'.2 fun m => ?_⟩⟩
    have hm : m ∈ Submodule.span (G₁.KlrHull ℚ (0 : Fin 1 →₀ ℕ).degree) (s : Set M.carrier) :=
      hs ▸ Submodule.mem_top
    induction hm using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span hx
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul a x _ hx =>
      rw [GradedKlrModule.smul_eq_klrEmptyAug_smul]; exact Submodule.smul_mem _ _ hx
  let dim : G₁.KlrK0.{0} ℚ 0 →+ ℤ :=
    QuotientAddGroup.lift _
      (FreeAbelianGroup.lift fun P => (Module.finrank ℚ P.obj.obj.carrier : ℤ)) <|
      (AddSubgroup.closure_le _).2 fun x ⟨A, B, D, f, g, hf, hg, hfg, hx⟩ => by
        subst hx
        have := B.obj.property
        have := hfin B.obj.obj
        have hf' : Function.Injective (f.hom.restrictScalars ℚ) := hf
        have hg' : Function.Surjective (g.hom.restrictScalars ℚ) := hg
        have h1 := LinearMap.finrank_range_add_finrank_ker (g.hom.restrictScalars ℚ)
        rw [LinearMap.range_eq_top.2 hg', finrank_top, LinearMap.ker_restrictScalars, ← hfg,
          ← LinearMap.range_restrictScalars, LinearMap.finrank_range_of_inj hf'] at h1
        simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, FreeAbelianGroup.lift_apply_of]
        beta_reduce at h1 ⊢
        omega
  intro h
  have h0 := congrArg (fun x : G₁.KlrK0Sum.{0} ℚ => dim (x 0)) h
  simp only [klrK0One, DirectSum.of_eq_same, DirectSum.zero_apply, map_zero] at h0
  change (Module.finrank ℚ ℚ : ℤ) = 0 at h0
  rw [Module.finrank_self] at h0
  exact one_ne_zero h0

section IndShift

attribute [local instance] KlrParabolicInclusion.indModuleK

/-- `E ⊠ E`, a graded `R(∅) ⊗ R(∅)`-module.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
Lemma 2.20, pdf p. 34 (`M ⊗ N`).

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
abbrev N : G₁.GradedKlrPairModule.{0} ℚ 0 0 := E.boxProd E

/-- `1_∅ 1_∅ = 1_∅`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
Proposition 3.3 (proof), pdf p. 36.

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem e0_mul_e0 : G₁.klrEmptyIdem ℚ * G₁.klrEmptyIdem ℚ = G₁.klrEmptyIdem ℚ := by
  have := klrUnit_mul_gen_idem (G := G₁) (k := ℚ) (ν := 0) (fun a => a.elim0)
  rw [klrUnit_zero_eq_klrEmptyIdem, if_pos empty_mem_seq_zero] at this
  exact this

/-- The value map `E ⊗ E = ℚ ⊗ ℚ → ℚ`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 36.

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
def valN : E.carrier ⊗[ℚ] E.carrier →+ ℚ := (TensorProduct.lid ℚ ℚ).toLinearMap.toAddMonoidHom

/-- `val (m ⊗ n) = m n`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 36.

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem valN_tmul (m n : E.carrier) :
    valN (m ⊗ₜ[ℚ] n) = (show ℚ from m) * (show ℚ from n) := by
  change TensorProduct.lid ℚ ℚ ((show ℚ from m) ⊗ₜ[ℚ] (show ℚ from n)) = _
  rw [TensorProduct.lid_tmul, smul_eq_mul]

/-- `Ψ (a ⊗ x) = aug a · val x` on `R(∅) ⊗_ℤ (E ⊠ E)`, additive.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 36.

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
def psiAdd : R0 ⊗[ℤ] N.carrier →+ ℚ :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun a => (AddMonoidHom.mulLeft (G₁.klrEmptyAug ℚ a)).comp valN)
      (fun a b => AddMonoidHom.ext fun x => by
        change G₁.klrEmptyAug ℚ (a + b) * valN x =
          G₁.klrEmptyAug ℚ a * valN x + G₁.klrEmptyAug ℚ b * valN x
        rw [map_add, add_mul]))
    (fun r a x => by
      revert x
      change ∀ x : E.carrier ⊗[ℚ] E.carrier,
        G₁.klrEmptyAug ℚ (r • a) * valN x = G₁.klrEmptyAug ℚ a * valN (r • x)
      intro x
      rw [map_zsmul, map_zsmul, smul_mul_assoc, mul_smul_comm])

/-- `Ψ (a ⊗ x) = aug a · val x`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 36.

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem psiAdd_tmul (a : R0) (x : N.carrier) :
    psiAdd (a ⊗ₜ[ℤ] x) = G₁.klrEmptyAug ℚ a * valN x := rfl

attribute [local instance] klrEmptyModuleK

/-- `Ψ`, `R(∅)`-linear (`R(∅)` acting on `ℚ` through `aug`).
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 36.

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
def psi : R0 ⊗[ℤ] N.carrier →ₗ[R0] ℚ where
  toFun := psiAdd
  map_add' := map_add psiAdd
  map_smul' a' x := by
    change psiAdd (a' • x) = G₁.klrEmptyAug ℚ a' * psiAdd x
    induction x using TensorProduct.induction_on with
    | zero => rw [smul_zero, map_zero, mul_zero]
    | tmul a m => rw [smul_tmul', smul_eq_mul, psiAdd_tmul, psiAdd_tmul, map_mul, mul_assoc]
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, mul_add]

/-- `E ⊠ E` lies in degree `0`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
Lemma 2.20, pdf p. 34 (`M ⊗ N`, total degree: the library's reading).

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem eq_zero_of_mem {f : ℤ} (hf : f ≠ 0) {n : N.carrier} (hn : n ∈ N.grading f) : n = 0 := by
  refine (boxGrading_le_eqLocus E E f LinearMap.id 0 (fun a b m n hm hn hab => ?_)) hn
  change m ⊗ₜ[ℚ] n = 0
  by_cases ha : a = 0
  · subst ha
    have hb : b ≠ 0 := by omega
    rw [show E.grading b = ⊥ from if_neg hb, Submodule.mem_bot] at hn
    rw [hn, tmul_zero]
  · rw [show E.grading a = ⊥ from if_neg ha, Submodule.mem_bot] at hm
    rw [hm, zero_tmul]

end IndShift

end BoxProdMapTests
