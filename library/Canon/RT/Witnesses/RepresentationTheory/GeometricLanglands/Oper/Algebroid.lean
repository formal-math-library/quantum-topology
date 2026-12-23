import Canon.RepresentationTheory.GeometricLanglands.Oper.Algebroid
import Canon.RepresentationTheory.GeometricLanglands.Oper.Algebroid.Sanity
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Pi.Monoidal

open CategoryTheory MonoidalCategory

noncomputable section

namespace RT.Witnesses.RepresentationTheory.GeometricLanglands.Oper.Algebroid

/-- The `!`-pullback of `I`-indexed families of `ℚ`-vector spaces along `f : J → I`. -/
def pull {I J : Type} (f : J → I) : (I → ModuleCat.{0} ℚ) ⥤ (J → ModuleCat.{0} ℚ) where
  obj X j := X (f j)
  map φ j := φ (f j)

/-- Multiplication by `2` as an automorphism of a `ℚ`-vector space. -/
def twoIso (M : ModuleCat.{0} ℚ) : M ≅ M :=
  (LinearEquiv.smulOfUnit (Units.mk0 (2 : ℚ) two_ne_zero)).toModuleIso

/-- `twoIso M` multiplies by `2`. -/
@[simp] theorem twoIso_hom_apply (M : ModuleCat.{0} ℚ) (x : M) :
    (twoIso M).hom.hom x = (2 : ℚ) • x :=
  rfl

/-- Fibrewise (344): `(2ρ ▷ ℚ) ≫ 2ρ = α ≫ (ℚ ◁ 2λ) ≫ 2ρ` on `(ℚ ⊗ ℚ) ⊗ ℚ`. -/
theorem two_cocycle_fibre :
    ((ρ_ (ModuleCat.of ℚ ℚ)).hom ≫ (twoIso _).hom) ▷ 𝟙_ (ModuleCat.{0} ℚ) ≫
        (ρ_ (ModuleCat.of ℚ ℚ)).hom ≫ (twoIso _).hom =
      (α_ (ModuleCat.of ℚ ℚ) (𝟙_ (ModuleCat.{0} ℚ)) (𝟙_ (ModuleCat.{0} ℚ))).hom ≫
        ModuleCat.of ℚ ℚ ◁ ((λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom ≫ (twoIso _).hom) ≫
        (ρ_ (ModuleCat.of ℚ ℚ)).hom ≫ (twoIso _).hom := by
  apply ModuleCat.MonoidalCategory.tensor_ext₃'
  intro a b c
  have hρ (x : ModuleCat.of ℚ ℚ) (r : 𝟙_ (ModuleCat.{0} ℚ)) :
      (ρ_ (ModuleCat.of ℚ ℚ)).hom.hom (x ⊗ₜ r) = (r : ℚ) * x :=
    ModuleCat.MonoidalCategory.rightUnitor_hom_apply (M := ModuleCat.of ℚ ℚ) x (r : ℚ)
  have h2 (x : ModuleCat.of ℚ ℚ) : (twoIso (ModuleCat.of ℚ ℚ)).hom.hom x = (2 : ℚ) * x :=
    twoIso_hom_apply _ x
  have h2' (x : 𝟙_ (ModuleCat.{0} ℚ)) : (twoIso (𝟙_ (ModuleCat.{0} ℚ))).hom.hom x = (2 : ℚ) * x :=
    twoIso_hom_apply _ x
  have hw (x : ModuleCat.of ℚ ℚ) (r : 𝟙_ (ModuleCat.{0} ℚ)) :
      (ModuleCat.of ℚ ℚ ◁ (twoIso (𝟙_ (ModuleCat.{0} ℚ))).hom).hom (x ⊗ₜ r) = x ⊗ₜ (2 * r) :=
    congrArg (x ⊗ₜ ·) (h2' r)
  simp [hρ, h2, hw]
  ring

/-- The twist `β = 2 · λ : R ⊗ R ≅ R` (the constant 2-cocycle `2`) on the triple overlaps `Bool³`
of the Čech nerve of `Bool → pt`, for the trivial line `R = ℚ`, whose pullbacks are again trivial.
This is stated directly for families of vector spaces: it is not a term of the present
`TwistedDescentData`, which consists of a cosimplicial ring, an ideal and a multiplicative line
bundle, and so does not test that structure. -/
def boolTwist : 𝟙_ (Bool × Bool × Bool → ModuleCat.{0} ℚ) ⊗
    𝟙_ (Bool × Bool × Bool → ModuleCat.{0} ℚ) ≅ 𝟙_ (Bool × Bool × Bool → ModuleCat.{0} ℚ) :=
  Pi.isoMk fun _ =>
    (λ_ (𝟙_ (ModuleCat.{0} ℚ)) ≪≫ twoIso (𝟙_ (ModuleCat.{0} ℚ)) :
      𝟙_ (ModuleCat.{0} ℚ) ⊗ 𝟙_ (ModuleCat.{0} ℚ) ≅ 𝟙_ (ModuleCat.{0} ℚ))

/-- The twisting isomorphism `τ = 2 · ρ : p₁ℚ ⊗ R ≅ p₂ℚ` of the constant line `ℚ` on `Bool`. -/
def lineTau : (pull (I := Bool) (J := Bool × Bool) Prod.fst).obj (fun _ => ModuleCat.of ℚ ℚ) ⊗
    𝟙_ (Bool × Bool → ModuleCat.{0} ℚ) ≅
    (pull (I := Bool) (J := Bool × Bool) Prod.snd).obj (fun _ => ModuleCat.of ℚ ℚ) :=
  Pi.isoMk fun _ =>
    (ρ_ (ModuleCat.of ℚ ℚ) ≪≫ twoIso (ModuleCat.of ℚ ℚ) :
      ModuleCat.of ℚ ℚ ⊗ 𝟙_ (ModuleCat.{0} ℚ) ≅ ModuleCat.of ℚ ℚ)

/-- `τ = 2 · ρ` satisfies the cocycle condition (344) against `β = 2 · λ`, written out at each
point `(i, j, k)` of `Bool³`. -/
theorem lineTau_isCocycle (i j k : Bool) :
    let τ : Bool × Bool → (ModuleCat.of ℚ ℚ ⊗ 𝟙_ (ModuleCat.{0} ℚ) ⟶ ModuleCat.of ℚ ℚ) :=
      fun x => lineTau.hom x
    let β : 𝟙_ (ModuleCat.{0} ℚ) ⊗ 𝟙_ (ModuleCat.{0} ℚ) ⟶ 𝟙_ (ModuleCat.{0} ℚ) :=
      boolTwist.hom (i, j, k)
    τ (i, j) ▷ 𝟙_ (ModuleCat.{0} ℚ) ≫ τ (j, k) =
      (α_ (ModuleCat.of ℚ ℚ) (𝟙_ (ModuleCat.{0} ℚ)) (𝟙_ (ModuleCat.{0} ℚ))).hom ≫
        ModuleCat.of ℚ ℚ ◁ β ≫ τ (i, k) := by
  intro τ β
  exact two_cocycle_fibre

/-- Multiplication by `3` on the line `ℚ`. -/
def threeEnd : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ :=
  ModuleCat.ofHom ((3 : ℚ) • LinearMap.id)

/-- Fibrewise compatibility of `3` with `τ = 2 · ρ`. -/
theorem threeEnd_comm :
    threeEnd ▷ 𝟙_ (ModuleCat.{0} ℚ) ≫ (ρ_ (ModuleCat.of ℚ ℚ)).hom ≫ (twoIso _).hom =
      ((ρ_ (ModuleCat.of ℚ ℚ)).hom ≫ (twoIso _).hom) ≫ threeEnd := by
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro a r
  have hρ (x : ModuleCat.of ℚ ℚ) (r : 𝟙_ (ModuleCat.{0} ℚ)) :
      (ρ_ (ModuleCat.of ℚ ℚ)).hom.hom (x ⊗ₜ r) = (r : ℚ) * x :=
    ModuleCat.MonoidalCategory.rightUnitor_hom_apply (M := ModuleCat.of ℚ ℚ) x (r : ℚ)
  have h2 (x : ModuleCat.of ℚ ℚ) : (twoIso (ModuleCat.of ℚ ℚ)).hom.hom x = (2 : ℚ) * x :=
    twoIso_hom_apply _ x
  have h3 (x : ModuleCat.of ℚ ℚ) : threeEnd.hom x = (3 : ℚ) * x := rfl
  simp [hρ, h2, h3]
  ring

/-- Fibrewise: `2 · λ ≠ λ` on `ℚ ⊗ ℚ`. -/
theorem two_lambda_ne :
    (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom ≫ (twoIso _).hom ≠ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom := by
  intro h
  let o : 𝟙_ (ModuleCat.{0} ℚ) := (1 : ℚ)
  have h1 := congrArg (fun f => f.hom (o ⊗ₜ o)) h
  have hl (x r : 𝟙_ (ModuleCat.{0} ℚ)) :
      (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom.hom (r ⊗ₜ x) = (r : ℚ) * x :=
    ModuleCat.MonoidalCategory.leftUnitor_hom_apply (M := 𝟙_ (ModuleCat.{0} ℚ)) (r : ℚ) x
  have h2 (x : 𝟙_ (ModuleCat.{0} ℚ)) : (twoIso (𝟙_ (ModuleCat.{0} ℚ))).hom.hom x = (2 : ℚ) * x :=
    twoIso_hom_apply _ x
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, hl, h2] at h1
  have h3 : (2 : ℚ) * (1 * 1) = 1 * 1 := h1
  norm_num at h3

/-- The twist is genuine: `β ≠ λ`; at `(tt, tt, tt)` it is `2 · λ`. -/
theorem boolTwist_beta_ne_unitor :
    boolTwist.hom ≠ (λ_ (𝟙_ (Bool × Bool × Bool → ModuleCat.{0} ℚ))).hom :=
  fun h => two_lambda_ne (congrArg (fun f => f (true, true, true)) h)

section Mu2

open AddMonoidAlgebra OperAlgebroidSanity
open scoped TensorProduct

attribute [-simp] LaurentPolynomial.single_eq_C_mul_T

/-- `ℚ[ℤ/2] = ℚ[T]/(T² − 1)`, the coordinate ring of `μ₂`. -/
abbrev Mu2 : Type := AddMonoidAlgebra ℚ (ZMod 2)

/-- `ℚ[x][ℤ/2]`, the functions on `𝔸¹ × μ₂`. -/
abbrev LineMu2 : Type := AddMonoidAlgebra (Polynomial ℚ) (ZMod 2)

/-- The coaction `f(x) Tⁿ ↦ f(x) Tⁿ ⊗ Tⁿ` of `μ₂` on `𝔸¹ × μ₂`. -/
def lineMu2Coaction : LineMu2 →ₐ[Polynomial ℚ] LineMu2 ⊗[ℚ] Mu2 :=
  AddMonoidAlgebra.lift (Polynomial ℚ) (LineMu2 ⊗[ℚ] Mu2) (ZMod 2)
    { toFun n := single n.toAdd 1 ⊗ₜ single n.toAdd (1 : ℚ)
      map_one' := by simp [← one_def, Algebra.TensorProduct.one_def]
      map_mul' m n := by
        simp only [toAdd_mul, Algebra.TensorProduct.tmul_mul_tmul, single_mul_single, mul_one] }

/-- `lineMu2Coaction` on a monomial. -/
theorem lineMu2Coaction_single (n : ZMod 2) (r : Polynomial ℚ) :
    lineMu2Coaction (single n r) = single n r ⊗ₜ single n (1 : ℚ) := by
  rw [lineMu2Coaction, lift_single]
  simp [TensorProduct.smul_tmul', smul_single]

/-- The inverse `f(x) Tᵐ ⊗ Tⁿ ↦ f(x) T^{m-n} ⊗ Tⁿ` of the Galois map of `𝔸¹ × μ₂`. -/
def lineMu2GaloisInv : LineMu2 ⊗[ℚ] Mu2 →ₐ[Polynomial ℚ] LineMu2 ⊗[Polynomial ℚ] LineMu2 :=
  Algebra.TensorProduct.lift Algebra.TensorProduct.includeLeft
    (AddMonoidAlgebra.lift ℚ (LineMu2 ⊗[Polynomial ℚ] LineMu2) (ZMod 2)
      { toFun n := single (-n.toAdd) (1 : Polynomial ℚ) ⊗ₜ single n.toAdd (1 : Polynomial ℚ)
        map_one' := by simp [← one_def, Algebra.TensorProduct.one_def]
        map_mul' m n := by
          simp only [toAdd_mul, neg_add, Algebra.TensorProduct.tmul_mul_tmul, single_mul_single,
            mul_one] })
    fun _ _ ↦ Commute.all (S := LineMu2 ⊗[Polynomial ℚ] LineMu2) _ _

/-- The trivial `μ₂`-torsor `𝔸¹ × μ₂ → 𝔸¹` over `ℚ`. -/
def lineMu2Torsor : AlgebraicGeometry.AffineTorsor ℚ (Polynomial ℚ) LineMu2 Mu2 where
  coaction := lineMu2Coaction
  coaction_counit := by
    refine LinearMap.ext fun x => ?_
    induction x using induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, hx, hy, map_add]
    | single n r => simp [lineMu2Coaction_single]
  coaction_coassoc := by
    refine LinearMap.ext fun x => ?_
    induction x using induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, hx, hy, map_add]
    | single n r => simp [lineMu2Coaction_single]
  bijective := by
    refine Function.bijective_iff_has_inverse.2 ⟨lineMu2GaloisInv, fun x => ?_, fun x => ?_⟩
    · revert x
      refine DFunLike.congr_fun (f := lineMu2GaloisInv.comp (Algebra.TensorProduct.lift
        Algebra.TensorProduct.includeLeft lineMu2Coaction fun _ _ ↦
          Commute.all (S := LineMu2 ⊗[ℚ] Mu2) _ _)) (g := AlgHom.id (Polynomial ℚ) _) ?_
      refine Algebra.TensorProduct.ext (algHom_ext (fun n => ?_) (Subsingleton.elim _ _))
        (algHom_ext (fun n => ?_) (Subsingleton.elim _ _)) <;>
        simp [lineMu2GaloisInv, lineMu2Coaction_single, Algebra.TensorProduct.one_def,
          CharTwo.add_self_eq_zero, ← one_def]
    · revert x
      refine DFunLike.congr_fun (f := (Algebra.TensorProduct.lift
        Algebra.TensorProduct.includeLeft lineMu2Coaction fun _ _ ↦
          Commute.all (S := LineMu2 ⊗[ℚ] Mu2) _ _).comp lineMu2GaloisInv)
        (g := AlgHom.id (Polynomial ℚ) _) ?_
      refine Algebra.TensorProduct.ext (algHom_ext (fun n => ?_) (Subsingleton.elim _ _))
        (algHom_ext (fun n => ?_) (Subsingleton.elim _ _)) <;>
        simp [lineMu2GaloisInv, lineMu2Coaction_single, Algebra.TensorProduct.one_def,
          CharTwo.add_self_eq_zero, ← one_def]
  faithfullyFlat := inferInstance

/-- Restriction of functions from `𝔸¹ × 𝔾_m` to `𝔸¹ × μ₂`: `f(x) Tⁿ ↦ f(x) T^{n mod 2}`. -/
def restrictMu2 : LineGm →ₐ[Polynomial ℚ] LineMu2 :=
  mapDomainAlgHom (Polynomial ℚ) (Polynomial ℚ) (Int.castAddHom (ZMod 2))

/-- `restrictMu2` on a monomial. -/
theorem restrictMu2_single (n : ℤ) (r : Polynomial ℚ) :
    restrictMu2 (single n r) = single (n : ZMod 2) r := by
  simp [restrictMu2]

/-- The reduction of the trivial `𝔾_m`-torsor `𝔸¹ × 𝔾_m → 𝔸¹` to the closed subgroup
`μ₂ ⊂ 𝔾_m` (`F⁰_B ⊂ F⁰_G` with `B = μ₂`, `G = 𝔾_m`): `P_B = ℚ[x][T]/(T² − 1)`,
`J = (T² − 1)`, `π : ℚ[T^±] → ℚ[μ₂]` the restriction along `μ₂ ⊂ 𝔾_m` (induced by `ℤ → ℤ/2`),
`F_B = 𝔸¹ × μ₂` with its `μ₂`-coaction.
Catalogue: rt-def-subalgebroid-ab-infinitesimal-symmetries-f0-b-b-univ-n-univ. -/
def lineMu2Reduction : lineGmTorsor.Reduction LineMu2 Mu2 where
  q := restrictMu2
  q_surjective x := by
    induction x using induction_linear with
    | zero => exact ⟨0, map_zero _⟩
    | add a b ha hb =>
      obtain ⟨a', rfl⟩ := ha
      obtain ⟨b', rfl⟩ := hb
      exact ⟨a' + b', map_add _ _ _⟩
    | single n r =>
      obtain ⟨m, rfl⟩ := ZMod.intCast_surjective n
      exact ⟨single m r, restrictMu2_single m r⟩
  π := mapDomainBialgHom ℚ (Int.castAddHom (ZMod 2))
  π_surjective x := by
    induction x using induction_linear with
    | zero => exact ⟨0, map_zero _⟩
    | add a b ha hb =>
      obtain ⟨a', rfl⟩ := ha
      obtain ⟨b', rfl⟩ := hb
      exact ⟨a' + b', map_add _ _ _⟩
    | single n r =>
      obtain ⟨m, rfl⟩ := ZMod.intCast_surjective n
      exact ⟨single m r, mapDomainBialgHom_single (Int.castAddHom (ZMod 2)) m r⟩
  torsor := lineMu2Torsor
  coaction_q p := by
    induction p using induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single n r =>
      change lineMu2Coaction (restrictMu2 (single n r)) =
        TensorProduct.map _ _ (lineGmCoaction (single n r))
      rw [restrictMu2_single, lineMu2Coaction_single, lineGmCoaction_single,
        TensorProduct.map_tmul]
      congr 1
      · exact (restrictMu2_single n r).symm
      · exact (mapDomainBialgHom_single (Int.castAddHom (ZMod 2)) n (1 : ℚ)).symm

/-- `T² − 1 ∈ J`: `F_B` lies in `𝔸¹ × μ₂`. -/
theorem T_sq_sub_one_mem_mu2 :
    (single 2 1 - single 0 1 : LineGm) ∈ RingHom.ker lineMu2Reduction.q := by
  rw [RingHom.mem_ker]
  change restrictMu2 _ = 0
  rw [map_sub, restrictMu2_single, restrictMu2_single, sub_eq_zero]
  rfl

/-- `T − 1 ∉ J`: the reduction is not the one to `B = 1`, `F_B ≠ 𝔸¹ × {1}`. -/
theorem T_sub_one_not_mem_mu2 :
    (single 1 1 - single 0 1 : LineGm) ∉ RingHom.ker lineMu2Reduction.q := by
  rw [RingHom.mem_ker]
  change restrictMu2 _ ≠ 0
  rw [map_sub, restrictMu2_single, restrictMu2_single, sub_ne_zero]
  intro h
  exact absurd (single_left_injective (one_ne_zero (α := Polynomial ℚ)) h) (by decide)

/-- `J ≠ 0`: the reduction is not the one to `B = G`. -/
theorem single_two_sub_ne_zero : (single 2 1 - single 0 1 : LineGm) ≠ 0 := by
  rw [sub_ne_zero]
  intro h
  exact absurd (single_left_injective (one_ne_zero (α := Polynomial ℚ)) h) (by decide)

end Mu2

end RT.Witnesses.RepresentationTheory.GeometricLanglands.Oper.Algebroid
