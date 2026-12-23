import Canon.RepresentationTheory.GeometricLanglands.Oper.Algebroid
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.PowerSeries.Derivative

noncomputable section

namespace OperAlgebroidSanity

open Derivation
open scoped TensorProduct

section RelativeTangent

/-- Degenerate: `Θ_{S/S} = 0`; a derivation of `B` vanishing on `B` is zero.
Catalogue: rt-def-relative-tangent-sheaf. -/
theorem relativeTangent_self (k B : Type*) [CommRing k] [CommRing B] [Algebra k B] :
    relativeTangent k B B = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun D hD => Derivation.ext fun b => ?_
  simpa using DFunLike.congr_fun (LinearMap.mem_ker.1 hD) b

/-- Degenerate: over the point `Y = Spec k`, `Θ_{S/Y} = Θ_S`.
Catalogue: rt-def-relative-tangent-sheaf. -/
theorem relativeTangent_base (k B : Type*) [CommRing k] [CommRing B] [Algebra k B] :
    relativeTangent k k B = ⊤ :=
  eq_top_iff.2 fun D _ => LinearMap.mem_ker.2 (Derivation.ext fun a => by simp)

/-- Agreement: an `A`-linear derivation of `B` (Mathlib's `Derivation A B B`) lies in `Θ_{S/Y}`.
Catalogue: rt-def-relative-tangent-sheaf. -/
theorem restrictScalars_mem_relativeTangent {k A B : Type*} [CommRing k] [CommRing A]
    [CommRing B] [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    (D : Derivation A B B) : D.restrictScalars k ∈ relativeTangent k A B :=
  LinearMap.mem_ker.2 (Derivation.ext fun a => by simp)

/-- Agreement (converse): every `D ∈ Θ_{S/Y}` is `A`-linear, `D = D'.restrictScalars k` for some
`D' : Derivation A B B`; so `Θ_{S/Y}` is the image of Mathlib's `Derivation A B B` in `Der_k B`.
Catalogue: rt-def-relative-tangent-sheaf. -/
theorem exists_restrictScalars_of_mem_relativeTangent {k A B : Type*} [CommRing k] [CommRing A]
    [CommRing B] [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    {D : Derivation k B B} (hD : D ∈ relativeTangent k A B) :
    ∃ D' : Derivation A B B, D'.restrictScalars k = D := by
  have h0 : ∀ a : A, D (algebraMap A B a) = 0 := fun a => by
    simpa using DFunLike.congr_fun (LinearMap.mem_ker.1 hD) a
  refine ⟨⟨⟨⟨D, D.map_add⟩, fun a b => ?_⟩, D.map_one_eq_zero, D.leibniz⟩,
    Derivation.ext fun _ => rfl⟩
  change D (a • b) = a • D b
  rw [Algebra.smul_def, D.leibniz, h0, smul_zero, add_zero, algebraMap_smul]

end RelativeTangent

section Generic

variable {k R P H : Type*} [CommRing k] [CommRing R] [Algebra k R] [CommRing P] [Algebra k P]
  [Algebra R P] [IsScalarTower k R P] [CommRing H] [HopfAlgebra k H]
  (F : AlgebraicGeometry.AffineTorsor k R P H)

/-- Membership in `𝔤^univ`. -/
theorem mem_verticalSymmetries (D : atiyahAlgebroid F) :
    D ∈ verticalSymmetries F ↔ ∀ r : R, (D : Derivation k P P) (algebraMap R P r) = 0 := Iff.rfl

variable {PB HB : Type*} [CommRing PB] [Algebra k PB] [Algebra R PB] [IsScalarTower k R PB]
  [CommRing HB] [HopfAlgebra k HB]

/-- Membership in `A_B`. -/
theorem mem_borelSymmetries (E : F.Reduction PB HB) (D : atiyahAlgebroid F) :
    D ∈ borelSymmetries F E ↔
      ∀ p ∈ RingHom.ker E.q, (D : Derivation k P P) p ∈ RingHom.ker E.q := Iff.rfl

/-- Membership in `𝔟^univ`. -/
theorem mem_borelVertical (E : F.Reduction PB HB) (D : borelSymmetries F E) :
    D ∈ borelVertical F E ↔ (D : atiyahAlgebroid F) ∈ verticalSymmetries F := Iff.rfl

/-- The reduction of `F` to the whole group (`J = 0`, `B = G`). -/
def selfReduction : F.Reduction P H where
  q := AlgHom.id R P
  q_surjective := Function.surjective_id
  π := BialgHom.id k H
  π_surjective := Function.surjective_id
  torsor := F
  coaction_q p := by
    rw [show TensorProduct.map ((AlgHom.id R P).restrictScalars k).toLinearMap
      (BialgHom.id k H).toLinearMap = LinearMap.id from TensorProduct.map_id]
    rfl

/-- Characterisation: `𝔤^univ` is the kernel of the anchor `A_G → Der R` (exactness of
`0 → 𝔤^univ → A_G → Der R`).
Catalogue: rt-def-lie-algebroid-ag-infinitesimal-symmetries-f0-g. -/
theorem mem_verticalSymmetries_iff (D : atiyahAlgebroid F) :
    D ∈ verticalSymmetries F ↔ atiyahAnchor F D = 0 := by
  have := F.faithfullyFlat
  have spec : ∀ r, algebraMap R P (atiyahAnchor F D r) =
      (D : Derivation k P P) (algebraMap R P r) := fun r => (D.2.1 r).choose_spec
  rw [mem_verticalSymmetries]
  constructor
  · intro h
    ext r
    apply FaithfulSMul.algebraMap_injective R P
    rw [spec, h r, Derivation.zero_apply, map_zero]
  · intro h r
    rw [← spec, h, Derivation.zero_apply, map_zero]

/-- Degenerate: for the reduction to `B = G` (`J = 0`), `A_B = A_G`.
Catalogue: rt-def-subalgebroid-ab-infinitesimal-symmetries-f0-b-b-univ-n-univ. -/
theorem borelSymmetries_self : borelSymmetries F (selfReduction F) = ⊤ :=
  eq_top_iff.2 fun D _ => (mem_borelSymmetries F _ D).2 fun p hp => by
    rw [RingHom.mem_ker] at hp ⊢
    change p = 0 at hp
    change (D : Derivation k P P) p = 0
    rw [hp, map_zero]

/-- Characterisation: `Der O → A_G` lifts the `Der O`-action on the base, `π ∘ (Der O → A_G) =
derA` (so it lands in the algebroid over `Der R`).
Catalogue: rt-def-lie-algebroid-ag-infinitesimal-symmetries-f0-g. -/
theorem atiyahAnchor_derOToAtiyah (T : AlgebraicGeometry.DerOTorsor k R P H)
    (ξ : Derivation k (PowerSeries k) (PowerSeries k)) :
    atiyahAnchor T.toAffineTorsor (derOToAtiyah T ξ) = T.derA ξ := by
  have := T.faithfullyFlat
  refine Derivation.ext fun r => FaithfulSMul.algebraMap_injective R P ?_
  rw [← T.derP_algebraMap ξ r]
  exact ((derOToAtiyah T ξ).2.1 r).choose_spec

end Generic

section AtiyahPlane

open MvPolynomial

/-- `ℚ[x, y]`. -/
abbrev Plane : Type := MvPolynomial (Fin 2) ℚ

/-- A torsor for `Oper.Poisson`, for any base: the trivial group (`H = ℚ`) acting
on `Spec A` over `X = Spec A`. -/
def unitTorsor (A : Type) [CommRing A] [Algebra ℚ A] :
    AlgebraicGeometry.AffineTorsor ℚ A A ℚ where
  coaction := (Algebra.TensorProduct.rid ℚ A A).symm.toAlgHom
  coaction_counit := by ext; simp
  coaction_coassoc := by ext; simp
  bijective := by
    have : (Algebra.TensorProduct.lift Algebra.TensorProduct.includeLeft
        (Algebra.TensorProduct.rid ℚ A A).symm.toAlgHom fun _ _ ↦ Commute.all _ _ :
          A ⊗[A] A →ₐ[A] A ⊗[ℚ] ℚ) =
        (Algebra.TensorProduct.rid ℚ A A).symm.toAlgHom.comp
          (Algebra.TensorProduct.lid A A).toAlgHom :=
      Algebra.TensorProduct.ext' fun a b => by simp
    rw [this]
    exact (Algebra.TensorProduct.rid ℚ A A).symm.bijective.comp
      (Algebra.TensorProduct.lid A A).bijective
  faithfullyFlat := inferInstance

/-- The trivial group acting on `Spec P` over `X = Spec P`, `P = ℚ[x, y]`. -/
abbrev trivialTorsor : AlgebraicGeometry.AffineTorsor ℚ Plane Plane ℚ := unitTorsor Plane

/-- For the trivial group over `X = Spec P` every derivation is in `E_F`
(`E_F = Θ_X`). -/
theorem mem_atiyahAlgebroid_trivial (D : Derivation ℚ Plane Plane) :
    D ∈ Derivation.atiyahAlgebroid trivialTorsor :=
  ⟨fun r => ⟨D r, rfl⟩, fun p => by simp [trivialTorsor, unitTorsor]⟩

/-- Degenerate: for the trivial group over `X = Spec P` (`R = P`), `𝔤^univ = 0`: a derivation
killing every function on `X = Spec P` is zero.
Catalogue: rt-def-lie-algebroid-ag-infinitesimal-symmetries-f0-g. -/
theorem verticalSymmetries_trivialTorsor : verticalSymmetries trivialTorsor = ⊥ :=
  (LieSubmodule.eq_bot_iff _).2 fun D hD => Subtype.ext (Derivation.ext fun p =>
    ((mem_verticalSymmetries _ D).1 hD p).trans (Derivation.zero_apply p).symm)

end AtiyahPlane

section AtiyahGm

open AddMonoidAlgebra

attribute [-simp] LaurentPolynomial.single_eq_C_mul_T

/-- `ℚ[ℤ] = ℚ[T, T⁻¹]`, the coordinate ring of `𝔾_m` (`single n 1 = Tⁿ`). -/
abbrev Gm : Type := AddMonoidAlgebra ℚ ℤ

/-- `ℚ[x][T, T⁻¹] ≅ ℚ[x] ⊗ ℚ[T, T⁻¹]`, the functions on `𝔸¹ × 𝔾_m` over `ℚ`. -/
abbrev LineGm : Type := AddMonoidAlgebra (Polynomial ℚ) ℤ

/-- The coaction `f(x) Tⁿ ↦ f(x) Tⁿ ⊗ Tⁿ` (`id ⊗ comul`), an `ℚ[x]`-algebra map. -/
def lineGmCoaction : LineGm →ₐ[Polynomial ℚ] LineGm ⊗[ℚ] Gm :=
  AddMonoidAlgebra.lift (Polynomial ℚ) (LineGm ⊗[ℚ] Gm) ℤ
    { toFun n := single n.toAdd 1 ⊗ₜ single n.toAdd (1 : ℚ)
      map_one' := by simp [← one_def, Algebra.TensorProduct.one_def]
      map_mul' m n := by
        simp only [toAdd_mul, Algebra.TensorProduct.tmul_mul_tmul, single_mul_single, mul_one] }

theorem lineGmCoaction_single (n : ℤ) (r : Polynomial ℚ) :
    lineGmCoaction (single n r) = single n r ⊗ₜ single n (1 : ℚ) := by
  rw [lineGmCoaction, lift_single]
  simp [TensorProduct.smul_tmul', smul_single]

/-- The inverse `f(x) T^m ⊗ Tⁿ ↦ f(x) T^{m-n} ⊗ Tⁿ` of the Galois map of the trivial
`𝔾_m`-torsor over `𝔸¹`. -/
def lineGmGaloisInv : LineGm ⊗[ℚ] Gm →ₐ[Polynomial ℚ] LineGm ⊗[Polynomial ℚ] LineGm :=
  Algebra.TensorProduct.lift Algebra.TensorProduct.includeLeft
    (AddMonoidAlgebra.lift ℚ (LineGm ⊗[Polynomial ℚ] LineGm) ℤ
      { toFun n := single (-n.toAdd) (1 : Polynomial ℚ) ⊗ₜ single n.toAdd (1 : Polynomial ℚ)
        map_one' := by simp [← one_def, Algebra.TensorProduct.one_def]
        map_mul' m n := by
          simp only [toAdd_mul, neg_add, Algebra.TensorProduct.tmul_mul_tmul, single_mul_single,
            mul_one] })
    fun _ _ ↦ Commute.all (S := LineGm ⊗[Polynomial ℚ] LineGm) _ _

/-- The trivial `𝔾_m`-torsor `𝔸¹ × 𝔾_m → 𝔸¹` over `ℚ`: `R = ℚ[x]`,
`P = ℚ[x][T, T⁻¹] ≅ ℚ[x] ⊗ ℚ[T, T⁻¹]`, `H = ℚ[T, T⁻¹]`, coaction `id ⊗ comul`; a
positive-dimensional base and a nontrivial group (`atiyahAnchor_lineDx`,
`atiyahAnchor_lineEuler`). -/
def lineGmTorsor : AlgebraicGeometry.AffineTorsor ℚ (Polynomial ℚ) LineGm Gm where
  coaction := lineGmCoaction
  coaction_counit := by
    refine LinearMap.ext fun x => ?_
    induction x using induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, hx, hy, map_add]
    | single n r => simp [lineGmCoaction_single]
  coaction_coassoc := by
    refine LinearMap.ext fun x => ?_
    induction x using induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, hx, hy, map_add]
    | single n r => simp [lineGmCoaction_single]
  bijective := by
    refine Function.bijective_iff_has_inverse.2 ⟨lineGmGaloisInv, fun x => ?_, fun x => ?_⟩
    · revert x
      refine DFunLike.congr_fun (f := lineGmGaloisInv.comp (Algebra.TensorProduct.lift
        Algebra.TensorProduct.includeLeft lineGmCoaction fun _ _ ↦
          Commute.all (S := LineGm ⊗[ℚ] Gm) _ _)) (g := AlgHom.id (Polynomial ℚ) _) ?_
      refine Algebra.TensorProduct.ext (algHom_ext (fun n => ?_) (Subsingleton.elim _ _))
        (algHom_ext (fun n => ?_) (Subsingleton.elim _ _)) <;>
        simp [lineGmGaloisInv, lineGmCoaction_single, Algebra.TensorProduct.one_def, ← one_def]
    · revert x
      refine DFunLike.congr_fun (f := (Algebra.TensorProduct.lift
        Algebra.TensorProduct.includeLeft lineGmCoaction fun _ _ ↦
          Commute.all (S := LineGm ⊗[ℚ] Gm) _ _).comp lineGmGaloisInv)
        (g := AlgHom.id (Polynomial ℚ) _) ?_
      refine Algebra.TensorProduct.ext (algHom_ext (fun n => ?_) (Subsingleton.elim _ _))
        (algHom_ext (fun n => ?_) (Subsingleton.elim _ _)) <;>
        simp [lineGmGaloisInv, lineGmCoaction_single, Algebra.TensorProduct.one_def, ← one_def]
  faithfullyFlat := inferInstance

/-- The linear map `f(x) Tⁿ ↦ f'(x) Tⁿ`. -/
def lineDxLinear : LineGm →ₗ[ℚ] LineGm :=
  (Finsupp.lsum ℚ fun n : ℤ =>
    lsingle (R := ℚ) (S := Polynomial ℚ) n ∘ₗ Polynomial.derivative) ∘ₗ
      (coeffLinearEquiv ℚ).toLinearMap

theorem lineDxLinear_single (n : ℤ) (r : Polynomial ℚ) :
    lineDxLinear (single n r) = single n (Polynomial.derivative r) := by
  simp [lineDxLinear, coeffLinearEquiv, coeff_single, lsingle_apply]

/-- The horizontal field `∂ₓ ⊗ 1` on `𝔸¹ × 𝔾_m`. -/
def lineDx : Derivation ℚ LineGm LineGm :=
  Derivation.mk' lineDxLinear fun a b => by
    induction a using induction_linear with
    | zero => simp
    | add p q hp hq => simp only [add_mul, map_add, hp, hq, add_smul, smul_add]; abel
    | single m r =>
      induction b using induction_linear with
      | zero => simp
      | add p q hp hq => simp only [mul_add, map_add, hp, hq, add_smul, smul_add]; abel
      | single n s =>
        rw [single_mul_single, lineDxLinear_single, lineDxLinear_single, lineDxLinear_single,
          smul_eq_mul, smul_eq_mul, single_mul_single, single_mul_single, add_comm n m,
          ← single_add, Polynomial.derivative_mul, mul_comm s,
          add_comm (Polynomial.derivative r * s)]

/-- The linear map `f(x) Tⁿ ↦ n f(x) Tⁿ`. -/
def lineEulerLinear : LineGm →ₗ[ℚ] LineGm :=
  (Finsupp.lsum ℚ fun n : ℤ => (n : ℚ) • lsingle (R := ℚ) (S := Polynomial ℚ) n) ∘ₗ
    (coeffLinearEquiv ℚ).toLinearMap

theorem lineEulerLinear_single (n : ℤ) (r : Polynomial ℚ) :
    lineEulerLinear (single n r) = single n ((n : ℚ) • r) := by
  simp [lineEulerLinear, coeffLinearEquiv, coeff_single, lsingle_apply]

/-- The vertical Euler field `1 ⊗ T d/dT` on `𝔸¹ × 𝔾_m`. -/
def lineEuler : Derivation ℚ LineGm LineGm :=
  Derivation.mk' lineEulerLinear fun a b => by
    induction a using induction_linear with
    | zero => simp
    | add p q hp hq => simp only [add_mul, map_add, hp, hq, add_smul, smul_add]; abel
    | single m r =>
      induction b using induction_linear with
      | zero => simp
      | add p q hp hq => simp only [mul_add, map_add, hp, hq, add_smul, smul_add]; abel
      | single n s =>
        rw [single_mul_single, lineEulerLinear_single, lineEulerLinear_single,
          lineEulerLinear_single, smul_eq_mul, smul_eq_mul, single_mul_single, single_mul_single,
          add_comm n m, ← single_add, Int.cast_add, mul_smul_comm, mul_smul_comm, mul_comm s r,
          add_smul, add_comm ((m : ℚ) • (r * s))]

/-- `∂ₓ ⊗ 1` preserves `ℚ[x]` and commutes with the coaction, so it is in `E_F`. -/
theorem lineDx_mem : lineDx ∈ Derivation.atiyahAlgebroid lineGmTorsor := by
  refine ⟨fun r => ⟨Polynomial.derivative r, ?_⟩, fun p => ?_⟩
  · change single 0 _ = lineDxLinear (single 0 r)
    rw [lineDxLinear_single]
    rfl
  · induction p using induction_linear with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | single n r =>
      change lineGmCoaction (lineDxLinear (single n r)) =
        (lineDxLinear.rTensor Gm) (lineGmCoaction (single n r))
      rw [lineDxLinear_single, lineGmCoaction_single, lineGmCoaction_single,
        LinearMap.rTensor_tmul, lineDxLinear_single]

/-- The vertical Euler field `1 ⊗ T d/dT` commutes with the coaction and kills `ℚ[x]`,
so it is in `E_F`. -/
theorem lineEuler_mem : lineEuler ∈ Derivation.atiyahAlgebroid lineGmTorsor := by
  refine ⟨fun r => ⟨0, ?_⟩, fun p => ?_⟩
  · change single 0 0 = lineEulerLinear (single 0 r)
    rw [lineEulerLinear_single, Int.cast_zero, zero_smul]
  · induction p using induction_linear with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | single n r =>
      change lineGmCoaction (lineEulerLinear (single n r)) =
        (lineEulerLinear.rTensor Gm) (lineGmCoaction (single n r))
      rw [lineEulerLinear_single, lineGmCoaction_single, lineGmCoaction_single,
        LinearMap.rTensor_tmul, lineEulerLinear_single]

/-- The vertical Euler field `1 ⊗ T d/dT` on `𝔸¹ × 𝔾_m` lies in `𝔤^univ`.
Catalogue: rt-def-lie-algebroid-ag-infinitesimal-symmetries-f0-g. -/
theorem lineEuler_mem_vertical :
    (⟨lineEuler, lineEuler_mem⟩ : atiyahAlgebroid lineGmTorsor) ∈
      verticalSymmetries lineGmTorsor :=
  (mem_verticalSymmetries _ _).2 fun r => by
    change lineEulerLinear (single 0 r) = 0
    simp [lineEulerLinear_single]

/-- Non-instance: the horizontal field `∂ₓ ⊗ 1` is not vertical (`∂ₓ x = 1`).
Catalogue: rt-def-lie-algebroid-ag-infinitesimal-symmetries-f0-g. -/
theorem lineDx_not_mem_vertical :
    (⟨lineDx, lineDx_mem⟩ : atiyahAlgebroid lineGmTorsor) ∉ verticalSymmetries lineGmTorsor :=
  fun h => by
    have := (mem_verticalSymmetries _ _).1 h Polynomial.X
    change lineDxLinear (single 0 Polynomial.X) = 0 at this
    rw [lineDxLinear_single, Polynomial.derivative_X, single_eq_zero] at this
    exact one_ne_zero this

/-- At the reduction to `B = G` (`J = 0`), the Euler field lies in `𝔟^univ`.
Catalogue: rt-def-subalgebroid-ab-infinitesimal-symmetries-f0-b-b-univ-n-univ. -/
theorem lineEuler_mem_borelVertical :
    (⟨⟨lineEuler, lineEuler_mem⟩, by rw [borelSymmetries_self]; exact LieSubalgebra.mem_top _⟩ :
      borelSymmetries lineGmTorsor (selfReduction lineGmTorsor)) ∈
      borelVertical lineGmTorsor (selfReduction lineGmTorsor) :=
  (mem_borelVertical _ _ _).2 lineEuler_mem_vertical

/-- Non-instance: at the reduction to `B = G`, `∂ₓ ⊗ 1 ∈ A_B` is not in `𝔟^univ`.
Catalogue: rt-def-subalgebroid-ab-infinitesimal-symmetries-f0-b-b-univ-n-univ. -/
theorem lineDx_not_mem_borelVertical :
    (⟨⟨lineDx, lineDx_mem⟩, by rw [borelSymmetries_self]; exact LieSubalgebra.mem_top _⟩ :
      borelSymmetries lineGmTorsor (selfReduction lineGmTorsor)) ∉
      borelVertical lineGmTorsor (selfReduction lineGmTorsor) :=
  fun h => lineDx_not_mem_vertical ((mem_borelVertical _ _ _).1 h)

/-- `T ↦ 1`, restriction of functions from `𝔸¹ × 𝔾_m` to `𝔸¹ × {1}`. -/
def lineGmAug : LineGm →ₐ[Polynomial ℚ] Polynomial ℚ :=
  AddMonoidAlgebra.lift (Polynomial ℚ) (Polynomial ℚ) ℤ 1

theorem lineGmAug_single (n : ℤ) (r : Polynomial ℚ) : lineGmAug (single n r) = r := by
  rw [lineGmAug, lift_single, MonoidHom.one_apply, smul_eq_mul, mul_one]

/-- The reduction of `𝔸¹ × 𝔾_m → 𝔸¹` to the trivial group `B = 1`: `J = (T − 1)`,
`P/J = ℚ[x]`, `H/I_B = ℚ` (`π` the counit), `F_B = 𝔸¹ × {1}`. -/
def lineGmUnitReduction : lineGmTorsor.Reduction (Polynomial ℚ) ℚ where
  q := lineGmAug
  q_surjective r := ⟨single 0 r, lineGmAug_single 0 r⟩
  π := Bialgebra.counitBialgHom ℚ Gm
  π_surjective c := ⟨single 0 c, by simp [Bialgebra.counitBialgHom_apply]⟩
  torsor := unitTorsor (Polynomial ℚ)
  coaction_q p := by
    induction p using induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single n r =>
      change (Algebra.TensorProduct.rid ℚ (Polynomial ℚ) (Polynomial ℚ)).symm (lineGmAug _) =
        TensorProduct.map _ _ (lineGmCoaction (single n r))
      rw [lineGmCoaction_single, TensorProduct.map_tmul]
      simp only [AlgHom.toLinearMap_apply, AlgHom.restrictScalars_apply, lineGmAug_single,
        Algebra.TensorProduct.rid_symm_apply]
      congr 1
      change _ = Coalgebra.counit (single n (1 : ℚ))
      simp

/-- `T − 1 ∈ J` for the reduction to `B = 1`. -/
theorem T_sub_one_mem_unit :
    (single 1 1 - single 0 1 : LineGm) ∈ RingHom.ker lineGmUnitReduction.q := by
  rw [RingHom.mem_ker]
  change lineGmAug _ = 0
  rw [map_sub, lineGmAug_single, lineGmAug_single, sub_self]

/-- `q ∘ ∂ₓ = ∂ₓ ∘ q`. -/
theorem lineGmAug_lineDx (p : LineGm) :
    lineGmAug (lineDx p) = Polynomial.derivative (lineGmAug p) := by
  induction p using induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single n r =>
    change lineGmAug (lineDxLinear (single n r)) = _
    rw [lineDxLinear_single, lineGmAug_single, lineGmAug_single]

/-- At the reduction to `B = 1` (`J = (T − 1)`), the horizontal field `∂ₓ ⊗ 1`
preserves `J`, so it lies in `A_B` (it is tangent to `𝔸¹ × {1}`).
Catalogue: rt-def-subalgebroid-ab-infinitesimal-symmetries-f0-b-b-univ-n-univ. -/
theorem lineDx_mem_borelSymmetries_unit :
    (⟨lineDx, lineDx_mem⟩ : atiyahAlgebroid lineGmTorsor) ∈
      borelSymmetries lineGmTorsor lineGmUnitReduction :=
  (mem_borelSymmetries _ _ _).2 fun p hp => by
    rw [RingHom.mem_ker] at hp ⊢
    change lineGmAug p = 0 at hp
    change lineGmAug (lineDx p) = 0
    rw [lineGmAug_lineDx, hp, map_zero]

/-- Non-instance: at the reduction to `B = 1` (`J = (T − 1)`), the Euler field `T d/dT` is not
in `A_B`: it sends `T − 1 ∈ J` to `T ∉ J`.
Catalogue: rt-def-subalgebroid-ab-infinitesimal-symmetries-f0-b-b-univ-n-univ. -/
theorem lineEuler_not_mem_borelSymmetries_unit :
    (⟨lineEuler, lineEuler_mem⟩ : atiyahAlgebroid lineGmTorsor) ∉
      borelSymmetries lineGmTorsor lineGmUnitReduction := fun h => by
  have h1 := (mem_borelSymmetries _ _ _).1 h _ T_sub_one_mem_unit
  rw [RingHom.mem_ker] at h1
  change lineGmAug (lineEulerLinear (single 1 1 - single 0 1)) = 0 at h1
  rw [map_sub, lineEulerLinear_single, lineEulerLinear_single, map_sub, lineGmAug_single,
    lineGmAug_single] at h1
  simp at h1

/-- The `m`-th coefficient of a function on `𝔾_m`. -/
def gmCoeff (m : ℤ) : Gm →ₗ[ℚ] ℚ :=
  Finsupp.lapply m ∘ₗ (coeffLinearEquiv ℚ).toLinearMap

/-- `(1 ⊗ coeff_m) ∘ ρ` extracts the degree-`m` part `f_m(x) T^m`. -/
theorem rid_gmCoeff_coaction (m : ℤ) (y : LineGm) :
    TensorProduct.rid ℚ LineGm ((gmCoeff m).lTensor LineGm (lineGmCoaction y)) =
      single m (y.coeff m) := by
  induction y using induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb, coeff_add, Finsupp.add_apply, single_add]
  | single n r =>
    rw [lineGmCoaction_single, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, coeff_single]
    simp only [gmCoeff, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      Finsupp.lapply_apply, coeffLinearEquiv, Finsupp.single_apply]
    split_ifs with h
    · subst h; simp [coeff_single]
    · simp [h]

/-- `ρ(y) = y ⊗ Tⁿ` forces `y = f(x) Tⁿ`. -/
theorem eq_single_of_coaction (y : LineGm) (n : ℤ)
    (h : lineGmCoaction y = y ⊗ₜ single n (1 : ℚ)) : y = single n (y.coeff n) := by
  refine coeff_injective (Finsupp.ext fun m => ?_)
  rw [coeff_single, Finsupp.single_apply]
  split_ifs with hnm
  · rw [hnm]
  · have := rid_gmCoeff_coaction m y
    rw [h, LinearMap.lTensor_tmul, TensorProduct.rid_tmul] at this
    have h0 : gmCoeff m (single n (1 : ℚ)) = 0 := by
      simp [gmCoeff, coeffLinearEquiv, coeff_single, hnm]
    rw [h0, zero_smul, eq_comm, single_eq_zero] at this
    exact this

/-- Every `D ∈ A_G` has `D(T) = f(x) T` (equivariance). -/
theorem atiyah_T (D : atiyahAlgebroid lineGmTorsor) :
    (D : Derivation ℚ LineGm LineGm) (single 1 1) =
      single 1 (((D : Derivation ℚ LineGm LineGm) (single 1 1)).coeff 1) := by
  refine eq_single_of_coaction _ 1 ?_
  have := D.2.2 (single 1 1)
  change lineGmCoaction _ = _ at this
  rw [this]
  change (LinearMap.rTensor Gm (D : Derivation ℚ LineGm LineGm).toLinearMap)
    (lineGmCoaction (single 1 1)) = _
  rw [lineGmCoaction_single, LinearMap.rTensor_tmul]
  rfl

/-- A derivation of `ℚ[x][T, T⁻¹]` killing `ℚ[x]` and `T` is zero. -/
theorem lineGm_derivation_eq_zero (D : Derivation ℚ LineGm LineGm)
    (hR : ∀ r, D (single 0 r) = 0) (hT : D (single 1 1) = 0) : D = 0 := by
  have h1 : (single (-1) 1 : LineGm) * single 1 1 = 1 := by
    rw [single_mul_single, neg_add_cancel, mul_one, ← one_def]
  have h0 : (single 1 1 : LineGm) • D (single (-1) 1) = 0 := by
    have := D.leibniz (single (-1) 1) (single 1 1)
    rwa [h1, D.map_one_eq_zero, hT, smul_zero, zero_add, eq_comm] at this
  have hTinv : D (single (-1) 1) = 0 := by
    calc D (single (-1) 1) = ((single (-1) 1 : LineGm) * single 1 1) • D (single (-1) 1) := by
          rw [h1, one_smul]
      _ = 0 := by rw [mul_smul, h0, smul_zero]
  have hpow : ∀ n : ℤ, D (single n 1) = 0 := by
    intro n
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
    · have : (single (m : ℤ) 1 : LineGm) = single 1 1 ^ m := by
        rw [single_pow, one_pow, nsmul_one]
      rw [this, D.leibniz_pow, hT, smul_zero, smul_zero]
    · have : (single (-(m : ℤ)) 1 : LineGm) = single (-1) 1 ^ m := by
        rw [single_pow, one_pow, smul_neg, nsmul_one]
      rw [this, D.leibniz_pow, hTinv, smul_zero, smul_zero]
  refine Derivation.ext fun p => ?_
  rw [Derivation.zero_apply]
  induction p using induction_linear with
  | zero => exact D.map_zero
  | add a b ha hb => rw [D.map_add, ha, hb, add_zero]
  | single n r =>
    have : (single n r : LineGm) = single 0 r * single n 1 := by
      rw [single_mul_single, zero_add, mul_one]
    rw [this, D.leibniz, hR, hpow, smul_zero, smul_zero, add_zero]

/-- A derivation killing `ℚ[x]` is `ℚ[x]`-linear on `f(x) T`. -/
theorem apply_single_one (D : Derivation ℚ LineGm LineGm) (hR : ∀ r, D (single 0 r) = 0)
    (c : Polynomial ℚ) : D (single 1 c) = single 0 c * D (single 1 1) := by
  have : (single 1 c : LineGm) = single 0 c * single 1 1 := by
    rw [single_mul_single, zero_add, mul_one]
  rw [this, D.leibniz, hR, smul_zero, add_zero, smul_eq_mul]

/-- Characterisation at `J ≠ 0`: for the reduction to `B = 1` (`J = (T − 1)`), `𝔟^univ = 0`
(`𝔟 = Lie B = 0`): a vertical `D ∈ A_B` has `D(T) = f T` with `f = q(D(T − 1)) = 0`.
Catalogue: rt-def-subalgebroid-ab-infinitesimal-symmetries-f0-b-b-univ-n-univ. -/
theorem borelVertical_unit_eq_bot : borelVertical lineGmTorsor lineGmUnitReduction = ⊥ := by
  refine (LieSubmodule.eq_bot_iff _).2 fun D hD => ?_
  have hV := (mem_borelVertical _ _ _).1 hD
  have hR : ∀ r, ((D : atiyahAlgebroid lineGmTorsor) : Derivation ℚ LineGm LineGm)
      (single 0 r) = 0 := fun r => (mem_verticalSymmetries _ _).1 hV r
  have hJ := (mem_borelSymmetries _ _ _).1 D.2 _ T_sub_one_mem_unit
  rw [RingHom.mem_ker, map_sub, hR, sub_zero] at hJ
  change lineGmAug _ = 0 at hJ
  rw [atiyah_T, lineGmAug_single] at hJ
  have hT : ((D : atiyahAlgebroid lineGmTorsor) : Derivation ℚ LineGm LineGm) (single 1 1) = 0 := by
    rw [atiyah_T, hJ, single_zero]
  exact Subtype.ext (Subtype.ext (lineGm_derivation_eq_zero _ hR hT))

/-- Characterisation: for `𝔾_m` (a torus, `𝔫 = 0`) at the reduction to `B = G`,
`𝔫^univ = [𝔟^univ, 𝔟^univ] = 0`: vertical symmetries `D_i(T) = f_i T` commute.
Catalogue: rt-def-subalgebroid-ab-infinitesimal-symmetries-f0-b-b-univ-n-univ. -/
theorem borelNilradical_self_eq_bot :
    borelNilradical lineGmTorsor (selfReduction lineGmTorsor) = ⊥ := by
  refine (LieSubmodule.lie_eq_bot_iff _ _).2 fun x hx y hy => ?_
  have hR₁ : ∀ r, ((x : atiyahAlgebroid lineGmTorsor) : Derivation ℚ LineGm LineGm)
      (single 0 r) = 0 :=
    fun r => (mem_verticalSymmetries _ _).1 ((mem_borelVertical _ _ _).1 hx) r
  have hR₂ : ∀ r, ((y : atiyahAlgebroid lineGmTorsor) : Derivation ℚ LineGm LineGm)
      (single 0 r) = 0 :=
    fun r => (mem_verticalSymmetries _ _).1 ((mem_borelVertical _ _ _).1 hy) r
  obtain ⟨c₁, h₁⟩ : ∃ c, ((x : atiyahAlgebroid lineGmTorsor) : Derivation ℚ LineGm LineGm)
      (single 1 1) = single 1 c := ⟨_, atiyah_T _⟩
  obtain ⟨c₂, h₂⟩ : ∃ c, ((y : atiyahAlgebroid lineGmTorsor) : Derivation ℚ LineGm LineGm)
      (single 1 1) = single 1 c := ⟨_, atiyah_T _⟩
  refine Subtype.ext (Subtype.ext (lineGm_derivation_eq_zero _ (fun r => ?_) ?_))
  · rw [LieSubalgebra.coe_bracket, LieSubalgebra.coe_bracket, Derivation.commutator_apply, hR₁,
      hR₂, map_zero, map_zero, sub_self]
  · rw [LieSubalgebra.coe_bracket, LieSubalgebra.coe_bracket, Derivation.commutator_apply, h₂,
      h₁, apply_single_one _ hR₁, apply_single_one _ hR₂,
      h₁, h₂, single_mul_single, single_mul_single, mul_comm c₂ c₁, sub_self]

end AtiyahGm

section Disc

variable {k O Λ : Type*} [CommRing k] [CommRing O] [Algebra k O] [AddCommGroup Λ] (n : Λ →+ ℤ)

/-- `n(u) ∈ ^LH(O)`, `λ ↦ u^{n(λ)}`. -/
def cochar (u : Oˣ) : Multiplicative Λ →* Oˣ := (zpowersHom Oˣ u).comp n.toMultiplicative

/-- Characterisation: for `n(λ) = 1` the line bundle of `Ω` along `λ` is `ω`:
`[(α, t)] ↦ t(λ) α` is well defined on `Ω`.
Catalogue: rt-con-canonical-principal-lh-bundle-omega-disc. -/
theorem canonicalTorus_lineBundle (l : Λ) (hl : n l = 1)
    {x y : CanonicalBundle.Generator k O × (Multiplicative Λ →* Oˣ)}
    (h : (canonicalTorusSetoid k O Λ n).r x y) :
    ((x.2 (.ofAdd l) : O) • x.1.1) = (y.2 (.ofAdd l) : O) • y.1.1 := by
  obtain ⟨u, h₁, h₂⟩ := h
  rw [h₂ l, hl, zpow_one, h₁, smul_smul, Units.val_mul, mul_comm]

/-- Characterisation: `Ω = n_*(ω^×)`: replacing `α` by `uα` is the action of `n(u) ∈ ^LH(O)`.
Catalogue: rt-con-canonical-principal-lh-bundle-omega-disc. -/
theorem canonicalTorus_mk_smul (α β : CanonicalBundle.Generator k O) (u : Oˣ)
    (h : β.1 = (u : O) • α.1) (t : Multiplicative Λ →* Oˣ) :
    (Quotient.mk _ (β, t) : CanonicalTorusBundle k O Λ n) = cochar n u • Quotient.mk _ (α, t) :=
  (Quotient.sound (s := canonicalTorusSetoid k O Λ n) (a := (α, t * cochar n u)) (b := (β, t))
    ⟨u, h, fun l => by simp [cochar, mul_comm]⟩).symm

/-- Degenerate: for `n = 0` the bundle is trivial: `[(α, t)] = [(β, t)]` whenever `β = uα`.
Catalogue: rt-con-canonical-principal-lh-bundle-omega-disc. -/
theorem canonicalTorus_zero (α β : CanonicalBundle.Generator k O) (u : Oˣ)
    (h : β.1 = (u : O) • α.1) (t : Multiplicative Λ →* Oˣ) :
    (Quotient.mk _ (α, t) : CanonicalTorusBundle k O Λ 0) = Quotient.mk _ (β, t) :=
  Quotient.sound ⟨u, h, fun l => by simp⟩

/-- `d(ab) = a db + b da`. -/
theorem dForm_mul (a b : O) : dForm k O (a * b) = a • dForm k O b + b • dForm k O a :=
  LinearMap.ext fun D => D.leibniz a b

/-- A `k`-derivation of `k⟦z⟧` killing `z` is zero (`z`-adic argument). -/
theorem powerSeries_derivation_eq_zero (k : Type*) [CommRing k]
    (E : Derivation k (PowerSeries k) (PowerSeries k)) (h : E PowerSeries.X = 0)
    (f : PowerSeries k) : E f = 0 := by
  have key : ∀ N : ℕ, ∀ f : PowerSeries k, (PowerSeries.X : PowerSeries k) ^ N ∣ E f := by
    intro N
    induction N with
    | zero => intro f; simp
    | succ N ih =>
      intro f
      rw [PowerSeries.eq_X_mul_shift_add_const f, map_add, Derivation.leibniz, h]
      have hC : E (PowerSeries.C (PowerSeries.constantCoeff f)) = 0 :=
        E.map_algebraMap (PowerSeries.constantCoeff f)
      rw [hC, smul_zero, add_zero, add_zero, smul_eq_mul, pow_succ']
      exact mul_dvd_mul_left _ (ih _)
  ext m
  rw [map_zero]
  exact PowerSeries.X_pow_dvd_iff.1 (key (m + 1) f) m (Nat.lt_succ_self m)

/-- On the disc `O = k⟦z⟧`, `dz` generates `ω_O`, so `ω^×` is nonempty.
Catalogue: rt-con-canonical-principal-lh-bundle-omega-disc. -/
theorem dForm_X_span_eq_top (k : Type*) [CommRing k] :
    Submodule.span (PowerSeries k) {dForm k (PowerSeries k) PowerSeries.X} = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro φ
  rw [Submodule.mem_span_singleton]
  refine ⟨φ (PowerSeries.derivative k), LinearMap.ext fun D => ?_⟩
  have hD : D = D PowerSeries.X • PowerSeries.derivative k := by
    have := powerSeries_derivation_eq_zero k (D - D PowerSeries.X • PowerSeries.derivative k)
      (by simp)
    exact Derivation.ext fun f => by simpa [sub_eq_zero] using this f
  change φ (PowerSeries.derivative k) * D PowerSeries.X = φ D
  conv_rhs => rw [hD]
  rw [_root_.map_smul, smul_eq_mul, mul_comm]

/-- On the disc `ℚ⟦z⟧`, `dz` pairs with `d/dz` to `1`.
Catalogue: rt-def-space-connections-conn-d-lh-bundle-omega. -/
theorem dForm_X_derivative :
    dForm ℚ (PowerSeries ℚ) PowerSeries.X (PowerSeries.derivative ℚ) = 1 := by
  change PowerSeries.derivative ℚ PowerSeries.X = 1
  simp

/-- The forms `A_α = n ⊗ dlog α(∂)`. -/
def logForm (D : Derivation k O O) (α : CanonicalBundle.Generator k O) :
    Λ →+ CanonicalBundle k O :=
  (zmultiplesHom _ (Ring.inverse (α.1 D) • dForm k O (α.1 D))).comp n

/-- If `∂x = 1` for some derivation `∂`, then `α ↦ n ⊗ dlog α(∂)` is a connection on
`Ω` (the gauge law `A_{uα} = A_α + n ⊗ u⁻¹du`, with its sign).
Catalogue: rt-def-space-connections-conn-d-lh-bundle-omega. -/
theorem logForm_mem (D : Derivation k O O) (x : O) (hx : D x = 1) :
    logForm n D ∈ connectionSpace k O Λ n := by
  intro α β u h
  have unit : ∀ γ : CanonicalBundle.Generator k O, IsUnit (γ.1 D) := fun γ => by
    have hm : dForm k O x ∈ Submodule.span O {γ.1} := by rw [γ.2]; exact Submodule.mem_top
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hm
    refine IsUnit.of_mul_eq_one_right c ?_
    have := congrArg (fun f : CanonicalBundle k O => f D) hc
    simpa [dForm, hx] using this
  have hβ : β.1 D = u * α.1 D := by rw [h, LinearMap.smul_apply, smul_eq_mul]
  refine AddMonoidHom.ext fun l => ?_
  simp only [logForm, dlogCochar, AddMonoidHom.comp_apply, AddMonoidHom.add_apply,
    zmultiplesHom_apply, ← smul_add]
  congr 1
  rw [hβ, Ring.mul_inverse_rev, Ring.inverse_unit, dForm_mul, smul_add, smul_smul, smul_smul]
  congr 1
  · rw [mul_assoc, Units.inv_mul, mul_one]
  · rw [mul_right_comm, Ring.inverse_mul_cancel _ (unit α), one_mul]

/-- Degenerate: for `n = 0` (`Ω` trivial) the zero form is a connection.
Catalogue: rt-def-space-connections-conn-d-lh-bundle-omega. -/
theorem zero_mem_connectionSpace :
    (0 : CanonicalBundle.Generator k O → (Λ →+ CanonicalBundle k O)) ∈
      connectionSpace k O Λ 0 :=
  fun _ _ _ _ => by simp [dlogCochar]

/-- Characterisation: `Conn(Ω)` is a torsor over `^L𝔥 ⊗ ω_O`: the difference of two connections
is independent of the trivialisation.
Catalogue: rt-def-space-connections-conn-d-lh-bundle-omega. -/
theorem connectionSpace_sub {A A' : CanonicalBundle.Generator k O → (Λ →+ CanonicalBundle k O)}
    (hA : A ∈ connectionSpace k O Λ n) (hA' : A' ∈ connectionSpace k O Λ n)
    (α β : CanonicalBundle.Generator k O) (u : Oˣ) (h : β.1 = (u : O) • α.1) :
    A β - A' β = A α - A' α := by
  rw [hA α β u h, hA' α β u h]
  abel

/-- Non-instance: on the disc `ℚ⟦z⟧` with `Λ = ℤ`, `n = id`, the zero family is not a
connection: for `α = dz` and `u = 1 + z` the gauge law would force `u⁻¹ du = 0`, but
`⟨u⁻¹ du, d/dz⟩ = u⁻¹ ≠ 0`.
Catalogue: rt-def-space-connections-conn-d-lh-bundle-omega. -/
theorem zero_not_mem_connectionSpace_disc :
    (0 : CanonicalBundle.Generator ℚ (PowerSeries ℚ) → (ℤ →+ CanonicalBundle ℚ (PowerSeries ℚ)))
      ∉ connectionSpace ℚ (PowerSeries ℚ) ℤ (AddMonoidHom.id ℤ) := by
  intro h
  have hu : IsUnit (1 + PowerSeries.X : PowerSeries ℚ) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp
  let α : CanonicalBundle.Generator ℚ (PowerSeries ℚ) :=
    ⟨dForm ℚ _ PowerSeries.X, dForm_X_span_eq_top ℚ⟩
  let β : CanonicalBundle.Generator ℚ (PowerSeries ℚ) :=
    ⟨(hu.unit : PowerSeries ℚ) • α.1, by
      rw [Submodule.span_singleton_smul_eq hu.unit.isUnit]
      exact α.2⟩
  have h1 := congrArg (fun A : ℤ →+ CanonicalBundle ℚ (PowerSeries ℚ) =>
    A 1 (PowerSeries.derivative ℚ)) (h α β hu.unit rfl)
  simp [dlogCochar, dForm] at h1
  exact (hu.unit⁻¹).ne_zero h1.symm

/-- `Conn(Ω)_D` is nonempty on the disc `ℚ⟦z⟧` (take `∂ = d/dz`, `x = z`).
Catalogue: rt-def-space-connections-conn-d-lh-bundle-omega. -/
theorem connectionSpace_disc_nonempty (Λ : Type*) [AddCommGroup Λ] (n : Λ →+ ℤ) :
    (connectionSpace ℚ (PowerSeries ℚ) Λ n).Nonempty :=
  ⟨_, logForm_mem n (PowerSeries.derivative ℚ) PowerSeries.X (by simp)⟩

end Disc

end OperAlgebroidSanity
