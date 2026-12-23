import Canon.Lemmas.ComplementaryLemmas.SpecialLinearOper
import Canon.RepresentationTheory.GeometricLanglands.Oper.Singularity
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

noncomputable section OperSingularityTests

universe u v w

open Function CategoryTheory MonoidalCategory

namespace OperSingularity.Model

open Polynomial

/-- `ξ ↦ ξ(X)`, the coordinate `Θ_{𝔸¹} → 𝒪` dual to `dX`. -/
def dX : Derivation ℚ ℚ[X] ℚ[X] →ₗ[ℚ[X]] ℚ[X] where
  toFun ξ := ξ X
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The divisor `D = {0}` of `𝔸¹`, with equation `X`. -/
def pointD : nonZeroDivisors ℚ[X] := ⟨X, mem_nonZeroDivisors_of_ne_zero X_ne_zero⟩

/-- The coordinate `X`, `∂ = d/dX` on `𝔸¹`. -/
def lineCoord : AlgebraicGeometry.CurveCoordinate ℚ ℚ[X] where
  coord := X
  deriv := derivative'
  deriv_coord := by simp
  eq_smul_deriv ξ := derivation_ext (by simp)

end OperSingularity.Model

namespace OperSingularity.Model

open Polynomial

theorem bijective_dX : Bijective dX :=
  ⟨fun ξ η h => derivation_ext h, fun a => ⟨a • derivative', by simp [dX]⟩⟩

instance invertible_derivation : Module.Invertible ℚ[X] (Derivation ℚ ℚ[X] ℚ[X]) :=
  Module.Invertible.congr (LinearEquiv.ofBijective _ bijective_dX).symm

instance invertible_two : Invertible (2 : ℚ[X]) where
  invOf := C 2⁻¹
  invOf_mul_self := by
    rw [show (2 : ℚ[X]) = C 2 from (C_ofNat 2).symm, ← C_mul, inv_mul_cancel₀ two_ne_zero, C_1]
  mul_invOf_self := by
    rw [show (2 : ℚ[X]) = C 2 from (C_ofNat 2).symm, ← C_mul, mul_inv_cancel₀ two_ne_zero, C_1]

instance isPerfPair_mul : (LinearMap.mul ℤ ℤ).IsPerfPair :=
  .mk ⟨fun a b h => by simpa using LinearMap.congr_fun h 1,
      fun f => ⟨f 1, LinearMap.ext_ring (by simp)⟩⟩
    ⟨fun a b h => by simpa using LinearMap.congr_fun h 1,
      fun f => ⟨f 1, LinearMap.ext_ring (by simp)⟩⟩

end OperSingularity.Model

namespace OperSingularity.Model

open Polynomial

/-- The roots `±2` of `SL₂`. -/
def sl2Root : Fin 2 ↪ ℤ := ⟨![2, -2], by intro a b h; fin_cases a <;> fin_cases b <;> simp_all⟩

/-- The coroots `±1` of `SL₂`. -/
def sl2Coroot : Fin 2 ↪ ℤ := ⟨![1, -1], by intro a b h; fin_cases a <;> fin_cases b <;> simp_all⟩

@[simp] lemma sl2Root_apply (j : Fin 2) : sl2Root j = ![2, -2] j := rfl

@[simp] lemma sl2Coroot_apply (j : Fin 2) : sl2Coroot j = ![1, -1] j := rfl

/-- The root datum of `SL₂`. -/
def sl2 : RootDatum (Fin 2) ℤ ℤ where
  toLinearMap := LinearMap.mul ℤ ℤ
  root := sl2Root
  coroot := sl2Coroot
  root_coroot_two j := by fin_cases j <;> simp
  reflectionPerm _ := Equiv.swap 0 1
  reflectionPerm_root j l := by fin_cases j <;> fin_cases l <;> simp
  reflectionPerm_coroot j l := by fin_cases j <;> fin_cases l <;> simp

/-- The base `{α}` of `SL₂`. -/
def sl2Base : sl2.Base where
  support := {0}
  linearIndepOn_root := by simp [sl2]
  linearIndepOn_coroot := by simp [sl2]
  root_mem_or_neg_mem j := by
    fin_cases j
    · exact Or.inl (AddSubmonoid.subset_closure ⟨0, by simp, rfl⟩)
    · exact Or.inr (by
        show -sl2.root 1 ∈ _
        rw [show sl2.root 1 = -sl2.root 0 by simp [sl2], neg_neg]
        exact AddSubmonoid.subset_closure ⟨0, by simp, rfl⟩)
  coroot_mem_or_neg_mem j := by
    fin_cases j
    · exact Or.inl (AddSubmonoid.subset_closure ⟨0, by simp, rfl⟩)
    · exact Or.inr (by
        show -sl2.coroot 1 ∈ _
        rw [show sl2.coroot 1 = -sl2.coroot 0 by simp [sl2], neg_neg]
        exact AddSubmonoid.subset_closure ⟨0, by simp, rfl⟩)

/-- `Bool` as a square root of `Bool × Bool` in `(Type, ×)`. -/
def boolRoot : SquareRoot (C := Type) (Bool ⊗ Bool) := ⟨Bool, Iso.refl _⟩

/-- The canonical form `∂ + f + q e`. -/
def canonical {A : Type u} [CommRing A] (q : A) : AlgebraicGeometry.SlTwoOperForm A where
  form := !![0, q; 1, 0]
  trace_form := by simp [Matrix.trace_fin_two]
  isUnit_form := by simp

/-- The unit square root `λ : 𝟙 ⊗ 𝟙 ≅ 𝟙` of `ℚ` in `ModuleCat ℚ`. -/
abbrev unitRoot : SquareRoot (𝟙_ (ModuleCat.{0} ℚ)) := ⟨𝟙_ _, λ_ _⟩

/-- Inhabitant (a non-identity point of the fibre): the automorphism `-𝟙` of the unit square root
of `ℚ` in `ModuleCat ℚ`, `(-1) ⊗ (-1) = 1`. -/
def negOneIso : SquareRoot.Iso unitRoot unitRoot where
  hom := { hom := -𝟙 _, inv := -𝟙 _, hom_inv_id := by simp, inv_hom_id := by simp }
  comm := ModuleCat.MonoidalCategory.tensor_ext fun m n => by
    simp [ModuleCat.MonoidalCategory.tensorHom_tmul,
      ModuleCat.MonoidalCategory.leftUnitor_hom_apply]

end OperSingularity.Model

namespace OperSingularity.Model

lemma sl2Base_isPos_zero : sl2Base.IsPos 0 := by
  rw [RootPairing.Base.isPos_iff, sl2Base.height_one_of_mem_support (by simp [sl2Base])]
  norm_num

lemma sl2Base_not_isPos_one : ¬ sl2Base.IsPos 1 := by
  have h : sl2.root 1 = ∑ j ∈ sl2Base.support, (-1 : ℤ) • sl2.root j := by
    simp [sl2Base, sl2]
  rw [RootPairing.Base.isPos_iff, sl2Base.height_eq_sum h]
  simp [sl2Base]

theorem sl2Base_twoRhoCheck : sl2Base.twoRhoCheck = 1 := by
  rw [RootPairing.Base.twoRhoCheck, Finset.sum_filter, Fin.sum_univ_two,
    if_pos sl2Base_isPos_zero, if_neg sl2Base_not_isPos_one, add_zero]
  rfl

theorem sl2_rhoCheckAdjoint_root :
    sl2Base.rhoCheckAdjoint ⟨sl2.root 0, Submodule.subset_span ⟨0, rfl⟩⟩ = 1 := by
  have h0 : (0 : Fin 2) ∈ sl2Base.support := by simp [sl2Base]
  have : (⟨sl2.root 0, Submodule.subset_span ⟨0, rfl⟩⟩ : sl2.rootSpan ℤ) =
      sl2Base.toWeightBasisInt ⟨0, h0⟩ := Subtype.ext (by simp)
  rw [this, RootPairing.Base.rhoCheckAdjoint, Module.Basis.sumCoords_self_apply]

theorem sl2_toAdjoint_twoRhoCheck :
    sl2.toAdjointCocharacter sl2Base.twoRhoCheck = 2 • sl2Base.rhoCheckAdjoint := by
  refine sl2Base.toWeightBasisInt.ext fun j => ?_
  obtain ⟨j, hj⟩ := j
  obtain rfl : j = 0 := by simpa [sl2Base] using hj
  rw [LinearMap.smul_apply, RootPairing.Base.rhoCheckAdjoint, Module.Basis.sumCoords_self_apply,
    sl2Base_twoRhoCheck]
  change sl2.toLinearMap ((sl2Base.toWeightBasisInt ⟨0, hj⟩ : sl2.rootSpan ℤ) : ℤ) 1 = 2 • 1
  rw [RootPairing.Base.coe_toWeightBasisInt_apply]
  simp [sl2]

theorem sl2_two_mul_rhoCheckAdjoint (μ : sl2.rootSpan ℤ) :
    2 * sl2Base.rhoCheckAdjoint μ = μ := by
  have h := LinearMap.congr_fun sl2_toAdjoint_twoRhoCheck μ
  rw [sl2Base_twoRhoCheck, LinearMap.smul_apply] at h
  have h1 : sl2.toAdjointCocharacter 1 μ = μ := by
    simp [RootPairing.toAdjointCocharacter, sl2]
    exact one_mul (μ : ℤ)
  rw [h1] at h
  rw [h]
  simp

end OperSingularity.Model

section Generic

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
  [Module.Invertible A (Derivation k A A)]
  {E : Type*} [AddCommGroup E] [Module A E] {π : E →ₗ[A] Derivation k A A}

/-- Test (`D = ∅`): the connections with `(≤∅)`-singularities are the connections,
`ConnD(F_G) = Conn(F_G)`. -/
theorem SingularConnection.exists_one_iff (s : Derivation k A A →ₗ[A] E) :
    (∃ c : SingularConnection π 1, c.toLinearMap = s) ↔
      ∃ c : HConnection π (1 : k), c.toLinearMap = s := by
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨⟨c.toLinearMap, by simpa using c.anchor_comp⟩, rfl⟩
  · rintro ⟨c, rfl⟩
    exact ⟨⟨c.toLinearMap, by simpa using c.anchor_comp⟩, rfl⟩

/-- Characterisation (the pole is recorded): for the trivial group (`E = Θ_X`, `π = id`), the only
connection with `(≤D)`-singularities is `∂` itself, read `ξ ↦ ∂_{f ξ} = f ξ`. Fails if the anchor
condition forgets `D` (`π ∘ ∇ = id`). -/
theorem SingularConnection.toLinearMap_eq_of_id (D : nonZeroDivisors A)
    (c : SingularConnection (LinearMap.id : Derivation k A A →ₗ[A] Derivation k A A) D) :
    c.toLinearMap = (D : A) • LinearMap.id := by
  rw [← LinearMap.id_comp c.toLinearMap]
  exact c.anchor_comp

end Generic

section GenericOper

variable {k A P H : Type*} [Field k] [CharZero k] [CommRing A] [Algebra k A] [CommRing P]
  [Algebra k P] [Algebra A P] [IsScalarTower k A P] [CommRing H] [HopfAlgebra k H]
  {F : AlgebraicGeometry.AffineTorsor k A P H} [Module.Invertible A (Derivation k A A)]
  {I : Ideal H} {ι : Type*}

/-- Test (`D = ∅`): a `(≤∅)`-singular oper is exactly an oper, with the same connection and
`B`-reduction. -/
theorem SingularOper.exists_one_iff (s : Derivation k A A →ₗ[A] ComplementaryLemmas.atiyahModule F)
    (S : OperStructure F I ι) :
    (∃ O : SingularOper F I ι 1, O.toLinearMap = s ∧ O.bBundle = S) ↔
      ∃ O : Oper F I ι, O.toLinearMap = s ∧ O.bBundle = S := by
  constructor
  · rintro ⟨O, h1, h2⟩
    exact ⟨⟨⟨O.toLinearMap, by simpa using O.anchor_comp⟩, O.bBundle, O.mem_minusOne,
      O.bijective_component⟩, h1, h2⟩
  · rintro ⟨O, h1, h2⟩
    exact ⟨⟨⟨O.toLinearMap, by simpa using O.anchor_comp⟩, O.bBundle, O.mem_minusOne,
      O.bijective_component⟩, h1, h2⟩

end GenericOper

section Split

open ComplementaryLemmas ComplementaryLemmas.TrivialTorsor HopfAlgebra MainEquivalence TensorProduct

/-- The connection `d + f⁻¹ s` on the trivial torsor of a group, `D` the divisor `f = 0`. -/
def SingularConnection.ofForm {k A H : Type*} [CommRing k] [CommRing A] [Algebra k A] [CommRing H]
    [HopfAlgebra k H] [Module.FaithfullyFlat k H] [Module.Invertible A (Derivation k A A)]
    (D : nonZeroDivisors A) (s : Derivation k A A →ₗ[A] A ⊗[k] PointDerivation k H) :
    SingularConnection (k := k) (E := atiyahModule (torsor k A H)) (atiyahModuleAnchor _) D where
  toLinearMap := (field ∘ₗ s.prod ((D : A) • LinearMap.id)).codRestrict _
    fun _ => field_mem_atiyahModule _
  anchor_comp := LinearMap.ext fun ξ => Derivation.ext fun a => by
    have := (torsor k A H).faithfullyFlat
    refine FaithfulSMul.algebraMap_injective A (A ⊗[k] H) ?_
    exact (algebraMap_atiyahAnchor _ _ a).trans (field_algebraMap _ _ a)

/-- On the trivial torsor of a split reductive group the connection `d + f⁻¹ s` is an oper with
`(≤D)`-singularities for the trivial reduction, `D` the divisor `f = 0`, exactly when `s` has values
in the sum of `𝔟` and the lines of the negatives of the simple roots, and its components `ψ_α` at
these lines vanish nowhere.
Catalogue: rt-def-oper-singularities. -/
theorem SingularOper.exists_iff_split {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] [Module.FaithfullyFlat k H]
    [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
    [Module.Finite ℤ X] {ι : Type v} [Finite ι] {Y : Type u} [AddCommGroup Y]
    {φ : H →ₐc[k] AddMonoidAlgebra k X} {R : RootDatum ι X Y} (F : RootDecomposition φ R)
    (b : R.Base) {A : Type w} [CommRing A] [Algebra k A] [Module.Invertible A (Derivation k A A)]
    (h : IsReductive k H) {κ : Type*} (e : κ ≃ b.support) (D : nonZeroDivisors A)
    (s : Derivation k A A →ₗ[A] A ⊗[k] PointDerivation k H) :
    (∃ O : SingularOper (torsor k A H) (F.borelIdeal b) κ D,
      O.toSingularConnection = .ofForm D s ∧ O.bBundle = SplitOper.operStructure F b A h e) ↔
    (∀ ξ, s ξ ∈ (RootFiltration.lower F b).baseChange A) ∧
      ∀ i, Bijective fun ξ => SplitOper.coefficient F A (e i) (s ξ) := by
  constructor
  · rintro ⟨⟨c, B, h₁, h₂⟩, rfl, rfl⟩
    exact ⟨fun ξ => (SplitOper.field_mem_minusOneModule F b).1 (h₁ ξ), fun i =>
      (SplitOper.bijective_component_iff F b h e i h₁).1 (h₂ i)⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨⟨.ofForm D s, SplitOper.operStructure F b A h e,
      fun ξ => (SplitOper.field_mem_minusOneModule F b).2 (h₁ ξ),
      fun i => (SplitOper.bijective_component_iff F b h e i _).2 (h₂ i)⟩, rfl, rfl⟩

/-- On the trivial `SL_{m+1}`-torsor over a curve with a coordinate `t`, the connection
`d + f⁻¹ M dt` is an oper with `(≤D)`-singularities for the upper triangular matrices exactly when
`M` has nothing below the first subdiagonal and units `ψ_i` on it.
Catalogue: rt-def-oper-singularities. -/
theorem SingularOper.exists_iff_specialLinear {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {m : ℕ} {A : Type w} [CommRing A] [Algebra k A] [Module.Invertible A (Derivation k A A)]
    [Module.FaithfullyFlat k (SpecialLinearFunctions k (m + 1))] (D : nonZeroDivisors A)
    {d : Derivation k A A} (hd : Bijective fun a : A => a • d)
    (x : A ⊗[k] PointDerivation k (SpecialLinearFunctions k (m + 1))) :
    (∃ O : SingularOper (torsor k A (SpecialLinearFunctions k (m + 1)))
        ((specialLinearRootDecomposition k m).borelIdeal (specialLinearBase m)) (Fin m) D,
      O.toSingularConnection = .ofForm D (formOf hd x) ∧
        O.bBundle = SpecialLinearOper.operStructure k m A) ↔
    (∀ i j : Fin (m + 1), (j : ℕ) + 1 < i → SpecialLinearOper.matrixOf k m A x i j = 0) ∧
      ∀ i : Fin m, IsUnit (SpecialLinearOper.matrixOf k m A x i.succ i.castSucc) := by
  have := isDomain_specialLinearFunctions k m
  rw [← SpecialLinearOper.exists_hOper_iff_isUnit (1 : k) hd x]
  exact (SingularOper.exists_iff_split _ _ _ _ D _).trans
    (SplitOper.exists_hOper_iff _ _ _ _ 1 _).symm

end Split

namespace OperSingularity.Model

open Polynomial

/-- Inhabitant: the connection `∂ + X⁻¹ f` with a simple pole at `0` on the trivial `PGL₂`-torsor
over `𝔸¹` (Atiyah algebroid `Θ ⊕ (𝔰𝔩₂ ⊗ 𝒪)`, `𝔰𝔩₂` in the basis `(e, h, f)`), a section of `ConnD`:
`ξ ↦ ∇_{X ξ} = (X ξ, f ξ(X))`. -/
def simplePoleConnection :
    SingularConnection (LinearMap.fst ℚ[X] (Derivation ℚ ℚ[X] ℚ[X]) (ℚ[X] × ℚ[X] × ℚ[X]))
      pointD where
  toLinearMap := LinearMap.prod ((X : ℚ[X]) • LinearMap.id)
    (LinearMap.prod 0 (LinearMap.prod 0 dX))
  anchor_comp := LinearMap.ext fun ξ => by simp [pointD]

end OperSingularity.Model

namespace AlgebraicGeometry.SlTwoOperForm

open PowerSeries

/-- The fibre of the universal oper at the point `q = Σ qₙ tⁿ` of `Op_𝔤(O)` (`qₙ ↦ q n`)
is `∂ + f + q e`. Fails if the coordinates `qₙ` are shifted or sit off the `e`-entry. -/
theorem universal_map_eval (q : ℕ → ℚ) :
    ((universal ℚ).map (PowerSeries.map (MvPolynomial.eval q))).form =
      !![0, PowerSeries.mk q; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [universal, SlTwoOperForm.map]

/-- Agreement (`y_α = f`): the universal `G`-oper with `y = 1` is the universal `𝔤`-oper. -/
theorem universalLift_one (k : Type u) [CommRing k] : universalLift k 1 = universal k := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [universal, universalLift]

/-- The projective connection `-det M` of the universal `G`-oper is `Σ qₙ tⁿ` whatever
`y_α` (the projection to `Op_𝔤(O)` forgets the choice). Fails if `V_can` is normalised by `y`
rather than `y⁻¹`. -/
theorem neg_det_universalLift (k : Type u) [CommRing k] (y : kˣ) :
    -(universalLift k y).form.det = PowerSeries.mk MvPolynomial.X := by
  have h : algebraMap k (MvPolynomial ℕ k)⟦X⟧ ↑y⁻¹ * algebraMap k _ ↑y = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  simp only [universalLift, Matrix.det_fin_two_of]
  linear_combination (PowerSeries.mk MvPolynomial.X) * h

/-- Test (FG (1.2), unipotent gauge): `g = (1, X; 0, 1)` takes `∂ + f` on `𝔸¹` to
`∂ + (X, -X² - 1; 1, -X)`: `g f g⁻¹ = (X, -X²; 1, -X)` and `(∂g) g⁻¹ = e` (traceless). Fails with
the Maurer–Cartan term added instead of subtracted. -/
theorem gaugeAct_unipotent :
    ((OperSingularity.Model.canonical 0).gaugeAct OperSingularity.Model.lineCoord 1
      Polynomial.X).form = !![Polynomial.X, -Polynomial.X ^ 2 - 1; 1, -Polynomial.X] := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [gaugeAct, OperSingularity.Model.canonical, OperSingularity.Model.lineCoord]
  ring

/-- Characterisation (FG (1.2), constant torus gauge in `B_ad`): for `a` with `∂ a = 0`,
`g = (a, 0; 0, 1)` acts by `Ad_g`: `∂ + f + q e ↦ ∂ + a⁻¹ f + a q e`. Fails if `g` acts by
`g M g` or `g⁻¹ M g`, or by the `B(SL₂)`-representative `(a, 0; 0, a⁻¹)` (`a⁻² f`). -/
theorem gaugeAct_torus {k A : Type u} [CommRing k] [CommRing A] [Algebra k A] [Invertible (2 : A)]
    (c : CurveCoordinate k A) (a : Aˣ) (ha : c.deriv a = 0) (q : A) :
    ((OperSingularity.Model.canonical q).gaugeAct c a 0).form = !![0, ↑a * q; ↑a⁻¹, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gaugeAct, OperSingularity.Model.canonical, ha]

/-- Test (FG (1.2), a non-square torus element of `B_ad`): over `ℚ[X]`, `g = diag(1/2, 1)` takes
`∂ + f` to `∂ + 2f`. Fails for the `B(SL₂)`-action, whose torus rescales `f` by squares `a⁻²` only
(`2` is not a square in `ℚ`). -/
theorem gaugeAct_torus_half :
    ((OperSingularity.Model.canonical 0).gaugeAct OperSingularity.Model.lineCoord
      (unitOfInvertible (2 : Polynomial ℚ))⁻¹ 0).form = !![0, 0; 2, 0] := by
  have ha : OperSingularity.Model.lineCoord.deriv
      (((unitOfInvertible (2 : Polynomial ℚ))⁻¹ : (Polynomial ℚ)ˣ) : Polynomial ℚ) = 0 := by
    show Polynomial.derivative (Polynomial.C 2⁻¹) = 0
    exact Polynomial.derivative_C
  rw [gaugeAct_torus _ _ ha, inv_inv, val_unitOfInvertible, mul_zero]

/-- Characterisation (FG (1.2) is the `B_ad`-action of `Op_𝔰𝔩₂`): `gaugeAct c a b` is the
`AdGauge` isomorphism `F → F.gaugeAct c a b` with representative `g = (a, b; 0, 1)` and scalar
`-½ (∂a) a⁻¹`. Fails if the scalar part of `(∂g) g⁻¹` is kept or removed with the wrong factor, or
for the representative `(a, b; 0, a⁻¹)`. -/
theorem gaugeAct_adGauge {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
    [Invertible (2 : A)] (F : SlTwoOperForm A) (c : CurveCoordinate k A) (a : Aˣ) (b : A) :
    ∃ g : AdGauge c F (F.gaugeAct c a b),
      g.mat = !![(a : A), b; 0, 1] ∧ g.scal = -(⅟2 * (c.deriv a * ↑a⁻¹)) := by
  have hg : !![↑a⁻¹, -(↑a⁻¹ * b); 0, 1] * !![(a : A), b; 0, 1] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hgg (Y : Matrix (Fin 2) (Fin 2) A) :
      Y * !![↑a⁻¹, -(↑a⁻¹ * b); 0, 1] * !![(a : A), b; 0, 1] = Y := by
    rw [Matrix.mul_assoc, hg, Matrix.mul_one]
  have hD : (!![(a : A), b; 0, 1]).map c.deriv = !![c.deriv a, c.deriv b; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  refine ⟨⟨!![(a : A), b; 0, 1], rfl, ?_, -(⅟2 * (c.deriv a * ↑a⁻¹)), ?_⟩, rfl, rfl⟩
  · rw [Matrix.det_fin_two_of, mul_one, mul_zero, sub_zero]
    exact a.isUnit
  · show (!![(a : A), b; 0, 1] * F.form * !![↑a⁻¹, -(↑a⁻¹ * b); 0, 1] -
      (!![c.deriv a, c.deriv b; 0, 0] * !![↑a⁻¹, -(↑a⁻¹ * b); 0, 1] -
        (⅟2 * (c.deriv a * ↑a⁻¹)) • 1)) * !![(a : A), b; 0, 1] = _
    rw [hD, Matrix.sub_mul, Matrix.sub_mul, hgg, hgg, Matrix.smul_mul, Matrix.one_mul, neg_smul,
      sub_neg_eq_add]
    abel

end AlgebraicGeometry.SlTwoOperForm

/-- Agreement (`F⁰ = F|_{t=0}`, BD 3.5.4 via `closedPointRestriction`): for the trivial bundle,
with ring `R⟦t⟧` over `Op_𝔤(O) × D̂`, the restriction to `t = 0` is `R`, `[φ] ↦ φ(0)`. -/
theorem AlgebraicGeometry.closedPointRestriction_powerSeries (R : Type*) [CommRing R] :
    ∃ e : closedPointRestriction R (PowerSeries R) ≃+* R,
      ∀ φ : PowerSeries R, e (Ideal.Quotient.mk _ φ) = PowerSeries.constantCoeff φ := by
  have hker : RingHom.ker (PowerSeries.constantCoeff (R := R)) =
      Ideal.span {algebraMap (PowerSeries R) (PowerSeries R) PowerSeries.X} := by
    ext φ
    rw [RingHom.mem_ker, Algebra.algebraMap_self, RingHom.id_apply, Ideal.mem_span_singleton,
      PowerSeries.X_dvd_iff]
  exact ⟨(Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective
    (f := PowerSeries.constantCoeff (R := R)) fun r => ⟨PowerSeries.C (R := R) r, by simp⟩),
    fun φ => rfl⟩

namespace CategoryTheory.CharacterLineBundles

open OperSingularity.Model

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]

/-- Test (`G = PGL₂`): the line bundle of `ω^ρ̌` at the simple root is `ω` (`⟨α, ρ̌⟩ = 1`).
Fails for `-ρ̌` or `2ρ̌`. -/
theorem omegaRhoCheck_root (Ω : CharacterLineBundles ℤ C) :
    (omegaRhoCheck sl2Base Ω).toFunctor.obj ⟨⟨sl2.root 0, Submodule.subset_span ⟨0, rfl⟩⟩⟩ =
      Ω.toFunctor.obj ⟨1⟩ := by
  show Ω.toFunctor.obj ⟨sl2Base.rhoCheckAdjoint ⟨sl2.root 0, _⟩⟩ = _
  rw [sl2_rhoCheckAdjoint_root]

/-- Test (`G = SL₂`): `λ#(L)` at the fundamental weight is `L` (`⟨ϖ, 2ρ̌⟩ = 1`): the lift
is `L^{2ρ̌}`, not `L^{ρ̌}` or `L^{-2ρ̌}`. -/
theorem sqrtLift_one (L : CharacterLineBundles ℤ C) :
    (sqrtLift sl2Base L).toFunctor.obj ⟨1⟩ = L.toFunctor.obj ⟨1⟩ := by
  show L.toFunctor.obj ⟨sl2.toLinearMap 1 sl2Base.twoRhoCheck⟩ = _
  rw [sl2Base_twoRhoCheck]
  simp [sl2]

/-- Characterisation (BD 3.4.1, `G = SL₂`): `λ#(L)` lifts `ω^ρ̌` for `ω = L²`: its push-forward to
`H_ad` (restriction to the root lattice) is `ρ̌_*` of the system `n ↦ L^{2n}`. Fails under a sign
or normalisation change of `λ` or of `λ#`. -/
theorem sqrtLift_map_rootSpan (L : CharacterLineBundles ℤ C) (μ : sl2.rootSpan ℤ) :
    ((sqrtLift sl2Base L).map (sl2.rootSpan ℤ).subtype.toAddMonoidHom).toFunctor.obj ⟨μ⟩ =
      (omegaRhoCheck sl2Base (L.ofCocharacter (2 • AddMonoidHom.id ℤ))).toFunctor.obj ⟨μ⟩ := by
  show L.toFunctor.obj ⟨sl2.toLinearMap (μ : ℤ) sl2Base.twoRhoCheck⟩ =
    L.toFunctor.obj ⟨(2 • AddMonoidHom.id ℤ) (sl2Base.rhoCheckAdjoint μ)⟩
  rw [sl2Base_twoRhoCheck]
  congr 2
  have h := sl2_two_mul_rhoCheckAdjoint μ
  simp only [sl2, LinearMap.mul_apply', mul_one, AddMonoidHom.coe_smul, Pi.smul_apply,
    AddMonoidHom.id_apply, nsmul_eq_mul, Nat.cast_ofNat]
  exact h.symm

end CategoryTheory.CharacterLineBundles

namespace RootPairing.Base

open OperSingularity.Model PowerSeries

/-- The Euler field `t d/dt` (`f = 1`) maps to `ρ̌`, which is `1` on the simple root of
`SL₂`. Fails if `f(0)` is replaced by another coefficient or `ρ̌` by `2ρ̌`. -/
theorem derZeroToCartan_one_root :
    sl2Base.derZeroToCartan ℚ 1 ⟨sl2.root 0, Submodule.subset_span ⟨0, rfl⟩⟩ = 1 := by
  simp [derZeroToCartan, sl2_rhoCheckAdjoint_root]

/-- Characterisation: the fields `t² f d/dt`, vanishing to second order, act by the obvious
action only (`↦ 0`). Fails if `f(0)` is replaced by `f'(0)`. -/
theorem derZeroToCartan_X_mul {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootDatum ι M N} (b : P.Base) (k : Type*) [CommRing k] (f : k⟦X⟧) :
    b.derZeroToCartan k (X * f) = 0 := by
  simp [derZeroToCartan]

/-- Agreement (`SL₂`, with `LinearMap.smulRight`): `ρ̌ = α^∨ / 2` on the root lattice, so
`f(t) t d/dt ↦ f(0) μ / 2`, an additive map `ℤΦ →+ ℚ`. Fails if `f(0)` is replaced by another
coefficient. -/
theorem derZeroToCartan_sl2 : sl2Base.derZeroToCartan ℚ =
    LinearMap.smulRight (coeff (R := ℚ) 0)
      ((2⁻¹ : ℚ) • (Int.castAddHom ℚ).comp (sl2.rootSpan ℤ).subtype.toAddMonoidHom) := by
  unfold derZeroToCartan
  congr 1
  ext μ
  simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, Int.coe_castAddHom,
    AddMonoidHom.smul_apply, Submodule.coe_subtype, smul_eq_mul]
  rw [← sl2_two_mul_rhoCheckAdjoint μ]
  push_cast
  ring

end RootPairing.Base

namespace CategoryTheory.MonoidalCategory.SquareRoot

open OperSingularity.Model

/-- Non-instance: the swap `Bool.not` is an automorphism of the root `Bool` but not of the square
root (`(¬ ⊗ ¬) ≠ id` on `Bool × Bool`): every automorphism of `boolRoot` is the identity. Fails if
the compatibility `(φ ⊗ φ) ≫ ι' = ι` is dropped. -/
theorem Iso.hom_eq_refl_of_bool (e : SquareRoot.Iso boolRoot boolRoot) :
    e.hom = CategoryTheory.Iso.refl _ := by
  ext b
  have h := ConcreteCategory.congr_hom e.comm ((b, b) : Bool × Bool)
  exact congrArg _root_.Prod.fst h

/-- Test (the covering is 2-sheeted, `μ₂`): `-𝟙` is an automorphism of the unit square root of
`ℚ` in `ModuleCat ℚ` distinct from the identity. Fails for a compatibility making the covering
1-sheeted (`ψ ≫ ι' = ι` in place of `(ψ ⊗ ψ) ≫ ι' = ι`, under which `-𝟙` is not an automorphism). -/
theorem negOneIso_ne_refl : negOneIso.hom.hom ≠ 𝟙 _ := by
  intro h
  have := congrArg (fun f => f.hom (1 : ℚ)) h
  simp [negOneIso] at this
  have h2 : (-1 : ℚ) = 1 := this
  norm_num at h2

/-- Characterisation (the fibre is at most `μ₂`): every automorphism of the unit square root of `ℚ`
in `ModuleCat ℚ` is `±1`. Fails if the compatibility `(ψ ⊗ ψ) ≫ ι' = ι` is dropped (every
`x ∈ ℚˣ` would count). -/
theorem Iso.hom_hom_eq_one_or_neg_one (T : SquareRoot.Iso unitRoot unitRoot) :
    T.hom.hom = 𝟙 _ ∨ T.hom.hom = -𝟙 _ := by
  have h := congrArg (fun f => f.hom ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ))) T.comm
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    ModuleCat.MonoidalCategory.leftUnitor_hom_apply] at h
  have h' : (T.hom.hom.hom (1 : ℚ) : ℚ) * T.hom.hom.hom (1 : ℚ) = 1 * 1 := h
  rw [one_mul] at h'
  have key : ∀ x : ℚ, x * x = 1 → x = 1 ∨ x = -1 := fun x hx => mul_self_eq_one_iff.mp hx
  rcases key _ h' with h1 | h1
  · left
    exact ModuleCat.hom_ext (LinearMap.ext_ring (by simpa using h1))
  · right
    exact ModuleCat.hom_ext (LinearMap.ext_ring (by simpa using h1))

end CategoryTheory.MonoidalCategory.SquareRoot

end OperSingularityTests
