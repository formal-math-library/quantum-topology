import Canon.RepresentationTheory.GeometricLanglands.CriticalLevel.Character
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

noncomputable section

open CategoryTheory WeylAlgebra
open scoped TensorProduct

namespace CharacterSanity

/-- The representation of `D(ι)` on `M` given by operators `x`, `d` satisfying the Weyl
relations. -/
def weylRep {ι M : Type} [AddCommGroup M] [Module ℚ M] (x d : ι → Module.End ℚ M)
    (hxx : ∀ i j, x i * x j = x j * x i) (hdd : ∀ i j, d i * d j = d j * d i)
    (hdx : ∀ i j, i ≠ j → d i * x j = x j * d i) (hself : ∀ i, d i * x i = x i * d i + 1) :
    WeylAlgebra ℚ ι →ₐ[ℚ] Module.End ℚ M :=
  RingQuot.liftAlgHom ℚ ⟨FreeAlgebra.lift ℚ (Sum.elim x d), by
    rintro _ _ (⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j, h⟩ | ⟨i⟩) <;>
      simp only [map_mul, map_add, map_one, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr]
    exacts [hxx i j, hdd i j, hdx i j h, hself i]⟩

/-- `O · e^x` on `𝔸¹`: `x` acts by multiplication, `∂` by `d/dx + 1`. -/
def expRep : WeylAlgebra ℚ Unit →ₐ[ℚ] Module.End ℚ (Polynomial ℚ) :=
  weylRep (fun _ ↦ LinearMap.mulLeft ℚ Polynomial.X) (fun _ ↦ Polynomial.derivative + 1)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun i j h ↦ (h (Subsingleton.elim i j)).elim) fun _ ↦
      LinearMap.ext fun f ↦ by
        simp only [Module.End.mul_apply, LinearMap.add_apply, Module.End.one_apply,
          LinearMap.mulLeft_apply, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul]
        ring

/-- `δ_0` on the `κ = Unit` factor of `𝔸^{Empty ⊕ Unit}`: `x ↦ -d/dξ`, `∂ ↦ ξ` on `ℚ[ξ]`. -/
def deltaRep : WeylAlgebra ℚ (Empty ⊕ Unit) →ₐ[ℚ] Module.End ℚ (Polynomial ℚ) :=
  weylRep (Sum.elim Empty.elim fun _ ↦ -Polynomial.derivative)
    (Sum.elim Empty.elim fun _ ↦ LinearMap.mulLeft ℚ Polynomial.X)
    (by rintro (i | i) (j | j) <;> first | exact i.elim | exact j.elim | rfl)
    (by rintro (i | i) (j | j) <;> first | exact i.elim | exact j.elim | rfl)
    (by rintro (i | i) (j | j) h <;> first | exact i.elim | exact j.elim | exact (h rfl).elim)
    (by
      rintro (i | i)
      · exact i.elim
      · refine LinearMap.ext fun f ↦ ?_
        simp only [Sum.elim_inr, Module.End.mul_apply, LinearMap.add_apply, Module.End.one_apply,
          LinearMap.neg_apply, LinearMap.mulLeft_apply, Polynomial.derivative_mul,
          Polynomial.derivative_X, one_mul]
        ring)

/-- The class of `1` in `D(ι)/D(ι)·S` is nonzero when a representation has a nonzero vector
killed by `S`. -/
theorem mk_one_ne_zero {ι M : Type} [AddCommGroup M] [Module ℚ M]
    (ρ : WeylAlgebra ℚ ι →ₐ[ℚ] Module.End ℚ M) (m : M) (hm : m ≠ 0) (S : Set (WeylAlgebra ℚ ι))
    (hS : ∀ s ∈ S, ρ s m = 0) :
    (Submodule.Quotient.mk 1 : WeylAlgebra ℚ ι ⧸ Submodule.span (WeylAlgebra ℚ ι) S) ≠ 0 := by
  let A : Submodule (WeylAlgebra ℚ ι) (WeylAlgebra ℚ ι) :=
    { carrier := {w | ρ w m = 0}
      add_mem' := fun {a b} (ha : ρ a m = 0) (hb : ρ b m = 0) ↦ by
        change ρ (a + b) m = 0; rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
      zero_mem' := by change ρ 0 m = 0; rw [map_zero, LinearMap.zero_apply]
      smul_mem' := fun c w (hw : ρ w m = 0) ↦ by
        change ρ (c * w) m = 0; rw [map_mul, Module.End.mul_apply, hw, map_zero] }
  rw [Ne, Submodule.Quotient.mk_eq_zero]
  intro h
  have h1 : (1 : WeylAlgebra ℚ ι) ∈ A := (Submodule.span_le (p := A)).2 (fun s hs ↦ hS s hs) h
  change ρ 1 m = 0 at h1
  rw [map_one, Module.End.one_apply] at h1
  exact hm h1

/-- `∂ᵢ e^ψ = cᵢ e^ψ`: the generator is the function `e^{Σ cᵢ xᵢ}`.
Catalogue: rt-con-character-sheaf-e-n. -/
theorem D_smul_exponentialGenerator {R ι : Type} [CommRing R] (c : ι → R) (i : ι) :
    (D i : WeylAlgebra R ι) • exponentialGenerator c = c i • exponentialGenerator c := by
  rw [← sub_eq_zero]
  have h : (D i - algebraMap R (WeylAlgebra R ι) (c i)) • exponentialGenerator c = 0 := by
    rw [exponentialGenerator, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
      Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span ⟨i, rfl⟩
  rwa [sub_smul, algebraMap_smul] at h

/-- `e^x` on `𝔸¹` is not `O`: `∂` does not kill its generator.
Catalogue: rt-con-character-sheaf-e-n. -/
theorem D_smul_exponentialGenerator_ne_zero :
    (D () : WeylAlgebra ℚ Unit) • exponentialGenerator (R := ℚ) (ι := Unit) (fun _ ↦ 1) ≠ 0 := by
  rw [D_smul_exponentialGenerator]
  refine fun h ↦ mk_one_ne_zero expRep 1 one_ne_zero _ ?_ ((one_smul ℚ _).symm.trans h)
  rintro _ ⟨i, rfl⟩
  simp [expRep, weylRep, WeylAlgebra.D, RingQuot.liftAlgHom_mkAlgHom_apply]

/-- `δ^ψ` is supported on `I°n = {x_κ = 0}`: `x_j δ^ψ = 0`.
Catalogue: rt-con-character-d-module-i-n-g. -/
theorem X_inr_smul_characterDeltaGenerator {R ι κ : Type} [CommRing R] (c : ι → R) (j : κ) :
    (X (.inr j) : WeylAlgebra R (ι ⊕ κ)) • characterDeltaGenerator (κ := κ) c = 0 := by
  rw [characterDeltaGenerator, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
    Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)

/-- Along `I°n`, `δ^ψ` is `e^ψ`: `∂ᵢ δ^ψ = cᵢ δ^ψ` for `i ∈ ι`.
Catalogue: rt-con-character-d-module-i-n-g. -/
theorem D_inl_smul_characterDeltaGenerator {R ι κ : Type} [CommRing R] (c : ι → R) (i : ι) :
    (D (.inl i) : WeylAlgebra R (ι ⊕ κ)) • characterDeltaGenerator (κ := κ) c =
      c i • characterDeltaGenerator (κ := κ) c := by
  rw [← sub_eq_zero]
  have h : (D (.inl i) - algebraMap R (WeylAlgebra R (ι ⊕ κ)) (c i)) •
      characterDeltaGenerator (κ := κ) c = 0 := by
    rw [characterDeltaGenerator, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
      Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span (Or.inl ⟨i, rfl⟩)
  rwa [sub_smul, algebraMap_smul] at h

/-- The direct image of the point `I°n = {0} ⊆ 𝔸¹` is nonzero (`δ_0 ≠ 0`).
Catalogue: rt-con-character-d-module-i-n-g. -/
theorem characterDeltaGenerator_point_ne_zero :
    characterDeltaGenerator (R := ℚ) (ι := Empty) (κ := Unit) Empty.elim ≠ 0 := by
  refine mk_one_ne_zero deltaRep 1 one_ne_zero _ ?_
  rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
  · exact i.elim
  · simp [deltaRep, weylRep, WeylAlgebra.X, RingQuot.liftAlgHom_mkAlgHom_apply]

/-- `u = [[1, 1], [0, 1]]`, generating `N(O)` in the test. -/
def unipotentGen : (Matrix (Fin 2) (Fin 2) ℚ)ˣ :=
  ⟨!![1, 1; 0, 1], !![1, -1; 0, 1], by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num,
    by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num⟩

/-- `ρ̌(t) = diag(2, 1)` (`t = 2`). -/
def rhoCheckTwo : (Matrix (Fin 2) (Fin 2) ℚ)ˣ :=
  ⟨!![2, 0; 0, 1], !![1 / 2, 0; 0, 1], by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num,
    by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num⟩

/-- `I°0⁺ = N(O)`.
Catalogue: rt-def-triangular-decomposition-data-i-n-i-n-i-n. -/
theorem adolescentPositive_zero {G : Type} [Group G] (N : Subgroup G) (ρt : G) :
    N.adolescentPositive ρt 0 = N := by
  ext x
  simp [Subgroup.adolescentPositive, Subgroup.mem_map]

/-- `Ad_{-ρ̌(t)}` divides the upper entry by `t`: `[[1, 1/2], [0, 1]] ∈ I°1⁺`.
Catalogue: rt-def-triangular-decomposition-data-i-n-i-n-i-n. -/
theorem adolescentPositive_one_mem :
    ∃ x ∈ (Subgroup.zpowers unipotentGen).adolescentPositive rhoCheckTwo 1,
      (x : Matrix (Fin 2) (Fin 2) ℚ) = !![1, 1 / 2; 0, 1] := by
  refine ⟨_, ⟨unipotentGen, Subgroup.mem_zpowers _, rfl⟩, ?_⟩
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, pow_one, inv_inv, Units.val_mul]
  simp [rhoCheckTwo, unipotentGen]

/-- `δ^-` carries no character: `∂ᵢ δ^- = 0` along `I°n⁻`.
Catalogue: rt-def-triangular-decomposition-data-i-n-i-n-i-n. -/
theorem D_inl_smul_negativeDelta {R ι κ : Type} [CommRing R] (i : ι) :
    (D (.inl i) : WeylAlgebra R (ι ⊕ κ)) •
      (characterDeltaGenerator (κ := κ) (0 : ι → R) : NegativeDeltaModule R ι κ) = 0 := by
  have h := D_inl_smul_characterDeltaGenerator (κ := κ) (0 : ι → R) i
  rw [Pi.zero_apply] at h
  exact h.trans (zero_smul R (characterDeltaGenerator (R := R) (ι := ι) (κ := κ) 0))

/-- `O` on `I°n⁻ = 𝔸¹` (`ι = Unit`, `κ = ∅`): `x` acts by multiplication, `∂` by `d/dx`. -/
def negRep : WeylAlgebra ℚ (Unit ⊕ Empty) →ₐ[ℚ] Module.End ℚ (Polynomial ℚ) :=
  weylRep (Sum.elim (fun _ ↦ LinearMap.mulLeft ℚ Polynomial.X) Empty.elim)
    (Sum.elim (fun _ ↦ Polynomial.derivative) Empty.elim)
    (by rintro (i | i) (j | j) <;> first | exact i.elim | exact j.elim | rfl)
    (by rintro (i | i) (j | j) <;> first | exact i.elim | exact j.elim | rfl)
    (by rintro (i | i) (j | j) h <;> first | exact i.elim | exact j.elim | exact (h rfl).elim)
    (by
      rintro (i | i)
      · refine LinearMap.ext fun f ↦ ?_
        simp only [Sum.elim_inl, Module.End.mul_apply, LinearMap.add_apply, Module.End.one_apply,
          LinearMap.mulLeft_apply, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul]
        ring
      · exact i.elim)

/-- `δ^-` on `I°n⁻ = 𝔸¹` (`κ = ∅`) is `O`, not `0`: its generator is the function `1`.
Catalogue: rt-def-triangular-decomposition-data-i-n-i-n-i-n. -/
theorem negativeDelta_generator_ne_zero :
    (characterDeltaGenerator (R := ℚ) (ι := Unit) (κ := Empty) 0 :
      NegativeDeltaModule ℚ Unit Empty) ≠ 0 := by
  refine mk_one_ne_zero negRep 1 one_ne_zero _ ?_
  rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
  · simp [negRep, weylRep, WeylAlgebra.D, RingQuot.liftAlgHom_mkAlgHom_apply]
  · exact j.elim

/-- Degrees: heart `= 0`, `⊠̃` adds degrees, `m_!` shifts by `d`. -/
def shiftConvolution (d : ℤ) : HeckeConvolutionDatum (Discrete ℤ) (Discrete ℤ) where
  heart X := X.as = 0
  convolutionHeart X := X.as = 0
  twistedProduct := Discrete.functor fun a ↦ Discrete.functor fun b ↦ Discrete.mk (a + b)
  multiplication := Discrete.functor fun a ↦ Discrete.mk (a + d)
  twistedProduct_heart F G hF hG := by
    change F.as = 0 at hF; change G.as = 0 at hG; change F.as + G.as = 0
    rw [hF, hG, add_zero]

/-- With `m_!` t-exact (shift `0`) convolution is exact.
Catalogue: rt-con-convolution-d-modules-g-k-exactness-k-k0. -/
theorem shiftConvolution_zero_isExact : (shiftConvolution 0).IsExact := fun F G hF hG ↦ by
  change F.as = 0 at hF; change G.as = 0 at hG; change F.as + G.as + 0 = 0
  rw [hF, hG, add_zero, add_zero]

/-- `G = 1`: `G((t))/K = pt`, `D-mod(pt) = Vect_ℚ` (all of it the heart), `⊠̃ = ⊗`, `m = id`;
the degenerate witness of `HeckeConvolutionDatum`.
Catalogue: rt-con-convolution-d-modules-g-k-exactness-k-k0. -/
def heckeConvolutionPoint : HeckeConvolutionDatum (ModuleCat.{0} ℚ) (ModuleCat.{0} ℚ) where
  heart _ := True
  convolutionHeart _ := True
  twistedProduct := MonoidalCategory.curriedTensor (ModuleCat.{0} ℚ)
  multiplication := 𝟭 _
  twistedProduct_heart _ _ _ _ := trivial

/-- With `m_!` shifting degrees, convolution of D-modules leaves the heart: not exact.
Catalogue: rt-con-convolution-d-modules-g-k-exactness-k-k0. -/
theorem not_shiftConvolution_one_isExact : ¬ (shiftConvolution 1).IsExact := fun h ↦ by
  have h1 := h ⟨0⟩ ⟨0⟩ rfl rfl
  change (0 + 0 : ℤ) + 1 = 0 at h1
  norm_num at h1

section Weyl

open LieAlgebra LieAlgebra.FormalAffineKacMoody

variable {k : Type} [Field k] [CharZero k] {g : Type} [LieRing g] [LieAlgebra k g]
  {κ : LinearMap.BilinForm k g} {hκ : κ.lieInvariant g} {hκs : κ.IsSymm}
  {V : Type} [AddCommGroup V] [Module k V] [LieRingModule g V] [LieModule k g V]

omit [CharZero k] in
/-- `U(𝔤)` acts on a `𝔤`-module `V` through the action: `ι x • v = ⁅x, v⁆`. -/
theorem ι_smul_eq_lie (x : g) (v : V) :
    letI := LieModule.universalEnvelopingModule k g V
    UniversalEnvelopingAlgebra.ι k x • v = ⁅x, v⁆ := by
  show UniversalEnvelopingAlgebra.lift k (LieModule.toEnd k g V)
      (UniversalEnvelopingAlgebra.ι k x) v = ⁅x, v⁆
  rw [UniversalEnvelopingAlgebra.lift_ι_apply, LieModule.toEnd_apply_apply]

/-- `𝔤[[t]]` acts on `1 ⊗ V` through `t ↦ 0`: `u · (1 ⊗ v) = 1 ⊗ u(0)v`.
Catalogue: rt-con-weyl-module. -/
theorem loop_smul_weylModuleMk {u : formalLoopAlgebra k g}
    (hu : u ∈ FormalLoopAlgebra.congruence k g 0) (v : V) :
    loop k g κ hκ hκs u • weylModuleMk k g κ hκ hκs v =
      weylModuleMk k g κ hκ hκs ⁅FormalLoopAlgebra.evalZero k g u, v⁆ := by
  let _ := LieModule.universalEnvelopingModule k g V
  rw [weylModuleMk, weylModuleMk, ← Submodule.Quotient.mk_smul, TensorProduct.smul_tmul',
    smul_eq_mul, mul_one, ← sub_eq_zero, ← Submodule.Quotient.mk_sub,
    Submodule.Quotient.mk_eq_zero, ← ι_smul_eq_lie (k := k)]
  exact Submodule.subset_span (Or.inl ⟨u, hu, v, rfl⟩)

/-- A constant loop `x ∈ 𝔤 ⊆ 𝔤[[t]]` acts on `1 ⊗ v` by `x · v`.
Catalogue: rt-con-weyl-module. -/
theorem constLoop_smul_weylModuleMk (x : g) (v : V) :
    loop k g κ hκ hκs ((1 : LaurentSeries k) ⊗ₜ x) • weylModuleMk k g κ hκ hκs v =
      weylModuleMk k g κ hκ hκs ⁅x, v⁆ := by
  have hmem : (1 : LaurentSeries k) ⊗ₜ[k] x ∈ FormalLoopAlgebra.congruence k g 0 := by
    rw [FormalLoopAlgebra.congruence, LinearMap.mem_range]
    exact ⟨1 ⊗ₜ x, by simp⟩
  rw [loop_smul_weylModuleMk hmem]
  simp [FormalLoopAlgebra.evalZero, HahnSeries.coeff_one]

/-- `t x` acts on `1 ⊗ v` by `0`.
Catalogue: rt-con-weyl-module. -/
theorem tLoop_smul_weylModuleMk (x : g) (v : V) :
    loop k g κ hκ hκs (HahnSeries.single (1 : ℤ) (1 : k) ⊗ₜ x) • weylModuleMk k g κ hκ hκs v =
      0 := by
  have hmem : HahnSeries.single (1 : ℤ) (1 : k) ⊗ₜ[k] x ∈ FormalLoopAlgebra.congruence k g 0 := by
    rw [FormalLoopAlgebra.congruence, LinearMap.mem_range]
    exact ⟨PowerSeries.X ⊗ₜ x, by simp [LaurentSeries.coe_algebraMap, HahnSeries.ofPowerSeries_X]⟩
  have he : FormalLoopAlgebra.evalZero k g (HahnSeries.single (1 : ℤ) (1 : k) ⊗ₜ x) = 0 := by
    simp [FormalLoopAlgebra.evalZero]
  rw [loop_smul_weylModuleMk hmem, he, zero_lie, weylModuleMk, TensorProduct.tmul_zero,
    Submodule.Quotient.mk_zero]

/-- Test (`λ = 0`): on `V_κ(k)` the vector `1 ⊗ 1` is killed by `𝔤[[t]]`, so `|0⟩ ↦ 1 ⊗ 1`
is a map `V_κ → V_κ(k)` of `ĝ_κ`-modules (in fact an isomorphism).
Catalogue: rt-con-weyl-module. -/
theorem loop_smul_weylModuleMk_trivial {u : formalLoopAlgebra k g}
    (hu : u ∈ FormalLoopAlgebra.congruence k g 0) :
    loop k g κ hκ hκs u •
      weylModuleMk k g κ hκ hκs ((TrivialLieModule.equiv k g k).symm 1) = 0 := by
  rw [loop_smul_weylModuleMk hu, trivial_lie_zero, weylModuleMk, TensorProduct.tmul_zero,
    Submodule.Quotient.mk_zero]

/-- `V^λ_crit` is the induced module `criticalInduction` of `V^λ`, a `U(𝔤)`-module through
the action (`KacMoody.Induction`).
Catalogue: rt-con-weyl-module. -/
theorem criticalWeylModule_eq_criticalInduction [FiniteDimensional k g] :
    CriticalWeylModule k g V = ((criticalInduction k g).obj (LieModuleCat.of k g V) : Type) :=
  rfl

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

omit [CharZero k] in
/-- The zero form is invariant. -/
theorem lieInvariant_zero : (0 : LinearMap.BilinForm k g).lieInvariant g := fun _ _ _ ↦ by simp

/-- At `κ = 0` and for abelian `𝔤`, `ĝ = 𝔤((t)) ⊕ k1` acts on a `𝔤`-module `V` by
`(u, c) ↦ u(0) + c`. -/
def abelianLieHom [IsLieAbelian g] (V : Type) [AddCommGroup V] [Module k V] [LieRingModule g V]
    [LieModule k g V] :
    FormalAffineKacMoody k g 0 lieInvariant_zero LinearMap.BilinForm.isSymm_zero →ₗ⁅k⁆
      Module.End k V where
  toFun x := LieModule.toEnd k g V (FormalLoopAlgebra.evalZero k g ((ofProd _).symm x).1) +
    TrivialLieModule.equiv k _ k ((ofProd _).symm x).2 • 1
  map_add' x y := by
    simp only [of_symm_add, Prod.fst_add, Prod.snd_add, map_add, add_smul]; abel
  map_smul' c x := by
    simp only [of_symm_smul, Prod.smul_fst, Prod.smul_snd, map_smul, smul_add, RingHom.id_apply,
      smul_eq_mul, mul_smul]
  map_lie' {x y} := by
    obtain ⟨⟨u, a⟩⟩ := x
    obtain ⟨⟨w, b⟩⟩ := y
    have hab : ∀ p q : formalLoopAlgebra k g, ⁅p, q⁆ = 0 := by
      intro p q
      induction p using TensorProduct.induction_on with
      | zero => exact zero_lie q
      | add p p' hp hp' => exact (add_lie p p' q).trans (by rw [hp, hp', add_zero])
      | tmul f x =>
        induction q using TensorProduct.induction_on with
        | zero => exact lie_zero (f ⊗ₜ[k] x : formalLoopAlgebra k g)
        | add q q' hq hq' =>
          exact (lie_add (f ⊗ₜ[k] x : formalLoopAlgebra k g) q q').trans
            (by rw [hq, hq', add_zero])
        | tmul h y =>
          exact (LieAlgebra.ExtendScalars.bracket_tmul k (LaurentSeries k) g g f h x y).trans
            (by rw [trivial_lie_zero, TensorProduct.tmul_zero])
    have hc : ∀ p q : formalLoopAlgebra k g,
        (kacMoodyCocycle k g 0 lieInvariant_zero LinearMap.BilinForm.isSymm_zero :
          formalLoopAlgebra k g →ₗ[k] formalLoopAlgebra k g →ₗ[k]
            TrivialLieModule k (formalLoopAlgebra k g) k) p q = 0 := by
      intro p q
      simp only [kacMoodyCocycle, LinearMap.BilinForm.tmul, TensorProduct.tmul_zero, map_zero]
      simp
    change _ = ⁅_, _⁆
    rw [bracket_ofTwoCocycle]
    simp only [Equiv.symm_apply_apply, hab, hc, trivial_lie_zero, map_zero, zero_add, sub_zero]
    set A := LieModule.toEnd k g V (FormalLoopAlgebra.evalZero k g u)
    set B := LieModule.toEnd k g V (FormalLoopAlgebra.evalZero k g w)
    have hAB : A * B = B * A := by
      have h := (LieModule.toEnd k g V).map_lie (FormalLoopAlgebra.evalZero k g u)
        (FormalLoopAlgebra.evalZero k g w)
      rw [trivial_lie_zero, map_zero, Ring.lie_def] at h
      exact (sub_eq_zero.1 h.symm)
    change (0 : k) • (1 : Module.End k V) =
      ⁅A + TrivialLieModule.equiv k _ k a • 1, B + TrivialLieModule.equiv k _ k b • 1⁆
    generalize TrivialLieModule.equiv k (formalLoopAlgebra k g) k a = s
    generalize TrivialLieModule.equiv k (formalLoopAlgebra k g) k b = t
    rw [zero_smul, Ring.lie_def, eq_comm, sub_eq_zero]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, hAB,
      mul_comm s t, smul_add]
    abel

/-- The action of `U_0(ĝ)` on `V` (abelian `𝔤`), `u ↦ u(0)` on loops and `1 ↦ 1`. -/
def abelianRep [IsLieAbelian g] (V : Type) [AddCommGroup V] [Module k V] [LieRingModule g V]
    [LieModule k g V] :
    Enveloping k g 0 lieInvariant_zero LinearMap.BilinForm.isSymm_zero →ₐ[k] Module.End k V :=
  RingQuot.liftAlgHom k ⟨UniversalEnvelopingAlgebra.lift k (abelianLieHom V), by
    rintro a b ⟨rfl, rfl⟩
    rw [UniversalEnvelopingAlgebra.lift_ι_apply, map_one]
    change LieModule.toEnd k g V (FormalLoopAlgebra.evalZero k g 0) +
      TrivialLieModule.equiv k _ k ((TrivialLieModule.equiv k _ k).symm 1) • 1 = 1
    rw [map_zero, map_zero, LinearEquiv.apply_symm_apply, one_smul, zero_add]⟩

theorem abelianRep_loop [IsLieAbelian g] (u : formalLoopAlgebra k g) :
    abelianRep V (loop k g 0 lieInvariant_zero LinearMap.BilinForm.isSymm_zero u) =
      LieModule.toEnd k g V (FormalLoopAlgebra.evalZero k g u) := by
  unfold loop NormalizedEnvelopingAlgebra.mk abelianRep
  rw [RingQuot.liftAlgHom_mkAlgHom_apply, UniversalEnvelopingAlgebra.lift_ι_apply]
  change LieModule.toEnd k g V (FormalLoopAlgebra.evalZero k g u) +
    TrivialLieModule.equiv k _ k 0 • 1 = _
  rw [map_zero, zero_smul, add_zero]

/-- `a ⊗ v ↦ a · v`, `U_0(ĝ) ⊗ V → V` (abelian `𝔤`). -/
def abelianTensorMap [IsLieAbelian g] (V : Type) [AddCommGroup V] [Module k V] [LieRingModule g V]
    [LieModule k g V] :
    Enveloping k g 0 lieInvariant_zero LinearMap.BilinForm.isSymm_zero ⊗[ℤ] V →+ V :=
  TensorProduct.liftAddHom
    { toFun := fun a ↦ (abelianRep V a).toAddMonoidHom
      map_zero' := by ext; simp
      map_add' := fun a b ↦ by ext; simp }
    fun n a v ↦ by simp [map_zsmul]

theorem abelianTensorMap_tmul [IsLieAbelian g]
    (a : Enveloping k g 0 lieInvariant_zero LinearMap.BilinForm.isSymm_zero) (v : V) :
    abelianTensorMap V (a ⊗ₜ v) = abelianRep V a v :=
  TensorProduct.liftAddHom_tmul _ _ _ _

theorem abelianTensorMap_smul [IsLieAbelian g]
    (b : Enveloping k g 0 lieInvariant_zero LinearMap.BilinForm.isSymm_zero)
    (x : Enveloping k g 0 lieInvariant_zero LinearMap.BilinForm.isSymm_zero ⊗[ℤ] V) :
    abelianTensorMap V (b • x) = abelianRep V b (abelianTensorMap V x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a v =>
    rw [TensorProduct.smul_tmul', abelianTensorMap_tmul, abelianTensorMap_tmul, smul_eq_mul,
      map_mul, Module.End.mul_apply]
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]

/-- The kernel of `abelianTensorMap`, a `U_0(ĝ)`-submodule. -/
def abelianKernel [IsLieAbelian g] (V : Type) [AddCommGroup V] [Module k V] [LieRingModule g V]
    [LieModule k g V] :
    Submodule (Enveloping k g 0 lieInvariant_zero LinearMap.BilinForm.isSymm_zero)
      (Enveloping k g 0 lieInvariant_zero LinearMap.BilinForm.isSymm_zero ⊗[ℤ] V) where
  carrier := {x | abelianTensorMap V x = 0}
  add_mem' := fun {x y} (hx : abelianTensorMap V x = 0) (hy : abelianTensorMap V y = 0) ↦ by
    change abelianTensorMap V (x + y) = 0; rw [map_add, hx, hy, add_zero]
  zero_mem' := map_zero (abelianTensorMap V)
  smul_mem' := fun b x (hx : abelianTensorMap V x = 0) ↦ by
    change abelianTensorMap V (b • x) = 0; rw [abelianTensorMap_smul, hx, map_zero]

theorem mem_abelianKernel [IsLieAbelian g]
    (x : Enveloping k g 0 lieInvariant_zero LinearMap.BilinForm.isSymm_zero ⊗[ℤ] V) :
    x ∈ abelianKernel V ↔ abelianTensorMap V x = 0 := Iff.rfl

theorem span_inductionRelations_le_abelianKernel [IsLieAbelian g] :
    letI := LieModule.universalEnvelopingModule k g V
    Submodule.span (Enveloping k g 0 lieInvariant_zero LinearMap.BilinForm.isSymm_zero)
      (inductionRelations k g 0 lieInvariant_zero LinearMap.BilinForm.isSymm_zero V) ≤
        abelianKernel V := by
  let _ := LieModule.universalEnvelopingModule k g V
  rw [Submodule.span_le]
  rintro _ (⟨u, hu, m, rfl⟩ | ⟨c, m, rfl⟩)
  · refine (mem_abelianKernel _).2 ?_
    rw [map_sub, abelianTensorMap_tmul, abelianTensorMap_tmul, ι_smul_eq_lie, map_one,
      abelianRep_loop, Module.End.one_apply, LieModule.toEnd_apply_apply, sub_self]
  · refine (mem_abelianKernel _).2 ?_
    rw [map_sub, abelianTensorMap_tmul, abelianTensorMap_tmul, map_one, Module.End.one_apply,
      AlgHom.commutes]
    change _ - UniversalEnvelopingAlgebra.lift k (LieModule.toEnd k g V)
      (algebraMap k (UniversalEnvelopingAlgebra k g) c) m = 0
    rw [AlgHom.commutes, sub_self]

/-- Non-degeneracy: for abelian `𝔤` at `κ = 0`, `V` is itself a `ĝ`-module (`u ↦ u(0)`), and
`v ↦ 1 ⊗ v` is injective (`V_0(V) ≠ 0` for `V ≠ 0`).
Catalogue: rt-con-weyl-module. -/
theorem weylModuleMk_injective [IsLieAbelian g] :
    Function.Injective (weylModuleMk k g 0 lieInvariant_zero LinearMap.BilinForm.isSymm_zero
      (V := V)) := by
  intro v w h
  have h' := span_inductionRelations_le_abelianKernel ((Submodule.Quotient.eq _).1 h)
  rwa [mem_abelianKernel, map_sub, abelianTensorMap_tmul, abelianTensorMap_tmul, map_one,
    Module.End.one_apply, Module.End.one_apply, sub_eq_zero] at h'

end Weyl

/-- `O_0` of the zero Lie algebra (`W = 1`, `O_0 = Vect`): `Π = L_{w₀} = k`.
Catalogue: rt-con-big-projective-module. -/
theorem nonempty_bigProjective_unit (k : Type) [Field k] :
    Nonempty (BigProjective k (fun _ : Unit ↦ ModuleCat.of k k) ()) :=
  ⟨{ obj := ModuleCat.of k k
     projective := (IsProjective.iff_projective (R := k) k).1 inferInstance
     finrank_hom_longest := by
       refine (finrank_eq_one_iff_of_nonzero' (𝟙 (ModuleCat.of k k)) fun h ↦ ?_).2 fun f ↦
         ⟨f.hom 1, ?_⟩
       · have := congrArg (fun f : ModuleCat.of k k ⟶ ModuleCat.of k k ↦ f.hom (1 : k)) h
         simp at this
       · ext
         simp only [ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.smul_apply, LinearMap.id_apply,
           smul_eq_mul]
         rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
     subsingleton_hom := fun w hw ↦ (hw rfl).elim }⟩

/-- If two simples coincide no object has `Hom(Π, L_{w₀}) = k` and `Hom(Π, L_w) = 0`.
Catalogue: rt-con-big-projective-module. -/
theorem isEmpty_bigProjective_const (k : Type) [Field k] :
    IsEmpty (BigProjective k (fun _ : Bool ↦ ModuleCat.of k k) true) :=
  ⟨fun B ↦ by
    have h1 : Module.finrank k (B.obj ⟶ ModuleCat.of k k) = 1 := B.finrank_hom_longest
    have : Subsingleton (B.obj ⟶ ModuleCat.of k k) := B.subsingleton_hom false (by decide)
    rw [Module.finrank_zero_of_subsingleton] at h1
    exact zero_ne_one h1⟩

end CharacterSanity
