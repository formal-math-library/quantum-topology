import Canon.Skein.CharacterVariety.Relative
import Canon.Skein.Representation.SmallSurface


noncomputable section

open Set CategoryTheory Bundle
open scoped Manifold MatrixGroups

namespace ArcMarkedSurface

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  [IsManifold 𝓝 1 F]

variable (𝓝 F) in
structure RelativeSpinCocycle where
  sign : ∀ {x y : _root_.FundamentalGroupoid (TangentBundle.nonzero 𝓝 F)}, (x ⟶ y) → ℤˣ
  sign_comp : ∀ {x y z : _root_.FundamentalGroupoid (TangentBundle.nonzero 𝓝 F)} (γ : x ⟶ y)
    (δ : y ⟶ z), sign (γ ≫ δ) = sign γ * sign δ
  sign_fibre : ∀ (x : F) (u u' : E), LinearIndependent ℝ ![u, u'] →
    ∀ (v : TangentBundle.nonzero 𝓝 F) (c : Path v v), (∀ t : unitInterval,
      (c t : TangentBundle 𝓝 F) = ⟨x, Real.cos (2 * Real.pi * t) • u +
        Real.sin (2 * Real.pi * t) • u'⟩) →
    sign (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk c)) = -1

variable {S : ArcMarkedSurface 𝓝 F} (hv : ∀ a, S.edgeVelocity a ≠ 0)

def RelativeSpinStructure : Type _ :=
  Quot fun σ σ' : {c : RelativeSpinCocycle 𝓝 F // ∀ (a : S.Edge) (γ : @Quiver.Hom
      (TwistedGroupoid hv (Empty.elim : Empty → TangentBundle.nonzero 𝓝 F)) _ (Sum.inl (a, true))
      (Sum.inl (a, false))), IsPositiveHalfTurn hv Empty.elim a true γ → c.sign γ.hom = 1} =>
    ∃ f : TangentBundle.nonzero 𝓝 F → ℤˣ, (∀ v ∈ range (tangentBasepoint hv), f v = 1) ∧
      ∀ {x y : _root_.FundamentalGroupoid (TangentBundle.nonzero 𝓝 F)} (γ : x ⟶ y),
        σ'.1.sign γ = f x.as * σ.1.sign γ * (f y.as)⁻¹

def IsLoopLift {x : F} (γ : Path.Homotopic.Quotient x x) {v : TangentBundle.nonzero 𝓝 F}
    (δ : (⟨v⟩ : _root_.FundamentalGroupoid (TangentBundle.nonzero 𝓝 F)) ⟶ ⟨v⟩) : Prop :=
  ∃ (c : Path x x) (ĉ : Path v v), InjOn c (Ico 0 1) ∧ Path.Homotopic.Quotient.mk c = γ ∧
    (∀ t : unitInterval, (ĉ t : TangentBundle 𝓝 F).proj = c t ∧ HasDerivWithinAt
      (fun s : ℝ => extChartAt 𝓝 (c t) (c (projIcc 0 1 zero_le_one s)))
      (ĉ t : TangentBundle 𝓝 F).snd (Icc 0 1) t) ∧
    FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk ĉ) = δ

def RelativeSpinStructure.loopSign (σ : RelativeSpinStructure hv)
    {x : _root_.FundamentalGroupoid (TangentBundle.nonzero 𝓝 F)} (γ : x ⟶ x) : ℤˣ :=
  Quot.lift (fun c => c.1.sign γ) (by rintro c c' ⟨f, -, hf⟩; rw [hf γ, mul_inv_cancel_comm]) σ

def RelativeSpinStructure.arcSign (σ : RelativeSpinStructure hv)
    {x y : TwistedGroupoid hv (Empty.elim : Empty → TangentBundle.nonzero 𝓝 F)} (γ : x ⟶ y) :
    ℤˣ :=
  Quot.lift (fun c => c.1.sign γ.hom) (by
    rintro c c' ⟨f, hf₁, hf⟩
    have h (z : TwistedGroupoid hv (Empty.elim : Empty → TangentBundle.nonzero 𝓝 F)) :
        f (Sum.elim (tangentBasepoint hv) Empty.elim z) = 1 := by
      rcases z with z | z
      exacts [hf₁ _ (mem_range_self z), z.elim]
    simp only [hf γ.hom, h, one_mul, inv_one, mul_one]) σ

end ArcMarkedSurface

abbrev AlgHom.FiberQuotient {k R₀ R : Type*} [CommRing k] [Ring R₀] [Algebra k R₀] [Ring R]
    [Algebra k R] (Ch : R₀ →ₐ[k] R) (χ : R₀ →ₐ[k] k) : Type _ :=
  RingQuot fun a b : R => ∃ z, a = Ch z ∧ b = algebraMap k R (χ z)

namespace Skein

def IsSquareTorusCover (z : ℂˣ × ℂˣ)
    (r : sl2CharacterVarietyOfSpace (UnitAddCircle × UnitAddCircle)) : Prop :=
  let e : C(Circle, UnitAddCircle) := (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm
  HasLoopTrace r (e.prodMk (.const _ 0)) ((z.1 : ℂ) + (z.1 : ℂ)⁻¹) ∧
    HasLoopTrace r ((ContinuousMap.const _ 0).prodMk e) ((z.2 : ℂ) + (z.2 : ℂ)⁻¹) ∧
    HasLoopTrace r (e.prodMk e) ((z.1 : ℂ) * z.2 + ((z.1 : ℂ) * z.2)⁻¹)

def squareTorusNonScalarLocus : Set (sl2CharacterVarietyOfSpace (UnitAddCircle × UnitAddCircle)) :=
  {r | ∀ z : ℂˣ × ℂˣ, z ^ 2 = 1 → ¬ IsSquareTorusCover z r}

end Skein

namespace LinearMap.BilinForm.QuantumTorus

local notation "𝔚" => Matrix.toBilin' !![(0 : ℤ), 0; -1, 0]

local notation "Θ[" q "]" => (map (-AddMonoidHom.id (Fin 2 → ℤ)) (fun a b => congrArg (HPow.hPow q)
  (Eq.trans (LinearMap.map_neg₂ 𝔚 a (-b)) (Eq.trans (congrArg Neg.neg (map_neg (𝔚 a) b))
    (neg_neg _)))) : QuantumTorus ℂ q 𝔚 →ₐ[ℂ] QuantumTorus ℂ q 𝔚)

local notation "W⁺[" q "]" => AlgHom.equalizer Θ[q] (AlgHom.id ℂ (QuantumTorus ℂ q 𝔚))

variable {N : ℕ} (q : ℂˣ) (hq : q ^ N = 1)

def schrodingerRep (x y : ℂˣ) : QuantumTorus ℂ q 𝔚 →ₐ[ℂ] Module.End ℂ (ZMod N → ℂ) :=
  let φ : ZMod N →+ Additive ℂˣ :=
    ZMod.lift N ⟨zmultiplesHom _ (Additive.ofMul q), by
      rw [zmultiplesHom_apply, natCast_zsmul, ← ofMul_pow, hq, ofMul_one]⟩
  let c : (Fin 2 → ℤ) → ZMod N → ℂˣ := fun a j => x ^ a 0 * y ^ a 1 * (φ j).toMul ^ a 0
  let Z : (Fin 2 → ℤ) → Module.End ℂ (ZMod N → ℂ) := fun a =>
    LinearMap.pi fun j => ((c a j : ℂˣ) : ℂ) • LinearMap.proj (j - (a 1 : ZMod N))
  RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ Z, by
    rintro _ _ (⟨a, b, rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · have hB : 𝔚 a b = -(a 1 * b 0) := by
        simp only [Int.reduceNeg, Matrix.toBilin'_apply, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_fin_one, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, mul_zero, zero_mul, add_zero, mul_neg, mul_one, neg_mul, zero_add]
      have hφ (n : ℤ) : (φ n).toMul = q ^ n := by
        simp only [ZMod.lift_coe, zmultiplesHom_apply, toMul_zsmul, toMul_ofMul, φ]
      have key (j : ZMod N) : c a j * c b (j - (a 1 : ZMod N)) = q ^ 𝔚 a b * c (a + b) j := by
        simp only [c, hB, map_sub, toMul_sub, hφ, div_eq_mul_inv, mul_zpow, inv_zpow, ← zpow_mul,
          zpow_add, zpow_neg, Pi.add_apply]
        generalize (φ j).toMul = u
        apply Units.ext
        push_cast
        ring
      refine LinearMap.ext fun f => funext fun j => ?_
      simp only [map_mul, FreeAlgebra.lift_ι_apply, AlgHom.commutes, Module.End.mul_apply,
        Module.algebraMap_end_apply, Z, LinearMap.pi_apply, LinearMap.smul_apply,
        LinearMap.proj_apply, Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc, ← Units.val_mul, key j, Units.val_mul, mul_assoc]
      simp only [Int.reduceNeg, Units.val_zpow_eq_zpow_val, Fin.isValue, sub_sub, Pi.add_apply,
        Int.cast_add]
    · refine LinearMap.ext fun f => funext fun j => ?_
      simp only [Fin.isValue, Units.val_mul, Units.val_zpow_eq_zpow_val, FreeAlgebra.lift_ι_apply,
        Pi.zero_apply, zpow_ofNat, pow_zero, mul_one, Int.cast_zero, sub_zero, one_smul, pi_proj,
        id_coe, id_eq, map_one, Module.End.one_apply, Z, c]⟩

def schrodingerSignSpace (N : ℕ) (s : ℤˣ) : Submodule ℂ (ZMod N → ℂ) :=
  Module.End.eigenspace (LinearMap.funLeft ℂ ℂ (Neg.neg : ZMod N → ZMod N)) ((s : ℤ) : ℂ)

def schrodingerSignRep (ε₁ ε₂ s : ℤˣ) : W⁺[q] →ₐ[ℂ] Module.End ℂ (schrodingerSignSpace N s) :=
  let r := schrodingerRep q hq (Units.map (Int.castRingHom ℂ : ℤ →* ℂ) ε₁)
    (Units.map (Int.castRingHom ℂ : ℤ →* ℂ) ε₂)
  let θ : Module.End ℂ (ZMod N → ℂ) := LinearMap.funLeft ℂ ℂ Neg.neg
  have hε (ε : ℤˣ) (n : ℤ) : ((((ε : ℤ) : ℂ)) ^ n)⁻¹ = ((ε : ℤ) : ℂ) ^ n := by
    rw [← inv_zpow]; congr 1; rcases Int.units_eq_one_or ε with rfl | rfl <;>
      simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, inv_one, inv_neg]
  have H (Z : QuantumTorus ℂ q 𝔚) : r (Θ[q] Z) * θ = θ * r Z := by
    obtain ⟨Z, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ _ Z
    induction Z using FreeAlgebra.induction with
    | grade0 c => simp only [AlgHom.commutes]; exact Algebra.commutes _ _
    | grade1 a =>
      refine LinearMap.ext fun f => funext fun j => ?_
      simp only [Int.reduceNeg, schrodingerRep, Fin.isValue, Units.val_mul,
        Units.val_zpow_eq_zpow_val, Units.coe_map, MonoidHom.coe_coe, eq_intCast, sub_eq_add_neg,
        map, monomial, AddMonoidHom.neg_apply, AddMonoidHom.id_apply,
        RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply, Pi.neg_apply, zpow_neg, hε,
        Int.cast_neg, neg_neg, Module.End.mul_apply, LinearMap.pi_apply, LinearMap.smul_apply,
        LinearMap.coe_proj, Function.eval, LinearMap.funLeft_apply, neg_add_rev, add_comm,
        smul_eq_mul, map_neg, toMul_neg, Units.val_inv_eq_inv_val, inv_zpow', r, θ]
    | mul Z₁ Z₂ h₁ h₂ =>
      simp only [map_mul]; rw [mul_assoc, h₂, ← mul_assoc, h₁, mul_assoc]
    | add Z₁ Z₂ h₁ h₂ => simp only [map_add, add_mul, mul_add, h₁, h₂]
  have hmaps (Z : QuantumTorus ℂ q 𝔚) (hZ : Θ[q] Z = Z) :
      ∀ v ∈ schrodingerSignSpace N s, r Z v ∈ schrodingerSignSpace N s := by
    intro v hv
    rw [schrodingerSignSpace, Module.End.mem_eigenspace_iff] at hv ⊢
    have h := congrArg (fun T => T v) (H Z)
    simp only [θ, Module.End.mul_apply, hZ, hv, map_smul] at h
    exact h.symm
  { toFun := fun Z => (r Z).restrict (hmaps Z ((AlgHom.mem_equalizer _ _ _).1 Z.2))
    map_one' := LinearMap.ext fun v => Subtype.ext <| by
      simp only [OneMemClass.coe_one, map_one, LinearMap.coe_restrict_apply, Module.End.one_apply]
    map_mul' := fun Z W => LinearMap.ext fun v => Subtype.ext <| by
      simp only [MulMemClass.coe_mul, map_mul, LinearMap.coe_restrict_apply, Module.End.mul_apply]
    map_zero' := LinearMap.ext fun v => Subtype.ext <| by
      simp only [ZeroMemClass.coe_zero, map_zero, LinearMap.coe_restrict_apply,
        LinearMap.zero_apply]
    map_add' := fun Z W => LinearMap.ext fun v => Subtype.ext <| by
      simp only [AddMemClass.coe_add, map_add, LinearMap.coe_restrict_apply, LinearMap.add_apply]
    commutes' := fun c => LinearMap.ext fun v => Subtype.ext <| by
      simp only [SubalgebraClass.coe_algebraMap, AlgHom.commutes, LinearMap.coe_restrict_apply,
        Module.algebraMap_end_apply, SetLike.val_smul] }

end LinearMap.BilinForm.QuantumTorus

/-- The fibre over the classical shadow `g = (g₊, g₋)`: the pairs `(x, y)` such that
`T_N x = -tr (g₋⁻¹ g₊)` and `y ^ N` is the upper left entry of `g₋ g₊`. At a root of unity `q` of
odd order `N ≠ 1` they are the values that `γ = -(q - q⁻¹)² C H` and `H = K^(-1/2) L^(-1/2)`, for
the Casimir element `C`, take at the central characters of `D_q B` over `g`.

See more: karuo-korinman-semi-weight p.25
See more: korinman-stated-skein-survey p.52
Convention: `x` and `y` are the values of the source's `γ_p` and of its boundary element `H`. It is `y ^ N` that, as we formalise it, equals the entry of `g₋ g₊`, where the source prints `y ^ (-N)`, which looks like a misprint; the survey, as we read it, differs in the sign of the trace and takes `y⁻¹`. -/
def QuantumSl2.TriangularPair.coverFiber {k : Type*} [Field k] (N : ℕ) (g : TriangularPair k) :
    Set (k × k) :=
  {p | (Polynomial.Chebyshev.C k N).eval p.1 = -Matrix.trace g.phi.1 ∧
    p.2 ^ N = (g.1.2 * g.1.1 : SL(2, k)).1 0 0}
