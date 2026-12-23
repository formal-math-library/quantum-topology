import Canon.RepresentationTheory.Smooth.OrbitalIntegral.Classical
import Mathlib.Data.Matrix.Diagonal
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.NumberTheory.Padics.PadicNumbers

universe u

open CategoryTheory MeasureTheory RootPairing AlgebraicGeometry.AffineGroupScheme
open scoped TensorProduct WithZero

noncomputable section

namespace OrbitalIntegralClassicalExample

/-- For `γ` central, `G_γ = G`, so `G_γ\G` is a point, and against a probability measure
`O_γ(f) = f(γ)`.
Catalogue: nt-def-orbital-integral-7. -/
theorem orbitalIntegral_of_mem_center {G : Type*} [Group G] [MeasurableSpace G] {γ : G}
    (hγ : γ ∈ Subgroup.center G)
    (μ : Measure (Quotient (QuotientGroup.rightRel (Subgroup.centralizer {γ}))))
    [IsProbabilityMeasure μ] (f : G → ℂ) : orbitalIntegral γ μ f = f γ := by
  unfold orbitalIntegral
  rw [integral_congr_ae (g := fun _ => f γ) (Filter.Eventually.of_forall ?_)]
  · simp
  · intro x
    obtain ⟨g, rfl⟩ := Quotient.exists_rep x
    exact congrArg f (show g⁻¹ * γ * g = γ by
      rw [mul_assoc, ← Subgroup.mem_center_iff.mp hγ g, inv_mul_cancel_left])

/-- Characterisation: against the Dirac mass at the coset `G_γ g`, `O_γ(f) = f(g⁻¹ γ g)`; the
conjugation is `g⁻¹ γ g` for the right cosets `G_γ g`.
Catalogue: nt-def-orbital-integral-7. -/
theorem orbitalIntegral_dirac {G : Type*} [Group G] [MeasurableSpace G] (γ g : G)
    [MeasurableSingletonClass (Quotient (QuotientGroup.rightRel (Subgroup.centralizer {γ})))]
    (f : G → ℂ) :
    orbitalIntegral γ (Measure.dirac (Quotient.mk _ g)) f = f (g⁻¹ * γ * g) := by
  unfold orbitalIntegral
  rw [integral_dirac]
  rfl

/-- `(1, 0, …, 0)` goes to `z ↦ diag(z, 1, …, 1)`.
Catalogue: nt-con-identification-of-x-a-with-z-n-for-gl-n. -/
theorem splitTorusCocharacter_single_zero (k : Type u) [CommRing k] (n : ℕ)
    (R : CommAlgCat.{u} k) (z : Rˣ) :
    Matrix.diagonal (fun i => (((splitTorusCocharacter k (n + 1)
        (.ofAdd (Pi.single (0 : Fin (n + 1)) (1 : ℤ)))).1 R z : Fin (n + 1) → Rˣ) i : R)) =
      Matrix.diagonal (Function.update 1 0 (z : R)) := by
  congr 1
  funext i
  change ((z ^ ((Pi.single (0 : Fin (n + 1)) (1 : ℤ) : Fin (n + 1) → ℤ) i) : Rˣ) : R) =
    Function.update (1 : Fin (n + 1) → R) 0 (z : R) i
  rcases eq_or_ne i 0 with rfl | h
  · simp
  · simp [h]

/-- Characterisation: over the field `ℚ` the construction is injective (test at `z = 2`).
Catalogue: nt-con-identification-of-x-a-with-z-n-for-gl-n. -/
theorem splitTorusCocharacter_injective (n : ℕ) :
    Function.Injective (splitTorusCocharacter ℚ n) := by
  intro a b h
  apply Multiplicative.toAdd.injective
  funext i
  have h3 : ((Units.mk0 (2 : ℚ) two_ne_zero ^ (a.toAdd i) : ℚˣ) : ℚ) =
      ((Units.mk0 (2 : ℚ) two_ne_zero ^ (b.toAdd i) : ℚˣ) : ℚ) :=
    congrArg (fun η : cocharacterGroup _ => (((η.1 (CommAlgCat.of ℚ ℚ)
      (Units.mk0 2 two_ne_zero) : Fin n → ℚˣ) i : ℚˣ) : ℚ)) h
  rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, Units.val_mk0] at h3
  exact zpow_right_injective₀ (by norm_num) (by norm_num) h3

/-- The root datum of `GL_1`: `X^*(A) = Hom(ℤ, ℤ)`, `X_*(A) = ℤ`, no roots. -/
def gl1 : RootDatum Empty (Module.Dual ℤ ℤ) ℤ where
  toLinearMap := LinearMap.id
  root := Function.Embedding.ofIsEmpty
  coroot := Function.Embedding.ofIsEmpty
  root_coroot_two i := i.elim
  reflectionPerm i := i.elim
  reflectionPerm_root i := i.elim
  reflectionPerm_coroot i := i.elim

/-- The roots `±t` of `PGL_2` in `X^*(A) = Hom(ℤ, ℤ)`. -/
def pgl2Root : Bool ↪ Module.Dual ℤ ℤ :=
  ⟨fun b => if b then LinearMap.id else -LinearMap.id, by
    intro a b h
    cases a <;> cases b <;> first | rfl | (have := LinearMap.congr_fun h 1; simp at this)⟩

/-- The coroots `±2` of `PGL_2` in `X_*(A) = ℤ`. -/
def pgl2Coroot : Bool ↪ ℤ :=
  ⟨fun b => if b then 2 else -2, by
    intro a b h
    cases a <;> cases b <;> first | rfl | simp at h⟩

/-- The root datum of `PGL_2`: roots `±t`, coroots `±2`, each reflection swapping the two.
-/
def pgl2 : RootDatum Bool (Module.Dual ℤ ℤ) ℤ where
  toLinearMap := LinearMap.id
  root := pgl2Root
  coroot := pgl2Coroot
  root_coroot_two i := by cases i <;> rfl
  reflectionPerm _ := ⟨(!·), (!·), fun b => by cases b <;> rfl, fun b => by cases b <;> rfl⟩
  reflectionPerm_root i j := by
    cases i <;> cases j <;> (apply LinearMap.ext_ring; rfl)
  reflectionPerm_coroot i j := by
    cases i <;> cases j <;> rfl

/-- Reuse: `Λ_G` is the library's `X^*(Z(Ĝ)) = P.DualCenterCharacters`, definitionally.
Catalogue: nt-def-the-group-g. -/
theorem corootQuotient_eq_dualCenterCharacters {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (P : RootDatum ι X Y) : P.CorootQuotient = P.DualCenterCharacters :=
  rfl

/-- Degenerate: for a torus (`GL_1`, no coroots) `Λ_G = X_*(A)`; the class of `1` is nonzero.
Catalogue: nt-def-the-group-g. -/
theorem corootQuotient_gl1_mk_one_ne_zero :
    (Submodule.Quotient.mk (1 : ℤ) : gl1.CorootQuotient) ≠ 0 := by
  rw [Ne, Submodule.Quotient.mk_eq_zero]
  change (1 : ℤ) ∉ Submodule.span ℤ (Set.range gl1.coroot)
  rw [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot]
  exact one_ne_zero

/-- `Λ_{PGL_2} = ℤ/2`: the coroot `2` dies and `1` does not.
Catalogue: nt-def-the-group-g. -/
theorem corootQuotient_pgl2 :
    (Submodule.Quotient.mk (2 : ℤ) : pgl2.CorootQuotient) = 0 ∧
      (Submodule.Quotient.mk (1 : ℤ) : pgl2.CorootQuotient) ≠ 0 := by
  refine ⟨(Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨true, rfl⟩), ?_⟩
  rw [Ne, Submodule.Quotient.mk_eq_zero]
  intro h
  have hle : pgl2.corootSpan ℤ ≤ Submodule.span ℤ {(2 : ℤ)} := by
    rw [Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    cases b
    · exact ⟨-1, rfl⟩
    · exact ⟨1, rfl⟩
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hle h)
  rw [smul_eq_mul] at ha
  omega

/-- Degenerate: for a torus (`GL_1`) `A_G = A`, so `𝔞_G = 𝔞`.
Catalogue: nt-def-the-real-vector-spaces-a-and-a-g. -/
theorem realCentralCocharacters_gl1 : gl1.realCentralCocharacters = ⊤ := by
  have h : gl1.centralCocharacters = ⊤ := by simp [centralCocharacters]
  rw [realCentralCocharacters, h, Submodule.baseChange_top]

/-- For `PGL_2` (semisimple) `A_G = 1`, so `X_*(A_G) = 0` and `𝔞_G = 0`.
Catalogue: nt-def-the-real-vector-spaces-a-and-a-g. -/
theorem realCentralCocharacters_pgl2 : pgl2.realCentralCocharacters = ⊥ := by
  have h : pgl2.centralCocharacters = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    have hy' := (Submodule.mem_iInf _).mp hy true
    rw [LinearMap.mem_ker] at hy'
    rw [Submodule.mem_bot]
    have hy'' : (LinearMap.id : Module.Dual ℤ ℤ) y = 0 := hy'
    simpa using hy''
  rw [realCentralCocharacters, h, Submodule.baseChange_bot]

/-- The torus datum of `GL_1` with `X^*(A) = ℤ` and `X_*(A) = Hom(ℤ, ℤ)`, no roots. -/
def gl1' : RootDatum Empty ℤ (Module.Dual ℤ ℤ) where
  toLinearMap := Module.Dual.eval ℤ ℤ
  root := Function.Embedding.ofIsEmpty
  coroot := Function.Embedding.ofIsEmpty
  root_coroot_two i := i.elim
  reflectionPerm i := i.elim
  reflectionPerm_root i := i.elim
  reflectionPerm_coroot i := i.elim

/-- `A(ℚ) = Hom(ℤ, ℚˣ) → GL_1(ℚ) = ℚˣ`, `a ↦ a(1)`. -/
def gl1TorusIncl : (Multiplicative ℤ →* ℚˣ) →* ℚˣ where
  toFun a := a (.ofAdd 1)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- `K = ℤ_(p)ˣ = {x ∈ ℚˣ | v_p(x) = 1}`. -/
def gl1Integral (p : ℕ) [Fact p.Prime] : Subgroup ℚˣ where
  carrier := {x | Rat.padicValuation p (x : ℚ) = 1}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Units.val_mul, map_mul] at ha hb ⊢
    rw [ha, hb, one_mul]
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq, Units.val_inv_eq_inv_val, map_inv₀] at ha ⊢
    rw [ha, inv_one]

/-- `x ↦ v_p(x)` on `ℚˣ`. -/
def ratVal (p : ℕ) [Fact p.Prime] : ℚˣ →* Multiplicative ℤ where
  toFun x := .ofAdd (padicValRat p x)
  map_one' := by simp
  map_mul' x y := by
    rw [Units.val_mul, padicValRat.mul x.ne_zero y.ne_zero, ofAdd_add]

/-- `-log v(x) = v_p(x)` for Mathlib's `v(p) = exp (-1)`. -/
theorem neg_log_padicValuation (p : ℕ) [Fact p.Prime] (x : ℚˣ) :
    -WithZero.log (Rat.padicValuation p (x : ℚ)) = padicValRat p x := by
  change -WithZero.log (if (x : ℚ) = 0 then 0 else WithZero.exp (-padicValRat p x)) = _
  rw [if_neg x.ne_zero, WithZero.log_exp, neg_neg]

/-- Test (`GL_1` case of `H_G(g) = val(det g)`): over `ℚ` with the `p`-adic valuation and
`K = ℤ_(p)ˣ`, `g ↦ [v_p(g) · id]` is a Kottwitz homomorphism; `Λ_G = X_*(A) = ℤ^∨ ≅ ℤ`.
Catalogue: nt-def-the-homomorphism-h-g-g-g. -/
theorem kottwitzHom_gl1 (p : ℕ) [Fact p.Prime] :
    ∃ H : gl1'.KottwitzHom (Rat.padicValuation p) ℚˣ (gl1Integral p) gl1TorusIncl,
      ∀ g : ℚˣ, H.toMonoidHom g =
        .ofAdd (Submodule.Quotient.mk (padicValRat p (g : ℚ) • LinearMap.id)) := by
  let L : Multiplicative ℤ →* Multiplicative gl1'.CorootQuotient :=
    AddMonoidHom.toMultiplicative
      (((gl1'.corootSpan ℤ).mkQ.toAddMonoidHom).comp (AddMonoidHom.toIntLinearMap
        (AddMonoidHom.id ℤ) |>.smulRight (LinearMap.id : Module.Dual ℤ ℤ)).toAddMonoidHom)
  refine ⟨{ toMonoidHom := L.comp (ratVal p), apply_torus := fun a => ?_, le_ker := ?_ },
    fun g => rfl⟩
  · have key : gl1'.torusOrd (Rat.padicValuation p) a =
        padicValRat p (a (.ofAdd 1) : ℚ) • LinearMap.id := by
      rw [torusOrd, LinearEquiv.symm_apply_eq]
      apply LinearMap.ext_ring
      refine (neg_log_padicValuation p _).trans ?_
      simp [gl1']
    rw [key]
    rfl
  · intro x hx
    have h2 : padicValRat p (x : ℚ) = 0 := by
      rw [← neg_log_padicValuation, show Rat.padicValuation p (x : ℚ) = 1 from hx,
        WithZero.log_one, neg_zero]
    rw [MonoidHom.mem_ker]
    change Multiplicative.ofAdd
      (Submodule.Quotient.mk (padicValRat p (x : ℚ) • LinearMap.id) : gl1'.CorootQuotient) = 1
    rw [h2, zero_smul, Submodule.Quotient.mk_zero, ofAdd_zero]

/-- Characterisation (uniqueness): if `G` is generated by `K` and `A(F)` (as the Cartan
decomposition `G = K A K` gives), two Kottwitz homomorphisms agree.
Catalogue: nt-def-the-homomorphism-h-g-g-g. -/
theorem kottwitzHom_unique {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (P : RootDatum ι X Y) {F : Type*} [Field F] (v : Valuation F ℤᵐ⁰) {G : Type*} [Group G]
    {K : Subgroup G} {i : (Multiplicative X →* Fˣ) →* G}
    (hKA : Subgroup.closure ((K : Set G) ∪ Set.range i) = ⊤) (H₁ H₂ : P.KottwitzHom v G K i) :
    H₁.toMonoidHom = H₂.toMonoidHom :=
  MonoidHom.eq_of_eqOn_dense hKA (by
    rintro g (hg | ⟨a, rfl⟩)
    · exact (MonoidHom.mem_ker.mp (H₁.le_ker hg)).trans (MonoidHom.mem_ker.mp (H₂.le_ker hg)).symm
    · exact (H₁.apply_torus a).trans (H₂.apply_torus a).symm)

/-- `A(F) = Hom(ℤ, Fˣ) → GL_1(F) = Fˣ`, `a ↦ a(1)`. -/
def gl1TorusInclOf (F : Type*) [Field F] : (Multiplicative ℤ →* Fˣ) →* Fˣ where
  toFun a := a (.ofAdd 1)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- `K = {x ∈ Fˣ | v(x) = 1}`, the units of the valuation ring of `v`. -/
def unitsValOne {F : Type*} [Field F] (v : Valuation F ℤᵐ⁰) : Subgroup Fˣ where
  carrier := {x | v (x : F) = 1}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Units.val_mul, map_mul] at ha hb ⊢
    rw [ha, hb, one_mul]
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq, Units.val_inv_eq_inv_val, map_inv₀] at ha ⊢
    rw [ha, inv_one]

/-- `val = -log ∘ v : Fˣ → ℤ`. -/
def unitsVal {F : Type*} [Field F] (v : Valuation F ℤᵐ⁰) : Fˣ →* Multiplicative ℤ where
  toFun x := .ofAdd (-WithZero.log (v (x : F)))
  map_one' := by simp
  map_mul' x y := by
    rw [Units.val_mul, map_mul, WithZero.log_mul ((v.ne_zero_iff).mpr x.ne_zero)
      ((v.ne_zero_iff).mpr y.ne_zero), neg_add, ofAdd_add]

/-- `H_G(x) = [val(x) · id] ∈ Λ_G = X_*(A) = ℤ^∨` for `GL_1(F)` over a field `F` with a
valuation `v : F → ℤᵐ⁰` and `K = {v = 1}`: the `GL_1` case of `H_G = val ∘ det` (helper for the
model below). -/
def kottwitzHomGL1 {F : Type*} [Field F] (v : Valuation F ℤᵐ⁰) :
    gl1'.KottwitzHom v Fˣ (unitsValOne v) (gl1TorusInclOf F) where
  toMonoidHom := (AddMonoidHom.toMultiplicative
      (((gl1'.corootSpan ℤ).mkQ.toAddMonoidHom).comp (AddMonoidHom.toIntLinearMap
        (AddMonoidHom.id ℤ) |>.smulRight (LinearMap.id : Module.Dual ℤ ℤ)).toAddMonoidHom)).comp
    (unitsVal v)
  apply_torus a := by
    have key : gl1'.torusOrd v a =
        (-WithZero.log (v (a (.ofAdd 1) : F))) • LinearMap.id := by
      rw [torusOrd, LinearEquiv.symm_apply_eq]
      apply LinearMap.ext_ring
      simp [gl1']
    rw [key]
    rfl
  le_ker x hx := by
    rw [MonoidHom.mem_ker]
    change Multiplicative.ofAdd (Submodule.Quotient.mk
      ((-WithZero.log (v (x : F))) • LinearMap.id) : gl1'.CorootQuotient) = 1
    rw [show v (x : F) = 1 from hx, WithZero.log_one, neg_zero, zero_smul,
      Submodule.Quotient.mk_zero, ofAdd_zero]

/-- Genuine instance: Kottwitz's `H_G` for `G = GL_1` over the `2`-adic field `F = ℚ_2`
(`v(2) = exp (-1)`), `K = GL_1(ℤ_2) = ℤ_2ˣ = {v = 1}`, `A = G` with `X_*(A) = ℤ^∨`, no roots, so
`Λ_G = X_*(A) ≅ ℤ` and `H_G(x) = [val_2(x) · id]`: the source's `H_G = val ∘ det` for `n = 1`.
See more: clay-harmonic-analysis-trace-formula, §4.5, unnumbered (4.5.1).
Catalogue: nt-def-the-homomorphism-h-g-g-g. -/
def kottwitzHomGL1Q2 :
    gl1'.KottwitzHom (Padic.mulValuation (p := 2)) ℚ_[2]ˣ
      (unitsValOne (Padic.mulValuation (p := 2))) (gl1TorusInclOf ℚ_[2]) :=
  kottwitzHomGL1 _

/-- Check on the model: `H_G(2) = [1 · id]`, the generator of `Λ_G ≅ ℤ` (`val_2(2) = 1`). -/
theorem kottwitzHomGL1Q2_two :
    kottwitzHomGL1Q2.toMonoidHom (Units.mk0 (2 : ℚ_[2]) two_ne_zero) =
      .ofAdd (Submodule.Quotient.mk ((1 : ℤ) • LinearMap.id)) := by
  change Multiplicative.ofAdd (Submodule.Quotient.mk
    ((-WithZero.log (Padic.mulValuation (2 : ℚ_[2]))) • LinearMap.id) : gl1'.CorootQuotient) = _
  have hv : Padic.mulValuation (2 : ℚ_[2]) = WithZero.exp (-1) := by
    have h := Padic.valuation_p (p := 2)
    rw [Nat.cast_ofNat] at h
    classical
    change (if (2 : ℚ_[2]) = 0 then 0 else WithZero.exp (-(2 : ℚ_[2]).valuation)) = _
    rw [if_neg two_ne_zero, h]
  rw [hv, WithZero.log_exp, neg_neg]

/-- `e_0^* − e_1^*`. -/
def gl2Alpha : Module.Dual ℤ (Fin 2 → ℤ) :=
  LinearMap.proj (R := ℤ) (φ := fun _ : Fin 2 => ℤ) 0 - LinearMap.proj 1

/-- The roots `±(e_0^* − e_1^*)` of `GL_2` in `X^*(A) = Hom(ℤ², ℤ)`. -/
def gl2Root : Bool ↪ Module.Dual ℤ (Fin 2 → ℤ) :=
  ⟨fun b => if b then gl2Alpha else -gl2Alpha, by
    intro a b h
    have key : ∀ c : Bool, (if c then gl2Alpha else -gl2Alpha) (Pi.single 0 1) =
        if c then 1 else -1 := by
      intro c; cases c <;> simp [gl2Alpha]
    have := congrArg (fun φ : Module.Dual ℤ (Fin 2 → ℤ) => φ (Pi.single 0 1)) h
    simp only [key] at this
    cases a <;> cases b <;> simp_all⟩

/-- `e_0 − e_1`. -/
def gl2AlphaCheck : Fin 2 → ℤ := Pi.single 0 1 - Pi.single 1 1

/-- The coroots `±(e_0 − e_1)` of `GL_2` in `X_*(A) = ℤ²`. -/
def gl2Coroot : Bool ↪ (Fin 2 → ℤ) :=
  ⟨fun b => if b then gl2AlphaCheck else -gl2AlphaCheck, by
    intro a b h
    have h0 := congrFun h 0
    cases a <;> cases b <;> simp [gl2AlphaCheck] at h0 ⊢⟩

/-- The root datum of `GL_2`: `X^*(A) = Hom(ℤ², ℤ)`, `X_*(A) = ℤ²`, roots `±(e_0^* − e_1^*)`,
coroots `±(e_0 − e_1)`, each reflection swapping the two. -/
def gl2 : RootDatum Bool (Module.Dual ℤ (Fin 2 → ℤ)) (Fin 2 → ℤ) where
  toLinearMap := LinearMap.id
  root := gl2Root
  coroot := gl2Coroot
  root_coroot_two i := by cases i <;> simp [gl2Root, gl2Coroot, gl2Alpha, gl2AlphaCheck]
  reflectionPerm _ := ⟨(!·), (!·), fun b => by cases b <;> rfl, fun b => by cases b <;> rfl⟩
  reflectionPerm_root i j := by
    cases i <;> cases j <;> (apply LinearMap.pi_ext'; intro k; ext; fin_cases k <;>
      simp [gl2Root, gl2Coroot, gl2Alpha, gl2AlphaCheck])
  reflectionPerm_coroot i j := by
    cases i <;> cases j <;> (funext k; fin_cases k <;>
      simp [gl2Root, gl2Coroot, gl2Alpha, gl2AlphaCheck])

/-- The coordinate character `e_j^* ∈ X^*(A)`. -/
abbrev gl2Coord (j : Fin 2) : Module.Dual ℤ (Fin 2 → ℤ) := LinearMap.proj j

/-- `A(F) = Hom(X^*(A), Fˣ) → GL_2(F)`, `a ↦ diag(a(e_0^*), a(e_1^*))`. -/
def gl2TorusIncl (F : Type*) [Field F] :
    (Multiplicative (Module.Dual ℤ (Fin 2 → ℤ)) →* Fˣ) →* GL (Fin 2) F where
  toFun a := ⟨Matrix.diagonal fun j => (a (.ofAdd (gl2Coord j)) : F),
    Matrix.diagonal fun j => ((a (.ofAdd (gl2Coord j)))⁻¹ : Fˣ), by simp, by simp⟩
  map_one' := Units.ext (by simp)
  map_mul' a b := Units.ext (by simp [Matrix.diagonal_mul_diagonal])

/-- Entrywise integrality is closed under products. -/
theorem gl2_integral_mul {F : Type*} [Field F] (v : Valuation F ℤᵐ⁰)
    {A B : Matrix (Fin 2) (Fin 2) F} (hA : ∀ j l, v (A j l) ≤ 1) (hB : ∀ j l, v (B j l) ≤ 1) :
    ∀ j l, v ((A * B) j l) ≤ 1 := fun j l => by
  rw [Matrix.mul_apply]
  exact v.map_sum_le fun k _ => by rw [map_mul]; exact mul_le_one' (hA j k) (hB k l)

/-- `K = GL_2(O)`: the `g` with `g` and `g⁻¹` entrywise integral. -/
def gl2Integral {F : Type*} [Field F] (v : Valuation F ℤᵐ⁰) : Subgroup (GL (Fin 2) F) where
  carrier := {g | (∀ j l, v ((g : Matrix (Fin 2) (Fin 2) F) j l) ≤ 1) ∧
    ∀ j l, v (((g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) j l) ≤ 1}
  one_mem' := by
    have h : ∀ j l, v ((1 : Matrix (Fin 2) (Fin 2) F) j l) ≤ 1 := fun j l => by
      rw [Matrix.one_apply]; split_ifs <;> simp
    exact ⟨h, by simp [h]⟩
  mul_mem' {g h} hg hh := ⟨by rw [Units.val_mul]; exact gl2_integral_mul v hg.1 hh.1,
    by rw [mul_inv_rev, Units.val_mul]; exact gl2_integral_mul v hh.2 hg.2⟩
  inv_mem' {g} hg := ⟨hg.2, by simpa using hg.1⟩

/-- On `GL_2(O)`, `v(det g) = 1`. -/
theorem gl2_v_det_eq_one {F : Type*} [Field F] (v : Valuation F ℤᵐ⁰) {g : GL (Fin 2) F}
    (hg : g ∈ gl2Integral v) : v (Matrix.GeneralLinearGroup.det g : F) = 1 := by
  have hdet : ∀ A : Matrix (Fin 2) (Fin 2) F, (∀ j l, v (A j l) ≤ 1) → v A.det ≤ 1 :=
    fun A hA => by
      rw [Matrix.det_fin_two]
      refine (v.map_sub _ _).trans (max_le ?_ ?_) <;> rw [map_mul] <;>
        exact mul_le_one' (hA _ _) (hA _ _)
  have h1 := hdet _ hg.1
  have h2 := hdet _ hg.2
  have hmul : v (Matrix.GeneralLinearGroup.det g : F) *
      v (Matrix.GeneralLinearGroup.det g⁻¹ : F) = 1 := by
    rw [← map_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, map_one]
  simp only [Matrix.GeneralLinearGroup.val_det_apply] at hmul ⊢
  refine le_antisymm h1 ?_
  calc (1 : ℤᵐ⁰) = _ := hmul.symm
    _ ≤ _ := mul_le_of_le_one_right' h2

/-- In `Λ_{GL_2}`, `[y] = [(y_0 + y_1) e_0]`. -/
theorem gl2_mk_eq (y : Fin 2 → ℤ) :
    (Submodule.Quotient.mk y : gl2.CorootQuotient) =
      Submodule.Quotient.mk ((y 0 + y 1) • Pi.single 0 1) := by
  rw [Submodule.Quotient.eq]
  have h : y - (y 0 + y 1) • Pi.single 0 1 = (-y 1) • gl2.coroot true := by
    funext k; fin_cases k <;> simp [gl2, gl2Coroot, gl2AlphaCheck]
  rw [h]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨true, rfl⟩)

/-- The summation map `Λ_{GL_2} → ℤ`, `[y] ↦ y_0 + y_1`. -/
def gl2Sum : gl2.CorootQuotient →ₗ[ℤ] ℤ :=
  (gl2.corootSpan ℤ).liftQ (gl2Coord 0 + gl2Coord 1) (by
    rw [RootPairing.corootSpan, Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    cases b <;> simp [gl2, gl2Coroot, gl2AlphaCheck])

/-- Test (`GL_2` case of `H_G(g) = val(det g)`): for `G = GL_2(F)` over a field with a valuation
`v : F → ℤᵐ⁰`, `A(F) ↪ G` the diagonal torus and `K = GL_2(O)` (`g`, `g⁻¹` entrywise integral),
summing coordinates is an isomorphism `Λ_G ≅ ℤ`, and `g ↦ [val(det g) · e_0]` is a Kottwitz
homomorphism whose class sums to `val(det g)`, `val = -log ∘ v`.
Catalogue: nt-def-the-homomorphism-h-g-g-g. -/
theorem kottwitzHom_gl2 {F : Type*} [Field F] (v : Valuation F ℤᵐ⁰) :
    Function.Bijective gl2Sum ∧
      ∃ H : gl2.KottwitzHom v (GL (Fin 2) F) (gl2Integral v) (gl2TorusIncl F), ∀ g,
        H.toMonoidHom g = .ofAdd (Submodule.Quotient.mk
          ((-WithZero.log (v (g : Matrix (Fin 2) (Fin 2) F).det)) • Pi.single 0 1)) ∧
        gl2Sum (Multiplicative.toAdd (H.toMonoidHom g)) =
          -WithZero.log (v (g : Matrix (Fin 2) (Fin 2) F).det) := by
  have hsum : ∀ y, gl2Sum (Submodule.Quotient.mk y) = y 0 + y 1 := fun y => by
    simp [gl2Sum]
  refine ⟨⟨(injective_iff_map_eq_zero gl2Sum).2 fun q hq => ?_, fun n =>
    ⟨Submodule.Quotient.mk (n • Pi.single 0 1), by simp [hsum]⟩⟩, ?_⟩
  · obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [hsum] at hq
    rw [gl2_mk_eq, hq, zero_smul, Submodule.Quotient.mk_zero]
  let E : Multiplicative ℤ →* Multiplicative gl2.CorootQuotient :=
    AddMonoidHom.toMultiplicative ((gl2.corootSpan ℤ).mkQ.toAddMonoidHom.comp
      (zmultiplesHom _ (Pi.single 0 1 : Fin 2 → ℤ)))
  refine ⟨⟨E.comp ((unitsVal v).comp Matrix.GeneralLinearGroup.det), fun a => ?_,
    fun x hx => ?_⟩, fun g => ⟨?_, ?_⟩⟩
  · have hy : gl2.torusOrd v a = fun j => -WithZero.log (v (a (.ofAdd (gl2Coord j)) : F)) := by
      funext j
      change gl2.toLinearMap (gl2Coord j) (gl2.torusOrd v a) = _
      unfold torusOrd
      simp
    rw [hy, gl2_mk_eq]
    change Multiplicative.ofAdd (Submodule.Quotient.mk
      ((-WithZero.log (v ((gl2TorusIncl F a : Matrix (Fin 2) (Fin 2) F).det))) •
        Pi.single 0 1)) = _
    congr 3
    change -WithZero.log (v (Matrix.diagonal _).det) = _
    rw [Matrix.det_diagonal, Fin.prod_univ_two, map_mul,
      WithZero.log_mul ((v.ne_zero_iff).mpr (Units.ne_zero _))
        ((v.ne_zero_iff).mpr (Units.ne_zero _)), neg_add]
  · rw [MonoidHom.mem_ker]
    change Multiplicative.ofAdd (Submodule.Quotient.mk
      ((-WithZero.log (v (Matrix.GeneralLinearGroup.det x : F))) • Pi.single 0 1) :
        gl2.CorootQuotient) = 1
    rw [gl2_v_det_eq_one v hx, WithZero.log_one, neg_zero, zero_smul,
      Submodule.Quotient.mk_zero, ofAdd_zero]
  · rfl
  · change gl2Sum (Submodule.Quotient.mk
      ((-WithZero.log (v (Matrix.GeneralLinearGroup.det g : F))) • Pi.single 0 1)) = _
    rw [hsum, Matrix.GeneralLinearGroup.val_det_apply]
    simp

end OrbitalIntegralClassicalExample
