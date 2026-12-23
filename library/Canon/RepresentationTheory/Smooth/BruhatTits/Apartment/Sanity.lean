import Canon.RepresentationTheory.Smooth.BruhatTits.Apartment
import Canon.AlgebraicGeometry.Group.Affine.Examples
import Canon.AlgebraicGeometry.Group.Linear.Reductive.Sanity
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Canon.Aliases.RingB

universe u

open CategoryTheory AlgebraicGeometry.AffineGroupScheme
open AlgebraicGeometry.AffineGroupScheme.Example
open AlgebraicGeometry.AffineGroupScheme.ReductiveExample

noncomputable section

namespace BruhatTits.ApartmentSanity

section Apartment

variable {k : Type u} [CommRing k]

/-- Degenerate case: the apartment of the rank-zero split torus `𝔾_m^0` is a point.
Catalogue: nt-def-apartment-bruhat-tits-building. -/
theorem subsingleton_apartment_splitTorus_zero : Subsingleton (Apartment (splitTorus k 0)) := by
  have : Subsingleton (CocharacterLattice (splitTorus k 0)) :=
    ⟨fun _ _ => Additive.toMul.injective <| Subtype.ext <| funext fun R => MonoidHom.ext fun _ =>
      Subsingleton.elim (α := Fin 0 → (R : Type u)ˣ) _ _⟩
  have h : ∀ z : Apartment (splitTorus k 0), z = 0 := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul r p => rw [Subsingleton.elim p 0, TensorProduct.tmul_zero]
    | add a b ha hb => rw [ha, hb, add_zero]
  exact ⟨fun a b => (h a).trans (h b).symm⟩

/-- The unit `2 ∈ ℚˣ`. -/
def twoUnit : ℚˣ := Units.mk0 2 two_ne_zero

/-- The identity cocharacter `t ↦ t` of `𝔾_m` over `ℚ`. -/
def idCocharacter : CocharacterLattice (multiplicativeGroup ℚ) :=
  Additive.ofMul ⟨fun R => ((𝟙 (multiplicativeGroup ℚ) : multiplicativeGroup ℚ ⟶ _).app R).hom,
    fun _ _ _ _ => rfl⟩

/-- `λ ↦ v₂(λ(2))`, a homomorphism `X_*(𝔾_m) → ℤ` over `ℚ`. -/
def valAtTwo : CocharacterLattice (multiplicativeGroup ℚ) →+ ℤ where
  toFun f := padicValRat 2 (Units.val (α := ℚ) ((Additive.toMul f).1 (.of ℚ ℚ) twoUnit))
  map_zero' := padicValRat.one
  map_add' _ _ := padicValRat.mul (Units.ne_zero (M₀ := ℚ) _) (Units.ne_zero (M₀ := ℚ) _)

/-- The apartment of `𝔾_m` over `ℚ` is not a point: `1 ⊗ id ≠ 0` (it is the line `ℝ`).
Catalogue: nt-def-apartment-bruhat-tits-building. -/
theorem one_tmul_idCocharacter_ne_zero :
    (TensorProduct.tmul ℤ (1 : ℝ) idCocharacter : Apartment (multiplicativeGroup ℚ)) ≠ 0 := by
  intro h
  have h1 := congrArg (TensorProduct.lift ((LinearMap.mul ℤ ℝ).compl₂
    ((Int.castAddHom ℝ).toIntLinearMap ∘ₗ valAtTwo.toIntLinearMap))) h
  rw [TensorProduct.lift.tmul, map_zero] at h1
  have h2 : valAtTwo idCocharacter = 1 := by
    change padicValRat 2 (2 : ℚ) = 1
    simpa using padicValRat.self (p := 2) one_lt_two
  simp [h2] at h1

end Apartment

/-- Degenerate case: the trivial group has no roots (its Lie algebra is `0`).
Catalogue: nt-def-relative-root-system. -/
theorem relativeRoots_trivialGroup : relativeRoots (𝟙 (trivialGroup ℚ)) = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨_, X, hX, _⟩ => hX <| by
    have : Subsingleton ((trivialGroup ℚ).obj (.of ℚ (DualNumber ℚ))) :=
      inferInstanceAs (Subsingleton PUnit)
    exact Subtype.ext (Subsingleton.elim _ _)

/-- `Φ(𝔾_m, 𝔾_m) = ∅` over `ℚ`: a torus acts trivially on its Lie algebra, and `c • X = X` with
`c ≠ 1` forces `X = 0` (`X = 1 + bε`, `c • X = 1 + cbε`).
Catalogue: nt-def-relative-root-system. -/
theorem relativeRoots_multiplicativeGroup : relativeRoots (𝟙 (multiplicativeGroup ℚ)) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun χ ⟨⟨a, ha⟩, X, hX, hχ⟩ => hX ?_
  set c : ℚ := Units.val (α := ℚ) ((χ.app (.of ℚ ℚ)).hom a)
  have hc : c ≠ 1 := fun h => ha (Units.ext (α := ℚ) h)
  have key : ∀ g y : (DualNumber ℚ)ˣ, g * y * g⁻¹ = y := fun g y => by
    rw [mul_comm g y, mul_inv_cancel_right]
  have h : (X.1 : (DualNumber ℚ)ˣ) = ((c • X).1 : (DualNumber ℚ)ˣ) := (key _ _).symm.trans (hχ a)
  have hs : TrivSqZeroExt.snd (Units.val (α := DualNumber ℚ) X.1) =
      c * TrivSqZeroExt.snd (Units.val (α := DualNumber ℚ) X.1) := by
    have := (congrArg (fun u : (DualNumber ℚ)ˣ => TrivSqZeroExt.snd (u : DualNumber ℚ)) h).trans
      (TrivSqZeroExt.snd_map _ _)
    simpa only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul] using this
  have hf : TrivSqZeroExt.fst (Units.val (α := DualNumber ℚ) X.1) = 1 :=
    congrArg (fun u : ℚˣ => (u : ℚ)) (MonoidHom.mem_ker.mp X.2)
  have hs0 : TrivSqZeroExt.snd (Units.val (α := DualNumber ℚ) X.1) = 0 := by
    have h0 : (c - 1) * TrivSqZeroExt.snd (Units.val (α := DualNumber ℚ) X.1) = 0 := by
      rw [sub_mul, one_mul, ← hs, sub_self]
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hc)
  apply Subtype.ext
  change (X.1 : (DualNumber ℚ)ˣ) = 1
  exact Units.ext (TrivSqZeroExt.ext (hf.trans TrivSqZeroExt.fst_one.symm)
    (hs0.trans TrivSqZeroExt.snd_one.symm))

/-- The diagonal torus `𝔾_m^2 → GL_2` over `ℚ`, `(a₁, a₂) ↦ diag(a₁, a₂)`. -/
def diagTwo : splitTorus ℚ 2 ⟶ generalLinear ℚ 2 where
  app R := GrpCat.ofHom ((Units.map (Matrix.diagonalRingHom (Fin 2) R).toMonoidHom).comp
    (MulEquiv.piUnits (M := fun _ : Fin 2 => (R : Type))).symm.toMonoidHom)
  naturality R S φ := GrpCat.hom_ext <| MonoidHom.ext fun a => Units.ext <| by
    ext i j
    change Matrix.diagonal (fun l => ((Units.map (φ.hom : R →* S) (a l) : Sˣ) : S)) i j =
      φ.hom (Matrix.diagonal (fun l => ((a l : Rˣ) : R)) i j)
    by_cases h : i = j
    · subst h; simp
    · simp [Matrix.diagonal_apply_ne _ h]

/-- The character `a ↦ a₁ a₂⁻¹` of `𝔾_m^2` over `ℚ`. -/
def charTwo : splitTorus ℚ 2 ⟶ multiplicativeGroup ℚ where
  app R := GrpCat.ofHom (Pi.evalMonoidHom (fun _ : Fin 2 => (R : Type)ˣ) 0 /
    Pi.evalMonoidHom (fun _ : Fin 2 => (R : Type)ˣ) 1)
  naturality R S φ := GrpCat.hom_ext <| MonoidHom.ext fun a => by
    change Units.map (φ.hom : R →* S) (a 0) / Units.map (φ.hom : R →* S) (a 1) =
      Units.map (φ.hom : R →* S) (a 0 / a 1)
    rw [map_div]

/-- `1 + bε E₁₂ ∈ GL_2(ℚ[ε])`. -/
def unipotentEps (b : ℚ) : (generalLinear ℚ 2).obj (.of ℚ (DualNumber ℚ)) :=
  ⟨!![1, TrivSqZeroExt.inr b; 0, 1], !![1, -TrivSqZeroExt.inr b; 0, 1],
    by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩

/-- `1 + bε E₁₂` lies in `Lie(GL_2) = ker(GL_2(ℚ[ε]) → GL_2(ℚ))`. -/
theorem unipotentEps_mem_lieAlgebra (b : ℚ) :
    unipotentEps b ∈ lieAlgebra (generalLinear ℚ 2) := by
  refine MonoidHom.mem_ker.mpr (Units.ext ?_)
  change (!![1, TrivSqZeroExt.inr b; 0, 1] : Matrix (Fin 2) (Fin 2) (DualNumber ℚ)).map
    (TrivSqZeroExt.fstHom ℚ ℚ ℚ) = 1
  rw [Matrix.one_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The relative roots are not always empty: `a ↦ a₁ a₂⁻¹` is a root of the diagonal torus of
`GL_2` over `ℚ`, with eigenvector `X = 1 + εE₁₂`
(`diag(a₁, a₂) X diag(a₁, a₂)⁻¹ = 1 + (a₁/a₂)εE₁₂ = (a₁/a₂) • X`).
Catalogue: nt-def-relative-root-system. -/
theorem charTwo_mem_relativeRoots_diagTwo : charTwo ∈ relativeRoots diagTwo := by
  refine ⟨⟨![twoUnit, 1], ?_⟩, ⟨unipotentEps 1, unipotentEps_mem_lieAlgebra 1⟩, ?_, fun a => ?_⟩
  · intro h
    have := congrArg (fun u : ℚˣ => (u : ℚ)) h
    change ((twoUnit / 1 : ℚˣ) : ℚ) = 1 at this
    norm_num [twoUnit] at this
  · intro h
    have := congrArg (fun x : lieAlgebra (generalLinear ℚ 2) =>
      TrivSqZeroExt.snd (Units.val (α := Matrix (Fin 2) (Fin 2) (DualNumber ℚ)) x.1 0 1)) h
    change (1 : ℚ) = TrivSqZeroExt.snd ((1 : Matrix (Fin 2) (Fin 2) (DualNumber ℚ)) 0 1) at this
    simp at this
  · apply Units.ext
    rw [← map_inv, ← map_inv]
    change (Matrix.diagonal fun i => ((a i : ℚˣ) : ℚ)).map (algebraMap ℚ (DualNumber ℚ)) *
        !![1, TrivSqZeroExt.inr 1; 0, 1] *
        (Matrix.diagonal fun i => ((a⁻¹ i : ℚˣ) : ℚ)).map (algebraMap ℚ (DualNumber ℚ)) =
      (!![1, TrivSqZeroExt.inr 1; 0, 1] : Matrix (Fin 2) (Fin 2) (DualNumber ℚ)).map
        (TrivSqZeroExt.map ((((a 0 / a 1 : ℚˣ) : ℚ)) • LinearMap.id (M := ℚ)))
    have ha (i : Fin 2) : ((a⁻¹ i : ℚˣ) : ℚ) = ((a i : ℚˣ) : ℚ)⁻¹ :=
      Units.val_inv_eq_inv_val (a i)
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.diagonal_apply, ha]
    all_goals (ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl, div_eq_mul_inv])

/-- `charTwo` read in `X^*(𝔾_m^2) = characterGroup (splitTorus ℚ 2)` is still `a ↦ a₁ a₂⁻¹`: at
`(2, 1)` it takes the value `2`.
Catalogue: nt-def-relative-root-system. -/
theorem toCharacterGroup_charTwo_apply :
    (toCharacterGroup charTwo).1 (.of ℚ ℚ) ![twoUnit, 1] = twoUnit :=
  div_one twoUnit

/-- The 2-adic valuation `v₂ : ℚˣ → ℤ`, written multiplicatively, normalised at `2`. -/
def valTwo : ℚˣ →* Multiplicative ℤ where
  toFun u := Multiplicative.ofAdd (padicValRat 2 (u : ℚ))
  map_one' := by simp
  map_mul' a b := by
    rw [Units.val_mul, padicValRat.mul (Units.ne_zero (M₀ := ℚ) a) (Units.ne_zero (M₀ := ℚ) b)]
    rfl

/-- `v₂` is normalised at `ϖ = 2`: `v₂(2) = 1`. -/
theorem valTwo_twoUnit : valTwo twoUnit = Multiplicative.ofAdd 1 :=
  congrArg Multiplicative.ofAdd (by simpa [twoUnit] using padicValRat.self (p := 2) one_lt_two)

/-- The cocharacter `t ↦ t` in the coordinate `i` of `𝔾_m^2` over `ℚ`: `t ↦ (t, 1)` for `i = 0`,
`t ↦ (1, t)` for `i = 1`. -/
def coordCocharacter (i : Fin 2) : CocharacterLattice (splitTorus ℚ 2) :=
  Additive.ofMul ⟨fun R => MonoidHom.mulSingle (fun _ : Fin 2 => (R : Type)ˣ) i,
    fun R S φ x => funext fun j => by
      change Pi.mulSingle (M := fun _ : Fin 2 => (S : Type)ˣ) i
          (Units.map (φ.hom : R →* S) x) j =
        Units.map (φ.hom : R →* S) (Pi.mulSingle (M := fun _ : Fin 2 => (R : Type)ˣ) i x j)
      by_cases h : j = i
      · subst h; simp
      · simp [Pi.mulSingle_eq_of_ne h]⟩

/-- The trivial character `a ↦ 1` of a group functor `A`. -/
def trivialCharacter {k : Type u} [CommRing k] (A : CommAlgCat.{u} k ⥤ GrpCat.{u}) :
    A ⟶ multiplicativeGroup k where
  app _ := GrpCat.ofHom 1
  naturality X Y f := GrpCat.hom_ext <| MonoidHom.ext fun _ =>
    (map_one (Units.map (f.hom : X →* Y))).symm

/-- The root `a ↦ a₁ a₂⁻¹` of `𝔾_m^2` over `ℚ`, read on the apartment through `ν = v₂` and `ϖ = 2`
(normalised, `v₂(2) = 1`), takes the value `1` at `1 ⊗ (t ↦ (t, 1))` (`⟨e₁*, e₁ - e₂⟩ = 1`).
Catalogue: nt-def-affine-root-system. -/
theorem rootFunctional_charTwo_fst :
    rootFunctional valTwo twoUnit valTwo_twoUnit charTwo
      (TensorProduct.tmul ℤ (1 : ℝ) (coordCocharacter 0)) = 1 := by
  rw [rootFunctional, TensorProduct.AlgebraTensorModule.lift_tmul,
    LinearMap.toSpanSingleton_apply, one_smul]
  change ((padicValRat 2 ((twoUnit / 1 : ℚˣ) : ℚ) : ℤ) : ℝ) = 1
  simpa [twoUnit] using padicValRat.self (p := 2) one_lt_two

/-- The same functional (`ν = v₂`, `ϖ = 2`, `v₂(2) = 1`) takes the value `-1` at
`1 ⊗ (t ↦ (1, t))` (`⟨e₂*, e₁ - e₂⟩ = -1`).
Catalogue: nt-def-affine-root-system. -/
theorem rootFunctional_charTwo_snd :
    rootFunctional valTwo twoUnit valTwo_twoUnit charTwo
      (TensorProduct.tmul ℤ (1 : ℝ) (coordCocharacter 1)) = -1 := by
  rw [rootFunctional, TensorProduct.AlgebraTensorModule.lift_tmul,
    LinearMap.toSpanSingleton_apply, one_smul]
  change ((padicValRat 2 ((1 / twoUnit : ℚˣ) : ℚ) : ℤ) : ℝ) = -1
  simpa [twoUnit, padicValRat.inv] using padicValRat.self (p := 2) one_lt_two

/-- Degenerate case: the trivial character gives the zero functional on the apartment, for every
valuation `ν` normalised at every `ϖ` (`ν(ϖ) = 1`).
Catalogue: nt-def-affine-root-system. -/
theorem rootFunctional_trivialCharacter {k : Type u} [CommRing k]
    (A : CommAlgCat.{u} k ⥤ GrpCat.{u}) [∀ R, IsMulCommutative (A.obj R)]
    (ν : kˣ →* Multiplicative ℤ) (ϖ : kˣ) (hν : ν ϖ = Multiplicative.ofAdd 1) :
    rootFunctional ν ϖ hν (trivialCharacter A) = 0 := by
  refine LinearMap.ext fun z => ?_
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul r l =>
    rw [rootFunctional, TensorProduct.AlgebraTensorModule.lift_tmul,
      LinearMap.toSpanSingleton_apply, LinearMap.zero_apply]
    change r • (((Multiplicative.toAdd (ν 1)) : ℤ) : ℝ) = 0
    simp
  | add a b ha hb => simp only [map_add, ha, hb, LinearMap.zero_apply, add_zero]

/-- The roots `A₁ = {±id}` on the apartment `ℝ` of `PGL₂`, i.e. `A₁` in coroot-normalised
coordinates (in the cocharacter coordinate of `SL₂` its roots are `±2·id`). -/
def rootsA1 : Set (Module.Dual ℝ ℝ) := {LinearMap.id, -LinearMap.id}

/-- The affine function `γ + n`. -/
def affRoot (γ : Module.Dual ℝ ℝ) (n : ℤ) : ℝ →ᵃ[ℝ] ℝ :=
  γ.toAffineMap + AffineMap.const ℝ ℝ (n : ℝ)

/-- Evaluation of `γ + n`. -/
theorem affRoot_apply (γ : Module.Dual ℝ ℝ) (n : ℤ) (y : ℝ) : affRoot γ n y = γ y + n := rfl

/-- `id + n` is an affine root of `A₁`. -/
theorem affRoot_id_mem (n : ℤ) : affRoot LinearMap.id n ∈ affineRoots rootsA1 :=
  ⟨_, Or.inl rfl, n, rfl⟩

/-- An affine root of `A₁` is `y ↦ y + n` or `y ↦ -y + n` with `n ∈ ℤ`. -/
theorem affineRoots_A1 {ψ : ℝ →ᵃ[ℝ] ℝ} (hψ : ψ ∈ affineRoots rootsA1) :
    ∃ n : ℤ, (∀ y, ψ y = y + n) ∨ ∀ y, ψ y = -y + n := by
  obtain ⟨γ, hγ, n, rfl⟩ := hψ
  refine ⟨n, ?_⟩
  rcases hγ with rfl | rfl
  · exact Or.inl fun y => rfl
  · exact Or.inr fun y => rfl

/-- `x ↦ x - 1` is an affine root of `A₁`: negative constants occur.
Catalogue: nt-def-affine-root-system. -/
theorem exists_affineRoot_sub_one : ∃ ψ ∈ affineRoots rootsA1, ∀ x : ℝ, ψ x = x - 1 :=
  ⟨_, affRoot_id_mem (-1), fun x => by
    rw [affRoot_apply, LinearMap.id_apply, Int.cast_neg, Int.cast_one, sub_eq_add_neg]⟩

/-- `x ↦ x + 1/2` is not an affine root of `A₁`: the constants are integers.
Catalogue: nt-def-affine-root-system. -/
theorem not_exists_affineRoot_add_half :
    ¬ ∃ ψ ∈ affineRoots rootsA1, ∀ x : ℝ, ψ x = x + 1 / 2 := by
  rintro ⟨ψ, hψ, h⟩
  obtain ⟨n, hn⟩ := affineRoots_A1 hψ
  have h0 : (n : ℝ) = 1 / 2 := by
    rcases hn with hn | hn <;> have := (hn 0).symm.trans (h 0) <;> linarith
  have h2 : ((2 * n : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
  have := Int.cast_injective h2
  omega

/-- Degenerate case: with no roots (a torus) there are no affine roots, `Ψ(∅) = ∅`.
Catalogue: nt-def-affine-root-system. -/
theorem affineRoots_empty {V : Type*} [AddCommGroup V] [Module ℝ V] :
    affineRoots (∅ : Set (Module.Dual ℝ V)) = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨_, hγ, _⟩ => hγ

/-- On `(0, 1)` every affine root of `A₁` has its sign at `1/2` and does not vanish. -/
theorem sign_affineRoot_A1 {ψ : ℝ →ᵃ[ℝ] ℝ} (hψ : ψ ∈ affineRoots rootsA1) {y : ℝ}
    (hy : y ∈ Set.Ioo 0 1) : SignType.sign (ψ y) = SignType.sign (ψ (1 / 2)) ∧ ψ y ≠ 0 := by
  obtain ⟨h0, h1⟩ := hy
  obtain ⟨n, hn | hn⟩ := affineRoots_A1 hψ <;> rw [hn y, hn (1 / 2)]
  · rcases le_or_gt 0 n with h | h
    · have hn' : (0 : ℝ) ≤ n := by exact_mod_cast h
      rw [sign_pos (show (0 : ℝ) < y + n by linarith),
        sign_pos (show (0 : ℝ) < 1 / 2 + n by linarith)]
      exact ⟨rfl, (show (0 : ℝ) < y + n by linarith).ne'⟩
    · have hn' : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      rw [sign_neg (show y + n < (0 : ℝ) by linarith),
        sign_neg (show 1 / 2 + n < (0 : ℝ) by linarith)]
      exact ⟨rfl, (show y + n < (0 : ℝ) by linarith).ne⟩
  · rcases le_or_gt 1 n with h | h
    · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast h
      rw [sign_pos (show (0 : ℝ) < -y + n by linarith),
        sign_pos (show (0 : ℝ) < -(1 / 2) + n by linarith)]
      exact ⟨rfl, (show (0 : ℝ) < -y + n by linarith).ne'⟩
    · have hn' : (n : ℝ) ≤ 0 := by exact_mod_cast (show n ≤ 0 by omega)
      rw [sign_neg (show -y + n < (0 : ℝ) by linarith),
        sign_neg (show -(1 / 2) + n < (0 : ℝ) by linarith)]
      exact ⟨rfl, (show -y + n < (0 : ℝ) by linarith).ne⟩

/-- The open interval `(0, 1)` (between the walls `0` and `1`) is a facet for `A₁`.
Catalogue: nt-def-facet-bruhat-tits-building. -/
theorem isFacet_Ioo : IsFacet rootsA1 (Set.Ioo 0 1) := by
  refine ⟨1 / 2, Set.ext fun y => ?_⟩
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hy ψ hψ
    exact (sign_affineRoot_A1 hψ hy).1
  · intro hy
    have h0 := hy _ (affRoot_id_mem 0)
    have h1 := hy _ (affRoot_id_mem (-1))
    simp only [affRoot_apply, LinearMap.id_apply, Int.cast_zero, add_zero, Int.cast_neg,
      Int.cast_one] at h0 h1
    rw [sign_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h0
    rw [sign_neg (by norm_num : (1 : ℝ) / 2 + -1 < 0)] at h1
    exact ⟨sign_eq_one_iff.mp h0, by linarith [sign_eq_neg_one_iff.mp h1]⟩

/-- The vertex `{0}` (a wall point) is a facet for `A₁`.
Catalogue: nt-def-facet-bruhat-tits-building. -/
theorem isFacet_zero : IsFacet rootsA1 {0} := by
  refine ⟨0, Set.ext fun y => ?_⟩
  simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · rintro rfl ψ _
    rfl
  · intro hy
    have h0 := hy _ (affRoot_id_mem 0)
    simp only [affRoot_apply, LinearMap.id_apply, Int.cast_zero, add_zero, sign_zero] at h0
    exact sign_eq_zero_iff.mp h0

/-- Non-instance: `[0, 1)` is not a facet for `A₁`: it meets both the wall `0` and the open
interval `(0, 1)`.
Catalogue: nt-def-facet-bruhat-tits-building. -/
theorem not_isFacet_Ico : ¬ IsFacet rootsA1 (Set.Ico 0 1) := by
  rintro ⟨x, hx⟩
  have h0 : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  have h1 : (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [hx] at h0 h1
  have e0 := h0 _ (affRoot_id_mem 0)
  have e1 := h1 _ (affRoot_id_mem 0)
  simp only [affRoot_apply, LinearMap.id_apply, Int.cast_zero, add_zero, sign_zero] at e0 e1
  rw [← e0, sign_pos (by norm_num : (0 : ℝ) < 1 / 2)] at e1
  exact absurd e1 (by decide)

/-- The open interval `(0, 1)` is an alcove for `A₁`.
Catalogue: nt-def-alcove-bruhat-tits-building. -/
theorem isAlcove_Ioo : IsAlcove rootsA1 (Set.Ioo 0 1) :=
  ⟨isFacet_Ioo, fun _ hψ _ hy => (sign_affineRoot_A1 hψ hy).2⟩

/-- Non-instance: the vertex `{1}` is a facet but not an alcove (the wall `x - 1 = 0` meets it).
Catalogue: nt-def-alcove-bruhat-tits-building. -/
theorem not_isAlcove_one : ¬ IsAlcove rootsA1 {1} := fun h =>
  h.2 _ (affRoot_id_mem (-1)) 1 rfl (by simp [affRoot_apply])

/-- Degenerate case: with no roots (a torus) the whole apartment is the one alcove.
Catalogue: nt-def-alcove-bruhat-tits-building. -/
theorem isAlcove_univ_empty : IsAlcove (∅ : Set (Module.Dual ℝ ℝ)) Set.univ := by
  refine ⟨⟨0, ?_⟩, ?_⟩
  · rw [affineRoots_empty]
    ext y
    simp
  · rw [affineRoots_empty]
    simp

end BruhatTits.ApartmentSanity

namespace AliasAgreement.RingB
open Polynomial

/-- Agreement with Mathlib, restated from `Canon/Aliases`.
Node: nt-def-residue-field. -/
theorem residueField_agreement (R : Type*) [CommRing R] [IsLocalRing R] :
    Function.Surjective (IsLocalRing.residue R : R → IsLocalRing.ResidueField R) ∧
      RingHom.ker (IsLocalRing.residue R) = IsLocalRing.maximalIdeal R ∧
      ∀ x y : R, IsLocalRing.residue R x = IsLocalRing.residue R y ↔
        x - y ∈ IsLocalRing.maximalIdeal R := by
  first
  | exact Aliases.RingB.residueField_agreement
      (R := R)
  | exact Aliases.RingB.residueField_agreement
      (R := R) ..
  | (apply Aliases.RingB.residueField_agreement <;> assumption)

end AliasAgreement.RingB
