import Canon.RepresentationTheory.GeometricLanglands.AffineHecke.SLinear
import Canon.RepresentationTheory.GeometricLanglands.AffineHecke.SLinear.Sanity
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RepresentationTheory.Rep.Res
import Mathlib.CategoryTheory.Limits.Preserves.Finite


noncomputable section
open CategoryTheory

namespace RT.Witnesses.RepresentationTheory.GeometricLanglands.AffineHecke.SLinear

section HighestWeight

attribute [local instance] LieRing.ofAssociativeRing

variable {K V G : Type*} [Field K] [AddCommGroup V] [Module K V] [Group G]
  (ρ : Representation K G V)

def slV (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    LieSubalgebra K (Module.End K V) :=
  { LinearMap.ker (LinearMap.trace K V) with
    lie_mem' := fun {x y} _ _ => by
      simp [LinearMap.mem_ker, LieRing.of_associative_ring_bracket,
        LinearMap.trace_mul_comm K x y] }

omit [Group G] in
theorem inv_mul_apply' {G : Type*} [Group G] (ρ : Representation K G V) (g : G) (v : V) :
    ρ g⁻¹ (ρ g v) = v := by
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

def adConj (g : G) : slV K V →ₗ[K] slV K V where
  toFun x := ⟨ρ g * x * ρ g⁻¹, by
    show LinearMap.trace K V _ = 0
    rw [LinearMap.trace_mul_comm, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
    exact x.2⟩
  map_add' x y := Subtype.ext (by simp [mul_add, add_mul])
  map_smul' c x := Subtype.ext (by simp)

def adRep : Representation K G (slV K V) where
  toFun := adConj ρ
  map_one' := by ext x : 2; simp [adConj]
  map_mul' g h := by ext x : 2; simp [adConj, mul_assoc]

def lineStab (v₀ : V) : LieSubalgebra K (slV K V) where
  carrier := {x | ∃ c : K, (x : Module.End K V) v₀ = c • v₀}
  add_mem' := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, by simp [LinearMap.add_apply, ha, hb, add_smul]⟩
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by
    rintro r x ⟨a, ha⟩
    exact ⟨r * a, by simp [ha, mul_smul]⟩
  lie_mem' := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨0, ?_⟩
    rw [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket]
    simp [ha, hb, smul_smul, mul_comm]

def lineEigen (v₀ : V) (φ : Module.Dual K V) : lineStab (K := K) v₀ →ₗ[K] K where
  toFun x := φ (((x : slV K V) : Module.End K V) v₀)
  map_add' x y := by simp
  map_smul' c x := by simp

theorem lie_le_ker_lineEigen (v₀ : V) (φ : Module.Dual K V) :
    (⁅(⊤ : LieIdeal K (lineStab (K := K) v₀)), ⊤⁆ : LieIdeal K (lineStab (K := K) v₀)).toSubmodule
      ≤ LinearMap.ker (lineEigen v₀ φ) := by
  rw [LieSubmodule.lieIdeal_oper_eq_linear_span', Submodule.span_le]
  rintro _ ⟨x, -, y, -, rfl⟩
  obtain ⟨a, ha⟩ := x.2
  obtain ⟨b, hb⟩ := y.2
  change φ ((((x : slV K V) : Module.End K V) * (y : slV K V) -
    ((y : slV K V) : Module.End K V) * (x : slV K V)) v₀) = 0
  simp [ha, hb, smul_smul, mul_comm]



abbrev QQ := Fin 2 → ℚ

def hEnd : Module.End ℚ QQ where
  toFun v := ![v 0, -v 1]
  map_add' v w := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c v := by ext i; fin_cases i <;> simp

theorem hEnd_apply (v : QQ) (i : Fin 2) : hEnd v i = ![v 0, -v 1] i := rfl

theorem trace_QQ (f : Module.End ℚ QQ) :
    LinearMap.trace ℚ QQ f = f (Pi.single 0 1) 0 + f (Pi.single 1 1) 1 := by
  rw [LinearMap.trace_eq_matrix_trace ℚ (Pi.basisFun ℚ (Fin 2)), Matrix.trace_fin_two,
    LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
  simp

def hB : lineStab (K := ℚ) (Pi.single 0 1 : QQ) :=
  ⟨⟨hEnd, by
    show LinearMap.trace ℚ QQ hEnd = 0
    rw [trace_QQ]
    simp [hEnd_apply]⟩, by
    show ∃ c : ℚ, hEnd (Pi.single 0 1) = c • (Pi.single 0 1 : QQ)
    exact ⟨1, by ext k; rw [hEnd_apply]; fin_cases k <;> simp⟩⟩

theorem sl2_ker_le :
    LinearMap.ker (lineEigen (Pi.single 0 1 : QQ) (LinearMap.proj 0)) ≤
      (⁅(⊤ : LieIdeal ℚ (lineStab (K := ℚ) (Pi.single 0 1 : QQ))), ⊤⁆ :
        LieIdeal ℚ (lineStab (K := ℚ) (Pi.single 0 1 : QQ))).toSubmodule := by
  intro x hx
  obtain ⟨c, hc⟩ := x.2
  have hx' : ((x : slV ℚ QQ) : Module.End ℚ QQ) (Pi.single 0 1) 0 = 0 := hx
  have hc0 : c = 0 := by simpa [hc] using hx'
  have he : ((x : slV ℚ QQ) : Module.End ℚ QQ) (Pi.single 0 1) = 0 := by
    rw [hc, hc0, zero_smul]
  have htr : ((x : slV ℚ QQ) : Module.End ℚ QQ) (Pi.single 1 1) 1 = 0 := by
    have h := (x : slV ℚ QQ).2
    change LinearMap.trace ℚ QQ _ = 0 at h
    rwa [trace_QQ, he, Pi.zero_apply, zero_add] at h
  have hx2 : x = ⁅(1 / 2 : ℚ) • hB, x⁆ := by
    apply Subtype.ext
    apply Subtype.ext
    rw [LieSubalgebra.coe_bracket, LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket]
    ext i j
    have hs1 : hEnd (Pi.single 1 1) = -Pi.single 1 1 := by
      ext k; rw [hEnd_apply]; fin_cases k <;> simp
    have hs0 : hEnd (Pi.single 0 1) = Pi.single 0 1 := by
      ext k; rw [hEnd_apply]; fin_cases k <;> simp
    have hBc : ((hB : slV ℚ QQ) : Module.End ℚ QQ) = hEnd := rfl
    fin_cases i <;> fin_cases j <;>
      simp [Module.End.mul_apply, hBc, hs0, hs1, he, htr, hEnd_apply] <;> ring
  rw [hx2]
  exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)

def sl2Rep : Representation ℚ (Matrix.SpecialLinearGroup (Fin 2) ℚ) QQ :=
  LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp Matrix.SpecialLinearGroup.toLin'

theorem sl2_lineEigen_surjective :
    Function.Surjective (lineEigen (K := ℚ) (Pi.single 0 1 : QQ) (LinearMap.proj 0)) :=
  fun s => ⟨s • hB, by
    change (s • hEnd) (Pi.single 0 1) 0 = s
    simp [hEnd_apply]⟩

end HighestWeight

open CategoryTheory.SLinearSanity LieModule.SLinearSanity

theorem affineCone_univ_QQ :
    Projectivization.affineCone ℚ (Set.univ : Set (Projectivization ℚ QQ)) = Set.univ :=
  zariskiClosure_eq_univ_of_ne_zero _ (fun _ hw => ⟨hw, Set.mem_univ _⟩) (Pi.single 0 1)
    (by simp)

/-- Stated for `Set.univ`. -/
theorem e₁_mem_affineCone :
    (Pi.single 0 1 : QQ) ∈
      Projectivization.affineCone ℚ (Set.univ : Set (Projectivization ℚ QQ)) := by
  rw [affineCone_univ_QQ]
  exact Set.mem_univ _

section Serre

universe u

open MonoidalCategory MonoidalLeftAction Limits

variable {K : Type u} [Field K] {H W : Type u} [Group H] [AddCommGroup W] [Module K W]
  [FiniteDimensional K W]

def coneStab (ρ : Representation K H W) (w : W) : Subgroup (H × Kˣ) where
  carrier := {p | ρ p.1 w = (p.2 : K) • w}
  mul_mem' := by
    rintro ⟨h, c⟩ ⟨h', c'⟩ (hp : ρ h w = (c : K) • w) (hq : ρ h' w = (c' : K) • w)
    show ρ (h * h') w = ((c * c' : Kˣ) : K) • w
    rw [map_mul, Module.End.mul_apply, hq, map_smul, hp, smul_smul, Units.val_mul, mul_comm]
  one_mem' := by simp
  inv_mem' := by
    rintro ⟨h, c⟩ (hp : ρ h w = (c : K) • w)
    show ρ h⁻¹ w = ((c⁻¹ : Kˣ) : K) • w
    have := congrArg (fun v => ((c⁻¹ : Kˣ) : K) • ρ h⁻¹ v) hp
    simp only [inv_mul_apply', map_smul, smul_smul, Units.inv_mul, one_smul] at this
    exact this.symm

/-- Evaluation at `w` is invariant under the stabiliser of `w` in `H × Kˣ`. -/
theorem eval_invariant (ρ : Representation K H W) (w : W) (h : H) (c : Kˣ)
    (hp : ρ h w = (c : K) • w) (f : Module.Dual K W) :
    (((c : K) • ρ.dual h) f) w = f w := by
  have hinv : ρ h⁻¹ w = ((c⁻¹ : Kˣ) : K) • w := by
    have := congrArg (fun v => ((c⁻¹ : Kˣ) : K) • ρ h⁻¹ v) hp
    simp only [inv_mul_apply', map_smul, smul_smul, Units.inv_mul, one_smul] at this
    exact this.symm
  simp [Representation.dual_apply, Module.Dual.transpose_apply, hinv]

end Serre

end RT.Witnesses.RepresentationTheory.GeometricLanglands.AffineHecke.SLinear
