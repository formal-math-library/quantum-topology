/-
The identification of generalised theta functions with vacua, through the loop group.
-/
import Canon.Lemmas.ConformalBlock.Coordinates.LocallyNilpotentExp
import Canon.QuantumRep.SUn.Representation
import Canon.QuantumRep.SUn.Vacua

/-!
# Theta functions and vacua

A product `g` of loops `1 + a sᵐ Eᵢⱼ` glues the trivial bundle off the marked point of the curve
to the trivial bundle on a disc round it, and the same product of exponentials of root loops
takes the highest weight vector of the basic module to a vector `g v`. The identification of
Beauville–Laszlo, Kumar–Narasimhan–Ramanathan and Faltings sends a section `s` of `L ^ k` to the
vacuum that on each `g v` is the value of `s` at the bundle glued by `g`, so that zeros correspond
to zeros. This property fixes it up to a scalar.

## Main definitions

* `QuantumRep.SUn.mirrorMarking`: the marking of the conjugate curve.
* `QuantumRep.SUn.loopOrbitVector`: the vector `g v` of a product of loops.
* `QuantumRep.SUn.IsGluingOf`: the bundle of a representation is the one glued by a product.
* `QuantumRep.SUn.QuantumModuli.IsThetaIdentification`: the identification.
* `QuantumRep.SUn.QuantumModuli.CarriesToWZWFlatSection`: a section goes to a flat one.
-/

noncomputable section

open scoped MatrixGroups Topology
open CFT FlatConnection LieAlgebra UpperHalfPlane

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QuantumRep.SUn

variable {g N : ℕ}

/-- The reflection `z ↦ -z̄` as a matrix. -/
def reflection : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-1, 0; 0, 1]

/-- The reflection is an involution. -/
theorem reflection_mul_self : reflection * reflection = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [reflection, Matrix.mul_apply, Fin.sum_univ_two]

/-- Conjugation by the reflection, an automorphism of `SL(2, ℝ)`. -/
def reflectConj : SL(2, ℝ) →* SL(2, ℝ) where
  toFun a := ⟨reflection * a.1 * reflection, by
    rw [Matrix.det_mul, Matrix.det_mul, a.2, reflection, Matrix.det_fin_two_of]
    norm_num⟩
  map_one' := Subtype.ext <| by simp [reflection_mul_self]
  map_mul' a b := Subtype.ext <| by
    change reflection * (a.1 * b.1) * reflection =
      reflection * a.1 * reflection * (reflection * b.1 * reflection)
    simp only [mul_assoc]
    rw [← mul_assoc reflection reflection, reflection_mul_self, one_mul]

/-- The marking of the conjugate of the curve of `h`: the homomorphism `h` conjugated by the
reflection `z ↦ -z̄`, which fixes `i`.

See more: standard notion (the conjugate Riemann surface of a Fuchsian group)
Convention: the same marking on the surface with the conjugate complex structure, so with the opposite orientation. -/
def mirrorMarking (h : SurfaceGroupExtension g →* SL(2, ℝ)) :
    SurfaceGroupExtension g →* SL(2, ℝ) :=
  reflectConj.comp h

/-- One factor `1 + a sᵐ Eᵢⱼ`, `i ≠ j`, of a product of loops. -/
abbrev RootFactor (N : ℕ) : Type :=
  {p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × ℂ

/-- The loop of a product of factors, a matrix at every non-zero `s`. -/
def loopMatrix : List (RootFactor N) → ℂ → Matrix (Fin N) (Fin N) ℂ
  | [], _ => 1
  | (p, m, a) :: w, s => (1 + Matrix.single p.1.1 p.1.2 (a * s ^ m)) * loopMatrix w s

/-- The vector `g v` of the product `g` of the factors: the product of the exponentials of the
root loops `a tᵐ ⊗ Eᵢⱼ` applied to the highest weight vector. -/
def loopOrbitVector (hN : 2 ≤ N) (K : ℕ) : List (RootFactor N) → vacuumModule hN K
  | [] => slHighestVector hN (vacuumWeight hN K)
  | (p, m, a) :: w =>
    Module.End.locExp
      (a • (vacuumRep hN K).toLieHom
        (AffineLaurent.rootLoop _ _ p.1.1 p.1.2 p.2 m))
      (fun u => by
        obtain ⟨n, hn⟩ := slRep_rootLoop_pow_apply_eq_zero hN (vacuumWeight hN K) _ _ p.2 m u
        exact ⟨n, by rw [smul_pow, LinearMap.smul_apply, hn, smul_zero]⟩)
      (loopOrbitVector hN K w)

/-- On the curve of `h` the bundle of the representation with values `ρ` is the one glued by the
product `w` of loops: a map `A` to `SL(N, ℂ)`, holomorphic off the orbit of `i`, moves by `ρ`
under the generators, and `A(i + s)` times the loop extends over `s = 0` to a holomorphic map
to `SL(N, ℂ)`. -/
def IsGluingOf (h : SurfaceGroupExtension g →* SL(2, ℝ))
    (ρ : Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ) (w : List (RootFactor N)) : Prop :=
  ∃ A B : ℂ → Matrix (Fin N) (Fin N) ℂ,
    (∀ i j, IsHolomorphicOffOrbit h fun z => A z i j) ∧
      (∀ z : ℍ, (z : ℂ) ∉ markedOrbit h → (A z).det = 1) ∧
      (∀ (x : Fin g × Fin 2) (z : ℍ), (z : ℂ) ∉ markedOrbit h →
        A ((markedGenerator h x • z : ℍ) : ℂ) = ρ x * A z) ∧
      (∀ i j, AnalyticAt ℂ (fun s => B s i j) 0) ∧ (B 0).det = 1 ∧
      ∀ᶠ s in 𝓝[≠] (0 : ℂ), B s = A (Complex.I + s) * loopMatrix w s

/-- Two families of numbers, over one index type, have the same zeros. -/
def HaveSameZeros {α : Type*} (f f' : α → ℂ) : Prop :=
  ∀ x, f x = 0 ↔ f' x = 0

namespace QuantumModuli

/-- **The identification of generalised theta functions with vacua** of Beauville–Laszlo,
Kumar–Narasimhan–Ramanathan and Faltings at a point `h` of Teichmüller space: a linear
isomorphism from `H⁰(M, L ^ k)` to the vacua such that, whenever the stable bundle of `ρ` is glued
by a product `g` of loops, a section vanishes at `ρ` exactly when its vacuum vanishes at `g v`.
These isomorphisms are the pull back of sections to the loop group, up to one number
(`FurtherNotions.ThetaIdentification.exists_pullback`).

See more: andersen-asymptotic-faithfulness p.3
See more: standard notion (Beauville and Laszlo, Conformal blocks and generalized theta functions, Theorem 8.5; pull back of theta functions to the loop group)
Convention: with `-*` as complex structure of `M` the bundle of `ρ` is read on the conjugate of `ℍ / h(π)`, where Narasimhan and Seshadri's map is then holomorphic; the map is given by its zero sets, which fix it up to a scalar, every stable bundle being glued by such a product. -/
def IsThetaIdentification (Q : QuantumModuli g N 0) (hN : 2 ≤ N) (k : ℕ+)
    (h : SurfaceGroupExtension g →* SL(2, ℝ)) (hh : IsTeichmullerPoint h)
    (e : Q.verlindeFibre k h hh ≃ₗ[ℂ] vacua hN k (mirrorMarking h)) : Prop :=
  ∀ (ρ : IrreducibleRep g N 0) (w : List (RootFactor N)),
    IsGluingOf (mirrorMarking h) (fun x => ρ.holonomy (FreeGroup.of x)) w →
    ∀ p : {p : Q.Total // Q.proj p ∈ irreducibleModuli g N 0}, Q.projIrr p = ρ.toModuli →
      HaveSameZeros (fun s : Q.verlindeFibre k h hh => s.1 p)
        fun s => vacuaForm hN k (mirrorMarking h) (e s) (loopOrbitVector hN k w)

/-- The maps `e` carry the section `s` of the Verlinde bundle to a flat section of the bundle of
projectivised vacua: along every path in Teichmüller space some multiples of the images of its
values form a horizontal curve of the WZW connection.

See more: andersen-asymptotic-faithfulness p.3
Convention: a flat section of a projectivised bundle is given by non-zero vectors, each up to a scalar, and a path by marked Fuchsian representations, the vacua being those of the conjugate curves as in `IsThetaIdentification`. -/
def CarriesToWZWFlatSection (Q : QuantumModuli g N 0) (hN : 2 ≤ N) (k : ℕ+)
    (e : ∀ h hh, Q.verlindeFibre k h hh ≃ₗ[ℂ] vacua hN k (mirrorMarking h))
    (s : ∀ h hh, Q.verlindeFibre k h hh) : Prop :=
  ∀ c, ∀ hc : IsSmoothMarkingCurve c,
    ∃ a : ℝ → ℂ, IsWZWHorizontal hN k (fun t => mirrorMarking (c t))
      fun t => a t • vacuaForm hN k (mirrorMarking (c t)) (e (c t) (hc.1 t) (s (c t) (hc.1 t)))

end QuantumModuli

end QuantumRep.SUn

end
