import Canon.RepresentationTheory.GeometricLanglands.Vanishing.Whittaker
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mon

noncomputable section

universe t w v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory ShriekSheafFormalism
open scoped CategoryTheory.AddMonObj

namespace AlgebraicGeometry.Laumon

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  (F : ShriekSheafFormalism.{w} C)

/-- FGKV's sheaf `F_E := α^*(L_E) ⊗ β^*(I_ψ)` on Laumon's stack `Q̃`, in a pull/!-push formalism
`F` on a cartesian monoidal category `C` of stacks. Here `α : Q̃ ⟶ Coh_n` is
`(L, s, J, (J_i), (s_i)) ↦ L / Im s`, and `β = β_1 + ⋯ + β_{n-1} : Q̃ ⟶ 𝔾_a` is the sum of the
classes `β_i` of the successive extensions `0 → J_{i-1}/J_i → J_{i-1}/J_{i+1} → J_i/J_{i+1} → 0`
(`β = 0` for `n = 1`). `L_E ∈ D(Coh_n)` is Laumon's sheaf and `I_ψ` the Artin–Schreier sheaf.
See more: fgkv-geometric-whittaker, §3.4, unnumbered (p. 13).
Catalogue: rt-con-sheaf-f-e-q. -/
def laumonWhittakerSheaf {Qt Coh A : C} [AddMonObj A] (α : Qt ⟶ Coh) (n : ℕ)
    (β : Fin (n - 1) → (Qt ⟶ A)) (LE : F.D Coh) (I : F.NontrivialCharacterSheaf A) : F.D Qt :=
  (F.pull α).obj LE ⊗ (F.pull (List.ofFn β).sum).obj I.obj

/-- FGV's descended sheaf `S⁰_E ∈ Perv(C_n)` and its Goresky–MacPherson extension `S_E` to
`⋃_{d ≥ c_{g,n}} Coh^d_n`. `S⁰_E` comes with an isomorphism
`ρ⁰_n^* S⁰_E ≅ F_{E,n} ⊗ ℚ_ℓ(n²(g-1)/2)[n²(g-1)]` for `ρ⁰_n : E⁰_n → C_n` and `F_{E,n} ∈ D(E⁰_n)`.
`S_E` is `j_{!*} S⁰_E` along the restriction `j^* : P ⥤ PC` to the open `C_n`. The inputs are
`P = Perv(⋃_{d ≥ c_{g,n}} Coh^d_n)`, `PC = Perv(C_n)`, `real : PC ⥤ D(C_n)` and the half Tate
twists `τ`. `g` is the genus of `X`.
See more: fgv-whittaker-patterns, §7, unnumbered (just before Theorem 7.1).
Catalogue: rt-con-perverse-sheaf-aute-union-bun-d-n-d-c-g-n. -/
structure EigensheafDescent {κ : Type t} [Field κ] {ι : (FGAlgCat.{t} κ)ᵒᵖ ⥤ C} [ι.Full]
    [ι.Faithful] (τ : F.HalfTateTwist ι) {P PC : Type*} [Category P] [Category PC]
    (j : P ⥤ PC) {Cn E0 : C} (real : PC ⥤ F.D Cn) (ρ : E0 ⟶ Cn) (n g : ℕ) (FEn : F.D E0) where
  /-- `S⁰_E ∈ Perv(C_n)`. -/ perv : PC
  /-- `ρ⁰_n^* S⁰_E ≅ F_{E,n} ⊗ ℚ_ℓ(n²(g-1)/2)[n²(g-1)]`. -/
  descent : (F.pull ρ).obj (real.obj perv) ≅
    (τ.normalize E0 ((n : ℤ) ^ 2 * ((g : ℤ) - 1))).obj FEn
  /-- `S_E = j_{!*} S⁰_E` on `⋃_{d ≥ c_{g,n}} Coh^d_n`. -/ ext : IntermediateExtension j perv

variable {F}

/-- FGV's perverse sheaf `Aut_E := S_E|_{⋃_{d ≥ c_{g,n}} Bun^d_n}`: the restriction along
`i^* : P ⥤ PB` (`PB = Perv(⋃_{d ≥ c_{g,n}} Bun^d_n)`, `Bun^d_n` open in `Coh^d_n`) of the
Goresky–MacPherson extension `S_E` of `S⁰_E`.
See more: fgv-whittaker-patterns, §7, unnumbered (just before Theorem 7.1).
Catalogue: rt-con-perverse-sheaf-aute-union-bun-d-n-d-c-g-n. -/
def EigensheafDescent.autE {κ : Type t} [Field κ] {ι : (FGAlgCat.{t} κ)ᵒᵖ ⥤ C} [ι.Full]
    [ι.Faithful] {τ : F.HalfTateTwist ι} {P PC PB : Type*} [Category P] [Category PC]
    [Category PB] {j : P ⥤ PC} {Cn E0 : C} {real : PC ⥤ F.D Cn} {ρ : E0 ⟶ Cn} {n g : ℕ}
    {FEn : F.D E0} (S : EigensheafDescent F τ j real ρ n g FEn) (i : P ⥤ PB) : PB :=
  i.obj S.ext.obj

end AlgebraicGeometry.Laumon
