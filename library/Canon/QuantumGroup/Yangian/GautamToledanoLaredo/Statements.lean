import Canon.FurtherNotions.YangianSpectrum
import Canon.QuantumGroup.QuantumAffineModule
import Canon.QuantumGroup.Yangian.GautamToledanoLaredo
import Canon.RootSystem.Basic
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.EssentialImage
import Mathlib.Algebra.Exact.Basic
import Mathlib.CategoryTheory.Linear.Basic

/-!
# The functor of Gautam and Toledano Laredo: existence and full faithfulness
-/

open CategoryTheory
open scoped ModuleCat

namespace QuantumGroup.Yangian

/-- The functor from Yangian modules with poles in a strip to modules over the quantum loop
algebra, for `ħ ∉ ℚ`, `q = exp(πiħ)` and the strip `S = {z | b ≤ Re z < b + 1}`.  Read as
the claim that it takes every simple module to a simple one, the statement fails as we read it:
`Checks.YangianStripImage.not_forall_exists_functor` refutes that reading,
with all its clauses.  Here a simple `V` goes to a simple module when `σ(V)`, the poles of all
`ξ_i(u)^{±1}` and `x^±_i(u)`, is non-congruent (as it is when it lies in `S`, by
`QuantumGroup.Yangian.isNonCongruent_strip`), and this loses no case that the source proves: there
the roots of the Drinfeld polynomials lie in a non-congruent set `Π` with `Π ± ħ/2 ⊆ Π` (p.31), and
then `σ(V)` lies in `Π`, by `QuantumGroup.Yangian.poleSet_subset_iff_forall_isRoot`.

In detail, the domain of the functor is the finite-dimensional modules on which all `ξ_i(u)` and
`x^±_i(u)` have their poles in `S`.  It is the identity on underlying spaces and maps, is linear,
exact and faithful, and on the weight `μ` it has `ψ_{i,0} = q_i^{⟨μ,α_i^∨⟩}`.  Every simple `V` with
Drinfeld polynomials `P_i` goes to a module with a highest ℓ-weight vector whose Drinfeld
polynomials have the roots `exp(2πia)`, `a` a root of `P_i`; these are the monic polynomials in `z`
of the source, by `Checks.QuantumAffine.isHighestLWeightVector_roots_iff`.

By `Checks.YangianStripImage.exists_isSimpleModule_not_isSimpleModule` that reading fails for
`sl₂`, every `ħ` whose real part is not `0`, and every `b`.  For `ħ = 1 + 0.3i` and `b = 0` the
simple module with the Drinfeld roots `0` and `0.3i` has all poles of its fields in `S`, and its
image is not simple, by `Checks.YangianStripImage.exists_pair_not_isSimpleModule`.

Convention: simplicity of the image is stated when σ(V), the poles of ξ_i^{±1} and x^±_i, is non-congruent, as on Rep_Π, p.19–20; as we formalise it, it fails for non-congruent poles of ξ_i, x^±_i alone (sl₂, ħ = 1+0.3i, b = 0, roots 0, 0.3i); exp(2πia) is a root of the monic Drinfeld polynomial in z, written 1 - exp(2πia) q_i⁻¹ u.

Catalogue: qt-thm-w-gautamtoledano-laredo-functor-from-yangian-modul
First proved or stated (we believe): Gautam–Toledano Laredo (2013), Yangians, quantum loop algebras and abelian difference equations. -/
theorem exists_functor_stripModules {I : Type} [Fintype I] (C : CartanDatum I)
    (hC : C.IsFiniteType) (ħ : ℂ) (hħ : ∀ r : ℚ, ħ ≠ r) (q : ℂˣ)
    (hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I * ħ)) (b : ℝ) :
    let P : ObjectProperty (ModuleCat.{0} (Yangian C ħ)) := fun M =>
      FiniteDimensional ℂ M ∧ ∀ i, xiPoles C ħ M i ⊆ {z | b ≤ z.re ∧ z.re < b + 1} ∧
        ∀ s, xPoles C ħ M s i ⊆ {z | b ≤ z.re ∧ z.re < b + 1}
    ∃ (F : P.FullSubcategory ⥤ ModuleCat.{0} (QuantumAffine C q))
      (e : ∀ M : P.FullSubcategory, M.obj ≃ₗ[ℂ] F.obj M),
      (∀ (M N : P.FullSubcategory) (f : M ⟶ N) (v : M.obj),
        F.map f (e M v) = e N (f.hom v)) ∧
      (∀ (M N : P.FullSubcategory) (f g : M ⟶ N) (r : ℂ),
        F.map (f + g) = F.map f + F.map g ∧ F.map (r • f) = r • F.map f) ∧
      (∀ M : P.FullSubcategory, QuantumAffine.IsTypeOne C q (F.obj M)) ∧
      (∀ (M : P.FullSubcategory) (μ : I → ℤ) (v : M.obj),
        v ∈ weightSpace C ħ M.obj (fun i => (μ i : ℂ)) →
          e M v ∈ QuantumAffine.weightSpace C q (F.obj M) μ) ∧
      (∀ M : P.FullSubcategory, IsSimpleModule (Yangian C ħ) M.obj →
        (∃ D, HasDrinfeldPolynomials C ħ M.obj D) ∧
        (∀ D, HasDrinfeldPolynomials C ħ M.obj D →
          ∃ w : F.obj M, QuantumAffine.IsHighestLWeightVector C q (F.obj M)
            (fun i => ((D i).roots.map fun a => 1 - Polynomial.C
              (Complex.exp (2 * Real.pi * Complex.I * a) / (q : ℂ) ^ C.d i) *
                Polynomial.X).prod) w) ∧
        (Complex.IsNonCongruent (poleSet C ħ M.obj) →
          IsSimpleModule (QuantumAffine C q) (F.obj M))) ∧
      F.Faithful ∧
      (∀ (L M N : P.FullSubcategory) (f : L ⟶ M) (g : M ⟶ N),
        (Function.Injective f.hom → Function.Injective (F.map f)) ∧
        (Function.Exact f.hom g.hom → Function.Exact (F.map f) (F.map g)) ∧
        (Function.Surjective g.hom → Function.Surjective (F.map g))) := sorry

/-- The functor of Gautam and Toledano Laredo is fully faithful on the finite-dimensional modules
`V` with `σ(V) ⊆ S₀`, where `σ(V)` is the set of the poles of the eigenvalues of the `ξ_i(u)` and
`S₀` is non-congruent and stable under the shifts by `±ħ/2`: for admissible constants each such
module has exactly the action given by their formulas, maps that commute with those actions commute
with the Yangian, and so the functor is an equivalence onto its essential image.

Convention: the constants `c⁺_i`, `c⁻_i` of the residue formulas are any with `c⁺_i c⁻_i = d_i Γ(ħ d_i)²`.

Catalogue: qt-thm-w-gautamtoledano-laredo-functor-is-an-equivalence
First proved or stated (we believe): Gautam–Toledano Laredo (2013), Yangians, quantum loop algebras and abelian difference equations. -/
theorem exists_fullyFaithful_gtlFunctor {I : Type} [Fintype I] (C : CartanDatum I)
    (hC : C.IsFiniteType) (ħ : ℂ) (hħ : ∀ r : ℚ, ħ ≠ r) (q : ℂˣ)
    (hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I * ħ)) (c : Bool → I → ℂ)
    (hc : ∀ i, c true i * c false i = C.d i * Complex.Gamma (ħ * C.d i) ^ 2)
    (S₀ : Set ℂ) (hS₀ : Complex.IsNonCongruent S₀)
    (hħS : ∀ z ∈ S₀, z + ħ / 2 ∈ S₀ ∧ z - ħ / 2 ∈ S₀) :
    let P : ObjectProperty (ModuleCat.{0} (Yangian C ħ)) := fun M =>
      FiniteDimensional ℂ M ∧ ComparisonTheorems.YangianSpectrum.eigenvaluePoles C ħ M ⊆ S₀
    ∃ (F : P.FullSubcategory ⥤ ModuleCat.{0} (QuantumAffine C q))
      (e : ∀ M : P.FullSubcategory, M.obj ≃ₗ[ℂ] F.obj M),
      (∀ M, IsGTLAction (q := q) C ħ c (e M)) ∧
      (∀ (M : P.FullSubcategory) (W : ModuleCat.{0} (QuantumAffine C q))
        (e' : M.obj ≃ₗ[ℂ] W), IsGTLAction (q := q) C ħ c e' → ∀ (a : QuantumAffine C q) (v : M.obj),
          e'.symm (a • e' v) = (e M).symm (a • e M v)) ∧
      (∀ (M N : P.FullSubcategory) (f : M ⟶ N) (v : M.obj),
        F.map f (e M v) = e N (f.hom v)) ∧
      (∀ (M N : P.FullSubcategory) (f : M.obj →ₗ[ℂ] N.obj),
        (∀ (a : QuantumAffine C q) (v : M.obj),
          e N (f ((e M).symm (a • e M v))) = a • e N (f v)) →
        ∀ (y : Yangian C ħ) (v : M.obj), f (y • v) = y • f v) ∧
      F.Full ∧ F.Faithful ∧ F.toEssImage.IsEquivalence := sorry

end QuantumGroup.Yangian
