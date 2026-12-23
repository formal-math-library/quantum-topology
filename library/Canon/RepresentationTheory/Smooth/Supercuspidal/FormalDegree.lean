import Canon.RepresentationTheory.Smooth.Distribution.TdSpace
import Canon.RepresentationTheory.Smooth.DiscreteSeries
import Canon.RepresentationTheory.Compact.PeterWeyl
import Canon.NumberTheory.Automorphic.JacquetLanglands.Local.Kirillov
import Canon.NumberTheory.Automorphic.JacquetLanglands.Measure
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import Mathlib.LinearAlgebra.Projectivization.PSL.Stabilizer
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.DistribChar
import Mathlib.RepresentationTheory.FDRep
import Mathlib.Topology.Algebra.Module.Alternating.Basic

noncomputable section

open MeasureTheory Matrix TensorProduct DirectSum
open scoped NNReal ENNReal

universe u

namespace Matrix.GeneralLinearGroup

variable (F : Type*) [Field F]

/-- `N_F ⊆ GL(2, F)`: the matrices `(1 x; 0 1)`, `x ∈ F`, i.e. the range of `x ↦ (1 x; 0 1)`.
See more: jacquet-langlands-gl2, p. 32, prose.
Catalogue: nt-def-unipotent-radical-of-the-standard-borel-subgroup-of-gl-2. -/
def upperUnipotentSubgroup : Subgroup (GL (Fin 2) F) :=
  (GeneralLinearGroup.upperRightHom (R := F)).toMonoidHom.range

end Matrix.GeneralLinearGroup

namespace Matrix.SpecialLinearGroup

variable (F : Type*) [Field F]

/-- `N_F ⊆ SL(2, F)`: the `A` with `A - 1` mapping `F²` into the line `F e₁`; these are the
matrices `(1 x; 0 1)`, `x ∈ F`.
See more: jacquet-langlands-gl2, p. 4, prose (proof of Proposition 1.3).
Catalogue: nt-not-unipotent-radical-and-split-torus-of-sl-2-f. -/
def upperUnipotentSubgroup : Subgroup (SpecialLinearGroup (Fin 2) F) :=
  SpecialLinearGroup.lineStab (F ∙ Pi.single 0 1)

/-- `A_F ⊆ SL(2, F)`: the diagonal matrices of determinant one, i.e. the `diag(α, α⁻¹)`, `α ∈ F^×`.
See more: jacquet-langlands-gl2, p. 4, prose (proof of Proposition 1.3).
Catalogue: nt-not-unipotent-radical-and-split-torus-of-sl-2-f. -/
def diagonalSplitTorus : Subgroup (SpecialLinearGroup (Fin 2) F) where
  carrier := {A | A 0 1 = 0 ∧ A 1 0 = 0}
  one_mem' := by
    simp only [Fin.isValue, Set.mem_ofPred_eq, coe_one, ne_eq, zero_ne_one, not_false_eq_true,
      one_apply_ne, one_ne_zero, and_self]
  mul_mem' {A B} hA hB := by
    simp only [Set.mem_ofPred_eq, coe_mul, mul_apply, Fin.sum_univ_two] at *
    simp only [Fin.isValue, hB.1, mul_zero, hA.1, zero_mul, add_zero, hA.2, hB.2, and_self]
  inv_mem' {A} hA := by
    have h : (A⁻¹ : SpecialLinearGroup (Fin 2) F) 0 1 = 0 ∧
        (A⁻¹ : SpecialLinearGroup (Fin 2) F) 1 0 = 0 := by
      rw [SL2_inv_expl]
      simp only [Fin.isValue, hA.1, neg_zero, hA.2, cons_val', cons_val_one, cons_val_fin_one,
        cons_val_zero, and_self]
    exact h

end Matrix.SpecialLinearGroup

namespace IsNonarchimedeanLocalField.GLTwo

section Field

variable (F : Type*) [Field F]

/-- `B`: the functions `f : GL(2, F) → ℂ` with `f(ng) = f(g)` for all `n ∈ N_F`, `g ∈ GL(2, F)`.
See more: jacquet-langlands-gl2, p. 32, prose.
Catalogue: nt-def-space-b-of-functions-on-gl-2-f-left-invariant-under-nf. -/
def leftUnipotentInvariant : Submodule ℂ (GL (Fin 2) F → ℂ) where
  carrier := {f | ∀ n ∈ GeneralLinearGroup.upperUnipotentSubgroup F, ∀ g, f (n * g) = f g}
  zero_mem' _ _ _ := rfl
  add_mem' hf hf' n hn g := by simp only [Pi.add_apply, hf n hn g, hf' n hn g]
  smul_mem' c f hf n hn g := by simp only [Pi.smul_apply, hf n hn g]

end Field

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Right translation `(ρ(h)f)(g) = f(gh)` on `B` (`B` is invariant under it).
See more: jacquet-langlands-gl2, p. 32, prose.
Catalogue: nt-def-space-b-of-functions-on-gl-2-f-left-invariant-under-nf. -/
def leftUnipotentInvariantRep : Representation ℂ (GL (Fin 2) F) (leftUnipotentInvariant F) :=
  rightRegular F (leftUnipotentInvariant F) fun h f hf n hn g => by
    simpa only [mul_assoc] using hf n hn (g * h)

/-- `π` is absolutely cuspidal: irreducible (admissible), infinite-dimensional, and not contained
in `B` (no injective intertwining map from `π` to right translation on `B`).
See more: jacquet-langlands-gl2, p. 33, prose, following Proposition 2.16.
Catalogue: nt-def-supercuspidal-representation-3. -/
def IsAbsolutelyCuspidal (π : Representation ℂ (GL (Fin 2) F) V) : Prop :=
  IsIrreducibleAdmissible F π ∧ ¬ FiniteDimensional ℂ V ∧
    ∀ f : π.IntertwiningMap (leftUnipotentInvariantRep F), ¬ Function.Injective f

end IsNonarchimedeanLocalField.GLTwo

namespace MeasureTheory.Measure

variable {F : Type*} [Field F] [TopologicalSpace F] [IsTopologicalRing F] [LocallyCompactSpace F]
  [MeasurableSpace F]

open Classical in
/-- The measure `|ω|` of a top-degree form `ω = f dx₁ ∧ ⋯ ∧ dxₙ` on `Fⁿ`, given the Haar measure
`μ = |dx|` on `F`: the product measure `⊗ μ` with density `|f(x)|_F = |ω_x(e₁, …, eₙ)|_F`, where
`|a|_F` is the modulus of `F` (`μ(aS) = |a|_F μ(S)`, `|0|_F = 0`).
See more: clay-harmonic-analysis-trace-formula, §7.3, prose.
See more: jacquet-langlands-gl2, p. 121, prose.
Catalogue: nt-con-measure-associated-to-a-differential-form-weil. -/
def ofTopForm (μ : Measure F) {n : ℕ} (ω : (Fin n → F) → (Fin n → F) [⋀^Fin n]→L[F] F) :
    Measure (Fin n → F) :=
  (Measure.pi fun _ => μ).withDensity fun x =>
    if h : ω x (fun i => Pi.single i 1) = 0 then 0
    else (distribHaarChar F (Units.mk0 _ h) : ℝ≥0∞)

end MeasureTheory.Measure

namespace FarguesFontaine

open CategoryTheory MonoidalCategory Limits

/-- The output of `Act_W` on supercuspidal representations, in the shape of the source's data
`Λ = Q̄_ℓ`, `S = S_φ ⊇ Z = Z(Ĝ)^Γ` (finite), `B = B(G)_basic` and the groups `G_b(E)`: the
identification `χ ↦ b_χ` of `X*(Z)` with `B` (an isomorphism), and, for labels `π : Irr b`
realised on `V b π` by `rep b π`, the multiplicity spaces `V_{π''} ∈ Perf(Λ)` (graded by
cohomological degree) of `Act_W(π_b) ≅ ⊕_{π''} V_{π''} ⊗ π''`, which vanish off `b'' = b + b_χ`
when `W|_Z` is `χ`-isotypic. `W ↦ Act_W` is an action of the monoidal category `Rep(S)`:
`Act_1 = id`, `Act_{W ⊗ W'} ≅ Act_W ∘ Act_{W'}`, `Act_{W ⊞ W'} ≅ Act_W ⊕ Act_{W'}` (additivity),
and `W ≅ W'` gives `Act_W ≅ Act_{W'}`, stated on the multiplicity spaces (up to isomorphism). Of
the source's hypotheses only `Z` finite is imposed: `Λ` is any field, and `Irr b` and `rep` are
uninterpreted labels and representations, not required to be irreducible, supercuspidal,
pairwise inequivalent or of parameter `φ` (nor is `φ` elliptic). In the source they are the
supercuspidal representations of `G_b(E)` with parameter `φ`, which the library cannot state (no
L-parameters, no `G_b(E)` as `p`-adic groups).
See more: fargues-scholze-geometrization, §X.2, unnumbered (p. 347, prose).
Catalogue: nt-con-the-operator-act-w-on-supercuspidal-representations-via-rep. -/
structure SupercuspidalSpectralAction (Λ : Type u) [Field Λ] (S : Type u) [Group S]
    (Z : Subgroup S) [Finite Z] (B : Type*) [AddCommGroup B] (Gb : B → Type*)
    [∀ b, Group (Gb b)] (Irr : B → Type*) (V : ∀ b, Irr b → Type*) [∀ b π, AddCommGroup (V b π)]
    [∀ b π, Module Λ (V b π)] (rep : ∀ b π, Representation Λ (Gb b) (V b π)) where
  /-- `χ ↦ b_χ`, the identification `X*(Z(Ĝ)^Γ) ≅ π₁(G)_Γ = B(G)_basic`. -/
  kottwitz : Additive (Z →* Λˣ) ≃+ B
  /-- The degree-`i` part of the multiplicity space `V_{π''}` of `π''` in `Act_W(π_b)`. -/
  mult : FDRep Λ S → ∀ b, Irr b → ∀ b'', Irr b'' → ℤ → ModuleCat.{u} Λ
  /-- The multiplicity spaces are finite-dimensional in each degree. -/
  finite_mult (W : FDRep Λ S) (b : B) (π : Irr b) (b'' : B) (π'' : Irr b'') (i : ℤ) :
    Module.Finite Λ (mult W b π b'' π'' i)
  /-- and bounded (so that they are perfect complexes). -/
  bounded_mult (W : FDRep Λ S) (b : B) (π : Irr b) (b'' : B) (π'' : Irr b'') :
    {i | Nontrivial (mult W b π b'' π'' i)}.Finite
  /-- `Act_W(π_b)` is concentrated on `b'' = b + b_χ` when `W|_Z` is `χ`-isotypic. -/
  subsingleton_mult (W : FDRep Λ S) (χ : Z →* Λˣ) (hW : ∀ z : Z, W.ρ z = (χ z : Λ) • LinearMap.id)
    (b : B) (π : Irr b) (b'' : B) (π'' : Irr b'') (i : ℤ)
    (hb : b'' ≠ b + kottwitz (Additive.ofMul χ)) : Subsingleton (mult W b π b'' π'' i)
  /-- `Act_1 = id`: `π_b` occurs in `Act_1(π_b)` once, in degree `0`, -/
  unit_self (b : B) (π : Irr b) : Nonempty (mult (𝟙_ (FDRep Λ S)) b π b π 0 ≃ₗ[Λ] Λ)
  /-- and nothing else occurs in it. -/
  unit_other (b : B) (π : Irr b) (b'' : B) (π'' : Irr b'') (i : ℤ)
    (h : (⟨b'', π''⟩ : Σ b, Irr b) ≠ ⟨b, π⟩ ∨ i ≠ 0) :
    Subsingleton (mult (𝟙_ (FDRep Λ S)) b π b'' π'' i)
  /-- `Act_{W ⊗ W'} ≅ Act_W ∘ Act_{W'}`: the multiplicity of `π''` in degree `i` is
  `⊕_{π'_{b'}} ⊕_{j + k = i} V^j_{π'}(Act_{W'} π_b) ⊗ V^k_{π''}(Act_W π'_{b'})`. -/
  tensor_mult (W W' : FDRep Λ S) (b : B) (π : Irr b) (b'' : B) (π'' : Irr b'') (i : ℤ) :
    Nonempty (mult (W ⊗ W') b π b'' π'' i ≃ₗ[Λ]
      ⨁ p : Σ b', Irr b', ⨁ j : ℤ, mult W' b π p.1 p.2 j ⊗[Λ] mult W p.1 p.2 b'' π'' (i - j))
  /-- `Act_{W ⊞ W'} ≅ Act_W ⊕ Act_{W'}`: multiplicity spaces are additive in `W`. -/
  biprod_mult (W W' : FDRep Λ S) (b : B) (π : Irr b) (b'' : B) (π'' : Irr b'') (i : ℤ) :
    Nonempty (mult (W ⊞ W') b π b'' π'' i ≃ₗ[Λ] mult W b π b'' π'' i × mult W' b π b'' π'' i)
  /-- `W ≅ W'` gives `Act_W ≅ Act_{W'}`. -/
  mult_iso {W W' : FDRep Λ S} (e : W ≅ W') (b : B) (π : Irr b) (b'' : B) (π'' : Irr b'')
    (i : ℤ) : Nonempty (mult W b π b'' π'' i ≃ₗ[Λ] mult W' b π b'' π'' i)

namespace SupercuspidalSpectralAction

variable {Λ : Type u} [Field Λ] {S : Type u} [Group S] {Z : Subgroup S} [Finite Z] {B : Type*}
  [AddCommGroup B] {Gb : B → Type*} [∀ b, Group (Gb b)] {Irr : B → Type*} {V : ∀ b, Irr b → Type*}
  [∀ b π, AddCommGroup (V b π)] [∀ b π, Module Λ (V b π)]
  {rep : ∀ b π, Representation Λ (Gb b) (V b π)}

/-- `Act_W(π_b)` at `b''` in degree `i`: the representation `⊕_{π''} V_{π''} ⊗ π''` of `G_{b''}(E)`
(`G_{b''}(E)` acting trivially on the multiplicity space `V_{π''}`).
See more: fargues-scholze-geometrization, §X.2, unnumbered (p. 347, prose).
Catalogue: nt-con-the-operator-act-w-on-supercuspidal-representations-via-rep. -/
def actW (A : SupercuspidalSpectralAction Λ S Z B Gb Irr V rep) (W : FDRep Λ S) (b : B)
    (π : Irr b) (b'' : B) (i : ℤ) :
    Representation Λ (Gb b'') (⨁ π'' : Irr b'', A.mult W b π b'' π'' i ⊗[Λ] V b'' π'') :=
  Representation.directSum fun π'' =>
    (Representation.trivial Λ (Gb b'') (A.mult W b π b'' π'' i)).tprod (rep b'' π'')

end SupercuspidalSpectralAction

end FarguesFontaine
