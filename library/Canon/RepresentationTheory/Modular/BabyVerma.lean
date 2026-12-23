import Canon.RepresentationTheory.Modular.SignFunction
import Canon.RepresentationTheory.Lie.CategoryO.Verma
import Canon.RepresentationTheory.Modular.QuantumGroup.Triangular
import Mathlib.RingTheory.Jacobson.Radical

noncomputable section

universe u w

open LieAlgebra LieModule Module CategoryTheory

attribute [local instance 100] LieRing.ofAssociativeRing

namespace UniversalEnvelopingAlgebra

variable {K : Type u} [Field K] {L : Type u} [LieRing L] [LieAlgebra K L] (p : ℕ)
  (pMap : L → L) (χ : Dual K L)

/-- The baby Verma module `Z_χ(λ) = U_χ(𝔤) ⊗_{U_χ(𝔟)} K_λ` (`λ` a character of `𝔟`, `χ ∈ 𝔤*`):
`U(𝔤)` modulo the `x - λ(x)` (`x ∈ 𝔟`) and `x^p - x^{[p]} - χ(x)^p` (`x ∈ 𝔤`); `χ = 0`: `Z_k(λ)`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, Introduction, unnumbered, p. 4.
See more: Bezrukavnikov–Mirković–Rumynin, Localization of modules for a semisimple Lie algebra in
prime characteristic, §3.1.4, unnumbered, p. 13.
Catalogue: rt-def-baby-verma-module. -/
abbrev babyVermaModule (𝔟 : LieSubalgebra K L) (c : LieCharacter K 𝔟) : Type u :=
  UniversalEnvelopingAlgebra K L ⧸ Submodule.span (UniversalEnvelopingAlgebra K L)
    (Set.range (fun x : 𝔟 ↦ ι K (x : L) - algebraMap K _ (c x)) ∪
      Set.range fun x : L ↦ ι K x ^ p - ι K (pMap x) - algebraMap K _ (χ x ^ p))

/-- The head `Z_χ(λ) ⧸ Rad Z_χ(λ)` of the baby Verma module, as a `U(𝔤)`-module (the `T`-action
is not kept: the `(G_1)T`-module `L_k(λ)` is `DeformedWeightModule.inducedModuleHead` at `A = k`);
at `χ = 0` and the weight `d(w·0)` it is `L_w` (`babySimpleDot`).
See more: Andersen–Jantzen–Soergel, Astérisque 220, Introduction, unnumbered, p. 4.
Catalogue: rt-def-simple-module-indexed-weyl-group. -/
abbrev babySimpleModule (𝔟 : LieSubalgebra K L) (c : LieCharacter K 𝔟) : Type u :=
  babyVermaModule p pMap χ 𝔟 c ⧸
    Module.jacobson (UniversalEnvelopingAlgebra K L) (babyVermaModule p pMap χ 𝔟 c)

variable {ι M N : Type*} [Fintype ι] [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}

/-- `Z_w = Z_0(w·0)`: the restricted baby Verma module of `𝔥`-weight `d(w·0)` (`d : X → 𝔥*`,
extended to `𝔟 ⊇ H`); for `p > h`, the `|W|` baby Verma modules of the principal block.
See more: Andersen–Jantzen–Soergel, Astérisque 220, Introduction, unnumbered, p. 4.
See more: Bezrukavnikov–Mirković–Rumynin, Localization of modules for a semisimple Lie algebra in
prime characteristic, §3.1.4, unnumbered, p. 13.
Catalogue: rt-def-baby-verma-module. -/
abbrev babyVermaDot (𝔟 H : LieSubalgebra K L) (hH : H ≤ 𝔟) (b : P.Base) (d : M →+ Dual K H)
    (w : P.weylGroup) : Type u :=
  babyVermaModule p pMap 0 𝔟 (extendCharacter H 𝔟 hH (d (b.weylDot w 0)))

/-- `L_w`, the unique simple quotient `Z_w ⧸ Rad Z_w` of `Z_w`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, Introduction, unnumbered, p. 4.
Catalogue: rt-def-simple-module-indexed-weyl-group. -/
abbrev babySimpleDot (𝔟 H : LieSubalgebra K L) (hH : H ≤ 𝔟) (b : P.Base) (d : M →+ Dual K H)
    (w : P.weylGroup) : Type u :=
  babySimpleModule p pMap 0 𝔟 (extendCharacter H 𝔟 hH (d (b.weylDot w 0)))

end UniversalEnvelopingAlgebra

namespace LieAlgebra.IsKilling

variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  (b : (rootSystem H).Base)

end LieAlgebra.IsKilling

namespace DeformedWeightModule

variable {k V U0 X : Type*} {A : Type w} [CommRing k] [Ring V] [Algebra k V] [Ring U0]
  [Algebra k U0] [CommRing A] [Algebra k A] [AddCommMonoid X] [DecidableEq X]
  {𝒱 : X → Submodule k V} {ι0 : U0 →ₐ[k] V} {τ : X → U0 →ₐ[k] U0} {π : U0 →ₐ[k] A}

/-- The one-dimensional object `A^μ`: `A` in degree `μ` (`0` elsewhere), `V` acting through a
character `φ` that is `π ∘ τ_μ` on `U⁰` and kills the nonzero degrees.
See more: Andersen–Jantzen–Soergel, Astérisque 220, Introduction, unnumbered, p. 6.
Catalogue: rt-def-b-t-module. -/
def ofCharacter (μ : X) (φ : V →ₐ[k] A) (hι : ∀ s, φ (ι0 s) = π (τ μ s))
    (h0 : ∀ ν ≠ 0, ∀ u ∈ 𝒱 ν, φ u = 0) : DeformedWeightModule.{w} 𝒱 ι0 τ π :=
  letI : Module V A := Module.compHom A φ.toRingHom
  { carrier := A
    smulComm := ⟨fun v a m => by show φ v * (a * m) = a * (φ v * m); exact mul_left_comm _ _ _⟩
    grading := fun ν => if ν = μ then ⊤ else ⊥
    decomposition := DirectSum.Decomposition.ofLinearMap _
      (DirectSum.lof A X (fun ν => ↥(if ν = μ then ⊤ else ⊥ : Submodule A A)) μ ∘ₗ
        LinearMap.codRestrict _ LinearMap.id fun m => by
          simp only [↓reduceIte, LinearMap.id_coe, id_eq, Submodule.mem_top])
      (by
        ext; simp only [LinearMap.coe_comp, Function.comp_apply, DirectSum.coeLinearMap_lof,
          LinearMap.codRestrict_apply, LinearMap.id_coe, id_eq])
      (by
        refine DirectSum.linearMap_ext _ fun i => LinearMap.ext fun y => ?_
        by_cases h : i = μ
        · subst h
          simp only [LinearMap.comp_apply, LinearMap.id_comp, DirectSum.lof_eq_of,
            DirectSum.coeLinearMap_of]; rfl
        · obtain rfl : y = 0 :=
            Subtype.ext (by simpa only [h, ↓reduceIte, Submodule.mem_bot] using y.2 : (y : A) = 0)
          simp only [map_zero, LinearMap.id_comp])
    smul_mem := fun {μ' ν u m} hu hm => by
      by_cases hν : ν = μ
      · by_cases hμ' : μ' = 0
        · subst hν hμ'; simp only [zero_add, ↓reduceIte, Submodule.mem_top]
        · show φ u * m ∈ _; rw [h0 μ' hμ' u hu, zero_mul]; exact zero_mem _
      · have : m = 0 := by simpa only [hν, ↓reduceIte, Submodule.mem_bot] using hm
        subst this; show φ u * 0 ∈ _; rw [mul_zero]; exact zero_mem _
    weight := fun {ν} s m hm => by
      by_cases hν : ν = μ
      · subst hν; show φ (ι0 s) * m = π (τ ν s) * m; rw [hι]
      · have : m = 0 := by simpa only [hν, ↓reduceIte, Submodule.mem_bot] using hm
        subst this; simp only [smul_zero, smul_eq_mul, mul_zero] }

variable {U : Type*} [Ring U] [Algebra k U] {U0 Uplus : Subalgebra k U} {𝒰 : X → Submodule k U}
  {τ' : X → U0 →ₐ[k] U0} {π' : U0 →ₐ[k] A} (pr : ↥(U0 ⊔ Uplus) →ₐ[k] U0)
  (hpr : ∀ s, pr (Subalgebra.inclusion (le_sup_left : U0 ≤ U0 ⊔ Uplus) s) = s)
  (hpr0 : ∀ ν ≠ 0, ∀ u : ↥(U0 ⊔ Uplus), (u : U) ∈ 𝒰 ν → pr u = 0)

/-- The one-dimensional `b`-`T`-module (object of `C'_A`) `A^μ` of weight `μ`: `U⁰` acts by
`π ∘ τ_μ` and the positive part through the degree-`0` projection `pr : U⁰U⁺ → U⁰`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, Introduction, unnumbered, p. 6.
Catalogue: rt-def-b-t-module. -/
def borelWeightModule (μ : X) : BorelCategory.{w} U0 Uplus 𝒰 τ' π' :=
  ofCharacter μ (π'.comp ((τ' μ).comp pr))
    (fun s => by simp only [AlgHom.comp_apply, hpr])
    (fun ν hν u hu => by simp only [AlgHom.comp_apply, hpr0 ν hν u hu, map_zero])

/-- The object `A^μ` of `C''_A`: `A` in degree `μ`, `U⁰` acting by `π ∘ τ_μ` (a nonzero-degree
element of `U⁰` is `0`, being its own image under `pr`).
See more: Andersen–Jantzen–Soergel, Astérisque 220, §2.11.
Catalogue: rt-con-induced-module-z. -/
def torusWeightModule (μ : X) : TorusCategory.{w} U0 𝒰 τ' π' :=
  ofCharacter μ (π'.comp (τ' μ)) (fun _ => rfl)
    (fun ν hν s hs => by
      have h := hpr0 ν hν (Subalgebra.inclusion (le_sup_left : U0 ≤ U0 ⊔ Uplus) s) hs
      rw [hpr] at h
      rw [h, map_zero])

/-- The induced module `Z_A(μ) = Z_A(A^μ) = U ⊗_{U⁰U⁺} A^μ`, for an induction functor `Z`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §2.11.
Catalogue: rt-con-induced-module-z. -/
def inducedModule (Z : InductionFromBorel.{w} U0 Uplus 𝒰 τ' π') (μ : X) :
    DeformedWeightModule.{w} 𝒰 U0.val τ' π' :=
  Z.functor.obj (borelWeightModule pr hpr hpr0 μ)

/-- `Φ_A(μ) = Φ_A(A^μ) = U ⊗_{U⁰} A^μ`, for an induction functor `Φ : C''_A → C_A`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §2.11.
Catalogue: rt-con-induced-module-z. -/
def torusInducedModule (Φ : InductionFromTorus.{w} U0 𝒰 τ' π') (μ : X) :
    DeformedWeightModule.{w} 𝒰 U0.val τ' π' :=
  Φ.functor.obj (torusWeightModule pr hpr hpr0 μ)

/-- `Φ'_A(μ) = Φ'_A(A^μ) = U⁰U⁺ ⊗_{U⁰} A^μ`, for an induction functor `Φ' : C''_A → C'_A`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §2.11.
Catalogue: rt-con-induced-module-z. -/
def borelInducedModule (Φ' : InductionToBorel.{w} U0 Uplus 𝒰 τ' π') (μ : X) :
    BorelCategory.{w} U0 Uplus 𝒰 τ' π' :=
  Φ'.functor.obj (torusWeightModule pr hpr hpr0 μ)

/-- The morphism `Z_A(μ) → N` sending the generator `1 ⊗ 1` to a vector `v ∈ N_μ` on which `U⁰U⁺`
acts through the character of `A^μ` (the universal property of `Z_A(μ)`).
See more: Andersen–Jantzen–Soergel, Astérisque 220, §2.11.
Catalogue: rt-con-induced-module-z. -/
def inducedModuleDesc (Z : InductionFromBorel.{w} U0 Uplus 𝒰 τ' π') (μ : X)
    (N : DeformedWeightModule.{w} 𝒰 U0.val τ' π') (v : N.carrier) (hvμ : v ∈ N.grading μ)
    (hv : ∀ u : ↥(U0 ⊔ Uplus), (u : U) • v = π' (τ' μ (pr u)) • v) :
    Z.functor.obj (borelWeightModule pr hpr hpr0 μ) ⟶ N :=
  (Z.adj.homEquiv _ _).symm
    (Hom.mk (M := borelWeightModule pr hpr hpr0 μ)
      { toFun := fun (a : A) => a • v
        map_add' := fun (a b : A) => add_smul a b v
        map_smul' := fun u (a : A) => by
          show (π' (τ' μ (pr u)) * a) • v = (u : U) • (a • v)
          rw [smul_comm, hv, smul_smul, mul_comm] }
      (fun (a m : A) => mul_smul a m v)
      (fun ν (m : A) hm => by
        by_cases h : ν = μ
        · subst h; exact Submodule.smul_mem _ m hvμ
        · have hm' : m ∈ (if ν = μ then ⊤ else ⊥ : Submodule A A) := hm
          rw [if_neg h, Submodule.mem_bot] at hm'
          subst hm'; show (0 : A) • v ∈ _; rw [zero_smul]; exact zero_mem _))

/-- `T^w(U⁺) = T_w(U⁺)`, `T_w` Lusztig's automorphism of `U`: AJS's theory for `w(R⁺)`
(`T^w(U⁰) = U⁰`); `Z_A^w(μ)` is `inducedModule` for it.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §4.3.
Catalogue: rt-con-w-twisted-subalgebras-w-twisted-weyl-verma-modules-z-w. -/
def twistedPositive (T : U ≃ₐ[k] U) (Uplus : Subalgebra k U) : Subalgebra k U :=
  Uplus.map (T : U →ₐ[k] U)

open scoped TensorProduct

attribute [local instance] TensorProduct.Algebra.module

/-- The head `Z_F(μ) ⧸ Rad Z_F(μ)`, the radical taken over `U ⊗ F` (the commuting actions of `U`
and `F`; over `ℤ`, which has the same submodules, those stable under `U` and `F`, as over `k`); for
the positive part `twistedPositive T U⁺` it is `L_F^w(μ) = Z_F^w(μ) ⧸ Rad Z_F^w(μ)`. At `A = k`
(AJS Case 1) it is `L_k(λ)`, the head of `Z_k(λ)`: indexed by `λ ∈ X`, but the `X`-grading is not
carried by the quotient type (`Rad Z_k(λ)` graded and `L_k(λ)` simple are AJS 4.1).
See more: Andersen–Jantzen–Soergel, Astérisque 220, §4.3, formula (2).
See more: Andersen–Jantzen–Soergel, Astérisque 220, Introduction, unnumbered, p. 6.
Catalogue: rt-def-w-twisted-simple-module-l-f-w, rt-def-simple-t-module-highest-weight. -/
abbrev inducedModuleHead (Z : InductionFromBorel.{w} U0 Uplus 𝒰 τ' π') (μ : X) : Type w :=
  (inducedModule pr hpr hpr0 Z μ).carrier ⧸
    jacobson (U ⊗[ℤ] A) (inducedModule pr hpr hpr0 Z μ).carrier

end DeformedWeightModule
