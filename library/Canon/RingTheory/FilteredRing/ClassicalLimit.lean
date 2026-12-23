import Canon.Algebra.Lie.UniversalEnveloping.Filtration
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.EssentialImage
import Mathlib.CategoryTheory.Subobject.Basic
import Mathlib.Data.Real.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.GradedAlgebra.Basic

universe u v w u₁ u₂ v₂ u₃

open CategoryTheory Limits Polynomial

namespace CategoryTheory

/-- A filtration on a category `C` (Raskin's ⸢filtered category⸣; distinct from Mathlib's filtered
categories `IsFiltered`): the 1-categorical shadow of a `QCoh(A¹_ℏ/𝔾ₘ)`-module category `Fil C`
with `C ≅ Fil C ⊗ QCoh((A¹_ℏ ∖ 0)/𝔾ₘ)`. Data: a category `Fil C` (homs in `C`'s universe), the
twist `− ⊗ O(1)` (`ℏ` of weight 1), `ℏ : 𝟭 ⟶ O(1)`, the restriction `j^* : Fil C ⥤ C` to the
open point `ℏ ≠ 0` and a fully faithful right adjoint `j_* : C ⥤ Fil C` whose essential image is
exactly the `ℏ`-local objects (those `X` with `ℏ_X` invertible), the open embedding
`(A¹_ℏ ∖ 0)/𝔾ₘ ↪ A¹_ℏ/𝔾ₘ`. For `Fil Vect = ℤ ⥤ Vect` this is `colim ⊣ const`. The
module-structure relation between the generators: `ℏ` on `X ⊗ O(1)` is the twist of `ℏ` on `X`.
See more: Raskin, *W-algebras and Whittaker categories*, Definition A.3.1.
Catalogue: rt-def-filtered-category. -/
structure CategoryFiltration (C : Type u) [Category.{v} C] where
  /-- The category `Fil C` of filtered objects. -/
  Fil : Type u₁
  /-- The category structure on `Fil C`, with the hom-universe of `C`. -/
  [cat : Category.{v} Fil]
  /-- The twist `− ⊗ O(1)`. -/
  twist : Fil ≌ Fil
  /-- Multiplication by `ℏ : O → O(1)`. -/
  hbar : 𝟭 Fil ⟶ twist.functor
  /-- `ℏ_{X ⊗ O(1)} = ℏ_X ⊗ O(1)`: `ℏ` commutes with the twist (the `QCoh(A¹_ℏ/𝔾ₘ)`-action). -/
  hbar_twist (X : Fil) : hbar.app (twist.functor.obj X) = twist.functor.map (hbar.app X)
  /-- The restriction `j^* : Fil C ⥤ C` to the open point `ℏ ≠ 0`. -/
  restriction : Fil ⥤ C
  /-- The pushforward `j_* : C ⥤ Fil C` from the open point. -/
  incl : C ⥤ Fil
  /-- `j^* ⊣ j_*`. -/
  adj : restriction ⊣ incl
  /-- `j_*` is full. -/
  [full : incl.Full]
  /-- `j_*` is faithful. -/
  [faithful : incl.Faithful]
  essImage_incl (X : Fil) : incl.essImage X ↔ IsIso (hbar.app X)

attribute [instance] CategoryFiltration.cat CategoryFiltration.full CategoryFiltration.faithful

/-- A filtration on an object `Y ∈ C`: a filtered object `obj` with `j^* obj ≅ Y`.
See more: Raskin, *W-algebras and Whittaker categories*, Definition A.3.1.
Catalogue: rt-def-filtered-category. -/
structure CategoryFiltration.FiltrationOn {C : Type u} [Category.{v} C]
    (𝓕 : CategoryFiltration.{u, v, u₁} C) (Y : C) : Type (max u₁ v) where
  /-- The filtered object. -/
  obj : 𝓕.Fil
  /-- Its restriction to the open point is `Y`. -/
  iso : 𝓕.restriction.obj obj ≅ Y

/-- A filtered functor over `F : C ⥤ D` (Raskin: `F` with a `QCoh(A¹_ℏ/𝔾ₘ)`-linear
`Fil F : Fil C ⥤ Fil D`): `Fil F` commuting with the twists `− ⊗ O(1)`, carrying `ℏ` to `ℏ`,
and restricting to `F` at the open point.
See more: Raskin, *W-algebras and Whittaker categories*, Definition A.3.1.
Catalogue: rt-def-filtered-category. -/
structure CategoryFiltration.FilteredFunctor {C : Type u} [Category.{v} C] {D : Type u₂}
    [Category.{v₂} D] (𝓕 : CategoryFiltration.{u, v, u₁} C) (𝓖 : CategoryFiltration.{u₂, v₂, u₃} D)
    (F : C ⥤ D) where
  /-- `Fil F : Fil C ⥤ Fil D`. -/
  fil : 𝓕.Fil ⥤ 𝓖.Fil
  /-- `Fil F (X ⊗ O(1)) ≅ Fil F (X) ⊗ O(1)`. -/
  twistIso : 𝓕.twist.functor ⋙ fil ≅ fil ⋙ 𝓖.twist.functor
  hbar_app (X : 𝓕.Fil) : fil.map (𝓕.hbar.app X) ≫ twistIso.hom.app X = 𝓖.hbar.app (fil.obj X)
  /-- `j^* ∘ Fil F ≅ F ∘ j^*`. -/
  restrictionIso : 𝓕.restriction ⋙ F ≅ fil ⋙ 𝓖.restriction

/-- A filtration of an object `X` of a category indexed by a linearly ordered `Λ` (the coweight
lattice with a total order refining the dominance order): an increasing `λ ↦ F_λ X` with
`F_{<λ} X = ⋃_{μ < λ} F_μ X` (the laws of Mathlib's `IsFiltration`).
See more: Bezrukavnikov, *On two geometric realizations of an affine Hecke algebra*, §3.5.4.
Catalogue: rt-def-filtration-object-indexed-coweight-lattice. -/
structure ObjectFiltration (Λ : Type u₁) [LinearOrder Λ] {C : Type u} [Category.{v} C] (X : C) where
  /-- `F_λ X`. -/
  F : Λ → Subobject X
  /-- `F_{<λ} X`. -/
  F_lt : Λ → Subobject X
  mono : Monotone F
  le_F_lt {i j : Λ} : i < j → F i ≤ F_lt j
  F_lt_le (B : Subobject X) (j : Λ) : (∀ i < j, F i ≤ B) → F_lt j ≤ B

/-- The associated graded `gr_λ X = F_λ X / F_{<λ} X` of a `Λ`-filtration in an abelian category.
See more: Bezrukavnikov, *On two geometric realizations of an affine Hecke algebra*, §3.5.4.
Catalogue: rt-def-filtration-object-indexed-coweight-lattice. -/
noncomputable def ObjectFiltration.gr {Λ : Type u₁} [LinearOrder Λ] {C : Type u} [Category.{v} C]
    [Abelian C] {X : C} (𝓕 : ObjectFiltration Λ X) (j : Λ) : C :=
  cokernel (Subobject.ofLE (𝓕.F_lt j) (𝓕.F j) (𝓕.F_lt_le _ j fun _ hi => 𝓕.mono hi.le))

end CategoryTheory

/-- `Fil_ℝ(Vect^fd)`: a finite-dimensional `k`-vector space `V` with an increasing `ℝ`-indexed
filtration by subspaces `F_r V ⊆ V` (`r ≤ s ⇒ F_r V ⊆ F_s V`), exhaustive (`F_r V = V` for some
`r`) and separated (`F_r V = 0` for some `r`); morphisms are the filtration-preserving linear
maps (`RealFilteredFDVect.Hom`). The category is quasi-abelian, not abelian (the source's
⸢abelian⸣ is inexact). Its symmetric monoidal structure
`(V ⊗ W)_r = Σ_{a + b ≤ r} F_a V ⊗ F_b W`, with unit `k` filtered by a jump at `0`, is not
declared here.
See more: Arinkin et al., *The stack of local systems with restricted variation*, §25.4.7–25.4.8.
Catalogue: rt-con-category-filtered-vector-spaces. -/
structure RealFilteredFDVect (k : Type u) [Field k] where
  /-- The underlying vector space `V`. -/
  carrier : Type v
  /-- The additive group structure on `V`. -/
  [isAddCommGroup : AddCommGroup carrier]
  /-- The `k`-vector space structure on `V`. -/
  [isModule : Module k carrier]
  /-- `V` is finite-dimensional. -/
  [isFiniteDimensional : FiniteDimensional k carrier]
  /-- The filtration `r ↦ F_r V`. -/
  F : ℝ → Submodule k carrier
  /-- The filtration is increasing. -/
  mono : Monotone F
  /-- The filtration is exhaustive. -/
  exhaustive : ∃ r, F r = ⊤
  /-- The filtration is separated. -/
  separated : ∃ r, F r = ⊥

attribute [instance] RealFilteredFDVect.isAddCommGroup RealFilteredFDVect.isModule
  RealFilteredFDVect.isFiniteDimensional

namespace RealFilteredFDVect

variable {k : Type u} [Field k]

/-- The underlying vector space of an object of `Fil_ℝ(Vect^fd)`.
See more: Arinkin et al., *The stack of local systems with restricted variation*, §25.4.7.
Catalogue: rt-con-category-filtered-vector-spaces. -/
instance : CoeSort (RealFilteredFDVect.{u, v} k) (Type v) := ⟨carrier⟩

/-- A morphism of `Fil_ℝ(Vect^fd)`: a linear map `f` with `f (F_r V) ⊆ F_r W` for every `r`.
See more: Arinkin et al., *The stack of local systems with restricted variation*, §25.4.7.
Catalogue: rt-con-category-filtered-vector-spaces. -/
@[ext]
structure Hom (V W : RealFilteredFDVect.{u, v} k) where
  /-- The underlying linear map. -/
  hom : V →ₗ[k] W
  /-- The map preserves the filtration. -/
  map_mem {r : ℝ} {x : V} : x ∈ V.F r → hom x ∈ W.F r

/-- `Fil_ℝ(Vect^fd)` is a category: identities and composites of filtration-preserving maps.
See more: Arinkin et al., *The stack of local systems with restricted variation*, §25.4.7.
Catalogue: rt-con-category-filtered-vector-spaces. -/
instance category : Category (RealFilteredFDVect.{u, v} k) where
  Hom := Hom
  id V := ⟨LinearMap.id, fun hx => hx⟩
  comp f g := ⟨g.hom ∘ₗ f.hom, fun hx => g.map_mem (f.map_mem hx)⟩

end RealFilteredFDVect

namespace UniversalEnvelopingAlgebra

/-- The PBW filtration `M_i = F_i U(L) · v` of the submodule generated by `v` in a Lie module `M`;
for `V(g)`, `v = |0⟩`: the span of the PBW monomials `J^{a_1}_{n_1} ⋯ J^{a_m}_{n_m}|0⟩`, `m ≤ i`.
See more: Frenkel, *Langlands correspondence for loop groups*, §2.2.5, p. 47, prose.
Catalogue: rt-con-pbw-filtration-2. -/
noncomputable def cyclicFiltration (R : Type u) (L : Type v) [CommRing R] [LieRing L]
    [LieAlgebra R L] {M : Type w} [AddCommGroup M] [Module R M] [LieRingModule L M]
    [LieModule R L M] (v : M) (i : ℕ) : Submodule R M :=
  (standardFiltration R L i).map
    (LinearMap.applyₗ v ∘ₗ (lift R (LieModule.toEnd R L M)).toLinearMap)

end UniversalEnvelopingAlgebra

/-- The order filtration of the differential operators of a commutative `R`-algebra `A`
(sections of `O_Y`) in `End_R(A)`: `D_0 = {T | [T, a] = 0 ∀ a}`,
`D_{n+1} = {T | [T, a] ∈ D_n ∀ a}`.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke
eigensheaves*, §1.1.4.
Catalogue: rt-def-order-filtration-differential-operators. -/
def Module.End.orderFiltration (R : Type u) (A : Type v) [CommRing R] [CommRing A] [Algebra R A] :
    ℕ → Submodule R (Module.End R A)
  | 0 => ⨅ a : A, LinearMap.ker
      (LinearMap.mulRight R (Algebra.lmul R A a) - LinearMap.mulLeft R (Algebra.lmul R A a))
  | n + 1 => ⨅ a : A, (Module.End.orderFiltration R A n).comap
      (LinearMap.mulRight R (Algebra.lmul R A a) - LinearMap.mulLeft R (Algebra.lmul R A a))

namespace ClassicalLimit

variable (R : Type u) [CommRing R] (A : Type v) [Ring A] [Algebra R[X] A]

/-- The two-sided ideal `ħA` of an algebra `A` over `R[ħ]` (`ħ = X`, central).
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke
eigensheaves*, §3.6.1.
See more: Ben-Zvi–Sakellaridis–Venkatesh, *Relative Langlands duality*, §8.5, before Conj. 8.5.2.
See more: Drinfeld, *Quantum groups* (ICM 1986), equation (3).
Catalogue: rt-con-poisson-bracket-classical-limit-deformation-quantization. -/
def hbarIdeal : TwoSidedIdeal A :=
  .mk' {x | ∃ y : A, x = (X : R[X]) • y} ⟨0, (smul_zero _).symm⟩
    (fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by rw [ha, hb, smul_add]⟩)
    (fun ⟨a, ha⟩ => ⟨-a, by rw [ha, smul_neg]⟩)
    (fun {x _} ⟨b, hb⟩ => ⟨x * b, by rw [hb, mul_smul_comm]⟩)
    (fun {_ y} ⟨a, ha⟩ => ⟨a * y, by rw [ha, smul_mul_assoc]⟩)

end ClassicalLimit
/-- The classical limit `A₀ = A/ħA` of an algebra `A` over `R[ħ]`.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke eigensheaves*,
§3.6.1.
See more: Ben-Zvi–Sakellaridis–Venkatesh, *Relative Langlands duality*, §8.5, before Conj. 8.5.2.
See more: Drinfeld, *Quantum groups* (ICM 1986), equation (3).
Catalogue: rt-con-poisson-bracket-classical-limit-deformation-quantization. -/
abbrev ClassicalLimit (R : Type u) [CommRing R] (A : Type v) [Ring A] [Algebra R[X] A] : Type v :=
  (ClassicalLimit.hbarIdeal R A).ringCon.Quotient

namespace ClassicalLimit

variable (R : Type u) [CommRing R] {A : Type v} [Ring A] [Algebra R[X] A]

/-- The Poisson bracket `{z₁, z₂} = [z̃₁, z̃₂]/ħ mod ħ` on `A₀` for `A` flat over `R[ħ]` with `A₀`
commutative (`hcomm`: every commutator lies in `ħA`), `z̃ᵢ` lifts of `zᵢ`.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke eigensheaves*,
§3.6.1.
See more: Ben-Zvi–Sakellaridis–Venkatesh, *Relative Langlands duality*, §8.5, before Conj. 8.5.2.
See more: Drinfeld, *Quantum groups* (ICM 1986), equation (3).
Catalogue: rt-con-poisson-bracket-classical-limit-deformation-quantization. -/
noncomputable def poissonBracket [Module.Flat R[X] A]
    (hcomm : ∀ a b : A, ∃ c : A, a * b - b * a = (X : R[X]) • c)
    (z₁ z₂ : ClassicalLimit R A) : ClassicalLimit R A :=
  RingCon.mk' _ (hcomm (RingCon.mk'_surjective (c := (hbarIdeal R A).ringCon) z₁).choose
    (RingCon.mk'_surjective (c := (hbarIdeal R A).ringCon) z₂).choose).choose

end ClassicalLimit

/-- A graded `(Ω, 𝔤)`-module (`Ω = Ω_g` graded, `𝔤 = g_Ω = ⨁ᵢ ℒ i` a graded Lie superalgebra with
bracket `bracket`, acting on `Ω` by `ρ` through `Lie_α, i_α`): a graded space `M` with graded
actions of `Ω` and `𝔤`, `[x, y]` acting by the supercommutator and
`x (a m) = (x a) m + (-1)^{|x||a|} a (x m)`.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke eigensheaves*,
§7.13.26.
Catalogue: rt-def-graded-module. -/
structure GradedOmegaModule (k : Type u) [Field k] {Ω : Type v} [Ring Ω] [Algebra k Ω]
    (𝒜 : ℤ → Submodule k Ω) [GradedAlgebra 𝒜] {L : Type w} [AddCommGroup L] [Module k L]
    (ℒ : ℤ → Submodule k L) [DirectSum.Decomposition ℒ] (bracket : L →ₗ[k] L →ₗ[k] L)
    (ρ : L →ₗ[k] Module.End k Ω)
    (M : Type u₁) [AddCommGroup M] [Module k M] (ℳ : ℤ → Submodule k M)
    [DirectSum.Decomposition ℳ] where
  /-- The action of `Ω`. -/
  smulΩ : Ω →ₐ[k] Module.End k M
  smulΩ_mem {i j : ℤ} {a : Ω} {m : M} : a ∈ 𝒜 i → m ∈ ℳ j → smulΩ a m ∈ ℳ (i + j)
  /-- The action of `𝔤`. -/
  act : L →ₗ[k] Module.End k M
  act_mem {i j : ℤ} {x : L} {m : M} : x ∈ ℒ i → m ∈ ℳ j → act x m ∈ ℳ (i + j)
  act_bracket {i j : ℤ} {x y : L} : x ∈ ℒ i → y ∈ ℒ j →
    act (bracket x y) = act x * act y - (-1 : k) ^ (i * j).natAbs • (act y * act x)
  act_smulΩ {i j : ℤ} {x : L} {a : Ω} : x ∈ ℒ i → a ∈ 𝒜 j →
    act x * smulΩ a = smulΩ (ρ x a) + (-1 : k) ^ (i * j).natAbs • (smulΩ a * act x)
