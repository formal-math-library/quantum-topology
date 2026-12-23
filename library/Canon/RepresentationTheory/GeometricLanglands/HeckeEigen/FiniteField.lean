import Canon.NumberTheory.Automorphic.FunctionField.Unramified
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open CategoryTheory MonoidalCategory MeasureTheory

noncomputable section

universe u

namespace CategoryTheory.Functor

variable (G : CommRingCat.{u} ⥤ GrpCat.{u}) {K A : CommRingCat.{u}} (ι : K ⟶ A)

/-- The automorphic functions for `G`: the `E`-valued functions on `G(A)` invariant under left
translation by `G(K)` (through `G(ι)`), i.e. the functions on `[G] = G(K)\G(A)`. No smoothness,
growth or `K`-finiteness is imposed; `G` reductive is a hypothesis of the characterisations.
See more: ben-zvi-sakellaridis-venkatesh-relative, §1.1.1, unnumbered.
Catalogue: rt-def-automorphic-functions-g. -/
def automorphicFunctions (E : Type*) [Field E] : Submodule E (G.obj A → E) where
  carrier := {f | ∀ (γ : G.obj K) (g : G.obj A), f ((G.map ι).hom γ * g) = f g}
  zero_mem' _ _ := rfl
  add_mem' hf hf' γ g := by simp only [Pi.add_apply, hf γ g, hf' γ g]
  smul_mem' c f hf γ g := by simp only [Pi.smul_apply, hf γ g]

/-- Notation plumbing: membership in `automorphicFunctions` is left `G(K)`-invariance.
See more: ben-zvi-sakellaridis-venkatesh-relative, §1.1.1, unnumbered.
Catalogue: rt-def-automorphic-functions-g. -/
@[simp] theorem mem_automorphicFunctions {E : Type*} [Field E] (f : G.obj A → E) :
    f ∈ G.automorphicFunctions ι E ↔ ∀ γ g, f ((G.map ι).hom γ * g) = f g := Iff.rfl

/-- The kernel `K_f(x, y) = Σ_{γ ∈ G(K)} f(x⁻¹ γ y)` of right convolution by `f` on `[G]`; a
`tsum`, junk `0` when not summable.
See more: ben-zvi-sakellaridis-venkatesh-relative, §1.1.1, unnumbered.
Catalogue: rt-def-arthur-selberg-trace-formula. -/
def automorphicKernel (f : G.obj A → ℂ) (x y : G.obj A) : ℂ :=
  ∑' γ : G.obj K, f (x⁻¹ * (G.map ι).hom γ * y)

/-- The trace formula for `G`, its output the number `J(f) = ∫_{[G]} K_f(x, x) dx`, integrated
over a set `D` (a fundamental domain for `G(K)` in `G(A)`) against `μ` (a Haar measure). This is
Selberg's untruncated trace (compact `[G]`); Arthur's truncation is not included.
See more: ben-zvi-sakellaridis-venkatesh-relative, §1.1.1, unnumbered.
Catalogue: rt-def-arthur-selberg-trace-formula. -/
def traceFormula [MeasurableSpace (G.obj A)] (μ : Measure (G.obj A)) (D : Set (G.obj A))
    (f : G.obj A → ℂ) : ℂ :=
  ∫ x in D, G.automorphicKernel ι f x x ∂μ

end CategoryTheory.Functor

namespace FunctionField

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {E : Type*} [Field E]

/-- `f_σ` for a character `σ : W → E^×` of the Galois (or Weil) group `W` and Frobenius elements
`frob x ∈ W`: the function on divisors `D = Σ n_x x` (`F^×\A^×/O^× = Pic(X)(𝔽_q)` is their
quotient by principal divisors), `f_σ(D) = Π_x σ(Fr_x)^{n_x}`, the trace of Frobenius on the stalk
of `Aut_E` at `O(D)`. `D ↦ D + x` is `L ↦ L(x)`.
See more: frenkel-lectures-langlands-cft, §4.2, p. 50.
Catalogue: rt-con-hecke-eigenfunction-f-attached-aut-e-x-finite-field. -/
def rankOneHeckeEigenfunction {W : Type*} [Group W] (σ : W →* Eˣ) (frob : Place k F → W)
    (D : Place k F →₀ ℤ) : E :=
  ((D.prod fun x n => σ (frob x) ^ n : Eˣ) : E)

end FunctionField

variable {A Z : Type*} [Group A] [CommGroup Z] {R S : Type u} [CommRing R] [CommRing S]
  [Algebra R S]

/-- The line bundle on `Spec R` attached to a function `χ : A → R^×` (a character) and a cover
`Spec S → Spec R` with group `A` acting by `ρ`: the `χ`-isotypic part `{s | ρ a s = χ(a) s}` of
`S`, an `R`-submodule.
See more: ben-zvi-sakellaridis-venkatesh-relative, Remark C.3.8 (continued).
See more: ben-zvi-sakellaridis-venkatesh-relative, Remark 11.7.1, eq. (11.30).
Catalogue: rt-con-tensor-action-bun-z-qc-via-abelian-duality,
rt-con-description-bun-z-2-action-qc-via-double-covers. -/
def MonoidHom.characterLine (ρ : A →* (S ≃ₐ[R] S)) (χ : A → Rˣ) : Submodule R S where
  carrier := {s | ∀ a, ρ a s = (χ a : R) • s}
  zero_mem' a := by rw [map_zero, smul_zero]
  add_mem' hs ht a := by rw [map_add, hs a, ht a, smul_add]
  smul_mem' c s hs a := by rw [map_smul, hs a, smul_comm]

/-- Membership in `characterLine` is the `χ`-eigen-equation for every `a`.
See more: ben-zvi-sakellaridis-venkatesh-relative, Remark C.3.8 (continued).
See more: ben-zvi-sakellaridis-venkatesh-relative, Remark 11.7.1, eq. (11.30).
Catalogue: rt-con-tensor-action-bun-z-qc-via-abelian-duality,
rt-con-description-bun-z-2-action-qc-via-double-covers. -/
@[simp] theorem MonoidHom.mem_characterLine (ρ : A →* (S ≃ₐ[R] S)) (χ : A → Rˣ) (s : S) :
    s ∈ ρ.characterLine χ ↔ ∀ a, ρ a s = (χ a : R) • s := Iff.rfl

namespace GeometricLanglands

/-- The electric flux line `L_P` on `Loc_Ǧ = Spec R` of `P ∈ Bun_{Z(G)}` (iso classes `Z`): the
Weil pairing `w` makes `P` a character of `A = π_0 Bun_{Z(G)^∨}`, and `L_P` is the line bundle of
that character on the `A`-torsor `Spec S` of lifts to the extension of `Ǧ` by `Z(G)^∨`.
See more: ben-zvi-sakellaridis-venkatesh-relative, Remark C.3.8 (continued).
Catalogue: rt-con-tensor-action-bun-z-qc-via-abelian-duality. -/
def electricFluxLine (ρ : A →* (S ≃ₐ[R] S)) (w : Z →* A →* Rˣ) (P : Z) : Submodule R S :=
  ρ.characterLine (w P)

/-- The electric flux action of `P ∈ Bun_{Z(G)}` on quasicoherent sheaves on `Loc_Ǧ = Spec R`:
tensoring with the electric flux line, `M ↦ L_P ⊗_R M`.
See more: ben-zvi-sakellaridis-venkatesh-relative, Remark C.3.8 (continued).
Catalogue: rt-con-tensor-action-bun-z-qc-via-abelian-duality. -/
def electricFluxAction (ρ : A →* (S ≃ₐ[R] S)) (w : Z →* A →* Rˣ) (P : Z) :
    ModuleCat.{u} R ⥤ ModuleCat.{u} R :=
  tensorLeft (ModuleCat.of R (electricFluxLine ρ w P))

/-- The line on `Loc_{G_m} = Spec R` of a `Z/2`-bundle `P ∈ H = H¹(Σ, Z/2)` (eq. (11.30)): the
cover `Spec S` of lifts along `x ↦ x²` has Galois group `H` (acting by `ρ`), and `P` gives the
character `a ↦ (-1)^{⟨P, a⟩}` through the cup (Weil) pairing `cup`. Pulling back along `η̌` is
base change `R' ⊗_R -`.
See more: ben-zvi-sakellaridis-venkatesh-relative, Remark 11.7.1, eq. (11.30).
Catalogue: rt-con-description-bun-z-2-action-qc-via-double-covers. -/
def doubleCoverLine {H : Type*} [AddCommGroup H] (ρ : Multiplicative H →* (S ≃ₐ[R] S))
    (cup : H →+ H →+ ZMod 2) (P : H) : Submodule R S :=
  ρ.characterLine fun a => (-1) ^ (cup P a.toAdd).val

end GeometricLanglands
