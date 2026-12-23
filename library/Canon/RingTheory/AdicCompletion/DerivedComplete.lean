import Mathlib.CategoryTheory.MorphismProperty.Ind
import Mathlib.RingTheory.RingHomProperties

noncomputable section

open CategoryTheory

universe u v

namespace Module

variable {A : Type u} [CommRing A] {M : Type v} [AddCommGroup M] [Module A M]

/-- The differential `∏_ℕ M → ∏_ℕ M`, `(m_n)_n ↦ (m_n - f • m_{n+1})_n`, of the two-term complex
computing `T(M, f) = R lim(⋯ →f M →f M)`: its kernel is the limit of the tower (sequences with
`f • m_{n+1} = m_n`) and its cokernel is `lim¹` of the tower.
See more: Bhatt–Morrow–Scholze, Integral p-adic Hodge theory, §6.2, prose (p. 53).
Catalogue: nt-def-derived-complete-module-complex-derived-completeness. -/
def rlimTowerMap (f : A) : (ℕ → M) →ₗ[A] (ℕ → M) :=
  LinearMap.id - f • LinearMap.funLeft A M Nat.succ

/-- `rlimTowerMap f` sends `(m_n)_n` to `(m_n - f • m_{n+1})_n`.
See more: Bhatt–Morrow–Scholze, Integral p-adic Hodge theory, §6.2, prose (p. 53).
Catalogue: nt-def-derived-complete-module-complex-derived-completeness. -/
@[simp]
theorem rlimTowerMap_apply (f : A) (m : ℕ → M) (n : ℕ) :
    rlimTowerMap f m n = m n - f • m (n + 1) :=
  rfl

variable (A) in
/-- An `A`-module `M` is derived `J`-complete: for every `f ∈ J`, the derived limit
`T(M, f) = R lim(⋯ →f M →f M)` vanishes, i.e. both `lim` and `lim¹` of the tower
`⋯ →f M →f M` are zero, i.e. `rlimTowerMap f` is bijective. Equivalently
`Ext^i_A(A_f, M) = 0` for `i = 0, 1` and all `f ∈ J`, i.e. `M[0] → M̂[0]` is a
quasi-isomorphism when `J` is finitely generated.
See more: Bhatt–Morrow–Scholze, Integral p-adic Hodge theory, §6.2, prose (p. 53).
Catalogue: nt-def-derived-complete-module-complex-derived-completeness. -/
def IsDerivedComplete (J : Ideal A) (M : Type v) [AddCommGroup M] [Module A M] : Prop :=
  ∀ f ∈ J, Function.Bijective (rlimTowerMap (M := M) f)

end Module

namespace RingHom

/-- A ring map `φ : A → B` is a Zariski localization (a finite product of principal
localizations): for some `f_1, …, f_n ∈ A` (`n = 0` allowed) there is a ring isomorphism
`B ≅ ∏_{i=1}^n A_{f_i}` carrying `φ` to the diagonal localization map.
See more: Bhatt–Scholze, Prisms and prismatic cohomology, footnote 8 (attached to Lemma 3.1).
Catalogue: nt-def-ind-zariski-localization. -/
def IsZariskiLocalization {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) : Prop :=
  ∃ (n : ℕ) (f : Fin n → A) (e : B ≃+* ∀ i, Localization.Away (f i)),
    e.toRingHom.comp φ = algebraMap A (∀ i, Localization.Away (f i))

end RingHom

namespace Algebra

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

/-- An `A`-algebra `B` is an ind-(Zariski localization): `B` is a filtered colimit, along
`A`-algebra maps, of `A`-algebras of the form `B_j = ∏_{i=1}^{n_j} A_{f_i}`; i.e. `A → B` lies in
`MorphismProperty.ind` of `RingHom.IsZariskiLocalization` in `CommRingCat`.
See more: Bhatt–Scholze, Prisms and prismatic cohomology, footnote 8 (attached to Lemma 3.1).
Catalogue: nt-def-ind-zariski-localization. -/
def IsIndZariskiLocalization : Prop :=
  MorphismProperty.ind.{u} (RingHom.toMorphismProperty RingHom.IsZariskiLocalization)
    (CommRingCat.ofHom (algebraMap A B))

end Algebra
