import Canon.RepresentationTheory.GeometricLanglands.CriticalLevel.Center
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.RingTheory.Ideal.Quotient.Defs

noncomputable section

universe u w

open CategoryTheory

namespace LieAlgebra

/-- The quotients `Z ↠ Z^ordk ↠ Z^RS ↠ Z^nilp ↠ Z^reg` of the centre `Z = Z_𝔤 ≃ Fun Op_ǧ(D×)`,
recorded by their kernels: `I^ordk` (`k ≥ 1`) cuts out `Op^ordk`, `I^nilp` cuts out `Op^nilp`,
`I^reg` cuts out `Op^reg`; `Op^RS = Op^ord1`. The ind-scheme `Op(D×)` is the union of the
`Op^ordk`, so the `I^ordk` meet in `0`.
See more: frenkel-gaitsgory-local-geometric-langlands, §7.1, prose (p. 52).
Catalogue: rt-def-discrete-z-g-modules-quotients-z-g-reg-z-g-nilp-z-g-rs-z-g-o. -/
structure OperQuotients (Z : Type u) [CommRing Z] where
  /-- `I^reg = ker(Z ↠ Z^reg)`, the ideal of `Op^reg`. -/
  reg : Ideal Z
  /-- `I^nilp = ker(Z ↠ Z^nilp)`, the ideal of `Op^nilp`. -/
  nilp : Ideal Z
  /-- `I^ordk = ker(Z ↠ Z^ordk)` for `k ≥ 1`, the ideal of `Op^ordk`. -/
  ord : ℕ+ → Ideal Z
  /-- `Op^ordk ⊂ Op^ordl` for `k ≤ l`. -/
  ord_antitone : Antitone ord
  /-- `Op^nilp ⊂ Op^RS = Op^ord1`. -/
  ord_one_le_nilp : ord 1 ≤ nilp
  /-- `Op^reg ⊂ Op^nilp`. -/
  nilp_le_reg : nilp ≤ reg
  /-- `Op(D×) = ⋃_k Op^ordk`: a function vanishing on every `Op^ordk` is zero. -/
  iInf_ord : ⨅ k, ord k = ⊥

namespace OperQuotients

variable {Z : Type u} [CommRing Z] (Q : OperQuotients Z)

/-- The levels `reg`, `nilp`, `RS`, `ordk` (`k ≥ 1`) of the oper chain
`Op^reg ⊂ Op^nilp ⊂ Op^RS ⊂ Op^ordk`, indexing the quotients `Z^•` and the functors `ı^•_!`.
See more: frenkel-gaitsgory-local-geometric-langlands, §7.1, prose (p. 52).
Catalogue: rt-def-discrete-z-g-modules-quotients-z-g-reg-z-g-nilp-z-g-rs-z-g-o. -/
inductive Level
  /-- Regular opers `Op^reg`. -/
  | reg
  /-- Nilpotent opers `Op^nilp`. -/
  | nilp
  /-- Opers with regular singularities `Op^RS = Op^ord1`. -/
  | rs
  /-- Opers with a pole of order at most `k`, `Op^ordk`. -/
  | ord (k : ℕ+)

/-- The kernel `I^• = ker(Z ↠ Z^•)` at a level: `Z^reg = Z ⧸ Q.ideal .reg`, `Z^nilp`, `Z^RS`,
`Z^ordk = Z ⧸ Q.ideal (.ord k)`; `ı^•` is `Spec` of `Ideal.Quotient.mk (Q.ideal •)`.
See more: frenkel-gaitsgory-local-geometric-langlands, §7.1, prose (p. 52).
Catalogue: rt-def-discrete-z-g-modules-quotients-z-g-reg-z-g-nilp-z-g-rs-z-g-o. -/
def ideal : Level → Ideal Z
  | .reg => Q.reg
  | .nilp => Q.nilp
  | .rs => Q.ord 1
  | .ord k => Q.ord k

/-- A `Z`-module is discrete if it is the union of the submodules on which `Z` acts through a
finite-level quotient `Z^ordk`: every vector is killed by `I^ordk` for some `k ≥ 1`.
See more: frenkel-gaitsgory-local-geometric-langlands, §7.1, prose (p. 52).
Catalogue: rt-def-discrete-z-g-modules-quotients-z-g-reg-z-g-nilp-z-g-rs-z-g-o. -/
def IsDiscrete (M : Type w) [AddCommGroup M] [Module Z M] : Prop :=
  ∀ m : M, ∃ k : ℕ+, ∀ z ∈ Q.ord k, z • m = 0

/-- The category `Z_𝔤-mod` of discrete `Z`-modules, a full subcategory of `ModuleCat.{w} Z`.
See more: frenkel-gaitsgory-local-geometric-langlands, §7.1, prose (p. 52).
Catalogue: rt-def-discrete-z-g-modules-quotients-z-g-reg-z-g-nilp-z-g-rs-z-g-o. -/
abbrev DiscreteModule : Type _ :=
  ObjectProperty.FullSubcategory fun M : ModuleCat.{w} Z ↦ Q.IsDiscrete M

/-- The direct image `ı^•_! : Z^•-mod → Z_𝔤-mod` (into `DiscreteModule`) along the closed
embedding `ı^• : Spec Z^• → Spec Z_𝔤`: a `Z^•`-module viewed as a `Z`-module through `Z ↠ Z^•`;
it is discrete since `I^•` contains some `I^ordk`.
See more: frenkel-gaitsgory-local-geometric-langlands, §7.1, prose (p. 52).
Catalogue: rt-def-discrete-z-g-modules-quotients-z-g-reg-z-g-nilp-z-g-rs-z-g-o. -/
def directImage (l : Level) : ModuleCat.{w} (Z ⧸ Q.ideal l) ⥤
    ObjectProperty.FullSubcategory fun M : ModuleCat.{w} Z ↦ Q.IsDiscrete M :=
  ObjectProperty.lift _ (ModuleCat.restrictScalars (Ideal.Quotient.mk (Q.ideal l)))
    fun M ↦ by
      obtain ⟨k, hk⟩ : ∃ k, Q.ord k ≤ Q.ideal l := by
        cases l <;> first
          | exact ⟨_, le_rfl⟩
          | exact ⟨1, Q.ord_one_le_nilp⟩
          | exact ⟨1, Q.ord_one_le_nilp.trans Q.nilp_le_reg⟩
      refine fun m ↦ ⟨k, fun z hz ↦ ?_⟩
      change Ideal.Quotient.mk (Q.ideal l) z • (m : M) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hk hz), zero_smul]

end OperQuotients

end LieAlgebra
