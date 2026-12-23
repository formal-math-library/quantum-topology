/-
The monoidal category of bimodules over two commutative algebras of a braided category.
-/
import Canon.Lemmas.DefectTQFT.BimodulesOverPair.Linear
import Canon.Lemmas.DefectTQFT.BimodulesOverPair.Monoidal

/-!
# Bimodules over two commutative algebras, tensored over both

Let `A` and `B` be commutative Δ-separable Frobenius algebras of an idempotent complete braided
category `E`.  The category of `A`–`B`-bimodules is monoidal: the product of `X` and `Y` is the
image of the idempotent of `X ⊗ Y` in which the legs of the copairing of `A` act from the left on
`X` and, after passing over `X`, on `Y`, and those of `B` from the right on `Y` and, after passing
under `Y`, on `X`; the unit is `A ⊗ B`.

* `DefectTQFT.BimodulesOverPair hA hB`: this monoidal category.
* `DefectTQFT.BimodulesOverPair.underlying`: the lax monoidal functor to underlying objects, with
  the projections as comparison morphisms.
-/

universe w v u

namespace DefectTQFT

open CategoryTheory MonoidalCategory MonObj ComonObj

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]
  [IsIdempotentComplete E] {A B : E} [FrobeniusObj A] [FrobeniusObj B] [IsCommMonObj A]
  [IsCommMonObj B]

/-- **Bimodules over a pair** of Δ-separable Frobenius algebras `A`, `B`: the type of
`A`–`B`-bimodules, kept apart from `Bimod` so that for commutative `A` and `B` it can carry the
product over both algebras (`DefectTQFT.BimodulesOverPair.monoidalCategory`).

See more: kmrs-domain-walls-between p.9 -/
def BimodulesOverPair (_hA : Δ[A] ≫ μ[A] = 𝟙 A) (_hB : Δ[B] ≫ μ[B] = 𝟙 B) :=
  Bimod (Mon.mk A) (Mon.mk B)

namespace BimodulesOverPair

variable (hA : Δ[A] ≫ μ[A] = 𝟙 A) (hB : Δ[B] ≫ μ[B] = 𝟙 B)

/-- Bimodules over a pair are bimodules. -/
instance category : Category.{v} (BimodulesOverPair hA hB) :=
  inferInstanceAs (Category (Bimod (Mon.mk A) (Mon.mk B)))

/-- A bimodule over the pair as a bimodule. -/
def bimod : BimodulesOverPair hA hB ⥤ Bimod (Mon.mk A) (Mon.mk B) :=
  𝟭 (Bimod (Mon.mk A) (Mon.mk B))

instance : (bimod hA hB).IsEquivalence :=
  inferInstanceAs (𝟭 (Bimod (Mon.mk A) (Mon.mk B))).IsEquivalence

/-- The category of bimodules over a pair is monoidal: the product of two bimodules is the image of
the idempotent in which the copairings of `A` and of `B` act on both factors, with the outer
actions, the unit is `A ⊗ B`, and associator and unitors are induced by those of `E` and by the
actions.

See more: kmrs-domain-walls-between p.25; kmrs-domain-walls-between p.26
Convention: the strand of `A` passes over and that of `B` under the factor between, where `β_ X Y` carries `X` over `Y`; the image of the idempotent is a chosen splitting, unique up to a unique compatible isomorphism. -/
noncomputable instance monoidalCategory : MonoidalCategory (BimodulesOverPair hA hB) :=
  monoidalBimod hA hB

section Linear

variable [Preadditive E] [MonoidalPreadditive E]

instance preadditive : Preadditive (BimodulesOverPair hA hB) where
  homGroup X Y := Equiv.addCommGroup (homEquivBimodMaps X Y)
  add_comp _ _ _ _ _ _ := Bimod.hom_ext _ _ (Preadditive.add_comp ..)
  comp_add _ _ _ _ _ _ := Bimod.hom_ext _ _ (Preadditive.comp_add ..)

instance monoidalPreadditive : MonoidalPreadditive (BimodulesOverPair hA hB) :=
  monoidalPreadditiveBimod hA hB

variable (k : Type w) [Semiring k] [Linear k E] [MonoidalLinear k E]

instance instLinear : Linear k (BimodulesOverPair hA hB) where
  homModule X Y :=
    letI : SMul k (X ⟶ Y) := ⟨fun r f => ⟨r • f.hom,
      by simpa using congrArg (r • ·) f.left_act_hom,
      by simpa using congrArg (r • ·) f.right_act_hom⟩⟩
    Function.Injective.module k ⟨⟨Bimod.Hom.hom, rfl⟩, fun _ _ => rfl⟩
      (fun _ _ h => Bimod.hom_ext _ _ h) fun _ _ => rfl
  smul_comp _ _ _ _ _ _ := Bimod.hom_ext _ _ (Linear.smul_comp ..)
  comp_smul _ _ _ _ _ _ := Bimod.hom_ext _ _ (Linear.comp_smul ..)

instance monoidalLinear : MonoidalLinear k (BimodulesOverPair hA hB) :=
  monoidalLinearBimod hA hB k

end Linear

/-- The underlying object in `E` of a bimodule over the pair. -/
def underlying : BimodulesOverPair hA hB ⥤ E :=
  bimod hA hB ⋙ Bimod.forget (Mon.mk A)

/-- Taking underlying objects is lax monoidal, by the projections and the product of the units. -/
noncomputable instance underlyingLaxMonoidal : (underlying hA hB).LaxMonoidal :=
  laxForget hA hB

/-- The comparison of underlying objects is the projection. -/
theorem μ_underlying (X Y : BimodulesOverPair hA hB) :
    Functor.LaxMonoidal.μ (underlying hA hB) X Y = proj hA hB X Y := rfl

end BimodulesOverPair

end DefectTQFT
