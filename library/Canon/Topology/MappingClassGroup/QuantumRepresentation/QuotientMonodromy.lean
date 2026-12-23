import Canon.TensorCat.CoendMonodromy

/-!
# The monodromies of a quotient of the coend

In a 2-modular category the coend `F = ∫ L ⊗ L∨` lies in a cocompletion `Ĉ` of `C`, and the
mapping class groups act by means of its quotient `f = F / Ann ω`, an object of `C`.  The
monodromies of `F` (`TensorCat.IsRightMonodromy`, `TensorCat.IsCoendMonodromy`) project to `f`.

## Main definitions

* `ComplementaryLemmas.IsQuotientMonodromy ι i π Ω`: `Ω` is the monodromy `Ω_{f,f}` of `f ⊗ f`.
* `ComplementaryLemmas.IsQuotientRightMonodromy ι i π X Ω`: `Ω` is the right monodromy `Ω^r_{f,X}`.
-/

universe v₁ v₂ u₁ u₂

namespace ComplementaryLemmas

open CategoryTheory MonoidalCategory TensorCat

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  [LeftRigidCategory C] {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  (ι : C ⥤ D) [ι.Monoidal] {F : D} (i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F) {f : C}
  (π : F ⟶ ι.obj f)

/-- The automorphism `Ω` of `f ⊗ f` is the monodromy `Ω_{f,f}` of the quotient `π : F ⟶ f` of the
coend `F = ∫ L ⊗ L∨`: `π` is an epimorphism, and the monodromy of `F ⊗ F` projects to `Ω`.  It winds
the strand `L∨` of a component `L ⊗ L∨` of the first factor round the strand `M` of a component
`M ⊗ M∨` of the second, and leaves the outer strands `L` and `M∨` alone.

Convention: in the source `f` is the quotient of `F` by the annihilator of its pairing, in a 2-modular category; here it is any object of `C` with an epimorphism from `F` along which the monodromy projects.

See more: lyubashenko-invariants-mcg p.7 -/
def IsQuotientMonodromy (Ω : f ⊗ f ≅ f ⊗ f) : Prop :=
  Epi π ∧ ∃ Ω' : F ⊗ F ⟶ F ⊗ F, IsCoendMonodromy ι F i Ω' ∧
    Ω' ≫ (π ⊗ₘ π) = (π ⊗ₘ π) ≫ onTensor ι Ω.hom

/-- The automorphism `Ω` of `f ⊗ X` is the right monodromy `Ω^r_{f,X}` of the quotient `π : F ⟶ f`
of the coend `F = ∫ L ⊗ L∨` and the object `X` of `C`: `π` is an epimorphism, and the right
monodromy of `F ⊗ X` projects to `Ω`.  It winds the strand `L∨` of a component `L ⊗ L∨` round `X`
and leaves the strand `L` alone.

Convention: in the source `f` is the quotient of `F` by the annihilator of its pairing, in a 2-modular category; here it is any object of `C` with an epimorphism from `F` along which the monodromy projects.

See more: lyubashenko-invariants-mcg p.7 -/
def IsQuotientRightMonodromy (X : C) (Ω : f ⊗ X ≅ f ⊗ X) : Prop :=
  Epi π ∧ ∃ Ω' : F ⊗ ι.obj X ⟶ F ⊗ ι.obj X, IsRightMonodromy ι F i X Ω' ∧
    Ω' ≫ π ▷ ι.obj X = π ▷ ι.obj X ≫ onTensor ι Ω.hom

end ComplementaryLemmas
