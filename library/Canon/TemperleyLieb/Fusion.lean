/-
The semisimple quotient of the idempotent completion of the Temperley–Lieb category: the
Karoubi envelope divided by the negligible morphisms, its objects given by the Jones–Wenzl
idempotents, and the tensor product of objects.
-/
import Canon.TemperleyLieb.JonesWenzl
import Canon.TemperleyLieb.Negligible
import Canon.TemperleyLieb.TensorIdeal
import Canon.Lemmas.TemperleyLieb.TensorHom
import Canon.Lemmas.CategoryTheory.KaroubiLinear

namespace TemperleyLiebB

open CategoryTheory

universe u

variable (k : Type u) [CommRing k] (δ : k)

noncomputable instance karoubiLinear : Linear k (Idempotents.Karoubi (TLCat k δ)) :=
  Idempotents.Karoubi.linear k

/-- The relation on the morphisms of the idempotent completion (Karoubi envelope) of the
Temperley–Lieb category by which the negligible morphisms are divided out: two morphisms `f`, `g`
with the same source and target are related when the traces of `f` and of `g` composed with
`h` agree for every morphism `h` back, that is, when the difference of their underlying
morphisms of the Temperley–Lieb category is negligible. The quotient category
`CategoryTheory.Quotient (karoubiNegligibleRel k δ)` is the idempotent completion divided by
its negligible morphisms.

See more: sawin-roots-of-unity p.25
Convention: Sawin's relation is for tilting modules with the quantum trace; here it is on the idempotent completion of the Temperley–Lieb category with the Markov trace, and equal traces of `f` and `g` against every `h` are written as: the difference of the underlying Temperley–Lieb morphisms is negligible. -/
def karoubiNegligibleRel : HomRel (Idempotents.Karoubi (TLCat k δ)) :=
  fun _ _ f g => IsNegligible k δ (f.f - g.f)

instance karoubiNegligibleRel.congruence : Congruence (karoubiNegligibleRel k δ) where
  equivalence :=
    { refl := fun f => by
        unfold karoubiNegligibleRel
        rw [sub_self]
        exact isNegligible_zero
      symm := fun {f g} h => by
        unfold karoubiNegligibleRel at h ⊢
        rw [← neg_sub]
        exact h.neg
      trans := fun {f g h} h₁ h₂ => by
        unfold karoubiNegligibleRel at h₁ h₂ ⊢
        rw [← sub_add_sub_cancel f.f g.f h.f]
        exact h₁.add h₂ }
  comp_left := by
    intro _ _ _ f g g' h
    have h' : IsNegligible k δ (g.f - g'.f) := h
    show IsNegligible k δ (f.f ≫ g.f - f.f ≫ g'.f)
    rw [← Preadditive.comp_sub]
    exact h'.comp_left f.f
  comp_right := by
    intro _ _ _ f f' g h
    have h' : IsNegligible k δ (f.f - f'.f) := h
    show IsNegligible k δ (f.f ≫ g.f - f'.f ≫ g.f)
    rw [← Preadditive.sub_comp]
    exact h'.comp_right g.f

/-- The relation `karoubiNegligibleRel` is compatible with sums. -/
theorem karoubiNegligibleRel.add ⦃P Q : Idempotents.Karoubi (TLCat k δ)⦄ (f₁ f₂ g₁ g₂ : P ⟶ Q)
    (h : karoubiNegligibleRel k δ f₁ f₂) (h' : karoubiNegligibleRel k δ g₁ g₂) :
    karoubiNegligibleRel k δ (f₁ + g₁) (f₂ + g₂) := by
  have h₁ : IsNegligible k δ (f₁.f - f₂.f) := h
  have h₂ : IsNegligible k δ (g₁.f - g₂.f) := h'
  show IsNegligible k δ (f₁.f + g₁.f - (f₂.f + g₂.f))
  rw [add_sub_add_comm]
  exact h₁.add h₂

/-- The relation `karoubiNegligibleRel` is compatible with scalar multiples. -/
theorem karoubiNegligibleRel.smul (r : k) ⦃P Q : Idempotents.Karoubi (TLCat k δ)⦄
    (f₁ f₂ : P ⟶ Q) (h : karoubiNegligibleRel k δ f₁ f₂) :
    karoubiNegligibleRel k δ (r • f₁) (r • f₂) := by
  have h₁ : IsNegligible k δ (f₁.f - f₂.f) := h
  show IsNegligible k δ (r • f₁.f - r • f₂.f)
  rw [← smul_sub]
  exact h₁.smul r

noncomputable instance karoubiNegligibleRel.preadditive :
    Preadditive (Quotient (karoubiNegligibleRel k δ)) :=
  Quotient.preadditive _ (karoubiNegligibleRel.add k δ)

instance karoubiNegligibleRel.functor_additive :
    (Quotient.functor (karoubiNegligibleRel k δ)).Additive :=
  Quotient.functor_additive _ _

noncomputable instance karoubiNegligibleRel.linear :
    Linear k (Quotient (karoubiNegligibleRel k δ)) :=
  Quotient.linear k _ (karoubiNegligibleRel.smul k δ)

open Classical in
/-- The object `(a, f_a)` of the idempotent completion of the Temperley–Lieb category: the object
`a` together with the Jones–Wenzl idempotent `f_a` on `a` strands, the only element that
satisfies `IsJonesWenzlIdempotent` when one does.

See more: Etingof, Nikshych, Ostrik (2005), On fusion categories, Section 2, Examples, item 3
Convention: when no element of the Temperley–Lieb algebra on `a` strands is a Jones–Wenzl idempotent, as on two strands at loop value `0`, the object is `a` with its identity; the idempotent exists for all `a ≤ k + 1` at loop value `2 cos (π / (k + 2))`. -/
noncomputable def jwKaroubi (a : ℕ) : Idempotents.Karoubi (TLCat k δ) :=
  if h : ∃ f : TL k δ a, IsJonesWenzlIdempotent f then
    { X := TLCat.obj k δ a
      p := h.choose
      idem := h.choose_spec.1 }
  else
    { X := TLCat.obj k δ a
      p := 𝟙 _
      idem := Category.comp_id _ }

variable {k δ} in
/-- The tensor product of two objects of the idempotent completion of the Temperley–Lieb
category: `(n, e) ⊗ (n', e') = (n + n', e ⊗ e')`, where `e ⊗ e'` is the juxtaposition of the
two idempotents.

See more: standard textbooks -/
noncomputable def karoubiTensor (P Q : Idempotents.Karoubi (TLCat k δ)) :
    Idempotents.Karoubi (TLCat k δ) where
  X := TLCat.obj k δ (@HAdd.hAdd ℕ ℕ ℕ _ P.X Q.X)
  p := tensorHom (m := P.X) (n := P.X) (m' := Q.X) (n' := Q.X) P.p Q.p
  idem := by
    have h := tensorHom_comp_tensorHom (l := P.X) (m := P.X) (n := P.X) (l' := Q.X) (m' := Q.X)
      (n' := Q.X) P.p P.p Q.p Q.p
    have hP : P.p ≫ P.p = P.p := P.idem
    have hQ : Q.p ≫ Q.p = Q.p := Q.idem
    exact h.trans (congrArg₂ (tensorHom (m := P.X) (n := P.X) (m' := Q.X) (n' := Q.X)) hP hQ)

end TemperleyLiebB
