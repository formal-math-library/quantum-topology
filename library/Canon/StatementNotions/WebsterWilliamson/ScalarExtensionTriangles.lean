import Canon.Lemmas.StatementNotions.WebsterWilliamson.BaseChange.Arrows
import Canon.Lemmas.StatementNotions.WebsterWilliamson.BaseChange.Triangles

/-!
# The triangulated structure of an extension of scalars

Let `C` be a triangulated category that is linear over a ring `R`, and `A` a field of characteristic
zero that is algebraic over `R`. The idempotent completion of the extension of scalars of `C` to `A`
is triangulated: its distinguished triangles are the direct summands of those of `C`.
-/

open CategoryTheory Limits Idempotents Pretriangulated

namespace WebsterWilliamson.ScalarExtension

variable {R A C : Type*} [CommRing R] [Field A] [Algebra R A] [Category* C] [Preadditive C]
  [Linear R C] [HasZeroObject C]

instance : HasZeroObject (Karoubi (ScalarExtension R A C)) :=
  ⟨_, (toKaroubi _).map_isZero (isZero_zero (ScalarExtension R A C))⟩

variable [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [∀ n : ℤ, (shiftFunctor C n).Linear R] [Pretriangulated C] [FaithfulSMul R A]

theorem extends_mapTriangle_toKaroubi {U V : Triangle C} (hU : U ∈ distTriang C)
    (hV : V ∈ distTriang C) : ((of R A C ⋙ toKaroubi _).mapTriangle.obj U).Extends
      ((of R A C ⋙ toKaroubi _).mapTriangle.obj V) := by
  have := Module.Flat.of_faithfulSMul R A
  have h : U.Extends V := fun a b hab ↦ by
    obtain ⟨c, h₁, h₂⟩ := complete_distinguished_triangle_morphism U V hU hV a b hab
    exact ⟨⟨a, b, c, hab, h₁, h₂⟩, rfl, rfl⟩
  have e := Functor.mapTriangleCompIso (of R A C) (toKaroubi _)
  exact ((extends_mapTriangle h).map (toKaroubi _)).of_retract (.ofIso (e.app U)) (.ofIso (e.app V))

theorem exists_hom₃ (T T' : Triangle (Karoubi (ScalarExtension R A C)))
    (hT : (of R A C ⋙ toKaroubi _).IsRetractTriangle T)
    (hT' : (of R A C ⋙ toKaroubi _).IsRetractTriangle T') (a : T.obj₁ ⟶ T'.obj₁)
    (b : T.obj₂ ⟶ T'.obj₂) (h : T.mor₁ ≫ b = a ≫ T'.mor₁) : ∃ c : T.obj₃ ⟶ T'.obj₃,
      T.mor₂ ≫ c = b ≫ T'.mor₂ ∧ T.mor₃ ≫ a⟦1⟧' = c ≫ T'.mor₃ := by
  obtain ⟨f, rfl, rfl⟩ := hT.extends (fun _ hU _ ↦ extends_mapTriangle_toKaroubi hU) hT' a b h
  exact ⟨f.hom₃, f.comm₂, f.comm₃⟩

variable [CharZero A] [Algebra.IsAlgebraic R A]

theorem exists_isRetractTriangle {P Q : Karoubi (ScalarExtension R A C)} (f : P ⟶ Q) :
    ∃ (Z : _) (g : Q ⟶ Z) (h : Z ⟶ P⟦(1 : ℤ)⟧),
      (of R A C ⋙ toKaroubi _).IsRetractTriangle (.mk f g h) := by
  obtain ⟨X, Y, g, ⟨r⟩⟩ := exists_retractArrow f.f
  exact Functor.exists_isRetractTriangle (fun _ hU _ ↦ extends_mapTriangle_toKaroubi hU) f g
    ((Karoubi.retractArrow f).trans (r.map (toKaroubi _)))

/-- The distinguished triangles of the idempotent completion of an extension of scalars are the
direct summands of the distinguished triangles of the category. -/
noncomputable instance : Pretriangulated (Karoubi (ScalarExtension R A C)) where
  distinguishedTriangles :=
    {T | ∃ U ∈ distTriang C, Nonempty (Retract T ((of R A C ⋙ toKaroubi _).mapTriangle.obj U))}
  isomorphic_distinguished _ h _ e := Functor.IsRetractTriangle.of_retract h (.ofIso e)
  contractible_distinguished X := Functor.isRetractTriangle_contractible X.retract
  distinguished_cocone_triangle := exists_isRetractTriangle
  rotate_distinguished_triangle _ := Functor.isRetractTriangle_rotate_iff.symm
  complete_distinguished_triangle_morphism := exists_hom₃

instance : (of R A C ⋙ toKaroubi _).IsTriangulated where
  map_distinguished U hU := ⟨U, hU, ⟨.refl _⟩⟩

end WebsterWilliamson.ScalarExtension
