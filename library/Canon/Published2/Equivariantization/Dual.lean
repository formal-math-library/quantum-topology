/-
Duals of equivariant objects.
-/
import Canon.Lemmas.CategoryTheory.ExactPairingHom
import Canon.TensorCat.Equivariantization.Monoidal

/-!
# Duals of equivariant objects

Let a group `G` act on a monoidal category `C`. If the underlying object of an equivariant object
`X` has a dual in `C`, then the dual is again equivariant: `g` acts on it by the transpose of the
inverse of the isomorphism `u_g` of `X`.

## Main definitions

* `Published2.Equivariantization.rightDual X`, `Published2.Equivariantization.leftDual X`: the
  duals of an equivariant object.
-/

noncomputable section

namespace Published2.Equivariantization

open CategoryTheory MonoidalCategory TensorCat Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {T : GroupAction G C}

private theorem rightMate_comm (X : Equivariant T) [HasRightDual X.obj]
    (u : ∀ g, (T.F g).obj X.objᘁ ≅ X.objᘁ)
    (hu : ∀ g, ((u g).hom ⊗ₘ (X.u g).hom) ≫ ε_ X.obj X.objᘁ =
      μ (T.F g) X.objᘁ X.obj ≫ (T.F g).map (ε_ X.obj X.objᘁ) ≫ η (T.F g)) (g h : G) :
    (T.F g).map (u h).hom ≫ (u g).hom = (T.γ g h).hom.app X.objᘁ ≫ (u (g * h)).hom := by
  let _ := Functor.Monoidal.mapExactPairing (T.F h ⋙ T.F g) X.obj X.objᘁ
  let a : (T.F h ⋙ T.F g).obj X.obj ≅ X.obj := (T.F g).mapIso (X.u h) ≪≫ X.u g
  have key (b : (T.F h ⋙ T.F g).obj X.objᘁ ⟶ X.objᘁ)
      (hb : (b ⊗ₘ ((T.F g).map (X.u h).hom ≫ (X.u g).hom)) ≫ ε_ X.obj X.objᘁ =
        μ (T.F h ⋙ T.F g) X.objᘁ X.obj ≫ (T.F h ⋙ T.F g).map (ε_ X.obj X.objᘁ) ≫
          η (T.F h ⋙ T.F g)) :
      b = (ExactPairing.rightMateIso a : (T.F h ⋙ T.F g).obj X.objᘁ ≅ X.objᘁ).hom :=
    ExactPairing.eq_rightMateIso_hom a b hb
  refine (key _ ?_).trans (key _ ?_).symm
  · rw [← tensorHom_comp_tensorHom, Category.assoc, hu, μ_natural_assoc,
      ← Functor.map_comp_assoc, hu]
    simp
  · rw [X.comm, ← tensorHom_comp_tensorHom, Category.assoc, hu,
      ← NatTrans.IsMonoidal.tensor_assoc, ← NatTrans.naturality_assoc, T.γ_app_unit]
    simp

private theorem leftMate_comm (X : Equivariant T) [HasLeftDual X.obj]
    (u : ∀ g, (T.F g).obj (ᘁX.obj) ≅ (ᘁX.obj))
    (hu : ∀ g, ((X.u g).hom ⊗ₘ (u g).hom) ≫ ε_ (ᘁX.obj) X.obj =
      μ (T.F g) X.obj (ᘁX.obj) ≫ (T.F g).map (ε_ (ᘁX.obj) X.obj) ≫ η (T.F g)) (g h : G) :
    (T.F g).map (u h).hom ≫ (u g).hom = (T.γ g h).hom.app (ᘁX.obj) ≫ (u (g * h)).hom := by
  let _ := Functor.Monoidal.mapExactPairing (T.F h ⋙ T.F g) (ᘁX.obj) X.obj
  let b : (T.F h ⋙ T.F g).obj X.obj ≅ X.obj := (T.F g).mapIso (X.u h) ≪≫ X.u g
  have key (a : (T.F h ⋙ T.F g).obj (ᘁX.obj) ⟶ (ᘁX.obj))
      (ha : (((T.F g).map (X.u h).hom ≫ (X.u g).hom) ⊗ₘ a) ≫ ε_ (ᘁX.obj) X.obj =
        μ (T.F h ⋙ T.F g) X.obj (ᘁX.obj) ≫ (T.F h ⋙ T.F g).map (ε_ (ᘁX.obj) X.obj) ≫
          η (T.F h ⋙ T.F g)) :
      a = (ExactPairing.mateIso b : (T.F h ⋙ T.F g).obj (ᘁX.obj) ≅ (ᘁX.obj)).hom :=
    ExactPairing.eq_mateIso_hom b a ha
  refine (key _ ?_).trans (key _ ?_).symm
  · rw [← tensorHom_comp_tensorHom, Category.assoc, hu, μ_natural_assoc,
      ← Functor.map_comp_assoc, hu]
    simp
  · rw [X.comm, ← tensorHom_comp_tensorHom, Category.assoc, hu,
      ← NatTrans.IsMonoidal.tensor_assoc, ← NatTrans.naturality_assoc, T.γ_app_unit]
    simp

/-- The right dual of an equivariant object `X` whose underlying object has a right dual `X*` in
`C`: the object `X*` with the isomorphisms `T_g (X*) ≅ X*` that are the transposes of the inverses
of the isomorphisms `u_g : T_g X ≅ X`. Transposes are taken for the duality of `X` and `X*` and for
its image under the monoidal functor `T_g`, a duality of `T_g X` and `T_g (X*)`.

See more: standard textbooks
Convention: `X*` is a right dual of `X` as in Mathlib, with evaluation `X* ⊗ X ⟶ 𝟙` and coevaluation `𝟙 ⟶ X ⊗ X*`; some authors call it a left dual. -/
def rightDual (X : Equivariant T) [HasRightDual X.obj] : Equivariant T where
  obj := X.objᘁ
  u g :=
    letI := Functor.Monoidal.mapExactPairing (T.F g) X.obj X.objᘁ
    ExactPairing.rightMateIso (X.u g)
  comm := rightMate_comm X _ fun g =>
    let _ := Functor.Monoidal.mapExactPairing (T.F g) X.obj X.objᘁ
    ExactPairing.rightMateIso_comp_evaluation (X.u g)

/-- The left dual of an equivariant object `X` whose underlying object has a left dual `*X` in `C`:
the object `*X` with the isomorphisms `T_g (*X) ≅ *X` that are the transposes of the inverses of
the isomorphisms `u_g : T_g X ≅ X`. Transposes are taken for the duality of `*X` and `X` and for its
image under the monoidal functor `T_g`, a duality of `T_g (*X)` and `T_g X`.

See more: standard textbooks
Convention: `*X` is a left dual of `X` as in Mathlib, with evaluation `X ⊗ *X ⟶ 𝟙` and coevaluation `𝟙 ⟶ *X ⊗ X`; some authors call it a right dual. -/
def leftDual (X : Equivariant T) [HasLeftDual X.obj] : Equivariant T where
  obj := ᘁX.obj
  u g :=
    letI := Functor.Monoidal.mapExactPairing (T.F g) (ᘁX.obj) X.obj
    ExactPairing.mateIso (X.u g)
  comm := leftMate_comm X _ fun g =>
    let _ := Functor.Monoidal.mapExactPairing (T.F g) (ᘁX.obj) X.obj
    ExactPairing.mateIso_comp_evaluation (X.u g)

end Published2.Equivariantization

end
