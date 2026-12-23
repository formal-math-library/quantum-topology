/-
Algebras over little discs, moved by isometries.
-/
import Canon.Lemmas.InfinityCat.NFinOperad
import Canon.Published5.LittleDiscs

/-!
# Algebras over little discs, moved by isometries

A linear isometry of `ℝ^n` acts on the ∞-operad of little `n`-discs over the pointed finite sets,
so an algebra over little discs can be restricted along it.

## Main definitions

* `Published5.DiscAlgebra n q`: the algebras over little `n`-discs in an ∞-operad with the
  structure map `q`, such as a symmetric monoidal ∞-category.
* `Published5.DiscAlgebra.moved g A`: the algebra `A` restricted along the action of `g`.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite InfinityCat

noncomputable section

namespace Published5

/-- A map of ∞-operads preceded by an isomorphism over the pointed finite sets is a map of
∞-operads. -/
theorem isOperadMap_iso_hom_comp {O O' P : SSet.{u}} {p : O ⟶ NFin.{u}} {p' : O' ⟶ NFin.{u}}
    {q : P ⟶ NFin.{u}} (e : O ≅ O') (he : e.hom ≫ p' = p) {F : O' ⟶ P} (hF : IsOperadMap p' q F) :
    IsOperadMap p q (e.hom ≫ F) := by
  refine ⟨by rw [Category.assoc, hF.1, he], fun x hx => hF.2 _ ⟨?_, ?_⟩⟩
  · have h := congrArg (fun F => F.app _ x) he
    exact h ▸ hx.1
  · exact isCoCartesianEdge_of_iso (p := p') (.refl _) (.refl _) rfl
      (isCocartesianEdge_of_iso e (.refl NFin) he hx.2)

namespace LittleDiscs

variable {n : ℕ} (g : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))

/-- The action of a linear isometry on the ∞-operad of little discs in the universe `u`. -/
def liftIso : LittleDiscsOperad.lift.{u} n ≅ LittleDiscsOperad.lift.{u} n :=
  SSet.uliftFunctor.{u, 0}.mapIso (moveIso g)

theorem liftIso_hom_comp_liftProj : (liftIso.{u} g).hom ≫ LittleDiscsOperad.liftProj.{u} n =
    LittleDiscsOperad.liftProj.{u} n := by
  ext d x
  exact congrArg (fun y => (y ⋙ LittleCubesOperad.liftFinPtd : ComposableArrows FinPtd.{u} _))
    (congrArg (fun F => F.app d x.down) (moveMap_comp_proj g))

theorem isOperadMap_liftIso_hom_comp {X : SSet.{u}} {q : X ⟶ NFin.{u}}
    {F : LittleDiscsOperad.lift.{u} n ⟶ X} (hF : IsOperadMap (LittleDiscsOperad.liftProj n) q F) :
    IsOperadMap (LittleDiscsOperad.liftProj n) q ((liftIso g).hom ≫ F) :=
  isOperadMap_iso_hom_comp (liftIso g) (liftIso_hom_comp_liftProj g) hF

end LittleDiscs

/-- An algebra over the ∞-operad of little `n`-discs in the ∞-operad with the structure map `q`: a
map of ∞-operads from little discs to it.  The algebras in a symmetric monoidal ∞-category `C` are
those for its structure map `C.proj`. -/
abbrev DiscAlgebra (n : ℕ) {P : SSet.{u}} (q : P ⟶ NFin.{u}) : Type u :=
  (operadAlgebras (LittleDiscsOperad.liftProj.{u} n) q : SSet.{u}) _⦋0⦌

namespace DiscAlgebra

variable {n : ℕ} {P : SSet.{u}} {q : P ⟶ NFin.{u}}

/-- The map of ∞-operads that an algebra is. -/
def toMap (A : DiscAlgebra n q) : LittleDiscsOperad.lift.{u} n ⟶ P :=
  (homVertexEquiv _ _).symm A.1

theorem isOperadMap_toMap (A : DiscAlgebra n q) :
    IsOperadMap (LittleDiscsOperad.liftProj n) q A.toMap :=
  (vertex_mem_fullSubcomplex_iff _).1 A.2.2

/-- The algebra given by a map of ∞-operads. -/
def ofMap (F : LittleDiscsOperad.lift.{u} n ⟶ P)
    (hF : IsOperadMap (LittleDiscsOperad.liftProj n) q F) : DiscAlgebra n q :=
  ⟨homVertexEquiv _ _ F, (vertex_mem_fibre_iff _ _ _).2 (congrArg (homVertexEquiv _ _) hF.1),
    (vertex_mem_fullSubcomplex_iff _).2 (by
      change IsOperadMap _ _ ((homVertexEquiv _ _).symm (homVertexEquiv _ _ F))
      rwa [Equiv.symm_apply_apply])⟩

/-- The algebra `A` over little `n`-discs restricted along the action of a linear isometry `g` of
`ℝ^n` on little discs: as a map of ∞-operads, the action of `g` followed by `A`.  So little discs
act on the new algebra as the discs moved by `g` act on `A`.

See more: lurie-ha p.864
See more: lurie-classification-tft-cobordism-hypothesis p.89
Convention: Higher Algebra, Remark 5.2.5.20, composes algebras over little cubes with the automorphism of one reflection; here algebras over little discs are composed with that of any linear isometry. -/
def moved (g : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (A : DiscAlgebra n q) :
    DiscAlgebra n q :=
  ofMap ((LittleDiscs.liftIso g).hom ≫ A.toMap)
    (LittleDiscs.isOperadMap_liftIso_hom_comp g A.isOperadMap_toMap)

end DiscAlgebra

end Published5
