import Canon.StandardForms.AnySize.Algebras.Proofs.FibreBimodules
import Canon.CobordismGeneral.Algebras.Proofs.HomHoCat
import Canon.StandardForms.AnySize.Algebras.Proofs.Objects
import Canon.StandardForms.AnySize.Algebras.Proofs.VertexLift

/-!
# The categories of morphisms between algebras in the model

In the model the homotopy category of the space of arrows between the objects of two algebras is
the category of their bimodules.  Identity arrows go to regular bimodules and composition witnesses
to relative tensor products.

## Main results

* `StandardForms.AnySize.Algebras.modelHomEquiv`: the equivalence.
* `StandardForms.AnySize.Algebras.nonempty_modelHomEquiv_idHom_iso`
* `StandardForms.AnySize.Algebras.nonempty_modelHomEquiv_comp_iso`
-/

universe u

open CategoryTheory Simplicial Opposite Morita HigherCat HigherCat.NUpleSimplicialSpace

noncomputable section

namespace StandardForms.AnySize.Algebras

open CobordismGeneral.Algebras

variable {k : Type u} [Field k]

/-- Pairs of isomorphisms lift at the ends of families of one step. -/
theorem liftsIsoPairs_familyFunctor {m : SegalGamma} :
    LiftsIsoPairs (vertexPull ((familyFunctor k).obj m) 1 0)
      (vertexPull ((familyFunctor k).obj m) 1 1) := by
  intro e b₁ b₂ β₁ β₂
  obtain ⟨y, ε, h, hε⟩ := Family.exists_lift e (Fin.cases b₁ fun _ => b₂)
    (Fin.cases β₁ fun i => match i with | ⟨0, _⟩ => β₂)
  exact ⟨y, ε, h 0, h 1, hε 0, hε 1⟩

/-- The family of an algebra, as a vertex of the simplicial category of families over one
label. -/
def objVertex (A : Alg2.{u} k) : ((familyFunctor k).obj (1 : ℕ)).obj (op ⦋0⦌) :=
  objFamily A

variable (A B D : Alg2.{u} k)

/-- The families of one step between the objects of two algebras are their bimodules. -/
def modelFibreEquiv :
    HomFibre ((familyFunctor k).obj (1 : ℕ)) (objVertex A) (objVertex B) ≌
      (A ⟶ B) :=
  haveI := isEquivalence_fibreBimodules (objFamilyEquiv A) (objFamilyEquiv B)
    fun C => (exists_family_of_chains (m := 1) fun _ => C).imp fun _ h => h 0
  (fibreBimodules (objFamilyEquiv A) (objFamilyEquiv B)).asEquivalence

/-- The homotopy category of the space of arrows between the objects of two algebras is the category
of their bimodules. -/
def modelHomEquiv :
    hoCat (((gammaDoubleNerve (familyFunctor k)).obj (1 : ℕ)).homSpace (algPoint A) (algPoint B)) ≌
      (A ⟶ B) :=
  haveI := isEquivalence_fibreToHoCat (liftsIsoPairs_familyFunctor (k := k)) (objVertex A)
    (objVertex B)
  (fibreToHoCat (G := (familyFunctor k).obj (1 : ℕ))
    (objVertex A) (objVertex B)).asEquivalence.symm.trans
    (modelFibreEquiv A B)

/-- An arrow isomorphic to that of a family of one step goes to the bimodule of that family. -/
theorem nonempty_modelHomEquiv_obj_iso
    (e : HomFibre ((familyFunctor k).obj (1 : ℕ)) (objVertex A) (objVertex B))
    {p : hoCat (((gammaDoubleNerve (familyFunctor k)).obj (1 : ℕ)).homSpace (algPoint A)
      (algPoint B))}
    (φ : p ≅ hoCat.mk (chainArrow e.obj e.fst e.snd)) :
    Nonempty ((modelHomEquiv A B).functor.obj p ≅
      (fibreBimodules (objFamilyEquiv A) (objFamilyEquiv B)).obj e) := by
  have := isEquivalence_fibreToHoCat (liftsIsoPairs_familyFunctor (k := k)) (objVertex A)
    (objVertex B)
  let F := fibreToHoCat (G := (familyFunctor k).obj (1 : ℕ)) (objVertex A) (objVertex B)
  exact ⟨(modelFibreEquiv A B).functor.mapIso
    (F.asEquivalence.inverse.mapIso (φ ≪≫ eqToIso (fibreToHoCat_obj e).symm) ≪≫
      (F.asEquivalence.unitIso.app e).symm)⟩

/-- The identity arrow of the object of an algebra goes to the regular bimodule. -/
theorem nonempty_modelHomEquiv_idHom_iso :
    Nonempty ((modelHomEquiv A A).functor.obj
      (hoCat.mk (((gammaDoubleNerve (familyFunctor k)).obj (1 : ℕ)).idHom (algPoint A))) ≅
        𝟙 A) := by
  let G := (familyFunctor k).obj (1 : ℕ)
  have h : ∀ i : Fin 2, (vertexPull G _ i).obj
      ((chainPull G (SimplexCategory.σ (0 : Fin 1))).obj (objVertex A)) = objVertex A := fun i =>
    congrArg (fun θ : Fin 1 →o Fin 1 => (Family.pull θ id rfl).obj (objFamily A))
      (OrderHom.ext ((SimplexCategory.σ (0 : Fin 1)).toOrderHom.comp
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).toOrderHom) OrderHom.id
        (funext fun _ => Fin.eq_zero _ |>.trans (Fin.eq_zero _).symm))
  let e : HomFibre G (objVertex A) (objVertex A) :=
    ⟨(chainPull G (SimplexCategory.σ (0 : Fin 1))).obj (objVertex A), h 0, h 1⟩
  obtain ⟨φ⟩ := nonempty_modelHomEquiv_obj_iso A A e
    (eqToIso (congrArg hoCat.mk (idHom_eq_chainArrow (G := G) (objVertex A) (h 0) (h 1))))
  exact ⟨φ ≪≫ fibreBimodulesConstIso (objFamilyEquiv A) e
    (congrArg (fun θ : Fin 2 →o Fin 1 => (Family.pull θ id rfl).obj (objFamily A))
      (OrderHom.ext _ _ (funext fun _ => Fin.eq_zero _ |>.trans (Fin.eq_zero _).symm)))⟩

/-- The composite side of a composition witness goes to the relative tensor product of the
bimodules of its two other sides. -/
theorem nonempty_modelHomEquiv_comp_iso
    (t : (((gammaDoubleNerve (familyFunctor k)).obj (1 : ℕ)).compSpace (algPoint A) (algPoint B)
      (algPoint D)).Obj) :
    Nonempty ((modelHomEquiv A D).functor.obj (hoCat.mk (objMap
        (((gammaDoubleNerve (familyFunctor k)).obj (1 : ℕ)).compComposite (algPoint A) (algPoint B)
          (algPoint D)) t)) ≅
      (modelHomEquiv A B).functor.obj (hoCat.mk (objMap
          (((gammaDoubleNerve (familyFunctor k)).obj (1 : ℕ)).compFirst (algPoint A) (algPoint B)
            (algPoint D)) t)) ≫
        (modelHomEquiv B D).functor.obj (hoCat.mk (objMap
          (((gammaDoubleNerve (familyFunctor k)).obj (1 : ℕ)).compSecond (algPoint A) (algPoint B)
            (algPoint D)) t))) := by
  obtain ⟨τ, ha, hb, hc, ⟨φ₁⟩, ⟨φ₂⟩, ⟨φ₃⟩⟩ :=
    exists_chain_sides_of_compSpace (G := (familyFunctor k).obj (1 : ℕ))
      (liftsVertices_familyFunctor k (1 : ℕ) 2) t
  obtain ⟨ψ₁⟩ := nonempty_modelHomEquiv_obj_iso A B
    ⟨_, (vertex_face τ 2 0).trans ha, (vertex_face τ 2 1).trans hb⟩ φ₁
  obtain ⟨ψ₂⟩ := nonempty_modelHomEquiv_obj_iso B D
    ⟨_, (vertex_face τ 0 0).trans hb, (vertex_face τ 0 1).trans hc⟩ φ₂
  obtain ⟨ψ₃⟩ := nonempty_modelHomEquiv_obj_iso A D
    ⟨_, (vertex_face τ 1 0).trans ha, (vertex_face τ 1 1).trans hc⟩ φ₃
  obtain ⟨χ⟩ := nonempty_fibreBimodules_comp_iso (objFamilyEquiv A) (objFamilyEquiv B)
    (objFamilyEquiv D) τ
    ⟨_, (vertex_face τ 2 0).trans ha, (vertex_face τ 2 1).trans hb⟩
    ⟨_, (vertex_face τ 0 0).trans hb, (vertex_face τ 0 1).trans hc⟩
    ⟨_, (vertex_face τ 1 0).trans ha, (vertex_face τ 1 1).trans hc⟩ rfl rfl rfl
  exact ⟨ψ₃ ≪≫ χ ≪≫ Bicategory.whiskerRightIso ψ₁.symm _ ≪≫ Bicategory.whiskerLeftIso _ ψ₂.symm⟩

end StandardForms.AnySize.Algebras
