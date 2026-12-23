/-
Tests for the planar composition of chain maps and of homotopy equivalences.
-/
import Canon.Published.BarNatan.PlanarHomotopyEquivalence

namespace Published.BarNatan.PlanarHomotopyEquivalenceSanity

open CategoryTheory _root_.BarNatan

variable {d k : ℕ} {ks : Fin d → ℕ} (D : PlanarArcDiagram (Fin d) ks k)
variable {K L M : ∀ i, Kom (Mat_ (Cob3l (ks i)))}

/-- The entry of a planar composition of chain maps between two choices of summands is the operation
of the diagram on cobordisms, applied to the entries of the chain maps. -/
theorem composeMap_apply (f : ∀ i, K i ⟶ L i) (r : ℤ) (x : ((D.complexOp K).obj.X r).ι)
    (y : ((D.complexOp L).obj.X r).ι) :
    ((composeMap D f).hom.f r : Mat_.Hom ((D.complexOp K).obj.X r) ((D.complexOp L).obj.X r)) x y =
      (D.toArcDiagram.coblOp D.planar).map
        ((fun i => homFamily (f i).hom (x.1 i).1 (y.1 i).1 (x.1 i).2 (y.1 i).2 :
          ∀ i, (flatObj (K i).obj (nonzeroDegrees (K i))).X (x.1 i) ⟶
            (flatObj (L i).obj (nonzeroDegrees (L i))).X (y.1 i)) :
          (fun i => (flatObj (K i).obj (nonzeroDegrees (K i))).X (x.1 i)) ⟶
            (fun i => (flatObj (L i).obj (nonzeroDegrees (L i))).X (y.1 i))) :=
  rfl

/-- The planar composition of identities is the identity. -/
theorem composeHomotopyEquiv_refl (K : ∀ i, Kom (Mat_ (Cob3l (ks i)))) :
    (composeHomotopyEquiv D fun i => HomotopyEquiv.refl (K i).obj).hom = 𝟙 _ :=
  congrArg (fun φ => φ.hom) (composeMap_id D K)

/-- The planar composition is compatible with composition. -/
theorem composeHomotopyEquiv_trans (e : ∀ i, HomotopyEquiv (K i).obj (L i).obj)
    (e' : ∀ i, HomotopyEquiv (L i).obj (M i).obj) :
    (composeHomotopyEquiv D fun i => (e i).trans (e' i)).hom =
      (composeHomotopyEquiv D e).hom ≫ (composeHomotopyEquiv D e').hom :=
  congrArg (fun φ => φ.hom) (composeMap_comp D (fun i => ObjectProperty.homMk (e i).hom)
    fun i => ObjectProperty.homMk (e' i).hom)

/-- The chain map back is the planar composition of the chain maps back. -/
theorem composeHomotopyEquiv_inv (e : ∀ i, HomotopyEquiv (K i).obj (L i).obj) :
    (composeHomotopyEquiv D e).inv = (composeHomotopyEquiv D fun i => (e i).symm).hom :=
  rfl

/-- Fixed complexes in the other holes: replacing the complex in one hole by a homotopy equivalent
one gives a homotopy equivalent complex. -/
theorem nonempty_homotopyEquiv_update (K : ∀ i, Kom (Mat_ (Cob3l (ks i)))) (i : Fin d)
    (T : Kom (Mat_ (Cob3l (ks i)))) (e : HomotopyEquiv (K i).obj T.obj) :
    Nonempty (HomotopyEquiv (D.complexOp K).obj (D.complexOp (Function.update K i T)).obj) := by
  refine ⟨composeHomotopyEquiv D fun j => ?_⟩
  by_cases h : j = i
  · subst h
    rwa [Function.update_self]
  · rw [Function.update_of_ne h]

end Published.BarNatan.PlanarHomotopyEquivalenceSanity
