import Canon.CategoryTheory.Monoidal.Spherical.Semisimple
import Canon.Topology.PiecewiseLinear.LabelledComplex

noncomputable section

open CategoryTheory MonoidalCategory
universe v u

namespace CategoryTheory.PivotalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]
  [PivotalCategory C] [Preadditive C] (k : Type v) [Field k] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

def triangleBundle {I : Type*} (obj : I → C) (p : (Fin 3 → I) × ℤˣ) : ModuleCat.{v} k :=
  triangleStateSpace (fun a b c => ModuleCat.of k ((ᘁ(obj b)) ⟶ obj a ⊗ obj c)) p.2 (p.1 0) (p.1 1)
    (p.1 2)

def triangleBaseAction {I : Type*} (dual : I → I) (σ : Equiv.Perm (Fin 3))
    (p : (Fin 3 → I) × ℤˣ) : (Fin 3 → I) × ℤˣ :=
  (fun i => if Equiv.Perm.sign σ = 1 then p.1 (σ.symm i) else dual (p.1 (σ.symm i)),
    Equiv.Perm.sign σ * p.2)

variable [IsNondegenerateSpherical C k] (J : Set C)

def sixjPartitionFunction :
    TetrahedronPartitionFunction fun a b c : J => ModuleCat.of k (b.1 ⟶ a.1 ⊗ c.1) where
  pos e := sixjPlus k (e ⟨(0, 1), by decide⟩).1 (e ⟨(0, 2), by decide⟩).1
    (e ⟨(1, 2), by decide⟩).1 (e ⟨(2, 3), by decide⟩).1 (e ⟨(1, 3), by decide⟩).1
    (e ⟨(0, 3), by decide⟩).1
  neg e := sixjMinus k (e ⟨(0, 1), by decide⟩).1 (e ⟨(0, 2), by decide⟩).1
    (e ⟨(1, 2), by decide⟩).1 (e ⟨(2, 3), by decide⟩).1 (e ⟨(1, 3), by decide⟩).1
    (e ⟨(0, 3), by decide⟩).1

end CategoryTheory.PivotalCategory

open scoped Classical in
def LabelledSimplicialComplex.partialStateSum {k : Type v} [Field k] {ι I : Type*} [DecidableEq ι]
    {H : I → I → I → ModuleCat.{v} k} [∀ a b c, Module.Finite k (H a b c)]
    (X : LabelledSimplicialComplex ι I) (ε : X.OrderedSimplex 3 → ℤˣ)
    (Z : TetrahedronPartitionFunction H) (β : ∀ t : {t : X.OrderedSimplex 2 //
      {τ : X.OrderedSimplex 3 | ∃ i, τ.face i = t}.Subsingleton},
      Fin (Module.finrank k ((X.simplexLabelling (n := 2) t.1).triangleSpace H))) : k :=
  ∑ᶠ γ : ∀ t : {t : X.OrderedSimplex 2 //
      ¬{τ : X.OrderedSimplex 3 | ∃ i, τ.face i = t}.Subsingleton},
      Fin (Module.finrank k ((X.simplexLabelling (n := 2) t.1).triangleSpace H)),
    ∏ᶠ τ : X.OrderedSimplex 3, Z.coeff (X.simplexLabelling τ) (ε τ) fun i =>
      if h : {τ' : X.OrderedSimplex 3 | ∃ j, τ'.face j = τ.face i}.Subsingleton then β ⟨_, h⟩
      else γ ⟨_, h⟩
