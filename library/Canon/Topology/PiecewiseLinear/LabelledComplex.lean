import Canon.Topology.PiecewiseLinear.SimplicialManifold
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis


open Geometry TensorProduct

noncomputable section

universe u

variable {ι κ I : Type*}

namespace OrderedSimplicialComplex

variable (K : OrderedSimplicialComplex ι)

def edgeOfLt [DecidableEq ι] {v w : ι} (h : K.lt v w) :
    {e : Finset ι // e ∈ K.faces ∧ e.card = 2} :=
  ⟨{v, w}, let ⟨s, hs, hv, hw⟩ := K.exists_mem_of_lt h
    (K.isRelLowerSet_faces hs).2 (Finset.insert_subset hv (Finset.singleton_subset_iff.2 hw))
      (Finset.insert_nonempty _ _), Finset.card_pair (by rintro rfl; exact K.irrefl v h)⟩

def OrderedSimplex (n : ℕ) : Type _ :=
  {t : Fin (n + 1) → ι // (∀ i j, i < j → K.lt (t i) (t j)) ∧ ∃ s ∈ K.faces, ∀ i, t i ∈ s}

variable {K}

def OrderedSimplex.face {n : ℕ} (t : K.OrderedSimplex (n + 1)) (i : Fin (n + 2)) :
    K.OrderedSimplex n :=
  ⟨t.1 ∘ i.succAbove, fun _ _ h => t.2.1 _ _ (Fin.strictMono_succAbove i h),
    let ⟨s, hs, hts⟩ := t.2.2; ⟨s, hs, fun _ => hts _⟩⟩

end OrderedSimplicialComplex

structure LabelledSimplicialComplex (ι I : Type*) extends OrderedSimplicialComplex ι where
  label : {e : Finset ι // e ∈ faces ∧ e.card = 2} → I

abbrev SimplexLabelling (n : ℕ) (I : Type*) : Type _ :=
  {p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2} → I

def SimplexLabelling.face {n : ℕ} (e : SimplexLabelling (n + 1) I) (i : Fin (n + 2)) :
    SimplexLabelling n I :=
  fun p => e ⟨(i.succAbove p.1.1, i.succAbove p.1.2), Fin.strictMono_succAbove i p.2⟩

def PreAbstractSimplicialComplex.IsCombinatorialIsomorphism [DecidableEq κ]
    (K : PreAbstractSimplicialComplex ι) (L : PreAbstractSimplicialComplex κ) (f : ι → κ) :
    Prop :=
  K.IsCombinatorialMap L f ∧ Set.InjOn f {v | {v} ∈ K.faces} ∧
    ∀ t ∈ L.faces, ∃ s ∈ K.faces, s.image f = t

namespace LabelledSimplicialComplex

variable [DecidableEq ι]

def simplexLabelling (M : LabelledSimplicialComplex ι I) {n : ℕ} (t : M.OrderedSimplex n) :
    SimplexLabelling n I :=
  fun p => M.label (M.edgeOfLt (t.2.1 _ _ p.2))

def IsCompatibleIsomorphism [DecidableEq κ] (dual : I → I) (M : LabelledSimplicialComplex ι I)
    (N : LabelledSimplicialComplex κ I) (f : ι → κ) : Prop :=
  M.IsCombinatorialIsomorphism N.toPreAbstractSimplicialComplex f ∧
    ∀ v w (h : M.lt v w),
      (∀ h' : N.lt (f v) (f w), N.label (N.edgeOfLt h') = M.label (M.edgeOfLt h)) ∧
      ∀ h' : N.lt (f w) (f v), N.label (N.edgeOfLt h') = dual (M.label (M.edgeOfLt h))

end LabelledSimplicialComplex

variable {k : Type u} [Field k] (H : I → I → I → ModuleCat.{u} k)

def triangleStateSpace (ε : ℤˣ) (a b c : I) : ModuleCat.{u} k :=
  if ε = 1 then H a b c else ModuleCat.of k (Module.Dual k (H a b c))

abbrev SimplexLabelling.triangleSpace (e : SimplexLabelling 2 I) : ModuleCat.{u} k :=
  H (e ⟨(1, 2), by decide⟩) (e ⟨(0, 2), by decide⟩) (e ⟨(0, 1), by decide⟩)

abbrev LabelledSimplicialComplex.stateSpace [DecidableEq ι]
    (M : LabelledSimplicialComplex ι I) (ε : M.OrderedSimplex 2 → ℤˣ) : Type _ :=
  ⨂[k] t : M.OrderedSimplex 2, triangleStateSpace H (ε t)
    (M.simplexLabelling t ⟨(1, 2), by decide⟩) (M.simplexLabelling t ⟨(0, 2), by decide⟩)
    (M.simplexLabelling t ⟨(0, 1), by decide⟩)

open scoped Classical in
def SimplicialManifold.sign {n} (M : SimplicialManifold ι n) (t : M.OrderedSimplex n) : ℤˣ :=
  if M.orientation.toFun (fun i => Finsupp.single (t.1 i) (1 : ℝ)) = 1 then 1 else -1








abbrev SimplexLabelling.faceSpace (e : SimplexLabelling 3 I) (i : Fin 4) : ModuleCat.{u} k :=
  (e.face i).triangleSpace H

structure TetrahedronPartitionFunction where
  pos : ∀ e : SimplexLabelling 3 I,
    (e.faceSpace H 1 ⊗[k] e.faceSpace H 3) →ₗ[k] (e.faceSpace H 0 ⊗[k] e.faceSpace H 2)
  neg : ∀ e : SimplexLabelling 3 I,
    (e.faceSpace H 0 ⊗[k] e.faceSpace H 2) →ₗ[k] (e.faceSpace H 1 ⊗[k] e.faceSpace H 3)

variable {H} [∀ a b c, Module.Finite k (H a b c)]

def TetrahedronPartitionFunction.coeff (Z : TetrahedronPartitionFunction H)
    (e : SimplexLabelling 3 I) (ε : ℤˣ)
    (x : ∀ i, Fin (Module.finrank k (e.faceSpace H i))) : k :=
  let b := fun i => Module.finBasis k (e.faceSpace H i)
  if ε = 1 then ((b 0).tensorProduct (b 2)).repr (Z.pos e (b 1 (x 1) ⊗ₜ b 3 (x 3))) (x 0, x 2)
  else ((b 1).tensorProduct (b 3)).repr (Z.neg e (b 0 (x 0) ⊗ₜ b 2 (x 2))) (x 1, x 3)

def LabelledSimplicialComplex.stateSum [DecidableEq ι] (M : LabelledSimplicialComplex ι I)
    (ε : M.OrderedSimplex 3 → ℤˣ) (Z : TetrahedronPartitionFunction H) : k :=
  ∑ᶠ β : ∀ t, Fin (Module.finrank k ((M.simplexLabelling (n := 2) t).triangleSpace H)),
    ∏ᶠ τ : M.OrderedSimplex 3, Z.coeff (M.simplexLabelling τ) (ε τ) fun i => β (τ.face i)
