import Canon.Topology.PiecewiseLinear.Bistellar
import Canon.Topology.PiecewiseLinear.CombinatorialManifold
import Mathlib.Data.Fintype.Sort
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Orientation
import Mathlib.LinearAlgebra.Projection


open Module

noncomputable section

universe u

structure Triangulation (M : Type*) [TopologicalSpace M] where
  N : ℕ
  complex : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))
  finite_faces : complex.faces.Finite
  homeo : complex.space ≃ₜ M

structure OrderedTriangulation (M : Type*) [TopologicalSpace M] extends Triangulation M where
  vertexOrder : LinearOrder complex.vertices

structure TriangulatedManifold (H : Type*) [TopologicalSpace H] where
  carrier : Type u
  [topologicalSpace : TopologicalSpace carrier]
  [chartedSpace : ChartedSpace H carrier]
  isEuclideanModel : (∃ n : ℕ, Nonempty (H ≃ₜ EuclideanSpace ℝ (Fin n))) ∨
    ∃ (n : ℕ) (_ : NeZero n), Nonempty (H ≃ₜ EuclideanHalfSpace n)
  triangulation : Triangulation carrier

attribute [instance] TriangulatedManifold.topologicalSpace TriangulatedManifold.chartedSpace

namespace Geometry.SimplicialComplex

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

abbrev HeightFunction (K : SimplicialComplex ℝ E) : Type _ := K.vertices ↪ ℝ

abbrev HeightFunction.linearOrder {K : SimplicialComplex ℝ E} (h : K.HeightFunction) :
    LinearOrder K.vertices :=
  LinearOrder.lift' h h.injective

def orderedSimplexBasis {n : ℕ} (p : Fin (n + 1) → E) (hp : AffineIndependent ℝ p) :
    Basis (Fin n) ℝ (vectorSpan ℝ (Set.range p)) :=
  have hli : LinearIndependent ℝ fun i : Fin n => p i.succ -ᵥ p 0 :=
    ((affineIndependent_iff_linearIndependent_vsub ℝ p 0).1 hp).comp
      (fun i => ⟨i.succ, Fin.succ_ne_zero i⟩)
      fun _ _ hij => Fin.succ_injective _ (congrArg Subtype.val hij)
  have hcard : Fintype.card (Fin n) = finrank ℝ (vectorSpan ℝ (Set.range p)) :=
    (Fintype.card_fin n).trans (hp.finrank_vectorSpan (Fintype.card_fin (n + 1))).symm
  basisOfLinearIndependentOfCardEqFinrank'
    (fun i => ⟨p i.succ -ᵥ p 0,
      vsub_mem_vectorSpan ℝ (Set.mem_range_self _) (Set.mem_range_self _)⟩)
    (LinearIndependent.of_comp (vectorSpan ℝ (Set.range p)).subtype hli) hcard

def orderedSimplexOrientation {n : ℕ} (p : Fin (n + 1) → E) (hp : AffineIndependent ℝ p) :
    _root_.Orientation ℝ (vectorSpan ℝ (Set.range p)) (Fin n) :=
  (orderedSimplexBasis p hp).orientation

def faceOrientation (K : SimplicialComplex ℝ E) [LinearOrder K.vertices] {s : Finset E}
    (hs : s ∈ K.faces) : _root_.Orientation ℝ (vectorSpan ℝ (s : Set E)) (Fin (s.card - 1)) :=
  letI : LinearOrder s := LinearOrder.lift'
    (fun x : s => (⟨x, K.mem_vertices.2 (K.down_closed hs (Finset.singleton_subset_iff.2 x.2)
      (Finset.singleton_nonempty _))⟩ : K.vertices))
    fun x y hxy => Subtype.ext (congrArg (fun v : K.vertices => (v : E)) hxy)
  let e := (monoEquivOfFin s (by rw [Fintype.card_coe]; exact
    (Nat.sub_add_cancel (Finset.card_pos.2 (K.nonempty_of_mem_faces hs))).symm)).toEquiv
  have hr : Set.range (fun i => (e i : E)) = (s : Set E) := by
    ext x; constructor
    · rintro ⟨i, rfl⟩; exact (e i).2
    · intro hx; exact ⟨e.symm ⟨x, hx⟩, by simp only [Equiv.apply_symm_apply]⟩
  _root_.Orientation.map (Fin (s.card - 1)) (LinearEquiv.ofEq _ _ (congrArg (vectorSpan ℝ) hr))
    (orderedSimplexOrientation (fun i => (e i : E)) ((K.indep hs).comp_embedding e.toEmbedding))

end Geometry.SimplicialComplex

open Classical in
def Orientation.dualStratum {V : Type*} [AddCommGroup V] [Module ℝ V] {k m : ℕ}
    (oM : Orientation ℝ V (Fin (k + m))) {W U : Submodule ℝ V} (h : IsCompl W U)
    (bW : Basis (Fin k) ℝ W) (bU : Basis (Fin m) ℝ U) : Orientation ℝ W (Fin k) :=
  if (((bW.prod bU).map (Submodule.prodEquivOfIsCompl W U h)).reindex finSumFinEquiv).orientation
      = oM then bW.orientation else -bW.orientation

namespace Geometry.SimplicialComplex

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

open Classical in
def dualVertexOrientation (K : SimplicialComplex ℝ E) [LinearOrder K.vertices] {s : Finset E}
    (hs : s ∈ K.faces) (oM : _root_.Orientation ℝ (vectorSpan ℝ (s : Set E)) (Fin (s.card - 1))) :
    _root_.Orientation ℝ (⊥ : Submodule ℝ (vectorSpan ℝ (s : Set E))) (Fin 0) :=
  if K.faceOrientation hs = oM then positiveOrientation else -positiveOrientation

end Geometry.SimplicialComplex

namespace PreAbstractSimplicialComplex

variable {ι : Type*} [DecidableEq ι]

def IsPachnerMove (n k : ℕ) (K L : PreAbstractSimplicialComplex ι) : Prop :=
  ∃ β : Finset (Fin (n + 2)), β.card = k ∧ IsStdBistellarMove n β K L

structure OrientedPachnerMove (K L : PreAbstractSimplicialComplex ι) where
  isBistellarMove : K.IsBistellarMove L
  orderK : LinearOrder {v // {v} ∈ K.faces}
  orderL : LinearOrder {v // {v} ∈ L.faces}
  compat : ∀ v w (hvK : {v} ∈ K.faces) (hwK : {w} ∈ K.faces) (hvL : {v} ∈ L.faces)
    (hwL : {w} ∈ L.faces), orderK.le ⟨v, hvK⟩ ⟨w, hwK⟩ ↔ orderL.le ⟨v, hvL⟩ ⟨w, hwL⟩

end PreAbstractSimplicialComplex
