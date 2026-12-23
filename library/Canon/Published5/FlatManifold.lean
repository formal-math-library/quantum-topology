import Canon.Lemmas.Bordism.Higher.TangentSpace
import Canon.Published5.ManifoldSpace
import Mathlib.Topology.FiberBundle.Constructions

/-!
# Examples of closed manifolds with a tangential structure

The space `ℝ^n`, framed by the identity, and a single point of a vector space.
-/

open Bundle HigherBord Set

noncomputable section

namespace Published5.ManifoldSpace

/-- The space `ℝ^n`, framed by the identity: the bundle map sends each tangent vector to itself, as
a vector of the bundle `ℝ^n` over a point. -/
def flat (n : ℕ) : ManifoldSpace (EuclideanSpace ℝ (Fin n))
    (Trivial Unit (EuclideanSpace ℝ (Fin n))) n (EuclideanSpace ℝ (Fin n)) where
  manifold := ⟨univ, subset_univ _, subset_univ _, fun x _ => ⟨0, 0, by simp, contDiff_const,
    fun w => ⟨0, Subsingleton.elim _ _⟩, univ, isOpen_univ, mem_univ x, by
      ext
      simp⟩⟩
  toFun q := ⟨(), q.1.2⟩
  continuous_toFun := (Trivial.isInducing_toProd Unit _).continuous_iff.2
    (continuous_const.prodMk (continuous_snd.comp continuous_subtype_val))
  exists_linearEquiv x :=
    ⟨(), .ofTop _ (tangentSpace_eq_top_of_mem_nhds Filter.univ_mem), fun _ => rfl⟩

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A single point of a real vector space is a closed submanifold of dimension `0`. -/
theorem isSubmanifold_singleton (v : V) : IsSubmanifold 0 ({v} : Set V) := by
  let e := (Module.finBasis ℝ V).equivFunL
  refine fun x _ => ⟨_, fun y => e (y - v), rfl, e.contDiff.comp (contDiff_id.sub contDiff_const),
    ?_, univ, isOpen_univ, mem_univ x, ?_⟩
  · rw [fderiv_comp_sub (f := e), e.fderiv]
    exact e.surjective
  · ext y
    simp [sub_eq_zero]

/-- A single point of a real vector space, as a structured manifold of dimension `0`. -/
def point (v : V) : ManifoldSpace Unit (Trivial Unit Unit) 0 V where
  manifold := ⟨{v}, subset_univ _, by simp, isSubmanifold_singleton v⟩
  toFun q := ⟨(), ()⟩
  continuous_toFun := continuous_const
  exists_linearEquiv x :=
    have : Subsingleton (tangentSpace ({v} : Set V) (x : V)) :=
      Module.finrank_zero_iff.1 (finrank_tangentSpace (isSubmanifold_singleton v) x.2)
    ⟨(), .ofSubsingleton _ _, fun _ => rfl⟩

end Published5.ManifoldSpace
