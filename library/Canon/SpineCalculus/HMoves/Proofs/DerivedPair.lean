/-
The derived state of an H-triangulation as a simplicial pair.
-/
import Canon.SpineCalculus.HMoves.Proofs.Derived.Link
import Canon.Lemmas.SpineCalculus.Moves.Pieces

/-!
# The simplicial pair of a linked triangulation without free vertices

Once steps lead from a linked triangulation without free vertices to its second derived
subdivision, they lead to the tetrahedra of a simplicial complex with a map onto the manifold in
which the link is a union of edges, each tetrahedron the affine image of a facet.

## Main results

* `SpineCalculus.LinkedTriangulation.exists_simplicialPair`
-/

noncomputable section

open Set TuraevViro QuantumHyperbolic TetrahedralGluing Canon.BarycentricChamber

namespace SpineCalculus.LinkedTriangulation

variable {M : Type*} [TopologicalSpace M] [T2Space M]

open Classical in
/-- **The simplicial pair of a state without free vertices**: a complex mapped onto the manifold,
the link a union of its edges, and a state joined to the given one whose tetrahedra are the
images of simplices, affinely. -/
theorem exists_simplicialPair {r : LinkedTriangulation M → LinkedTriangulation M → Prop}
    (X : LinkedTriangulation M) (hX : X.level = 0)
    (hderived : ∃ Y, Relation.EqvGen r X Y ∧ Y.carrier = X.carrier ∧
      ∀ z, ∃ x : FlagTwo X.tri.Tet,
        Y.IsPiece z (fun y => derivedPoint (T := X.tri) X.quasiRegular.1 ⟨x, y⟩)) :
    ∃ (V : Type) (_ : Fintype V) (K : Geometry.SimplicialComplex ℝ (V → ℝ)) (f : (V → ℝ) → M)
      (P : Finset (Finset (V → ℝ))),
      K.faces.Finite ∧ BijOn f K.space univ ∧ ContinuousOn f K.space ∧
      (∀ e ∈ P, e ∈ K.faces ∧ e.card = 2) ∧
      (∀ v, {v} ∈ K.faces → f v ∈ X.carrier → (P.filter (v ∈ ·)).card = 2) ∧
      f '' (⋃ e ∈ P, convexHull ℝ (e : Set (V → ℝ))) = X.carrier ∧
      ∃ Y, Relation.EqvGen r X Y ∧ Y.carrier = X.carrier ∧
        ∀ z, ∃ v : Fin 4 → V → ℝ, Function.Injective v ∧ Finset.univ.image v ∈ K.faces ∧
          ∀ y : stdSimplex ℝ (Fin 4), f (∑ a, y.1 a • v a) = tetMap Y.quasiRegular z y := by
  obtain ⟨p, -⟩ := X.carrier_nonempty
  have : Nonempty M := ⟨p⟩
  let : Fintype (derivedGluing X.tri).Vertices := Fintype.ofFinite _
  let : Fintype (derivedGluing (X.toHTriangulation hX).tri).Vertices :=
    inferInstanceAs (Fintype (derivedGluing X.tri).Vertices)
  have hL : ∀ g, (subdivision (pairedGluing X.tri)).vertexMap g = 1 := fun _ => rfl
  obtain ⟨f, hc, hb, hf⟩ := exists_derivedMap (T := X.tri) X.quasiRegular.1
  obtain ⟨P, hP, h2, hPL⟩ := exists_derivedLink (X.toHTriangulation hX) hb.injOn hf
  obtain ⟨Y, hXY, hY, hpieces⟩ := hderived
  refine ⟨_, inferInstance, derivedComplex X.tri, f, P, SpineModels.finite_faces_realise _, hb, hc,
    hP, h2, hPL, Y, hXY, hY, fun z => ?_⟩
  obtain ⟨x, π, hz⟩ := hpieces z
  have hinj : Function.Injective (flagVertex X.tri x) := fun i j h =>
    ((subdivision (pairedGluing X.tri)).cellLabels_eq hL
      ((subdivision (pairedGluing X.tri)).cornerVertex_eq_iff.1
        (SpineModels.corner_injective h))).1
  refine ⟨fun a => flagVertex X.tri x (π a), hinj.comp π.injective, ?_, fun y => ?_⟩
  · refine SpineModels.mem_faces_realise_iff.2 ⟨(derivedGluing X.tri).facet x,
      ⟨Finset.univ_nonempty.image _, x, Finset.Subset.refl _⟩, ?_⟩
    rw [show (fun a => flagVertex X.tri x (π a)) = flagVertex X.tri x ∘ π from rfl,
      ← Finset.image_image, Finset.image_univ_equiv, facet, Finset.image_image]
    rfl
  · refine Eq.trans ?_ ((hz y).trans (hf ⟨x, renamePoint π y⟩).symm).symm
    refine congrArg f (funext fun u => ?_)
    rw [Finset.sum_apply, vertexWeights]
    refine Fintype.sum_equiv π _ _ fun a => ?_
    have hy : (renamePoint π y).1 (π a) = y.1 a := congrArg y.1 (π.symm_apply_apply a)
    show y.1 a * SpineModels.corner ((derivedGluing X.tri).cornerVertex (x, π a)) u =
      if (derivedGluing X.tri).cornerVertex (x, π a) = u then (renamePoint π y).1 (π a) else 0
    rw [hy, SpineModels.corner, Pi.single_apply]
    simp [eq_comm]

end SpineCalculus.LinkedTriangulation

end
