import Canon.Topology.Category.TopCat.StandardCircle
import Canon.AlgebraicTopology.TQFT.Surgery.Frobenius.Sanity
import Mathlib.Topology.Category.TopCat.Limits.Products
import Mathlib.Topology.Category.TopCat.Sphere

/-!
# Tests for the standard `k`-component circle

The space `C_k` is empty for
`k = 0`, the circle for `k = 1`, and in general the coproduct of `k` circles, with `k` connected
components, each of them a copy of the circle.
-/

namespace StandardCircleSanity

open Metric CategoryTheory Limits CircleCopiesSanity ComponentLabeling.DiffPermSanity

/-- `C_0` is empty. -/
theorem isEmpty_zero : IsEmpty (TopCat.standardCircle 0) :=
  CircleCopiesSanity.isEmpty_zero

/-- `C_k` has exactly `k` connected components. -/
theorem card_connectedComponents (k : ℕ) :
    Nat.card (ConnectedComponents (TopCat.standardCircle k)) = k :=
  CircleCopiesSanity.card_connectedComponents k

/-- The components of `C_k` are the `k` circles: the points `(x, i)` and `(y, j)` lie in one
component exactly when `i = j`. -/
theorem connectedComponents_mk_eq_iff (k : ℕ) (x y : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (i j : Fin k) :
    ConnectedComponents.mk (α := TopCat.standardCircle k) (x, i) =
      ConnectedComponents.mk (α := TopCat.standardCircle k) (y, j) ↔ i = j :=
  ⟨mk_injective k i j x y, fun h => h ▸ mk_eq_mk k i x y⟩

/-- `C_k` is compact. -/
theorem compactSpace (k : ℕ) : CompactSpace (TopCat.standardCircle k) :=
  CircleCopiesSanity.compactSpace k

/-- `C_k` is a Hausdorff space. -/
theorem t2Space (k : ℕ) : T2Space (TopCat.standardCircle k) :=
  CircleCopiesSanity.t2Space k

/-- `C_1` is connected. -/
theorem connectedSpace_one : ConnectedSpace (TopCat.standardCircle 1) :=
  CircleCopiesSanity.connectedSpace_one

/-- `C_2` is not connected, so it is not a circle. -/
theorem not_connectedSpace_two : ¬ ConnectedSpace (TopCat.standardCircle 2) :=
  CircleCopiesSanity.not_connectedSpace_two

/-- The inclusion of the `i`-th circle in `C_k`, as a morphism of topological spaces. -/
def incl (k : ℕ) (i : Fin k) :
    TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ⟶ TopCat.standardCircle k :=
  TopCat.ofHom ⟨fun x => (x, i), Continuous.prodMk_left i⟩

/-- The inclusion of the `i`-th circle is `x ↦ (x, i)`. -/
theorem incl_apply (k : ℕ) (i : Fin k) (x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    incl k i x = (x, i) :=
  rfl

/-- The inclusion of the `i`-th circle in `C_k` is an embedding, and its image, the copy
`S¹ × {i}`, is open and closed. -/
theorem isEmbedding_incl (k : ℕ) (i : Fin k) :
    Topology.IsEmbedding (incl k i) ∧ IsClopen (Set.range (incl k i)) :=
  ⟨(CircleCopiesSanity.isEmbedding_incl k i).1,
    (CircleCopiesSanity.isEmbedding_incl k i).2 ▸ isClopen_copy k i⟩

/-- `C_k` is the coproduct of `k` copies of the circle in the category of topological spaces. -/
noncomputable def isoCoproduct (k : ℕ) :
    TopCat.standardCircle k ≅
      ∐ fun _ : Fin k => TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  TopCat.isoOfHomeo (X := TopCat.standardCircle k)
      (Y := TopCat.of (Σ _ : Fin k, sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
      (homeomorphSigma k) ≪≫
    (TopCat.sigmaIsoSigma fun _ : Fin k =>
      TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)).symm

/-- Under the identification of `C_k` with the coproduct of `k` circles the `i`-th coprojection
is the inclusion `x ↦ (x, i)` of the `i`-th circle. -/
theorem ι_isoCoproduct_inv (k : ℕ) (i : Fin k) :
    Sigma.ι (fun _ : Fin k => TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) i ≫
      (isoCoproduct k).inv = incl k i := by
  rw [isoCoproduct, Iso.trans_inv, Iso.symm_inv, ← Category.assoc, TopCat.sigmaIsoSigma_hom_ι]
  rfl

/-- `C_1` is the circle: it is isomorphic to Mathlib's sphere `𝕊 1`. -/
noncomputable def isoSphere : TopCat.standardCircle 1 ≅ TopCat.sphere.{0} 1 :=
  TopCat.isoOfHomeo ((Homeomorph.prodUnique (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (Fin 1)).trans Homeomorph.ulift.symm)

/-- The isomorphism of `C_1` with the sphere `𝕊 1` forgets the label. -/
theorem isoSphere_hom_apply (p : TopCat.standardCircle 1) : (isoSphere.hom p).down = p.1 :=
  rfl

/-- `C_1` is the unit circle of the complex plane: the point with coordinates `(a, b)` goes to
the complex number `a + b i`. -/
theorem exists_homeomorph_circle :
    ∃ e : TopCat.standardCircle 1 ≃ₜ Circle, ∀ p : TopCat.standardCircle 1,
      (e p : ℂ) = ((p.1 : EuclideanSpace ℝ (Fin 2)) 0 : ℂ) +
        ((p.1 : EuclideanSpace ℝ (Fin 2)) 1 : ℂ) * Complex.I :=
  ⟨homeomorphCircle, coe_homeomorphCircle⟩

/-- Disjoint union: `C_{k + l}` is the disjoint union of `C_k` and `C_l`, the first `k` circles
forming `C_k` and the last `l` circles forming `C_l`. -/
noncomputable def homeomorphSum (k l : ℕ) :
    TopCat.standardCircle (k + l) ≃ₜ TopCat.standardCircle k ⊕ TopCat.standardCircle l :=
  ((Homeomorph.refl (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)).prodCongr
    finSumFinEquiv.symm.toHomeomorphOfDiscrete).trans Homeomorph.prodSumDistrib

/-- The circle of `C_{k + l}` with label `i < k` is the `i`-th circle of `C_k`. -/
theorem homeomorphSum_castAdd (k l : ℕ) (x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (i : Fin k) : homeomorphSum k l (x, Fin.castAdd l i) = Sum.inl (x, i) := by
  have h : homeomorphSum k l (x, Fin.castAdd l i) =
      Homeomorph.prodSumDistrib (x, finSumFinEquiv.symm (Fin.castAdd l i)) := rfl
  rw [h, finSumFinEquiv_symm_apply_castAdd]
  rfl

/-- The circle of `C_{k + l}` with label `k + j` is the `j`-th circle of `C_l`. -/
theorem homeomorphSum_natAdd (k l : ℕ) (x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (j : Fin l) : homeomorphSum k l (x, Fin.natAdd k j) = Sum.inr (x, j) := by
  have h : homeomorphSum k l (x, Fin.natAdd k j) =
      Homeomorph.prodSumDistrib (x, finSumFinEquiv.symm (Fin.natAdd k j)) := rfl
  rw [h, finSumFinEquiv_symm_apply_natAdd]
  rfl

end StandardCircleSanity
