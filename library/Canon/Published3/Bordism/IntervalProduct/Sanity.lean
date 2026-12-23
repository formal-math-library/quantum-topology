import Canon.Lemmas.Checks.HigherBord.StabilisationMap
import Canon.Published3.Bordism.IntervalProduct
import Canon.Published3.Bordism.PointObject

/-!
# Tests of the product of a bordism with an interval

* every tuple of bordisms has exactly one product with the interval, and the products form a map of
  `Γ`-objects from the `n`-dimensional bordisms to those of dimension `n + 1`;
* the product of the point with the interval is the point of one dimension more;
* the manifold under the stabilisation of a framed bordism is its product with the interval.
-/

namespace Published3

open CategoryTheory Opposite HigherBord HigherCat
open scoped Simplicial

variable {n d m l : ℕ} {k : Fin (d + 1) → ℕ}

/-- The tuple with the products as its manifolds is the product with the interval. -/
theorem isIntervalProduct_tuple (p : StablePBordTuple n d m (fun i => k i.castSucc) l) :
    IsIntervalProduct p (Checks.BordismProduct.tuple p) := by
  refine ⟨prodIntervals_castSucc p.1.1, fun j s => ?_, fun β => rfl⟩
  have h := prodIntervals_last (k := k) p.1.1
  exact ⟨congrArg (fun J => J.a j s) h, congrArg (fun J => J.b j s) h⟩

/-- Value. Every tuple of bordisms has exactly one product with the open unit interval. -/
theorem existsUnique_isIntervalProduct (p : StablePBordTuple n d m (fun i => k i.castSucc) l) :
    ∃! q : StablePBordTuple (n + 1) (d + 1) m k l, IsIntervalProduct p q := by
  refine ⟨_, isIntervalProduct_tuple p, fun q ⟨h1, h2, h3⟩ => ?_⟩
  obtain ⟨h1', h2', h3'⟩ := isIntervalProduct_tuple p
  refine Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun β => (h3 β).trans (h3' β).symm))
  induction i using Fin.lastCases with
  | last =>
    exact IntSimplex.ext (funext fun j => funext fun s => (h2 j s).1.trans (h2' j s).1.symm)
      (funext fun j => funext fun s => (h2 j s).2.trans (h2' j s).2.symm)
  | cast i => exact (h1 i).trans (h1' i).symm

/-- Property. The products with the open unit interval form a map from the `n`-dimensional bordisms,
with one more direction along which nothing is cut, to the bordisms of dimension `n + 1`. -/
theorem exists_map_isIntervalProduct (n d : ℕ) :
    ∃ ι : PBordGamma n d ⋙ NUpleSimplicialSpace.extensionFunctor d ⟶ PBordGamma (n + 1) (d + 1),
      ∀ (m : ℕ) (K : Fin (d + 1) → SimplexCategory) (l : ℕ)
        (p : StablePBordTuple n d m (fun i => (K i.castSucc).len) l),
        IsIntervalProduct (k := fun i => (K i).len) p
          (((ι.app m).app (op K)).app (op ⦋l⦌) p) :=
  ⟨Checks.BordismProduct.map n d, fun _ K _ => isIntervalProduct_tuple (k := fun i => (K i).len)⟩

/-- Example. The product of the point with the interval is the point of one dimension more: the unit
cube times the unit interval is the unit cube. -/
theorem isIntervalProduct_pointObject (n : ℕ) :
    IsIntervalProduct (k := fun _ => 0) (pointObject n) (pointObject (n + 1)) := by
  refine ⟨fun _ => rfl, fun _ _ => ⟨rfl, rfl⟩, fun β => ?_⟩
  change Total.toInf '' (Prod.snd ⁻¹' boxFamily _) =
    {x | (_ : TotalInf n 0) ∈ Total.toInf '' (Prod.snd ⁻¹' boxFamily _) ∧ _}
  rw [Total.toInf_image_zero, Total.toInf_image_zero]
  ext x
  exact ⟨fun h => ⟨⟨h.1, fun i => h.2 i.castSucc⟩, h.2 (Fin.last n)⟩,
    fun h => ⟨h.1.1, fun i => Fin.lastCases h.2 (fun j => h.1.2 j) i⟩⟩

/-- Property. The stabilisation of a framed bordism is a framing of its product with the
interval. -/
theorem isIntervalProduct_of_isProduct {K : Fin (n + 1) → SimplexCategory}
    {p : (((PBordFrGamma n n ⋙ NUpleSimplicialSpace.extensionFunctor n).obj m).obj (op K)) _⦋l⦌}
    {q : (((PBordFrGamma (n + 1) (n + 1)).obj m).obj (op K)) _⦋l⦌}
    (h : PBordFrGamma.IsStabilisation.IsProduct p q) :
    IsIntervalProduct (k := fun i => (K i).len)
      ((((PBordFrGamma.forget n n).app m).app (op fun i => K i.castSucc)).app (op ⦋l⦌) p)
      ((((PBordFrGamma.forget (n + 1) (n + 1)).app m).app (op K)).app (op ⦋l⦌) q) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, fun β => ?_⟩
  change GraphInf.support _ _ _ = Checks.BordismProduct.times (GraphInf.support _ _ (p.1.2 β))
  rw [← Checks.BordismProduct.support_prodInterval]
  exact congrArg _ (h3 β)

end Published3
