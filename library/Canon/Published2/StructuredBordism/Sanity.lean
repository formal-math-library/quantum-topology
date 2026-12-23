import Canon.Bordism.Higher.FramedPoint
import Canon.Published2.StructuredBordism

/-!
# Tests for the change of base of structured bordisms

The map keeps the underlying bordisms and is functorial in the map of spaces, and it sends the point
with the structure of a frame to the point with the structure of the same frame.
-/

namespace Published2.StructuredBordism

open CategoryTheory HigherBord CobordismProgram

variable {d : ℕ} {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  (θ : C(X, TopCat.infiniteGrassmannian d)) (f : C(Y, X)) (g : C(Z, Y)) (n k : ℕ)

/-- The underlying bordisms do not change. -/
theorem baseChange_forget :
    baseChange θ f n k ≫ PBordStrGamma.forget _ (TangentialFibre θ) n k =
      PBordStrGamma.forget _ (TangentialFibre (θ.comp f)) n k := by
  ext m K L p
  exact Subtype.ext (Prod.ext rfl (funext fun β => GraphInf.support_image_post _ (p.1.2 β)))

/-- The point with the structure of a frame over `y` goes to the point with the structure of the
same frame over `f y`. -/
theorem baseChange_point (y : Y) (b : OrthonormalBasis (Fin d) ℝ (TangentialFibre θ (f y))) :
    (((baseChange θ f d d).app (1 : ℕ)).app _).app _
        (PBordStrGamma.point (E := TangentialFibre (θ.comp f)) y b) =
      PBordStrGamma.point (f y) b :=
  Subtype.ext (Prod.ext rfl (funext fun _ => (Set.range_comp _ _).symm))

/-- The identity induces the identity. -/
theorem baseChange_id : baseChange θ (.id X) n k =
    𝟙 (PBordStrGamma (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) n k) := by
  ext m K L p
  exact StableStrTuple.postcomp_snd p

/-- The maps over two maps of base spaces compose. -/
theorem baseChange_comp :
    baseChange θ (f.comp g) n k = baseChange (θ.comp f) g n k ≫ baseChange θ f n k := by
  ext m K L p
  refine Subtype.ext (Prod.ext rfl (funext fun β => ?_))
  exact (Set.image_image
    (GraphInf.post fun q => Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin d)) (E := TangentialFibre θ)
      (f q.2.proj) q.2.snd)
    (GraphInf.post fun q => Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin d))
      (E := TangentialFibre (θ.comp f)) (g q.2.proj) q.2.snd) (p.1.2 β)).symm

end Published2.StructuredBordism
