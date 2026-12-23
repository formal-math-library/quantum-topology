import Canon.AlgebraicTopology.TQFT.Extended.CobordismHypothesis

open Bundle Manifold
open scoped Manifold ContDiff

namespace QT.Witnesses.AlgebraicTopology.TQFT.Extended.CobordismHypothesis

local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)

/-- The standard linear isomorphism `T(ℝᵐ) ⊕ ℝ^{n-m} ≃ ℝⁿ` for `m ≤ n`. -/
noncomputable def euclideanFramingEquiv (m n : ℕ) (h : m ≤ n) :
    (𝔼 m × 𝔼 (n - Module.finrank ℝ (𝔼 m))) ≃ₗ[ℝ] 𝔼 n :=
  LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_prod]; simp only [finrank_euclideanSpace_fin]; omega)

/-- The `(X, ℝⁿ)`-structure on `ℝᵐ` (`m ≤ n`) with classifying map `f` and the standard
stable framing `Tℝᵐ ⊕ ℝ^{n-m} ≃ ℝⁿ`. -/
noncomputable def euclideanXStructure (m n : ℕ) (h : m ≤ n) {X : Type} [TopologicalSpace X]
    (f : C(𝔼 m, X)) :
    XStructure n (Trivial X (𝔼 n)) (modelWithCornersSelf ℝ (𝔼 m)) (𝔼 m) := by
  have hL : Continuous (euclideanFramingEquiv m n h) :=
    LinearMap.continuous_of_finiteDimensional _
  have hLs : Continuous (euclideanFramingEquiv m n h).symm :=
    LinearMap.continuous_of_finiteDimensional _
  let I := modelWithCornersSelf ℝ (𝔼 m)
  let F' := 𝔼 (n - Module.finrank ℝ (𝔼 m))
  have hD := FiberBundle.Prod.isInducing_diag (𝔼 m) (TangentSpace I) F' (Trivial (𝔼 m) F')
  have hT : Continuous fun q : TangentBundle I (𝔼 m) => q.snd :=
    continuous_snd.comp (tangentBundleModelSpaceHomeomorph I).continuous
  have hTp : Continuous fun q : TangentBundle I (𝔼 m) => q.proj :=
    continuous_fst.comp (tangentBundleModelSpaceHomeomorph I).continuous
  have hTr : Continuous fun q : TotalSpace F' (Trivial (𝔼 m) F') => q.snd :=
    continuous_snd.comp (Trivial.isInducing_toProd _ _).continuous
  have hTrU : Continuous fun q : TotalSpace (𝔼 n) (Trivial X (𝔼 n)) => q.snd :=
    continuous_snd.comp (Trivial.isInducing_toProd _ _).continuous
  refine { toFun := f
           fiberEquiv := fun _ => euclideanFramingEquiv m n h
           continuous_toFun_total := ?_
           continuous_invFun_total := ?_ }
  · have hsnd := (hT.comp (continuous_fst.comp hD.continuous)).prodMk
      (hTr.comp (continuous_snd.comp hD.continuous))
    have hproj := hTp.comp (continuous_fst.comp hD.continuous)
    refine (inducing_pullbackTotalSpaceEmbedding (𝔼 n) (Trivial X (𝔼 n)) _).continuous_iff.2 ?_
    exact hproj.prodMk ((Trivial.isInducing_toProd _ _).continuous_iff.2
      ((f.continuous.comp hproj).prodMk (hL.comp hsnd)))
  · have qproj := Pullback.continuous_proj (F := 𝔼 n) (E := Trivial X (𝔼 n)) f
    have qsnd := hTrU.comp (Pullback.continuous_lift (F := 𝔼 n) (E := Trivial X (𝔼 n)) f)
    refine hD.continuous_iff.2 (Continuous.prodMk ?_ ?_)
    · exact (tangentBundleModelSpaceHomeomorph I).isInducing.continuous_iff.2
        (qproj.prodMk (continuous_fst.comp (hLs.comp qsnd)))
    · exact (Trivial.isInducing_toProd _ _).continuous_iff.2
        (qproj.prodMk (continuous_snd.comp (hLs.comp qsnd)))

/-- A genuine `(X, ζ)`-structure: the line `ℝ¹` (`m = 1`) over `X = ℝ¹` with classifying map
the identity and `ζ` the trivial rank-`2` bundle, via the stable framing `Tℝ ⊕ ℝ ≃ ℝ²`. -/
noncomputable def lineXStructure :
    XStructure 2 (Trivial (𝔼 1) (𝔼 2)) (modelWithCornersSelf ℝ (𝔼 1)) (𝔼 1) :=
  euclideanXStructure 1 2 (by norm_num) (ContinuousMap.id _)

end QT.Witnesses.AlgebraicTopology.TQFT.Extended.CobordismHypothesis
