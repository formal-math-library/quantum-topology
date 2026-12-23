import Canon.Bordism.Higher.FramedPoint
import Canon.Bordism.Higher.FrameRestriction
import Canon.Lemmas.Links2.SimplicialAction.BalancedProduct
import Canon.Published2.StructuredBordism.FramedOrbits

/-!
# Tests for the orbits of framed bordisms

Two pairs are in the same orbit exactly if orthogonal matrices turn the framings of the one and move
its points into those of the other.  With the orthogonal group in place of `P`, the case of framed
bordisms, an orbit is a framed bordism.  With the frames of a vector bundle an orbit gives a bordism
with the structure of this bundle, the standard point with a frame gives the point with the
structure of the frame, and frames over different points of the base give different orbits.
-/

namespace Published2.StructuredBordism.FramedOrbitsTest

open Bundle CategoryTheory HigherBord HigherCat Opposite Published2.StructuredBordism Simplicial

variable {n d : ℕ}

/-- Two pairs are in the same orbit exactly if a family of orthogonal matrices turns the framings of
the one and moves its points into those of the other. -/
theorem mk_eq_mk_iff {P : Type} [TopologicalSpace P]
    [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) P]
    [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) P] {m : SegalGamma}
    {K : (Fin d → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (p p' : (((PBordFrGamma n d).obj m).obj K).obj L) (β β' : C(ExtSimplex L.unop.len, P)) :
    framedOrbits.mk p β = framedOrbits.mk p' β' ↔
      ∃ γ : C(ExtSimplex L.unop.len, Matrix.orthogonalGroup (Fin n) ℝ),
        StableStrTuple.rotate γ p = p' ∧ ∀ s, γ s • β s = β' s := by
  refine (SimplicialAction.balancedProduct_mk_eq_mk_iff _
    (ContinuousMap.yonedaPresheaf extSimplexTop P) (((PBordFrGamma.mod n d).obj m).obj K)
    p p' β β').trans (exists_congr fun γ => and_congr_right fun _ => ?_)
  exact ⟨fun h s => congrArg (fun b : C(ExtSimplex L.unop.len, P) => b s) h,
    fun h => ContinuousMap.ext h⟩

/-- With the orthogonal group in place of `P` the orbits are the framed bordisms: every orbit has
exactly one representative whose points are the unit. -/
theorem bijective_mk_one (m : SegalGamma) (K : (Fin d → SimplexCategory)ᵒᵖ)
    (L : SimplexCategoryᵒᵖ) :
    Function.Bijective fun p : (((PBordFrGamma n d).obj m).obj K).obj L =>
      framedOrbits.mk p (ContinuousMap.const _ (1 : Matrix.orthogonalGroup (Fin n) ℝ)) := by
  refine ⟨fun p p' h => ?_, ?_⟩
  · obtain ⟨γ, h₁, h₂⟩ := (mk_eq_mk_iff _ _ _ _).1 h
    have h₃ : γ = ContinuousMap.const _ 1 := ContinuousMap.ext fun s => by
      simpa using h₂ s
    rw [← h₁, h₃]
    exact (StableStrTuple.rotate_one p).symm
  · rintro ⟨p, β : C(ExtSimplex L.unop.len, Matrix.orthogonalGroup (Fin n) ℝ)⟩
    refine ⟨StableStrTuple.rotate ⟨fun s => (β s)⁻¹, β.continuous.inv⟩ p,
      (mk_eq_mk_iff _ _ _ _).2 ⟨β, ?_, fun s => mul_one _⟩⟩
    refine (StableStrTuple.rotate_mul β _ p).symm.trans ((congrArg
      (StableStrTuple.rotate · p) ?_).trans (StableStrTuple.rotate_one p))
    exact ContinuousMap.ext fun s => mul_inv_cancel (β s)

section Frames

variable {X : Type} {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace X] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]

/-- For the orthonormal frames of a vector bundle `E`, an orbit gives a bordism with an
`(X, E)`-structure: the framing followed by the isometry of the frame.  This is a map of
`Γ`-objects. -/
theorem exists_hom_structured : ∃ φ : framedOrbits n d (OrthonormalFrameB n E) ⟶
    PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n d,
    ∀ (m : SegalGamma) (K : (Fin d → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ)
      (p : (((PBordFrGamma n d).obj m).obj K).obj L)
      (β : C(ExtSimplex L.unop.len, OrthonormalFrameB n E)),
      ((φ.app m).app K).app L (framedOrbits.mk p β) = StableStrTuple.frame β p := by
  refine ⟨{
    app m :=
      { app K :=
          { app L := TypeCat.ofHom (Quot.lift (fun x => (PBordFrGamma.frame E m K).app L x) ?_)
            naturality L L' θ := ?_ }
        naturality K K' g := ?_ }
    naturality m m' f := ?_ }, fun m K L p β => rfl⟩
  · rintro x _ ⟨γ, rfl⟩
    exact (PBordFrGamma.frame_smulApp m K L γ x.1 x.2).symm
  · ext ⟨x⟩
    exact (PBordFrGamma.frame E m K).naturality_apply θ x
  · ext L ⟨x⟩
    exact (StableStrTuple.frame_reindex x.2 (fun i => (g.unop i).toOrderHom) x.1).symm
  · ext K L ⟨x⟩
    exact (StableStrTuple.frame_gamma x.2 f.hom.toFun x.1).symm

/-- The point with its standard framing and a frame of `E` gives the point with the structure of
this frame. -/
theorem frame_point (b : OrthonormalFrameB n E) :
    StableStrTuple.frame (k := fun _ => 0) (ContinuousMap.const (ExtSimplex 0) b)
      (PBordFrGamma.point n) = PBordStrGamma.point b.proj b.basis := by
  refine Subtype.ext (Prod.ext rfl (funext fun _ => ?_))
  exact (Set.range_comp _ _).symm.trans (congrArg Set.range (funext fun q => Prod.ext rfl rfl))

/-- Frames over different points of the base give different orbits. -/
theorem mk_point_ne {b b' : OrthonormalFrameB n E} (h : b.proj ≠ b'.proj) :
    framedOrbits.mk (PBordFrGamma.point n) (ContinuousMap.const _ b) ≠
      framedOrbits.mk (PBordFrGamma.point n) (ContinuousMap.const _ b') := by
  intro he
  obtain ⟨γ, -, h'⟩ := (mk_eq_mk_iff _ _ _ _).1 he
  have h₁ := congrArg OrthonormalFrameB.proj (h' (ExtSimplex.vertex 0))
  exact h h₁

end Frames

end Published2.StructuredBordism.FramedOrbitsTest
