import Canon.Bordism.Higher.FramedPoint
import Canon.Lemmas.Bordism.Higher.FramedPoint
import Canon.Lemmas.FurtherTheory.TangentialMap
import Canon.Published2.StructuredBordism.Map

/-!
# Tests for the change of tangential structure

The map keeps intervals and underlying bordisms and moves the vectors of the bundle; identities
give identities and composites give composites; on types of tangential structure it is the functor
that sends a type of structure to its bordisms.  The point with the structure of a frame goes to the
point with the structure of the image of this frame, so that a bundle map that moves a frame, as the
reversal of the vectors of a trivial bundle, does not give the identity.
-/

namespace Published2.StructuredBordism.MapTest

open Bundle CategoryTheory HigherBord Opposite Published2.StructuredBordism Simplicial

variable {X X' X'' F F' F'' : Type} {E : X → Type} {E' : X' → Type} {E'' : X'' → Type}
  [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [TopologicalSpace X'] [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [∀ x, AddCommGroup (E' x)] [∀ x, Module ℝ (E' x)] [∀ x, TopologicalSpace (E' x)]
  [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E'] [VectorBundle ℝ F' E']
  [TopologicalSpace X''] [NormedAddCommGroup F''] [NormedSpace ℝ F'']
  [∀ x, AddCommGroup (E'' x)] [∀ x, Module ℝ (E'' x)] [∀ x, TopologicalSpace (E'' x)]
  [TopologicalSpace (TotalSpace F'' E'')] [FiberBundle F'' E''] [VectorBundle ℝ F'' E'']

/-- The intervals of a tuple of structured bordisms are kept, and in the graph of every entry, the
set of the triples of a point, a tangent vector and its image in the bundle, the images are moved
by the bundle map. -/
theorem map_app_val {Φ : TotalSpace F E → TotalSpace F' E'} (hΦ : IsBundleMap Φ) {n d m : ℕ}
    (K : (Fin d → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ)
    (p : StableStrTuple F E n d m (fun i => (K.unop i).len) L.unop.len) :
    ((((map hΦ n d).app m).app K).app L p :
      StableStrTuple F' E' n d m (fun i => (K.unop i).len) L.unop.len).1 =
        (p.1.1, fun β => (fun z => (z.1, Φ z.2)) '' p.1.2 β) :=
  rfl

/-- The identity of a bundle changes nothing. -/
theorem map_id (h : IsBundleMap (id : TotalSpace F E → TotalSpace F E)) (n d : ℕ) :
    map h n d = 𝟙 (PBordStrGamma F E n d) := by
  ext m K L p : 8
  exact StableStrTuple.postcomp_snd (F := F) (E := E) p

/-- The change of structure along a composite is the composite of the changes. -/
theorem map_comp {Φ : TotalSpace F E → TotalSpace F' E'}
    {Ψ : TotalSpace F' E' → TotalSpace F'' E''} (hΦ : IsBundleMap Φ) (hΨ : IsBundleMap Ψ)
    (h : IsBundleMap (Ψ ∘ Φ)) (n d : ℕ) : map h n d = map hΦ n d ≫ map hΨ n d := by
  ext m K L p : 8
  refine Subtype.ext (Prod.ext rfl (funext fun β => ?_))
  exact (Set.image_image (GraphInf.post fun q => Ψ q.2) (GraphInf.post fun q => Φ q.2) _).symm

/-- The underlying bordisms do not change. -/
theorem map_comp_forget {Φ : TotalSpace F E → TotalSpace F' E'} (hΦ : IsBundleMap Φ) (n d : ℕ) :
    map hΦ n d ≫ PBordStrGamma.forget F' E' n d = PBordStrGamma.forget F E n d := by
  ext m K L p : 8
  exact Subtype.ext (Prod.ext rfl (funext fun β => GraphInf.support_image_post _ _))

/-- On types of tangential structure, vector bundles of rank `n`, this is the functor of the
library that sends a type of structure to the bordisms with such a structure. -/
theorem bordisms_map {n : ℕ} {ξ η : TangentialType n} (φ : ξ ⟶ η)
    (h : IsBundleMap fun z : TotalSpace (EuclideanSpace ℝ (Fin n)) ξ.bundle.E =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (φ.1.1 z.proj) (φ.1.2 z.proj z.snd)) :
    (TangentialType.bordisms n).map φ = map h n n :=
  rfl

/-- If a bundle map carries the vectors of a fibre with given coordinates in an orthonormal basis
`b` to those with the same coordinates in an orthonormal basis `b'` of another fibre, then it
carries the point with the structure of `b` to the point with the structure of `b'`. -/
theorem map_point {n : ℕ} {D : X → Type} {D' : X' → Type} [∀ x, NormedAddCommGroup (D x)]
    [∀ x, InnerProductSpace ℝ (D x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) D)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) D] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) D]
    [∀ x, NormedAddCommGroup (D' x)] [∀ x, InnerProductSpace ℝ (D' x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) D')]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) D'] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) D']
    {Φ : TotalSpace (EuclideanSpace ℝ (Fin n)) D → TotalSpace (EuclideanSpace ℝ (Fin n)) D'}
    (hΦ : IsBundleMap Φ) (x : X) (x' : X') (b : OrthonormalBasis (Fin n) ℝ (D x))
    (b' : OrthonormalBasis (Fin n) ℝ (D' x'))
    (h : ∀ v, Φ ⟨x, b.repr.symm v⟩ = ⟨x', b'.repr.symm v⟩) :
    (((map hΦ n n).app (1 : ℕ)).app (op (HigherCat.zeroIndex n))).app (op ⦋0⦌)
      (PBordStrGamma.point x b) = PBordStrGamma.point x' b' := by
  refine Subtype.ext (Prod.ext rfl (funext fun β => ?_))
  refine (Set.range_comp _ _).symm.trans (congrArg Set.range (funext fun q => ?_))
  exact Prod.ext rfl (h _)

/-- The map sees the structures: a bundle map from `E` to itself that carries an orthonormal frame
to a different one does not give the identity. -/
theorem map_ne_id {n : ℕ} {D : X → Type} [∀ x, NormedAddCommGroup (D x)]
    [∀ x, InnerProductSpace ℝ (D x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) D)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) D] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) D]
    {Φ : TotalSpace (EuclideanSpace ℝ (Fin n)) D → TotalSpace (EuclideanSpace ℝ (Fin n)) D}
    (hΦ : IsBundleMap Φ) (x : X) {b b' : OrthonormalBasis (Fin n) ℝ (D x)} (hb : b ≠ b')
    (h : ∀ v, Φ ⟨x, b.repr.symm v⟩ = ⟨x, b'.repr.symm v⟩) : map hΦ n n ≠ 𝟙 _ := by
  intro he
  have hp : PBordStrGamma.point x b = PBordStrGamma.point x b' := by
    rw [← map_point hΦ x x b b' h, he]
    rfl
  refine hb (DFunLike.coe_injective (funext fun j => ?_))
  have hz : ((((0, fun _ => 1 / 2, ExtSimplex.vertex 0), (0, Pi.single j 1)),
      ⟨x, ∑ i, (Pi.single j 1 : Fin n → ℝ) i • b i⟩) :
      GraphInf (EuclideanSpace ℝ (Fin n)) D n 0) ∈ (PBordStrGamma.point x b).1.2 0 :=
    (PBordStrGamma.mem_point_graph x b _).2 ⟨rfl, fun _ => by norm_num, rfl, rfl⟩
  rw [hp, PBordStrGamma.mem_point_graph] at hz
  have hj := TotalSpace.mk_inj.1 hz.2.2.2
  simpa [Pi.single_apply, Finset.sum_ite_eq'] using hj

/-- Reversing the vectors of the trivial bundle of positive rank over a point reverses framings,
so that it does not give the identity. -/
theorem map_reverse_ne_id {n : ℕ} (hn : 0 < n)
    (h : IsBundleMap fun z : TotalSpace (EuclideanSpace ℝ (Fin n))
      (Trivial PUnit (EuclideanSpace ℝ (Fin n))) =>
        (⟨z.proj, -z.snd⟩ : TotalSpace (EuclideanSpace ℝ (Fin n))
          (Trivial PUnit (EuclideanSpace ℝ (Fin n))))) : map h n n ≠ 𝟙 _ := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  refine map_ne_id (D := Trivial PUnit (EuclideanSpace ℝ (Fin n))) h PUnit.unit (b := b)
    (b' := b.map (LinearIsometryEquiv.neg ℝ)) (fun hb => ?_) fun v => rfl
  have := congrArg (fun c : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) =>
    c ⟨0, hn⟩ ⟨0, hn⟩) hb
  norm_num [b] at this

end Published2.StructuredBordism.MapTest
