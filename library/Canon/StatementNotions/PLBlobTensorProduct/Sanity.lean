import Canon.Lemmas.StatementNotions.AInfinityTensorProduct.DifferentCuts
import Canon.Lemmas.StatementNotions.PLBlobTensorProduct.DegreeZero
import Canon.Lemmas.StatementNotions.PLBlobTensorProduct.Functions
import Canon.Lemmas.StatementNotions.PLBlobTensorProduct.OneField
import Canon.Models.StatementNotions.PLBlobTensorProduct.Paths
import Canon.StatementNotions.PLBlobTensorProduct

/-!
# Tests for the tensor product of modules of blob complexes

* Gluing along every cut is a chain map to the blob complex of `M ∪ Y × [0, 1] ∪ M'`.
* A morphism of the category of `Y` acts on either side up to homotopy, and nothing is identified:
  the sum of the pieces over all cuts is a subcomplex, unlike in the colimit.
* In degree zero the tensor product is the quotient of the sum, over all cuts and all fields on `Y`,
  of the tensor products of the values of the two modules, by the relations `m a ⊗ m' = m ⊗ a m'`
  for the morphisms `a` of the category of `Y`.
* **The fundamental groupoid**: let the fields be the maps to a space `T` modulo homotopy, and let
  `Y` be a point that cuts an interval.  In degree `0` the category is the fundamental groupoid of
  `T`, and the modules are given by the paths that start at `a` and by those that end at `b`.  The
  homology of degree `0` of the tensor product is free on the homotopy classes of paths from `a` to
  `b`.
* Let the fields be the functions to a set `T`, all with the same boundary value identified, and let
  `M` and `M'` with collars be balls that meet in a closed manifold `Y`.  The homology of degree `0`
  of the tensor product is one-dimensional, no matter how many functions there are on `Y`.
* If `T` is a point, then there is no homology of positive degree.
-/

noncomputable section

namespace PLBlob.PLBlobTensorProductSanity

open CategoryTheory Limits MonoidalCategory Set OneBall LocalRelations BlobCategory
  AInfinityCategory PLFieldsSanity PLLocalRelationsSanity FurtherProofs.BlobGluing

universe w

section General

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w} [CommRing K] {U : LocalRelations S K}
  {M M' W : Manifold (n + 1)} {Y : Manifold n} {G : GluedAlong M M' Y W} {d : S.Field Y.bdry}
  {A : U.BlobCategory d} {r : S.Field G.left.rest} {r' : S.Field G.right.rest}
  (R : A.RightModule G.left r) (L : A.LeftModule G.right r')

/-- **Gluing** along every cut: for every height `t` and every field `x` on `Y`, the diagrams on the
parts below and above `t` are glued. -/
theorem exists_isGluingMap :
    ∃ f : BlobCategory.tensorProduct R L ⟶ U.blobComplex (G.stretchConditions r r' d),
      ∀ u, U.IsGluingMap (G.leftIncl (J := .mk u.1.2.1) rfl u.1.2.2.le)
        (G.rightIncl (J := .mk u.1.2.2) u.1.2.1.le rfl)
        (cut R.toRightModule L.toLeftModule u ≫ f) :=
  CutFields.exists_gluingMap R L

/-- **A homotopy colimit**: a morphism of the category may act on either side up to homotopy, but
the pieces at different cuts are not identified, as they would be in the colimit: their sum, over
all heights of the cut and all fields on `Y`, is a subcomplex of the tensor product. -/
theorem exists_mono :
    ∃ i : ∀ u : Ioo (0 : ℝ) 1 × {x : S.Field Y // S.Restricts Y.bdryIncl x d},
        (rightComplex U d G.left r u.2).obj (.mk u.1.2.1) ⊗
          (leftComplex U d G.right r' u.2).obj (.mk u.1.2.2) ⟶ BlobCategory.tensorProduct R L,
      Mono (Sigma.desc i) ∧
      ∀ (u v : Ioo (0 : ℝ) 1 × {x : S.Field Y // S.Restricts Y.bdryIncl x d}) (h : u.1 < v.1),
        Nonempty (Homotopy (R.act u.2 v.2 u.1.2.1 h ▷ _ ≫ i v)
          ((α_ _ _ _).hom ≫ _ ◁ L.act u.2 v.2 h v.1.2.2 ≫ i u)) :=
  ⟨cut R.toRightModule L.toLeftModule, mono_desc_cut R.toRightModule L.toLeftModule,
    fun _ _ h => nonempty_homotopy_cut R.toRightModule L.toLeftModule h⟩

open FieldTheoryResults.BlobGluing in
/-- **The quotient by the two actions**: the maps from the tensor product to a module `T` in degree
zero are the families of maps on the tensor products of the values of the two modules, for every
height of the cut and every field on `Y`, for which a morphism of the category may act on either
side. -/
theorem existsUnique_desc {T : ChainComplex (ModuleCat.{w} K) ℕ} (hT : ∀ n, n ≠ 0 → IsZero (T.X n))
    (f : ∀ u : Ioo (0 : ℝ) 1 × {x : S.Field Y // S.Restricts Y.bdryIncl x d},
      (rightComplex U d G.left r u.2).obj (.mk u.1.2.1) ⊗
        (leftComplex U d G.right r' u.2).obj (.mk u.1.2.2) ⟶ T)
    (hf : ∀ (u v : Ioo (0 : ℝ) 1 × {x : S.Field Y // S.Restricts Y.bdryIncl x d})
      (h : u.1 < v.1), R.act u.2 v.2 u.1.2.1 h ▷ _ ≫ f v =
        (α_ _ _ _).hom ≫ _ ◁ L.act u.2 v.2 h v.1.2.2 ≫ f u) :
    ∃! g : BlobCategory.tensorProduct R L ⟶ T,
      ∀ u, cut R.toRightModule L.toLeftModule u ≫ g = f u :=
  ⟨_, cut_desc _ _ f hf, fun _ h => hom_ext_of_isZero _ _ hT
    fun u => (h u).trans (cut_desc _ _ f hf u).symm⟩

end General

/-! ### The fundamental groupoid -/

section Maps

variable {K : Type w} [CommRing K] {T : Type} [TopologicalSpace T] {M M' W : Manifold (0 + 1)}

/-- **Paths from `a` to `b`**: let the fields be the maps to a space modulo homotopy, and let two
intervals meet in a point.  The values at the free ends `x` and `x'` are given.  The tensor product
over the fundamental groupoid is free, in degree zero, on the homotopy classes of paths between
these values. -/
theorem nonempty_equiv_paths {G : GluedAlong M M' point W}
    (hM : (G.left.collar .unit 0 (.inl rfl)).IsBall)
    (hM' : (G.right.collar .unit 1 (.inr rfl)).IsBall) {d : (maps (0 + 1) T).Field point.bdry}
    {r : (maps (0 + 1) T).Field G.left.rest} {r' : (maps (0 + 1) T).Field G.right.rest}
    {A : (homotopyRelations K T).BlobCategory d} (R : A.RightModule G.left r)
    (L : A.LeftModule G.right r') (x : G.left.rest) (x' : G.right.rest) :
    Nonempty ((BlobCategory.tensorProduct R L).homology 0 ≃ₗ[K]
      Path.Homotopic.Quotient (r.1 x) (r'.1 x') →₀ K) := by
  obtain ⟨c, hc⟩ := GluedAlong.nonempty_stretchConditions (G := G) (r := r) (r' := r') (d := d)
    (fun _ _ => funext isEmptyElim) (fun _ _ => funext isEmptyElim) (by omega)
  obtain ⟨hG, f, hf, h⟩ := exists_pathClass (d := d) (r := r) (r' := r') hM hM' x x'
  exact CutFields.nonempty_homology_equiv hG hM hM' hc hf h

/-- An interval that is cut at a point, with such modules, for every space `T` and all points `a`
and `b` of it. -/
theorem exists_equiv_paths (K : Type w) [Field K] (a b : T) : ∃ (M M' W : Manifold (0 + 1))
    (G : GluedAlong M M' point W) (d : _) (A : (homotopyRelations K T).BlobCategory d)
    (R : A.RightModule G.left (constantMap _ a)) (L : A.LeftModule G.right (constantMap _ b)),
      W.IsBall ∧ Nonempty ((BlobCategory.tensorProduct R L).homology 0 ≃ₗ[K]
        Path.Homotopic.Quotient a b →₀ K) := by
  obtain ⟨M, M', W, G, d, A, hW, hM, hM', ⟨x⟩, ⟨x'⟩, ⟨R⟩, ⟨L⟩⟩ := exists_modules_maps K a b
  exact ⟨M, M', W, G, d, A, R, L, hW, nonempty_equiv_paths hM hM' R L x x'⟩

end Maps

/-! ### All fields identified -/

section Functions

variable {n : ℕ} {K : Type w} [Field K] {M M' W : Manifold (n + 1)} {Y : Manifold n} {T : Type}
  [Inhabited T]

/-- **The homology of degree zero** is one-dimensional if `Y` is closed, `M` and `M'` with collars
are balls, and all functions with the same boundary value are identified. -/
theorem finrank_homology_zero (G : GluedAlong M M' Y W) [IsEmpty Y.bdry]
    (hM : (G.left.collar .unit 0 (.inl rfl)).IsBall)
    (hM' : (G.right.collar .unit 1 (.inr rfl)).IsBall) {d r r'}
    {A : (sumZero (functions (n + 1) T) K).BlobCategory d} (R : A.RightModule G.left r)
    (L : A.LeftModule G.right r') :
    Module.finrank K ((BlobCategory.tensorProduct R L).homology 0) = 1 :=
  finrank_homology_tensorProduct R L (ι := isEmptyElim) isEmptyElim (funext isEmptyElim)
    (ι' := isEmptyElim) isEmptyElim (funext isEmptyElim) functions_bd_surjective hM hM'
    ⟨⟨default, by omega⟩, funext isEmptyElim⟩

/-- **In positive degrees** there is no homology if `T` is a point: all cuts give the same complex,
and the space of all finite sets of cuts is contractible. -/
theorem exactAt (G : GluedAlong M M' Y W) [IsEmpty Y.bdry] {d r r'}
    {A : (sumZero (functions (n + 1) Unit) K).BlobCategory d} (R : A.RightModule G.left r)
    (L : A.LeftModule G.right r') {q : ℕ} (hq : q ≠ 0) :
    (BlobCategory.tensorProduct R L).ExactAt q := by
  have (k : ℕ) (X : Manifold k) : Subsingleton ((functions (n + 1) Unit).Field X) :=
    ⟨fun _ _ => Subtype.ext (Subsingleton.elim _ _)⟩
  have : Unique {x : (functions (n + 1) Unit).Field Y // (functions ..).Restricts Y.bdryIncl x d} :=
    uniqueOfSubsingleton ⟨⟨default, by omega⟩, rfl⟩
  exact exactAt_tensorProduct R L (ι := isEmptyElim) isEmptyElim rfl (ι' := isEmptyElim) isEmptyElim
    rfl functions_bd_surjective hq

variable (K T) in
/-- An interval that is cut at a point. -/
theorem exists_tensorProduct : ∃ (M M' W : Manifold (0 + 1)) (G : GluedAlong M M' point W) (d : _)
    (r : _) (r' : _) (A : (sumZero (functions (0 + 1) T) K).BlobCategory d)
    (R : A.RightModule G.left r) (L : A.LeftModule G.right r'), W.IsBall ∧
      Module.finrank K ((BlobCategory.tensorProduct R L).homology 0) = 1 := by
  obtain ⟨M, M', W, G, d, r, r', A, hW, hM, hM', ⟨R⟩, ⟨L⟩⟩ := exists_modules T K
  exact ⟨M, M', W, G, d, r, r', A, R, L, hW, finrank_homology_zero G hM hM' R L⟩

end Functions

end PLBlob.PLBlobTensorProductSanity

end
