import Canon.Export.Higher.SliceForget
import Canon.InfinityCat.FullSubcomplex.Sanity
import Canon.Published3.InfinityCategory.SliceOver
import Canon.Published3.SimplicialSet.TotalDecalage.Sanity

/-!
# Tests of the projection, the restriction and the identity objects of slices

On Joyal's form of the slice, where a simplex is a map out of a join, the projection and the
restriction are restrictions of that map.  Over a simplex the simplices of the slice are the
simplices of `C` with a given last face.
-/

namespace Published3.SliceOverSanity

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite
open AugmentedSimplexCategory (equivAugmentedSimplicialObject inclusion tensorObjOf tensorHomOf inl'
  inr' inl_comp_tensorHom inr_comp_tensorHom)
open SliceOver SliceDecalage TotalDecalageSanity SSet.JoinSliceSanity

variable {J K L C : SSet.{u}}

/-! ### Maps out of a join -/

/-- The projection sends a map `Δ[n] ⋆ L ⟶ C` to its restriction to `Δ[n]`. -/
theorem forget_join (p : L ⟶ C) (n : SimplexCategory) (g : (SSet.slice p).obj (op n)) :
    (forget p).app (op n) (sliceEquivSliceOver p n g) =
      SSet.yonedaEquiv ((SSet.joinInl (SSet.stdSimplex.obj n)).app L ≫ g.1) :=
  Functor.map_id_apply (equivAugmentedSimplicialObject.inverse.obj
    ((SimplicialObject.trivAugmentation _).obj C)) _ _

/-- The restriction along `i` sends a map `Δ[n] ⋆ L ⟶ C` to its composite with `Δ[n] ⋆ i`. -/
theorem restrict_join (i : K ⟶ L) (p : L ⟶ C) (n : SimplexCategory)
    (g : (SSet.slice p).obj (op n)) :
    ((restrict i p).app (op n) (sliceEquivSliceOver p n g)).1 =
      sliceHomEquiv n K C (SSet.join.map (𝟙 (SSet.stdSimplex.obj n), i) ≫ g.1) :=
  (sliceHomEquiv_restrict n i g.1).symm

/-- Over a vertex the projection is the one defined for slices over a vertex. -/
theorem forget_const (x : C _⦋0⦌) :
    forget (SSet.const x : Δ[0] ⟶ C) = Export.sliceOverVertexForget x :=
  rfl

/-- Restriction along an identity does nothing. -/
theorem restrict_id (p : L ⟶ C) (n : SimplexCategoryᵒᵖ) (s : (SSet.sliceOver p).obj n) :
    ((restrict (𝟙 L) p).app n s).1 = s.1 := by
  change equivAugmentedSimplicialObject.inverse.map
    ((SimplicialObject.trivAugmentation _).map (𝟙 L)) ≫ s.1 = s.1
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp]

/-- Restriction along a composite is a composite of restrictions. -/
theorem restrict_comp (j : J ⟶ K) (i : K ⟶ L) (p : L ⟶ C) (n : SimplexCategoryᵒᵖ)
    (s : (SSet.sliceOver p).obj n) :
    ((restrict (j ≫ i) p).app n s).1 = ((restrict j (i ≫ p)).app n ((restrict i p).app n s)).1 := by
  change equivAugmentedSimplicialObject.inverse.map
    ((SimplicialObject.trivAugmentation _).map (j ≫ i)) ≫ s.1 = _
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, Category.assoc]
  rfl

/-! ### Objects in a full subcategory -/

/-- `C⁰_{/p}` is the fibre product of `C_{/p}` and `C⁰` over `C`. -/
theorem full_isPullback (P : Set (C _⦋0⦌)) (p : L ⟶ C) :
    IsPullback (full P p).ι ((InfinityCat.fullSubcomplex C P).fromPreimage (forget p)) (forget p)
      (InfinityCat.fullSubcomplex C P).ι :=
  ⟨⟨rfl⟩, ⟨Limits.PullbackCone.IsLimit.mk _
    (fun s ↦ SSet.Subcomplex.lift s.fst (by
      rintro n _ ⟨a, rfl⟩
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app s.condition n) a
      exact (congrArg (· ∈ (InfinityCat.fullSubcomplex C P).obj n) h).mpr (s.snd.app n a).2))
    (fun s ↦ rfl)
    (fun s ↦ (cancel_mono (InfinityCat.fullSubcomplex C P).ι).1 s.condition)
    (fun s m h _ ↦ (cancel_mono (full P p).ι).1 h)⟩⟩

/-- With all objects allowed, `C⁰_{/p}` is the whole slice. -/
theorem full_univ (p : L ⟶ C) : full Set.univ p = ⊤ :=
  top_unique fun _ _ _ _ ↦ trivial

/-- With no object allowed, `C⁰_{/p}` is empty. -/
theorem full_empty (p : L ⟶ C) : full ∅ p = ⊥ :=
  bot_unique fun _ _ h ↦ (h (SimplexCategory.const _ _ 0)).elim

/-! ### The slice over a simplex -/

variable {k m n : SimplexCategory}

/-- A `k`-simplex of the slice over an `n`-simplex is a `(k + 1 + n)`-simplex of `C`; it projects to
its face on the first `k + 1` vertices. -/
theorem forget_simplex (p : SSet.stdSimplex.obj n ⟶ C) (s : (SSet.sliceOver p).obj (op k)) :
    (forget p).app (op k) s = C.map (inl' k n).op ((toDecalage p).app (op k) s) := by
  let g : op (WithInitial.of n) ⟶ op (WithInitial.star : AugmentedSimplexCategory) :=
    (WithInitial.starInitial.to _).op
  have h := subsingleton_star _ (Limits.Types.terminalIso.inv PUnit.unit)
    ((augment (SSet.stdSimplex.obj n)).map g (idSimplex n))
  refine (congrArg ((augment C).map (ρ_ (inclusion.obj k)).inv.op)
    ((congrArg _ h).trans (NatTrans.naturality_apply s.1 g (idSimplex n)))).trans ?_
  change (augment C).map (ρ_ (inclusion.obj k)).inv.op
    ((augment C).map (inclusion.obj k ◁ g.unop).op (s.1.app (op (.of n)) (idSimplex n))) = _
  exact (Functor.map_comp_apply (augment C) _ _ _).symm

/-- Restriction along an operator `θ : [m] ⟶ [n]` acts on the last `n + 1` vertices. -/
theorem restrict_simplex (θ : m ⟶ n) (p : SSet.stdSimplex.obj n ⟶ C)
    (s : (SSet.sliceOver p).obj (op k)) :
    (toDecalage (SSet.stdSimplex.map θ ≫ p)).app (op k)
        ((restrict (SSet.stdSimplex.map θ) p).app (op k) s) =
      C.map (tensorHomOf (𝟙 k) θ).op ((toDecalage p).app (op k) s) := by
  have h : (SSet.stdSimplex.{u}.map θ).app (op m) (SSet.stdSimplex.objEquiv.symm (𝟙 m)) =
      (SSet.stdSimplex.{u}.obj n).map θ.op (SSet.stdSimplex.objEquiv.symm (𝟙 n)) :=
    congrArg SSet.stdSimplex.objEquiv.symm ((Category.id_comp θ).trans (Category.comp_id θ).symm)
  exact (congrArg (s.1.app (op (.of m))) h).trans
    (NatTrans.naturality_apply s.1 (inclusion.map θ).op (idSimplex n))

/-- The simplices of `C⁰_{/p}` over an `n`-simplex `p` are the `(k + 1 + n)`-simplices of `C` with
last face `p` whose first `k + 1` vertices belong to `C⁰`. -/
theorem exists_full_simplex_iff (P : Set (C _⦋0⦌)) (p : SSet.stdSimplex.obj n ⟶ C)
    (τ : C.obj (op (tensorObjOf k n))) :
    (∃ s ∈ (full P p).obj (op k), (toDecalage p).app (op k) s = τ) ↔
      C.map (inr' k n).op τ = SSet.yonedaEquiv p ∧
        ∀ v : ⦋0⦌ ⟶ k, C.map (v ≫ inl' k n).op τ ∈ P := by
  have h (s : (SSet.sliceOver p).obj (op k)) (v : ⦋0⦌ ⟶ k) :
      C.map v.op ((forget p).app (op k) s) =
        C.map (v ≫ inl' k n).op ((toDecalage p).app (op k) s) :=
    (congrArg _ (forget_simplex p s)).trans (Functor.map_comp_apply C _ _ _).symm
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨toDecalage_face p s, fun v ↦ (congrArg (· ∈ P) (h s v)).mp (hs v)⟩
  · rintro ⟨h₁, h₂⟩
    obtain ⟨s, rfl⟩ := exists_toDecalage_eq p τ h₁
    exact ⟨s, fun v ↦ (congrArg (· ∈ P) (h s v)).mpr (h₂ v), rfl⟩

/-- On the simplices of `C⁰_{/p}` restriction along an operator `θ : [m] ⟶ [n]` acts on the last
`n + 1` vertices too. -/
theorem fullRestrict_simplex (P : Set (C _⦋0⦌)) (θ : m ⟶ n) (p : SSet.stdSimplex.obj n ⟶ C)
    (s : (full P p : SSet.{u}).obj (op k)) :
    (toDecalage (SSet.stdSimplex.map θ ≫ p)).app (op k)
        ((fullRestrict P (SSet.stdSimplex.map θ) p).app (op k) s).1 =
      C.map (tensorHomOf (𝟙 k) θ).op ((toDecalage p).app (op k) s.1) :=
  restrict_simplex θ p s.1

/-! ### Identity objects -/

/-- The edge of the identity object of `x` is the degenerate edge at `x`. -/
theorem identity_edge (x : C _⦋0⦌) :
    (toDecalage (SSet.const x : Δ[0] ⟶ C)).app (op ⦋0⦌) (identity x) = C.σ 0 x :=
  congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ ↦ C.map f.op x) (Subsingleton.elim _ _)

/-- The identity object of `x` projects to `x`. -/
theorem forget_identity (x : C _⦋0⦌) :
    (forget (SSet.const x : Δ[0] ⟶ C)).app (op ⦋0⦌) (identity x) = x := by
  refine (forget_simplex _ _).trans ?_
  refine (congrArg (C.map (inl' ⦋0⦌ ⦋0⦌).op) (identity_edge x)).trans ?_
  refine (Functor.map_comp_apply C _ _ _).symm.trans ?_
  exact (congrArg (fun f : ⦋0⦌ ⟶ ⦋0⦌ ↦ C.map f.op x) (Subsingleton.elim _ (𝟙 _))).trans
    (Functor.map_id_apply C _ x)

/-- The identity object of `x` belongs to `C⁰_{/x}` exactly when `x` belongs to `C⁰`. -/
theorem identity_mem_full_iff (P : Set (C _⦋0⦌)) (x : C _⦋0⦌) :
    identity x ∈ (full P (SSet.const x : Δ[0] ⟶ C)).obj (op ⦋0⦌) ↔ x ∈ P :=
  (InfinityCat.FullSubcomplexSanity.vertex_mem_iff _).trans
    (iff_of_eq (congrArg (· ∈ P) (forget_identity x)))

/-- The second summand of `[m] ⊕ [0]` is the last vertex. -/
lemma inr'_apply (m : ℕ) : (inr' ⦋m⦌ ⦋0⦌).toOrderHom 0 = Fin.last (m + 1) :=
  Fin.ext (congrArg Fin.val (AugmentedSimplexCategory.inr'_eval ⦋m⦌ ⦋0⦌ 0))

/-- Collapsing the last edge keeps the last vertex. -/
lemma inr'_comp_σ (n : ℕ) :
    inr' ⦋n + 1⦌ ⦋0⦌ ≫ SimplexCategory.σ (Fin.last (n + 1)) = inr' ⦋n⦌ ⦋0⦌ := by
  refine SimplexCategory.Hom.ext_zero_left _ _ ?_
  refine (congrArg (SimplexCategory.σ (Fin.last (n + 1))).toOrderHom (inr'_apply (n + 1))).trans ?_
  exact Fin.predAbove_right_last.trans (inr'_apply n).symm

/-- Collapsing the last edge makes it degenerate. -/
lemma last_edge_comp_σ (n : ℕ) :
    (tensorHomOf (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))) (𝟙 ⦋0⦌) : ⦋1⦌ ⟶ ⦋n + 2⦌) ≫
      SimplexCategory.σ (Fin.last (n + 1)) = SimplexCategory.σ 0 ≫ inr' ⦋n⦌ ⦋0⦌ := by
  let c : ⦋0⦌ ⟶ ⦋n + 1⦌ := SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))
  refine AugmentedSimplexCategory.tensorObj_hom_ext (x := .of ⦋0⦌) (y := .of ⦋0⦌)
    (z := .of ⦋n + 1⦌) _ _ ?_ ?_
  · change inl' ⦋0⦌ ⦋0⦌ ≫ tensorHomOf c (𝟙 ⦋0⦌) ≫ SimplexCategory.σ (Fin.last (n + 1)) =
      inl' ⦋0⦌ ⦋0⦌ ≫ SimplexCategory.σ 0 ≫ inr' ⦋n⦌ ⦋0⦌
    have h : inl' ⦋0⦌ ⦋0⦌ ≫ tensorHomOf c (𝟙 ⦋0⦌) = c ≫ inl' ⦋n + 1⦌ ⦋0⦌ :=
      inl_comp_tensorHom (x₁ := .of ⦋0⦌) (y₁ := .of ⦋n + 1⦌) c (𝟙 (WithInitial.of ⦋0⦌))
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
    rw [inl'_eq_δ]
    refine SimplexCategory.Hom.ext_zero_left _ _ ?_
    refine Eq.trans ?_ (inr'_apply n).symm
    exact (congrArg (Fin.predAbove (Fin.last (n + 1))) (Fin.succAbove_last_apply _)).trans
      Fin.predAbove_last_castSucc
  · change inr' ⦋0⦌ ⦋0⦌ ≫ tensorHomOf c (𝟙 ⦋0⦌) ≫ SimplexCategory.σ (Fin.last (n + 1)) =
      inr' ⦋0⦌ ⦋0⦌ ≫ SimplexCategory.σ 0 ≫ inr' ⦋n⦌ ⦋0⦌
    have h : inr' ⦋0⦌ ⦋0⦌ ≫ tensorHomOf c (𝟙 ⦋0⦌) = 𝟙 _ ≫ inr' ⦋n + 1⦌ ⦋0⦌ :=
      inr_comp_tensorHom (x₁ := .of ⦋0⦌) (y₁ := .of ⦋n + 1⦌) c (𝟙 (WithInitial.of ⦋0⦌))
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
    rw [Category.id_comp, inr'_comp_σ]
    exact congrArg (· ≫ inr' ⦋n⦌ ⦋0⦌)
      (Subsingleton.elim (𝟙 ⦋0⦌) (inr' ⦋0⦌ ⦋0⦌ ≫ SimplexCategory.σ 0))

/-- The identity object of `x` is final in the slice over `x`: every simplex of the slice is the
last face of a simplex with last vertex the identity object. -/
theorem exists_last_identity (x : C _⦋0⦌) (n : ℕ) (s : (SSet.sliceOverVertex x) _⦋n⦌) :
    ∃ t : (SSet.sliceOverVertex x) _⦋n + 1⦌, (SSet.sliceOverVertex x).δ (Fin.last (n + 1)) t = s ∧
      (SSet.sliceOverVertex x).map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op t =
        identity x := by
  let p : Δ[0] ⟶ C := SSet.const x
  let τ : C _⦋n + 1⦌ := (toDecalage p).app (op ⦋n⦌) s
  have hτ : C.map (inr' ⦋n⦌ ⦋0⦌).op τ = SSet.yonedaEquiv p := toDecalage_face p s
  have hx : SSet.yonedaEquiv p = x :=
    (congrArg (fun f : ⦋0⦌ ⟶ ⦋0⦌ ↦ C.map f.op x) (Subsingleton.elim _ (𝟙 _))).trans
      (Functor.map_id_apply C _ x)
  obtain ⟨t, ht⟩ := exists_toDecalage_eq p (k := ⦋n + 1⦌) (C.σ (Fin.last (n + 1)) τ)
    ((Functor.map_comp_apply C _ _ _).symm.trans
      ((congrArg (fun f ↦ C.map f.op τ) (inr'_comp_σ n)).trans hτ))
  refine ⟨t, toDecalage_injective p ⦋n⦌ ?_, toDecalage_injective p ⦋0⦌ ?_⟩
  · refine (NatTrans.naturality_apply (toDecalage p) _ t).trans ((congrArg _ ht).trans ?_)
    exact (δ_row_zero C n (Fin.last (n + 1)) _).trans
      (ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_self C) τ)
  · refine (NatTrans.naturality_apply (toDecalage p) _ t).trans ((congrArg _ ht).trans ?_)
    refine Eq.trans ?_ (identity_edge x).symm
    refine (Functor.map_comp_apply C _ _ τ).symm.trans ?_
    refine (congrArg (fun f ↦ C.map f.op τ) (last_edge_comp_σ n)).trans ?_
    exact (Functor.map_comp_apply C _ _ τ).trans (congrArg (C.σ 0) (hτ.trans hx))

end Published3.SliceOverSanity
