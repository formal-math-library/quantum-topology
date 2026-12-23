/-
Tests and examples of unital factorization algebras on a set of points.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Presentation
import Canon.CategoryTheory.Bicategory.TwoCore
import Canon.Lemmas.Bicategory.CatShuffle
import Canon.RepresentationTheory.GeometricLanglands.BoundaryTheory.FactorizationAlgebra
import Mathlib.NumberTheory.Padics.PadicIntegers

/-!
# Tests of factorization algebras

The main example: let `A_x`, for the points `x` of `P`, be preorders with chosen elements `a_x`,
such as the lattices in a vector space over the local field at `x` with the standard lattice. They
give a unital factorization algebra with values in categories, `Z_I = ∏_{x ∈ I} A_x`; for `I ⊆ J`
the functor `Z_I → Z_J` puts `a_x` at the new points `x`.
-/

namespace ComplementaryLemmas.FactorizationTests

open CategoryTheory Bicategory CatCartesian LocallyDiscrete
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

open FinsetFamily

section Families

variable {P : Type*}

/-- The unions `(I, J) → (I ∪ J)` are there exactly for disjoint `I`, `J`. -/
theorem nonempty_hom_union_iff [DecidableEq P] (I J : Finset P) :
    Nonempty ((single I).sum (single J) ⟶ single (I ∪ J)) ↔ Disjoint I J :=
  ⟨fun ⟨f⟩ => f.disjoint (k := Sum.inl ()) (l := Sum.inr ()) rfl Sum.inl_ne_inr, fun h =>
    ⟨⟨fun _ => (), by
      rintro (k | k)
      exacts [Finset.subset_union_left, Finset.subset_union_right], by
      rintro (k | k) (l | l) _ hkl
      exacts [(hkl rfl).elim, h, h.symm, (hkl rfl).elim]⟩⟩⟩

/-- The maps `(I) → (J)` are the inclusions of subsets. -/
theorem nonempty_hom_single_iff (I J : Finset P) : Nonempty (single I ⟶ single J) ↔ I ⊆ J :=
  ⟨fun ⟨f⟩ => f.subset (), fun h => ⟨⟨fun _ => (), fun _ => h, fun _ hkl => (hkl rfl).elim⟩⟩⟩

/-- An inclusion `(I) → (J)` has no new point only for `I = J`. -/
theorem exact_single_iff {I J : Finset P} (f : single I ⟶ single J) : exact P f ↔ I = J :=
  ⟨fun h => (f.subset ()).antisymm fun _ hx => (h () _ hx).elim fun _ hk => hk.2, fun h _ _ hx =>
    ⟨(), rfl, h ▸ hx⟩⟩

end Families

/-! ### Laws of a factorization algebra -/

section Laws

universe w v u u₁

variable {C : SymMonBicat.{w, v, u}} {P : Type u₁} (Z : UnitalFactorizationAlgebra C P)

/-- `Z_I ⊗ Z_J` is equivalent to `Z_{I ∪ J}` for disjoint `I`, `J`. -/
theorem equivalent_union [DecidableEq P] {I J : Finset P} (h : Disjoint I J) :
    Equivalent C.carrier
      (C.monoidal.tensorObj (Z.values.obj ⟨.single I⟩) (Z.values.obj ⟨.single J⟩))
      (Z.values.obj ⟨.single (I ∪ J)⟩) := by
  obtain ⟨f⟩ := (nonempty_hom_union_iff I J).2 h
  let e := Z.factor.appEquivalence (⟨.single I⟩, ⟨.single J⟩)
  exact ⟨_, IsEquivalence.comp ⟨e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩ (Z.isEquivalence_map f fun _ x hx =>
    (Finset.mem_union.1 hx).elim (fun h => ⟨Sum.inl (), rfl, h⟩) fun h => ⟨Sum.inr (), rfl, h⟩)⟩

/-- The unit of `C` is equivalent to `Z_∅`. -/
theorem equivalent_empty :
    Equivalent C.carrier C.monoidal.tensorUnit.unit (Z.values.obj ⟨.single ∅⟩) :=
  let e := Z.toHomomorphism.ι
  ⟨_, IsEquivalence.comp ⟨e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩
    (Z.isEquivalence_map ((FinsetFamily.fromEmpty P).app ⟨.single ∅⟩) fun _ _ h =>
      (Finset.notMem_empty _ h).elim)⟩

/-- The pentagon: joining four families, the two ways to pass from one bracketing to another
through associativity isomorphisms agree. -/
theorem factorAssoc_pentagon : TensorComparison.HTA1 Z.factor.hom Z.factorAssoc
    (symMonBicat (FinsetFamily P)).monoidal.pentagonator C.monoidal.pentagonator :=
  Z.toHomomorphism.hta1

end Laws

/-! ### Functors to preorders -/

section Thin

variable {C D : Cat.{0, 0}} [Quiver.IsThin D]

/-- Two natural transformations between functors to a preorder are equal. -/
theorem thin_ext {F G : C ⟶ D} (η θ : F ⟶ G) : η = θ := by
  apply Cat.Hom₂.ext
  ext x
  exact Subsingleton.elim _ _

/-- Two functors to a preorder with the same values are isomorphic. -/
def isoOfObj {F G : C ⟶ D} (h : ∀ x, F.toFunctor.obj x = G.toFunctor.obj x) : F ≅ G :=
  Cat.Hom.isoMk (NatIso.ofComponents (fun x => eqToIso (h x)) fun _ =>
    (‹Quiver.IsThin D› _ _).elim _ _)

/-- Values that are related in a preorder give a natural transformation. -/
def homOfObj {F G : C ⟶ D} (h : ∀ x, F.toFunctor.obj x ⟶ G.toFunctor.obj x) : F ⟶ G :=
  NatTrans.toCatHom₂ { app := h, naturality := fun _ _ _ => (‹Quiver.IsThin D› _ _).elim _ _ }

instance (C : Cat.{0, 0}) [Quiver.IsThin C] : Quiver.IsThin (prodObj C D) :=
  fun _ _ => ⟨fun _ _ => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩

instance : Quiver.IsThin Cat.chosenTerminal.{0, 0} :=
  fun _ _ => ⟨fun ⟨_⟩ ⟨_⟩ => congrArg ULift.up (Subsingleton.elim _ _)⟩

instance (X : Type) [Preorder X] : Quiver.IsThin (Cat.of X) :=
  fun _ _ => ⟨fun ⟨⟨_⟩⟩ ⟨⟨_⟩⟩ => rfl⟩

end Thin

section Preorders

variable {P : Type} (A : P → Type) [∀ x, Preorder (A x)] (a : ∀ x, A x)

/-- The families `(s_{k,x})` of elements `s_{k,x} ∈ A_x`, for `x ∈ F_k`. -/
def Sections (F : FinsetFamily P) : Type := ∀ k (x : F.set k), A x

instance (F : FinsetFamily P) : Preorder (Sections A F) :=
  inferInstanceAs (Preorder (∀ k (x : F.set k), A x))

variable {A}

open Classical in
/-- The extension of a family along a disjoint inclusion by `a_x` at the new points. -/
noncomputable def extend {F G : FinsetFamily P} (f : F ⟶ G) (s : Sections A F) : Sections A G :=
  fun l x => if h : ∃ k, f.toFun k = l ∧ x.1 ∈ F.set k then s h.choose ⟨x, h.choose_spec.2⟩ else a x

omit [∀ x, Preorder (A x)] in
theorem extend_apply {F G : FinsetFamily P} (f : F ⟶ G) (s : Sections A F) (k : F.index) (x : P)
    (h : x ∈ F.set k) (h' : x ∈ G.set (f.toFun k)) :
    extend a f s (f.toFun k) ⟨x, h'⟩ = s k ⟨x, h⟩ := by
  have hk : ∃ k', f.toFun k' = f.toFun k ∧ x ∈ F.set k' := ⟨k, rfl, h⟩
  rw [extend, dif_pos hk]
  have key : ∀ k' (hx : x ∈ F.set k'), f.toFun k' = f.toFun k → s k' ⟨x, hx⟩ = s k ⟨x, h⟩ := by
    intro k' hx hk'
    by_cases e : k' = k
    · subst e
      rfl
    · exact (Finset.disjoint_left.1 (f.disjoint hk' e) hx h).elim
  exact key _ _ hk.choose_spec.1

omit [∀ x, Preorder (A x)] in
theorem extend_new {F G : FinsetFamily P} (f : F ⟶ G) (s : Sections A F) (l : G.index) (x : P)
    (h : x ∈ G.set l) (h' : ∀ k, f.toFun k = l → x ∉ F.set k) : extend a f s l ⟨x, h⟩ = a x :=
  dif_neg fun ⟨k, hk, hx⟩ => h' k hk hx

theorem extend_mono {F G : FinsetFamily P} (f : F ⟶ G) :
    Monotone (extend a f : Sections A F → Sections A G) := by
  intro s t h l x
  unfold extend
  split_ifs with hk
  · exact h _ _
  · exact le_rfl

omit [∀ x, Preorder (A x)] in
theorem extend_id (F : FinsetFamily P) (s : Sections A F) : extend a (𝟙 F) s = s := by
  funext k ⟨x, h⟩
  exact extend_apply a (𝟙 F) s k x h h

omit [∀ x, Preorder (A x)] in
theorem extend_comp {F G H : FinsetFamily P} (f : F ⟶ G) (g : G ⟶ H) (s : Sections A F) :
    extend a (f ≫ g) s = extend a g (extend a f s) := by
  funext m ⟨x, h⟩
  by_cases hl : ∃ l, g.toFun l = m ∧ x ∈ G.set l
  · obtain ⟨l, rfl, hl⟩ := hl
    rw [extend_apply a g _ l x hl h]
    by_cases hk : ∃ k, f.toFun k = l ∧ x ∈ F.set k
    · obtain ⟨k, rfl, hk⟩ := hk
      rw [extend_apply a f s k x hk hl]
      exact extend_apply a (f ≫ g) s k x hk h
    · rw [extend_new a f s l x hl fun k e hx => hk ⟨k, e, hx⟩]
      refine extend_new a (f ≫ g) s _ x h fun k e hx => ?_
      by_cases hkl : f.toFun k = l
      · exact hk ⟨k, hkl, hx⟩
      · exact Finset.disjoint_left.1 (g.disjoint e hkl) (f.subset k hx) hl
  · rw [extend_new a g _ m x h fun l e hx => hl ⟨l, e, hx⟩]
    exact extend_new a (f ≫ g) s m x h fun k e hx => hl ⟨f.toFun k, e, f.subset k hx⟩

/-- The juxtaposition of two families of elements. -/
def join {F G : FinsetFamily P} (s : Sections A F × Sections A G) : Sections A (F.sum G)
  | Sum.inl k => s.1 k
  | Sum.inr k => s.2 k

/-- The two parts of a family of elements. -/
def split {F G : FinsetFamily P} (s : Sections A (F.sum G)) : Sections A F × Sections A G :=
  (fun k => s (Sum.inl k), fun k => s (Sum.inr k))

theorem join_mono {F G : FinsetFamily P} :
    Monotone (join : Sections A F × Sections A G → Sections A (F.sum G)) := by
  rintro s t h (k | k) x
  exacts [h.1 k x, h.2 k x]

theorem split_mono {F G : FinsetFamily P} :
    Monotone (split : Sections A (F.sum G) → Sections A F × Sections A G) :=
  fun _ _ h => ⟨fun k => h (Sum.inl k), fun k => h (Sum.inr k)⟩

omit [∀ x, Preorder (A x)] in
theorem extend_join {F F' G G' : FinsetFamily P} (f : F ⟶ F') (g : G ⟶ G')
    (s : Sections A F × Sections A G) :
    extend a (sumHom f g) (join s) = join (extend a f s.1, extend a g s.2) := by
  funext l ⟨x, h⟩
  obtain l | l := l
  · by_cases hk : ∃ k, f.toFun k = l ∧ x ∈ F.set k
    · obtain ⟨k, rfl, hk⟩ := hk
      exact (extend_apply a (sumHom f g) (join s) (Sum.inl k) x hk h).trans
        (extend_apply a f s.1 k x hk h).symm
    · refine (extend_new a (sumHom f g) (join s) _ x h ?_).trans
        (extend_new a f s.1 l x h fun k e hx => hk ⟨k, e, hx⟩).symm
      rintro (k | k) e hx
      exacts [hk ⟨k, Sum.inl_injective e, hx⟩, Sum.inr_ne_inl e]
  · by_cases hk : ∃ k, g.toFun k = l ∧ x ∈ G.set k
    · obtain ⟨k, rfl, hk⟩ := hk
      exact (extend_apply a (sumHom f g) (join s) (Sum.inr k) x hk h).trans
        (extend_apply a g s.2 k x hk h).symm
    · refine (extend_new a (sumHom f g) (join s) _ x h ?_).trans
        (extend_new a g s.2 l x h fun k e hx => hk ⟨k, e, hx⟩).symm
      rintro (k | k) e hx
      exacts [Sum.inl_ne_inr e, hk ⟨k, Sum.inr_injective e, hx⟩]

omit [∀ x, Preorder (A x)] in
theorem join_split {F G : FinsetFamily P} (s : Sections A (F.sum G)) : join (split s) = s := by
  funext k
  obtain k | k := k <;> rfl

omit [∀ x, Preorder (A x)] in
theorem split_join {F G : FinsetFamily P} (s : Sections A F × Sections A G) :
    split (join s) = s := rfl

omit [∀ x, Preorder (A x)] in
theorem split_extend {F F' G G' : FinsetFamily P} (f : F ⟶ F') (g : G ⟶ G')
    (s : Sections A (F.sum G)) :
    split (extend a (sumHom f g) s) = (extend a f (split s).1, extend a g (split s).2) := by
  conv_lhs => rw [← join_split s]
  rw [extend_join, split_join]

/-- The preorders `∏_k ∏_{x ∈ F_k} A_x`, as a homomorphism to the bicategory of categories. -/
noncomputable def sections : LocallyDiscrete (FinsetFamily P) ⥤ᵖ Cat.{0, 0} :=
  pseudofunctorOfIsLocallyDiscrete (fun F => Cat.of (Sections A F.as))
    (fun f => (extend_mono a f.as).functor.toCatHom)
    (fun F => isoOfObj (extend_id a F.as))
    (fun f g => isoOfObj (extend_comp a f.as g.as))
    (fun _ _ _ => thin_ext _ _) (fun _ => thin_ext _ _) (fun _ => thin_ext _ _)

/-- The juxtaposition as a functor. -/
def joinFunctor (F G : FinsetFamily P) : Sections A F × Sections A G ⥤ Sections A (F.sum G) where
  obj := join
  map f := homOfLE (join_mono ⟨leOfHom f.1, leOfHom f.2⟩)

/-- The two parts as a functor. -/
def splitFunctor (F G : FinsetFamily P) : Sections A (F.sum G) ⥤ Sections A F × Sections A G where
  obj := split
  map f := (homOfLE (split_mono (leOfHom f)).1, homOfLE (split_mono (leOfHom f)).2)

instance (F : LocallyDiscrete (FinsetFamily P) × LocallyDiscrete (FinsetFamily P)) :
    Quiver.IsThin ((((sections a).prod (sections a)).comp
      CatCartesian.monoidalBicategory.{0, 0}.tensor).obj F) :=
  inferInstanceAs (Quiver.IsThin
    (prodObj (Cat.of (Sections A F.1.as)) (Cat.of (Sections A F.2.as))))

instance isThin_tensor (F : LocallyDiscrete (FinsetFamily P) × LocallyDiscrete (FinsetFamily P)) :
    Quiver.IsThin (((symMonBicat (FinsetFamily P)).monoidal.tensor.comp (sections a)).obj F) :=
  inferInstanceAs (Quiver.IsThin (Cat.of (Sections A (F.1.as.sum F.2.as))))

/-- The comparison of the preorders of two families with that of their juxtaposition. -/
noncomputable def sectionsChi :
    Bicategory.Equivalence
      (((sections a).prod (sections a)).comp CatCartesian.monoidalBicategory.{0, 0}.tensor)
      ((symMonBicat (FinsetFamily P)).monoidal.tensor.comp (sections a)) :=
  Bicategory.Equivalence.mkOfAdjointifyCounit
    (f := { app := fun F => (joinFunctor F.1.as F.2.as).toCatHom
            naturality := fun f => isoOfObj fun s => (extend_join a f.1.as f.2.as s).symm
            naturality_naturality := by intros; exact thin_ext _ _
            naturality_id := by intros; exact thin_ext _ _
            naturality_comp := by intros; exact thin_ext _ _ })
    (g := { app := fun F => (splitFunctor F.1.as F.2.as).toCatHom
            naturality := fun f => isoOfObj fun s => split_extend a f.1.as f.2.as s
            naturality_naturality := by intros; exact thin_ext _ _
            naturality_id := by intros; exact thin_ext _ _
            naturality_comp := by intros; exact thin_ext _ _ })
    (Pseudofunctor.StrongTrans.isoMk (fun _ => isoOfObj fun s => (split_join s).symm)
      (by intros; exact thin_ext _ _))
    (Pseudofunctor.StrongTrans.isoMk
      (fun F => @isoOfObj _ _ (isThin_tensor a F) _ _ fun s => join_split s)
      (by intro F _ _; exact @thin_ext _ _ (isThin_tensor a _) _ _ _ _))

theorem isThin_sections (F : LocallyDiscrete (FinsetFamily P)) :
    Quiver.IsThin ((sections a).obj F) :=
  inferInstanceAs (Quiver.IsThin (Cat.of (Sections A F.as)))

variable (A) in
/-- The empty family of elements. -/
def emptySection : Sections A (empty P) := fun k => k.elim

/-- The comparison of the terminal category with the preorder of the empty family. -/
noncomputable def sectionsIota : Bicategory.Equivalence Cat.chosenTerminal.{0, 0}
    ((sections a).obj ⟨empty P⟩) :=
  Bicategory.Equivalence.mkOfAdjointifyCounit
    (f := ((Functor.const Cat.chosenTerminal.{0, 0}).obj (emptySection A)).toCatHom)
    (g := ((Functor.const (Sections A (empty P))).obj unitPoint).toCatHom)
    (isoOfObj fun _ => rfl)
    (@isoOfObj _ _ (isThin_sections a _) _ _ fun _ => funext fun k => k.elim)

omit [∀ x, Preorder (A x)] in
theorem extend_associator {F G K : FinsetFamily P}
    (s : (Sections A F × Sections A G) × Sections A K) :
    extend a (MonoidalCategory.associator F G K).hom (join (join s.1, s.2)) =
      join (s.1.1, join (s.1.2, s.2)) := by
  funext l ⟨x, h⟩
  obtain k | k | k := l
  · exact extend_apply a (MonoidalCategory.associator F G K).hom _ (Sum.inl (Sum.inl k)) x h h
  · exact extend_apply a (MonoidalCategory.associator F G K).hom _ (Sum.inl (Sum.inr k)) x h h
  · exact extend_apply a (MonoidalCategory.associator F G K).hom _ (Sum.inr k) x h h

omit [∀ x, Preorder (A x)] in
theorem extend_leftUnitor {F : FinsetFamily P} (s : Sections A F) :
    extend a (MonoidalCategory.leftUnitor F).hom (join (emptySection A, s)) = s := by
  funext k ⟨x, h⟩
  exact extend_apply a (MonoidalCategory.leftUnitor F).hom _ (Sum.inr k) x h h

omit [∀ x, Preorder (A x)] in
theorem extend_rightUnitor {F : FinsetFamily P} (s : Sections A F) :
    extend a (MonoidalCategory.rightUnitor F).hom (join (s, emptySection A)) = s := by
  funext k ⟨x, h⟩
  exact extend_apply a (MonoidalCategory.rightUnitor F).hom _ (Sum.inl k) x h h

omit [∀ x, Preorder (A x)] in
theorem extend_braiding {F G : FinsetFamily P} (s : Sections A F × Sections A G) :
    extend a (BraidedCategory.braiding F G).hom (join s) = join (s.2, s.1) := by
  funext l ⟨x, h⟩
  obtain k | k := l
  · exact extend_apply a (BraidedCategory.braiding F G).hom _ (Sum.inr k) x h h
  · exact extend_apply a (BraidedCategory.braiding F G).hom _ (Sum.inl k) x h h

/-- The preorders `∏_k ∏_{x ∈ F_k} A_x` as a symmetric monoidal homomorphism. -/
noncomputable def sectionsHomomorphism : SymmetricMonoidalHomomorphism
    (symMonBicat (FinsetFamily P)) CatCartesian.symMonBicat.{0, 0} where
  toPseudofunctor := sections a
  χ := sectionsChi a
  ι := sectionsIota a
  ω F G K := @isoOfObj _ _ (isThin_sections a _) _ _ (extend_associator a)
  ω_naturality := by intro _ _ _ _ _ _ _ _ _; exact @thin_ext _ _ (isThin_sections a _) _ _ _ _
  γ F := @isoOfObj _ _ (isThin_sections a _) _ _ fun s => (extend_leftUnitor a s.2).symm
  γ_naturality := by intro _ _ _; exact @thin_ext _ _ (isThin_sections a _) _ _ _ _
  δ F := @isoOfObj _ _ (isThin_sections a _) _ _ fun s => extend_rightUnitor a s.1
  δ_naturality := by intro _ _ _; exact @thin_ext _ _ (isThin_sections a _) _ _ _ _
  hta1 := by intros _ _ _ _; exact @thin_ext _ _ (isThin_sections a _) _ _ _ _
  hta2 := by intros _ _; exact @thin_ext _ _ (isThin_sections a _) _ _ _ _
  u F G := @isoOfObj _ _ (isThin_sections a _) _ _ fun s => (extend_braiding a s).symm
  u_naturality := by intro _ _ _ _ _ _; exact @thin_ext _ _ (isThin_sections a _) _ _ _ _
  bha1 := by intros _ _ _; exact @thin_ext _ _ (isThin_sections a _) _ _ _ _
  bha2 := by intros _ _ _; exact @thin_ext _ _ (isThin_sections a _) _ _ _ _
  sha1 := by intros _ _; exact @thin_ext _ _ (isThin_sections a _) _ _ _ _

/-- The restriction of a family of elements along a disjoint inclusion. -/
def restrict {F G : FinsetFamily P} (f : F ⟶ G) (s : Sections A G) : Sections A F :=
  fun k x => s (f.toFun k) ⟨x, f.subset k x.2⟩

theorem restrict_mono {F G : FinsetFamily P} (f : F ⟶ G) :
    Monotone (restrict f : Sections A G → Sections A F) := fun _ _ h _ _ => h _ _

omit [∀ x, Preorder (A x)] in
theorem restrict_extend {F G : FinsetFamily P} (f : F ⟶ G) (s : Sections A F) :
    restrict f (extend a f s) = s := by
  funext k ⟨x, h⟩
  exact extend_apply a f s k x h _

omit [∀ x, Preorder (A x)] in
theorem extend_restrict {F G : FinsetFamily P} (f : F ⟶ G) (hf : exact P f) (s : Sections A G) :
    extend a f (restrict f s) = s := by
  funext l ⟨x, h⟩
  obtain ⟨k, rfl, hk⟩ := hf l x h
  exact extend_apply a f _ k x hk h

end Preorders

variable {P : Type} {A : P → Type} [∀ x, Preorder (A x)] (a : ∀ x, A x)

/-- The unital factorization algebra `Z_I = ∏_{x ∈ I} A_x` of the preorders `A_x` with the chosen
elements `a_x`. -/
noncomputable def preorderAlgebra :
    UnitalFactorizationAlgebra CatCartesian.symMonBicat.{0, 0} P where
  toHomomorphism := sectionsHomomorphism a
  isEquivalence_map f hf := ⟨(restrict_mono f).functor.toCatHom,
    ⟨@isoOfObj _ _ (isThin_sections a _) _ _ fun s => (restrict_extend a f s).symm⟩,
    ⟨@isoOfObj _ _ (isThin_sections a _) _ _ fun s => extend_restrict a f hf s⟩⟩

/-- The objects of the example at a finite set `I` are the families `(s_x)_{x ∈ I}`. -/
theorem preorderAlgebra_obj (I : Finset P) :
    (preorderAlgebra a).values.obj ⟨.single I⟩ = Cat.of (Sections A (.single I)) := rfl

/-- The insertion of units for `I ⊆ J` keeps the members at the points of `I`. -/
theorem preorderAlgebra_map {I J : Finset P} (f : single I ⟶ single J)
    (s : Sections A (.single I)) {x : P} (hx : x ∈ I) (hJ : x ∈ J) :
    ((preorderAlgebra a).values.map f.toLoc).toFunctor.obj s () ⟨x, hJ⟩ = s () ⟨x, hx⟩ :=
  extend_apply a f s () x hx hJ

/-- The insertion of units for `I ⊆ J` puts `a_x` at the points of `J` outside of `I`. -/
theorem preorderAlgebra_map_new {I J : Finset P} (f : single I ⟶ single J)
    (s : Sections A (.single I)) {x : P} (hx : x ∉ I) (hJ : x ∈ J) :
    ((preorderAlgebra a).values.map f.toLoc).toFunctor.obj s () ⟨x, hJ⟩ = a x :=
  extend_new a f s () x hJ fun _ _ => hx

/-- Inserting the unit at a new point `x` is no equivalence if `A_x` has elements not below
`a_x`. -/
theorem not_isEquivalence_preorderAlgebra_map {x : P} (f : single ∅ ⟶ single {x}) {t : A x}
    (ht : ¬ t ≤ a x) : ¬ IsEquivalence ((preorderAlgebra a).values.map f.toLoc) := by
  classical
  rintro ⟨g, -, ⟨e⟩⟩
  let s : Sections A (.single {x}) := fun _ y => (Finset.mem_singleton.1 y.2).symm ▸ t
  have h : s ≤ extend a f (g.toFunctor.obj s) := leOfHom (e.inv.toNatTrans.app s)
  refine ht ((h () ⟨x, Finset.mem_singleton_self x⟩).trans_eq ?_)
  exact extend_new a f _ () x (Finset.mem_singleton_self x) fun _ _ => Finset.notMem_empty x

/-- The lattices at all primes: `Z_I` consists of the families of `ℤ_p`-submodules of `ℚ_p`, for
`p ∈ I`, and `ℤ_p` is put at the new primes. -/
noncomputable def latticeAlgebra :
    UnitalFactorizationAlgebra CatCartesian.symMonBicat.{0, 0} Nat.Primes :=
  haveI (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩
  preorderAlgebra (A := fun p => Submodule ℤ_[p] ℚ_[p]) fun _ => 1

/-- The insertion of the lattice `ℤ_p` at a prime `p` is no equivalence. -/
theorem not_isEquivalence_latticeAlgebra_map {p : Nat.Primes}
    (f : FinsetFamily.single ∅ ⟶ FinsetFamily.single {p}) :
    ¬ IsEquivalence (latticeAlgebra.values.map f.toLoc) := by
  have (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩
  refine not_isEquivalence_preorderAlgebra_map _ f (t := (⊤ : Submodule ℤ_[p] ℚ_[p])) fun h => ?_
  obtain ⟨y, hy⟩ := Submodule.mem_one.1 (h (Submodule.mem_top (x := (p : ℚ_[p])⁻¹)))
  have h₁ := y.norm_le_one
  have h₂ : ‖(p : ℚ_[p])⁻¹‖ ≤ 1 := hy ▸ h₁
  rw [norm_inv, Padic.norm_p, inv_inv] at h₂
  exact absurd p.2.one_lt (not_lt.2 (by exact_mod_cast h₂))

end ComplementaryLemmas.FactorizationTests
