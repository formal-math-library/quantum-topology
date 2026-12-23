import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.CobordismCategory
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.LocalRelations
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Quotient.Linear
import Mathlib.CategoryTheory.Quotient.Preadditive

/-!
# Disoriented cobordisms modulo local relations

Formal linear combinations of disoriented cobordisms, modulo every combination got by gluing a
local relation into cobordisms, form a linear category. The category of Clark, Morrison and Walker
is the part spanned by surfaces without dots, inside that of dotted surfaces modulo the sphere,
dotted sphere, neck cutting, fringe and dot slide relations: these make sense over every ring and
imply S, T, 4Tu and the fringe relations.
-/

namespace Canon.ClarkMorrisonWalker

open CategoryTheory DisorientedSurface

variable {R : Type} [CommRing R]

/-- A local picture glued beside a diagram: the product on the diagram next to the picture, the
empty diagram dropped from the target. -/
noncomputable def insertPicture (T : DisorientedSmoothing) {M : DisorientedSmoothing}
    (P : DisorientedSurface M DisorientedSmoothing.empty) :
    DisorientedSurface (DisorientedSmoothing.disjointUnion T M) T :=
  let Y := (DisorientedSurface.refl T).sideBySide P
  { Seam := Y.Seam
    seamFintype := Y.seamFintype
    seamDecidableEq := Y.seamDecidableEq
    seamOf := Y.seamOf ∘ Sum.map id Sum.inl
    card_ends_le := (Y.relabel (.refl _) (.sumEmpty T)).card_ends_le
    card_entries_eq := (Y.relabel (.refl _) (.sumEmpty T)).card_entries_eq
    regions := Y.regions.map (.map (Sum.map id (Sum.map (Equiv.sumEmpty _ _) id)))
    countP_eq_one := (Y.relabel (.refl _) (.sumEmpty T)).countP_eq_one
    isRegion := (Y.relabel (.refl _) (.sumEmpty T)).isRegion }

/-- It is the juxtaposition with its ends relabelled. -/
theorem insertPicture_eq_relabel (T : DisorientedSmoothing) {M : DisorientedSmoothing}
    (P : DisorientedSurface M DisorientedSmoothing.empty) :
    insertPicture T P =
      ((DisorientedSurface.refl T).sideBySide P).relabel (Relabelling.refl _)
        (Relabelling.sumEmpty T) :=
  rfl

/-- A combination of local pictures glued beside a diagram. -/
noncomputable def glueRelation (T : DisorientedSmoothing) (r : DisorientedPicture R) :
    Free.of R (DisorientedSmoothing.disjointUnion T r.1) ⟶ Free.of R T :=
  r.2.mapDomain fun P => DottedDisorientedCobordism.mk (insertPicture T P)

variable (rels : Set (DisorientedPicture R))

/-- The combinations that vanish modulo local relations: the span of every gluing of a relation
beside a diagram, composed with any combinations on either side. -/
noncomputable def relationSubmodule (X Y : Free R DisorientedSmoothing) : Submodule R (X ⟶ Y) :=
  Submodule.span R {z | ∃ r ∈ rels, ∃ (T : DisorientedSmoothing)
    (f : X ⟶ Free.of R (DisorientedSmoothing.disjointUnion T r.1)) (g : Free.of R T ⟶ Y),
      z = f ≫ glueRelation T r ≫ g}

/-- More relations make more combinations vanish. -/
theorem relationSubmodule_mono {rels' : Set (DisorientedPicture R)} (h : rels ⊆ rels')
    (X Y : Free R DisorientedSmoothing) :
    relationSubmodule rels X Y ≤ relationSubmodule rels' X Y :=
  Submodule.span_mono fun _ ⟨r, hr, e⟩ => ⟨r, h hr, e⟩

variable {rels} {X Y Z : Free R DisorientedSmoothing}

/-- What is composed with a vanishing combination vanishes. -/
theorem comp_mem_relationSubmodule (f : X ⟶ Y) {z : Y ⟶ Z}
    (hz : z ∈ relationSubmodule rels Y Z) : f ≫ z ∈ relationSubmodule rels X Z := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨r, hr, T, a, b, rfl⟩ := hz
    exact Submodule.subset_span ⟨r, hr, T, f ≫ a, b, by simp⟩
  | zero => simp
  | add a b _ _ ha hb => rw [Preadditive.comp_add]; exact add_mem ha hb
  | smul c a _ ha => rw [Linear.comp_smul]; exact Submodule.smul_mem _ c ha

/-- A vanishing combination composed with any vanishes. -/
theorem mem_relationSubmodule_comp {z : X ⟶ Y} (hz : z ∈ relationSubmodule rels X Y) (g : Y ⟶ Z) :
    z ≫ g ∈ relationSubmodule rels X Z := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨r, hr, T, a, b, rfl⟩ := hz
    exact Submodule.subset_span ⟨r, hr, T, a, b ≫ g, by simp⟩
  | zero => simp
  | add a b _ _ ha hb => rw [Preadditive.add_comp]; exact add_mem ha hb
  | smul c a _ ha => rw [Linear.smul_comp]; exact Submodule.smul_mem _ c ha

variable (rels)

/-- Two combinations of cobordisms are equal modulo the local relations. -/
def relationHom : HomRel (Free R DisorientedSmoothing) := fun X Y f g =>
  f - g ∈ relationSubmodule rels X Y

instance congruence_relationHom : Congruence (relationHom rels) where
  equivalence :=
    { refl := fun f => by simp [relationHom]
      symm := fun h => by simpa [relationHom] using neg_mem h
      trans := fun h h' => by simpa [relationHom] using add_mem h h' }
  comp_left f g g' h := by
    show f ≫ g - f ≫ g' ∈ _
    rw [← Preadditive.comp_sub]; exact comp_mem_relationSubmodule f h
  comp_right g h := by
    show _ ≫ g - _ ≫ g ∈ _
    rw [← Preadditive.sub_comp]; exact mem_relationSubmodule_comp h g

/-- Closed disoriented diagrams and formal linear combinations of disoriented cobordisms, dots
allowed, modulo every gluing of the local relations `rels`. It is used for `dottedNeckRelations`,
inside which the category without dots lies, and for `dottedDisorientedRelations`. -/
abbrev DisorientedLocalCob {R : Type} [CommRing R] (rels : Set (DisorientedPicture R)) : Type 1 :=
  CategoryTheory.Quotient (relationHom rels)

namespace DisorientedLocalCob

/-- Equality modulo the relations respects sums. -/
theorem relationHom_add ⦃X Y : Free R DisorientedSmoothing⦄ (f₁ f₂ g₁ g₂ : X ⟶ Y)
    (h : relationHom rels f₁ f₂) (h' : relationHom rels g₁ g₂) :
    relationHom rels (f₁ + g₁) (f₂ + g₂) := by
  simpa [relationHom, add_sub_add_comm] using add_mem h h'

/-- Equality modulo the relations respects scalars. -/
theorem relationHom_smul (a : R) ⦃X Y : Free R DisorientedSmoothing⦄ (f₁ f₂ : X ⟶ Y)
    (h : relationHom rels f₁ f₂) : relationHom rels (a • f₁) (a • f₂) := by
  simpa [relationHom, smul_sub] using Submodule.smul_mem _ a h

noncomputable instance preadditive : Preadditive (DisorientedLocalCob rels) :=
  CategoryTheory.Quotient.preadditive _ (relationHom_add rels)

noncomputable instance linear : Linear R (DisorientedLocalCob rels) :=
  haveI := CategoryTheory.Quotient.functor_additive (relationHom rels) (relationHom_add rels)
  CategoryTheory.Quotient.linear R (relationHom rels) (relationHom_smul rels)

variable {rels}

/-- A diagram as an object of the category. -/
noncomputable def of (S : DisorientedSmoothing) : DisorientedLocalCob rels :=
  (CategoryTheory.Quotient.functor _).obj (Free.of R S)

/-- The class of a combination of disoriented cobordisms modulo the relations. -/
noncomputable def ofCombination {S T : DisorientedSmoothing}
    (z : DottedDisorientedCobordism S T →₀ R) : (of S : DisorientedLocalCob rels) ⟶ of T :=
  (CategoryTheory.Quotient.functor (relationHom rels)).map (z : Free.of R S ⟶ Free.of R T)

/-- The class of a disoriented surface modulo the relations. -/
noncomputable def ofSurface {S T : DisorientedSmoothing} (Y : DisorientedSurface S T) :
    (of S : DisorientedLocalCob rels) ⟶ of T :=
  (CategoryTheory.Quotient.functor (relationHom rels)).map
    (Finsupp.single (DottedDisorientedCobordism.mk Y) 1 : Free.of R S ⟶ Free.of R T)

/-- Classes compose as surfaces stack. -/
theorem ofSurface_comp {S T U : DisorientedSmoothing} (f : DisorientedSurface S T)
    (g : DisorientedSurface T U) :
    (ofSurface f : (of S : DisorientedLocalCob rels) ⟶ of T) ≫ ofSurface g =
      ofSurface (f.stack g) := by
  refine ((CategoryTheory.Quotient.functor (relationHom rels)).map_comp _ _).symm.trans
    (congrArg _ ?_)
  refine (Free.single_comp_single R DisorientedSmoothing (DottedDisorientedCobordism.mk f)
    (DottedDisorientedCobordism.mk g) 1 1).trans ?_
  rw [one_mul]
  rfl

variable (R) (ω : Rˣ)

/-- The functor from combinations of cobordisms modulo `dottedNeckRelations` to combinations modulo
the dotted relations, which have one more: two dots on a sheet vanish. -/
noncomputable def toDottedRelations :
    DisorientedLocalCob (dottedNeckRelations R ω) ⥤
      DisorientedLocalCob (dottedDisorientedRelations R ω) :=
  CategoryTheory.Quotient.lift _
    (CategoryTheory.Quotient.functor (relationHom (dottedDisorientedRelations R ω)))
    fun _ _ _ _ h => (CategoryTheory.Quotient.functor_map_eq_iff _ _ _).2
      (relationSubmodule_mono _ (Set.subset_insert _ _) _ _ h)

instance : (toDottedRelations R ω).Additive where
  map_add {X Y} {x y} := by
    obtain ⟨a, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective x
    obtain ⟨b, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective y
    rfl

instance : (toDottedRelations R ω).Linear R where
  map_smul {X Y} x c := by
    obtain ⟨a, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective x
    rfl

end DisorientedLocalCob

open DisorientedLocalCob

variable (R) in
/-- The combinations of surfaces without dots, modulo `dottedNeckRelations`. -/
noncomputable def undottedDisorientedHom (ω : Rˣ) (S T : DisorientedSmoothing) :
    Submodule R ((of S : DisorientedLocalCob (dottedNeckRelations R ω)) ⟶ of T) :=
  Submodule.span R {z | ∃ Y : DisorientedSurface S T, Y.IsUndotted ∧ z = ofSurface Y}

/-- The class of a surface without dots is among those combinations. -/
theorem ofSurface_mem_undottedDisorientedHom {ω : Rˣ} {S T : DisorientedSmoothing}
    (Y : DisorientedSurface S T) (hY : Y.IsUndotted) :
    DisorientedLocalCob.ofSurface Y ∈ undottedDisorientedHom R ω S T :=
  Submodule.subset_span ⟨Y, hY, rfl⟩

/-- The combinations of surfaces without dots are closed under composition. -/
theorem comp_mem_undottedDisorientedHom {ω : Rˣ} {S T U : DisorientedSmoothing}
    {x : (of S : DisorientedLocalCob (dottedNeckRelations R ω)) ⟶ of T}
    {y : (of T : DisorientedLocalCob (dottedNeckRelations R ω)) ⟶ of U}
    (hx : x ∈ undottedDisorientedHom R ω S T) (hy : y ∈ undottedDisorientedHom R ω T U) :
    x ≫ y ∈ undottedDisorientedHom R ω S U := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [Preadditive.add_comp]; exact add_mem ha hb
  | smul c a _ ha => rw [Linear.smul_comp]; exact Submodule.smul_mem _ c ha
  | mem a ha =>
    obtain ⟨f, hf, rfl⟩ := ha
    induction hy using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb => rw [Preadditive.comp_add]; exact add_mem ha hb
    | smul c a _ ha => rw [Linear.comp_smul]; exact Submodule.smul_mem _ c ha
    | mem b hb =>
      obtain ⟨g, hg, rfl⟩ := hb
      exact Submodule.subset_span ⟨f.stack g, hf.stack hg, ofSurface_comp f g⟩

/-- An object of the category of Clark, Morrison and Walker: a disoriented diagram with a formal
shift `q ^ shift` of the quantum grading, for a ring of coefficients and a parameter `ω`. The
morphisms are those of `UndottedDisorientedCob.category`; shifts only change their degrees.



-/
structure UndottedDisorientedCob (R : Type) [CommRing R] (ω : Rˣ) where
  /-- The diagram. -/
  smoothing : DisorientedSmoothing
  /-- The formal shift of the quantum grading. -/
  shift : ℤ := 0

namespace UndottedDisorientedCob

variable {ω : Rˣ}

/-- The category of Clark, Morrison and Walker: its objects are disoriented diagrams, formally
shifted in quantum grading, its morphisms formal linear combinations of disoriented cobordisms
without dots, two being equal if they are so modulo `dottedNeckRelations` with parameter `ω`,
composed by stacking. So S, T, 4Tu, the fringe relations and neck cutting hold.



-/
noncomputable instance category : Category (UndottedDisorientedCob R ω) where
  Hom X Y := undottedDisorientedHom R ω X.smoothing Y.smoothing
  id X := ⟨𝟙 _, Submodule.subset_span ⟨_, isUndotted_refl X.smoothing,
    ((CategoryTheory.Quotient.functor _).map_id (Free.of R X.smoothing)).symm⟩⟩
  comp x y := ⟨x.1 ≫ y.1, comp_mem_undottedDisorientedHom x.2 y.2⟩
  id_comp x := Subtype.ext (Category.id_comp x.1)
  comp_id x := Subtype.ext (Category.comp_id x.1)
  assoc x y z := Subtype.ext (Category.assoc x.1 y.1 z.1)

noncomputable instance (X Y : UndottedDisorientedCob R ω) : AddCommGroup (X ⟶ Y) :=
  Submodule.addCommGroup _

noncomputable instance (X Y : UndottedDisorientedCob R ω) : Module R (X ⟶ Y) :=
  Submodule.module _

noncomputable instance : Preadditive (UndottedDisorientedCob R ω) where
  add_comp _ _ _ x x' y := Subtype.ext (Preadditive.add_comp _ _ _ x.1 x'.1 y.1)
  comp_add _ _ _ x y y' := Subtype.ext (Preadditive.comp_add _ _ _ x.1 y.1 y'.1)

noncomputable instance : Linear R (UndottedDisorientedCob R ω) where
  smul_comp _ _ _ c x y := Subtype.ext (Linear.smul_comp _ _ _ c x.1 y.1)
  comp_smul _ _ _ x c y := Subtype.ext (Linear.comp_smul _ _ _ x.1 c y.1)

/-- The morphism given by a surface without dots. -/
noncomputable def ofSurface {X Y : UndottedDisorientedCob R ω}
    (f : DisorientedSurface X.smoothing Y.smoothing) (hf : f.IsUndotted) : X ⟶ Y :=
  ⟨DisorientedLocalCob.ofSurface f, ofSurface_mem_undottedDisorientedHom f hf⟩

variable (R ω) in
/-- The combinations of surfaces of Euler characteristic `n` between two diagrams. -/
noncomputable def ofEulerChar (n : ℤ) (X Y : UndottedDisorientedCob R ω) : Submodule R (X ⟶ Y) :=
  Submodule.span R {z | ∃ (f : DisorientedSurface X.smoothing Y.smoothing) (hf : f.IsUndotted),
    f.eulerChar = n ∧ z = ofSurface f hf}

end UndottedDisorientedCob

end Canon.ClarkMorrisonWalker
