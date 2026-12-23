/-
Finite families of singular manifolds under disjoint union.
-/
import Canon.Topology.Stratified.Conical.BasicsNerve
import Canon.InfinityCat.CoherentNerve
import Canon.InfinityCat.FinPointed

/-!
# Finite families of singular manifolds

The category of operators of singular manifolds with disjoint union: an object is a finite
family of singular manifolds, and a simplex of morphisms is a map of pointed index sets with a
simplex of embeddings for each member not sent to the base point, those with a common target
having disjoint images at every parameter.

## Main definitions

* `Topology.SnglrFam`, `Topology.snglrTensorNerve`, `Topology.snglrTensorNerve.proj`: the
  simplicial category of families, its coherent nerve and the map to pointed finite sets.
* `Topology.SnglrFamPt`: families with a chosen member, with the functors forgetting the choice
  and giving the chosen member.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial Set

noncomputable section

namespace Topology

/-- The composite of two vertices of simplicial sets of morphisms, as maps from the point. -/
theorem unitHomEquiv_symm_comp {C : Type*} [EnrichedCategory SSet.{0} C] (X Y Z : C)
    (f : (X ⟶[SSet.{0}] Y) _⦋0⦌) (g : (Y ⟶[SSet.{0}] Z) _⦋0⦌) :
    (SSet.unitHomEquiv _).symm ((eComp SSet X Y Z).app (op ⦋0⦌) (f, g)) =
      (λ_ _).inv ≫ ((SSet.unitHomEquiv _).symm f ⊗ₘ (SSet.unitHomEquiv _).symm g) ≫
        eComp SSet X Y Z :=
  (SSet.unitHomEquiv _).symm_apply_eq.2
    (congrArg₂ (fun a b => (eComp SSet X Y Z).app (op ⦋0⦌) (a, b))
      ((SSet.unitHomEquiv _).apply_symm_apply f).symm
      ((SSet.unitHomEquiv _).apply_symm_apply g).symm)

/-- A finite family of singular manifolds: a number and that many members. -/
def SnglrFam : Type 1 :=
  Σ n : ℕ, Fin n → SnglrInfty

namespace SnglrFam

/-- The number of members. -/
abbrev card (X : SnglrFam) : ℕ :=
  X.1

/-- The members. -/
abbrev mem (X : SnglrFam) (i : Fin X.card) : SnglrInfty :=
  X.2 i

/-- Embeddings of members have disjoint images at every parameter if they have the same target. -/
def IsDisjointlyEmbedded {X Y : SnglrFam} {n : SimplexCategoryᵒᵖ}
    (p : Σ index : Fin X.card → Option (Fin Y.card),
      ∀ i j, index i = some j → (embeddingSpace (X.mem i).space (Y.mem j).space).obj n) : Prop :=
  ∀ i i' j (h : p.1 i = some j) (h' : p.1 i' = some j), i ≠ i' → ∀ t,
    Disjoint (range fun x => (p.2 i j h).1 (t, x)) (range fun x => (p.2 i' j h').1 (t, x))

/-- An `n`-simplex of morphisms of families: a map of pointed index sets and, for every member
sent to a member, an `n`-simplex of embeddings, with disjoint images at every parameter for
members with the same target. -/
def HomSimplex (X Y : SnglrFam) (n : SimplexCategoryᵒᵖ) : Type :=
  {p : Σ index : Fin X.card → Option (Fin Y.card),
      ∀ i j, index i = some j → (embeddingSpace (X.mem i).space (Y.mem j).space).obj n //
    IsDisjointlyEmbedded p}

/-- The map of pointed index sets. -/
abbrev HomSimplex.index {X Y : SnglrFam} {n : SimplexCategoryᵒᵖ} (f : HomSimplex X Y n) :
    Fin X.card → Option (Fin Y.card) :=
  f.1.1

/-- The embeddings of the members. -/
abbrev HomSimplex.map {X Y : SnglrFam} {n : SimplexCategoryᵒᵖ} (f : HomSimplex X Y n)
    (i : Fin X.card) (j : Fin Y.card) (h : f.index i = some j) :
    (embeddingSpace (X.mem i).space (Y.mem j).space).obj n :=
  f.1.2 i j h

theorem HomSimplex.disjoint {X Y : SnglrFam} {n : SimplexCategoryᵒᵖ} (f : HomSimplex X Y n)
    (i i' : Fin X.card) (j : Fin Y.card) (h : f.index i = some j) (h' : f.index i' = some j)
    (hne : i ≠ i') (t) :
    Disjoint (range fun x => (f.map i j h).1 (t, x)) (range fun x => (f.map i' j h').1 (t, x)) :=
  f.2 i i' j h h' hne t

variable {X Y Z : SnglrFam} {n : SimplexCategoryᵒᵖ}

theorem HomSimplex.ext' {f g : HomSimplex X Y n} (h : f.index = g.index)
    (h' : ∀ i j (e : f.index i = some j) (e' : g.index i = some j), f.map i j e = g.map i j e') :
    f = g := by
  obtain ⟨⟨a, φ⟩, hf⟩ := f
  obtain ⟨⟨b, ψ⟩, hg⟩ := g
  obtain rfl : a = b := h
  obtain rfl : φ = ψ := funext fun i => funext fun j => funext fun e => h' i j e e
  rfl

theorem HomSimplex.map_id (f : HomSimplex X Y n) (h) :
    (⟨⟨f.index, fun i j e => (embeddingSpace _ _).map (𝟙 n) (f.map i j e)⟩, h⟩ :
      HomSimplex X Y n) = f :=
  ext' rfl fun i j e _ => ConcreteCategory.congr_hom ((embeddingSpace _ _).map_id n) (f.map i j e)

theorem HomSimplex.map_comp {m k : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (η : m ⟶ k)
    (f : HomSimplex X Y n) (h h') :
    (⟨⟨f.index, fun i j e => (embeddingSpace _ _).map (θ ≫ η) (f.map i j e)⟩, h⟩ :
      HomSimplex X Y k) =
    ⟨⟨f.index, fun i j e => (embeddingSpace _ _).map η ((embeddingSpace _ _).map θ (f.map i j e))⟩,
      h'⟩ :=
  ext' rfl fun i j e _ =>
    ConcreteCategory.congr_hom ((embeddingSpace _ _).map_comp θ η) (f.map i j e)

/-- The simplicial set of morphisms of families. -/
def homSpace (X Y : SnglrFam) : SSet.{0} where
  obj := HomSimplex X Y
  map θ := TypeCat.ofHom fun f =>
    ⟨⟨f.index, fun i j h => (embeddingSpace _ _).map θ (f.map i j h)⟩,
      fun i i' j h h' hne t => f.disjoint i i' j h h' hne (simplexMap θ.unop.toOrderHom t)⟩
  map_id _ := by ext f; exact f.map_id _
  map_comp θ η := by ext f; exact f.map_comp θ η _ _

/-- The identity on every member. -/
def idMap (X : SnglrFam) (n : SimplexCategoryᵒᵖ) (i j : Fin X.card) (h : some i = some j) :
    (embeddingSpace (X.mem i).space (X.mem j).space).obj n :=
  Option.some_injective _ h ▸ (embeddingSpace.id (X.mem i).space).app n PUnit.unit

/-- The identity of a family. -/
def idSimplex (X : SnglrFam) (n : SimplexCategoryᵒᵖ) : HomSimplex X X n :=
  ⟨⟨some, idMap X n⟩, fun _ _ _ h h' hne =>
    absurd (Option.some_injective _ (h.trans h'.symm)) hne⟩

theorem exists_of_bind_eq {f : HomSimplex X Y n} {g : HomSimplex Y Z n} {i : Fin X.card}
    {l : Fin Z.card} (h : (f.index i).bind g.index = some l) :
    ∃ j, f.index i = some j ∧ g.index j = some l :=
  Option.bind_eq_some_iff.1 h

/-- The embedding of a member by a composite. -/
def compMap (f : HomSimplex X Y n) (g : HomSimplex Y Z n) (i : Fin X.card) (l : Fin Z.card)
    (h : (f.index i).bind g.index = some l) :
    (embeddingSpace (X.mem i).space (Z.mem l).space).obj n :=
  match e : f.index i with
  | none => absurd h (by simp [e])
  | some j => (embeddingSpace.comp _ _ _).app n
      (f.map i j e, g.map j l (by simpa [e] using h))

theorem compMap_eq (f : HomSimplex X Y n) (g : HomSimplex Y Z n) {i : Fin X.card}
    {j : Fin Y.card} {l : Fin Z.card} (h : (f.index i).bind g.index = some l)
    (e : f.index i = some j) (e' : g.index j = some l) :
    compMap f g i l h = (embeddingSpace.comp _ _ _).app n (f.map i j e, g.map j l e') := by
  unfold compMap
  split
  · next e'' => exact absurd (e''.symm.trans e) (by simp)
  · next j' e'' =>
    obtain rfl := Option.some_injective _ (e''.symm.trans e)
    rfl

theorem compMap_disjoint (f : HomSimplex X Y n) (g : HomSimplex Y Z n) :
    IsDisjointlyEmbedded ⟨fun i => (f.index i).bind g.index, compMap f g⟩ := by
  intro i i' l h h' hne t
  obtain ⟨j, hj, hl⟩ := exists_of_bind_eq h
  obtain ⟨j', hj', hl'⟩ := exists_of_bind_eq h'
  change Disjoint (range fun x => (compMap f g i l h).1 (t, x))
    (range fun x => (compMap f g i' l h').1 (t, x))
  rw [compMap_eq f g h hj hl, compMap_eq f g h' hj' hl']
  change Disjoint (range fun x => (g.map j l hl).1 (t, (f.map i j hj).1 (t, x)))
    (range fun x => (g.map j' l hl').1 (t, (f.map i' j' hj').1 (t, x)))
  by_cases hjj : j = j'
  · subst hjj
    rw [range_comp' (fun y => (g.map j l hl).1 (t, y)) (fun x => (f.map i j hj).1 (t, x)),
      range_comp' (fun y => (g.map j l hl).1 (t, y)) (fun x => (f.map i' j hj').1 (t, x))]
    refine (disjoint_image_iff fun a b hab => ?_).2 (f.disjoint i i' j hj hj' hne t)
    exact congrArg Prod.snd ((g.map j l hl).2.1.injective (a₁ := (t, a)) (a₂ := (t, b))
      (Prod.ext rfl hab))
  · exact (g.disjoint j j' l hl hl' hjj t).mono
      (range_comp_subset_range (fun x => (f.map i j hj).1 (t, x))
        (fun y => (g.map j l hl).1 (t, y)))
      (range_comp_subset_range (fun x => (f.map i' j' hj').1 (t, x))
        (fun y => (g.map j' l hl').1 (t, y)))

/-- The composite of morphisms of families. -/
def compSimplex (f : HomSimplex X Y n) (g : HomSimplex Y Z n) : HomSimplex X Z n :=
  ⟨⟨fun i => (f.index i).bind g.index, compMap f g⟩, compMap_disjoint f g⟩

theorem id_compSimplex (f : HomSimplex X Y n) : compSimplex (idSimplex X n) f = f :=
  HomSimplex.ext' rfl fun i j e e' => by
    change compMap (idSimplex X n) f i j e = _
    rw [compMap_eq (idSimplex X n) f (i := i) (j := i) (l := j) e rfl e']
    rfl

theorem compSimplex_id (f : HomSimplex X Y n) : compSimplex f (idSimplex Y n) = f :=
  HomSimplex.ext' (funext fun i => Option.bind_fun_some _) fun i j e e' => by
    change compMap f (idSimplex Y n) i j e = _
    rw [compMap_eq f _ e e' rfl]
    rfl

theorem compSimplex_assoc {W : SnglrFam} (f : HomSimplex W X n) (g : HomSimplex X Y n)
    (h : HomSimplex Y Z n) :
    compSimplex (compSimplex f g) h = compSimplex f (compSimplex g h) :=
  HomSimplex.ext' (funext fun i => Option.bind_assoc _ _ _) fun i l e e' => by
    obtain ⟨j, hj, hl⟩ := exists_of_bind_eq (f := f) (g := compSimplex g h) e'
    obtain ⟨k, hk, hkl⟩ := exists_of_bind_eq (f := g) (g := h) hl
    have hik : (f.index i).bind g.index = some k := by rw [hj]; exact hk
    change compMap (compSimplex f g) h i l e = compMap f (compSimplex g h) i l e'
    rw [compMap_eq (compSimplex f g) h e hik hkl, compMap_eq f (compSimplex g h) e' hj hl]
    change (embeddingSpace.comp _ _ _).app n (compMap f g i k hik, _) =
      (embeddingSpace.comp _ _ _).app n (_, compMap g h j l hl)
    rw [compMap_eq f g hik hj hk, compMap_eq g h hl hk hkl]
    rfl

/-- Naturality of the identity in the simplex. -/
theorem map_idSimplex {m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (X : SnglrFam) :
    idSimplex X m = (homSpace X X).map θ (idSimplex X n) :=
  HomSimplex.ext' rfl fun i j e _ => by
    obtain rfl := Option.some_injective _ e
    rfl

/-- Naturality of the composite in the simplex. -/
theorem map_compSimplex {m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (f : HomSimplex X Y n)
    (g : HomSimplex Y Z n) :
    compSimplex ((homSpace X Y).map θ f) ((homSpace Y Z).map θ g) =
      (homSpace X Z).map θ (compSimplex f g) :=
  HomSimplex.ext' rfl fun i l e e' => by
    obtain ⟨j, hj, hl⟩ := exists_of_bind_eq (f := f) (g := g) e'
    change compMap ((homSpace X Y).map θ f) ((homSpace Y Z).map θ g) i l e =
      (embeddingSpace _ _).map θ (compMap f g i l e')
    rw [compMap_eq _ _ e hj hl, compMap_eq f g e' hj hl]
    rfl

instance : EnrichedCategory SSet.{0} SnglrFam where
  Hom := homSpace
  id X :=
    { app := fun n => TypeCat.ofHom fun _ => idSimplex X n
      naturality := fun _ _ θ => by ext; exact map_idSimplex θ X }
  comp X Y Z :=
    { app := fun n => TypeCat.ofHom fun f => compSimplex f.1 f.2
      naturality := fun _ _ θ => by ext f; exact map_compSimplex θ f.1 f.2 }
  id_comp X Y := by ext n f; exact id_compSimplex f
  comp_id X Y := by ext n f; exact compSimplex_id f
  assoc W X Y Z := by ext n f; exact compSimplex_assoc f.1 f.2.1 f.2.2

instance : Category SnglrFam where
  Hom X Y := (homSpace X Y) _⦋0⦌
  id X := idSimplex X _
  comp f g := compSimplex f g
  id_comp := id_compSimplex
  comp_id := compSimplex_id
  assoc := compSimplex_assoc

instance : SimplicialCategory SnglrFam where
  toEnrichedCategory := inferInstance
  homEquiv := (SSet.unitHomEquiv _).symm
  homEquiv_id _ := (SSet.unitHomEquiv _).symm_apply_eq.2 rfl
  homEquiv_comp {X Y Z} := unitHomEquiv_symm_comp X Y Z

/-- The functor to pointed finite sets: the index sets and maps. -/
def indexFunctor : SnglrFam ⥤ InfinityCat.FinPtd.{1} where
  obj X := InfinityCat.FinPtd.of X.card
  map f := f.index

theorem isConstantOnEdges_indexFunctor : CoherentNerve.IsConstantOnEdges indexFunctor :=
  fun _ _ _ => rfl

/-- The family with one member. -/
def single (M : SnglrInfty) : SnglrFam :=
  ⟨1, fun _ => M⟩

end SnglrFam

/-- Singular manifolds under disjoint union, as a category of operators: the coherent nerve of
the simplicial category of finite families, a simplex of whose morphisms is a map of pointed index
sets and families of embeddings with disjoint images over each target, which is the same as a
family of open embeddings of the disjoint union of the members over that target.  Its map to
pointed finite sets is `Topology.snglrTensorNerve.proj`.

See more: ayala-francis-tanaka-stratified p.14 ; ayala-francis-tanaka-stratified p.15
See more: ayala-francis-tanaka-stratified p.9
Convention: all singular manifolds are members, as on p.15 (that basics generate all of them by collar-gluings and sequential unions, read literally for all singular manifolds (compare p.9), fails for uncountably many points); disjointly embedded members = one embedding of their disjoint union; Kan-enriched category of operators; monoidality is a property, not data. -/
def snglrTensorNerve : SSet.{1} :=
  SimplicialNerve SnglrFam

/-- The map to pointed finite sets which forgets the manifolds. It presents disjoint union.

See more: ayala-francis-tanaka-stratified p.14
Convention: as for `Topology.snglrTensorNerve`. -/
def snglrTensorNerve.proj : snglrTensorNerve ⟶ InfinityCat.NFin.{1} where
  app d := TypeCat.ofHom fun S =>
    CoherentNerve.toNerveApp SnglrFam.isConstantOnEdges_indexFunctor d.unop.len S
  naturality _ _ θ := by
    ext S
    exact CoherentNerve.toNerveApp_naturality SnglrFam.isConstantOnEdges_indexFunctor θ.unop S

/-- A finite family with a chosen member. -/
def SnglrFamPt : Type 1 :=
  Σ X : SnglrFam, Fin X.card

namespace SnglrFamPt

/-- The family. -/
abbrev fam (X : SnglrFamPt) : SnglrFam :=
  X.1

/-- The chosen member. -/
abbrev idx (X : SnglrFamPt) : Fin X.fam.card :=
  X.2

variable {X Y Z : SnglrFamPt}

/-- The morphisms that carry the chosen member to the chosen member. -/
def homSpace (X Y : SnglrFamPt) : SSet.{0} where
  obj n := {f : SnglrFam.HomSimplex X.fam Y.fam n // f.index X.idx = some Y.idx}
  map θ := TypeCat.ofHom fun f => ⟨(SnglrFam.homSpace X.fam Y.fam).map θ f.1, f.2⟩
  map_id n := by ext f : 3; exact Subtype.ext (f.1.map_id _)
  map_comp θ η := by ext f : 3; exact Subtype.ext (f.1.map_comp θ η _ _)

theorem comp_index {n : SimplexCategoryᵒᵖ} (f : (homSpace X Y).obj n) (g : (homSpace Y Z).obj n) :
    (SnglrFam.compSimplex f.1 g.1).index X.idx = some Z.idx :=
  (congrArg (fun o => o.bind g.1.index) f.2).trans g.2

instance : EnrichedCategory SSet.{0} SnglrFamPt where
  Hom := homSpace
  id X :=
    { app := fun n => TypeCat.ofHom fun _ => ⟨SnglrFam.idSimplex X.fam n, rfl⟩
      naturality := fun _ _ θ => by ext; exact Subtype.ext (SnglrFam.map_idSimplex θ X.fam) }
  comp X Y Z :=
    { app := fun n => TypeCat.ofHom fun f => ⟨SnglrFam.compSimplex f.1.1 f.2.1, comp_index f.1 f.2⟩
      naturality := fun _ _ θ => by
        ext f; exact Subtype.ext (SnglrFam.map_compSimplex θ f.1.1 f.2.1) }
  id_comp X Y := by ext n f; exact Subtype.ext (SnglrFam.id_compSimplex f.1)
  comp_id X Y := by ext n f; exact Subtype.ext (SnglrFam.compSimplex_id f.1)
  assoc W X Y Z := by
    ext n f; exact Subtype.ext (SnglrFam.compSimplex_assoc f.1.1 f.2.1.1 f.2.2.1)

instance : Category SnglrFamPt where
  Hom X Y := (homSpace X Y) _⦋0⦌
  id X := ⟨SnglrFam.idSimplex X.fam _, rfl⟩
  comp f g := ⟨SnglrFam.compSimplex f.1 g.1, comp_index f g⟩
  id_comp f := Subtype.ext (SnglrFam.id_compSimplex f.1)
  comp_id f := Subtype.ext (SnglrFam.compSimplex_id f.1)
  assoc f g h := Subtype.ext (SnglrFam.compSimplex_assoc f.1 g.1 h.1)

instance : SimplicialCategory SnglrFamPt where
  toEnrichedCategory := inferInstance
  homEquiv := (SSet.unitHomEquiv _).symm
  homEquiv_id _ := (SSet.unitHomEquiv _).symm_apply_eq.2 rfl
  homEquiv_comp {X Y Z} := unitHomEquiv_symm_comp X Y Z

/-- The functor forgetting the choice. -/
def forget : EnrichedFunctor SSet.{0} SnglrFamPt SnglrFam where
  obj X := X.fam
  map _ _ := { app := fun _ => TypeCat.ofHom fun f => f.1, naturality := fun _ _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- The functor to the chosen member. -/
def member : EnrichedFunctor SSet.{0} SnglrFamPt SnglrInfty where
  obj X := X.fam.mem X.idx
  map X Y :=
    { app := fun n => TypeCat.ofHom fun f => f.1.map X.idx Y.idx f.2
      naturality := fun _ _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ _ := by
    ext _ f : 4
    exact SnglrFam.compMap_eq f.1.1 f.2.1 (comp_index f.1 f.2) f.1.2 f.2.2

end SnglrFamPt

/-- The ∞-category of finite families with a chosen member. -/
def snglrMarkedNerve : SSet.{1} :=
  SimplicialNerve SnglrFamPt

/-- Forgetting the choice of member. -/
def snglrMarkedNerve.forget : snglrMarkedNerve ⟶ snglrTensorNerve where
  app _ := TypeCat.ofHom fun S =>
    S.comp SSet SnglrFamPt.forget
  naturality _ _ _ := rfl

/-- The chosen member. -/
def snglrMarkedNerve.member : snglrMarkedNerve ⟶ snglrNerve where
  app _ := TypeCat.ofHom fun S => S.comp SSet SnglrFamPt.member
  naturality _ _ _ := rfl

end Topology
