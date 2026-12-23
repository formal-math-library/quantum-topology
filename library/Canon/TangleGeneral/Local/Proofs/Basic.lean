import Canon.HigherCat.NUple
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Yoneda
import Canon.Other.Proofs.HigherCategory.SegalSpace.NFold
import Canon.Other.Proofs.Lemmas.HigherCategory.Discrete.Space

/-!
# Local maps of diagrams of spaces in several directions

A map of `N`-uple simplicial spaces is local when every injectively fibrant `N`-uple Segal space
sees it as an equivalence.  No completeness, essential constancy or connectivity is asked of the
targets.  The file also fixes the subdiagrams of a diagram, its degrees as discrete diagrams, and
the external product of simplicial sets.

## Main definitions

* `TangleGeneral.Local.IsTarget`, `IsLocal`: the targets and the local maps.
* `TangleGeneral.Local.Sub`: subdiagrams, with their inclusions.
* `TangleGeneral.Local.degree`: one simplicial degree of a diagram.
* `TangleGeneral.Local.gridProduct`, `gridSides`: the external product of simplicial sets
  and the union of its sides along subcomplexes.
-/

open CategoryTheory Simplicial Opposite

noncomputable section

namespace TangleGeneral.Local

/-- Diagrams of spaces in `N` simplicial directions. -/
abbrev Diagram (N : ℕ) : Type 1 := (Fin N → SimplexCategory)ᵒᵖ ⥤ SSet.{0}

variable {N : ℕ}

/-- A target: an injectively fibrant diagram which is a Segal space in each direction. -/
structure IsTarget (Z : Diagram N) : Prop where
  /-- The diagram is injectively fibrant. -/
  fibrant : Canon.IsInjectivelyFibrant Z
  /-- The Segal condition holds in each direction. -/
  segal : Canon.MultiSimplicialSpace.IsNUpleSegalSpace Z

/-- A map is local when restriction along it is a weak equivalence of the spaces of maps into
every target. -/
def IsLocal {X Y : Diagram N} (α : X ⟶ Y) : Prop :=
  ∀ Z : Diagram N, IsTarget Z → Canon.IsWeakEquivalence (Canon.mapSpace.precomp α Z)

/-- A subdiagram of a diagram of spaces. -/
structure Sub (F : Diagram N) where
  /-- The simplices of the subdiagram at each index. -/
  set : ∀ K, (F.obj K).Subcomplex
  /-- The maps of the diagram keep the simplices. -/
  map_mem : ∀ {K K' : (Fin N → SimplexCategory)ᵒᵖ} (a : K ⟶ K') {l : SimplexCategoryᵒᵖ}
    (z : (F.obj K).obj l), z ∈ (set K).obj l → (F.map a).app l z ∈ (set K').obj l

namespace Sub

variable {F : Diagram N}

/-- Membership of a simplex in a subdiagram. -/
def Mem (S : Sub F) {K : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (z : (F.obj K).obj l) : Prop :=
  z ∈ (S.set K).obj l

/-- The subdiagram of the simplices with a property kept by all maps. -/
def ofMem (p : ∀ {K : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}, (F.obj K).obj l → Prop)
    (hl : ∀ {K : (Fin N → SimplexCategory)ᵒᵖ} {l l' : SimplexCategoryᵒᵖ} (f : l ⟶ l')
      (z : (F.obj K).obj l), p z → p ((F.obj K).map f z))
    (hK : ∀ {K K' : (Fin N → SimplexCategory)ᵒᵖ} (a : K ⟶ K') {l : SimplexCategoryᵒᵖ}
      (z : (F.obj K).obj l), p z → p ((F.map a).app l z)) : Sub F where
  set _ :=
    { obj := fun _ ↦ {z | p z}
      map := fun f z hz ↦ hl f z hz }
  map_mem := fun {_ _} a {_} z hz ↦ hK a z hz

instance : LE (Sub F) where
  le S T := ∀ ⦃K : (Fin N → SimplexCategory)ᵒᵖ⦄ ⦃l : SimplexCategoryᵒᵖ⦄ (z : (F.obj K).obj l),
    S.Mem z → T.Mem z

/-- The diagram of a subdiagram. -/
def toDiagram (S : Sub F) : Diagram N where
  obj K := (S.set K : SSet.{0})
  map a :=
    { app := fun l ↦ ↾fun z ↦ ⟨(F.map a).app l z.1, S.map_mem a z.1 z.2⟩
      naturality := fun _ _ f ↦ ConcreteCategory.hom_ext _ _ fun z ↦
        Subtype.ext (NatTrans.naturality_apply (F.map a) f z.1) }
  map_id K := by
    ext l z
    exact Subtype.ext (ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_id K) l) z.1)
  map_comp a b := by
    ext l z
    exact Subtype.ext (ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp a b) l) z.1)

/-- The inclusion of a subdiagram. -/
def ι (S : Sub F) : S.toDiagram ⟶ F where
  app K := (S.set K).ι
  naturality _ _ _ := rfl

instance (S : Sub F) : Mono S.ι :=
  have : ∀ K, Mono (S.ι.app K) := fun K ↦ inferInstanceAs (Mono (S.set K).ι)
  NatTrans.mono_of_mono_app _

/-- The inclusion of a smaller subdiagram in a larger one. -/
def homOfLE {S T : Sub F} (h : S ≤ T) : S.toDiagram ⟶ T.toDiagram where
  app _ :=
    { app := fun _ ↦ ↾fun z ↦ ⟨z.1, h z.1 z.2⟩
      naturality := fun _ _ _ ↦ rfl }
  naturality _ _ _ := rfl

/-- The inclusion of a smaller subdiagram followed by that of the larger one. -/
theorem homOfLE_ι {S T : Sub F} (h : S ≤ T) : homOfLE h ≫ T.ι = S.ι :=
  rfl

instance {S T : Sub F} (h : S ≤ T) : Mono (homOfLE h) :=
  mono_of_mono_fac (homOfLE_ι h)

end Sub

/-- One simplicial degree of a diagram, as a diagram of discrete spaces. -/
abbrev degree (F : Diagram N) (a : SimplexCategoryᵒᵖ) : Diagram N :=
  F ⋙ (evaluation _ _).obj a ⋙ Functor.const SimplexCategoryᵒᵖ

/-- One simplicial degree of a map. -/
abbrev degreeMap {F G : Diagram N} (α : F ⟶ G) (a : SimplexCategoryᵒᵖ) :
    degree F a ⟶ degree G a :=
  Functor.whiskerRight α ((evaluation _ _).obj a ⋙ Functor.const SimplexCategoryᵒᵖ)

/-- The external product of simplicial sets, as a diagram of discrete spaces. -/
def gridProduct (S : Fin N → SSet.{0}) : Diagram N where
  obj K := Canon.discreteSSet (∀ i, (S i).obj (op (K.unop i)))
  map a := (Functor.const SimplexCategoryᵒᵖ).map (↾fun z i ↦ (S i).map (a.unop i).op (z i))
  map_id K := by
    ext l z
    exact funext fun i ↦ ConcreteCategory.congr_hom ((S i).map_id (op (K.unop i))) (z i)
  map_comp a b := by
    ext l z
    exact funext fun i ↦
      ConcreteCategory.congr_hom ((S i).map_comp (a.unop i).op (b.unop i).op) (z i)

/-- The union of the sides of an external product: the tuples with an entry in the given
subcomplex of its factor. -/
def gridSides {S : Fin N → SSet.{0}} (A : ∀ i, (S i).Subcomplex) : Sub (gridProduct S) :=
  Sub.ofMem (fun {K _} z ↦ ∃ i, z i ∈ (A i).obj (op (K.unop i))) (fun _ _ h ↦ h)
    fun a _ _ ⟨i, hi⟩ ↦ ⟨i, (A i).map (a.unop i).op hi⟩

end TangleGeneral.Local
