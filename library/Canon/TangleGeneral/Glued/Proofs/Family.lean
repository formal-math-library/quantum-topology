import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# The fibration glued from a family over the common part of two subcomplexes

Let `L` and `R` be subcomplexes of a simplicial set `P` with common part `T`, let `π : W ⟶ T` be a
map with two maps `p`, `q : W ⟶ E`.  A triple over a map `a : A ⟶ P` is a map to `E` on the part of
`A` over `L`, one on the part over `R` and a map to `W` over `T` on the part over `T` that has
these two as its images by `p` and `q`.  The simplices of `family` are the triples over the
simplices of `P`, and the triples over `a` are the maps of `A` to `family` over `P`.  When `E` is
a Kan complex, `L` and `R` cover `P` and `(π, p)` and `(π, q)` are trivial fibrations, a triple
over a map into `L` extends along anodyne extensions, so `family` is a Kan fibration over `P`.

## Main definitions

* `TangleGeneral.Glued.Triple`: the triples over a map.
* `TangleGeneral.Glued.family`: the simplicial set over `P` of triples over simplices.

## Main results

* `TangleGeneral.Glued.fibration_proj`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  HomotopicalAlgebra
open SSet.modelCategoryQuillen

noncomputable section

namespace TangleGeneral.Glued

variable {P W E : SSet.{u}} {L R T : P.Subcomplex} (hTL : T ≤ L) (hTR : T ≤ R)
  (π : W ⟶ (T : SSet.{u})) (p q : W ⟶ E)

/-- A triple over `a : A ⟶ P`: maps to `E` on the parts over `L` and `R` and a lift to `W` on the
part over `T` with these as images. -/
structure Triple {A : SSet.{u}} (a : A ⟶ P) where
  /-- The map on the part over `L`. -/
  left : (L.preimage a : SSet.{u}) ⟶ E
  /-- The map on the part over `R`. -/
  right : (R.preimage a : SSet.{u}) ⟶ E
  /-- The lift on the part over `T`. -/
  middle : (T.preimage a : SSet.{u}) ⟶ W
  middle_π : middle ≫ π = T.fromPreimage a
  middle_p : ∀ (l : SimplexCategoryᵒᵖ) (x : A.obj l) (h : a.app l x ∈ T.obj l),
    p.app l (middle.app l ⟨x, h⟩) = left.app l ⟨x, hTL l h⟩
  middle_q : ∀ (l : SimplexCategoryᵒᵖ) (x : A.obj l) (h : a.app l x ∈ T.obj l),
    q.app l (middle.app l ⟨x, h⟩) = right.app l ⟨x, hTR l h⟩

variable {hTL hTR π p q}

/-- The map of parts over a subcomplex induced by a map over `P`. -/
def preimageMap (S : P.Subcomplex) {A B : SSet.{u}} (j : B ⟶ A) {a : A ⟶ P} {b : B ⟶ P}
    (h : j ≫ a = b) : (S.preimage b : SSet.{u}) ⟶ (S.preimage a : SSet.{u}) :=
  SSet.Subcomplex.lift ((S.preimage b).ι ≫ j) (by
    subst h
    rintro l - ⟨⟨x, hx⟩, rfl⟩
    exact hx)

namespace Triple

variable {A B C : SSet.{u}} {a : A ⟶ P} {b : B ⟶ P}

/-- Triples with the same three maps are equal. -/
theorem ext' {t t' : Triple hTL hTR π p q a} (h₁ : ∀ l x, t.left.app l x = t'.left.app l x)
    (h₂ : ∀ l x, t.right.app l x = t'.right.app l x)
    (h₃ : ∀ l x, t.middle.app l x = t'.middle.app l x) : t = t' := by
  obtain ⟨f, g, w, _, _, _⟩ := t
  obtain ⟨f', g', w', _, _, _⟩ := t'
  obtain rfl : f = f' := SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ (h₁ l)
  obtain rfl : g = g' := SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ (h₂ l)
  obtain rfl : w = w' := SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ (h₃ l)
  rfl

/-- The restriction of a triple along a map over `P`. -/
def restrict (t : Triple hTL hTR π p q a) (j : B ⟶ A) (h : j ≫ a = b) :
    Triple hTL hTR π p q b where
  left := preimageMap L j h ≫ t.left
  right := preimageMap R j h ≫ t.right
  middle := preimageMap T j h ≫ t.middle
  middle_π := by
    subst h
    rw [Category.assoc, t.middle_π]
    rfl
  middle_p l x hx := by
    subst h
    exact t.middle_p l (j.app l x) hx
  middle_q l x hx := by
    subst h
    exact t.middle_q l (j.app l x) hx

/-- Restriction is functorial. -/
theorem restrict_restrict (t : Triple hTL hTR π p q a) (j : B ⟶ A) (h : j ≫ a = b) {c : C ⟶ P}
    (k : C ⟶ B) (h' : k ≫ b = c) (i : C ⟶ A) (hi : k ≫ j = i) :
    (t.restrict j h).restrict k h' = t.restrict i (by rw [← hi, Category.assoc, h, h']) := by
  subst h h' hi
  rfl

/-- Restriction along the identity changes nothing. -/
theorem restrict_id (t : Triple hTL hTR π p q a) : t.restrict (𝟙 A) (Category.id_comp a) = t :=
  rfl

end Triple

variable (hTL hTR π p q)

/-- A triple over a simplex of `P`. -/
structure Simplex (l : SimplexCategoryᵒᵖ) where
  /-- The simplex of `P`. -/
  base : P.obj l
  /-- The triple over it. -/
  triple : Triple hTL hTR π p q (SSet.yonedaEquiv.symm base)

variable {hTL hTR π p q}

/-- Triples over simplices are equal when their bases are and the values agree. -/
theorem Simplex.ext' {l : SimplexCategoryᵒᵖ} {s s' : Simplex hTL hTR π p q l}
    (hb : s.base = s'.base)
    (h₁ : ∀ m z h h', s.triple.left.app m ⟨z, h⟩ = s'.triple.left.app m ⟨z, h'⟩)
    (h₂ : ∀ m z h h', s.triple.right.app m ⟨z, h⟩ = s'.triple.right.app m ⟨z, h'⟩)
    (h₃ : ∀ m z h h', s.triple.middle.app m ⟨z, h⟩ = s'.triple.middle.app m ⟨z, h'⟩) : s = s' := by
  obtain ⟨x, t⟩ := s
  obtain ⟨x', t'⟩ := s'
  obtain rfl : x = x' := hb
  exact congrArg _ (Triple.ext' (fun m z => h₁ m z.1 z.2 z.2) (fun m z => h₂ m z.1 z.2 z.2)
    fun m z => h₃ m z.1 z.2 z.2)

variable (hTL hTR π p q)

/-- The triples over the simplices of `P`. -/
def family : SSet.{u} where
  obj l := Simplex hTL hTR π p q l
  map {l l'} θ := ↾fun s => ⟨P.map θ s.base, s.triple.restrict (SSet.stdSimplex.map θ.unop)
    (SSet.yonedaEquiv_symm_naturality_left θ.unop s.base)⟩
  map_id l := ConcreteCategory.hom_ext _ _ fun s => by
    refine Simplex.ext' ?_ ?_ ?_ ?_
    · exact P.map_id_apply l s.base
    · exact fun m z h h' => congrArg (fun z => s.triple.left.app m z) (Subtype.ext
      (by exact ConcreteCategory.congr_hom (NatTrans.congr_app (SSet.stdSimplex.map_id l.unop)
        m) z))
    · exact fun m z h h' => congrArg (fun z => s.triple.right.app m z) (Subtype.ext
      (by exact ConcreteCategory.congr_hom (NatTrans.congr_app (SSet.stdSimplex.map_id l.unop)
        m) z))
    · exact fun m z h h' => congrArg (fun z => s.triple.middle.app m z) (Subtype.ext
      (by exact ConcreteCategory.congr_hom (NatTrans.congr_app (SSet.stdSimplex.map_id l.unop)
        m) z))
  map_comp θ θ' := ConcreteCategory.hom_ext _ _ fun s => by
    refine Simplex.ext' ?_ ?_ ?_ ?_
    · exact P.map_comp_apply θ θ' s.base
    · exact fun m z h h' => congrArg (fun z => s.triple.left.app m z) (Subtype.ext
      (by exact ConcreteCategory.congr_hom (NatTrans.congr_app
        (SSet.stdSimplex.map_comp θ'.unop θ.unop) m) z))
    · exact fun m z h h' => congrArg (fun z => s.triple.right.app m z) (Subtype.ext
      (by exact ConcreteCategory.congr_hom (NatTrans.congr_app
        (SSet.stdSimplex.map_comp θ'.unop θ.unop) m) z))
    · exact fun m z h h' => congrArg (fun z => s.triple.middle.app m z) (Subtype.ext
      (by exact ConcreteCategory.congr_hom (NatTrans.congr_app
        (SSet.stdSimplex.map_comp θ'.unop θ.unop) m) z))

/-- The projection to `P`. -/
def proj : family hTL hTR π p q ⟶ P where
  app _ := ↾fun s => s.base

variable {hTL hTR π p q} {A : SSet.{u}} {a : A ⟶ P}

/-- The map to `family` of a triple. -/
def Triple.toHom (t : Triple hTL hTR π p q a) : A ⟶ family hTL hTR π p q where
  app l := ↾fun x => ⟨a.app l x, t.restrict (SSet.yonedaEquiv.symm x)
    (SSet.yonedaEquiv_symm_comp x a)⟩
  naturality l l' θ := ConcreteCategory.hom_ext _ _ fun x => by
    refine Simplex.ext' ?_ ?_ ?_ ?_
    · exact NatTrans.naturality_apply a θ x
    · exact fun m z h h' => congrArg (fun z => t.left.app m z) (Subtype.ext
        (by exact (ConcreteCategory.congr_hom (NatTrans.congr_app
          (SSet.yonedaEquiv_symm_naturality_left θ.unop x) m) z).symm))
    · exact fun m z h h' => congrArg (fun z => t.right.app m z) (Subtype.ext
        (by exact (ConcreteCategory.congr_hom (NatTrans.congr_app
          (SSet.yonedaEquiv_symm_naturality_left θ.unop x) m) z).symm))
    · exact fun m z h h' => congrArg (fun z => t.middle.app m z) (Subtype.ext
        (by exact (ConcreteCategory.congr_hom (NatTrans.congr_app
          (SSet.yonedaEquiv_symm_naturality_left θ.unop x) m) z).symm))

/-- The map of a triple lies over its base. -/
theorem Triple.toHom_proj (t : Triple hTL hTR π p q a) : t.toHom ≫ proj hTL hTR π p q = a :=
  rfl

/-- The map of a restriction is the restricted map. -/
theorem Triple.toHom_restrict (t : Triple hTL hTR π p q a) {B : SSet.{u}} {b : B ⟶ P} (j : B ⟶ A)
    (h : j ≫ a = b) : (t.restrict j h).toHom = j ≫ t.toHom := by
  subst h
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun x => ?_
  refine Simplex.ext' ?_ ?_ ?_ ?_
  · rfl
  · exact fun m z h h' => congrArg (fun z => t.left.app m z) (Subtype.ext
      (by exact ConcreteCategory.congr_hom
            (NatTrans.congr_app (SSet.yonedaEquiv_symm_comp x j) m) z))
  · exact fun m z h h' => congrArg (fun z => t.right.app m z) (Subtype.ext
      (by exact ConcreteCategory.congr_hom
            (NatTrans.congr_app (SSet.yonedaEquiv_symm_comp x j) m) z))
  · exact fun m z h h' => congrArg (fun z => t.middle.app m z) (Subtype.ext
      (by exact ConcreteCategory.congr_hom
            (NatTrans.congr_app (SSet.yonedaEquiv_symm_comp x j) m) z))

/-- The simplex of `Δ[l]` given by the identity. -/
abbrev top (l : SimplexCategoryᵒᵖ) : (SSet.stdSimplex.{u}.obj l.unop).obj l :=
  SSet.stdSimplex.objEquiv.symm (𝟙 l.unop)

/-- The classifying map of a simplex sends the identity to it. -/
theorem app_top {B : SSet.{u}} {l : SimplexCategoryᵒᵖ} (x : B.obj l) :
    (SSet.yonedaEquiv.symm x).app l (top l) = x :=
  (SSet.yonedaEquiv_symm_app_id (n := l.unop.len) x :)

/-- A face of the identity is the image of the identity. -/
theorem map_top {l l' : SimplexCategoryᵒᵖ} (θ : l ⟶ l') :
    (SSet.stdSimplex.{u}.obj l.unop).map θ (top l) =
      (SSet.stdSimplex.map θ.unop).app l' (top l') :=
  SSet.stdSimplex.objEquiv.injective
    ((Category.comp_id θ.unop).trans (Category.id_comp θ.unop).symm)

/-- A simplex over a subcomplex has the identity of its standard simplex in the part over it. -/
theorem mem_top (φ : A ⟶ family hTL hTR π p q) (h : φ ≫ proj hTL hTR π p q = a)
    {S : P.Subcomplex} {l : SimplexCategoryᵒᵖ} (x : (S.preimage a : SSet.{u}).obj l) :
    top l ∈ (S.preimage (SSet.yonedaEquiv.symm (φ.app l x.1).base)).obj l := by
  subst h
  change _ ∈ S.obj l
  rw [app_top]
  exact x.2

/-- A map to `family` over `P` comes from a triple. -/
theorem exists_toHom_eq (φ : A ⟶ family hTL hTR π p q) (h : φ ≫ proj hTL hTR π p q = a) :
    ∃ t : Triple hTL hTR π p q a, t.toHom = φ := by
  have key : ∀ {l m : SimplexCategoryᵒᵖ} (θ : l ⟶ m) (x : A.obj l),
      φ.app m (A.map θ x) = (family hTL hTR π p q).map θ (φ.app l x) :=
    fun θ x => NatTrans.naturality_apply φ θ x
  have value : ∀ {l : SimplexCategoryᵒᵖ} {s s' : Simplex hTL hTR π p q l} (_ : s = s') {m}
      {z z' : (SSet.stdSimplex.{u}.obj l.unop).obj m} (_ : z = z'),
      (∀ h, ∃ h', s.triple.left.app m ⟨z, h⟩ = s'.triple.left.app m ⟨z', h'⟩) ∧
      (∀ h, ∃ h', s.triple.right.app m ⟨z, h⟩ = s'.triple.right.app m ⟨z', h'⟩) ∧
      ∀ h, ∃ h', s.triple.middle.app m ⟨z, h⟩ = s'.triple.middle.app m ⟨z', h'⟩ := by
    rintro l s _ rfl m z _ rfl
    exact ⟨fun h => ⟨h, rfl⟩, fun h => ⟨h, rfl⟩, fun h => ⟨h, rfl⟩⟩
  have nat : ∀ {S : P.Subcomplex} {G : SSet.{u}}
      (g : ∀ {l} (s : Simplex hTL hTR π p q l),
        (S.preimage (SSet.yonedaEquiv.symm s.base) : SSet.{u}) ⟶ G)
      (_ : ∀ {l l'} (θ : l ⟶ l') (s : Simplex hTL hTR π p q l),
        g ((family hTL hTR π p q).map θ s) = preimageMap S (SSet.stdSimplex.map θ.unop)
          (SSet.yonedaEquiv_symm_naturality_left θ.unop s.base) ≫ g s),
      ∀ {l l'} (θ : l ⟶ l') (x : (S.preimage a : SSet.{u}).obj l),
        (g (φ.app l' (A.map θ x.1))).app l'
            ⟨top l', mem_top φ h ((S.preimage a : SSet.{u}).map θ x)⟩ =
          G.map θ ((g (φ.app l x.1)).app l ⟨top l, mem_top φ h x⟩) := by
    intro S G g hg l l' θ x
    have aux : ∀ {s s' : Simplex hTL hTR π p q l'} (_ : s = s') (hs), ∃ hs',
        (g s).app l' ⟨top l', hs⟩ = (g s').app l' ⟨top l', hs'⟩ := by
      rintro s _ rfl hs
      exact ⟨hs, rfl⟩
    obtain ⟨hs', e⟩ := aux (key θ x.1) (mem_top φ h ((S.preimage a : SSet.{u}).map θ x))
    refine e.trans ((congrArg (fun r => r.app l' ⟨top l', hs'⟩) (hg θ (φ.app l x.1))).trans ?_)
    refine Eq.trans ?_ (NatTrans.naturality_apply (g (φ.app l x.1)) θ _)
    exact congrArg ((g (φ.app l x.1)).app l') (Subtype.ext (map_top θ).symm)
  let t : Triple hTL hTR π p q a :=
    { left := { app := fun l => ↾fun x => (φ.app l x.1).triple.left.app l ⟨_, mem_top φ h x⟩
                naturality := fun l l' θ => ConcreteCategory.hom_ext _ _ fun x =>
                  nat (fun s => s.triple.left) (fun _ _ => rfl) θ x }
      right := { app := fun l => ↾fun x => (φ.app l x.1).triple.right.app l ⟨_, mem_top φ h x⟩
                 naturality := fun l l' θ => ConcreteCategory.hom_ext _ _ fun x =>
                  nat (fun s => s.triple.right) (fun _ _ => rfl) θ x }
      middle := { app := fun l => ↾fun x => (φ.app l x.1).triple.middle.app l ⟨_, mem_top φ h x⟩
                  naturality := fun l l' θ => ConcreteCategory.hom_ext _ _ fun x =>
                    nat (fun s => s.triple.middle) (fun _ _ => rfl) θ x }
      middle_π := SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext <| by
        have e₁ := congrArg Subtype.val (ConcreteCategory.congr_hom
          (NatTrans.congr_app (φ.app l x.1).triple.middle_π l) ⟨top l, mem_top φ h x⟩)
        exact e₁.trans ((app_top _).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app h l) x.1 :)) 
      middle_p := fun l x hx => (φ.app l x).triple.middle_p l _ (mem_top φ h ⟨x, hx⟩)
      middle_q := fun l x hx => (φ.app l x).triple.middle_q l _ (mem_top φ h ⟨x, hx⟩) }
  refine ⟨t, SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun x => ?_⟩
  have hz : ∀ {m} (z : (SSet.stdSimplex.{u}.obj l.unop).obj m),
      φ.app m ((SSet.yonedaEquiv.symm x).app m z) =
        (family hTL hTR π p q).map (SSet.stdSimplex.objEquiv z).op (φ.app l x) := fun z =>
    key (SSet.stdSimplex.objEquiv z).op x
  have hm : ∀ {m} (z : (SSet.stdSimplex.{u}.obj l.unop).obj m),
      (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv z)).app m (top m) = z := fun z =>
    SSet.stdSimplex.objEquiv.injective (by exact Category.id_comp (SSet.stdSimplex.objEquiv z))
  have hmem : ∀ (S : P.Subcomplex) {m} (z : (SSet.stdSimplex.{u}.obj l.unop).obj m),
      (SSet.yonedaEquiv.symm (a.app l x)).app m z ∈ S.obj m →
        a.app m ((SSet.yonedaEquiv.symm x).app m z) ∈ S.obj m := fun S m z hz' => by
    rwa [← SSet.yonedaEquiv_symm_comp] at hz'
  refine Simplex.ext' ?_ ?_ ?_ ?_
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app h l) x).symm
  · intro m z h₁ h₂
    obtain ⟨_, e⟩ := (value (hz z) rfl).1 (mem_top φ h ⟨_, hmem _ z h₁⟩)
    exact e.trans (congrArg ((φ.app l x).triple.left.app m) (Subtype.ext (hm z)))
  · intro m z h₁ h₂
    obtain ⟨_, e⟩ := (value (hz z) rfl).2.1 (mem_top φ h ⟨_, hmem _ z h₁⟩)
    exact e.trans (congrArg ((φ.app l x).triple.right.app m) (Subtype.ext (hm z)))
  · intro m z h₁ h₂
    obtain ⟨_, e⟩ := (value (hz z) rfl).2.2 (mem_top φ h ⟨_, hmem _ z h₁⟩)
    exact e.trans (congrArg ((φ.app l x).triple.middle.app m) (Subtype.ext (hm z)))

/-- A triple is determined by its map. -/
theorem Triple.toHom_injective {t t' : Triple hTL hTR π p q a} (e : t.toHom = t'.toHom) :
    t = t' := by
  have aux : ∀ (l : SimplexCategoryᵒᵖ) {s s' : Simplex hTL hTR π p q l} (_ : s = s'),
      (∀ h, ∃ h', s.triple.left.app l ⟨top l, h⟩ = s'.triple.left.app l ⟨top l, h'⟩) ∧
      (∀ h, ∃ h', s.triple.right.app l ⟨top l, h⟩ = s'.triple.right.app l ⟨top l, h'⟩) ∧
      ∀ h, ∃ h', s.triple.middle.app l ⟨top l, h⟩ = s'.triple.middle.app l ⟨top l, h'⟩ := by
    rintro l s _ rfl
    exact ⟨fun h => ⟨h, rfl⟩, fun h => ⟨h, rfl⟩, fun h => ⟨h, rfl⟩⟩
  have value : ∀ {l} (x : A.obj l) {S : P.Subcomplex} (_ : a.app l x ∈ S.obj l),
      top l ∈ (S.preimage (SSet.yonedaEquiv.symm (a.app l x))).obj l := fun {l} x {S} hx => by
    change _ ∈ S.obj _
    rw [app_top]
    exact hx
  have hx' : ∀ {l} (x : A.obj l), (SSet.yonedaEquiv.symm x).app l (top l) = x := app_top
  refine Triple.ext' (fun l ⟨x, hx⟩ => ?_) (fun l ⟨x, hx⟩ => ?_) fun l ⟨x, hx⟩ => ?_
  · obtain ⟨_, h⟩ := (aux l (congrArg (fun φ => φ.app l x) e :)).1 (value x hx)
    exact (congrArg (t.left.app l) (Subtype.ext (hx' x).symm)).trans
      (h.trans (congrArg (t'.left.app l) (Subtype.ext (hx' x))))
  · obtain ⟨_, h⟩ := (aux l (congrArg (fun φ => φ.app l x) e :)).2.1 (value x hx)
    exact (congrArg (t.right.app l) (Subtype.ext (hx' x).symm)).trans
      (h.trans (congrArg (t'.right.app l) (Subtype.ext (hx' x))))
  · obtain ⟨_, h⟩ := (aux l (congrArg (fun φ => φ.app l x) e :)).2.2 (value x hx)
    exact (congrArg (t.middle.app l) (Subtype.ext (hx' x).symm)).trans
      (h.trans (congrArg (t'.middle.app l) (Subtype.ext (hx' x))))

/-- The triple with the parts over `L` and `R` exchanged. -/
def Triple.swap (t : Triple hTL hTR π p q a) : Triple hTR hTL π q p a :=
  ⟨t.right, t.left, t.middle, t.middle_π, t.middle_q, t.middle_p⟩

/-- A triple over a map into `L` extends along a monomorphism once its map to `E` does. -/
theorem exists_extension_of_le (hinf : L ⊓ R ≤ T)
    (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp (lift π p)) {B : SSet.{u}} (j : A ⟶ B)
    [Mono j] {b : B ⟶ P} (hab : j ≫ b = a) (hb : ∀ l x, b.app l x ∈ L.obj l) (f : B ⟶ E)
    (t : Triple hTL hTR π p q a) (hf : ∀ l x h, f.app l (j.app l x) = t.left.app l ⟨x, h⟩) :
    ∃ t' : Triple hTL hTR π p q b,
      t'.restrict j hab = t ∧ ∀ l x h, t'.left.app l ⟨x, h⟩ = f.app l x := by
  subst hab
  let i := preimageMap T j (b := j ≫ b) (a := b) rfl
  have : Mono (i ≫ (T.preimage b).ι) := inferInstanceAs (Mono ((T.preimage (j ≫ b)).ι ≫ j))
  have : Mono i := mono_of_mono i (T.preimage b).ι
  have sq : CommSq t.middle i (lift π p) (lift (T.fromPreimage b) ((T.preimage b).ι ≫ f)) :=
    ⟨SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun ⟨x, hx⟩ => by
      refine Prod.ext ?_ ?_
      · exact ConcreteCategory.congr_hom (NatTrans.congr_app t.middle_π l) ⟨x, hx⟩
      · exact (t.middle_p l x hx).trans (hf l x _).symm⟩
  have := hp i ‹Mono i›
  have hw : ∀ l x, (lift π p).app l (sq.lift.app l x) =
      (lift (T.fromPreimage b) ((T.preimage b).ι ≫ f)).app l x := fun l x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_right l) x
  have hR : R.preimage b ≤ T.preimage b := fun l x hx => hinf l ⟨hb l x, hx⟩
  let t' : Triple hTL hTR π p q b :=
    { left := (L.preimage b).ι ≫ f
      right := SSet.Subcomplex.homOfLE hR ≫ sq.lift ≫ q
      middle := sq.lift
      middle_π := SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun x =>
        congrArg Prod.fst (hw l x)
      middle_p := fun l x hx => congrArg Prod.snd (hw l ⟨x, hx⟩)
      middle_q := fun l x hx => rfl }
  have hm : ∀ l x, sq.lift.app l (i.app l x) = t.middle.app l x := fun l x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left l) x
  refine ⟨t', Triple.ext' (fun l x => hf l x.1 x.2) (fun l x => ?_) fun l x => hm l x,
    fun l x h => rfl⟩
  exact (congrArg (q.app l) (hm l ⟨x.1, hR l x.2⟩)).trans
    (t.middle_q l x.1 (hR l x.2))

/-- Over a map into `L` triples extend along anodyne extensions. -/
theorem exists_extension_of_anodyne [SSet.KanComplex E] (hinf : L ⊓ R ≤ T)
    (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp (lift π p)) {B : SSet.{u}} (j : A ⟶ B)
    [Mono j] (hj : SSet.anodyneExtensions j) {b : B ⟶ P} (hab : j ≫ b = a)
    (hb : ∀ l x, b.app l x ∈ L.obj l) (t : Triple hTL hTR π p q a) :
    ∃ t' : Triple hTL hTR π p q b, t'.restrict j hab = t := by
  let top : A ⟶ (L.preimage a : SSet.{u}) := SSet.Subcomplex.lift (𝟙 A) (by
    rintro l - ⟨x, rfl⟩
    subst hab
    exact hb l (j.app l x))
  have := hj (Limits.terminal.from E) ((fibration_iff _).1 ((isFibrant_iff E).1 inferInstance))
  have sq : CommSq (top ≫ t.left) j (Limits.terminal.from E) (Limits.terminal.from B) :=
    ⟨Limits.terminal.hom_ext _ _⟩
  obtain ⟨t', ht, -⟩ := exists_extension_of_le hinf hp j hab hb sq.lift t fun l x h =>
    ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left l) x
  exact ⟨t', ht⟩

/-- The triples over simplices form a Kan fibration over `P`. -/
theorem fibration_proj [SSet.KanComplex E] (hcover : L ⊔ R = ⊤) (hinf : L ⊓ R ≤ T)
    (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp (lift π p))
    (hq : (MorphismProperty.monomorphisms SSet.{u}).rlp (lift π q)) :
    Fibration (proj hTL hTR π p q) := by
  rw [fibration_iff]
  intro _ _ j hj
  simp only [J, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨k⟩⟩ := hj
  refine ⟨fun {φ σ} sq => ?_⟩
  obtain ⟨t, ht⟩ := exists_toHom_eq φ sq.w
  suffices ∃ t' : Triple hTL hTR π p q σ, t'.restrict Λ[n + 1, k].ι rfl = t by
    obtain ⟨t', ht'⟩ := this
    exact ⟨⟨⟨t'.toHom, by rw [← Triple.toHom_restrict t' _ rfl, ht', ht], t'.toHom_proj⟩⟩⟩
  have hmem : ∀ (S : P.Subcomplex), SSet.yonedaEquiv σ ∈ S.obj (op ⦋n + 1⦌) →
      ∀ l x, σ.app l x ∈ S.obj l := fun S hS l x => by
    obtain ⟨x, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective x
    have := NatTrans.naturality_apply σ x.op (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌))
    rw [SSet.stdSimplex.map_objEquiv_symm, Category.comp_id] at this
    exact this ▸ S.map x.op hS
  have hanodyne := SSet.anodyneExtensions.horn_ι (n := n + 1) k
  rcases (show SSet.yonedaEquiv σ ∈ (L ⊔ R).obj (op ⦋n + 1⦌) by rw [hcover]; exact Set.mem_univ _)
    with h | h
  · exact exists_extension_of_anodyne hinf hp _ hanodyne rfl (hmem L h) t
  · obtain ⟨t', ht'⟩ := exists_extension_of_anodyne (hTL := hTR) (hTR := hTL) (p := q) (q := p)
      (fun l x hx => hinf l hx.symm) hq _ hanodyne rfl (hmem R h) t.swap
    exact ⟨t'.swap, congrArg Triple.swap ht'⟩

end TangleGeneral.Glued
