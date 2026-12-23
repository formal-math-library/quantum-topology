/-
Tests for `Canon.Published2.DuskinNerve`.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.InnerHorns
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.Quasicategory
import Canon.Lemmas.Links3.HigherCategory.CategoricalGroupNerve
import Canon.Published2.DuskinNerve
import Canon.Published3.HigherCat.NerveTetrahedron
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.CategoryTheory.Bicategory.Functor.StrictlyUnitary
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import Mathlib.CategoryTheory.Bicategory.Strict.Pseudofunctor
import Mathlib.CategoryTheory.SingleObj

/-!
# Tests for the Duskin nerve

* The maps from `K` to the Duskin nerve are the diagrams of shape `K`.
* The Duskin nerve is a quasicategory, and its inner horns of dimension at least three have only one
  filler.
* The Duskin nerve of an ordinary category `D`, as a bicategory with identity 2-cells only, is its
  nerve.
* The Duskin nerve of a categorical group, as a bicategory with one object, is its normalised nerve.
* For an ordinary category `D`, as a bicategory with identity 2-cells only, the diagrams of shape
  `K` are the functors from the homotopy category of `K` to `D`, that is, the maps from `K` to the
  nerve of `D`: the Duskin nerve extends the nerve.
* The diagrams of the shape of the nerve of a category `C` are the strictly unitary pseudofunctors
  from `C` to the bicategory.  So the `n`-simplices of the Duskin nerve are the strictly unitary
  pseudofunctors from the ordered set of the numbers `0, …, n`.
* A diagram in the bicategory with one object, one 1-cell and the elements of an abelian group `A`
  as 2-cells is a 2-cocycle with values in `A`, and every normalised 2-cocycle is one.
* The condition on tetrahedra is the one for a nerve with 2-cells on triangles that need not be
  invertible.
-/

namespace Published2.DuskinNerveSanity

universe u v w w'

open CategoryTheory Simplicial SSet Bicategory DuskinNerve Truncated.HomotopyCategory stdSimplex
open ComparisonTheorems.TCPresentation (eq_of_innerHorn δ_eq_hornFace)
open FurtherNotions.CategoricalGroupNerve (normalisedNerve)

section nerve

variable {B : Type v} [Bicategory.{w, w'} B] {K : SSet.{max v w w'}}

/-- A map from `K` to the Duskin nerve is a diagram of shape `K`, and only one: its values on
simplices are the restrictions of the diagram. -/
theorem existsUnique_diagram (φ : K ⟶ duskinNerve B) :
    ∃! X : Diagram K B, ∀ (n : ℕ) (s : K _⦋n⦌), φ.app _ s = X.comap (SSet.yonedaEquiv.symm s) := by
  refine ⟨Diagram.homEquiv.symm φ, fun n s => ?_, fun X h => ?_⟩
  · exact congrArg (fun φ : K ⟶ duskinNerve B => φ.app _ s)
      (Diagram.homEquiv.apply_symm_apply φ).symm
  · rw [Equiv.eq_symm_apply]
    ext ⟨n⟩ s
    exact (h n.len s).symm

/-- Every diagram of shape `K` is a map from `K` to the Duskin nerve. -/
theorem exists_hom (X : Diagram K B) :
    ∃ φ : K ⟶ duskinNerve B, ∀ (n : ℕ) (s : K _⦋n⦌),
      φ.app _ s = X.comap (SSet.yonedaEquiv.symm s) :=
  ⟨Diagram.homEquiv X, fun _ _ => rfl⟩

variable (B) in
/-- The Duskin nerve of a bicategory is a quasicategory. -/
theorem quasicategory : Quasicategory (duskinNerve B) :=
  inferInstance

/-- An inner horn of dimension at least three in the Duskin nerve has exactly one filler. -/
theorem existsUnique_filler {n : ℕ} {i : Fin (n + 4)} (h₀ : 0 < i) (hn : i < Fin.last (n + 3))
    (σ : (Λ[n + 3, i] : SSet) ⟶ duskinNerve B) :
    ∃! τ : Δ[n + 3] ⟶ duskinNerve B, Λ[n + 3, i].ι ≫ τ = σ := by
  obtain ⟨τ, h⟩ := Quasicategory.hornFilling h₀ hn σ
  exact ⟨τ, h.symm, fun τ' h' => SSet.yonedaEquiv.injective (eq_of_innerHorn h₀ hn fun j hj =>
    (δ_eq_hornFace h' j hj).trans (δ_eq_hornFace h.symm j hj).symm)⟩

end nerve

/-- In an ordinary category a diagram is determined by its objects and its 1-cells. -/
theorem ext_locallyDiscrete {K : SSet.{u}} {D : Type v} [Category.{w} D]
    {X Y : Diagram K (LocallyDiscrete D)} (h : X.obj = Y.obj)
    (h' : ∀ {x y : K _⦋0⦌} (e : Edge x y), X.map e ≍ Y.map e) : X = Y := by
  obtain ⟨obj, map, comp, _, _, _, _⟩ := X
  obtain ⟨obj', map', comp', _, _, _, _⟩ := Y
  obtain rfl : obj = obj' := h
  obtain rfl : @map = @map' := funext fun _ => funext fun _ => funext fun e => eq_of_heq (h' e)
  have : @comp = @comp' := by
    funext _ _ _ _ _ _ _
    exact Iso.ext (Subsingleton.elim _ _)
  congr

/-- The simplex of the Duskin nerve of an ordinary category that a string of arrows is. -/
def ofArrows {D : Type v} [Category.{w} D] {n : ℕ} (F : ComposableArrows D n) :
    Diagram (Δ[n] : SSet.{max v w}) (LocallyDiscrete D) where
  obj x := ⟨F.obj (x 0)⟩
  map e := (F.map (homOfLE (le_of_edge e))).toLoc
  comp _ := eqToIso (Discrete.ext (F.map_comp _ _).symm)
  map_id _ := Discrete.ext (F.map_id _)
  comp_idComp _ := Subsingleton.elim _ _
  comp_compId _ := Subsingleton.elim _ _
  comp_assoc _ _ _ _ _ _ _ _ _ := Subsingleton.elim _ _

/-- The string of arrows that a simplex of the Duskin nerve of an ordinary category is. -/
def toArrows {D : Type v} [Category.{w} D] {n : ℕ}
    (X : Diagram (Δ[n] : SSet.{max v w}) (LocallyDiscrete D)) : ComposableArrows D n where
  obj i := (X.obj (obj₀Equiv.symm i)).as
  map f := (X.map (stdEdge f.le)).as
  map_id i := congrArg Discrete.as ((congrArg X.map (stdEdge_refl i)).trans (X.map_id _))
  map_comp f g := (Discrete.eq_of_hom (X.comp (stdTriangle f.le g.le)).hom).symm

/-- The Duskin nerve of an ordinary category is its nerve, with the same objects at the vertices of
every simplex. -/
theorem exists_nerve_iso (D : Type v) [Category.{w} D] :
    ∃ e : nerve D ≅ duskinNerve (LocallyDiscrete D),
      ∀ (n : ℕ) (F : ComposableArrows D n) (i : Fin (n + 1)),
        Diagram.obj (e.hom.app (.op ⦋n⦌) F) (obj₀Equiv.symm i) = ⟨F.obj i⟩ :=
  ⟨NatIso.ofComponents (fun n => Equiv.toIso
    { toFun := ofArrows
      invFun := toArrows
      left_inv _ := rfl
      right_inv X := ext_locallyDiscrete
        (funext fun x => congrArg X.obj (obj₀Equiv.symm_apply_apply x)) fun e =>
          X.map_heq (stdEdge_edge (n := n.unop.len) e) }) fun _ => rfl, fun _ _ _ => rfl⟩

/-- The Duskin nerve of a categorical group, as a bicategory with one object, is its normalised
nerve. -/
theorem nonempty_normalisedNerve_iso (G : Type v) [Category.{w} G] [MonoidalCategory G]
    [IsCategoricalGroup G] :
    Nonempty ((normalisedNerve G : SSet.{max v w}) ≅ duskinNerve (MonoidalSingleObj G)) :=
  ⟨normalisedNerveIso G⟩

/-- The diagrams of shape `K` in an ordinary category `D` are the functors from the homotopy
category of `K` to `D`. -/
def functorEquiv (K : SSet.{u}) (D : Type v) [Category.{w} D] :
    Diagram K (LocallyDiscrete D) ≃ (((truncation 2).obj K).HomotopyCategory ⥤ D) where
  toFun X := lift (V := (truncation 2).obj K) (fun x => (X.obj x).as)
    (fun e => (X.map (.ofTruncated e)).as) (fun x => congrArg Discrete.as (X.map_id x))
    (fun t => Discrete.eq_of_hom (X.comp (.ofTruncated t)).hom)
  invFun F :=
    { obj x := ⟨F.obj (mk x)⟩
      map e := ⟨F.map (homMk e.toTruncated)⟩
      comp t := eqToIso (Discrete.ext ((F.map_comp _ _).symm.trans
        (congrArg F.map (homMk_comp_homMk t.toTruncated))))
      map_id _ := Discrete.ext ((congrArg F.map (homMk_id _)).trans (F.map_id _))
      comp_idComp _ := Subsingleton.elim _ _
      comp_compId _ := Subsingleton.elim _ _
      comp_assoc _ _ _ _ _ _ _ _ _ := Subsingleton.elim _ _ }
  left_inv _ := ext_locallyDiscrete rfl fun _ => heq_of_eq (Discrete.ext (Category.id_comp _))
  right_inv _ := functor_ext (fun _ => rfl) fun _ _ _ =>
    (lift_map_homMk _ _ _ _ _).trans ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The diagrams of shape `K` in an ordinary category `D` correspond to the functors from the
homotopy category of `K` to `D`. -/
theorem nonempty_diagram_equiv (K : SSet.{u}) (D : Type v) [Category.{w} D] :
    Nonempty (Diagram K (LocallyDiscrete D) ≃ (((truncation 2).obj K).HomotopyCategory ⥤ D)) :=
  ⟨functorEquiv K D⟩

section pseudofunctor

variable {C : Type u} [Category.{u} C] {B : Type v} [Bicategory.{w, w'} B]
  (F : StrictlyUnitaryPseudofunctor (LocallyDiscrete C) B)

/-- The 2-cell of a strictly unitary pseudofunctor for an identity and an arrow is a left unitor. -/
theorem mapComp'_inv_of_eq_id_left {x y : LocallyDiscrete C} {f : x ⟶ x} (g : x ⟶ y) (hf : f = 𝟙 x)
    (e : f ≫ g = g) (h : F.map f ≫ F.map g = 𝟙 _ ≫ F.map g) :
    (F.mapComp' f g g e).inv = eqToHom h ≫ (λ_ (F.map g)).hom := by
  subst hf
  rw [F.mapComp'_id_comp_inv, F.mapId_eq_eqToIso, eqToIso.hom, eqToHom_whiskerRight]

/-- The 2-cell of a strictly unitary pseudofunctor for an arrow and an identity is a right
unitor. -/
theorem mapComp'_inv_of_eq_id_right {x y : LocallyDiscrete C} {f : y ⟶ y} (g : x ⟶ y)
    (hf : f = 𝟙 y) (e : g ≫ f = g) (h : F.map g ≫ F.map f = F.map g ≫ 𝟙 _) :
    (F.mapComp' g f g e).inv = eqToHom h ≫ (ρ_ (F.map g)).hom := by
  subst hf
  rw [F.mapComp'_comp_id_inv, F.mapId_eq_eqToIso, eqToIso.hom, whiskerLeft_eqToHom]

/-- A strictly unitary pseudofunctor from a category `C` to a bicategory `B` gives a diagram of the
shape of the nerve of `C`, with its own 2-cells on the triangles. -/
def ofPseudofunctor : Diagram (nerve C) B where
  obj x := F.obj ⟨nerveEquiv x⟩
  map e := F.map (nerve.homEquiv e).toLoc
  comp {_ _ _ e f g} t := (F.mapComp' (nerve.homEquiv e).toLoc (nerve.homEquiv f).toLoc
    (nerve.homEquiv g).toLoc (congrArg Quiver.Hom.toLoc (nerve.homEquiv_comp t))).symm
  map_id x := (congrArg (fun f => F.map f.toLoc) (nerve.homEquiv_id x)).trans (F.map_id _)
  comp_idComp e := mapComp'_inv_of_eq_id_left F _ (congrArg Quiver.Hom.toLoc (nerve.homEquiv_id _))
    (congrArg Quiver.Hom.toLoc (nerve.homEquiv_comp (.idComp e))) _
  comp_compId e := mapComp'_inv_of_eq_id_right F _ (congrArg Quiver.Hom.toLoc (nerve.homEquiv_id _))
    (congrArg Quiver.Hom.toLoc (nerve.homEquiv_comp (.compId e))) _
  comp_assoc t₀ t₁ _ t₃ _ _ _ _ _ := F.mapComp'_inv_whiskerRight_mapComp'₀₂₃_inv _ _ _ _ _ _
    (congrArg Quiver.Hom.toLoc (nerve.homEquiv_comp t₃))
    (congrArg Quiver.Hom.toLoc (nerve.homEquiv_comp t₀))
    (congrArg Quiver.Hom.toLoc (nerve.homEquiv_comp t₁))

/-- The triangle of the nerve on two arrows. -/
def triangle {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
    Edge.CompStruct (nerve.edgeMk f) (nerve.edgeMk g) (nerve.edgeMk (f ≫ g)) :=
  .mk (ComposableArrows.mk₂ f g) (nerve.δ₂_mk₂_eq f g) (nerve.δ₀_mk₂_eq f g) (nerve.δ₁_mk₂_eq f g)

section

variable {K : SSet.{u}} (X : Diagram K B)

/-- The 2-cell on a triangle that is degenerate at its first edge is a left unitor. -/
theorem comp_inv_of_eq_idComp {x y : K _⦋0⦌} {i : Edge x x} {e e' : Edge x y}
    (t : Edge.CompStruct i e e') (hi : i = .id x) (he : e' = e) (ht : t.simplex = K.σ 0 e.edge)
    (h : X.map i ≫ X.map e = 𝟙 _ ≫ X.map e) :
    (X.comp t).inv ≫ eqToHom h ≫ (λ_ (X.map e)).hom = eqToHom (congrArg X.map he) := by
  subst he
  rw [← X.comp_of_eq_idComp t hi ht h, Iso.inv_hom_id, eqToHom_refl]

/-- The 2-cell on a triangle that is degenerate at its second edge is a right unitor. -/
theorem comp_inv_of_eq_compId {x y : K _⦋0⦌} {i : Edge y y} {e e' : Edge x y}
    (t : Edge.CompStruct e i e') (hi : i = .id y) (he : e' = e) (ht : t.simplex = K.σ 1 e.edge)
    (h : X.map e ≫ X.map i = X.map e ≫ 𝟙 _) :
    (X.comp t).inv ≫ eqToHom h ≫ (ρ_ (X.map e)).hom = eqToHom (congrArg X.map he) := by
  subst he
  rw [← X.comp_of_eq_compId t hi ht h, Iso.inv_hom_id, eqToHom_refl]

/-- The 2-cells on the faces of a tetrahedron compose to the identity. -/
theorem comp_inv_assoc {a b c d : K _⦋0⦌} {ab : Edge a b} {bc : Edge b c} {cd : Edge c d}
    {ac : Edge a c} {bd : Edge b d} {ad ad' : Edge a d} (t₀ : Edge.CompStruct bc cd bd)
    (t₁ : Edge.CompStruct ac cd ad) (t₂ : Edge.CompStruct ab bd ad') (t₃ : Edge.CompStruct ab bc ac)
    (h : ad = ad') (s : K _⦋3⦌) (h₀ : K.δ 0 s = t₀.simplex) (h₁ : K.δ 1 s = t₁.simplex)
    (h₂ : K.δ 2 s = t₂.simplex) (h₃ : K.δ 3 s = t₃.simplex) :
    (X.comp t₁).inv ≫ (X.comp t₃).inv ▷ X.map cd ≫ (α_ _ _ _).hom ≫ X.map ab ◁ (X.comp t₀).hom ≫
      (X.comp t₂).hom = eqToHom (congrArg X.map h) := by
  subst h
  rw [← X.comp_assoc t₀ t₁ t₂ t₃ s h₀ h₁ h₂ h₃, inv_hom_whiskerRight_assoc, Iso.inv_hom_id,
    eqToHom_refl]

end

/-- The strictly unitary pseudofunctor that a diagram of the shape of the nerve of `C` is. -/
def toPseudofunctor (X : Diagram (nerve C) B) :
    StrictlyUnitaryPseudofunctor (LocallyDiscrete C) B :=
  .mk'
    { obj x := X.obj (nerveEquiv.symm x.as)
      map f := X.map (nerve.edgeMk f.as)
      map_id x := (congrArg X.map (nerve.edgeMk_id x.as)).trans (X.map_id _)
      map₂ η := eqToHom (congrArg (fun f => X.map (nerve.edgeMk f)) (Discrete.eq_of_hom η))
      map₂_id _ := rfl
      map₂_comp _ _ := (eqToHom_trans _ _).symm
      mapComp f g := (X.comp (triangle f.as g.as)).symm
      map₂_whisker_left _ g h η := by
        obtain rfl : g = h := Discrete.ext (Discrete.eq_of_hom η)
        simp
      map₂_whisker_right {_ _ _ f g} η h := by
        obtain rfl : f = g := Discrete.ext (Discrete.eq_of_hom η)
        simp
      map₂_left_unitor f := (comp_inv_of_eq_idComp X _ (nerve.edgeMk_id _)
        (congrArg nerve.edgeMk (Category.id_comp f.as))
        (ComposableArrows.ext₂_of_arrow rfl rfl) _).symm
      map₂_right_unitor f := (comp_inv_of_eq_compId X _ (nerve.edgeMk_id _)
        (congrArg nerve.edgeMk (Category.comp_id f.as))
        (ComposableArrows.ext₂_of_arrow rfl rfl) _).symm
      map₂_associator f g h := (comp_inv_assoc X _ _ _ _
        (congrArg nerve.edgeMk (Category.assoc f.as g.as h.as))
        (ComposableArrows.mk₃ f.as g.as h.as)
        (ComposableArrows.ext₂_of_arrow rfl rfl) (ComposableArrows.ext₂_of_arrow rfl rfl)
        (ComposableArrows.ext₂_of_arrow rfl rfl) (ComposableArrows.ext₂_of_arrow rfl rfl)).symm }

variable {F} in
/-- A strictly unitary pseudofunctor from a category is determined by its objects, its 1-cells and
its 2-cells for composites. -/
theorem pseudofunctor_ext {G : StrictlyUnitaryPseudofunctor (LocallyDiscrete C) B}
    (h : ∀ x, F.obj x = G.obj x) (h' : ∀ {x y : LocallyDiscrete C} (f : x ⟶ y), F.map f ≍ G.map f)
    (h'' : ∀ {x y z : LocallyDiscrete C} (f : x ⟶ y) (g : y ⟶ z),
      (F.mapComp f g).symm ≍ (G.mapComp f g).symm) : F = G := by
  obtain ⟨⟨⟨⟨⟨obj, map⟩, map₂⟩, map₂_id, _⟩, mapId, mapComp, _, _, _, _, _⟩, _, hI⟩ := F
  obtain ⟨⟨⟨⟨⟨obj', map'⟩, map₂'⟩, map₂_id', _⟩, mapId', mapComp', _, _, _, _, _⟩, _, hI'⟩ := G
  obtain rfl : obj = obj' := funext h
  obtain rfl : @map = @map' := funext fun _ => funext fun _ => funext fun f => eq_of_heq (h' f)
  obtain rfl : @map₂ = @map₂' := by
    funext _ _ f g η
    obtain rfl : f = g := Discrete.ext (Discrete.eq_of_hom η)
    exact (map₂_id f).trans (map₂_id' f).symm
  obtain rfl : mapId = mapId' := funext fun x => (hI x).trans (hI' x).symm
  obtain rfl : @mapComp = @mapComp' := by
    funext _ _ _ f g
    exact congrArg Iso.symm (eq_of_heq (h'' f g))
  rfl

/-- The 2-cell for a composite depends only on the arrows. -/
theorem mapComp'_symm_heq {x y z : LocallyDiscrete C} {f f' : x ⟶ y} {g g' : y ⟶ z} {h : x ⟶ z}
    (hf : f' = f) (hg : g' = g) (e : f' ≫ g' = h) :
    (F.mapComp' f' g' h e).symm ≍ (F.mapComp f g).symm := by
  subst hf hg e
  rw [F.mapComp'_eq_mapComp]

/-- The strictly unitary pseudofunctors from a category `C` to a bicategory `B` are the diagrams of
the shape of the nerve of `C`. -/
theorem bijective_ofPseudofunctor :
    Function.Bijective fun F : StrictlyUnitaryPseudofunctor (LocallyDiscrete C) B =>
      ofPseudofunctor F := by
  refine Function.bijective_iff_has_inverse.2 ⟨toPseudofunctor, fun F => pseudofunctor_ext
    (fun _ => rfl) (fun f => heq_of_eq (congrArg (fun f => F.map (Quiver.Hom.toLoc f))
      (nerve.homEquiv_edgeMk f.as))) fun f g => mapComp'_symm_heq F
        (congrArg Quiver.Hom.toLoc (nerve.homEquiv_edgeMk f.as))
        (congrArg Quiver.Hom.toLoc (nerve.homEquiv_edgeMk g.as))
        (congrArg Quiver.Hom.toLoc (nerve.homEquiv_comp (triangle f.as g.as))), fun X => ?_⟩
  have h {x y : (nerve C) _⦋0⦌} (e : Edge x y) : (nerve.edgeMk (nerve.homEquiv e)).edge = e.edge :=
    congrArg Edge.edge (nerve.homEquiv.symm_apply_apply e)
  exact Diagram.ext_heq (fun x => congrArg X.obj (nerveEquiv.symm_apply_apply x))
    (fun e => X.map_heq (h e)) fun {_ _ _ e f _} t => (mapComp'_symm_heq _ rfl rfl _).trans
      (X.comp_heq (ComposableArrows.ext₂_of_arrow
        (ComposableArrows.arrowEquiv.symm.injective
          ((h e).trans (t.d₂.symm.trans (nerve.δ₂_two t.simplex))))
        (ComposableArrows.arrowEquiv.symm.injective
          ((h f).trans (t.d₀.symm.trans (nerve.δ₂_zero t.simplex))))))

/-- The `n`-simplices of the Duskin nerve are the strictly unitary pseudofunctors from the ordered
set of the numbers `0, …, n`. -/
theorem bijective_simplex (B : Type v) [Bicategory.{w, w'} B] (n : ℕ) :
    Function.Bijective fun F :
        StrictlyUnitaryPseudofunctor (LocallyDiscrete (ULift.{max v w w'} (Fin (n + 1)))) B =>
      ((ofPseudofunctor F).comap (isoNerve n).hom : (duskinNerve B) _⦋n⦌) :=
  have h : Function.Bijective (Diagram.comap (B := B) (isoNerve.{max v w w'} n).hom) :=
    Function.bijective_iff_has_inverse.2 ⟨Diagram.comap (isoNerve n).inv,
      fun X => congrArg (fun φ => X.comap φ) (isoNerve n).inv_hom_id,
      fun X => congrArg (fun φ => X.comap φ) (isoNerve n).hom_inv_id⟩
  h.comp bijective_ofPseudofunctor

end pseudofunctor

/-- The 2-cells on the faces of a tetrahedron bound a tetrahedron of the nerve of the bicategory. -/
theorem isTetrahedron {K : SSet.{u}} {B : Type v} [Bicategory.{w, w'} B] (X : Diagram K B)
    {a b c d : K _⦋0⦌} {ab : Edge a b} {bc : Edge b c} {cd : Edge c d} {ac : Edge a c}
    {bd : Edge b d} {ad : Edge a d} (t₀ : Edge.CompStruct bc cd bd) (t₁ : Edge.CompStruct ac cd ad)
    (t₂ : Edge.CompStruct ab bd ad) (t₃ : Edge.CompStruct ab bc ac) (s : K _⦋3⦌)
    (h₀ : K.δ 0 s = t₀.simplex) (h₁ : K.δ 1 s = t₁.simplex) (h₂ : K.δ 2 s = t₂.simplex)
    (h₃ : K.δ 3 s = t₃.simplex) :
    Published3.DuskinNerve.IsTetrahedron (X.comp t₃).hom (X.comp t₀).hom (X.comp t₁).hom
      (X.comp t₂).hom :=
  X.comp_assoc t₀ t₁ t₂ t₃ s h₀ h₁ h₂ h₃

/-! ### Two-cocycles -/

/-- The one object of the bicategory with one object, one 1-cell and the elements of `A` as
2-cells. -/
def Point (_ : Type u) : Type :=
  Unit

/-- The bicategory with one object, one 1-cell and the elements of a commutative group `A` as
2-cells. -/
instance (A : Type v) [CommGroup A] : Bicategory (Point A) where
  Hom _ _ := SingleObj A
  id _ := SingleObj.star A
  comp _ _ := SingleObj.star A
  homCategory _ _ := SingleObj.category A
  whiskerLeft _ _ _ η := η
  whiskerRight η _ := η
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  id_whiskerLeft _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
  whiskerRight_id _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
  whisker_exchange η θ := mul_comm (G := A) η θ

variable {K : SSet.{u}} {A : Type v} [CommGroup A]

/-- The 2-cells of a diagram in the bicategory with one object and one 1-cell are a 2-cocycle: the
product of the values on two faces of a tetrahedron is that on the two others. -/
theorem comp_cocycle (X : Diagram K (Point A)) {a b c d : K _⦋0⦌} {ab : Edge a b} {bc : Edge b c}
    {cd : Edge c d} {ac : Edge a c} {bd : Edge b d} {ad : Edge a d} (t₀ : Edge.CompStruct bc cd bd)
    (t₁ : Edge.CompStruct ac cd ad) (t₂ : Edge.CompStruct ab bd ad) (t₃ : Edge.CompStruct ab bc ac)
    (s : K _⦋3⦌) (h₀ : K.δ 0 s = t₀.simplex) (h₁ : K.δ 1 s = t₁.simplex)
    (h₂ : K.δ 2 s = t₂.simplex) (h₃ : K.δ 3 s = t₃.simplex) :
    ((X.comp t₁).hom * (X.comp t₃).hom : A) = (X.comp t₂).hom * (X.comp t₀).hom :=
  (X.comp_assoc t₀ t₁ t₂ t₃ s h₀ h₁ h₂ h₃).trans (Category.id_comp _)

/-- A normalised 2-cocycle of `K` with values in `A` is a diagram in the bicategory with one object
and one 1-cell. -/
def ofCocycle (c : K _⦋2⦌ → A) (hl : ∀ e : K _⦋1⦌, c (K.σ 0 e) = 1)
    (hr : ∀ e : K _⦋1⦌, c (K.σ 1 e) = 1)
    (hc : ∀ s : K _⦋3⦌, c (K.δ 1 s) * c (K.δ 3 s) = c (K.δ 2 s) * c (K.δ 0 s)) :
    Diagram K (Point A) where
  obj _ := ()
  map _ := SingleObj.star A
  comp t := (⟨c t.simplex, (c t.simplex)⁻¹, inv_mul_cancel (c t.simplex),
    mul_inv_cancel (c t.simplex)⟩ : SingleObj.star A ≅ SingleObj.star A)
  map_id _ := rfl
  comp_idComp e := (hl e.edge).trans (mul_one (1 : A)).symm
  comp_compId e := (hr e.edge).trans (mul_one (1 : A)).symm
  comp_assoc t₀ t₁ t₂ t₃ s h₀ h₁ h₂ h₃ := by
    have := hc s
    rw [h₀, h₁, h₂, h₃] at this
    exact this.trans (mul_one (c t₂.simplex * c t₀.simplex)).symm

end Published2.DuskinNerveSanity
