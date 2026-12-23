/-
Objects and morphisms of the bordism category of dimension 1|1.
-/
import Canon.Lemmas.Supergeometry.Embedding
import Canon.Lemmas.Supergeometry.LineLocalIsometry
import Mathlib.Topology.Maps.Proper.Basic

/-!
# The bordism category of dimension `1|1`

An object is a family of super Euclidean manifolds of dimension `1|1` with a core, in charts the odd
line `t = 0`, that separates two sides.  A bordism is a family to which neighbourhoods of the cores
of two objects are mapped; its core is what remains when the outer sides of the objects are taken
away.  The morphisms are germs, along the cores, of isometries.

## Main definitions

* `Supermanifold.LineObject S`: the objects over `S`, with their maps `LineObject.Map`.
* `Supermanifold.LineBordism Y₀ Y₁`: bordisms from `Y₀` to `Y₁`, with their maps `LineBordism.Map`.
* `Supermanifold.LineObject.refl`: the identity bordism of an object.
* `Supermanifold.LineBordism.IsGluing`, `Supermanifold.LineBordism.Map.IsUnion`: a bordism is glued
  from two others, or their disjoint union.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace Supermanifold

/-- An object of the bordism category of dimension `1|1` over the parameter space `S`: a family of
super Euclidean manifolds of dimension `1|1` with a submanifold of dimension `0|1` relative to `S`,
the core, which is proper over `S` and on which the time is zero in every chart, and with a
decomposition of the rest into two open sides, both of which have the whole core in their closures.

See more: stolz-teichner-supersymmetric-field-theories p.32
See more: stolz-teichner-supersymmetric-field-theories p.21
See more: stolz-teichner-supersymmetric-field-theories p.27
See more: stolz-teichner-supersymmetric-field-theories p.46
Convention: the sides are open and have the core in their closures, as on p.21, which p.32 repeats for families. -/
structure LineObject (S : Supermanifold.{u}) : Type (u + 1) extends LineFamily S where
  /-- The core. -/
  core : Supermanifold.{u}
  /-- The inclusion of the core. -/
  incl : Hom core total
  isEmbedding_incl : incl.IsEmbedding
  evenDim_core : core.evenDim = S.evenDim
  oddDim_core : core.oddDim = S.oddDim + 1
  time_eq_zero : ∀ c ∈ atlas, incl.pullback c.domain c.coords.time = 0
  isProperMap_core : IsProperMap (proj.comp incl)
  /-- The positive side. -/
  plus : Opens total.space
  /-- The negative side. -/
  minus : Opens total.space
  disjoint_sides : Disjoint (plus : Set total.space) minus
  compl_core : (range incl)ᶜ = (plus : Set total.space) ∪ minus
  core_subset_closure : range incl ⊆ closure (plus : Set total.space) ∩ closure minus

variable {S'' S' S : Supermanifold.{u}}

namespace LineObject

/-- The morphism `φ`, defined near the core of the object `Y'`, is a map to the object `Y` over the
morphism `f` of parameter spaces: an isometry over `f` that restricts to a morphism of the cores and
sends each side to the side of the same name. -/
def IsMap (f : Hom S' S) (Y' : LineObject S') (Y : LineObject S)
    (φ : LocalHom Y'.total Y.total) : Prop :=
  LineFamily.IsIsometry f Y'.toLineFamily Y.toLineFamily φ ∧
    (∃ (h : ∀ y, Y'.incl y ∈ φ.domain) (g : Hom Y'.core Y.core),
      φ.map.comp (Y'.incl.lift h) = Y.incl.comp g) ∧
    φ.image Y'.plus ⊆ Y.plus ∧ φ.image Y'.minus ⊆ Y.minus

theorem IsMap.comp {f : Hom S' S} {g : Hom S'' S'} {Y'' : LineObject S''} {Y' : LineObject S'}
    {Y : LineObject S} {ψ : LocalHom Y'.total Y.total} {φ : LocalHom Y''.total Y'.total}
    (hψ : IsMap f Y' Y ψ) (hφ : IsMap g Y'' Y' φ) : IsMap (f.comp g) Y'' Y (ψ.comp φ) := by
  obtain ⟨iψ, ⟨h, k, e⟩, pψ, mψ⟩ := hψ
  obtain ⟨iφ, ⟨h', k', e'⟩, pφ, mφ⟩ := hφ
  have h₁ : ∀ t, φ.map.comp (Y''.incl.lift h') t ∈ ψ.domain := e' ▸ fun t => h (k' t)
  refine ⟨iψ.comp iφ, ⟨fun y => LocalHom.mem_domain_comp.2 ⟨h' y, h₁ y⟩, k.comp k', ?_⟩,
    (ψ.image_comp φ _).subset.trans ((ψ.image_mono pφ).trans pψ),
    (ψ.image_comp φ _).subset.trans ((ψ.image_mono mφ).trans mψ)⟩
  rw [LocalHom.comp_map_comp_lift ψ φ _ _ h' h₁, Hom.lift_congr e' _ fun t => h (k' t),
    ← Hom.lift_comp _ h, ← Hom.comp_assoc, e, Hom.comp_assoc]

theorem isMap_id (Y : LineObject S) : IsMap (.id S) Y Y (.ofHom (.id Y.total)) :=
  ⟨Y.isIsometry_id, ⟨fun _ => trivial, .id _, incl_comp_lift _ _⟩,
    (LocalHom.image_ofHom_id _).subset, (LocalHom.image_ofHom_id _).subset⟩

theorem isMap_flip (Y : LineObject S) : IsMap (parityHom S) Y Y (.ofHom (parityHom Y.total)) :=
  ⟨Y.toLineFamily.flip.isIsometry, ⟨fun _ => trivial, parityHom Y.core,
    (congrArg (parityHom Y.total).comp (incl_comp_lift Y.incl (U := ⊤) fun _ => trivial)).trans
      (comp_parityHom _).symm⟩,
    by rintro _ ⟨x, hx, rfl⟩; exact hx, by rintro _ ⟨x, hx, rfl⟩; exact hx⟩

/-- A map of objects over a morphism `f : S' → S` of parameter spaces: the germ along the core of an
isometry over `f` that is defined near the core, restricts to a morphism of the cores and sends each
side to the side of the same name.

See more: stolz-teichner-supersymmetric-field-theories p.32
See more: stolz-teichner-supersymmetric-field-theories p.21 -/
@[ext]
structure Map (f : Hom S' S) (Y' : LineObject S') (Y : LineObject S) where
  /-- The germ. -/
  germ : Germ (range Y'.incl) (range Y.incl)
  exists_isMap : ∃ φ, germ = Quot.mk _ φ ∧ IsMap f Y' Y φ.1

/-- The composite of two maps of objects. -/
def Map.comp {f : Hom S' S} {g : Hom S'' S'} {Y'' : LineObject S''} {Y' : LineObject S'}
    {Y : LineObject S} (ψ : Map f Y' Y) (φ : Map g Y'' Y') : Map (f.comp g) Y'' Y where
  germ := ψ.germ.comp φ.germ
  exists_isMap := by
    obtain ⟨χ, e, hχ⟩ := ψ.exists_isMap
    obtain ⟨ω, e', hω⟩ := φ.exists_isMap
    exact ⟨_, congrArg₂ Germ.comp e e', hχ.comp hω⟩

/-- The identity of an object. -/
def Map.id (Y : LineObject S) : Map (.id S) Y Y :=
  ⟨.id _, _, rfl, Y.isMap_id⟩

/-- The flip of an object, which changes the sign of odd functions. -/
def flip (Y : LineObject S) : Map (parityHom S) Y Y :=
  ⟨.flip _, _, rfl, Y.isMap_flip⟩

/-- A map of objects is fibrewise invertible: it maps the core over each parameter bijectively to
the core over the image of the parameter. -/
def Map.IsFibrewise {f : Hom S' S} {Y' : LineObject S'} {Y : LineObject S} (φ : Map f Y' Y) :
    Prop :=
  φ.germ.IsFibrewise Y'.proj Y.proj f

/-- The maps `φ` of `Y` and `φ'` of `Y'` to the object `Y''` make it their disjoint union: so is the
core. -/
def Map.IsUnion {Y Y' Y'' : LineObject S} (φ : Map (.id S) Y Y'') (φ' : Map (.id S) Y' Y'') :
    Prop :=
  Function.Bijective (Sum.elim φ.germ.toFun φ'.germ.toFun)

theorem disjoint_plus_core (Y : LineObject S) :
    Disjoint (Y.plus : Set Y.total.space) (range Y.incl) :=
  (disjoint_compl_left_iff_subset.2 subset_rfl).mono_left (Y.compl_core ▸ subset_union_left)

/-- If an open set does not meet the image of the positive side, it does not meet that of the
core. -/
theorem disjoint_image_core (Y : LineObject S) {M : Supermanifold.{u}} (φ : LocalHom Y.total M)
    {O : Set M.space} (hO : IsOpen O) (h : Disjoint (φ.image Y.plus) O) :
    Disjoint (φ.image (range Y.incl)) O := by
  rw [disjoint_left]
  rintro _ ⟨y, hy, rfl⟩ hyO
  obtain ⟨_, ⟨x, hx, rfl⟩, hxp⟩ := mem_closure_iff.1 (Y.core_subset_closure hy).1 _
    (φ.domain.2.isOpenMap_subtype_val _ (hO.preimage φ.map.toContinuousMap.continuous))
    ⟨y, hyO, rfl⟩
  exact disjoint_left.1 h ⟨x, hxp, rfl⟩ hx

/-- If an isometry sends the point `a` to the image of a point `y` of the core, then it sends points
near `a` to the images of points of the positive side near `y`. -/
theorem exists_mem_plus (Y : LineObject S) {Z : LineFamily S} {φ : LocalHom Y.total Z.total}
    (h : LineFamily.IsIsometry (.id S) Y.toLineFamily Z φ) {y a : φ.domain}
    (hy : y.1 ∈ range Y.incl) (e : φ.map a = φ.map y) {A B : Set φ.domain} (hA : IsOpen A)
    (hB : IsOpen B) (ha : a ∈ A) (hb : y ∈ B) :
    ∃ x ∈ B, x.1 ∈ Y.plus ∧ ∃ z ∈ A, φ.map z = φ.map x := by
  have hN : IsOpen (φ.map ⁻¹' (φ.map '' A) ∩ B) :=
    ((h.isOpenMap _ hA).preimage φ.map.toContinuousMap.continuous).inter hB
  obtain ⟨_, ⟨x, ⟨⟨z, hz, hzx⟩, hxB⟩, rfl⟩, hxp⟩ := mem_closure_iff.1
    (Y.core_subset_closure hy).1 _ (φ.domain.2.isOpenMap_subtype_val _ hN)
    ⟨y, ⟨⟨a, ha, e⟩, hb⟩, rfl⟩
  exact ⟨x, hxB, hxp, z, hz, hzx⟩

/-- An isometry that is injective on the positive side sends no point of the core to its image. -/
theorem disjoint_image_plus (Y : LineObject S) {Z : LineFamily S} {φ : LocalHom Y.total Z.total}
    (h : LineFamily.IsIsometry (.id S) Y.toLineFamily Z φ)
    (hφ : InjOn φ.map (Subtype.val ⁻¹' (Y.plus : Set Y.total.space))) :
    Disjoint (φ.image (range Y.incl)) (φ.image Y.plus) := by
  rw [disjoint_left]
  rintro _ ⟨y, hy, rfl⟩ ⟨a, ha, e⟩
  have hne : a ≠ y := by
    rintro rfl
    exact disjoint_left.1 Y.disjoint_plus_core ha hy
  obtain ⟨A, B, hA, hB, haA, hyB, hAB⟩ := t2_separation hne
  obtain ⟨x, hxB, hxp, z, hz, hzx⟩ := Y.exists_mem_plus h hy e
    (hA.inter (Y.plus.2.preimage continuous_subtype_val)) hB ⟨haA, ha⟩ hyB
  exact disjoint_left.1 hAB hz.1 (hφ hz.2 hxp hzx ▸ hxB)

end LineObject

/-- What remains of the supermanifold `M` of a bordism without the outer sides of its two ends,
which are mapped to it by `i₀` and `i₁`. -/
def LineBordism.remainder {Y₀ Y₁ : LineObject S} {M : Supermanifold.{u}} (i₀ : LocalHom Y₀.total M)
    (i₁ : LocalHom Y₁.total M) : Set M.space :=
  (i₀.image Y₀.plus ∪ i₁.image Y₁.minus)ᶜ

/-- A bordism of dimension `1|1` over `S` from the object `Y₀` to the object `Y₁`: a family of super
Euclidean manifolds and isometries to it, `source` and `target`, of neighbourhoods of the cores of
the two objects.  Each embeds the positive side in the complement of what `target` makes of the core
and the negative side.  The core of the bordism is what remains without the positive side of `Y₀`
and the negative side of `Y₁`.  It is proper over `S`, and its boundary consists of the cores of the
objects: with the outer sides of any neighbourhoods of these it contains a neighbourhood of itself.

See more: stolz-teichner-supersymmetric-field-theories p.32
See more: stolz-teichner-supersymmetric-field-theories p.21
See more: stolz-teichner-supersymmetric-field-theories p.22
See more: stolz-teichner-supersymmetric-field-theories p.36
See more: stolz-teichner-supersymmetric-field-theories p.27
See more: stolz-teichner-supersymmetric-field-theories p.46
Convention: two laws are added, without which bordisms cannot be glued as on p.22: the core has no boundary besides the cores of the objects (by p.22 it is an ordinary bordism between these, thickened at its boundary), and `source` and `target` are isometries on the minus sides too (as on p.36). -/
structure LineBordism (Y₀ Y₁ : LineObject S) : Type (u + 1) where
  /-- The family. -/
  family : LineFamily S
  /-- The map of a neighbourhood of the incoming core. -/
  source : LocalHom Y₀.total family.total
  /-- The map of a neighbourhood of the outgoing core. -/
  target : LocalHom Y₁.total family.total
  isIsometry_source : LineFamily.IsIsometry (.id S) Y₀.toLineFamily family source
  isIsometry_target : LineFamily.IsIsometry (.id S) Y₁.toLineFamily family target
  core_subset_source : range Y₀.incl ⊆ source.domain
  core_subset_target : range Y₁.incl ⊆ target.domain
  injOn_source : InjOn source.map (Subtype.val ⁻¹' (Y₀.plus : Set Y₀.total.space))
  injOn_target : InjOn target.map (Subtype.val ⁻¹' (Y₁.plus : Set Y₁.total.space))
  disjoint_source : Disjoint (source.image Y₀.plus) (target.image (Y₁.minus ∪ range Y₁.incl))
  disjoint_target : Disjoint (target.image Y₁.plus) (target.image (Y₁.minus ∪ range Y₁.incl))
  isProperMap_core : IsProperMap fun x : LineBordism.remainder source target => family.proj x.1
  isThickening : ∀ (V₀ : Opens Y₀.total.space) (V₁ : Opens Y₁.total.space), range Y₀.incl ⊆ V₀ →
    range Y₁.incl ⊆ V₁ → LineBordism.remainder source target ⊆ interior
      (LineBordism.remainder source target ∪ source.image (V₀ ∩ Y₀.plus) ∪
        target.image (V₁ ∩ Y₁.minus))

namespace LineBordism

variable {Y₀'' Y₁'' : LineObject S''} {Y₀' Y₁' : LineObject S'} {Y₀ Y₁ Y₂ : LineObject S}

/-- The core of a bordism: what remains without the outer sides of its ends. -/
def core (B : LineBordism Y₀ Y₁) : Set B.family.total.space :=
  remainder B.source B.target

theorem isOpen_image_minus (B : LineBordism Y₀ Y₁) : IsOpen (B.target.image Y₁.minus) :=
  B.isIsometry_target.isOpenMap _ (Y₁.minus.2.preimage continuous_subtype_val)

theorem image_source_core_subset (B : LineBordism Y₀ Y₁) :
    B.source.image (range Y₀.incl) ⊆ B.core := by
  refine disjoint_compl_right_iff_subset.1 ?_
  rw [core, remainder, compl_compl, disjoint_union_right]
  exact ⟨Y₀.disjoint_image_plus B.isIsometry_source B.injOn_source,
    Y₀.disjoint_image_core B.source B.isOpen_image_minus
      (B.disjoint_source.mono_right (B.target.image_mono subset_union_left))⟩

theorem image_target_core_subset (B : LineBordism Y₀ Y₁) :
    B.target.image (range Y₁.incl) ⊆ B.core := by
  refine disjoint_compl_right_iff_subset.1 ?_
  rw [core, remainder, compl_compl, disjoint_union_right]
  exact ⟨(B.disjoint_source.mono_right (B.target.image_mono subset_union_right)).symm,
    Y₁.disjoint_image_core B.target B.isOpen_image_minus
      (B.disjoint_target.mono_right (B.target.image_mono subset_union_left))⟩

/-- The germ of the map of the incoming object. -/
def incoming (B : LineBordism Y₀ Y₁) : Germ (range Y₀.incl) B.core :=
  Quot.mk _ ⟨B.source, B.core_subset_source, B.image_source_core_subset⟩

/-- The germ of the map of the outgoing object. -/
def outgoing (B : LineBordism Y₀ Y₁) : Germ (range Y₁.incl) B.core :=
  Quot.mk _ ⟨B.target, B.core_subset_target, B.image_target_core_subset⟩

theorem remainder_id (Y : LineObject S) :
    remainder (.ofHom (.id Y.total)) (.ofHom (.id Y.total)) = range Y.incl := by
  rw [remainder, LocalHom.image_ofHom_id, LocalHom.image_ofHom_id, ← Y.compl_core, compl_compl]

/-- The identity bordism of an object: the object itself with the identity isometries. -/
def _root_.Supermanifold.LineObject.refl (Y : LineObject S) : LineBordism Y Y where
  family := Y.toLineFamily
  source := .ofHom (.id Y.total)
  target := .ofHom (.id Y.total)
  isIsometry_source := Y.isIsometry_id
  isIsometry_target := Y.isIsometry_id
  core_subset_source := fun _ _ => trivial
  core_subset_target := fun _ _ => trivial
  injOn_source := Subtype.val_injective.injOn
  injOn_target := Subtype.val_injective.injOn
  disjoint_source := by
    rw [LocalHom.image_ofHom_id, LocalHom.image_ofHom_id, disjoint_union_right]
    exact ⟨Y.disjoint_sides, Y.disjoint_plus_core⟩
  disjoint_target := by
    rw [LocalHom.image_ofHom_id, LocalHom.image_ofHom_id, disjoint_union_right]
    exact ⟨Y.disjoint_sides, Y.disjoint_plus_core⟩
  isProperMap_core := by
    rw [remainder_id]
    let e := Y.isEmbedding_incl.1.toHomeomorph
    refine (congrArg IsProperMap (funext fun x => ?_)).mp
      (Y.isProperMap_core.comp e.symm.isProperMap)
    exact congrArg (fun x : range Y.incl => Y.proj x.1) (e.apply_symm_apply x)
  isThickening V₀ V₁ h₀ h₁ := by
    rw [remainder_id, LocalHom.image_ofHom_id, LocalHom.image_ofHom_id]
    refine (subset_inter h₀ h₁).trans (interior_maximal ?_ (V₀.2.inter V₁.2))
    intro x hx
    by_cases h : x ∈ range Y.incl
    · exact Or.inl (Or.inl h)
    · rcases Y.compl_core.subset h with h | h
      · exact Or.inl (Or.inr ⟨hx.1, h⟩)
      · exact Or.inr ⟨hx.2, h⟩

/-- A map of bordisms over a morphism `f : S' → S` of parameter spaces: maps over `f` of the sources
and of the targets and the germ along the core of an isometry over `f` of the families, compatible
with the maps of the ends to them.

See more: stolz-teichner-supersymmetric-field-theories p.32
See more: stolz-teichner-supersymmetric-field-theories p.22
See more: stolz-teichner-supersymmetric-field-theories p.27
See more: stolz-teichner-supersymmetric-field-theories p.46
Convention: the isometry of the families sends the core to the core, without which the germs could not be composed. -/
@[ext]
structure Map (f : Hom S' S) (B' : LineBordism Y₀' Y₁') (B : LineBordism Y₀ Y₁) where
  /-- The germ of the isometry of the families. -/
  onFamily : Germ B'.core B.core
  isIsometric : LineFamily.IsIsometricGerm f B'.family B.family onFamily
  /-- The map of the incoming objects. -/
  onSource : LineObject.Map f Y₀' Y₀
  /-- The map of the outgoing objects. -/
  onTarget : LineObject.Map f Y₁' Y₁
  incoming_comp : B.incoming.comp onSource.germ = onFamily.comp B'.incoming
  outgoing_comp : B.outgoing.comp onTarget.germ = onFamily.comp B'.outgoing

/-- The composite of two maps of bordisms. -/
def Map.comp {f : Hom S' S} {g : Hom S'' S'} {B'' : LineBordism Y₀'' Y₁''}
    {B' : LineBordism Y₀' Y₁'} {B : LineBordism Y₀ Y₁} (ψ : Map f B' B) (φ : Map g B'' B') :
    Map (f.comp g) B'' B where
  onFamily := ψ.onFamily.comp φ.onFamily
  isIsometric := ψ.isIsometric.comp φ.isIsometric
  onSource := ψ.onSource.comp φ.onSource
  onTarget := ψ.onTarget.comp φ.onTarget
  incoming_comp := by
    rw [LineObject.Map.comp, ← Germ.comp_assoc, ψ.incoming_comp, Germ.comp_assoc, φ.incoming_comp,
      Germ.comp_assoc]
  outgoing_comp := by
    rw [LineObject.Map.comp, ← Germ.comp_assoc, ψ.outgoing_comp, Germ.comp_assoc, φ.outgoing_comp,
      Germ.comp_assoc]

/-- The identity of a bordism. -/
def Map.id (B : LineBordism Y₀ Y₁) : Map (.id S) B B where
  onFamily := .id _
  isIsometric := ⟨_, rfl, B.family.isIsometry_id⟩
  onSource := .id Y₀
  onTarget := .id Y₁
  incoming_comp := (Germ.comp_id _).trans (Germ.id_comp _).symm
  outgoing_comp := (Germ.comp_id _).trans (Germ.id_comp _).symm

/-- The flip of a bordism, which changes the sign of odd functions. -/
def flip (B : LineBordism Y₀ Y₁) : Map (parityHom S) B B where
  onFamily := .flip _
  isIsometric := ⟨_, rfl, B.family.flip.isIsometry⟩
  onSource := Y₀.flip
  onTarget := Y₁.flip
  incoming_comp := B.incoming.comp_flip
  outgoing_comp := B.outgoing.comp_flip

/-- A map of bordisms is fibrewise invertible: it maps the cores of the bordism and of its ends
over each parameter bijectively to those over the image of the parameter. -/
def Map.IsFibrewise {f : Hom S' S} {B' : LineBordism Y₀' Y₁'} {B : LineBordism Y₀ Y₁}
    (φ : Map f B' B) : Prop :=
  φ.onSource.IsFibrewise ∧ φ.onTarget.IsFibrewise ∧
    φ.onFamily.IsFibrewise B'.family.proj B.family.proj f

/-- The maps `φ` of `B` and `φ'` of `B'` to the bordism `B''` make it their disjoint union: so are
the cores of the bordism and of its ends. -/
def Map.IsUnion {Z₀ Z₁ W₀ W₁ : LineObject S} {B : LineBordism Y₀ Y₁} {B' : LineBordism Z₀ Z₁}
    {B'' : LineBordism W₀ W₁} (φ : Map (.id S) B B'') (φ' : Map (.id S) B' B'') : Prop :=
  φ.onSource.IsUnion φ'.onSource ∧ φ.onTarget.IsUnion φ'.onTarget ∧
    Function.Bijective (Sum.elim φ.onFamily.toFun φ'.onFamily.toFun)

/-- The germs `g₁` and `g₂` glue the bordism `B`, from `Y₀` to `Y₂`, from the bordisms `B₁`, from
`Y₀` to `Y₁`, and `B₂`, from `Y₁` to `Y₂`: they are isometries of the families, carry the outer ends
to those of `B` and agree on the object `Y₁`, and the core of `B` is the disjoint union of the core
of `B₂` and the core of `B₁` without its outgoing boundary. -/
def IsGluing {B₁ : LineBordism Y₀ Y₁} {B₂ : LineBordism Y₁ Y₂} {B : LineBordism Y₀ Y₂}
    (g₁ : Germ B₁.core B.core) (g₂ : Germ B₂.core B.core) : Prop :=
  (LineFamily.IsIsometricGerm (.id S) B₁.family B.family g₁ ∧
    LineFamily.IsIsometricGerm (.id S) B₂.family B.family g₂) ∧
  (g₁.comp B₁.incoming = B.incoming ∧ g₂.comp B₂.outgoing = B.outgoing ∧
    g₁.comp B₁.outgoing = g₂.comp B₂.incoming) ∧
  Function.Bijective (Sum.elim (fun x : ((range B₁.outgoing.toFun)ᶜ : Set B₁.core) => g₁.toFun x.1)
    g₂.toFun)

theorem core_refl (Y : LineObject S) : Y.refl.core = range Y.incl :=
  remainder_id Y

theorem surjective_outgoing_refl (Y : LineObject S) : Function.Surjective Y.refl.outgoing.toFun :=
  fun x => ⟨⟨x.1, (core_refl Y).subset x.2⟩, rfl⟩

/-- A map of objects, as a map of their identity bordisms. -/
def Map.ofObject {f : Hom S' S} {Y' : LineObject S'} {Y : LineObject S}
    (φ : LineObject.Map f Y' Y) : Map f Y'.refl Y.refl where
  onFamily := ((Germ.ofSubset (core_refl Y).superset).comp φ.germ).comp
    (Germ.ofSubset (core_refl Y').subset)
  isIsometric := by
    obtain ⟨κ, e, hκ⟩ := φ.exists_isMap
    exact ⟨_, (congrArg (Germ.comp · _) ((congrArg (Germ.comp _) e).trans
      (Germ.ofSubset_comp_mk _ κ))).trans (Germ.mk_comp_ofSubset _ _), hκ.1⟩
  onSource := φ
  onTarget := φ
  incoming_comp := (((Germ.ofSubset (core_refl Y).superset).comp
    φ.germ).comp_ofSubset_comp_ofSubset (core_refl Y').superset _).symm
  outgoing_comp := (((Germ.ofSubset (core_refl Y).superset).comp
    φ.germ).comp_ofSubset_comp_ofSubset (core_refl Y').superset _).symm

theorem Map.isFibrewise_ofObject {f : Hom S' S} {Y' : LineObject S'} {Y : LineObject S}
    {φ : LineObject.Map f Y' Y} (hφ : φ.IsFibrewise) : (ofObject φ).IsFibrewise :=
  ⟨hφ, hφ, ((Germ.isFibrewise_ofSubset Y.proj (core_refl Y).superset (core_refl Y).subset).comp
    hφ).comp (Germ.isFibrewise_ofSubset Y'.proj (core_refl Y').subset (core_refl Y').superset)⟩

/-- A bordism is glued from the identity of its source and itself. -/
theorem isGluing_reflLeft (B : LineBordism Y₀ Y₁) :
    IsGluing (B₁ := Y₀.refl) (B := B) (B.incoming.comp (.ofSubset (core_refl Y₀).subset))
      (.id B.core) := by
  have h := B.incoming.comp_ofSubset_comp_ofSubset (core_refl Y₀).superset (core_refl Y₀).subset
  refine ⟨⟨⟨_, Germ.mk_comp_ofSubset _ (core_refl Y₀).subset, B.isIsometry_source⟩,
    ⟨_, rfl, B.family.isIsometry_id⟩⟩, ⟨h, Germ.id_comp _, h.trans (Germ.id_comp _).symm⟩, ?_⟩
  exact ⟨.sumElim (fun x => (x.2 (surjective_outgoing_refl Y₀ x.1)).elim) Function.injective_id
    fun x => (x.2 (surjective_outgoing_refl Y₀ x.1)).elim, fun x => ⟨.inr x, rfl⟩⟩

/-- The outgoing core is embedded in the core of a bordism. -/
theorem injective_outgoing (B : LineBordism Y₀ Y₁) : Function.Injective B.outgoing.toFun := by
  intro a y e
  by_contra hne
  let a' : B.target.domain := ⟨a, B.core_subset_target a.2⟩
  let y' : B.target.domain := ⟨y, B.core_subset_target y.2⟩
  have hne' : a' ≠ y' := fun h => hne (Subtype.ext (congrArg (fun z => z.1) h))
  obtain ⟨A, A', hA, hA', ha, hy, hAA'⟩ := t2_separation hne'
  obtain ⟨x, hxA', hxp, z, hzA, hz⟩ := Y₁.exists_mem_plus B.isIsometry_target y.2
    (congrArg Subtype.val e : B.target.map a' = B.target.map y') hA hA' ha hy
  by_cases hzp : z.1 ∈ Y₁.plus
  · exact disjoint_left.1 hAA' hzA (B.injOn_target hzp hxp hz ▸ hxA')
  · refine disjoint_left.1 B.disjoint_target ⟨x, hxp, rfl⟩ ⟨z, ?_, hz⟩
    by_cases hzc : z.1 ∈ range Y₁.incl
    · exact Or.inr hzc
    · exact Or.inl ((Y₁.compl_core.subset hzc).resolve_left hzp)

/-- A bordism is glued from itself and the identity of its target. -/
theorem isGluing_reflRight (B : LineBordism Y₀ Y₁) :
    IsGluing (B₂ := Y₁.refl) (B := B) (.id B.core)
      (B.outgoing.comp (.ofSubset (core_refl Y₁).subset)) := by
  have h := B.outgoing.comp_ofSubset_comp_ofSubset (core_refl Y₁).superset (core_refl Y₁).subset
  refine ⟨⟨⟨_, rfl, B.family.isIsometry_id⟩, ⟨_, Germ.mk_comp_ofSubset _ (core_refl Y₁).subset,
    B.isIsometry_target⟩⟩, ⟨Germ.id_comp _, h, (Germ.id_comp _).trans h.symm⟩, ?_⟩
  have h (x : Y₁.refl.core) : (B.outgoing.comp (.ofSubset (core_refl Y₁).subset)).toFun x =
      B.outgoing.toFun ⟨x.1, (core_refl Y₁).subset x.2⟩ := Germ.toFun_comp _ _ _
  refine ⟨.sumElim Subtype.val_injective (fun x y e => ?_) fun x y e => ?_, fun x => ?_⟩
  · exact Subtype.ext (congrArg (fun z => z.1)
      (B.injective_outgoing ((h x).symm.trans (e.trans (h y)))))
  · exact x.2 ⟨_, (h y).symm.trans e.symm⟩
  · by_cases hx : x ∈ range B.outgoing.toFun
    · obtain ⟨y, rfl⟩ := hx
      exact ⟨.inr ⟨y.1, (core_refl Y₁).superset y.2⟩, h _⟩
    · exact ⟨.inl ⟨x, hx⟩, rfl⟩

end LineBordism

end Supermanifold

end
