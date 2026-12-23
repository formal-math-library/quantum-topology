import Canon.Other.Proofs.Lemmas.FiniteGauge.PathClasses
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Sets.Opens

/-!
# Local systems given on a directed basis of open sets

Let `B` be a family of open sets of `X`, indexed by a preorder, that covers `X` and is directed
downwards at every point. A diagram `L` on the index set all of whose maps are isomorphisms extends
to a functor `T` on the fundamental groupoid: there are isomorphisms `L j ≅ T x` for `x ∈ B j`,
compatible with the maps of `L`, through which the transport along a path inside `B j` is the
identity. Such an extension is unique up to a unique isomorphism, and functorial in `L`.
-/

open CategoryTheory TopologicalSpace

noncomputable section

namespace Canon

universe v v' u u'

variable {X : Type*} [TopologicalSpace X] {J : Type*} [Preorder J] {C : Type u} [Category.{v} C]

/-- A family of open sets indexed by a preorder covers the space and is directed downwards at each
point. -/
structure IsDownDirectedCover (B : J → Opens X) : Prop where
  covers : ∀ x : X, ∃ j, x ∈ B j
  directed : ∀ ⦃i j : J⦄ ⦃x : X⦄, x ∈ B i → x ∈ B j → ∃ k, k ≤ i ∧ k ≤ j ∧ x ∈ B k

/-- A functor on the fundamental groupoid with compatible isomorphisms to the values of a diagram
on open sets, through which the transport inside each of these open sets is the identity. -/
structure LocalSystemExtension (B : J → Opens X) (L : J ⥤ C) where
  /-- the functor on the fundamental groupoid -/
  functor : FundamentalGroupoid X ⥤ C
  /-- the comparison at a point of one of the open sets -/
  germ : ∀ (j : J) (x : X), x ∈ B j → (L.obj j ≅ functor.obj ⟨x⟩)
  map_germ : ∀ {i j : J} (h : i ≤ j) (x : X) (hi : x ∈ B i) (hj : x ∈ B j),
    L.map (homOfLE h) ≫ (germ j x hj).hom = (germ i x hi).hom
  germ_map : ∀ (j : J) {x y : X} (p : Path x y) (hx : x ∈ B j) (hy : y ∈ B j),
    (∀ t, p t ∈ B j) →
      (germ j x hx).hom ≫ functor.map (X := ⟨x⟩) (Y := ⟨y⟩) (Path.Homotopic.Quotient.mk p) =
        (germ j y hy).hom

namespace LocalSystemExtension

attribute [reassoc] map_germ germ_map

variable {B : J → Opens X} {L L' L'' : J ⥤ C}

/-- A family of maps between two functors on the fundamental groupoid is natural if it commutes with
the transports along the paths inside the sets of an open cover. -/
def natTransOfLocal (hcov : ∀ x : X, ∃ j, x ∈ B j) {T T' : FundamentalGroupoid X ⥤ C}
    (app : ∀ x, T.obj x ⟶ T'.obj x)
    (h : ∀ (j : J) (x y : X) (p : Path x y), (∀ t, p t ∈ B j) →
      T.map (X := ⟨x⟩) (Y := ⟨y⟩) (Path.Homotopic.Quotient.mk p) ≫ app ⟨y⟩ =
        app ⟨x⟩ ≫ T'.map (X := ⟨x⟩) (Y := ⟨y⟩) (Path.Homotopic.Quotient.mk p)) :
    T ⟶ T' where
  app := app
  naturality {x y} γ := by
    refine PathClass.induction_of_local (U := fun j ↦ (B j : Set X)) (fun j ↦ (B j).isOpen) hcov
      (R := fun a b q ↦ T.map (X := ⟨a⟩) (Y := ⟨b⟩) q ≫ app ⟨b⟩ =
        app ⟨a⟩ ≫ T'.map (X := ⟨a⟩) (Y := ⟨b⟩) q) ?_ ?_ γ
    · intro a b c q q' hq hq'
      rw [show (q.trans q') = CategoryStruct.comp (obj := FundamentalGroupoid X)
          (X := ⟨a⟩) (Y := ⟨b⟩) (Z := ⟨c⟩) q q' from rfl, T.map_comp, T'.map_comp,
        Category.assoc, hq', ← Category.assoc, hq, Category.assoc]
    · exact fun j a b p hp ↦ h j a b p fun t ↦ hp ⟨t, rfl⟩

/-- Maps out of an extension which agree on all germs are equal. -/
theorem hom_ext (hcov : ∀ x : X, ∃ j, x ∈ B j) (E : LocalSystemExtension B L)
    {T : FundamentalGroupoid X ⥤ C} {α β : E.functor ⟶ T}
    (h : ∀ (j : J) (x : X) (hx : x ∈ B j),
      (E.germ j x hx).hom ≫ α.app ⟨x⟩ = (E.germ j x hx).hom ≫ β.app ⟨x⟩) : α = β := by
  ext ⟨x⟩
  obtain ⟨j, hj⟩ := hcov x
  exact (cancel_epi (E.germ j x hj).hom).mp (h j x hj)

variable (hB : IsDownDirectedCover B)

/-- The component at a point of the map of extensions given by a map of diagrams. -/
def mapHomApp (η : L ⟶ L') (E : LocalSystemExtension B L) (E' : LocalSystemExtension B L')
    (x : X) : E.functor.obj ⟨x⟩ ⟶ E'.functor.obj ⟨x⟩ :=
  (E.germ _ x (hB.covers x).choose_spec).inv ≫ η.app _ ≫
    (E'.germ _ x (hB.covers x).choose_spec).hom

/-- The component at a point of the map of extensions can be computed in any open set around the
point. -/
theorem germ_mapHomApp (η : L ⟶ L') (E : LocalSystemExtension B L)
    (E' : LocalSystemExtension B L') (j : J) (x : X) (hx : x ∈ B j) :
    (E.germ j x hx).hom ≫ mapHomApp hB η E E' x = η.app j ≫ (E'.germ j x hx).hom := by
  have key : ∀ (i : J) (hi : x ∈ B i) (k : J) (hki : k ≤ i) (hk : x ∈ B k),
      (E.germ i x hi).inv ≫ η.app i ≫ (E'.germ i x hi).hom =
        (E.germ k x hk).inv ≫ η.app k ≫ (E'.germ k x hk).hom := by
    intro i hi k hki hk
    rw [← E'.map_germ hki x hk hi, ← η.naturality_assoc, Iso.eq_inv_comp,
      ← E.map_germ hki x hk hi, Category.assoc, Iso.hom_inv_id_assoc]
  obtain ⟨k, hkj, hki, hk⟩ := hB.directed hx (hB.covers x).choose_spec
  rw [mapHomApp, key _ _ k hki hk, ← key j hx k hkj hk, Iso.hom_inv_id_assoc]

/-- The map of extensions given by a map of diagrams. -/
def mapHom (η : L ⟶ L') (E : LocalSystemExtension B L) (E' : LocalSystemExtension B L') :
    E.functor ⟶ E'.functor :=
  natTransOfLocal hB.covers (fun x ↦ mapHomApp hB η E E' x.as) fun j x y p hp ↦ by
    have hx : x ∈ B j := p.source ▸ hp 0
    have hy : y ∈ B j := p.target ▸ hp 1
    rw [← cancel_epi (E.germ j x hx).hom, E.germ_map_assoc j p hx hy hp,
      germ_mapHomApp hB η E E' j y hy, reassoc_of% germ_mapHomApp hB η E E' j x hx,
      E'.germ_map j p hx hy hp]

/-- The map of extensions restricts on germs to the map of diagrams. -/
@[reassoc]
theorem germ_mapHom (η : L ⟶ L') (E : LocalSystemExtension B L)
    (E' : LocalSystemExtension B L') (j : J) (x : X) (hx : x ∈ B j) :
    (E.germ j x hx).hom ≫ (mapHom hB η E E').app ⟨x⟩ = η.app j ≫ (E'.germ j x hx).hom :=
  germ_mapHomApp hB η E E' j x hx

/-- The identity of a diagram gives the identity of an extension. -/
theorem mapHom_id (E : LocalSystemExtension B L) : mapHom hB (𝟙 L) E E = 𝟙 _ :=
  hom_ext hB.covers E fun j x hx ↦ by simp [germ_mapHom]

/-- Maps of extensions compose as the maps of diagrams do. -/
theorem mapHom_comp (η : L ⟶ L') (η' : L' ⟶ L'') (E : LocalSystemExtension B L)
    (E' : LocalSystemExtension B L') (E'' : LocalSystemExtension B L'') :
    mapHom hB (η ≫ η') E E'' = mapHom hB η E E' ≫ mapHom hB η' E' E'' :=
  hom_ext hB.covers E fun j x hx ↦ by
    simp [germ_mapHom, germ_mapHom_assoc]

/-- An isomorphism of diagrams gives one of their extensions; for the identity, this is the
uniqueness of extensions. -/
@[simps]
def mapIso (η : L ≅ L') (E : LocalSystemExtension B L) (E' : LocalSystemExtension B L') :
    E.functor ≅ E'.functor where
  hom := mapHom hB η.hom E E'
  inv := mapHom hB η.inv E' E
  hom_inv_id := by rw [← mapHom_comp, η.hom_inv_id, mapHom_id]
  inv_hom_id := by rw [← mapHom_comp, η.inv_hom_id, mapHom_id]

/-- The composite of an extension with a functor. -/
@[simps]
def postcomp {D : Type u'} [Category.{v'} D] (E : LocalSystemExtension B L) (K : C ⥤ D) :
    LocalSystemExtension B (L ⋙ K) where
  functor := E.functor ⋙ K
  germ j x hx := K.mapIso (E.germ j x hx)
  map_germ h x hi hj := by simp [← Functor.map_comp, E.map_germ h x hi hj]
  germ_map j x y p hx hy hp := by simp [← Functor.map_comp, E.germ_map j p hx hy hp]

/-- The pullback of an extension along a continuous map that sends each set of a second family
into one of the first. -/
@[simps]
def comap {X' : Type*} [TopologicalSpace X'] {J' : Type*} [Preorder J'] (f : C(X', X))
    (φ : J' →o J) {B' : J' → Opens X'} (hf : ∀ j x, x ∈ B' j → f x ∈ B (φ j))
    (E : LocalSystemExtension B L) : LocalSystemExtension B' (φ.monotone.functor ⋙ L) where
  functor := FundamentalGroupoid.map f ⋙ E.functor
  germ j x hx := E.germ (φ j) (f x) (hf j x hx)
  map_germ h x hi hj := E.map_germ (φ.monotone h) (f x) (hf _ x hi) (hf _ x hj)
  germ_map j x y p hx hy hp := E.germ_map (φ j) (p.map f.continuous) (hf j x hx) (hf j y hy)
    fun t ↦ hf j _ (hp t)

/-! ### Construction of the extension -/

variable (L) [∀ {i j : J} (h : i ⟶ j), IsIso (L.map h)]

/-- A set of the cover around a point. -/
def index (x : X) : J :=
  (hB.covers x).choose

/-- The chosen set contains its point. -/
theorem mem_index (x : X) : x ∈ B (index hB x) :=
  (hB.covers x).choose_spec

/-- The comparison of the values of the diagram at two sets around a point. -/
def comparison {i j : J} {x : X} (hi : x ∈ B i) (hj : x ∈ B j) : L.obj i ≅ L.obj j :=
  (asIso (L.map (homOfLE (hB.directed hi hj).choose_spec.1))).symm ≪≫
    asIso (L.map (homOfLE (hB.directed hi hj).choose_spec.2.1))

/-- The comparison is computed at any smaller set around the point. -/
theorem map_comparison {i j k : J} {x : X} (hi : x ∈ B i) (hj : x ∈ B j) (hki : k ≤ i)
    (hkj : k ≤ j) (hk : x ∈ B k) :
    L.map (homOfLE hki) ≫ (comparison L hB hi hj).hom = L.map (homOfLE hkj) := by
  obtain ⟨h₁, h₂, h⟩ := (hB.directed hi hj).choose_spec
  obtain ⟨m, hmk, hm', -⟩ := hB.directed hk h
  rw [← cancel_epi (L.map (homOfLE hmk)), ← L.map_comp_assoc, ← L.map_comp,
    show homOfLE hmk ≫ homOfLE hki = homOfLE hm' ≫ homOfLE h₁ from Subsingleton.elim _ _,
    show homOfLE hmk ≫ homOfLE hkj = homOfLE hm' ≫ homOfLE h₂ from Subsingleton.elim _ _,
    L.map_comp, L.map_comp]
  simp [comparison]

/-- The stalk of the diagram at a point. -/
def stalk (x : X) : C :=
  L.obj (index hB x)

/-- The comparison of the value at a set around a point with the stalk. -/
def stalkIso {j : J} {x : X} (hx : x ∈ B j) : L.obj j ≅ stalk L hB x :=
  comparison L hB hx (mem_index hB x)

/-- The comparisons with the stalk are compatible with the maps of the diagram. -/
theorem map_stalkIso {i j : J} (h : i ≤ j) {x : X} (hi : x ∈ B i) (hj : x ∈ B j) :
    L.map (homOfLE h) ≫ (stalkIso L hB hj).hom = (stalkIso L hB hi).hom := by
  obtain ⟨k, hki, hk', hk⟩ := hB.directed hi (mem_index hB x)
  change _ ≫ (comparison L hB hj (mem_index hB x)).hom = (comparison L hB hi _).hom
  rw [← cancel_epi (L.map (homOfLE hki)), ← L.map_comp_assoc, homOfLE_comp,
    map_comparison L hB hj (mem_index hB x) (hki.trans h) hk' hk,
    map_comparison L hB hi (mem_index hB x) hki hk' hk]

/-- The comparison with the stalk, computed at a smaller set around the point. -/
theorem stalkIso_hom_eq {k j : J} (h : k ≤ j) {x : X} (hk : x ∈ B k) (hj : x ∈ B j) :
    (stalkIso L hB hj).hom = inv (L.map (homOfLE h)) ≫ (stalkIso L hB hk).hom := by
  rw [IsIso.eq_inv_comp, map_stalkIso]

variable (c : C)

/-- The total space of the maps from an object to the stalks. -/
def EtaleSpace : Type _ :=
  Σ x : X, c ⟶ stalk L hB x

/-- The projection of the total space. -/
def proj (e : EtaleSpace L hB c) : X :=
  e.1

/-- The section over a set given by a map to the value of the diagram there. -/
def etaleSection (j : J) (f : c ⟶ L.obj j) (x : B j) : EtaleSpace L hB c :=
  ⟨x.1, f ≫ (stalkIso L hB x.2).hom⟩

instance : TopologicalSpace (EtaleSpace L hB c) :=
  ⨆ (j : J) (f : c ⟶ L.obj j), TopologicalSpace.coinduced (etaleSection L hB c j f) inferInstance

/-- A set in the total space is open when its preimage under every section is. -/
theorem isOpen_iff {s : Set (EtaleSpace L hB c)} :
    IsOpen s ↔ ∀ (j : J) (f : c ⟶ L.obj j), IsOpen (etaleSection L hB c j f ⁻¹' s) := by
  simp only [isOpen_iSup_iff, isOpen_coinduced]

/-- The sections are continuous. -/
theorem continuous_etaleSection (j : J) (f : c ⟶ L.obj j) :
    Continuous (etaleSection L hB c j f) :=
  continuous_def.mpr fun _ hs ↦ (isOpen_iff L hB c).mp hs j f

/-- The projection of the total space is continuous. -/
theorem continuous_proj : Continuous (proj L hB c) :=
  continuous_def.mpr fun _ hs ↦
    (isOpen_iff L hB c).mpr fun _ _ ↦ hs.preimage continuous_subtype_val

/-- The image of a section is open. -/
theorem isOpen_range_etaleSection (j : J) (f : c ⟶ L.obj j) :
    IsOpen (Set.range (etaleSection L hB c j f)) := by
  refine (isOpen_iff L hB c).mpr fun i g ↦ isOpen_iff_forall_mem_open.mpr ?_
  rintro ⟨x, hi⟩ ⟨⟨y, hj⟩, h⟩
  obtain rfl : y = x := congrArg Sigma.fst h
  obtain ⟨k, hki, hkj, hk⟩ := hB.directed hi hj
  refine ⟨Subtype.val ⁻¹' ((B k : Set X) ∩ B j), ?_,
    ((B k).isOpen.inter (B j).isOpen).preimage continuous_subtype_val, ⟨hk, hj⟩⟩
  rintro ⟨z, hzi⟩ ⟨hzk, hzj⟩
  have hfg : f ≫ inv (L.map (homOfLE hkj)) = g ≫ inv (L.map (homOfLE hki)) := by
    have h' : f ≫ (stalkIso L hB hj).hom = g ≫ (stalkIso L hB hi).hom :=
      eq_of_heq (Sigma.mk.inj h).2
    rw [stalkIso_hom_eq L hB hkj hk hj, stalkIso_hom_eq L hB hki hk hi, ← Category.assoc,
      ← Category.assoc] at h'
    exact (cancel_mono _).mp h'
  refine ⟨⟨z, hzj⟩, Sigma.ext rfl (heq_of_eq ?_)⟩
  change f ≫ (stalkIso L hB hzj).hom = g ≫ (stalkIso L hB hzi).hom
  rw [stalkIso_hom_eq L hB hkj hzk hzj, stalkIso_hom_eq L hB hki hzk hzi, reassoc_of% hfg]

/-- The total space is a covering space. -/
theorem isCoveringMap_proj : IsCoveringMap (proj L hB c) := by
  intro x
  obtain ⟨j, hj⟩ := hB.covers x
  let _ : TopologicalSpace (c ⟶ L.obj j) := ⊥
  have : DiscreteTopology (c ⟶ L.obj j) := ⟨rfl⟩
  let H : proj L hB c ⁻¹' (B j : Set X) ≃ ↥(B j) × (c ⟶ L.obj j) :=
    { toFun e := (⟨e.1.1, e.2⟩, e.1.2 ≫ (stalkIso L hB (show e.1.1 ∈ B j from e.2)).inv)
      invFun q := ⟨etaleSection L hB c j q.2 q.1, q.1.2⟩
      left_inv e := by
        refine Subtype.ext (Sigma.ext rfl (heq_of_eq ?_))
        simp [etaleSection]
      right_inv q := Prod.ext rfl (by
        change ((etaleSection L hB c j q.2 q.1).2 ≫ _) = q.2
        simp [etaleSection]) }
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := (c ⟶ L.obj j))
    ⟨inferInstance, _, hj, (B j).isOpen, (B j).isOpen.preimage (continuous_proj L hB c),
      ⟨H, ?_, ?_⟩, fun _ ↦ rfl⟩
  · refine Continuous.prodMk (((continuous_proj L hB c).comp continuous_subtype_val).subtype_mk _)
      (continuous_discrete_rng.mpr fun f ↦ ?_)
    convert (isOpen_range_etaleSection L hB c j f).preimage continuous_subtype_val using 1
    ext ⟨⟨y, g⟩, hy⟩
    refine ⟨fun h ↦ ⟨⟨y, hy⟩, Sigma.ext rfl (heq_of_eq ?_)⟩, ?_⟩
    · rw [← show g ≫ (stalkIso L hB hy).inv = f from h]
      exact (Category.assoc _ _ _).trans
        ((congrArg (g ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id g))
    · rintro ⟨⟨z, hz⟩, hzg⟩
      obtain rfl : z = y := congrArg Sigma.fst hzg
      change g ≫ (stalkIso L hB hz).inv = f
      rw [← eq_of_heq (Sigma.mk.inj hzg).2]
      simp
  · refine continuous_prod_of_discrete_right.mpr fun f ↦ ?_
    exact (continuous_etaleSection L hB c j f).subtype_mk _

variable {x y z : X}

/-- The element of a fibre given by a map to the stalk. -/
def fiberMk (f : c ⟶ stalk L hB x) : proj L hB c ⁻¹' {x} :=
  ⟨⟨x, f⟩, rfl⟩

/-- The map to the stalk given by an element of a fibre. -/
def fiberVal (e : proj L hB c ⁻¹' {x}) : c ⟶ stalk L hB x :=
  e.1.2 ≫ eqToHom (congrArg (stalk L hB) e.2)

omit [∀ {i j : J} (h : i ⟶ j), IsIso (L.map h)] in
/-- A map to the stalk is the value of the fibre element it gives. -/
theorem fiberVal_mk (f : c ⟶ stalk L hB x) : fiberVal L hB c (fiberMk L hB c f) = f :=
  (congrArg (f ≫ ·) (eqToHom_refl _ _)).trans (Category.comp_id f)

omit [∀ {i j : J} (h : i ⟶ j), IsIso (L.map h)] in
/-- A fibre element is given by its value. -/
theorem fiberMk_val (e : proj L hB c ⁻¹' {x}) : fiberMk L hB c (fiberVal L hB c e) = e := by
  obtain ⟨⟨a, f⟩, h⟩ := e
  obtain rfl : a = x := h
  exact congrArg (fiberMk L hB c) (fiberVal_mk L hB c f)

/-- The transport of maps to the stalks along a path class. -/
def transport (γ : Path.Homotopic.Quotient x y) (f : c ⟶ stalk L hB x) : c ⟶ stalk L hB y :=
  fiberVal L hB c ((isCoveringMap_proj L hB c).monodromy γ (fiberMk L hB c f))

/-- Transport along a constant path is the identity. -/
theorem transport_refl (f : c ⟶ stalk L hB x) :
    transport L hB c (Path.Homotopic.Quotient.refl x) f = f := by
  rw [transport, (isCoveringMap_proj L hB c).monodromy_refl]
  exact fiberVal_mk L hB c f

/-- Transport along a composite is the composite of transports. -/
theorem transport_trans (γ : Path.Homotopic.Quotient x y) (γ' : Path.Homotopic.Quotient y z)
    (f : c ⟶ stalk L hB x) :
    transport L hB c (γ.trans γ') f = transport L hB c γ' (transport L hB c γ f) := by
  simp only [transport, fiberMk_val, IsCoveringMap.monodromy_trans_apply]

/-- Transport inside one of the open sets is the identity in terms of the comparisons. -/
theorem transport_mk {j : J} (p : Path x y) (hx : x ∈ B j) (hy : y ∈ B j)
    (hp : ∀ t, p t ∈ B j) (f : c ⟶ L.obj j) :
    transport L hB c (Path.Homotopic.Quotient.mk p) (f ≫ (stalkIso L hB hx).hom) =
      f ≫ (stalkIso L hB hy).hom := by
  let Γ : C(unitInterval, EtaleSpace L hB c) :=
    ⟨fun t ↦ etaleSection L hB c j f ⟨p t, hp t⟩,
      (continuous_etaleSection L hB c j f).comp (p.continuous.subtype_mk _)⟩
  have hends : ∀ a, ∀ ha : a ∈ B j, ∀ b, ∀ hb : b ∈ B j, a = b →
      etaleSection L hB c j f ⟨a, ha⟩ = etaleSection L hB c j f ⟨b, hb⟩ := by
    rintro a ha _ _ rfl
    rfl
  have hlift : Γ = (isCoveringMap_proj L hB c).liftPath p
      (⟨x, f ≫ (stalkIso L hB hx).hom⟩ : EtaleSpace L hB c) p.source :=
    ((isCoveringMap_proj L hB c).eq_liftPath_iff' _).mpr
      ⟨rfl, hends _ (hp 0) _ hx p.source⟩
  have : (isCoveringMap_proj L hB c).monodromy (Path.Homotopic.Quotient.mk p)
      (fiberMk L hB c (f ≫ (stalkIso L hB hx).hom)) =
        fiberMk L hB c (f ≫ (stalkIso L hB hy).hom) :=
    Subtype.ext ((congrArg (· 1) hlift).symm.trans (hends _ (hp 1) _ hy p.target))
  rw [transport, this, fiberVal_mk]

/-- Precomposition of maps to the stalks is continuous. -/
theorem continuous_precomp {c' : C} (g : c' ⟶ c) :
    Continuous (Y := EtaleSpace L hB c') fun e : EtaleSpace L hB c ↦
      (⟨e.1, g ≫ e.2⟩ : EtaleSpace L hB c') := by
  refine continuous_def.mpr fun s hs ↦ (isOpen_iff L hB c).mpr fun j f ↦ ?_
  convert (isOpen_iff L hB c').mp hs j (g ≫ f) using 1
  ext x
  change (⟨x.1, g ≫ f ≫ _⟩ : EtaleSpace L hB c') ∈ s ↔
    (⟨x.1, (g ≫ f) ≫ _⟩ : EtaleSpace L hB c') ∈ s
  rw [Category.assoc]

/-- Transport commutes with precomposition. -/
theorem transport_precomp {c' : C} (g : c' ⟶ c) (γ : Path.Homotopic.Quotient x y)
    (f : c ⟶ stalk L hB x) :
    transport L hB c' γ (g ≫ f) = g ≫ transport L hB c γ f := by
  induction γ using Path.Homotopic.Quotient.ind with | mk p =>
  let Φ : EtaleSpace L hB c → EtaleSpace L hB c' := fun e ↦ ⟨e.1, g ≫ e.2⟩
  let Γ := (isCoveringMap_proj L hB c).liftPath p (⟨x, f⟩ : EtaleSpace L hB c) p.source
  have hlift : (⟨Φ ∘ Γ, (continuous_precomp L hB c g).comp Γ.continuous⟩ :
      C(unitInterval, EtaleSpace L hB c')) = (isCoveringMap_proj L hB c').liftPath p
        (⟨x, g ≫ f⟩ : EtaleSpace L hB c') p.source :=
    ((isCoveringMap_proj L hB c').eq_liftPath_iff' _).mpr
      ⟨(isCoveringMap_proj L hB c).liftPath_lifts _ _ _,
        congrArg Φ ((isCoveringMap_proj L hB c).liftPath_zero _ _ _)⟩
  have hval : ∀ e : proj L hB c ⁻¹' {y},
      fiberVal L hB c' ⟨Φ e.1, e.2⟩ = g ≫ fiberVal L hB c e :=
    fun e ↦ Category.assoc _ _ _
  have : (isCoveringMap_proj L hB c').monodromy (Path.Homotopic.Quotient.mk p)
      (fiberMk L hB c' (g ≫ f)) = ⟨Φ ((isCoveringMap_proj L hB c).monodromy
        (Path.Homotopic.Quotient.mk p) (fiberMk L hB c f)).1,
          ((isCoveringMap_proj L hB c).monodromy _ (fiberMk L hB c f)).2⟩ :=
    Subtype.ext (congrArg (· 1) hlift).symm
  rw [transport, this, hval, transport]

/-- A diagram of isomorphisms on a directed cover extends to the fundamental groupoid. -/
def extend : LocalSystemExtension B L where
  functor :=
    { obj x := stalk L hB x.as
      map {x y} γ := transport L hB _ γ (𝟙 _)
      map_id x := transport_refl L hB _ _
      map_comp {x y z} γ γ' := by
        rw [show (γ ≫ γ' : x ⟶ z) = Path.Homotopic.Quotient.trans γ γ' from rfl, transport_trans,
          ← transport_precomp, Category.comp_id] }
  germ j x hx := stalkIso L hB hx
  map_germ h x hi hj := map_stalkIso L hB h hi hj
  germ_map j x y p hx hy hp := by
    change (stalkIso L hB hx).hom ≫ transport L hB _ _ (𝟙 _) = _
    rw [← transport_precomp, Category.comp_id, ← Category.id_comp (stalkIso L hB hx).hom,
      transport_mk L hB _ p hx hy hp, Category.id_comp]

end LocalSystemExtension

end Canon

end
