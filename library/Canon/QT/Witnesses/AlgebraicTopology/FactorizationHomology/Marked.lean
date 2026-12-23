import Canon.AlgebraicTopology.FactorizationHomology.Marked
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Topology.Connected.TotallyDisconnected

open CategoryTheory MonoidalCategory Limits Manifold Topology Finsupp
open scoped ContDiff

noncomputable section

/-- Euclidean `n`-space `ℝⁿ`. -/
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

namespace QT.Witnesses.AlgebraicTopology.FactorizationHomology.Marked

section Objects

open Classical in
/-- The plane `ℝ²` with the origin marked by the label `0` and `e₀ = (1, 0)` marked by the label
`1`: BZBJ's marked surface `(ℝ², {x₁, x₂})` with `x_i` labelled by the module `M_i`.
Catalogue: qt-con-category-of-marked-disks-disk2-s-mkd. -/
def twoMarkedPlane : MarkedMfld 2 (Fin 2) where
  toOrientedMfld := OrientedMfld.euclidean 2
  mark := fun x : 𝔼 2 =>
    if x = 0 then some 0 else if x = EuclideanSpace.single 0 1 then some 1 else none
  finite_mark := ((Set.finite_singleton (0 : 𝔼 2)).insert (EuclideanSpace.single 0 1)).subset
    fun x hx => by
      by_contra h
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
      exact hx (by simp [h.1, h.2])

/-- The standard orientation (`o ≡ 1`) of the half-plane `H = ℝ_{≥0} × ℝ`.
Catalogue: qt-con-category-of-disks-and-half-spaces-disk2-fr-or-bdry. -/
def halfPlaneOrientation : SmoothMfldBd.Orientation (SmoothMfldBd.halfSpace 2) :=
  (OrientedMfldBd.halfSpace 2).orientation

/-- The oriented half-plane `H = ℝ_{≥0} × ℝ`, an object of `Mfld_{or,bdry}` with nonempty
boundary.
Catalogue: qt-con-category-of-disks-and-half-spaces-disk2-fr-or-bdry. -/
def orientedHalfPlane : OrientedMfldBd 2 := ⟨SmoothMfldBd.halfSpace 2, halfPlaneOrientation⟩

end Objects

section Components

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The connected components `π₀ X`. -/
abbrev comps (X : Type) [TopologicalSpace X] : Type := ConnectedComponents X

/-- The map `π₀ X → π₀ Y` induced by a continuous map. -/
def cmap (f : X → Y) (hf : Continuous f) : comps X → comps Y := hf.connectedComponentsMap

theorem cmap_eq_id (f : X → X) (hf : Continuous f) (h : ∀ x, f x = x) : cmap f hf = id :=
  funext fun c => by
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
    exact congrArg ConnectedComponents.mk (h y)

theorem cmap_comp_eq (f : X → Y) (g : Y → Z) (h : X → Z) (hf : Continuous f)
    (hg : Continuous g) (hh : Continuous h) (e : ∀ x, h x = g (f x)) :
    cmap g hg ∘ cmap f hf = cmap h hh :=
  funext fun c => by
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
    exact congrArg ConnectedComponents.mk (e y).symm

/-- Pointwise joined maps induce the same map on components. -/
theorem cmap_eq_of_joined (f g : X → Y) (hf : Continuous f) (hg : Continuous g)
    (e : ∀ x, Joined (f x) (g x)) : cmap f hf = cmap g hg :=
  funext fun c => by
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
    exact ConnectedComponents.coe_eq_coe'.2 <| pathComponent_subset_component _ <|
      mem_pathComponent_iff.2 (e y).symm

/-- An embedding with clopen image is injective on components. -/
theorem mk_eq_of_isClopen {i : X → Z} (hi : IsEmbedding i) (hc : IsClopen (Set.range i)) {a b : X}
    (h : ConnectedComponents.mk (i a) = ConnectedComponents.mk (i b)) :
    ConnectedComponents.mk a = ConnectedComponents.mk b := by
  rw [ConnectedComponents.coe_eq_coe'] at h ⊢
  have hC : connectedComponent (i b) ⊆ Set.range i :=
    hc.connectedComponent_subset (Set.mem_range_self b)
  have hpre : IsPreconnected (i ⁻¹' connectedComponent (i b)) := by
    rw [← hi.isInducing.isPreconnected_image, Set.image_preimage_eq_of_subset hC]
    exact isPreconnected_connectedComponent
  exact hpre.subset_connectedComponent (mem_connectedComponent : i b ∈ _) h

/-- A disjoint open cover `X ⊔ Y → Z` by two open embeddings induces `π₀ X ⊔ π₀ Y ≃ π₀ Z`. -/
theorem cmap_bijective (i : X → Z) (j : Y → Z) (hi : IsOpenEmbedding i) (hj : IsOpenEmbedding j)
    (hd : Disjoint (Set.range i) (Set.range j)) (hu : Set.range i ∪ Set.range j = Set.univ) :
    Function.Bijective (Sum.elim (cmap i hi.continuous) (cmap j hj.continuous)) := by
  have hci : (Set.range j)ᶜ = Set.range i := Set.ext fun z =>
    ⟨fun hz => (Set.eq_univ_iff_forall.1 hu z).resolve_right hz,
      fun hz hj => Set.disjoint_left.1 hd hz hj⟩
  have hcj : (Set.range i)ᶜ = Set.range j := by rw [← hci, compl_compl]
  have hIi : IsClopen (Set.range i) := ⟨hci ▸ hj.isOpen_range.isClosed_compl, hi.isOpen_range⟩
  have hIj : IsClopen (Set.range j) := ⟨hcj ▸ hi.isOpen_range.isClosed_compl, hj.isOpen_range⟩
  have hsep (a : X) (b : Y) :
      ConnectedComponents.mk (i a) ≠ ConnectedComponents.mk (j b) := fun h => by
    rw [ConnectedComponents.coe_eq_coe] at h
    have hb : j b ∈ connectedComponent (i a) := h ▸ mem_connectedComponent
    exact Set.disjoint_left.1 hd (hIi.connectedComponent_subset (Set.mem_range_self a) hb)
      (Set.mem_range_self b)
  refine ⟨fun p q hpq => ?_, fun c => ?_⟩
  · rcases p with p | p <;> rcases q with q | q <;>
      obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe p <;>
      obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe q
    · exact congrArg Sum.inl (mk_eq_of_isClopen hi.isEmbedding hIi hpq)
    · exact absurd hpq (hsep a b)
    · exact absurd hpq.symm (hsep b a)
    · exact congrArg Sum.inr (mk_eq_of_isClopen hj.isEmbedding hIj hpq)
  · obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
    rcases Set.eq_univ_iff_forall.1 hu z with ⟨a, rfl⟩ | ⟨b, rfl⟩
    exacts [⟨Sum.inl (ConnectedComponents.mk a), rfl⟩, ⟨Sum.inr (ConnectedComponents.mk b), rfl⟩]

end Components

section Push

variable {P Q R S T : Type}

/-- The product `ℕ^{(P)} × ℕ^{(Q)} → ℕ^{(R)}` pushing forward along `ci`, `cj` and adding. -/
def pmul (ci : P → R) (cj : Q → R) (p : (P →₀ ℕ) × (Q →₀ ℕ)) : R →₀ ℕ :=
  mapDomain ci p.1 + mapDomain cj p.2

theorem pmul_bijective (ci : P → R) (cj : Q → R) (h : Function.Bijective (Sum.elim ci cj)) :
    Function.Bijective (pmul ci cj) := by
  let e := sumFinsuppEquivProdFinsupp.symm.trans
    (equivCongrLeft (M := ℕ) (Equiv.ofBijective _ h))
  have key : pmul ci cj = e := funext fun p => by
    change _ = equivCongrLeft _ (sumElim p.1 p.2)
    rw [equivCongrLeft_apply, equivMapDomain_eq_mapDomain, sumElim_eq_add, mapDomain_add,
      ← mapDomain_comp, ← mapDomain_comp]
    rfl
  rw [key]
  exact e.bijective

theorem pmul_natural {P' Q' R' : Type} (ci : P → R) (cj : Q → R) (ci' : P' → R') (cj' : Q' → R')
    (cf : P → P') (cg : Q → Q') (ck : R → R') (hi : ci' ∘ cf = ck ∘ ci)
    (hj : cj' ∘ cg = ck ∘ cj) (p : (P →₀ ℕ) × (Q →₀ ℕ)) :
    pmul ci' cj' (mapDomain cf p.1, mapDomain cg p.2) = mapDomain ck (pmul ci cj p) := by
  simp only [pmul, mapDomain_add, ← mapDomain_comp, hi, hj]

theorem pmul_comm (ci : P → R) (cj : Q → R) (p : (P →₀ ℕ) × (Q →₀ ℕ)) :
    pmul cj ci (p.2, p.1) = pmul ci cj p :=
  add_comm _ _

theorem pmul_assoc {V V' : Type} (ca : P → V) (cb : Q → V) (cw : V → T) (ck : R → T)
    (cc : Q → V') (cd : R → V') (ci : P → T) (cw' : V' → T) (ha : cw ∘ ca = ci)
    (hb : cw ∘ cb = cw' ∘ cc) (hd : cw' ∘ cd = ck) (p : ((P →₀ ℕ) × (Q →₀ ℕ)) × (R →₀ ℕ)) :
    pmul cw ck (pmul ca cb p.1, p.2) = pmul ci cw' (p.1.1, pmul cc cd (p.1.2, p.2)) := by
  simp only [pmul, mapDomain_add, ← mapDomain_comp, ha, hb, ← hd, add_assoc]

theorem pmul_zero_left (ce : P → R) (p : PUnit × (R →₀ ℕ)) :
    pmul ce id ((0 : P →₀ ℕ), p.2) = p.2 := by
  simp only [pmul, mapDomain_zero, zero_add, mapDomain_id]

end Push

section Eval

variable {n : ℕ}

/-- Evaluation at a point is continuous on `Emb^or(M, N)` for the weak `C^∞` topology. -/
theorem continuous_eval {M N : OrientedMfld n} (x : M.carrier) :
    Continuous fun f : M ⟶ N => f.1 x := by
  refine continuous_def.2 fun V hV => isOpen_iff_mem_nhds.2 fun f hf => ?_
  let e := chartAt (𝔼 n) x
  let e' := chartAt (𝔼 n) (f.1 x)
  have hW : IsOpen (e'.target ∩ e'.symm ⁻¹' V) := e'.isOpen_inter_preimage_symm hV
  have hy : e' (f.1 x) ∈ e'.target ∩ e'.symm ⁻¹' V :=
    ⟨e'.map_source (mem_chart_source _ _), by
      simp only [Set.mem_preimage, e'.left_inv (mem_chart_source _ _)]; exact hf⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hW _ hy
  let S : Set (M.carrier → N.carrier) := {g | Set.MapsTo g {x} e'.source ∧
    ∀ y ∈ ({x} : Set M.carrier), ∀ k ≤ 0,
      ‖iteratedFDeriv ℝ k (e' ∘ g ∘ e.symm) (e y) -
        iteratedFDeriv ℝ k (e' ∘ f.1 ∘ e.symm) (e y)‖ < ε}
  have hS : IsOpen[SmoothMfld.smoothCompactOpen M.toSmoothMfld N.toSmoothMfld] S :=
    TopologicalSpace.isOpen_generateFrom_of_mem ⟨f.1, e, e', {x}, 0, ε,
      f.1.2.2.contMDiff, chart_mem_atlas _ _, chart_mem_atlas _ _, isCompact_singleton,
      Set.singleton_subset_iff.2 (mem_chart_source _ _),
      fun y hy => by rw [Set.mem_singleton_iff.1 hy]; exact mem_chart_source _ _, hε, rfl⟩
  have hfS : ⇑f.1 ∈ S :=
    ⟨fun y hy => by rw [Set.mem_singleton_iff.1 hy]; exact mem_chart_source _ _,
      fun _ _ _ _ => by rw [sub_self, norm_zero]; exact hε⟩
  have hO : IsOpen ((fun f : M ⟶ N => ⇑f.1) ⁻¹' S) := ⟨S, hS, rfl⟩
  refine Filter.mem_of_superset (hO.mem_nhds hfS) fun g hg => ?_
  obtain ⟨hg1, hg2⟩ := hg
  have hgx : g.1 x ∈ e'.source := hg1 rfl
  have h0 := hg2 x rfl 0 le_rfl
  have hex : e.symm (e x) = x := e.left_inv (mem_chart_source _ _)
  rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp] at h0
  simp only [Function.comp_apply, hex, ← map_sub, LinearIsometryEquiv.norm_map] at h0
  have hb : e' (g.1 x) ∈ Metric.ball (e' (f.1 x)) ε := by
    rw [Metric.mem_ball, dist_eq_norm]; exact h0
  have h := (hball hb).2
  simp only [Set.mem_preimage, e'.left_inv hgx] at h
  exact h

/-- The map on components of an oriented embedding. -/
def ocm {M N : OrientedMfld n} (f : M ⟶ N) : comps M.carrier → comps N.carrier :=
  cmap (⇑f.1) f.1.2.1.continuous

theorem ocm_comp {M N P : OrientedMfld n} (f : M ⟶ N) (g : N ⟶ P) :
    ocm g ∘ ocm f = ocm (f ≫ g) :=
  cmap_comp_eq _ _ _ _ _ _ fun _ => rfl

theorem ocm_id (M : OrientedMfld n) : ocm (𝟙 M) = id :=
  cmap_eq_id _ _ fun _ => rfl

end Eval

section DiscAlg

variable (n : ℕ)

/-- `U ↦ ℕ^{(π₀ U)}` on `Disc_n`, an embedding acting by pushing forward. -/
def discFunctor : (OrientedMfld.IsDiscUnion (n := n)).FullSubcategory ⥤ Type where
  obj X := comps X.obj.carrier →₀ ℕ
  map f := TypeCat.ofHom (mapDomain (ocm f.hom))
  map_id X := ConcreteCategory.hom_ext _ _ fun a => by
    change mapDomain (ocm (𝟙 X.obj)) a = a
    rw [ocm_id, mapDomain_id]
  map_comp f g := ConcreteCategory.hom_ext _ _ fun a => by
    change mapDomain (ocm (f.hom ≫ g.hom)) a = mapDomain (ocm g.hom) (mapDomain (ocm f.hom) a)
    rw [← ocm_comp, mapDomain_comp]

/-- The commutative monoid `(ℕ, +)` as an `E_n`-algebra in `(Type, ×)`: `U ↦ ℕ^{(π₀ U)}`. -/
def natEnAlgebra :
    IsotopyDiscAlgebra (OrientedMfld.IsDiscUnion.ι ⋙ OrientedMfld.toSmooth n) Type where
  toFunctor := discFunctor n
  isotopy {X Y f g} h := ConcreteCategory.hom_ext _ _ fun a => by
    change mapDomain (ocm f.hom) a = mapDomain (ocm g.hom) a
    exact congrArg (fun c => mapDomain c a) (cmap_eq_of_joined (⇑f.hom.1) (⇑g.hom.1) _ _ fun x =>
      h.map ((continuous_eval (M := X.obj) (N := Y.obj) x).comp continuous_induced_dom))
  unit X _ := TypeCat.ofHom fun _ => (0 : comps X.obj.carrier →₀ ℕ)
  isIso_unit X hX := (isIso_iff_bijective _).2 ⟨fun _ _ _ => rfl, fun a => ⟨PUnit.unit,
    Finsupp.ext fun c => by
      obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
      exact (hX.false y).elim⟩⟩
  mul i j _ := TypeCat.ofHom (pmul (ocm i.hom) (ocm j.hom))
  isIso_mul i j h := (isIso_iff_bijective _).2 (pmul_bijective _ _
    (cmap_bijective _ _ i.hom.1.2.1 j.hom.1.2.1 h.1 h.2))
  mul_natural i j i' j' _ _ f g k hi hj := ConcreteCategory.hom_ext _ _ fun p =>
    pmul_natural _ _ _ _ _ _ _ (by rw [ocm_comp, ocm_comp, ← InducedCategory.comp_hom,
      ← InducedCategory.comp_hom, hi]) (by rw [ocm_comp, ocm_comp, ← InducedCategory.comp_hom,
      ← InducedCategory.comp_hom, hj]) p
  mul_comm i j _ _ := ConcreteCategory.hom_ext _ _ fun p => pmul_comm _ _ p
  mul_assoc a b w k c d i w' _ _ _ _ ha hb hd := ConcreteCategory.hom_ext _ _ fun p =>
    pmul_assoc _ _ _ _ _ _ _ _
      (by rw [ocm_comp, ← InducedCategory.comp_hom, ha])
      (by rw [ocm_comp, ocm_comp, ← InducedCategory.comp_hom, ← InducedCategory.comp_hom, hb])
      (by rw [ocm_comp, ← InducedCategory.comp_hom, hd]) p
  unit_mul {X Z} e _ _ := ConcreteCategory.hom_ext _ _ fun p => by
    change pmul (ocm e.hom) (ocm (𝟙 Z.obj)) (0, p.2) = p.2
    rw [ocm_id]
    exact pmul_zero_left _ p

end DiscAlg

section BdAlg

variable (n : ℕ) [NeZero n]

/-- The map on components of an embedding of manifolds with boundary. -/
def bcm {X Y : BdDisc n} (f : X ⟶ Y) : comps X.obj.carrier → comps Y.obj.carrier :=
  cmap f.hom.1.1 f.hom.1.2.1.continuous

variable {n}

theorem bcm_comp {X Y Z : BdDisc n} (f : X ⟶ Y) (g : Y ⟶ Z) : bcm n g ∘ bcm n f = bcm n (f ≫ g) :=
  cmap_comp_eq _ _ _ _ _ _ fun _ => rfl

theorem bcm_id (X : BdDisc n) : bcm n (𝟙 X) = id :=
  cmap_eq_id _ _ fun _ => rfl

variable (n)

/-- `U ↦ ℕ^{(π₀ U)}` on `Disk_{or,bdry}`, an embedding acting by pushing forward. -/
def bdFunctor : BdDisc n ⥤ Type where
  obj X := comps X.obj.carrier →₀ ℕ
  map f := TypeCat.ofHom (mapDomain (bcm n f))
  map_id X := ConcreteCategory.hom_ext _ _ fun a => by
    change mapDomain (bcm n (𝟙 X)) a = a
    rw [bcm_id, mapDomain_id]
  map_comp f g := ConcreteCategory.hom_ext _ _ fun a => by
    change mapDomain (bcm n (f ≫ g)) a = mapDomain (bcm n g) (mapDomain (bcm n f) a)
    rw [← bcm_comp, mapDomain_comp]

/-- The commutative monoid `(ℕ, +)` as a `Disk_{or,bdry}`-algebra in `(Type, ×)`. -/
def natBdAlgebraOf : BdDiscAlgebra Type n where
  toFunctor := bdFunctor n
  isotopy {X Y f g} h := ConcreteCategory.hom_ext _ _ fun a => by
    change mapDomain (bcm n f) a = mapDomain (bcm n g) a
    exact congrArg (fun c => mapDomain c a) (cmap_eq_of_joined f.hom.1.1 g.hom.1.1 _ _ fun x =>
      h.map ((continuous_eval_const (F := C(X.obj.carrier, Y.obj.carrier)) x).comp
        (continuous_induced_dom.comp continuous_induced_dom)))
  unit X _ := TypeCat.ofHom fun _ => (0 : comps X.obj.carrier →₀ ℕ)
  isIso_unit X hX := (isIso_iff_bijective _).2 ⟨fun _ _ _ => rfl, fun a => ⟨PUnit.unit,
    Finsupp.ext fun c => by
      obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
      exact (hX.false y).elim⟩⟩
  mul i j _ := TypeCat.ofHom (pmul (bcm n i) (bcm n j))
  isIso_mul i j h := (isIso_iff_bijective _).2 (pmul_bijective _ _
    (cmap_bijective _ _ i.hom.1.2.1 j.hom.1.2.1 h.1 h.2))
  mul_natural i j i' j' _ _ f g k hi hj := ConcreteCategory.hom_ext _ _ fun p =>
    pmul_natural _ _ _ _ _ _ _ (by rw [bcm_comp, bcm_comp, hi])
      (by rw [bcm_comp, bcm_comp, hj]) p
  mul_comm i j _ _ := ConcreteCategory.hom_ext _ _ fun p => pmul_comm _ _ p
  mul_assoc a b w k c d i w' _ _ _ _ ha hb hd := ConcreteCategory.hom_ext _ _ fun p =>
    pmul_assoc _ _ _ _ _ _ _ _ (by rw [bcm_comp, ha]) (by rw [bcm_comp, bcm_comp, hb])
      (by rw [bcm_comp, hd]) p
  unit_mul {X Z} e _ _ := ConcreteCategory.hom_ext _ _ fun p => by
    change pmul (bcm n e) (bcm n (𝟙 Z)) (0, p.2) = p.2
    rw [bcm_id]
    exact pmul_zero_left _ p

end BdAlg

section MarkedAlg

variable (n : ℕ) (L : Type)

/-- `U ↦ ℕ^{(π₀ U)}` on `Disk_{or,mkd}`, a marked embedding acting by pushing forward. -/
def markedFunctor : MarkedDisc n L ⥤ Type where
  obj X := comps X.obj.carrier →₀ ℕ
  map f := TypeCat.ofHom (mapDomain (ocm f.hom.1))
  map_id X := ConcreteCategory.hom_ext _ _ fun a => by
    change mapDomain (ocm (𝟙 X.obj.toOrientedMfld)) a = a
    rw [ocm_id, mapDomain_id]
  map_comp f g := ConcreteCategory.hom_ext _ _ fun a => by
    change mapDomain (ocm (f.hom.1 ≫ g.hom.1)) a =
      mapDomain (ocm g.hom.1) (mapDomain (ocm f.hom.1) a)
    rw [← ocm_comp, mapDomain_comp]

/-- The commutative monoid `(ℕ, +)` with its regular module at every marked point, as a
`Disk_{or,mkd}`-algebra in `(Type, ×)`. -/
def natMarkedAlgebraOf : MarkedDiscAlgebra Type n L where
  toFunctor := markedFunctor n L
  isotopy {X Y f g} h := ConcreteCategory.hom_ext _ _ fun a => by
    change mapDomain (ocm f.hom.1) a = mapDomain (ocm g.hom.1) a
    exact congrArg (fun c => mapDomain c a) (cmap_eq_of_joined (⇑f.hom.1.1) (⇑g.hom.1.1) _ _
      fun x => h.map
        ((continuous_eval (M := X.obj.toOrientedMfld) (N := Y.obj.toOrientedMfld) x).comp
          (continuous_induced_dom.comp continuous_induced_dom)))
  unit X _ := TypeCat.ofHom fun _ => (0 : comps X.obj.carrier →₀ ℕ)
  isIso_unit X hX := (isIso_iff_bijective _).2 ⟨fun _ _ _ => rfl, fun a => ⟨PUnit.unit,
    Finsupp.ext fun c => by
      obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
      exact (hX.false y).elim⟩⟩
  mul i j _ := TypeCat.ofHom (pmul (ocm i) (ocm j))
  isIso_mul i j h := (isIso_iff_bijective _).2 (pmul_bijective _ _
    (cmap_bijective _ _ i.1.2.1 j.1.2.1 h.2.2.1 h.2.2.2))
  mul_natural i j i' j' _ _ f g k hi hj := ConcreteCategory.hom_ext _ _ fun p =>
    pmul_natural _ _ _ _ _ _ _ (by rw [ocm_comp, ocm_comp, hi])
      (by rw [ocm_comp, ocm_comp, hj]) p
  mul_comm i j _ _ := ConcreteCategory.hom_ext _ _ fun p => pmul_comm _ _ p
  mul_assoc a b w k c d i w' _ _ _ _ ha hb hd := ConcreteCategory.hom_ext _ _ fun p =>
    pmul_assoc _ _ _ _ _ _ _ _ (by rw [ocm_comp, ha]) (by rw [ocm_comp, ocm_comp, hb])
      (by rw [ocm_comp, hd]) p
  unit_mul {X Z} e _ _ := ConcreteCategory.hom_ext _ _ fun p => by
    change pmul (ocm e) (ocm (𝟙 Z.obj.toOrientedMfld)) (0, p.2) = p.2
    rw [ocm_id]
    exact pmul_zero_left _ p

end MarkedAlg

section Swiss

/-- The monoid `(ℕ, +)` as a monoid object of `(Type, ×)`. -/
instance natMonObj : MonObj ℕ where
  one := TypeCat.ofHom fun _ => 0
  mul := TypeCat.ofHom fun p : ℕ × ℕ => p.1 + p.2
  one_mul := ConcreteCategory.hom_ext _ _ fun p => zero_add p.2
  mul_one := ConcreteCategory.hom_ext _ _ fun p => add_zero p.1
  mul_assoc := ConcreteCategory.hom_ext _ _ fun p => add_assoc p.1.1 p.1.2 p.2

/-- The total count `ℕ^{(P)} → ℕ`. -/
def total {P : Type} (a : P →₀ ℕ) : ℕ := a.sum fun _ k => k

theorem total_mapDomain {P Q : Type} (f : P → Q) (a : P →₀ ℕ) : total (mapDomain f a) = total a :=
  sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl

theorem total_add {P : Type} (a b : P →₀ ℕ) : total (a + b) = total a + total b :=
  sum_add_index' (fun _ => rfl) fun _ _ _ => rfl

end Swiss

section Models

/-- The commutative monoid `(ℕ, +)` as a `Disk_{or,bdry}`-algebra in `(Type, ×)` on surfaces:
`U ↦ ℕ^{(π₀ U)}`, presenting the pair `(A, B) = (ℕ, ℕ)` (`F(ℝ²) = F(H) = ℕ`,
`F(ℝ² ⊔ H) = ℕ²`), an embedding adding over the components that merge.
Catalogue: qt-con-factorization-homology-of-a-surface-with-boundary-s-s-a-b. -/
def natBdAlgebra : BdDiscAlgebra Type 2 := natBdAlgebraOf 2

/-- The commutative monoid `(ℕ, +)` as a `Disk_{or,mkd}`-algebra in `(Type, ×)` on surfaces with
points labelled in `Fin 2`: `U ↦ ℕ^{(π₀ U)}`, the pair `(A, M)` with `A = ℕ` and both modules
`M₀ = M₁ = ℕ` regular (`G(R²_0) = ℕ`, `G(R²_0 ⊔ ℝ²) = ℕ²`).
Catalogue: qt-def-factorization-homology-of-a-marked-manifold. -/
def natMarkedAlgebra : MarkedDiscAlgebra Type 2 (Fin 2) := natMarkedAlgebraOf 2 (Fin 2)

/-- The commutative `E₂`-algebra `A = ℕ^{(π₀ -)}` acting centrally on the boundary algebra
`B = (ℕ, +)` through `z = ` the total count (`A(ℝ²) = ℕ → ℕ` the identity up to `π₀ ℝ² = *`): a
commutative algebra is an algebra over itself.
Catalogue: qt-def-swiss-cheese-algebra. -/
def natSwissCheese : SwissCheeseAlgebra Type where
  A := natEnAlgebra 2
  B := ℕ
  z := TypeCat.ofHom fun a : comps (Disc.euclidean 2).obj.carrier →₀ ℕ => total a
  z_one E _ e := ConcreteCategory.hom_ext _ _ fun _ => by
    change total (mapDomain (ocm e.hom) 0) = 0
    rw [mapDomain_zero]; rfl
  z_mul V i j _ w := ConcreteCategory.hom_ext _ _ fun p => by
    change total p.1 + total p.2 = total (mapDomain (ocm w.hom)
      (mapDomain (ocm i.hom) p.1 + mapDomain (ocm j.hom) p.2))
    rw [total_mapDomain, total_add]
    exact congrArg₂ (· + ·) (total_mapDomain _ _).symm (total_mapDomain _ _).symm
  z_central := ConcreteCategory.hom_ext _ _ fun p => add_comm _ _

end Models

end QT.Witnesses.AlgebraicTopology.FactorizationHomology.Marked

end

