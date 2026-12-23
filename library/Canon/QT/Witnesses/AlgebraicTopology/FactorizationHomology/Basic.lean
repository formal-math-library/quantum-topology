import Canon.AlgebraicTopology.FactorizationHomology.Basic
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Topology.Connected.TotallyDisconnected


open CategoryTheory MonoidalCategory Limits Manifold Topology OrientedMfld Finsupp
open scoped ContDiff

noncomputable section

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

namespace QT.Witnesses.AlgebraicTopology.FactorizationHomology.Basic

section Plane

def planeOrientation : SmoothMfld.Orientation (SmoothMfld.euclidean 2) :=
  (OrientedMfld.euclidean 2).orientation

def orientedPlane : OrientedMfld 2 := ⟨SmoothMfld.euclidean 2, planeOrientation⟩

end Plane

section Components

variable {n : ℕ}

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

abbrev comps (M : SmoothMfld n) : Type := ConnectedComponents M.carrier

def cmap {M N : SmoothMfld n} (f : M ⟶ N) : comps M → comps N :=
  f.2.1.continuous.connectedComponentsMap

theorem cmap_mk {M N : SmoothMfld n} (f : M ⟶ N) (y : M.carrier) :
    cmap f (ConnectedComponents.mk y) = ConnectedComponents.mk (f y) :=
  rfl

theorem cmap_id (M : SmoothMfld n) : cmap (𝟙 M) = id :=
  funext fun c => by obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c; rfl

theorem cmap_comp {M N P : SmoothMfld n} (f : M ⟶ N) (g : N ⟶ P) :
    cmap (f ≫ g) = cmap g ∘ cmap f :=
  funext fun c => by obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c; rfl

theorem mk_eq_of_isClopen {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] {i : X → Z}
    (hi : IsEmbedding i) (hc : IsClopen (Set.range i)) {a b : X}
    (h : ConnectedComponents.mk (i a) = ConnectedComponents.mk (i b)) :
    ConnectedComponents.mk a = ConnectedComponents.mk b := by
  rw [ConnectedComponents.coe_eq_coe'] at h ⊢
  have hC : connectedComponent (i b) ⊆ Set.range i :=
    hc.connectedComponent_subset (Set.mem_range_self b)
  have hpre : IsPreconnected (i ⁻¹' connectedComponent (i b)) := by
    rw [← hi.isInducing.isPreconnected_image, Set.image_preimage_eq_of_subset hC]
    exact isPreconnected_connectedComponent
  exact hpre.subset_connectedComponent (mem_connectedComponent : i b ∈ _) h

theorem sumElim_cmap_bijective {M N P : SmoothMfld n} (i : M ⟶ P) (j : N ⟶ P)
    (hd : Disjoint (Set.range i) (Set.range j)) (hu : Set.range i ∪ Set.range j = Set.univ) :
    Function.Bijective (Sum.elim (cmap i) (cmap j)) := by
  have hci : (Set.range j)ᶜ = Set.range i := Set.ext fun z =>
    ⟨fun hz => (Set.eq_univ_iff_forall.1 hu z).resolve_right hz,
      fun hz hj => Set.disjoint_left.1 hd hz hj⟩
  have hcj : (Set.range i)ᶜ = Set.range j := by rw [← hci, compl_compl]
  have hIi : IsClopen (Set.range i) :=
    ⟨hci ▸ (j.2.1.isOpen_range.isClosed_compl), i.2.1.isOpen_range⟩
  have hIj : IsClopen (Set.range j) :=
    ⟨hcj ▸ (i.2.1.isOpen_range.isClosed_compl), j.2.1.isOpen_range⟩
  have hsep (a : M.carrier) (b : N.carrier) :
      ConnectedComponents.mk (i a) ≠ ConnectedComponents.mk (j b) := fun h => by
    rw [ConnectedComponents.coe_eq_coe] at h
    have hb : j b ∈ connectedComponent (i a) := h ▸ mem_connectedComponent
    exact Set.disjoint_left.1 hd (hIi.connectedComponent_subset (Set.mem_range_self a) hb)
      (Set.mem_range_self b)
  refine ⟨fun p q hpq => ?_, fun c => ?_⟩
  · rcases p with p | p <;> rcases q with q | q <;>
      obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe p <;>
      obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe q
    · exact congrArg Sum.inl (mk_eq_of_isClopen i.2.1.isEmbedding hIi hpq)
    · exact absurd hpq (hsep a b)
    · exact absurd hpq.symm (hsep b a)
    · exact congrArg Sum.inr (mk_eq_of_isClopen j.2.1.isEmbedding hIj hpq)
  · obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
    rcases Set.eq_univ_iff_forall.1 hu z with ⟨a, rfl⟩ | ⟨b, rfl⟩
    exacts [⟨Sum.inl (ConnectedComponents.mk a), rfl⟩, ⟨Sum.inr (ConnectedComponents.mk b), rfl⟩]

end Components

section NatAlgebra

variable (n : ℕ)

abbrev discU : (OrientedMfld.IsDiscUnion (n := n)).FullSubcategory ⥤ SmoothMfld n :=
  IsDiscUnion.ι ⋙ OrientedMfld.toSmooth n

variable {n}

theorem cmap_map_comp {X Y Z : (OrientedMfld.IsDiscUnion (n := n)).FullSubcategory}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    cmap ((discU n).map g) ∘ cmap ((discU n).map f) = cmap ((discU n).map (f ≫ g)) := by
  rw [Functor.map_comp, cmap_comp]

theorem cmap_eq_of_joined {X Y : (OrientedMfld.IsDiscUnion (n := n)).FullSubcategory}
    {f g : X ⟶ Y} (h : Joined f g) :
    cmap ((discU n).map f) = cmap ((discU n).map g) :=
  funext fun c => by
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
    exact ConnectedComponents.coe_eq_coe'.2 <| pathComponent_subset_component _ <|
      mem_pathComponent_iff.2
        (h.map ((continuous_eval (M := X.obj) (N := Y.obj) y).comp continuous_induced_dom)).symm

variable (n) in
def natFunctor : (OrientedMfld.IsDiscUnion (n := n)).FullSubcategory ⥤ Type where
  obj X := comps ((discU n).obj X) →₀ ℕ
  map f := TypeCat.ofHom (mapDomain (cmap ((discU n).map f)))
  map_id X := ConcreteCategory.hom_ext _ _ fun a => by
    change mapDomain (cmap ((discU n).map (𝟙 X))) a = a
    rw [CategoryTheory.Functor.map_id, cmap_id, Finsupp.mapDomain_id]
  map_comp f g := ConcreteCategory.hom_ext _ _ fun a => by
    change mapDomain (cmap ((discU n).map (f ≫ g))) a =
      mapDomain (cmap ((discU n).map g)) (mapDomain (cmap ((discU n).map f)) a)
    rw [← cmap_map_comp, mapDomain_comp]

abbrev el {X : (OrientedMfld.IsDiscUnion (n := n)).FullSubcategory}
    (x : (natFunctor n).obj X) : comps ((discU n).obj X) →₀ ℕ := x

def natMul {X Y Z : (OrientedMfld.IsDiscUnion (n := n)).FullSubcategory}
    (i : X ⟶ Z) (j : Y ⟶ Z) :
    (natFunctor n).obj X ⊗ (natFunctor n).obj Y ⟶ (natFunctor n).obj Z :=
  TypeCat.ofHom fun p =>
    mapDomain (cmap ((discU n).map i)) (el p.1) + mapDomain (cmap ((discU n).map j)) (el p.2)

theorem natMul_bijective {X Y Z : (OrientedMfld.IsDiscUnion (n := n)).FullSubcategory}
    (i : X ⟶ Z) (j : Y ⟶ Z)
    (h : IsotopyDiscAlgebra.IsDisjointCover (discU n) i j) : Function.Bijective (natMul i j) := by
  let e := sumFinsuppEquivProdFinsupp.symm.trans (equivCongrLeft (M := ℕ)
    (Equiv.ofBijective _ (sumElim_cmap_bijective ((discU n).map i) ((discU n).map j) h.1 h.2)))
  have key : (fun p => natMul i j p) = e := funext fun p => by
    change _ = equivCongrLeft _ (sumElim (el p.1) (el p.2))
    rw [equivCongrLeft_apply, equivMapDomain_eq_mapDomain, sumElim_eq_add, mapDomain_add,
      ← mapDomain_comp, ← mapDomain_comp]
    rfl
  change Function.Bijective (fun p => natMul i j p)
  rw [key]
  exact e.bijective

variable (n) in
def natDiscAlgebra : IsotopyDiscAlgebra (IsDiscUnion.ι ⋙ OrientedMfld.toSmooth n) Type where
  toFunctor := natFunctor n
  isotopy h := ConcreteCategory.hom_ext _ _ fun a => by
    change mapDomain _ a = mapDomain _ a
    rw [cmap_eq_of_joined h]
  unit X _ := TypeCat.ofHom fun _ => (0 : comps ((discU n).obj X) →₀ ℕ)
  isIso_unit X hX := (isIso_iff_bijective _).2 ⟨fun _ _ _ => rfl, fun a => ⟨PUnit.unit,
    Finsupp.ext fun c => by
      obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
      exact (hX.false y).elim⟩⟩
  mul i j _ := natMul i j
  isIso_mul i j h := (isIso_iff_bijective _).2 (natMul_bijective i j h)
  mul_natural i j i' j' _ _ f g k hi hj := ConcreteCategory.hom_ext _ _ fun p => by
    change mapDomain (cmap ((discU n).map i'))
        (mapDomain (cmap ((discU n).map f)) (el p.1)) +
      mapDomain (cmap ((discU n).map j')) (mapDomain (cmap ((discU n).map g)) (el p.2)) =
      mapDomain (cmap ((discU n).map k)) (mapDomain (cmap ((discU n).map i)) (el p.1) +
        mapDomain (cmap ((discU n).map j)) (el p.2))
    simp only [mapDomain_add, ← mapDomain_comp, cmap_map_comp, hi, hj]
  mul_comm i j _ _ := ConcreteCategory.hom_ext _ _ fun p => by
    change mapDomain (cmap ((discU n).map j)) (el p.2) +
        mapDomain (cmap ((discU n).map i)) (el p.1) =
      mapDomain (cmap ((discU n).map i)) (el p.1) + mapDomain (cmap ((discU n).map j)) (el p.2)
    exact add_comm _ _
  mul_assoc a b w k c d i w' _ _ _ _ ha hb hd := ConcreteCategory.hom_ext _ _ fun p => by
    change mapDomain (cmap ((discU n).map w))
        (mapDomain (cmap ((discU n).map a)) (el p.1.1) +
          mapDomain (cmap ((discU n).map b)) (el p.1.2)) +
        mapDomain (cmap ((discU n).map k)) (el p.2) =
      mapDomain (cmap ((discU n).map i)) (el p.1.1) +
        mapDomain (cmap ((discU n).map w'))
          (mapDomain (cmap ((discU n).map c)) (el p.1.2) +
            mapDomain (cmap ((discU n).map d)) (el p.2))
    simp only [mapDomain_add, ← mapDomain_comp, cmap_map_comp, ha, hb, hd, add_assoc]
  unit_mul e _ _ := ConcreteCategory.hom_ext _ _ fun p => by
    change mapDomain (cmap ((discU n).map e)) 0 +
      mapDomain (cmap ((discU n).map (𝟙 _))) (el p.2) = el p.2
    rw [mapDomain_zero, zero_add, CategoryTheory.Functor.map_id, cmap_id, Finsupp.mapDomain_id]

end NatAlgebra

section Models

def natPlaneAlgebra : IsotopyDiscAlgebra (IsDiscUnion.ι ⋙ OrientedMfld.toSmooth 2) Type :=
  natDiscAlgebra 2

def natRegularModule : DiscModule (IsDiscUnion.ι ⋙ OrientedMfld.toSmooth 2) Type
    (IsDiscUnion.ι ⋙ OrientedMfld.toSmooth 2) (𝟭 (OrientedMfld.IsDiscUnion (n := 2)).FullSubcategory)
    (Disc.euclidean 2) natPlaneAlgebra where
  toDiscAlgebra := natPlaneAlgebra
  forgetIso := Functor.leftUnitor _
  restrict := Functor.leftUnitor _
  restrict_mul _ _ _ _ := by
    erw [id_tensorHom_id, Category.id_comp]
  restrict_unit _ _ _ := Category.comp_id _

end Models

end QT.Witnesses.AlgebraicTopology.FactorizationHomology.Basic
