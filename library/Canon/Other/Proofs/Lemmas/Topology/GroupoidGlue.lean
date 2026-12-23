import Canon.Other.Proofs.Lemmas.Topology.LocalSystem

/-!
# Functors on the fundamental groupoid from short moves

Values at the points of a space, with isomorphisms from the value at a point to the values at the
points of a neighbourhood of it that compose on common neighbourhoods, give one functor on the
fundamental groupoid: a path near a point goes to the quotient of the isomorphisms of its ends.
Natural transformations need only be checked on short paths.

The functor is the local system of the diagram on the pairs of a point and an open set around it in
the neighbourhood of the point, so the space need not be locally connected.
-/

open CategoryTheory Set TopologicalSpace
open scoped Topology

noncomputable section

namespace Canon

universe v u

variable {X : Type*} [TopologicalSpace X] {C : Type u} [Category.{v} C]

/-- Values at the points with isomorphisms for the short moves from a point, which compose. -/
structure GroupoidGlue (X : Type*) [TopologicalSpace X] (C : Type u) [Category.{v} C] where
  /-- the value at a point -/
  obj : X → C
  /-- the points reached from a point by one short move -/
  nhd : X → Set X
  isOpen_nhd : ∀ x, IsOpen (nhd x)
  mem_nhd : ∀ x, x ∈ nhd x
  /-- the value of a short move -/
  move : ∀ {x y}, y ∈ nhd x → (obj x ≅ obj y)
  move_trans : ∀ {x y z} (hy : y ∈ nhd x) (hz : z ∈ nhd x) (hz' : z ∈ nhd y),
    move hz = move hy ≪≫ move hz'

namespace GroupoidGlue

variable (D : GroupoidGlue X C)

/-- The move of a point to itself is the identity. -/
lemma move_self {x : X} (h : x ∈ D.nhd x) : D.move h = Iso.refl _ := by
  have e := D.move_trans h h h
  ext
  rw [← cancel_mono (D.move h).hom, Iso.refl_hom, Category.id_comp]
  exact (congrArg Iso.hom e).symm

/-- The pairs of a point and an open set around it in its neighbourhood. -/
private structure Germ where
  centre : X
  opens : Opens X
  centre_mem : centre ∈ opens
  subset : (opens : Set X) ⊆ D.nhd centre

private instance : Preorder D.Germ := Preorder.lift Germ.opens

private lemma mem_of_le {i j : D.Germ} (h : i ≤ j) : i.centre ∈ D.nhd j.centre :=
  j.subset (h i.centre_mem)

/-- The diagram of the germs: the value at the centre, with the moves backwards. -/
private def diagram : D.Germ ⥤ C where
  obj i := D.obj i.centre
  map h := (D.move (D.mem_of_le (leOfHom h))).inv
  map_id i := by rw [D.move_self]; rfl
  map_comp {i j k} h h' := by
    rw [D.move_trans (D.mem_of_le (leOfHom h')) (D.mem_of_le (leOfHom (h ≫ h')))
      (D.mem_of_le (leOfHom h))]
    rfl

private lemma isDownDirectedCover_opens : IsDownDirectedCover (Germ.opens (D := D)) where
  covers x := ⟨⟨x, ⟨D.nhd x, D.isOpen_nhd x⟩, D.mem_nhd x, subset_rfl⟩, D.mem_nhd x⟩
  directed i j x hi hj :=
    ⟨⟨x, i.opens ⊓ j.opens ⊓ ⟨D.nhd x, D.isOpen_nhd x⟩, ⟨⟨hi, hj⟩, D.mem_nhd x⟩,
      fun _ h => h.2⟩, fun _ h => h.1.1, fun _ h => h.1.2, ⟨hi, hj⟩, D.mem_nhd x⟩

private instance {i j : D.Germ} (h : i ⟶ j) : IsIso (D.diagram.map h) :=
  inferInstanceAs (IsIso (D.move (D.mem_of_le (leOfHom h))).inv)

/-- The germ at a point of its whole neighbourhood. -/
private def top (x : X) : D.Germ :=
  ⟨x, ⟨D.nhd x, D.isOpen_nhd x⟩, D.mem_nhd x, subset_rfl⟩

private def extension : LocalSystemExtension (Germ.opens (D := D)) D.diagram :=
  LocalSystemExtension.extend D.diagram D.isDownDirectedCover_opens

private def germIso (x : X) : D.extension.functor.obj ⟨x⟩ ≅ D.obj x :=
  (D.extension.germ (D.top x) x (D.mem_nhd x)).symm

/-- The functor on the fundamental groupoid given by the short moves. -/
def functor : FundamentalGroupoid X ⥤ C :=
  D.extension.functor.copyObj (fun x => D.obj x.as) fun x => D.germIso x.as

/-- The values of the functor. -/
@[simp]
lemma functor_obj (x : FundamentalGroupoid X) : D.functor.obj x = D.obj x.as :=
  rfl

private lemma germ_top {x y : X} (hy : y ∈ D.nhd x) :
    (D.extension.germ (D.top x) y hy).hom = (D.move hy).hom ≫ (D.germIso y).inv := by
  let k : D.Germ := ⟨y, ⟨D.nhd x, D.isOpen_nhd x⟩ ⊓ ⟨D.nhd y, D.isOpen_nhd y⟩,
    ⟨hy, D.mem_nhd y⟩, fun _ h => h.2⟩
  have h₁ := D.extension.map_germ (i := k) (j := D.top x) (fun _ h => h.1) y k.centre_mem hy
  have h₂ := D.extension.map_germ (i := k) (j := D.top y) (fun _ h => h.2) y k.centre_mem
    (D.mem_nhd y)
  change (D.move hy).inv ≫ _ = _ at h₁
  change (D.move (D.mem_nhd y)).inv ≫ _ = _ at h₂
  rw [D.move_self] at h₂
  exact (Iso.inv_comp_eq (D.move hy)).1 (h₁.trans (h₂.symm.trans (Category.id_comp _)))

/-- A path in the neighbourhood of a point goes to the quotient of the moves to its ends. -/
theorem functor_map_of_range_subset {a b z : X} (p : Path a b) (hp : range p ⊆ D.nhd z) :
    D.functor.map (X := ⟨a⟩) (Y := ⟨b⟩) (Path.Homotopic.Quotient.mk p) =
      (D.move (mem_of_subset_of_mem hp (mem_range.2 ⟨0, p.source⟩))).inv ≫
        (D.move (mem_of_subset_of_mem hp (mem_range.2 ⟨1, p.target⟩))).hom := by
  have ha : a ∈ D.nhd z := hp ⟨0, p.source⟩
  have hb : b ∈ D.nhd z := hp ⟨1, p.target⟩
  have h : ((D.move ha).hom ≫ (D.germIso a).inv) ≫
      D.extension.functor.map (X := ⟨a⟩) (Y := ⟨b⟩) (Path.Homotopic.Quotient.mk p) =
        (D.move hb).hom ≫ (D.germIso b).inv :=
    (congrArg (· ≫ _) (D.germ_top ha)).symm.trans
      ((D.extension.germ_map (D.top z) p ha hb fun t => hp ⟨t, rfl⟩).trans (D.germ_top hb))
  refine ((D.move ha).eq_inv_comp).2 ?_
  change (D.move ha).hom ≫ (D.germIso a).inv ≫ _ ≫ (D.germIso b).hom = (D.move hb).hom
  calc _ = (((D.move ha).hom ≫ (D.germIso a).inv) ≫
          D.extension.functor.map (X := ⟨a⟩) (Y := ⟨b⟩) (Path.Homotopic.Quotient.mk p)) ≫
        (D.germIso b).hom := by simp only [Category.assoc]
    _ = _ := by rw [h, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- A path in the neighbourhood of its start goes to the move to its end. -/
theorem functor_map_short {x y : X} (p : Path x y) (hp : range p ⊆ D.nhd x) :
    D.functor.map (X := ⟨x⟩) (Y := ⟨y⟩) (Path.Homotopic.Quotient.mk p) =
      (D.move (mem_of_subset_of_mem hp (mem_range.2 ⟨1, p.target⟩))).hom := by
  rw [D.functor_map_of_range_subset p hp, D.move_self]
  exact Category.id_comp _

end GroupoidGlue

/-- A family of maps between functors on the fundamental groupoid is natural if it commutes with
the short paths from each point. -/
def natTransOfShortPaths {F G : FundamentalGroupoid X ⥤ C} (U : X → Set X) (hU : ∀ x, U x ∈ 𝓝 x)
    (app : ∀ x, F.obj ⟨x⟩ ⟶ G.obj ⟨x⟩)
    (h : ∀ (x y : X) (p : Path x y), range p ⊆ U x →
      F.map (X := ⟨x⟩) (Y := ⟨y⟩) (Path.Homotopic.Quotient.mk p) ≫ app y =
        app x ≫ G.map (X := ⟨x⟩) (Y := ⟨y⟩) (Path.Homotopic.Quotient.mk p)) : F ⟶ G where
  app x := app x.as
  naturality {a b} γ := by
    refine PathClass.induction_of_centred hU (R := fun a b q ↦
      F.map (X := ⟨a⟩) (Y := ⟨b⟩) q ≫ app b = app a ≫ G.map (X := ⟨a⟩) (Y := ⟨b⟩) q) ?_ ?_ γ
    · intro a b c q q' hq hq'
      rw [show q.trans q' = CategoryStruct.comp (obj := FundamentalGroupoid X)
          (X := ⟨a⟩) (Y := ⟨b⟩) (Z := ⟨c⟩) q q' from rfl, F.map_comp, G.map_comp,
        Category.assoc, hq', ← Category.assoc, hq, Category.assoc]
    · rintro a b p (hp | hp)
      · exact h a b p hp
      · have h' := h b a p.symm (by rwa [Path.symm_range])
        rw [show Path.Homotopic.Quotient.mk p.symm = Groupoid.inv
            (X := (⟨a⟩ : FundamentalGroupoid X)) (Y := ⟨b⟩) (Path.Homotopic.Quotient.mk p) from rfl,
          Groupoid.inv_eq_inv, F.map_inv, G.map_inv, IsIso.inv_comp_eq] at h'
        rw [reassoc_of% h', IsIso.inv_hom_id, Category.comp_id]

/-- A family of isomorphisms between functors on the fundamental groupoid is natural if it
commutes with the short paths from each point. -/
@[simps!]
def natIsoOfShortPaths {F G : FundamentalGroupoid X ⥤ C} (U : X → Set X) (hU : ∀ x, U x ∈ 𝓝 x)
    (app : ∀ x, F.obj ⟨x⟩ ≅ G.obj ⟨x⟩)
    (h : ∀ (x y : X) (p : Path x y), range p ⊆ U x →
      F.map (X := ⟨x⟩) (Y := ⟨y⟩) (Path.Homotopic.Quotient.mk p) ≫ (app y).hom =
        (app x).hom ≫ G.map (X := ⟨x⟩) (Y := ⟨y⟩) (Path.Homotopic.Quotient.mk p)) : F ≅ G :=
  NatIso.ofComponents (fun x => app x.as)
    fun {_ _} γ => (natTransOfShortPaths U hU (fun x => (app x).hom) h).naturality γ

/-- Isomorphisms of the values that commute with the short moves give an isomorphism of the
functors. -/
@[simps!]
def GroupoidGlue.natIso (D D' : GroupoidGlue X C) (app : ∀ x, D.obj x ≅ D'.obj x)
    (h : ∀ (x y : X) (hy : y ∈ D.nhd x) (hy' : y ∈ D'.nhd x),
      (D.move hy).hom ≫ (app y).hom = (app x).hom ≫ (D'.move hy').hom) :
    D.functor ≅ D'.functor :=
  natIsoOfShortPaths (fun x => D.nhd x ∩ D'.nhd x)
    (fun x => Filter.inter_mem ((D.isOpen_nhd x).mem_nhds (D.mem_nhd x))
      ((D'.isOpen_nhd x).mem_nhds (D'.mem_nhd x)))
    app fun x y p hp => by
      rw [D.functor_map_short p fun _ ht => (hp ht).1,
        D'.functor_map_short p fun _ ht => (hp ht).2]
      exact h x y _ _

end Canon

end
