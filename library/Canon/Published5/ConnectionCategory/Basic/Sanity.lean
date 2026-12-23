import Canon.Lemmas.Links5.Connection.FlatCategory
import Canon.Published5.ConnectionCategory.Basic
import Canon.Published5.OpenStringBimodule.Sanity
import Canon.Published5.FlatField.Sanity

/-!
# Tests for the category of connections

* The morphisms are the flat fields, and their composition is the product of matrices.
* Isomorphic connections have the same numbers of vertical edges and are related by a unitary flat
  field.
* Examples: the connections of unitary matrices. The trivial connection has no endomorphisms but the
  scalars.
* The functor to bimodules is fully faithful and multiplies open strings by flat fields.
-/

namespace Published5.ConnectionCategorySanity

open CategoryTheory OpenStringsSanity PathSystem
open scoped Matrix

variable {K : PointedGraph}

/-- The morphisms are the flat fields. -/
theorem exists_equiv_flatField (K : PointedGraph) :
    ∃ e : ∀ α β : ConnectionCategory K, (α ⟶ β) ≃ FlatField (K := K) (L := K) α β,
      (∀ α x z, (e α α (𝟙 α)).val x z = 1) ∧
      ∀ {α β γ : ConnectionCategory K} (f : α ⟶ β) (g : β ⟶ γ) x z,
        (e α γ (f ≫ g)).val x z = (e β γ g).val x z * (e α β f).val x z := by
  let e : ∀ α β : ConnectionCategory K, (α ⟶ β) ≃ FlatField (K := K) (L := K) α β := fun α β =>
    (Equiv.ofBijective _ (Links5.bijective_ofFlat α β)).symm
  have h : ∀ {α β : ConnectionCategory K} (u : FlatField (K := K) (L := K) α β),
      e α β (Links5.ofFlat u) = u := fun u => Equiv.ofBijective_symm_apply_apply _ _ u
  refine ⟨e, fun α x z => ?_, fun {α β γ} f g x z => ?_⟩
  · rw [← Links5.ofFlat_idFlat, h]
    rfl
  · obtain ⟨u, rfl⟩ := (Links5.bijective_ofFlat α β).2 f
    obtain ⟨v, rfl⟩ := (Links5.bijective_ofFlat β γ).2 g
    rw [Links5.ofFlat_comp, h, h, h]
    rfl

/-- Isomorphic connections have the same number of vertical edges between any two vertices. -/
theorem card_edge_eq_of_iso {α β : ConnectionCategory K} (i : α ≅ β) (x z : K.Vertex) :
    Fintype.card (Connection.Edge (K := K) (L := K) α x z) =
      Fintype.card (Connection.Edge (K := K) (L := K) β x z) := by
  obtain ⟨e, h1, h2⟩ := exists_equiv_flatField K
  refine (Matrix.square_of_invertible ((e α β i.hom).val x z) ((e β α i.inv).val x z) ?_ ?_).symm
  · rw [← h2, i.inv_hom_id, h1]
  · rw [← h2, i.hom_inv_id, h1]

/-- Two connections are isomorphic in the category if and only if a unitary flat field leads from
one to the other. -/
theorem nonempty_iso_iff (α β : Connection K K) : Nonempty (Iso (C := ConnectionCategory K) α β) ↔
    ∃ u : FlatField α β, ∀ x z, (u.val x z)ᴴ * u.val x z = 1 ∧ u.val x z * (u.val x z)ᴴ = 1 :=
  ⟨fun ⟨i⟩ => (OpenStringBimoduleSanity.nonempty_iso_iff α β).1
  ⟨(ConnectionCategory.toSector K).mapIso i⟩,
    fun h => ((OpenStringBimoduleSanity.nonempty_iso_iff α β).2 h).map InducedCategory.isoMk⟩

/-- Example. The connections of two unitary matrices are isomorphic if and only if one matrix is a
multiple of the other. -/
theorem nonempty_iso_unitaryConnection_iff {m : ℕ} [NeZero m]
    (U V : Matrix.unitaryGroup (Fin m) ℂ) :
    Nonempty (Iso (C := ConnectionCategory (parallelGraph m)) (unitaryConnection U)
    (unitaryConnection V)) ↔
      ∃ c : ℂ, V.1 = c • U.1 := by
  rw [nonempty_iso_iff]
  constructor
  · rintro ⟨u, hu⟩
    refine (FlatFieldSanity.exists_val_ne_zero_iff U V).1 ⟨u, fun h => ?_⟩
    let a : (parallelGraph m).Vertex := false
    have h1 := (hu a a).1
    rw [h, Pi.zero_apply, Pi.zero_apply, Matrix.mul_zero] at h1
    exact zero_ne_one (congrFun (congrFun h1 ⟨rfl⟩) ⟨rfl⟩)
  · rintro ⟨c, hc⟩
    obtain ⟨hc1, u, hu⟩ := FlatFieldSanity.exists_val_eq_of_eq_smul hc
    have h : ∀ x : Bool, star (bif x then c else 1) * (bif x then c else 1) = 1
      | false => (mul_one _).trans (star_one ℂ)
      | true => hc1
    refine ⟨u, fun x z => ?_⟩
    rw [hu]
    constructor
    · ext ⟨rfl⟩ ⟨_⟩
      exact (Fintype.sum_eq_single ⟨rfl⟩ fun _ h => absurd rfl h).trans (h x)
    · ext ⟨rfl⟩ ⟨_⟩
      exact (Fintype.sum_eq_single ⟨rfl⟩ fun _ h => absurd rfl h).trans ((mul_comm _ _).trans (h x))

/-- Non-example. The trivial connection is not isomorphic to its sum with itself. -/
theorem isEmpty_iso_sum (K : PointedGraph) : IsEmpty
    (Iso (C := ConnectionCategory K) (Connection.one K)
    ((Connection.one K).sum (Connection.one K))) := by
  refine ⟨fun i => ?_⟩
  have h := card_edge_eq_of_iso i K.base K.base
  have h1 : Fintype.card ((Connection.one K).Edge K.base K.base) = 1 :=
    Fintype.card_eq_one_iff.2 ⟨⟨rfl⟩, fun _ => rfl⟩
  have h2 : Fintype.card (((Connection.one K).sum (Connection.one K)).Edge K.base K.base) = 1 + 1 :=
    Fintype.card_sum.trans (congrArg₂ (· + ·) h1 h1)
  exact absurd (h1.symm.trans (h.trans h2)) (by decide)

/-- Value. The functor sends `α` to a bimodule that is isomorphic to that of a connection `β` if and
only if a unitary flat field leads from `α` to `β`. -/
theorem nonempty_iso_obj_iff (α β : Connection K K) :
    Nonempty ((ConnectionCategory.toSector K).obj α ≅ β.toBimodule) ↔
      ∃ u : FlatField α β, ∀ x z, (u.val x z)ᴴ * u.val x z = 1 ∧ u.val x z * (u.val x z)ᴴ = 1 :=
  OpenStringBimoduleSanity.nonempty_iso_iff α β

/-- The functor to bimodules is fully faithful. -/
theorem bijective_map (α β : ConnectionCategory K) :
    Function.Bijective fun f : α ⟶ β => (ConnectionCategory.toSector K).map f :=
  ⟨(ConnectionCategory.toSector K).map_injective, (ConnectionCategory.toSector K).map_surjective⟩

/-- The functor sends the morphism of a flat field to the map that replaces the vertical edge of an
open string by the combination of vertical edges that the flat field gives. -/
theorem exists_map_openString {α β : ConnectionCategory K} (u : FlatField (K := K) (L := K) α β) :
    ∃ f : α ⟶ β, ∀ {n v w ξ m η} {x : K.paths.intertwiners (Connection.paths (K := K) α)}
      (_ : IsOpenString x (⟨v, ξ, m⟩ : Prolong (K.Path n) _ w) η)
      {y : Connection.Edge (K := K) (L := K) β v w →
      K.paths.intertwiners (Connection.paths (K := K) β)}
      (_ : ∀ m', IsOpenString (y m') (⟨v, ξ, m'⟩ : Prolong (K.Path n) _ w) η),
      ((ConnectionCategory.toSector K).map f).toCLM (vector x) = ∑ m', u.val v w m' m •
      vector (y m') :=
  ⟨Links5.ofFlat u, fun hx _ hy => FlatFieldIsoSanity.toHom_openString u hx hy⟩

/-- Example. The endomorphisms of the trivial connection are the scalars. -/
theorem exists_map_eq_smul
    (f : Quiver.Hom (V := ConnectionCategory K) (Connection.one K) (Connection.one K)) :
    ∃ c : ℂ, ((ConnectionCategory.toSector K).map f).toCLM = c • 1 := by
  obtain ⟨u, rfl⟩ := (Links5.bijective_ofFlat _ _).2 f
  obtain ⟨c, hc⟩ := FlatFieldSanity.exists_val_eq_smul_one u
  refine ⟨c, (toCLM_eq_toCLM (T := c • PathSystem.id _) (.of_forall fun n =>
    funext fun w => ?_)).trans
    ((map_smul toCLM c _).trans (congrArg (c • ·) (toCLM_id _)))⟩
  exact (congrArg (whisker (K.Path n) · w) (funext fun x => funext (hc x))).trans
    ((Links5.whisker_smul c (fun _ _ => 1) w).trans (congrArg (c • ·) (whisker_one w)))

end Published5.ConnectionCategorySanity
