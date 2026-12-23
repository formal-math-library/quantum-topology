import Canon.Lemmas.Links2.LocalSystem.Cover

/-!
# Local systems with values in a category, given on a directed open cover

Let `U` be an open cover of `X`, indexed by a category `J`, such that the members which contain a
given point form a cofiltered category, and let `L : Jᵒᵖ ⥤ C` be a functor that sends every
morphism to an isomorphism. This is a local system on `X` with values in the category `C`; its
stalk at `x` is the colimit of the `L j` over the members `U j` that contain `x`.

## Main definitions

* `Published2.LocalSystem.Cover.transport`: parallel transport between the stalks of `L`;
* `Published2.LocalSystem.Cover.monodromyFunctor`: `L` as a functor on the fundamental groupoid.
-/

open CategoryTheory TopologicalSpace

noncomputable section

namespace Published2.LocalSystem.Cover

variable {J : Type*} [Category* J] {X : Type*} [TopologicalSpace X] {C : Type*} [Category* C]
  (U : J ⥤ Opens X) (L : Jᵒᵖ ⥤ C) [∀ x : X, IsCofiltered (Around U x)]
  [∀ {i j : Jᵒᵖ} (f : i ⟶ j), IsIso (L.map f)]

/-- Parallel transport in the local system `L` along a homotopy class of paths from `x` to `y`, a
morphism from the stalk of `L` at `x` to the stalk at `y`. It is the only way to assign such
morphisms to the homotopy classes of paths in `X` that respects composition and that is, for a path
inside a member `U j` of the cover, the composite of the isomorphisms `L_x ≅ L j ≅ L_y`.

See more: lurie-ha p.1407
Convention: the local system has values in any category and is given by compatible isomorphisms on a directed open cover. -/
def transport {x y : X} (γ : Path.Homotopic.Quotient x y) : stalk U L x ⟶ stalk U L y :=
  (existsUnique_transport U L).exists.choose γ

theorem transport_trans {x y z : X} (γ : Path.Homotopic.Quotient x y)
    (δ : Path.Homotopic.Quotient y z) :
    transport U L (γ.trans δ) = transport U L γ ≫ transport U L δ :=
  (existsUnique_transport U L).exists.choose_spec.1 γ δ

theorem toStalk_transport {j : J} {x y : X} (hx : x ∈ U.obj j) (hy : y ∈ U.obj j) (γ : Path x y)
    (hγ : ∀ t, γ t ∈ U.obj j) :
    toStalk U L j x hx ≫ transport U L (.mk γ) = toStalk U L j y hy :=
  (existsUnique_transport U L).exists.choose_spec.2 hx hy γ hγ

theorem transport_refl (x : X) : transport U L (.refl x) = 𝟙 (stalk U L x) := by
  obtain ⟨j, hj⟩ := (IsCofiltered.nonempty (C := Around U x)).some
  rw [← cancel_epi (toStalk U L j x hj), Category.comp_id]
  exact toStalk_transport U L hj hj (.refl x) fun _ => hj

/-- The local system `L`, given by compatible isomorphisms on the directed open cover `U`, as a
functor on the fundamental groupoid of `X`. It sends a point `x` to the stalk of `L` at `x`, and a
homotopy class of paths to parallel transport along it.

See more: lurie-ha p.1401
Convention: the local system has values in any category and is given by compatible isomorphisms on a directed open cover. -/
def monodromyFunctor : FundamentalGroupoid X ⥤ C where
  obj x := stalk U L x.as
  map γ := transport U L γ
  map_id x := transport_refl U L x.as
  map_comp γ δ := transport_trans U L γ δ

end Published2.LocalSystem.Cover
