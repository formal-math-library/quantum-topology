/-
Tests for the units of a simplicial commutative monoid.
-/
import Canon.HigherCat.InvertibleObj
import Canon.Published2.GammaMonoid
import Canon.Published2.SimplicialMonoid.Units
import Mathlib.Algebra.Category.Grp.Basic

/-!
# Tests for the units of a simplicial commutative monoid

* The units of a simplicial abelian group are everything, those of a constant simplicial monoid its
  invertible elements; and a simplicial monoid can consist of units with no vertex but `0` having a
  negative.
* Maps from simplicial monoids in which every component is invertible factor through the units.
* The units are a union of path components, the ones that are invertible in `π₀ A`.
* The vertices of the units are the invertible objects of the Γ-space of `A`.
-/

namespace Published2.SimplicialMonoid.UnitsSanity

universe u

open CategoryTheory Simplicial Opposite HigherCat

variable {A B : SimplicialObject AddCommMonCat.{u}}

/-- The inclusion is injective. -/
theorem injective_unitsInclusion (k : SimplexCategoryᵒᵖ) :
    Function.Injective ((unitsInclusion A).app k) :=
  Subtype.val_injective

/-- Property. A vertex `x` is a unit exactly when its path component has an inverse in `π₀ A`. -/
theorem mem_range_vertex_iff (x : A _⦋0⦌) :
    x ∈ Set.range ((unitsInclusion A).app (op ⦋0⦌)) ↔
      ∃ y : A _⦋0⦌, (SSet.π₀.mk (x + y) : SSet.π₀ (A ⋙ forget AddCommMonCat)) =
        SSet.π₀.mk (0 : A _⦋0⦌) := by
  have h (v : ⦋0⦌ ⟶ ⦋0⦌) (x : A _⦋0⦌) : A.map v.op x = x := by
    rw [Subsingleton.elim v (𝟙 _), op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]
  refine ⟨?_, fun hx => ⟨⟨x, fun v => by rwa [h v]⟩, rfl⟩⟩
  rintro ⟨y, rfl⟩
  obtain ⟨z, hz⟩ := y.2 (𝟙 _)
  exact ⟨z, by rwa [h] at hz⟩

/-- Property. A simplex is a unit exactly when all its vertices are. -/
theorem mem_range_iff_forall_vertex (k : SimplexCategoryᵒᵖ) (x : A.obj k) :
    x ∈ Set.range ((unitsInclusion A).app k) ↔
      ∀ v : ⦋0⦌ ⟶ k.unop, A.map v.op x ∈ Set.range ((unitsInclusion A).app (op ⦋0⦌)) := by
  simp only [mem_range_vertex_iff]
  exact ⟨by rintro ⟨y, rfl⟩; exact y.2, fun h => ⟨⟨x, h⟩, rfl⟩⟩

/-- Characterisation. A map to `A` from a simplicial commutative monoid all of whose vertices are
units factors through the units of `A`, in exactly one way. -/
theorem existsUnique_comp_unitsInclusion (φ : B ⟶ A)
    (hB : Function.Surjective ((unitsInclusion B).app (op ⦋0⦌))) :
    ∃! ψ : B ⟶ units A, ψ ≫ unitsInclusion A = φ := by
  have h (k : SimplexCategoryᵒᵖ) (x : B.obj k) :
      φ.app k x ∈ Set.range ((unitsInclusion A).app k) := by
    refine (mem_range_iff_forall_vertex k _).2 fun v => (mem_range_vertex_iff _).2 ?_
    obtain ⟨y, hy⟩ := (mem_range_vertex_iff _).1 (hB (B.map v.op x))
    refine ⟨φ.app _ y, ?_⟩
    rw [← NatTrans.naturality_apply, ← map_add]
    exact (congrArg (SSet.mapπ₀ (Functor.whiskerRight φ (forget AddCommMonCat))) hy).trans
      (congrArg SSet.π₀.mk (map_zero (φ.app (op ⦋0⦌)).hom))
  refine ⟨{ app := fun k => AddCommMonCat.ofHom ((φ.app k).hom.codRestrict _ fun x => ?_)
            naturality := fun k l g => ?_ }, rfl, fun ψ hψ => ?_⟩
  · obtain ⟨y, hy⟩ := h k x
    exact hy ▸ y.2
  · ext x
    exact Subtype.ext (NatTrans.naturality_apply φ g x)
  · ext k x
    exact Subtype.ext (congrArg (fun η : B ⟶ A => η.app k x) hψ)

/-- Value. The units of a simplicial abelian group are everything. -/
theorem surjective_unitsInclusion (G : SimplicialObject AddCommGrpCat.{u}) (k : SimplexCategoryᵒᵖ) :
    Function.Surjective ((unitsInclusion (G ⋙ forget₂ AddCommGrpCat AddCommMonCat)).app k) := by
  refine fun x => (mem_range_iff_forall_vertex k x).2 fun v => (mem_range_vertex_iff _).2 ?_
  exact ⟨-(G.map v.op x), congrArg SSet.π₀.mk (add_neg_cancel (G.map v.op x))⟩

/-- Value. The units of a constant simplicial commutative monoid are its elements that have a
negative. -/
theorem mem_range_const_iff (M : AddCommMonCat.{u}) (k : SimplexCategoryᵒᵖ) (x : M) :
    x ∈ Set.range ((unitsInclusion ((SimplicialObject.const AddCommMonCat).obj M)).app k) ↔
      IsAddUnit x := by
  have h0 (y z : M) : (SSet.π₀.mk y : SSet.π₀ ((SimplicialObject.const AddCommMonCat).obj M ⋙
      forget AddCommMonCat)) = SSet.π₀.mk z ↔ y = z :=
    ⟨congrArg (SSet.π₀.lift id fun y _ e => (show y = e.edge from e.src_eq.symm).trans e.tgt_eq),
      congrArg _⟩
  refine (mem_range_iff_forall_vertex (A := (SimplicialObject.const AddCommMonCat).obj M) k
    x).trans ⟨fun h => ?_, fun h v => (mem_range_vertex_iff _).2 ?_⟩
  · obtain ⟨y : M, hy⟩ := (mem_range_vertex_iff _).1 (h (SimplexCategory.const ⦋0⦌ k.unop 0))
    exact .of_add_eq_zero y ((h0 (x + y) 0).1 hy)
  · obtain ⟨y, hy⟩ := h.exists_neg
    exact ⟨y, (h0 (x + y) 0).2 hy⟩

/-- Value. When all vertices of `A` lie in one path component, all of `A` consists of units. -/
theorem surjective_unitsInclusion_of_isPreconnected [SSet.IsPreconnected (A ⋙ forget AddCommMonCat)]
    (k : SimplexCategoryᵒᵖ) : Function.Surjective ((unitsInclusion A).app k) :=
  fun x => (mem_range_iff_forall_vertex k x).2 fun _ => (mem_range_vertex_iff _).2
    ⟨0, Subsingleton.elim _ _⟩

/-- Example. The finite sequences `(x₀, …, x_d)` of natural numbers form a simplicial commutative
monoid all of whose simplices are units, although `0` is the only vertex that has a negative. -/
theorem exists_surjective_unitsInclusion_and_not_isAddUnit :
    ∃ A : SimplicialObject AddCommMonCat.{0},
      (∀ k, Function.Surjective ((unitsInclusion A).app k)) ∧ ∃ x : A _⦋0⦌, ¬ IsAddUnit x := by
  let A : SimplicialObject AddCommMonCat.{0} :=
    { obj := fun k => AddCommMonCat.of (Fin (k.unop.len + 1) → ℕ)
      map := fun f => AddCommMonCat.ofHom
        { toFun := fun x i => x (f.unop.toOrderHom i)
          map_zero' := rfl
          map_add' := fun _ _ => rfl } }
  have hA : SSet.IsPreconnected (A ⋙ forget AddCommMonCat) := by
    refine ⟨fun c c' => ?_⟩
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
    obtain ⟨x', rfl⟩ := SSet.π₀.mk_surjective c'
    exact SSet.π₀.sound (SSet.Edge.mk (X := A ⋙ forget AddCommMonCat)
      (show Fin 2 → ℕ from ![(show Fin 1 → ℕ from x) 0, (show Fin 1 → ℕ from x') 0])
      (funext fun i : Fin 1 => by obtain rfl : i = 0 := Subsingleton.elim _ _; rfl)
      (funext fun i : Fin 1 => by obtain rfl : i = 0 := Subsingleton.elim _ _; rfl))
  refine ⟨A, surjective_unitsInclusion_of_isPreconnected, fun _ => 1, fun h => ?_⟩
  obtain ⟨y, hy⟩ := h.exists_neg
  have h1 : 1 + (show Fin 1 → ℕ from y) 0 = 0 := congrFun hy 0
  omega

/-- Being a unit depends only on the path component of a vertex. -/
theorem mem_range_vertex_congr {x x' : A _⦋0⦌}
    (h : (SSet.π₀.mk x : SSet.π₀ (A ⋙ forget AddCommMonCat)) = SSet.π₀.mk x') :
    x ∈ Set.range ((unitsInclusion A).app (op ⦋0⦌)) ↔
      x' ∈ Set.range ((unitsInclusion A).app (op ⦋0⦌)) := by
  simp only [mem_range_vertex_iff, mk_add_right_congr A _ h]

/-- Property. Two vertices of the units that a path joins in `A` are joined by a path of units: the
units are a union of path components of `A`. -/
theorem injective_mapπ₀_unitsInclusion : Function.Injective
    (SSet.mapπ₀ (Functor.whiskerRight (unitsInclusion A) (forget AddCommMonCat))) := by
  have key (x x' : A _⦋0⦌) (h : Relation.EqvGen (SSet.π₀Rel (X := A ⋙ forget AddCommMonCat)) x x') :
      ∀ y y' : (units A) _⦋0⦌, (unitsInclusion A).app _ y = x → (unitsInclusion A).app _ y' = x' →
        (SSet.π₀.mk y : SSet.π₀ (units A ⋙ forget AddCommMonCat)) = SSet.π₀.mk y' := by
    induction h with
    | rel x x' h =>
      rintro y y' rfl rfl
      obtain ⟨e⟩ := h
      obtain ⟨e', he'⟩ : e.edge ∈ Set.range ((unitsInclusion A).app (op ⦋1⦌)) := by
        refine (mem_range_iff_forall_vertex _ _).2 fun v => ?_
        obtain ⟨(i : Fin 2), rfl⟩ := SimplexCategory.exists_eq_const_of_zero v
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · exact SimplexCategory.δ_one_eq_const ▸ ⟨y, e.src_eq.symm⟩
        · exact SimplexCategory.δ_zero_eq_const ▸ ⟨y', e.tgt_eq.symm⟩
      have hδ (i : Fin 2) : (unitsInclusion A).app (op ⦋0⦌) ((units A).δ i e') = A.δ i e.edge :=
        he' ▸ NatTrans.naturality_apply (unitsInclusion A) (SimplexCategory.δ i).op e'
      exact SSet.π₀.sound (SSet.Edge.mk (X := units A ⋙ forget AddCommMonCat) e'
        (injective_unitsInclusion _ ((hδ 1).trans e.src_eq))
        (injective_unitsInclusion _ ((hδ 0).trans e.tgt_eq)))
    | refl x =>
      rintro y y' rfl h
      rw [injective_unitsInclusion _ h]
    | symm x x' _ ih => exact fun y y' hy hy' => (ih y' y hy' hy).symm
    | trans x x' x'' h h' ih ih' =>
      intro y y'' hy hy''
      obtain ⟨y', hy'⟩ := (mem_range_vertex_congr ((SSet.π₀.mk_eq_mk_iff _ _).2 h)).1 ⟨y, hy⟩
      exact (ih y y' hy hy').trans (ih' y' y'' hy' hy'')
  intro c c' h
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨y', rfl⟩ := SSet.π₀.mk_surjective c'
  exact key _ _ ((SSet.π₀.mk_eq_mk_iff _ _).1 h) y y' rfl rfl

/-- Link. A vertex `x` is a unit exactly when it is an invertible object of the symmetric monoidal
∞-groupoid that the Γ-space of `A` is. -/
theorem mem_range_iff_isInvertibleObj (x : A _⦋0⦌) :
    x ∈ Set.range ((unitsInclusion A).app (op ⦋0⦌)) ↔
      IsInvertibleObj (GammaMonoid.gammaSpace.obj A ⋙ Functor.const (Fin 0 → SimplexCategory)ᵒᵖ)
        (fun _ : Fin 1 => x) := by
  have h0 (a b : Fin 1 → A _⦋0⦌) :
      (SSet.π₀.mk a : SSet.π₀ ((GammaMonoid.gammaSpace.obj A).obj (1 : ℕ))) = SSet.π₀.mk b ↔
        (SSet.π₀.mk (a 0) : SSet.π₀ (A ⋙ forget AddCommMonCat)) = SSet.π₀.mk (b 0) := by
    have ha (a : Fin 1 → A _⦋0⦌) : (fun _ => a 0) = a :=
      funext fun i => congrArg a (Subsingleton.elim 0 i)
    refine ⟨congrArg (SSet.mapπ₀ (X := (GammaMonoid.gammaSpace.obj A).obj (1 : ℕ))
      (Y := A ⋙ forget AddCommMonCat) { app := fun _ => ↾fun a => a 0 }), fun h => ?_⟩
    rw [← ha a, ← ha b]
    exact congrArg (SSet.mapπ₀ (X := A ⋙ forget AddCommMonCat)
      (Y := (GammaMonoid.gammaSpace.obj A).obj (1 : ℕ)) { app := fun _ => ↾fun a _ => a }) h
  have hs (p : Fin 2 → A _⦋0⦌) (f : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)) :
      (GammaMonoid.gammaSet.obj (A _⦋0⦌)).map f p 0 =
        (if f.hom.toFun (1 : Fin 3) = (1 : Fin 2) then p 0 else 0) +
          if f.hom.toFun (2 : Fin 3) = (1 : Fin 2) then p 1 else 0 := by
    exact (Finset.sum_filter _ _).trans (Fin.sum_univ_two _)
  have hX (a b : Fin 1 → A _⦋0⦌) : IsEquivalentObj ((GammaMonoid.gammaSpace.obj A ⋙
      Functor.const (Fin 0 → SimplexCategory)ᵒᵖ).obj (1 : ℕ)) a b ↔
        (SSet.π₀.mk (a 0) : SSet.π₀ (A ⋙ forget AddCommMonCat)) = SSet.π₀.mk (b 0) := h0 a b
  have h1 (p : Fin 2 → A _⦋0⦌) :
      (GammaMonoid.gammaSet.obj (A _⦋0⦌)).map (SegalGamma.segalMorphism 2 0) p 0 = p 0 :=
    (hs p _).trans (by rw [if_pos (by decide), if_neg (by decide), add_zero])
  have h2 (p : Fin 2 → A _⦋0⦌) :
      (GammaMonoid.gammaSet.obj (A _⦋0⦌)).map (SegalGamma.segalMorphism 2 1) p 0 = p 1 :=
    (hs p _).trans (by rw [if_neg (by decide), if_pos (by decide), zero_add])
  have h3 (p : Fin 2 → A _⦋0⦌) :
      (GammaMonoid.gammaSet.obj (A _⦋0⦌)).map TensorCat.foldMorphism p 0 = p 0 + p 1 :=
    (hs p _).trans (by rw [if_pos (by decide), if_pos (by decide)])
  rw [mem_range_vertex_iff]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨fun _ => y, ![x, y], ![], (hX _ _).2 (congrArg SSet.π₀.mk (h1 _)),
      (hX _ _).2 (congrArg SSet.π₀.mk (h2 _)), (hX _ _).2 ((congrArg SSet.π₀.mk (h3 _)).trans hy)⟩
  · rintro ⟨y, p, e, hx, hy, he⟩
    refine ⟨p 1, (mk_add_right_congr A _ (((hX _ _).1 hx).symm.trans
      (congrArg SSet.π₀.mk (h1 _)))).trans ?_⟩
    exact (congrArg SSet.π₀.mk (h3 _)).symm.trans ((hX _ _).1 he)
end Published2.SimplicialMonoid.UnitsSanity
