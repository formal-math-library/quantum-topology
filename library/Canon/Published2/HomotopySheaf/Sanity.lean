import Canon.Lemmas.HigherCat.DiscreteSegal
import Canon.Published2.HomotopyLimit.Sanity
import Canon.Published2.HomotopySheaf
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Tests for excisive presheaves

* Weakly equivalent presheaves are excisive together (`isExcisive_iff_of_isWeakEquivalence`).
* For presheaves of sets the two conditions are the gluing of sections over two open sets and over
  increasing sequences (`isExcisive_discrete_iff`); every sheaf of sets is excisive
  (`isExcisive_of_sheaf`).
* Functions of two points fail the first condition (`not_isExcisive_pairFunctions`), bounded
  functions the second (`not_isExcisive_boundedFunctions`).
-/

namespace Published2.HomotopySheaf.Sanity

open CategoryTheory Limits Opposite TopologicalSpace HigherCat

universe u v

/-- **Homotopy invariance.** Of two weakly equivalent presheaves of Kan complexes both are excisive
or neither is. -/
theorem isExcisive_iff_of_isWeakEquivalence {X : Type v} [TopologicalSpace X]
    {F G : (Opens X)ᵒᵖ ⥤ SSet.{u}} (hF : ∀ U, SSet.KanComplex (F.obj U))
    (hG : ∀ U, SSet.KanComplex (G.obj U)) (v : F ⟶ G) (hv : ∀ U, IsWeakEquivalence (v.app U)) :
    IsExcisive F ↔ IsExcisive G := by
  have h1 : ∀ (H : (Opens X)ᵒᵖ ⥤ SSet.{u}) (U V : Opens X),
      H.map (homOfLE (le_sup_left : U ≤ U ⊔ V)).op ≫ H.map (homOfLE inf_le_left).op =
        H.map (homOfLE (le_sup_right : V ≤ U ⊔ V)).op ≫
          H.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op := fun H U V => by
    rw [← H.map_comp, ← H.map_comp]
    rfl
  have h2 : ∀ U V : Opens X, _ := fun U V => isHomotopyPullback_iff_of_isWeakEquivalence
    (hv (op (U ⊔ V))) (hv (op U)) (hv (op V)) (hv (op (U ⊓ V))) (v.naturality _) (v.naturality _)
      (v.naturality _) (v.naturality _) (h1 F U V) (h1 G U V)
  have h3 : ∀ {D : ℕ ⥤ Opens X} (c : Cocone D), HomotopyLimit.IsHomotopyLimit (F.mapCone c.op) ↔
      HomotopyLimit.IsHomotopyLimit (G.mapCone c.op) := by
    intro D c
    refine (HomotopyLimit.Sanity.isHomotopyLimit_postcompose_iff (fun n => hF _) (fun n => hG _)
      (F.mapCone c.op) (Functor.whiskerLeft D.op v) fun n => hv _).symm.trans
        (Iff.trans ?_ (HomotopyLimit.Sanity.isHomotopyLimit_extend_iff (G.mapCone c.op)
          (hv (op c.pt))))
    exact iff_of_eq (congrArg HomotopyLimit.IsHomotopyLimit (congrArg (Cone.mk (F.obj (op c.pt)))
      (NatTrans.ext (funext fun n => v.naturality (c.ι.app n.unop).op))))
  exact ⟨fun h => ⟨fun U V => (h2 U V).1 (h.1 U V), fun U => (h3 _).1 (h.2 U)⟩,
    fun h => ⟨fun U V => (h2 U V).2 (h.1 U V), fun U => (h3 _).2 (h.2 U)⟩⟩

/-- **Sets.** A presheaf of sets, seen as discrete spaces, is excisive exactly if sections over two
open sets that agree on the intersection come from exactly one section over the union, and
likewise for increasing sequences of open sets. -/
theorem isExcisive_discrete_iff {X : Type v} [TopologicalSpace X] (P : (Opens X)ᵒᵖ ⥤ Type u) :
    IsExcisive (P ⋙ discrete) ↔
      (∀ (U V : Opens X) (s : P.obj (op U)) (t : P.obj (op V)),
        P.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op s =
          P.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op t →
        ∃! r : P.obj (op (U ⊔ V)), P.map (homOfLE le_sup_left).op r = s ∧
          P.map (homOfLE le_sup_right).op r = t) ∧
      ∀ (U : ℕ →o Opens X) (s : ∀ n, P.obj (op (U n))),
        (∀ m n (h : m ≤ n), P.map (homOfLE (U.monotone h)).op (s n) = s m) →
        ∃! r : P.obj (op (⨆ n, U n)), ∀ n, P.map (homOfLE (le_iSup U n)).op r = s n := by
  refine ⟨fun h => ⟨fun U V s t hst => ?_, fun U s hs => ?_⟩, fun h => ⟨fun U V => ?_, fun U => ?_⟩⟩
  · have h1 := (isHomotopyPullback_discrete_iff _ _ _ _).1 (h.isHomotopyPullback U V)
    rw [Types.isPullback_iff] at h1
    obtain ⟨r, hr⟩ := h1.2.2 s t hst
    exact ⟨r, hr, fun r' hr' => h1.2.1 r' r ⟨hr'.1.trans hr.1.symm, hr'.2.trans hr.2.symm⟩⟩
  · have h1 := (HomotopyLimit.Sanity.isHomotopyLimit_discrete_iff (P.mapCone (Cocone.op
      (F := U.monotone.functor)
      { pt := ⨆ n, U n
        ι := { app := fun n => homOfLE (le_iSup U n) } }))).1 (h.isHomotopyLimit U)
    obtain ⟨r, hr, hu⟩ := (Types.isLimit_iff _).1 h1 (fun n => s n.unop) fun {m n} f =>
      hs n.unop m.unop f.unop.le
    exact ⟨r, fun n => hr (op n), fun r' hr' => hu r' fun n => hr' n.unop⟩
  · have hw : P.map (homOfLE (le_sup_left : U ≤ U ⊔ V)).op ≫ P.map (homOfLE inf_le_left).op =
        P.map (homOfLE (le_sup_right : V ≤ U ⊔ V)).op ≫
          P.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op := by
      rw [← P.map_comp, ← P.map_comp]
      rfl
    refine (isHomotopyPullback_discrete_iff _ _ _ _).2 ((Types.isPullback_iff _ _ _ _).2
      ⟨hw, fun r r' hr => ?_, fun s t hst => (h.1 U V s t hst).exists⟩)
    exact (h.1 U V _ _ (congrArg (fun f => f r') hw)).unique hr ⟨rfl, rfl⟩
  · refine (HomotopyLimit.Sanity.isHomotopyLimit_discrete_iff (P.mapCone (Cocone.op
      (F := U.monotone.functor)
      { pt := ⨆ n, U n
        ι := { app := fun n => homOfLE (le_iSup U n) } }))).2 ((Types.isLimit_iff _).2 fun s hs => ?_)
    obtain ⟨r, hr, hu⟩ := h.2 U (fun n => s (op n)) fun m n h => hs (homOfLE h).op
    exact ⟨r, fun n => hr n.unop, fun r' hr' => hu r' fun n => hr' (op n)⟩

theorem map_map {X : Type v} [TopologicalSpace X] (P : (Opens X)ᵒᵖ ⥤ Type u) {U V W : Opens X}
    (f : U ⟶ V) (g : V ⟶ W) (h : U ⟶ W) (r : P.obj (op W)) :
    P.map f.op (P.map g.op r) = P.map h.op r :=
  (congrArg (fun t => t r) (P.map_comp g.op f.op)).symm

/-- **Example.** Every sheaf of sets, such as that of the continuous functions on the open subsets,
is excisive. -/
theorem isExcisive_of_sheaf {X : TopCat.{u}} (P : TopCat.Sheaf (Type u) X) :
    IsExcisive (X := X) (P.1 ⋙ discrete) := by
  refine (isExcisive_discrete_iff P.1).2 ⟨fun U V s t hst => ?_, fun U s hs => ?_⟩
  · obtain ⟨r, hr, hu⟩ := P.existsUnique_gluing' (fun b : Bool => cond b U V) (U ⊔ V)
      (fun b => match b with
        | true => homOfLE le_sup_left
        | false => homOfLE le_sup_right)
      (sup_le (le_iSup (fun b : Bool => cond b U V) true)
        (le_iSup (fun b : Bool => cond b U V) false))
      (fun b => match b with
        | true => s
        | false => t) (by
          rintro (_ | _) (_ | _)
          · rfl
          · exact (map_map P.1 (homOfLE (inf_comm V U).le) (homOfLE inf_le_right) _ t).symm.trans
              ((congrArg (P.1.map _) hst.symm).trans (map_map P.1 _ _ _ s))
          · exact hst
          · rfl)
    exact ⟨r, ⟨hr true, hr false⟩, fun r' hr' => hu r' fun b => match b with
      | true => hr'.1
      | false => hr'.2⟩
  · refine P.existsUnique_gluing' U (⨆ n, U n) (fun n => homOfLE (le_iSup U n)) le_rfl s
      fun i j => ?_
    rw [← hs i _ (le_max_left i j), ← hs j _ (le_max_right i j)]
    exact (map_map P.1 _ _ (homOfLE (inf_le_left.trans (U.monotone (le_max_left i j)))) _).trans
      (map_map P.1 _ _ _ _).symm

/-- The presheaf of the functions of two points with values `true` and `false`. -/
def pairFunctions (X : Type v) [TopologicalSpace X] : (Opens X)ᵒᵖ ⥤ Type v where
  obj U := U.unop × U.unop → Bool
  map f := ↾fun g p => g (⟨p.1, f.unop.le p.1.2⟩, ⟨p.2, f.unop.le p.2.2⟩)

/-- **Non-example.** Functions of two points are not determined by their restrictions to the pairs
of points of the members of a cover: on a discrete space with two points they are not excisive. -/
theorem not_isExcisive_pairFunctions : ¬ IsExcisive (pairFunctions Bool ⋙ discrete) := by
  intro h
  let U : Opens Bool := ⟨{true}, isOpen_discrete _⟩
  let V : Opens Bool := ⟨{false}, isOpen_discrete _⟩
  have h1 := ((isExcisive_discrete_iff _).1 h).1 U V (fun _ => false) (fun _ => false) rfl
  let r : (pairFunctions Bool).obj (op (U ⊔ V)) := fun p => p.1.1 && !p.2.1
  have hr : r = fun _ => false := h1.unique
    ⟨funext fun ⟨⟨_, hx⟩, ⟨_, hy⟩⟩ => by cases hx; cases hy; rfl,
      funext fun ⟨⟨_, hx⟩, ⟨_, hy⟩⟩ => by cases hx; cases hy; rfl⟩ ⟨rfl, rfl⟩
  exact Bool.noConfusion (congrFun hr
    (⟨true, Opens.mem_sup.2 (.inl rfl)⟩, ⟨false, Opens.mem_sup.2 (.inr rfl)⟩))

/-- The presheaf of the bounded functions with values in the natural numbers. -/
def boundedFunctions (X : Type v) [TopologicalSpace X] : (Opens X)ᵒᵖ ⥤ Type v where
  obj U := {g : U.unop → ℕ // ∃ N, ∀ x, g x ≤ N}
  map f := ↾fun g => ⟨fun x => g.1 ⟨x, f.unop.le x.2⟩, g.2.imp fun _ h x => h _⟩

/-- **Non-example.** Bounded functions on the members of an increasing sequence of open sets need
not give a bounded function on the union: on the discrete natural numbers they are not
excisive. -/
theorem not_isExcisive_boundedFunctions : ¬ IsExcisive (boundedFunctions ℕ ⋙ discrete) := by
  intro h
  let U : ℕ →o Opens ℕ :=
    { toFun := fun n => ⟨Set.Iic n, isOpen_discrete _⟩
      monotone' := fun m n h => Set.Iic_subset_Iic.2 h }
  obtain ⟨r, hr, -⟩ := ((isExcisive_discrete_iff _).1 h).2 U
    (fun n => ⟨fun x => x.1, n, fun x => x.2⟩) fun m n h => rfl
  obtain ⟨N, hN⟩ := r.2
  have h1 : N + 1 ∈ ⨆ n, U n := Opens.mem_iSup.2 ⟨N + 1, le_refl (N + 1)⟩
  have h2 : r.1 ⟨N + 1, h1⟩ = N + 1 :=
    congrFun (congrArg Subtype.val (hr (N + 1))) ⟨N + 1, le_refl (N + 1)⟩
  exact absurd (hN ⟨N + 1, h1⟩) (by omega)

end Published2.HomotopySheaf.Sanity
