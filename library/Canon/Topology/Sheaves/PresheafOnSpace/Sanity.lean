import Canon.Topology.Sheaves.PresheafOnSpace
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Tests for presheaves on a topological space

A presheaf of sets is unpacked into sections and restriction maps with the two laws, and packed
again from such data. The functions with values in a set and the continuous real functions give
examples; the second is a presheaf of abelian groups.
-/

namespace TopologicalSpace.PresheafSanity

universe w v u

open CategoryTheory Opposite TopologicalSpace

variable {X : Type w} [TopologicalSpace X]

/-- The notion is Mathlib's presheaf on the bundled space. -/
theorem presheaf_eq_topCat (C : Type u) [Category.{v} C] (X : Type w) [TopologicalSpace X] :
    Presheaf C X = TopCat.Presheaf C (TopCat.of X) := rfl

/-- The restriction map `F(U) → F(V)` of a presheaf of sets, for `V ⊆ U`. -/
def res (F : Presheaf (Type v) X) {U V : Opens X} (h : V ≤ U) :
    F.obj (op U) → F.obj (op V) :=
  fun s => F.map (homOfLE h).op s

/-- The restriction along `U ⊆ U` is the identity. -/
theorem res_self (F : Presheaf (Type v) X) (U : Opens X) (s : F.obj (op U)) :
    res F (le_refl U) s = s := by
  change F.map (𝟙 (op U)) s = s
  rw [F.map_id]
  rfl

/-- Restricting from `U` to `V` and then to `W` is restricting from `U` to `W`. -/
theorem res_res (F : Presheaf (Type v) X) {U V W : Opens X} (hWV : W ≤ V) (hVU : V ≤ U)
    (s : F.obj (op U)) : res F hWV (res F hVU s) = res F (hWV.trans hVU) s := by
  change (F.map (homOfLE hVU).op ≫ F.map (homOfLE hWV).op) s = _
  rw [← F.map_comp]
  rfl

/-- The presheaf of sets with given sets of sections and restriction maps, subject to the two
laws. -/
def ofData (sec : Opens X → Type v) (r : ∀ {U V : Opens X}, V ≤ U → sec U → sec V)
    (r_self : ∀ (U : Opens X) (s : sec U), r (le_refl U) s = s)
    (r_r : ∀ {U V W : Opens X} (hWV : W ≤ V) (hVU : V ≤ U) (s : sec U),
      r hWV (r hVU s) = r (hWV.trans hVU) s) : Presheaf (Type v) X where
  obj U := sec U.unop
  map f := ↾(r f.unop.le)
  map_id U := ConcreteCategory.hom_ext _ _ (r_self U.unop)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun s => (r_r g.unop.le f.unop.le s).symm

/-- The sections of the presheaf made from data are the given sets. -/
theorem ofData_obj (sec : Opens X → Type v) (r : ∀ {U V : Opens X}, V ≤ U → sec U → sec V)
    (r_self : ∀ (U : Opens X) (s : sec U), r (le_refl U) s = s)
    (r_r : ∀ {U V W : Opens X} (hWV : W ≤ V) (hVU : V ≤ U) (s : sec U),
      r hWV (r hVU s) = r (hWV.trans hVU) s) (U : Opens X) :
    (ofData sec r r_self r_r).obj (op U) = sec U := rfl

/-- The restriction maps of the presheaf made from data are the given maps. -/
theorem res_ofData (sec : Opens X → Type v) (r : ∀ {U V : Opens X}, V ≤ U → sec U → sec V)
    (r_self : ∀ (U : Opens X) (s : sec U), r (le_refl U) s = s)
    (r_r : ∀ {U V W : Opens X} (hWV : W ≤ V) (hVU : V ≤ U) (s : sec U),
      r hWV (r hVU s) = r (hWV.trans hVU) s) {U V : Opens X} (h : V ≤ U) (s : sec U) :
    res (ofData sec r r_self r_r) h s = r h s := rfl

/-- A presheaf of sets is recovered from its sections and restriction maps. -/
theorem ofData_res (F : Presheaf (Type v) X) :
    ofData (fun U => F.obj (op U)) (fun h => res F h) (res_self F) (res_res F) = F := by
  refine CategoryTheory.Functor.hext (fun U => rfl) fun U V f => heq_of_eq ?_
  exact ConcreteCategory.hom_ext _ _ fun s => rfl

/-- The presheaf of all functions from open subsets of `X` to a set `T`, restricted as
functions. -/
def functions (X : Type w) [TopologicalSpace X] (T : Type v) : Presheaf (Type (max w v)) X :=
  ofData (fun U => U → T) (fun h f x => f ⟨x.1, h x.2⟩) (fun _ _ => rfl) (fun _ _ _ => rfl)

/-- Restriction in the presheaf of functions is restriction of functions. -/
theorem res_functions_apply (T : Type v) {U V : Opens X} (h : V ≤ U) (f : U → T) (x : V) :
    res (functions X T) h f x = f ⟨x.1, h x.2⟩ := rfl

/-- Over the empty open subset, the presheaf of functions has exactly one section. -/
theorem functions_bot_subsingleton (T : Type v) (f g : (functions X T).obj (op ⊥)) : f = g :=
  funext fun x => (x.2 : (x : X) ∈ (∅ : Set X)).elim

/-- On a one-point space, the sections of the presheaf of functions over the whole space are
the points of `T`: a value of the presheaf. -/
def functionsTopEquiv (T : Type v) : (functions PUnit.{w + 1} T).obj (op ⊤) ≃ T where
  toFun f := f ⟨PUnit.unit, trivial⟩
  invFun t := fun _ => t
  left_inv _ := rfl
  right_inv _ := rfl

/-- On a two-point discrete space, two sections of the presheaf of functions over the whole
space that differ at a point are different, although both restrict to the same section over
the complement of that point when they agree there. -/
theorem functions_not_determined_by_restriction :
    ∃ f g : (functions Bool Bool).obj (op ⊤),
      f ≠ g ∧
        res (functions Bool Bool) (le_top : (⟨{true}, isOpen_discrete _⟩ : Opens Bool) ≤ ⊤) f =
          res (functions Bool Bool) le_top g :=
  ⟨fun _ => true, fun x => x.1, fun h => by simpa using congrFun h ⟨false, trivial⟩,
    funext fun x => by
      obtain ⟨x, hx⟩ := x
      change true = x
      exact (Set.mem_singleton_iff.1 hx).symm⟩

/-- The presheaf of abelian groups of continuous real functions on open subsets of `X`. -/
noncomputable def continuousReal (X : Type w) [TopologicalSpace X] :
    Presheaf AddCommGrpCat.{w} X where
  obj U := AddCommGrpCat.of C(U.unop, ℝ)
  map {U V} f := AddCommGrpCat.ofHom
    { toFun := fun g => g.comp ⟨fun x => ⟨x.1, f.unop.le x.2⟩, by fun_prop⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The restriction map of a presheaf of abelian groups, a homomorphism of groups. -/
def resHom (F : Presheaf AddCommGrpCat.{v} X) {U V : Opens X} (h : V ≤ U) :
    F.obj (op U) →+ F.obj (op V) :=
  (F.map (homOfLE h).op).hom

/-- Restriction of continuous real functions is restriction of functions. -/
theorem resHom_continuousReal_apply {U V : Opens X} (h : V ≤ U) (g : C(U, ℝ)) (x : V) :
    (show C(V, ℝ) from resHom (continuousReal X) h g) x = g ⟨x.1, h x.2⟩ := rfl

/-- In a presheaf of abelian groups restriction preserves sums. -/
theorem resHom_add (F : Presheaf AddCommGrpCat.{v} X) {U V : Opens X} (h : V ≤ U)
    (s t : F.obj (op U)) : resHom F h (s + t) = resHom F h s + resHom F h t :=
  map_add _ s t

/-- A presheaf of abelian groups has an underlying presheaf of sets, with the same sections
and the same restriction maps. -/
theorem res_forget (F : Presheaf AddCommGrpCat.{v} X) {U V : Opens X} (h : V ≤ U)
    (s : F.obj (op U)) :
    res (F ⋙ forget AddCommGrpCat) h s = resHom F h s := rfl

end TopologicalSpace.PresheafSanity
