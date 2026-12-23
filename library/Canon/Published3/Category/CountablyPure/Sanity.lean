/-
Tests for countably pure subfamilies.
-/
import Canon.Published3.Category.CountablyPure
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Subfunctor.Basic
import Mathlib.Data.Countable.Basic
import Mathlib.Data.ENat.Basic

/-!
# Tests of countable purity

* For a functor of sets, countable purity is the lifting property of an `ℵ₁`-pure subobject.
* The whole family is pure, a pure subfamily is closed under the operations, and without operations
  a subfamily is pure if it meets every set that has an element.
* In a set with two elements and a copy of it, one element and both elements of the copy are closed
  under the operation but not pure.
* Branches of every finite length, but no infinite one, do not form a countably pure subfamily.
* Among the subsets of an uncountable set, with a test of membership for each point, the countable
  subsets are countably pure.
-/

namespace Published3.CountablyPureSanity

open CategoryTheory

universe w v u

/-- Equal elements of a functor of sets, transported. -/
theorem map_eqToHom {J : Type u} [Category.{v} J] (Y : J ⥤ Type w) {a b : Σ j, Y.obj j}
    (h : a = b) : Y.map (eqToHom (congrArg Sigma.fst h)) a.2 = b.2 := by
  subst h
  simp

/-- The lifting property of `ℵ₁`-pure subobjects: a map from a countable functor to the subfunctor
that extends to a map to `F` along `g` also extends to a map to the subfunctor. -/
theorem isCountablyPure_iff_lift {J : Type u} [Category.{v} J]
    (hJ : ∀ j : J, Countable (Σ k, j ⟶ k)) {F : J ⥤ Type w} (S : Subfunctor F) :
    IsCountablyPure F.toPrefunctor S.obj ↔
      ∀ X Y : J ⥤ Type w, Countable (Σ j, X.obj j) → Countable (Σ j, Y.obj j) →
        ∀ (g : X ⟶ Y) (u : X ⟶ S.toFunctor) (v : Y ⟶ F), u ≫ S.ι = g ≫ v →
          ∃ w : Y ⟶ S.toFunctor, g ≫ w = u := by
  constructor
  · intro h X Y _ hY g u v huv
    rcases isEmpty_or_nonempty (Σ j, Y.obj j) with h0 | h0
    · refine ⟨{ app := fun j => ↾fun y => (h0.false ⟨j, y⟩).elim
                naturality := fun j k f => ?_ }, ?_⟩
      · ext y
        exact (h0.false ⟨j, y⟩).elim
      · ext j x
        exact (h0.false ⟨j, g.app j x⟩).elim
    · obtain ⟨e, he⟩ := exists_surjective_nat (Σ j, Y.obj j)
      choose n hn using he
      have (i : ℕ) : Countable (Σ j, (e i).1 ⟶ (e j).1) :=
        have (j : ℕ) : Countable ((e i).1 ⟶ (e j).1) :=
          have := hJ (e i).1
          (sigma_mk_injective (β := fun k => (e i).1 ⟶ k)).countable
        inferInstance
      have hgu : ∀ j (a : X.obj j), v.app j (g.app j a) = (u.app j a).1 := fun j a =>
        (ConcreteCategory.congr_hom (NatTrans.congr_app huv j) a).symm
      obtain ⟨y, hy1, hy2, hy3⟩ : ∃ y : ∀ i, F.obj (e i).1, (∀ i, y i ∈ S.obj (e i).1) ∧
          (∀ t : Σ i j, (e i).1 ⟶ (e j).1, Y.map t.2.2 (e t.1).2 = (e t.2.1).2 →
            F.map t.2.2 (y t.1) = y t.2.1) ∧
          ∀ i, (∃ a, g.app _ a = (e i).2) → y i = v.app _ (e i).2 := h (fun i => (e i).1)
        {t | Y.map t.2.2 (e t.1).2 = (e t.2.1).2} {i | ∃ a, g.app _ a = (e i).2}
        (fun i => v.app _ (e i).2) (Set.to_countable _)
        (fun t ht => by
          refine (NatTrans.naturality_apply v t.2.2 _).symm.trans ?_
          exact congrArg (v.app _) ht)
        (fun i ⟨a, ha⟩ => by
          rw [← ha, hgu]
          exact (u.app _ a).2)
      let W : ∀ j, Y.obj j → F.obj j := fun j b =>
        F.map (eqToHom (congrArg Sigma.fst (hn ⟨j, b⟩))) (y (n ⟨j, b⟩))
      have hW : ∀ {j k} (f : j ⟶ k) (b : Y.obj j), W k (Y.map f b) = F.map f (W j b) := by
        intro j k f b
        let t : (e (n ⟨j, b⟩)).1 ⟶ (e (n ⟨k, Y.map f b⟩)).1 :=
          eqToHom (congrArg Sigma.fst (hn ⟨j, b⟩)) ≫ f ≫
            eqToHom (congrArg Sigma.fst (hn ⟨k, Y.map f b⟩).symm)
        have h1 : F.map t (y (n ⟨j, b⟩)) = y (n ⟨k, Y.map f b⟩) := hy2 ⟨_, _, t⟩ <| by
          change Y.map t _ = _
          rw [Functor.map_comp_apply, Functor.map_comp_apply, map_eqToHom Y (hn ⟨j, b⟩),
            map_eqToHom Y (hn ⟨k, Y.map f b⟩).symm]
        change F.map _ (y (n ⟨k, Y.map f b⟩)) = F.map f (F.map _ (y (n ⟨j, b⟩)))
        rw [← h1, ← Functor.map_comp_apply, ← Functor.map_comp_apply]
        simp [t]
      refine ⟨{ app := fun j => ↾fun b => ⟨W j b, S.map _ (hy1 _)⟩
                naturality := fun j k f => ?_ }, ?_⟩
      · ext b
        exact Subtype.ext (hW f b)
      · ext j a
        have h1 := hn ⟨j, g.app j a⟩
        have h2 := hy3 (n ⟨j, g.app j a⟩) ⟨X.map (eqToHom (congrArg Sigma.fst h1.symm)) a,
          (NatTrans.naturality_apply g _ a).trans (map_eqToHom Y h1.symm)⟩
        refine Subtype.ext ((congrArg (F.map (eqToHom (congrArg Sigma.fst h1))) h2).trans ?_)
        rw [← NatTrans.naturality_apply, map_eqToHom Y h1]
        exact hgu j a
  · intro h s E P x _ hE hP
    let T : Subfunctor F :=
      { obj := fun j => {z | ∃ i, ∃ f : s i ⟶ j, F.map f (x i) = z}
        map := by
          rintro j k f _ ⟨i, f', rfl⟩
          exact ⟨i, f' ≫ f, Functor.map_comp_apply F f' f (x i)⟩ }
    have hT : Countable (Σ j, T.toFunctor.obj j) := by
      have : Function.Surjective fun t : Σ i, Σ k, s i ⟶ k =>
          (⟨t.2.1, ⟨F.map t.2.2 (x t.1), t.1, t.2.2, rfl⟩⟩ : Σ j, T.toFunctor.obj j) := by
        rintro ⟨j, _, i, f, rfl⟩
        exact ⟨⟨i, j, f⟩, rfl⟩
      exact this.countable
    have hX : Countable (Σ j, (T ⊓ S).toFunctor.obj j) := by
      refine Function.Injective.countable (β := Σ j, T.toFunctor.obj j)
        (f := fun t => ⟨t.1, ⟨t.2.1, t.2.2.1⟩⟩) ?_
      rintro ⟨j, a, ha⟩ ⟨k, b, hb⟩ hab
      obtain ⟨rfl, hab⟩ := Sigma.mk.inj_iff.1 hab
      obtain rfl : a = b := congrArg Subtype.val (eq_of_heq hab)
      rfl
    obtain ⟨w, hw⟩ := h _ _ hX hT (Subfunctor.homOfLe inf_le_left) (Subfunctor.homOfLe inf_le_right)
      T.ι rfl
    have hx : ∀ i, x i ∈ T.obj (s i) := fun i => ⟨i, 𝟙 _, Functor.map_id_apply F _ (x i)⟩
    refine ⟨fun i => (w.app (s i) ⟨x i, hx i⟩).1, fun i => (w.app (s i) ⟨x i, hx i⟩).2,
      fun t ht => ?_, fun i hi => ?_⟩
    · have h1 : T.toFunctor.map t.2.2 ⟨x t.1, hx t.1⟩ = ⟨x t.2.1, hx t.2.1⟩ := Subtype.ext (hE t ht)
      exact (congrArg Subtype.val (NatTrans.naturality_apply w t.2.2 ⟨x t.1, hx t.1⟩)).symm.trans
        (congrArg (fun a => (w.app (s t.2.1) a).1) h1)
    · exact congrArg Subtype.val (ConcreteCategory.congr_hom (NatTrans.congr_app hw (s i))
        ⟨x i, hx i, hP i hi⟩)

/-- The whole family is pure. -/
theorem isCountablyPure_univ {J : Type u} [Quiver.{v} J] (F : J ⥤q Type w) :
    IsCountablyPure F fun _ => Set.univ :=
  fun _ _ _ x _ hE _ => ⟨x, fun _ => trivial, hE, fun _ _ => rfl⟩

/-- A pure subfamily is closed under the operations. -/
theorem map_mem {J : Type u} [Quiver.{v} J] {F : J ⥤q Type w} {S : ∀ j, Set (F.obj j)}
    (h : IsCountablyPure F S) {i j : J} (f : i ⟶ j) {a : F.obj i} (ha : a ∈ S i) :
    F.map f a ∈ S j := by
  let s : ℕ → J := fun | 0 => i | _ + 1 => j
  obtain ⟨y, h1, h2, h3⟩ := h s {⟨0, 1, f⟩} {0} (fun | 0 => a | _ + 1 => F.map f a)
    (Set.countable_singleton _) (by rintro _ rfl; rfl) (by rintro _ rfl; exact ha)
  have h4 : F.map f (y 0) = y 1 := h2 _ rfl
  have h5 : y 0 = a := h3 0 rfl
  rw [← h5, h4]
  exact h1 1

/-- Without operations a subfamily is pure if it meets every set that has an element. -/
theorem isCountablyPure_iff_nonempty {J : Type u} [Quiver.{v} J] [∀ i j : J, IsEmpty (i ⟶ j)]
    (F : J ⥤q Type w) (S : ∀ j, Set (F.obj j)) :
    IsCountablyPure F S ↔ ∀ j, Nonempty (F.obj j) → (S j).Nonempty := by
  classical
  refine ⟨fun h j ⟨a⟩ => ?_, fun h s E P x _ _ hP => ?_⟩
  · obtain ⟨y, h1, -⟩ := h (fun _ => j) ∅ ∅ (fun _ => a) (by simp) (by simp) (by simp)
    exact ⟨y 0, h1 0⟩
  · choose y hy using fun i => h (s i) ⟨x i⟩
    refine ⟨fun i => if i ∈ P then x i else y i, fun i => ?_, fun e _ => isEmptyElim e.2.2,
      fun i hi => if_pos hi⟩
    dsimp only
    split_ifs with hi
    exacts [hP i hi, hy i]

/-- Two copies of a set with two elements, one of them mapped to the other: an element of the first
and both elements of the second are not pure, since the other element has no preimage. -/
theorem not_isCountablyPure_bool : ¬ IsCountablyPure ((Functor.const (Fin 2)).obj Bool).toPrefunctor
    fun j => {b | j = 0 → b = false} := by
  intro h
  let s : ℕ → Fin 2 := fun | 0 => 0 | _ + 1 => 1
  obtain ⟨y, h1, h2, h3⟩ := h s {⟨0, 1, homOfLE (Fin.zero_le _)⟩} {1} (fun _ => true)
    (Set.countable_singleton _) (by rintro _ rfl; rfl)
    (by rintro _ rfl; exact fun h => absurd h (by decide))
  have h4 : y 0 = y 1 := h2 _ rfl
  have h5 : y 1 = true := h3 1 rfl
  have h6 : y 0 = false := h1 0 rfl
  rw [h4, h5] at h6
  exact Bool.noConfusion h6

/-- The levels of a tree whose branches have all lengths, finite and infinite. -/
def branches : ℕᵒᵖ ⥤ Type where
  obj n := {k : ℕ∞ // n.unop ≤ k}
  map f := ↾fun k => ⟨k.1, (Nat.cast_le.2 (leOfHom f.unop)).trans k.2⟩

/-- The finite branches are not countably pure: no finite branch meets all levels. -/
theorem not_isCountablyPure_branches :
    ¬ IsCountablyPure branches.toPrefunctor fun _ => {k | k.1 ≠ ⊤} := by
  intro h
  obtain ⟨y, h1, h2, -⟩ := h (fun n => Opposite.op n)
    {t | t.2.1 ≤ t.1} ∅ (fun n => ⟨⊤, le_top⟩) (Set.to_countable _)
    (fun _ _ => rfl) (by simp)
  have h3 : ∀ n, (y n).1 = (y 0).1 := fun n =>
    congrArg Subtype.val (h2 ⟨n, 0, (homOfLE (Nat.zero_le n)).op⟩ (Nat.zero_le n))
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (h1 0)
  have h4 := (y (m + 1)).2
  rw [h3, ← hm] at h4
  exact absurd (Nat.cast_le.1 h4) (by simp)

/-- The sorts of the next example: subsets of `α` and truth values. -/
inductive Kind (α : Type u)
  | subset : Kind α
  | value : Kind α

/-- The operations: a subset of `α` is tested for membership of a point. -/
inductive Test {α : Type u} : Kind α → Kind α → Type u
  | mem (a : α) : Test .subset .value

instance {α : Type u} : Quiver.{u} (Kind α) := ⟨Test⟩

/-- The point whose membership is tested. -/
def Test.point {α : Type u} {i j : Kind α} : (i ⟶ j) → α
  | .mem a => a

/-- The subsets of `α` and the truth values. -/
def subsets (α : Type u) : Kind α ⥤q Type u where
  obj
    | .subset => Set α
    | .value => ULift Prop
  map
    | .mem a => ↾fun A : Set α => ULift.up (a ∈ A)

/-- All truth values and the countable subsets. -/
def countableSubsets (α : Type u) : ∀ j : Kind α, Set ((subsets α).obj j)
  | .subset => {A : Set α | A.Countable}
  | .value => Set.univ

/-- The part of a subset in `T`. -/
def restrict {α : Type u} (T : Set α) : ∀ j : Kind α, (subsets α).obj j → (subsets α).obj j
  | .subset => fun A : Set α => (A ∩ T : Set α)
  | .value => id

theorem restrict_mem {α : Type u} {T : Set α} (hT : T.Countable) (j : Kind α)
    (A : (subsets α).obj j) : restrict T j A ∈ countableSubsets α j := by
  cases j
  exacts [hT.mono Set.inter_subset_right, trivial]

theorem map_restrict {α : Type u} {T : Set α} {i j : Kind α} (f : i ⟶ j)
    (hf : Test.point f ∈ T) :
    ∀ A, (subsets α).map f (restrict T i A) = (subsets α).map f A := by
  obtain ⟨a⟩ := f
  intro (A : Set α)
  exact congrArg ULift.up (propext (and_iff_left hf))

theorem restrict_eq_self {α : Type u} {T : Set α} {i j : Kind α} (f : i ⟶ j)
    (b : (subsets α).obj j) : restrict T j b = b := by
  obtain ⟨a⟩ := f
  rfl

/-- The countable subsets are countably pure, since countably many equations test countably many
points. -/
theorem isCountablyPure_countableSubsets (α : Type u) :
    IsCountablyPure (subsets α) (countableSubsets α) := by
  classical
  intro s E P x hE hx hP
  let T : Set α := (fun e : Σ i j, s i ⟶ s j => Test.point e.2.2) '' E
  refine ⟨fun i => if i ∈ P then x i else restrict T (s i) (x i), fun i => ?_, fun e he => ?_,
    fun i hi => if_pos hi⟩
  · dsimp only
    split_ifs with hi
    exacts [hP i hi, restrict_mem (hE.image _) _ _]
  · dsimp only
    rw [restrict_eq_self e.2.2, ite_self, ← hx e he]
    split_ifs
    exacts [rfl, map_restrict (T := T) e.2.2 ⟨e, he, rfl⟩ _]

end Published3.CountablyPureSanity
