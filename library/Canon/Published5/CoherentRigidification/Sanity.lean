/-
Tests of the rigidification of homotopy coherent diagrams.
-/
import Canon.Published5.CoherentRigidification
import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
import Mathlib.AlgebraicTopology.SimplicialNerve
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.Order.Interval.Finset.Basic

/-!
# Tests of the rigidification of homotopy coherent diagrams

If the values of a strict diagram are deformed, the results form a homotopy coherent diagram. One on
`0 → 1 → 2` is not strict. The values of the rigidification of a homotopy coherent diagram `F` are
those of `F` up to homotopy, and `F` arises from it in this way. The value at `j` is the coherent
limit of the restriction of `F` to the objects under `j`. The coherent limit of a diagram of sets is
its limit, and a homotopy coherent diagram of sets is strict. On a locally finite linear order, the
homotopy coherent diagrams are the simplicial functors on Mathlib's simplicial thickening.
-/

namespace Published5.CoherentRigidificationTests

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite SSet

/-- Without the term `1`, the sequence `0, 1, 2, …` is `0, 2, 3, …`. -/
theorem skip_one : skip 1 (fun i => i) 0 = 0 ∧ skip 1 (fun i => i) 1 = 2 ∧
    skip 1 (fun i => i) 2 = 3 :=
  ⟨rfl, rfl, rfl⟩

/-- The vertices `0, 1, 0, 0, 1, 0, …` of `Δ[1]`. -/
def vertices (i : ℕ) : (Δ[1] : SSet.{0}) _⦋0⦌ :=
  stdSimplex.const 1 (if i = 1 ∨ i = 4 then 1 else 0) _

/-- With the maximum of the terms `1` and `2` in their place, they are `0, 1, 0, 1, 0, …`. -/
theorem merge_one : merge 1 vertices 0 0 = 0 ∧ merge 1 vertices 1 0 = 1 ∧
    merge 1 vertices 2 0 = 0 ∧ merge 1 vertices 3 0 = 1 := by
  decide

section Value

variable {n : ℕ} {A B : SSet.{u}} {q : SimplexCategoryᵒᵖ}

/-- Only the first `n` terms matter. -/
theorem value_congr (φ : cube n ⊗ A ⟶ B) {t t' : ℕ → (Δ[1] : SSet.{u}).obj q}
    (h : ∀ i < n, t i = t' i) (a : A.obj q) : value φ t a = value φ t' a :=
  congrArg (fun s => φ.app q (s, a)) (funext fun i : Fin n => h i i.2)

theorem map_value (φ : cube n ⊗ A ⟶ B) (t : ℕ → (Δ[1] : SSet.{u}).obj q) (a : A.obj q)
    {r : SimplexCategoryᵒᵖ} (θ : q ⟶ r) :
    B.map θ (value φ t a) = value φ (fun i => (Δ[1] : SSet.{u}).map θ (t i)) (A.map θ a) :=
  (NatTrans.naturality_apply φ θ _).symm

/-- The sequence of the first `n` terms, continued by `0`. -/
def extend (s : (cube.{u} n).obj q) (i : ℕ) : (Δ[1] : SSet.{u}).obj q :=
  if h : i < n then s ⟨i, h⟩ else stdSimplex.const 1 0 q

theorem map_extend (s : (cube.{u} n).obj q) {r : SimplexCategoryᵒᵖ} (θ : q ⟶ r) (i : ℕ) :
    extend ((cube n).map θ s) i = (Δ[1] : SSet.{u}).map θ (extend s i) := by
  unfold extend
  split_ifs <;> rfl

theorem value_extend (φ : cube n ⊗ A ⟶ B) (s : (cube.{u} n).obj q) (a : A.obj q) :
    value φ (extend s) a = φ.app q (s, a) :=
  congrArg (fun s => φ.app q (s, a)) (funext fun i : Fin n => dif_pos i.2)

/-- Maps are equal if their values are. -/
theorem value_ext {φ ψ : cube n ⊗ A ⟶ B} (h : ∀ ⦃q⦄ (t : ℕ → (Δ[1] : SSet.{u}).obj q) (a : A.obj q),
    value φ t a = value ψ t a) : φ = ψ := by
  refine NatTrans.ext (funext fun q => ConcreteCategory.hom_ext _ _ fun x => ?_)
  have := h (extend x.1) x.2
  rwa [value_extend, value_extend] at this

/-- A map out of `Δ[1]⁰ × A` as a map out of `A`. -/
def single (φ : cube 0 ⊗ A ⟶ B) : A ⟶ B where
  app q := ↾fun a => value φ (fun _ => stdSimplex.const 1 0 q) a
  naturality q _ θ := ConcreteCategory.hom_ext _ _ fun a =>
    (map_value φ (fun _ => stdSimplex.const 1 0 q) a θ).symm

theorem value_eq_single (φ : cube 0 ⊗ A ⟶ B) (t : ℕ → (Δ[1] : SSet.{u}).obj q) (a : A.obj q) :
    value φ t a = (single φ).app q a :=
  value_congr φ (t' := fun _ => stdSimplex.const 1 0 q) (fun i h => (Nat.not_lt_zero i h).elim) a

end Value

variable {J : Type u} [SmallCategory J]

/-! ### Strict diagrams -/

section Strict

open CartesianMonoidalCategory

variable (X : J ⥤ SSet.{u})

theorem map_congr {x z : J} {f g : x ⟶ z} (h : f = g) {q : SimplexCategoryᵒᵖ}
    (a : (X.obj x).obj q) : (X.map f).app q a = (X.map g).app q a := by rw [h]

/-- A strict diagram. -/
def ofFunctor : CoherentDiagram J where
  obj := X.obj
  map _ _ _ f p := snd _ _ ≫ X.map (f ≫ composePath p)
  map_id x q _ a := (map_congr X (Category.id_comp (𝟙 x)) a).trans (by rw [X.map_id]; rfl)
  map_id_comp f p q _ a := map_congr X (g := f ≫ composePath p) (by simp) a
  isCoherent x q _ a y f :=
    ⟨fun z z' g p _ => map_congr X (g := (f ≫ g) ≫ composePath p) (by simp) a,
      fun _ _ _ _ p g g' p' _ =>
        map_congr X (g := f ≫ composePath ((p.cons (g ≫ g')).comp p')) (by simp) a,
      fun _ _ p p' => map_congr X (g := f ≫ composePath (p.comp p')) (by simp) a,
      fun _ _ _ p g p' _ => (map_congr X (g := (f ≫ composePath p) ≫ g ≫ composePath p')
        (by simp) a).trans (by rw [X.map_comp]; rfl)⟩

end Strict

/-! ### Deformed values -/

section Transfer

variable (X : J ⥤ SSet.{u}) {Y : J → SSet.{u}} (i : ∀ j, Y j ⟶ X.obj j) (r : ∀ j, X.obj j ⟶ Y j)
  (H : ∀ j, X.obj j ⊗ Δ[1] ⟶ X.obj j)

/-- The maps of `X` along a sequence of morphisms, with the homotopies `H` before each. -/
def travel {y : J} {q : SimplexCategoryᵒᵖ} (t : ℕ → (Δ[1] : SSet.{u}).obj q) (a : (X.obj y).obj q) :
    ∀ {z : J}, Quiver.Path y z → (X.obj z).obj q
  | _, .nil => a
  | _, .cons p f => (X.map f).app q ((H _).app q (travel t a p, t p.length))

theorem travel_comp {x y z : J} {q : SimplexCategoryᵒᵖ} (t : ℕ → (Δ[1] : SSet.{u}).obj q)
    (a : (X.obj x).obj q) (p : Quiver.Path x y) (p' : Quiver.Path y z) :
    travel X H t a (p.comp p') = travel X H (fun k => t (p.length + k)) (travel X H t a p) p' := by
  induction p' with
  | nil => rfl
  | cons p' f ih =>
    simp only [travel, Quiver.Path.comp_cons, ih, Quiver.Path.length_comp]

theorem travel_congr {x y : J} {q : SimplexCategoryᵒᵖ} {t t' : ℕ → (Δ[1] : SSet.{u}).obj q}
    (a : (X.obj x).obj q) (p : Quiver.Path x y) (h : ∀ k < p.length, t k = t' k) :
    travel X H t a p = travel X H t' a p := by
  induction p with
  | nil => rfl
  | cons p f ih =>
    simp only [travel, ih fun k hk => h k (hk.trans p.length.lt_succ_self),
      h _ p.length.lt_succ_self]

theorem map_travel {x y : J} {q : SimplexCategoryᵒᵖ} (t : ℕ → (Δ[1] : SSet.{u}).obj q)
    (a : (X.obj x).obj q) (p : Quiver.Path x y) {r : SimplexCategoryᵒᵖ} (θ : q ⟶ r) :
    (X.obj y).map θ (travel X H t a p) =
      travel X H (fun k => (Δ[1] : SSet.{u}).map θ (t k)) ((X.obj x).map θ a) p := by
  induction p with
  | nil => rfl
  | cons p f ih =>
    refine (NatTrans.naturality_apply (X.map f) θ _).symm.trans (congrArg ((X.map f).app r) ?_)
    refine (NatTrans.naturality_apply (H _) θ _).symm.trans (congrArg ((H _).app r) ?_)
    exact Prod.ext ih rfl

variable {H}

/-- The maximum of two simplices of `Δ[1]`. -/
def max {q : SimplexCategoryᵒᵖ} (s t : (Δ[1] : SSet.{u}).obj q) : (Δ[1] : SSet.{u}).obj q :=
  stdSimplex.objMk (stdSimplex.asOrderHom s ⊔ stdSimplex.asOrderHom t)

variable {X} in
theorem travel_max (hm : ∀ ⦃j : J⦄ ⦃q : SimplexCategoryᵒᵖ⦄ (a : (X.obj j).obj q)
    (s s' : (Δ[1] : SSet.{u}).obj q),
      (H j).app q ((H j).app q (a, s), s') = (H j).app q (a, max s s'))
    {x y z : J} {q : SimplexCategoryᵒᵖ} {t t' : ℕ → (Δ[1] : SSet.{u}).obj q}
    {s : (Δ[1] : SSet.{u}).obj q} (h : t' 0 = max s (t 0)) (h' : ∀ k, t' (k + 1) = t (k + 1))
    (a : (X.obj x).obj q) (p : Quiver.Path x y) (f : y ⟶ z) :
    travel X H t ((H x).app q (a, s)) (p.cons f) = travel X H t' a (p.cons f) := by
  induction p generalizing z with
  | nil => exact congrArg ((X.map f).app q) ((hm a s (t 0)).trans (by rw [← h]; rfl))
  | cons p g ih =>
    refine congrArg ((X.map f).app q) (congrArg ((H _).app q) ?_)
    exact Prod.ext (ih g) (h' _).symm

variable (H)

/-- `H` deforms `X` onto `Y`, and it is an action of the maximum. -/
def IsDeformation : Prop :=
  (∀ ⦃j : J⦄ ⦃q : SimplexCategoryᵒᵖ⦄ (a : (Y j).obj q) (s : (Δ[1] : SSet.{u}).obj q),
    (r j).app q ((i j).app q a) = a ∧ (H j).app q ((i j).app q a, s) = (i j).app q a) ∧
  ∀ ⦃j : J⦄ ⦃q : SimplexCategoryᵒᵖ⦄ (a : (X.obj j).obj q) (s s' : (Δ[1] : SSet.{u}).obj q),
    (H j).app q (a, stdSimplex.const 1 0 q) = a ∧
      (H j).app q (a, stdSimplex.const 1 1 q) = (i j).app q ((r j).app q a) ∧
      (r j).app q ((H j).app q (a, s)) = (r j).app q a ∧
      (H j).app q ((H j).app q (a, s), s') = (H j).app q (a, max s s')

/-- The maps of the transferred diagram. -/
def transferMap (x : J) : ChainFamily (coyoneda.obj (op x)) (Y x) Y := fun y z f p =>
  { app q := ↾fun u => (r z).app q
      (travel X H (extend u.1) ((X.map (show x ⟶ y from f)).app q ((i x).app q u.2)) p)
    naturality q q' θ := ConcreteCategory.hom_ext _ _ fun u => by
      refine Eq.trans (congrArg ((r z).app q') ?_) (NatTrans.naturality_apply (r z) θ _)
      rw [map_travel]
      have h₁ := NatTrans.naturality_apply (i x) θ u.2
      have h₂ := NatTrans.naturality_apply (X.map (show x ⟶ y from f)) θ ((i x).app q u.2)
      rw [← h₂, ← h₁]
      exact congrArg (travel X H · _ p) (funext fun k => map_extend u.1 θ k) }

variable {X i r H}

theorem value_transferMap {x y z : J} (f : x ⟶ y) (p : Quiver.Path y z) {q : SimplexCategoryᵒᵖ}
    (t : ℕ → (Δ[1] : SSet.{u}).obj q) (a : (Y x).obj q) :
    value (transferMap X i r H x f p) t a =
      (r z).app q (travel X H t ((X.map f).app q ((i x).app q a)) p) :=
  congrArg ((r z).app q) (travel_congr X H _ p fun _ hk => dif_pos hk)

theorem map_id_app {x : J} {q : SimplexCategoryᵒᵖ} (a : (X.obj x).obj q) :
    (X.map (𝟙 x)).app q a = a := by
  rw [X.map_id]
  rfl

theorem map_comp_app {x y z : J} (f : x ⟶ y) (g : y ⟶ z) {q : SimplexCategoryᵒᵖ}
    (a : (X.obj x).obj q) : (X.map (f ≫ g)).app q a = (X.map g).app q ((X.map f).app q a) := by
  rw [X.map_comp]
  rfl

/-- The transferred diagram. -/
def transfer (h : IsDeformation X i r H) : CoherentDiagram J where
  obj := Y
  map := transferMap X i r H
  map_id x q t a := by
    rw [value_transferMap, map_id_app]
    exact (h.1 a (t 0)).1
  map_id_comp {x y z} f p q t a := by
    rw [value_transferMap, value_transferMap, map_id_app, travel_comp]
    exact congrArg ((r z).app q) (congrArg₂ (travel X H · · p)
      (funext fun k => congrArg t (Nat.add_comm 1 k))
      (congrArg ((X.map f).app q) (h.1 a (t 0)).2))
  isCoherent x q t a y f := by
    refine ⟨fun z z' g p ht => ?_, fun z z' z'' v p g g' p' ht => ?_, fun z v p p' => ?_,
      fun z z' v p g p' ht => ?_⟩
    · rw [value_transferMap, value_transferMap, travel_comp]
      refine congrArg ((r z').app q) (congrArg₂ (travel X H · · p)
        (funext fun k => congrArg t (Nat.add_comm 1 k)) ?_)
      refine Eq.trans (congrArg ((X.map g).app q) ?_) (map_comp_app f g _).symm
      exact (congrArg (fun s => (H y).app q (_, s)) ht).trans (h.2 _ (t 0) (t 0)).1
    · rw [value_transferMap, value_transferMap, travel_comp, travel_comp]
      refine congrArg ((r v).app q) (congrArg₂ (travel X H · · p') (funext fun k => ?_) ?_)
      · refine Eq.trans ?_ (if_neg (Nat.not_lt.2 (Nat.le_add_right _ k))).symm
        exact congrArg t (Nat.add_right_comm _ _ _)
      · refine Eq.trans (congrArg ((X.map g').app q) ?_) (map_comp_app g g' _).symm
        refine ((congrArg (fun s => (H z').app q (_, s)) ht).trans
          (h.2 _ (t 0) (t 0)).1).trans ?_
        refine congrArg ((X.map g).app q) (congrArg ((H z).app q) (Prod.ext ?_ ?_))
        · exact travel_congr X H _ p fun k hk => (if_pos (hk.trans p.length.lt_succ_self)).symm
        · exact (if_pos p.length.lt_succ_self).symm
    · rw [value_transferMap, value_transferMap, travel_comp, travel_comp]
      have hp : travel X H (merge p.length t) ((X.map f).app q ((i x).app q a)) p =
          travel X H t ((X.map f).app q ((i x).app q a)) p :=
        travel_congr X H _ p fun k hk => if_pos hk
      rw [hp]
      cases p' with
      | nil => exact (congrArg ((r z).app q) (map_id_app _)).trans (h.2 _ (t p.length) (t 0)).2.2.1
      | cons p' g =>
        refine congrArg ((r v).app q) ((congrArg (travel X H _ · (p'.cons g)) (map_id_app _)).trans
          (travel_max (fun j q a s s' => (h.2 a s s').2.2.2) ?_ (fun k => ?_) _ p' g))
        · exact (if_neg (Nat.lt_irrefl _)).trans (if_pos rfl)
        · refine (if_neg (Nat.not_lt.2 (Nat.le_add_right _ _))).trans ((if_neg (by omega)).trans ?_)
          exact congrArg t (by simp only [Quiver.Path.length_cons]; omega)
    · rw [value_transferMap, travel_comp]
      refine Eq.trans ?_ (value_transferMap g p' _ _).symm
      refine congrArg ((r v).app q) (congrArg (travel X H _ · p') (congrArg ((X.map g).app q) ?_))
      exact (congrArg (fun s => (H z).app q (_, s)) ht).trans ((h.2 _ (t 0) (t 0)).2.1.trans
        (congrArg ((i z).app q) (value_transferMap f p t a).symm))

end Transfer

section Example

/-- The intervals at `0` and `2`, and a point at `1`. -/
def middle : Fin 3 → SSet.{0} := ![Δ[1], Δ[0], Δ[1]]

/-- The point is the vertex `1` of the interval. -/
def middleIn : ∀ j, middle j ⟶ Δ[1]
  | 0 => 𝟙 _
  | 1 => SSet.const (stdSimplex.obj₀Equiv.symm 1)
  | 2 => 𝟙 _

/-- The retraction. -/
def middleOut : ∀ j, Δ[1] ⟶ middle j
  | 0 => 𝟙 _
  | 1 => SSet.const (stdSimplex.obj₀Equiv.symm 0)
  | 2 => 𝟙 _

/-- The contraction of the interval to the vertex `1`. -/
def contract : Fin 3 → ((Δ[1] ⊗ Δ[1] : SSet.{0}) ⟶ Δ[1])
  | 0 => CartesianMonoidalCategory.fst _ _
  | 1 => { app q := ↾fun x => max x.1 x.2 }
  | 2 => CartesianMonoidalCategory.fst _ _

theorem max_zero {q : SimplexCategoryᵒᵖ} (s : (Δ[1] : SSet.{0}).obj q) :
    max s (stdSimplex.const 1 0 q) = s :=
  congrArg stdSimplex.objMk (a₂ := stdSimplex.asOrderHom s)
    (sup_eq_left.2 fun i => Fin.zero_le (stdSimplex.asOrderHom s i))

theorem max_one {q : SimplexCategoryᵒᵖ} (s : (Δ[1] : SSet.{0}).obj q) :
    max s (stdSimplex.const 1 1 q) = stdSimplex.const 1 1 q :=
  congrArg stdSimplex.objMk (sup_eq_right.2 fun i => Fin.le_last (stdSimplex.asOrderHom s i))

theorem one_max {q : SimplexCategoryᵒᵖ} (s : (Δ[1] : SSet.{0}).obj q) :
    max (stdSimplex.const 1 1 q) s = stdSimplex.const 1 1 q :=
  congrArg stdSimplex.objMk (sup_eq_left.2 fun i => Fin.le_last (stdSimplex.asOrderHom s i))

theorem isDeformation_middle :
    IsDeformation ((Functor.const (Fin 3)).obj Δ[1]) middleIn middleOut contract := by
  have h {q} (a b : (Δ[0] : SSet.{0}).obj q) : a = b :=
    stdSimplex.ext (d := q.unop.len) _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _
  refine ⟨fun j q a s => ?_, fun j q a s s' => ?_⟩
  · match j with
    | 0 => exact ⟨rfl, rfl⟩
    | 1 => exact ⟨h _ _, one_max s⟩
    | 2 => exact ⟨rfl, rfl⟩
  · match j with
    | 0 => exact ⟨rfl, rfl, rfl, rfl⟩
    | 1 => exact ⟨max_zero a, max_one a, h _ _, congrArg stdSimplex.objMk (sup_assoc _ _ _)⟩
    | 2 => exact ⟨rfl, rfl, rfl, rfl⟩

/-- **A homotopy coherent diagram that is not strict.** -/
theorem exists_not_strict : ∃ (F : CoherentDiagram (Fin 3)) (f : (0 : Fin 3) ⟶ 1)
    (g : (1 : Fin 3) ⟶ 2) (t : ℕ → (Δ[1] : SSet.{0}) _⦋0⦌) (a : (F.obj 0) _⦋0⦌),
      value (F.map 1 g .nil) t (value (F.map 0 f .nil) t a) ≠ value (F.map 0 (f ≫ g) .nil) t a :=
  ⟨transfer isDeformation_middle, homOfLE (by decide), homOfLE (by decide),
    fun _ => stdSimplex.const 1 0 _, stdSimplex.const 1 0 (op ⦋0⦌), fun h =>
      absurd (congrArg (fun s : (Δ[1] : SSet.{0}) _⦋0⦌ => s 0) h) (by decide)⟩

end Example

/-! ### The values of the rigidification -/

/-- The sequence `s, t 0, t 1, …`. -/
def prepend {α : Type*} (s : α) (t : ℕ → α) : ℕ → α
  | 0 => s
  | i + 1 => t i

theorem skip_succ_prepend {α : Type*} (s : α) (t : ℕ → α) (i : ℕ) :
    skip (i + 1) (prepend s t) = prepend s (skip i t) := by
  funext k
  cases k with
  | zero => exact if_pos i.succ_pos
  | succ k => exact if_congr Nat.succ_lt_succ_iff rfl rfl

theorem merge_succ_prepend {q : SimplexCategoryᵒᵖ} (s : (Δ[1] : SSet.{u}).obj q)
    (t : ℕ → (Δ[1] : SSet.{u}).obj q) (i : ℕ) :
    merge (i + 1) (prepend s t) = prepend s (merge i t) := by
  funext k
  cases k with
  | zero => exact if_pos i.succ_pos
  | succ k => exact if_congr Nat.succ_lt_succ_iff rfl (if_congr Nat.succ_inj rfl rfl)

section Slide

variable {F : CoherentDiagram J} {j : J} {A : SSet.{u}} (s : A ⟶ Δ[1])
  (φ : ChainFamily (coyoneda.obj (op j)) A F.obj)

/-- The family `φ` at the sequences that start with the identity, with first coordinate `s`. -/
def slide : ChainFamily (coyoneda.obj (op j)) A F.obj := fun _ _ f p =>
  { app q := ↾fun x =>
      value (φ (𝟙 j) (f.toPath.comp p)) (prepend (s.app q x.2) (extend x.1)) x.2
    naturality q r θ := ConcreteCategory.hom_ext _ _ fun x => by
      refine Eq.trans ?_ (map_value (φ (𝟙 j) (f.toPath.comp p)) (prepend (s.app q x.2) (extend x.1))
        x.2 θ).symm
      refine congrArg (value (φ (𝟙 j) (f.toPath.comp p)) · (A.map θ x.2)) (funext fun i => ?_)
      cases i
      exacts [NatTrans.naturality_apply s θ x.2, map_extend x.1 θ _] }

theorem value_slide {x z : J} (f : j ⟶ x) (p : Quiver.Path x z) {q : SimplexCategoryᵒᵖ}
    (t : ℕ → (Δ[1] : SSet.{u}).obj q) (a : A.obj q) :
    value (slide s φ f p) t a =
      value (φ (𝟙 j) (f.toPath.comp p)) (prepend (s.app q a) t) a := by
  refine value_congr (φ (𝟙 j) (f.toPath.comp p))
    (t := prepend (s.app q a) (extend fun i : Fin p.length => t i)) (fun i h => ?_) a
  cases i with
  | zero => rfl
  | succ i =>
    rw [Quiver.Path.length_comp] at h
    exact dif_pos (Nat.lt_of_succ_lt_succ (h.trans_eq (Nat.add_comm _ _)))

theorem isCoherent_slide (h : φ.IsCoherent F.map) : (slide s φ).IsCoherent F.map := by
  intro q t a x f
  have hl {y : J} (p : Quiver.Path x y) : (f.toPath.comp p).length = p.length + 1 :=
    (Quiver.Path.length_comp _ _).trans (Nat.add_comm _ _)
  have hp {y z : J} (p : Quiver.Path x y) (p' : Quiver.Path y z) :
      f.toPath.comp (p.comp p') = (f.toPath.comp p).comp p' := (Quiver.Path.comp_assoc _ _ _).symm
  obtain ⟨-, h₂, h₃, h₄⟩ := h (prepend (s.app q a) t) a (𝟙 j)
  refine ⟨fun y z g p ht => ?_, fun y y' y'' z p g g' p' ht => ?_, fun y z p p' => ?_,
    fun y y' z p g p' ht => ?_⟩
  · rw [value_slide, value_slide, hp]
    exact (h₂ .nil f g p ht).trans (congrArg (value _ · a) (skip_succ_prepend _ _ _))
  · rw [value_slide, value_slide, hp, hp, ← skip_succ_prepend, ← hl]
    exact h₂ (f.toPath.comp p) g g' p'
      ((congrArg (prepend (s.app q a) t) (hl (p.cons g))).trans ht)
  · rw [value_slide, value_slide, hp, hp, ← merge_succ_prepend, ← hl]
    exact h₃ (f.toPath.comp p) p'
  · rw [value_slide, value_slide, hp]
    refine (h₄ (f.toPath.comp p) g p' (by rwa [hl])).trans (congrArg (value (F.map y g p') · _)
      (funext fun i => congrArg (prepend (s.app q a) t) (a₂ := p.length + 1 + i + 1) ?_))
    exact (congrArg (· + 1 + i) (hl p)).trans (Nat.succ_add _ _)

end Slide

section Rigidify

variable (F : CoherentDiagram J) (j : J)

/-- An element of `F j` gives a family. -/
def unit : F.obj j ⟶ F.rigidify.obj j where
  app q := ↾fun a => ⟨fun x z f p => cube p.length ◁ SSet.yonedaEquiv.symm a ≫ F.map j f p,
    fun r t b => F.isCoherent j t ((SSet.yonedaEquiv.symm a).app r b)⟩
  naturality q r θ := ConcreteCategory.hom_ext _ _ fun a => Subtype.ext <| by
    funext x z f p
    exact congrArg (cube p.length ◁ · ≫ F.map j f p)
      (SSet.yonedaEquiv_symm_naturality_left θ.unop a).symm

/-- Evaluation at the identity of `j`. -/
def eval : F.rigidify.obj j ⟶ F.obj j where
  app _ := ↾fun φ => SSet.yonedaEquiv (single (φ.1 (𝟙 j) .nil))
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun φ =>
    (SSet.yonedaEquiv_naturality θ.unop (single (φ.1 (𝟙 j) .nil))).symm

/-- The homotopy that pulls a family back to its value at the identity. -/
def homotopy : F.rigidify.obj j ⊗ Δ[1] ⟶ F.rigidify.obj j where
  app q := ↾fun x => ⟨slide (SSet.yonedaEquiv.symm x.2) x.1.1, isCoherent_slide _ _ x.1.2⟩
  naturality q r θ := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext <| by
    funext y z f p
    refine value_ext fun i t a => (value_slide _ _ f p t a).trans
      (Eq.trans ?_ (value_slide _ _ f p t ((stdSimplex.map θ.unop).app i a)).symm)
    exact congrArg (fun s : stdSimplex.obj r.unop ⟶ Δ[1] => value (x.1.1 (𝟙 j) (f.toPath.comp p))
      (prepend (s.app i a) t) ((stdSimplex.map θ.unop).app i a))
        (SSet.yonedaEquiv_symm_naturality_left θ.unop x.2).symm

variable {F j} in
theorem value_homotopy {q r : SimplexCategoryᵒᵖ} (φ : (F.rigidify.obj j).obj q)
    (s : (Δ[1] : SSet.{u}).obj q) {x z : J} (f : j ⟶ x) (p : Quiver.Path x z)
    (t : ℕ → (Δ[1] : SSet.{u}).obj r) (a : (stdSimplex.obj q.unop).obj r) :
    value (((homotopy F j).app q (φ, s)).1 f p) t a =
      value (φ.1 (𝟙 j) (f.toPath.comp p)) (prepend ((SSet.yonedaEquiv.symm s).app r a) t) a :=
  value_slide _ _ f p t a

/-- The values of the rigidification are deformed onto those of the diagram. -/
theorem isDeformation_rigidify :
    IsDeformation F.rigidify (unit F) (eval F) (homotopy F) := by
  refine ⟨fun j q a s => ⟨?_, Subtype.ext ?_⟩,
    fun j q φ s s' => ⟨Subtype.ext ?_, Subtype.ext ?_, ?_, Subtype.ext ?_⟩⟩
  · have : single ((((unit F j).app q a).1) (𝟙 j) .nil) = SSet.yonedaEquiv.symm a :=
      NatTrans.ext (funext fun r => ConcreteCategory.hom_ext _ _ fun b =>
        F.map_id j (fun _ => stdSimplex.const 1 0 r) ((SSet.yonedaEquiv.symm a).app r b))
    exact (congrArg SSet.yonedaEquiv this).trans (SSet.yonedaEquiv.apply_symm_apply a)
  · funext x z f p
    refine value_ext fun r t b => (value_homotopy _ s f p t b).trans ?_
    exact F.map_id_comp f p (prepend ((SSet.yonedaEquiv.symm s).app r b) t)
      ((SSet.yonedaEquiv.symm a).app r b)
  · funext x z f p
    refine value_ext fun r t b => (value_homotopy φ _ f p t b).trans
      (((φ.2 _ b (𝟙 j)).1 f p rfl).trans ?_)
    exact congrArg (fun g => value (φ.1 g p) t b) (Category.id_comp f)
  · have : SSet.yonedaEquiv.symm ((eval F j).app q φ) = single (φ.1 (𝟙 j) .nil) :=
      SSet.yonedaEquiv.symm_apply_apply _
    funext x z f p
    refine value_ext fun r t b => (value_homotopy φ _ f p t b).trans
      (((φ.2 _ b (𝟙 j)).2.2.2 .nil f p rfl).trans ?_)
    exact congrArg₂ (value (F.map j f p))
      (funext fun k => congrArg (prepend (stdSimplex.const 1 1 r) t) (a₂ := k + 1)
        (Nat.add_comm _ _))
      ((value_eq_single _ _ b).trans (congrArg (fun ψ => ψ.app r b) this.symm))
  · refine congrArg SSet.yonedaEquiv (NatTrans.ext (funext fun r =>
      ConcreteCategory.hom_ext _ _ fun b => ?_))
    refine (value_homotopy φ s (𝟙 j) .nil (fun _ => stdSimplex.const 1 0 r) b).trans
      (((φ.2 _ b (𝟙 j)).2.2.1 .nil .nil).trans ?_)
    exact value_eq_single _ _ b
  · funext x z f p
    refine value_ext fun r t b => (value_homotopy _ s' f p t b).trans
      ((value_homotopy φ s (𝟙 j) _ _ b).trans (Eq.trans ?_ (value_homotopy φ _ f p t b).symm))
    refine ((φ.2 _ b (𝟙 j)).2.2.1 .nil (f.toPath.comp p)).trans ?_
    rw [Quiver.Path.nil_comp]
    refine congrArg (value (φ.1 (𝟙 j) (f.toPath.comp p)) · b) (funext fun k => ?_)
    rcases k with _ | _ <;> rfl

/-- **The values of the rigidification are those of the diagram, up to homotopy.** -/
theorem exists_homotopyEquiv : ∃ (i : F.obj j ⟶ F.rigidify.obj j) (r : F.rigidify.obj j ⟶ F.obj j),
    i ≫ r = 𝟙 _ ∧ Nonempty (Homotopy (𝟙 _) (r ≫ i)) := by
  refine ⟨unit F j, eval F j, ?_, ⟨{ h := homotopy F j, h₀ := ?_, h₁ := ?_, rel := ?_ }⟩⟩
  · exact NatTrans.ext (funext fun q => ConcreteCategory.hom_ext _ _ fun a =>
      ((isDeformation_rigidify F).1 a (stdSimplex.const 1 0 q)).1)
  · exact NatTrans.ext (funext fun q => ConcreteCategory.hom_ext _ _ fun a =>
      ((isDeformation_rigidify F).2 a (stdSimplex.const 1 0 q) (stdSimplex.const 1 0 q)).1)
  · exact NatTrans.ext (funext fun q => ConcreteCategory.hom_ext _ _ fun a =>
      ((isDeformation_rigidify F).2 a (stdSimplex.const 1 0 q) (stdSimplex.const 1 0 q)).2.1)
  · exact NatTrans.ext (funext fun q => ConcreteCategory.hom_ext _ _ fun x => False.elim x.1.2)

variable {F j} in
theorem value_travel {q r : SimplexCategoryᵒᵖ} {y : J} (f : j ⟶ y) (a : (F.obj j).obj q)
    (t : ℕ → (Δ[1] : SSet.{u}).obj q) (b : (stdSimplex.obj q.unop).obj r)
    {z z' x v : J} (p : Quiver.Path y z) (g : z ⟶ z') (w : z' ⟶ x) (p' : Quiver.Path x v)
    {t' T : ℕ → (Δ[1] : SSet.{u}).obj r}
    (hT : ∀ k ≤ p.length, T k = (SSet.yonedaEquiv.symm (t k)).app r b)
    (hT' : ∀ k, T (p.length + 1 + k) = t' k) :
    value ((travel F.rigidify (homotopy F) t ((F.rigidify.map f).app q ((unit F j).app q a))
      (p.cons g)).1 w p') t' b =
        value (F.map j f ((p.cons (g ≫ w)).comp p')) T ((SSet.yonedaEquiv.symm a).app r b) := by
  induction p generalizing z' x t' with
  | nil =>
    refine (value_homotopy _ (t 0) (g ≫ w) p' t' b).trans ((congrArg (fun h : j ⟶ y => value
      (F.map j h ((g ≫ w).toPath.comp p')) (prepend ((SSet.yonedaEquiv.symm (t 0)).app r b) t')
        ((SSet.yonedaEquiv.symm a).app r b)) (Category.comp_id f)).trans (congrArg (value
          (F.map j f ((g ≫ w).toPath.comp p')) · _) (funext fun k => ?_)))
    cases k with
    | zero => exact (hT 0 le_rfl).symm
    | succ k => exact (hT' k).symm.trans (congrArg T (Nat.add_comm _ _))
  | cons p g' ih =>
    refine (value_homotopy _ (t (p.length + 1)) (g ≫ w) p' t' b).trans ?_
    refine (ih g' (𝟙 _) ((g ≫ w).toPath.comp p') (fun k hk => hT k (hk.trans (Nat.le_succ _)))
      (fun k => ?_)).trans ?_
    · cases k with
      | zero => exact hT _ le_rfl
      | succ k => exact (congrArg T (a₂ := p.length + 1 + 1 + k) (by omega)).trans (hT' k)
    · rw [Category.comp_id, ← Quiver.Path.comp_assoc]
      rfl

theorem transfer_rigidify : transfer (isDeformation_rigidify F) = F := by
  have key : transferMap F.rigidify (unit F) (eval F) (homotopy F) = F.map := by
    funext x y z f p
    refine value_ext fun q t a => ?_
    rw [value_transferMap]
    refine (congrArg SSet.yonedaEquiv (NatTrans.ext (funext fun r =>
      ConcreteCategory.hom_ext _ _ fun b => ?_))).trans
        (SSet.yonedaEquiv.apply_symm_apply (value (F.map x f p) t a))
    refine Eq.trans ?_ (map_value (F.map x f p) t a (stdSimplex.objEquiv b).op).symm
    let T (k : ℕ) : (Δ[1] : SSet.{u}).obj r := (SSet.yonedaEquiv.symm (t k)).app r b
    cases p with
    | nil =>
      refine (value_eq_single _ T b).symm.trans ?_
      exact congrArg (fun h : x ⟶ _ => value (F.map x h .nil) T ((SSet.yonedaEquiv.symm a).app r b))
        (Category.comp_id f)
    | cons p g =>
      refine (value_eq_single _ (fun k => T (p.length + 1 + k)) b).symm.trans
        ((value_travel f a t b p g (𝟙 _) .nil (T := T) (fun _ _ => rfl) fun _ => rfl).trans ?_)
      rw [Category.comp_id]
      rfl
  unfold transfer
  cases F
  congr

/-- **The rigidification determines the diagram:** a deformation of its values gives the diagram
back. -/
theorem exists_transfer_eq : ∃ (i : ∀ j, F.obj j ⟶ F.rigidify.obj j)
    (r : ∀ j, F.rigidify.obj j ⟶ F.obj j) (H : ∀ j, F.rigidify.obj j ⊗ Δ[1] ⟶ F.rigidify.obj j)
    (h : IsDeformation F.rigidify i r H), transfer h = F :=
  ⟨_, _, _, _, transfer_rigidify F⟩

end Rigidify

section StrictMap

variable (X : J ⥤ SSet.{u})

/-- A strict diagram maps to its rigidification. -/
def toRigidify : X ⟶ (ofFunctor X).rigidify where
  app := unit (ofFunctor X)
  naturality j i v := by
    refine NatTrans.ext (funext fun q => ConcreteCategory.hom_ext _ _ fun a => Subtype.ext ?_)
    funext y z f p
    refine value_ext fun r t b => ?_
    refine (congrArg (fun s => (X.map (f ≫ composePath p)).app r (s.app r b))
      (SSet.yonedaEquiv_symm_comp a (X.map v)).symm).trans ?_
    refine (map_comp_app v (f ≫ composePath p) _).symm.trans ?_
    exact map_congr X (Category.assoc v f (composePath p)).symm _

end StrictMap

/-! ### The objects under `j` -/

section Restrict

/-- A map out of `Δ[1]ᵐ × A` as a map out of `Δ[1]ⁿ × A`. -/
def resize {m : ℕ} {A B : SSet.{u}} (φ : cube m ⊗ A ⟶ B) (n : ℕ) : cube n ⊗ A ⟶ B where
  app _ := ↾fun u => value φ (extend u.1) u.2
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun u =>
    (congrArg (value φ · (A.map θ u.2)) (funext (map_extend u.1 θ))).trans
      (map_value φ (extend u.1) u.2 θ).symm

theorem value_resize {m n : ℕ} (h : m ≤ n) {A B : SSet.{u}} (φ : cube m ⊗ A ⟶ B)
    {q : SimplexCategoryᵒᵖ} (t : ℕ → (Δ[1] : SSet.{u}).obj q) (a : A.obj q) :
    value (resize φ n) t a = value φ t a :=
  value_congr φ (t := extend fun i : Fin n => t i) (fun _ hi => dif_pos (hi.trans_le h)) a

variable {K : Type u} [SmallCategory K] (F : CoherentDiagram J) (G : K ⥤ J)

theorem length_mapPath {x y : K} (p : Quiver.Path x y) :
    (G.toPrefunctor.mapPath p).length = p.length := by
  induction p with
  | nil => rfl
  | cons p f ih => exact congrArg (· + 1) ih

variable {F G} {W : J ⥤ Type u} {W' : K ⥤ Type u} {A : SSet.{u}}

/-- The restriction of a family of maps along `G`. -/
def restrictFamily (α : W' ⟶ G ⋙ W) (φ : ChainFamily W A F.obj) :
    ChainFamily W' A (F.obj ∘ G.obj) := fun x _ w p =>
  resize (φ (α.app x w) (G.toPrefunctor.mapPath p)) p.length

theorem value_restrictFamily (α : W' ⟶ G ⋙ W) (φ : ChainFamily W A F.obj) {x z : K}
    (w : W'.obj x) (p : Quiver.Path x z) {q : SimplexCategoryᵒᵖ}
    (t : ℕ → (Δ[1] : SSet.{u}).obj q) (a : A.obj q) :
    value (restrictFamily α φ w p) t a =
      value (φ (α.app x w) (G.toPrefunctor.mapPath p)) t a :=
  value_resize (length_mapPath G p).le _ t a

variable (F G) in
/-- The maps of the restriction of `F` along `G`. -/
def restrictMap (x : K) : ChainFamily (coyoneda.obj (op x)) (F.obj (G.obj x)) (F.obj ∘ G.obj) :=
  restrictFamily (G := G) (W := coyoneda.obj (op (G.obj x)))
    { app _ := ↾fun f => G.map f
      naturality _ _ f := ConcreteCategory.hom_ext _ _ fun g => G.map_comp g f } (F.map (G.obj x))

theorem value_restrictMap {x y z : K} (f : x ⟶ y) (p : Quiver.Path y z) {q : SimplexCategoryᵒᵖ}
    (t : ℕ → (Δ[1] : SSet.{u}).obj q) (a : (F.obj (G.obj x)).obj q) :
    value (restrictMap F G x f p) t a =
      value (F.map (G.obj x) (G.map f) (G.toPrefunctor.mapPath p)) t a :=
  value_resize (length_mapPath G p).le _ t a

theorem isCoherent_restrictFamily (α : W' ⟶ G ⋙ W) {φ : ChainFamily W A F.obj}
    (h : φ.IsCoherent F.map) : (restrictFamily α φ).IsCoherent (restrictMap F G) := by
  intro q t a x w
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h t a (α.app x w)
  refine ⟨fun y z f p ht => ?_, fun y y' y'' z p f g p' ht => ?_, fun y z p p' => ?_,
    fun y y' z p f p' ht => ?_⟩
  · rw [value_restrictFamily, value_restrictFamily, Prefunctor.mapPath_comp]
    exact (h₁ (G.map f) _ ht).trans (congrArg (fun v => value (φ v (G.toPrefunctor.mapPath p))
      (skip 0 t) a) (NatTrans.naturality_apply α f w).symm)
  · rw [value_restrictFamily, value_restrictFamily, Prefunctor.mapPath_comp,
      Prefunctor.mapPath_comp, ← length_mapPath G (p.cons f)]
    exact (h₂ (G.toPrefunctor.mapPath p) (G.map f) (G.map g) (G.toPrefunctor.mapPath p')
      ((congrArg t (length_mapPath G (p.cons f))).trans ht)).trans
        (congrArg (fun v => value (φ (α.app x w) (((G.toPrefunctor.mapPath p).cons v).comp
          (G.toPrefunctor.mapPath p'))) (skip _ t) a) (G.map_comp f g).symm)
  · rw [value_restrictFamily, value_restrictFamily, Prefunctor.mapPath_comp,
      Prefunctor.mapPath_comp, ← length_mapPath G p]
    exact (congrArg (fun v => value (φ (α.app x w) (((G.toPrefunctor.mapPath p).cons v).comp
      (G.toPrefunctor.mapPath p'))) t a) (G.map_id y)).trans (h₃ _ _)
  · rw [value_restrictFamily, Prefunctor.mapPath_comp]
    refine (h₄ (G.toPrefunctor.mapPath p) (G.map f) (G.toPrefunctor.mapPath p')
      ((congrArg t (length_mapPath G p)).trans ht)).trans
        (Eq.trans ?_ (value_restrictMap f p' _ _).symm)
    exact congrArg₂ (value (F.map (G.obj y) (G.map f) (G.toPrefunctor.mapPath p')))
      (funext fun i => congrArg (fun k => t (k + 1 + i)) (length_mapPath G p))
      (value_restrictFamily α φ w p t a).symm

/-- The restriction of `F` along `G`. -/
def restrict (F : CoherentDiagram J) (G : K ⥤ J) : CoherentDiagram K where
  obj := F.obj ∘ G.obj
  map := restrictMap F G
  map_id x q t a := (value_restrictMap (𝟙 x) .nil t a).trans
    ((congrArg (fun v => value (F.map (G.obj x) v .nil) t a) (G.map_id x)).trans (F.map_id _ t a))
  map_id_comp {x y z} f p q t a := by
    rw [value_restrictMap, value_restrictMap, Prefunctor.mapPath_comp]
    exact (congrArg (fun v => value (F.map (G.obj x) v ((G.map f).toPath.comp
      (G.toPrefunctor.mapPath p))) t a) (G.map_id x)).trans (F.map_id_comp _ _ t a)
  isCoherent x := isCoherent_restrictFamily _ (F.isCoherent (G.obj x))

end Restrict

section Under

variable {j : J}

/-- A morphism as one under `j`. -/
abbrev step {y z : J} (u : j ⟶ y) (f : y ⟶ z) : Under.mk u ⟶ Under.mk (u ≫ f) :=
  Under.homMk f

/-- A sequence of morphisms as one under `j`. -/
def lift {x : J} (w : j ⟶ x) :
    ∀ {z : J}, Quiver.Path x z → Σ u : j ⟶ z, Quiver.Path (Under.mk w) (Under.mk u)
  | _, .nil => ⟨w, .nil⟩
  | _, .cons p f => ⟨(lift w p).1 ≫ f, (lift w p).2.cons (step _ f)⟩

theorem mapPath_lift {x z : J} (w : j ⟶ x) (p : Quiver.Path x z) :
    (Under.forget j).toPrefunctor.mapPath (lift w p).2 = p := by
  induction p with
  | nil => rfl
  | cons p f ih => exact congrArg (Quiver.Path.cons · f) ih

theorem length_lift {x z : J} (w : j ⟶ x) (p : Quiver.Path x z) : (lift w p).2.length = p.length :=
  (length_mapPath (Under.forget j) _).symm.trans (congrArg Quiver.Path.length (mapPath_lift w p))

theorem lift_comp {x y z : J} (w : j ⟶ x) (p : Quiver.Path x y) (p' : Quiver.Path y z) :
    lift w (p.comp p') =
      ⟨(lift (lift w p).1 p').1, (lift w p).2.comp (lift (lift w p).1 p').2⟩ := by
  induction p' with
  | nil => rfl
  | cons p' f ih =>
    exact congrArg (fun s : Σ u : j ⟶ _, Quiver.Path (Under.mk w) (Under.mk u) =>
      (⟨s.1 ≫ f, s.2.cons (step _ f)⟩ :
        Σ u : j ⟶ _, Quiver.Path (Under.mk w) (Under.mk u))) ih

theorem lift_congr {x y y' z : J} {w : j ⟶ x} {u : j ⟶ y}
    (P : Quiver.Path (Under.mk w) (Under.mk u)) {v v' : j ⟶ y'} (h : v = v')
    (e : Under.mk u ⟶ Under.mk v) (e' : Under.mk u ⟶ Under.mk v') (he : e.right = e'.right)
    (p : Quiver.Path y' z) :
    (⟨(lift v p).1, (P.cons e).comp (lift v p).2⟩ :
      Σ u : j ⟶ z, Quiver.Path (Under.mk w) (Under.mk u)) =
        ⟨(lift v' p).1, (P.cons e').comp (lift v' p).2⟩ := by
  subst h
  rw [Under.UnderMorphism.ext he]

theorem lift_hom_mapPath {X Z : Under j} (P : Quiver.Path X Z) :
    lift X.hom ((Under.forget j).toPrefunctor.mapPath P) = ⟨Z.hom, P⟩ := by
  induction P with
  | nil => rfl
  | @cons Y Z P f ih =>
    refine (congrArg (fun s : Σ u : j ⟶ _, Quiver.Path X (Under.mk u) =>
      (⟨s.1 ≫ f.right, s.2.cons (step _ f.right)⟩ :
        Σ u : j ⟶ _, Quiver.Path X (Under.mk u))) ih).trans ?_
    exact lift_congr P (Under.w f) (step _ f.right) f rfl .nil

variable (F : CoherentDiagram J) (j)

/-- The objects under `j`, as elements of the functor of the morphisms out of `j`. -/
def underHom :
    (Functor.const (Under j)).obj PUnit.{u + 1} ⟶ Under.forget j ⋙ coyoneda.obj (op j) where
  app X := ↾fun _ => X.hom
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun _ => (Under.w f).symm

/-- The restriction of a family to the objects under `j`. -/
def toUnder : F.rigidify.obj j ⟶ (restrict F (Under.forget j)).coherentLimit.obj
    (op ((Functor.const _).obj PUnit)) where
  app _ := ↾fun φ => ⟨restrictFamily (underHom j) φ.1, isCoherent_restrictFamily (underHom j) φ.2⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext rfl

variable {F j} in
/-- The value of a family at a sequence under `j`. -/
def valueUnder {A : SSet.{u}} (ψ : ChainFamily ((Functor.const (Under j)).obj PUnit.{u + 1}) A
    (restrict F (Under.forget j)).obj) {x z : J} {w : j ⟶ x}
    (s : Σ u : j ⟶ z, Quiver.Path (Under.mk w) (Under.mk u)) {q : SimplexCategoryᵒᵖ}
    (t : ℕ → (Δ[1] : SSet.{u}).obj q) (a : A.obj q) : (F.obj z).obj q :=
  value (ψ PUnit.unit s.2) t a

/-- A family at the objects under `j` as one over the morphisms out of `j`. -/
def ofUnder {A : SSet.{u}} (ψ : ChainFamily ((Functor.const (Under j)).obj PUnit.{u + 1}) A
    (restrict F (Under.forget j)).obj) : ChainFamily (coyoneda.obj (op j)) A F.obj :=
  fun x z w p => resize (B := F.obj z) (ψ PUnit.unit (lift (show j ⟶ x from w) p).2) p.length

variable {F j} {A : SSet.{u}} {ψ : ChainFamily ((Functor.const (Under j)).obj PUnit.{u + 1}) A
  (restrict F (Under.forget j)).obj}

theorem value_ofUnder {x z : J} (w : j ⟶ x) (p : Quiver.Path x z) {q : SimplexCategoryᵒᵖ}
    (t : ℕ → (Δ[1] : SSet.{u}).obj q) (a : A.obj q) :
    value (ofUnder j F ψ w p) t a = valueUnder ψ (lift w p) t a :=
  value_resize (length_lift w p).le _ t a

theorem isCoherent_ofUnder (h : ψ.IsCoherent (restrict F (Under.forget j)).map) :
    (ofUnder j F ψ).IsCoherent F.map := by
  intro q t a x (w : j ⟶ x)
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h t a (x := Under.mk w) PUnit.unit
  refine ⟨fun y z f p ht => ?_, fun y y' y'' z p f g p' ht => ?_, fun y z p p' => ?_,
    fun y y' z p f p' ht => ?_⟩
  · rw [value_ofUnder]
    refine Eq.trans ?_ (value_ofUnder (w ≫ f) p (skip 0 t) a).symm
    rw [lift_comp]
    exact h₁ (step w f) (lift (w ≫ f) p).2 ht
  · rw [value_ofUnder, value_ofUnder, lift_comp, lift_comp]
    exact (h₂ (lift w p).2 (step _ f) (step _ g) (lift _ p').2
      ((congrArg (fun k => t (k + 1)) (length_lift w p)).trans ht)).trans
        (congrArg₂ (fun s k => valueUnder ψ s (skip (k + 1) t) a)
          (lift_congr (lift w p).2 (Category.assoc _ f g) (step _ f ≫ step _ g) (step _ (f ≫ g)) rfl
            p') (length_lift w p))
  · rw [value_ofUnder, value_ofUnder, lift_comp, lift_comp]
    exact (congrArg (valueUnder ψ · t a) (lift_congr (lift w p).2 (Category.comp_id _)
      (step _ (𝟙 y)) (𝟙 _) rfl p')).trans ((h₃ (lift w p).2 (lift (lift w p).1 p').2).trans
        (congrArg (fun k => valueUnder ψ ⟨_, (lift w p).2.comp (lift (lift w p).1 p').2⟩
          (merge k t) a) (length_lift w p)))
  · rw [value_ofUnder, lift_comp]
    exact ((h₄ (lift w p).2 (step _ f) (lift _ p').2
      ((congrArg t (length_lift w p)).trans ht)).trans (value_restrictMap _ _ _ _)).trans
        ((congrArg (fun r => value (F.map y f r) (fun i => t ((lift w p).2.length + 1 + i))
          (valueUnder ψ (lift w p) t a)) (mapPath_lift _ p')).trans
            (congrArg₂ (value (F.map y f p'))
              (funext fun i => congrArg (fun k => t (k + 1 + i)) (length_lift w p))
              (value_ofUnder w p t a).symm))

variable (F j)

theorem isIso_toUnder : IsIso (toUnder j F) := by
  have (q : SimplexCategoryᵒᵖ) : IsIso ((toUnder j F).app q) := by
    rw [isIso_iff_bijective]
    refine ⟨fun φ φ' h => Subtype.ext ?_, fun ψ => ⟨⟨ofUnder j F ψ.1, isCoherent_ofUnder ψ.2⟩,
      Subtype.ext ?_⟩⟩
    · funext x z w p
      refine value_ext fun r t a => ?_
      have key (φ : (F.rigidify.obj j).obj q) : value (φ.1 w p) t a =
          value (((toUnder j F).app q φ).1 PUnit.unit (lift w p).2) t a :=
        (congrArg (fun r => value (φ.1 w r) t a) (mapPath_lift w p)).symm.trans
          (value_restrictFamily (underHom j) φ.1 PUnit.unit (lift w p).2 t a).symm
      rw [key, key, h]
    · funext X Z w P
      refine value_ext fun r t a => ?_
      refine (value_restrictFamily (underHom j) (ofUnder j F ψ.1) w P t a).trans
        ((value_ofUnder X.hom _ t a).trans ?_)
      exact congrArg (valueUnder ψ.1 · t a) (lift_hom_mapPath P)
  exact NatIso.isIso_of_isIso_app _

/-- **The value of the rigidification at `j` is the coherent limit of the restriction of the diagram
to the objects under `j`.** -/
theorem nonempty_rigidify_iso : Nonempty (F.rigidify.obj j ≅
    (restrict F (Under.forget j)).coherentLimit.obj (op ((Functor.const _).obj PUnit))) :=
  have := isIso_toUnder j F
  ⟨asIso (toUnder j F)⟩

end Under

/-! ### Sets -/

section Discrete

/-- The simplex with `0` put before its vertices. -/
def cone {n m : ℕ} (x : Fin (m + 1) →o Fin (n + 1)) : Fin (m + 2) →o Fin (n + 1) :=
  ⟨Fin.cons 0 x, Fin.monotone_iff_le_succ.2 fun i => by
    cases i using Fin.cases with
    | zero => exact Fin.zero_le _
    | succ i => exact x.monotone i.castSucc_le_succ⟩

/-- A map to a set is constant along the cube. -/
theorem value_const {n m : ℕ} {A : SSet.{u}} {T : Type u}
    (φ : cube n ⊗ A ⟶ (Functor.const SimplexCategoryᵒᵖ).obj T)
    (t : ℕ → (Δ[1] : SSet.{u}) _⦋m⦌) (a : A _⦋m + 1⦌) :
    value φ t (A.map (SimplexCategory.δ 0).op a) =
      value φ (fun _ => stdSimplex.const 1 0 _)
        (A.map (SimplexCategory.const ⦋m⦌ ⦋m + 1⦌ 0).op a) := by
  let T (i : ℕ) : (Δ[1] : SSet.{u}) _⦋m + 1⦌ :=
    stdSimplex.objMk (cone (stdSimplex.asOrderHom (t i)))
  refine Eq.trans (congrArg (value φ · _) (funext fun i => ?_))
    ((map_value φ T a (SimplexCategory.δ 0).op).symm.trans
      (map_value φ T a (SimplexCategory.const ⦋m⦌ ⦋m + 1⦌ 0).op))
  exact stdSimplex.ext _ _ fun k => rfl

/-- A map from a product of simplices to a set is constant. -/
theorem value_const_stdSimplex {n m : ℕ} {T : Type u}
    (φ : cube n ⊗ Δ[m] ⟶ (Functor.const SimplexCategoryᵒᵖ).obj T) {r : ℕ}
    (t : ℕ → (Δ[1] : SSet.{u}) _⦋r⦌) (a : (Δ[m] : SSet.{u}) _⦋r⦌) :
    value φ t a =
      value φ (fun _ => stdSimplex.const 1 0 (op ⦋0⦌)) (stdSimplex.const m 0 (op ⦋0⦌)) := by
  have h : (Δ[m] : SSet.{u}).map (SimplexCategory.δ 0).op
    (stdSimplex.objMk (cone (stdSimplex.asOrderHom a))) = a := stdSimplex.ext _ _ fun k => rfl
  rw [← h, value_const]
  refine Eq.trans ?_ (map_value φ (fun _ => stdSimplex.const 1 0 (op ⦋0⦌))
    (stdSimplex.const m 0 (op ⦋0⦌)) (SimplexCategory.const ⦋r⦌ ⦋0⦌ 0).op).symm
  rfl

/-- **A homotopy coherent diagram of sets is a strict one.** -/
theorem map_comp_of_discrete (F : CoherentDiagram J) (T : J → Type u)
    (e : ∀ j, F.obj j ≅ (Functor.const SimplexCategoryᵒᵖ).obj (T j)) {x y z : J} (f : x ⟶ y)
    (g : y ⟶ z) {m : ℕ} (t : ℕ → (Δ[1] : SSet.{u}) _⦋m⦌) (a : (F.obj x) _⦋m⦌) :
    value (F.map y g .nil) t (value (F.map x f .nil) t a) = value (F.map x (f ≫ g) .nil) t a := by
  have h (t t' : ℕ → (Δ[1] : SSet.{u}) _⦋m⦌) :
      value (F.map x f g.toPath) t a = value (F.map x f g.toPath) t' a := by
    have ha : (F.obj x).map (SimplexCategory.δ 0).op ((F.obj x).σ 0 a) = a :=
      SSet.δ_comp_σ_self_apply (S := F.obj x) 0 a
    have h := (value_const (F.map x f g.toPath ≫ (e z).hom) t ((F.obj x).σ 0 a)).trans
      (value_const (F.map x f g.toPath ≫ (e z).hom) t' ((F.obj x).σ 0 a)).symm
    rw [ha] at h
    exact ((e z).app (op ⦋m⦌)).toEquiv.injective h
  have h₀ := (F.isCoherent x (fun _ => stdSimplex.const 1 0 (op ⦋m⦌)) a f).1 g .nil rfl
  have h₁ := (F.isCoherent x (fun _ => stdSimplex.const 1 1 (op ⦋m⦌)) a f).2.2.2 .nil g .nil rfl
  have hn {A B : SSet.{u}} (φ : cube 0 ⊗ A ⟶ B) (t t' : ℕ → (Δ[1] : SSet.{u}) _⦋m⦌) (a : A _⦋m⦌) :
      value φ t a = value φ t' a := value_congr φ (fun i h => (Nat.not_lt_zero i h).elim) a
  exact ((hn _ t _ _).trans (congrArg (value (F.map y g .nil) _) (hn _ t _ a))).trans
    (h₁.symm.trans ((h _ _).trans (h₀.trans (hn _ _ t a))))

variable {S W : J ⥤ Type u}

theorem map_eq_map {x z : J} {f g : x ⟶ z} (h : f = g) (a : S.obj x) : S.map f a = S.map g a := by
  rw [h]

theorem value_cons {m : ℕ} {φ : ChainFamily W Δ[m] (ofFunctor (S ⋙ Functor.const _)).obj}
    (h : φ.IsCoherent (ofFunctor (S ⋙ Functor.const _)).map) {x y z : J} (w : W.obj x)
    (p : Quiver.Path x y) (f : y ⟶ z) {r : ℕ} (t : ℕ → (Δ[1] : SSet.{u}) _⦋r⦌)
    (a : (Δ[m] : SSet.{u}) _⦋r⦌) :
    value (φ w (p.cons f)) t a = S.map f (value (φ w p) t a) := by
  have h₁ := (h (fun _ => stdSimplex.const 1 1 _) a w).2.2.2 p f .nil rfl
  have h₂ : value (φ w p) t a = value (φ w p) (fun _ => stdSimplex.const 1 1 _) a :=
    (value_const_stdSimplex (φ w p) t a).trans (value_const_stdSimplex (φ w p) _ a).symm
  rw [h₂]
  refine ((value_const_stdSimplex (φ w (p.cons f)) t a).trans
    (value_const_stdSimplex (φ w (p.cons f)) _ a).symm).trans (h₁.trans ?_)
  exact map_eq_map (Category.comp_id f) _

variable (S W)

/-- The coherent limit of a diagram of sets over the elements of `W`. -/
def limitEquiv (m : ℕ) :
    ((ofFunctor (S ⋙ Functor.const _)).coherentLimit.obj (op W)) _⦋m⦌ ≃ (W ⟶ S) where
  toFun φ :=
    { app x := ↾fun w => value (φ.1 w .nil) (fun _ => stdSimplex.const 1 0 (op ⦋0⦌))
        (stdSimplex.const m 0 (op ⦋0⦌))
      naturality x y f := ConcreteCategory.hom_ext _ _ fun w =>
        ((φ.2 (fun _ => stdSimplex.const 1 0 (op ⦋0⦌)) (stdSimplex.const m 0 (op ⦋0⦌)) w).1 f .nil
          rfl).symm.trans (value_cons φ.2 w .nil f _ _) }
  invFun η := ⟨fun x z w p => { app q := ↾fun _ => S.map (composePath p) (η.app x w) },
    fun q t a x w => ⟨fun y z f p _ => by
        refine Eq.trans ?_ (congrArg (S.map (composePath p)) (NatTrans.naturality_apply η f w)).symm
        refine (map_eq_map (g := f ≫ composePath p) (by simp) (η.app x w)).trans ?_
        rw [S.map_comp]
        rfl,
      fun _ _ _ _ p f g p' _ =>
        map_eq_map (g := composePath ((p.cons (f ≫ g)).comp p')) (by simp) _,
      fun _ _ p p' => map_eq_map (g := composePath (p.comp p')) (by simp) _,
      fun _ _ _ p f p' _ => (map_eq_map (g := composePath p ≫ f ≫ composePath p') (by simp)
        (η.app x w)).trans (by rw [S.map_comp]; rfl)⟩⟩
  left_inv φ := by
    refine Subtype.ext ?_
    funext x z w p
    refine value_ext fun r t a => ?_
    change S.map (composePath p) _ = _
    induction p with
    | nil =>
      rw [composePath_nil, S.map_id]
      exact (value_const_stdSimplex (φ.1 w .nil) (r := r.unop.len) t a).symm
    | cons p f ih =>
      rw [composePath_cons, S.map_comp]
      exact (congrArg (S.map f) ih).trans (value_cons φ.2 w p f (r := r.unop.len) t a).symm
  right_inv η := NatTrans.ext (funext fun x => ConcreteCategory.hom_ext _ _ fun w => by
    change S.map (𝟙 x) (η.app x w) = _
    rw [S.map_id]
    rfl)

/-- **The coherent limit of a diagram of sets is its limit.** Over the elements of `W`, this is the
set of the natural maps from `W`. -/
theorem nonempty_limitEquiv (m : ℕ) :
    Nonempty (((ofFunctor (S ⋙ Functor.const _)).coherentLimit.obj (op W)) _⦋m⦌ ≃ (W ⟶ S)) :=
  ⟨limitEquiv S W m⟩

end Discrete

/-! ### Simplicial functors -/

section Thickening

variable {J : Type u} [LinearOrder J]

/-! #### Chains of sets -/

section Act

variable (G : EnrichedFunctor SSet.{u} (SimplicialThickening J) SSet.{u})

/-- The map of a chain of subsets. -/
def act {i j : SimplicialThickening J} {q : SimplexCategoryᵒᵖ} (c : (nerve (i ⟶ j)).obj q)
    (a : (G.obj i).obj q) : (G.obj j).obj q :=
  (((G.map i j).app q c).app q (𝟙 q)) a

theorem map_act {i j : SimplicialThickening J} {q r : SimplexCategoryᵒᵖ} (θ : q ⟶ r)
    (c : (nerve (i ⟶ j)).obj q) (a : (G.obj i).obj q) :
    (G.obj j).map θ (act G c a) = act G ((nerve (i ⟶ j)).map θ c) ((G.obj i).map θ a) := by
  have h₁ := ConcreteCategory.congr_hom (((G.map i j).app q c).naturality θ (𝟙 q)) a
  have h₂ := congrArg (fun f => f.app r (𝟙 r) ((G.obj i).map θ a))
    (NatTrans.naturality_apply (G.map i j) θ c)
  refine h₁.symm.trans (Eq.trans ?_ h₂.symm)
  refine congrArg (fun v => ((G.map i j).app q c).app r v ((G.obj i).map θ a)) ?_
  exact (Category.id_comp θ).trans (Category.comp_id θ).symm

theorem act_id (i : SimplicialThickening J) {q : SimplexCategoryᵒᵖ} (a : (G.obj i).obj q) :
    act G ((Functor.const _).obj (𝟙 i) : (nerve (i ⟶ i)).obj q) a = a := by
  have h := ConcreteCategory.congr_hom (congrArg (fun f => f.app q) (G.map_id i)) PUnit.unit
  exact congrArg (fun f => f.app q (𝟙 q) a) h

/-- The chain of the unions. -/
def glue {i j k : SimplicialThickening J} {q : SimplexCategoryᵒᵖ}
    (c : (nerve (i ⟶ j)).obj q) (d : (nerve (j ⟶ k)).obj q) : (nerve (i ⟶ k)).obj q :=
  Functor.prod' c d ⋙ SimplicialThickening.compFunctor i j k

theorem act_glue {i j k : SimplicialThickening J} {q : SimplexCategoryᵒᵖ}
    (c : (nerve (i ⟶ j)).obj q) (d : (nerve (j ⟶ k)).obj q) (a : (G.obj i).obj q) :
    act G (glue c d) a = act G d (act G c a) := by
  let x : (nerve (i ⟶ j) ⊗ nerve (j ⟶ k)).obj q := (c, d)
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (G.map_comp i j k) q) x
  exact congrArg (fun f => f.app q (𝟙 q) a) h

end Act

/-- The sets of a chain. -/
def sets {i j : SimplicialThickening J} {q : SimplexCategoryᵒᵖ} (c : (nerve (i ⟶ j)).obj q)
    (m : Fin (q.unop.len + 1)) : Set J :=
  (Functor.obj c m).I

theorem mem_sets_glue {i j k : SimplicialThickening J} {q : SimplexCategoryᵒᵖ}
    {c : (nerve (i ⟶ j)).obj q} {d : (nerve (j ⟶ k)).obj q} {m : Fin (q.unop.len + 1)} {w : J} :
    w ∈ sets (glue c d) m ↔ w ∈ sets c m ∨ w ∈ sets d m :=
  Iff.rfl

/-- A chain is determined by its sets. -/
theorem chain_ext {i j : SimplicialThickening J} {q : SimplexCategoryᵒᵖ}
    {c d : (nerve (i ⟶ j)).obj q} (h : ∀ m w, w ∈ sets c m ↔ w ∈ sets d m) : c = d :=
  CategoryTheory.Functor.ext (fun m => SimplicialThickening.Path.ext (Set.ext (h m)))
    fun _ _ _ => InducedCategory.hom_ext (Subsingleton.elim _ _)

/-- The objects at which the morphisms of a sequence start, where their coordinate is `1`. -/
def IsStop {q : SimplexCategoryᵒᵖ} (t : ℕ → (Δ[1] : SSet.{u}).obj q)
    (m : Fin (q.unop.len + 1)) (w : J) {y : J} : ∀ {z : J}, Quiver.Path y z → Prop
  | _, .nil => False
  | _, .cons (b := v) p _ => IsStop t m w p ∨ v = w ∧ stdSimplex.asOrderHom (t p.length) m = 1

variable {q : SimplexCategoryᵒᵖ} {t t' : ℕ → (Δ[1] : SSet.{u}).obj q} {m : Fin (q.unop.len + 1)}
  {w x y z : J}

theorem IsStop.mem_Icc {p : Quiver.Path y z} (h : IsStop t m w p) : w ∈ Set.Icc y z := by
  induction p with
  | nil => exact h.elim
  | cons p f ih =>
    obtain h | ⟨rfl, -⟩ := h
    · exact ⟨(ih h).1, (ih h).2.trans (leOfHom f)⟩
    · exact ⟨leOfHom (composePath p), leOfHom f⟩

theorem isStop_mono {m' : Fin (q.unop.len + 1)} (hm : m ≤ m') {p : Quiver.Path y z}
    (h : IsStop t m w p) : IsStop t m' w p := by
  induction p with
  | nil => exact h
  | cons p f ih =>
    exact h.imp ih fun h => ⟨h.1, le_antisymm (Fin.le_last _)
      (h.2.symm.trans_le ((stdSimplex.asOrderHom (t p.length)).monotone hm))⟩

theorem isStop_congr {p : Quiver.Path y z} (h : ∀ i < p.length, t i = t' i) :
    IsStop t m w p ↔ IsStop t' m w p := by
  induction p with
  | nil => exact Iff.rfl
  | cons p f ih =>
    exact or_congr (ih fun i hi => h i (hi.trans p.length.lt_succ_self))
      (and_congr Iff.rfl (by rw [h _ p.length.lt_succ_self]))

theorem isStop_comp {p : Quiver.Path x y} {p' : Quiver.Path y z} :
    IsStop t m w (p.comp p') ↔ IsStop t m w p ∨ IsStop (fun i => t (p.length + i)) m w p' := by
  induction p' with
  | nil => exact (or_iff_left id).symm
  | cons p' f ih =>
    refine (or_congr ih ?_).trans or_assoc
    rw [Quiver.Path.length_comp]

theorem isStop_map {r : SimplexCategoryᵒᵖ} (θ : q ⟶ r) {m : Fin (r.unop.len + 1)}
    {p : Quiver.Path y z} : IsStop (fun i => (Δ[1] : SSet.{u}).map θ (t i)) m w p ↔
      IsStop t (θ.unop.toOrderHom m) w p := by
  induction p with
  | nil => exact Iff.rfl
  | cons p f ih => exact or_congr ih Iff.rfl

/-- The chain of the sets of the objects `x` and `z` and of those between where the coordinate is
`1`. -/
def chain (f : x ⟶ y) (p : Quiver.Path y z) (t : ℕ → (Δ[1] : SSet.{u}).obj q) :
    (nerve (SimplicialThickening.mk x ⟶ SimplicialThickening.mk z)).obj q where
  obj m :=
    { I := {w | w = x ∨ w = z ∨ IsStop t m w p}
      left := .inl rfl
      right := .inr (.inl rfl)
      left_le := by
        rintro _ (rfl | rfl | h)
        exacts [le_rfl, leOfHom (f ≫ composePath p), (leOfHom f).trans h.mem_Icc.1]
      le_right := by
        rintro _ (rfl | rfl | h)
        exacts [leOfHom (f ≫ composePath p), le_rfl, h.mem_Icc.2] }
  map g := ⟨⟨⟨fun _ h => h.imp_right (Or.imp_right (isStop_mono (leOfHom g)))⟩⟩⟩

theorem mem_sets_chain {f : x ⟶ y} {p : Quiver.Path y z} :
    w ∈ sets (chain f p t) m ↔ w = x ∨ w = z ∨ IsStop t m w p :=
  Iff.rfl

theorem eq_nil_or_eq_comp {V : Type*} [Quiver V] {x z : V} (p : Quiver.Path x z) :
    (∃ h : x = z, p = h ▸ .nil) ∨ ∃ (y : V) (f : x ⟶ y) (p' : Quiver.Path y z),
      p = f.toPath.comp p' := by
  induction p with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons p f ih =>
    obtain ⟨rfl, rfl⟩ | ⟨y, g, p', rfl⟩ := ih
    · exact .inr ⟨_, f, .nil, rfl⟩
    · exact .inr ⟨y, g, p'.cons f, rfl⟩

section OfSimplicialFunctor

variable (G : EnrichedFunctor SSet.{u} (SimplicialThickening J) SSet.{u})

/-- The maps of a simplicial functor. -/
def functorMap (x : J) : ChainFamily (coyoneda.obj (op x)) (G.obj ⟨x⟩) fun j => G.obj ⟨j⟩ :=
  fun y _ f p =>
    { app q := ↾fun u => act G (chain (show x ⟶ y from f) p (extend u.1)) u.2
      naturality q r θ := ConcreteCategory.hom_ext _ _ fun u => by
        refine Eq.trans (congrArg (act G · _) (chain_ext fun m w => ?_)) (map_act G θ _ _).symm
        refine or_congr Iff.rfl (or_congr Iff.rfl (Iff.trans ?_ (isStop_map θ)))
        exact isStop_congr fun i _ => map_extend u.1 θ i }

variable {G}

theorem value_functorMap (f : x ⟶ y) (p : Quiver.Path y z) (a : (G.obj ⟨x⟩).obj q) :
    value (functorMap G x f p) t a = act G (chain f p t) a :=
  congrArg (act G · a) (chain_ext fun _ _ => or_congr Iff.rfl (or_congr Iff.rfl
    (isStop_congr fun _ h => dif_pos h)))

theorem act_congr {c d : (nerve (SimplicialThickening.mk x ⟶ SimplicialThickening.mk z)).obj q}
    (h : ∀ m w, w ∈ sets c m ↔ w ∈ sets d m) (a : (G.obj ⟨x⟩).obj q) : act G c a = act G d a :=
  congrArg (act G · a) (chain_ext h)

theorem isStop_toPath_comp {f : x ⟶ y} {p : Quiver.Path y z} :
    IsStop t m w (f.toPath.comp p) ↔
      x = w ∧ stdSimplex.asOrderHom (t 0) m = 1 ∨ IsStop (skip 0 t) m w p := by
  refine isStop_comp.trans (or_congr (or_iff_right id) ?_)
  exact isStop_congr fun i _ => congrArg t (Nat.add_comm 1 i)

variable (G) in
/-- A simplicial functor as a homotopy coherent diagram. -/
def ofSimplicialFunctor : CoherentDiagram J where
  obj j := G.obj ⟨j⟩
  map := functorMap G
  map_id x q t a := by
    refine (value_functorMap (𝟙 x) .nil a).trans (Eq.trans (act_congr (fun m w => ?_) a)
      (act_id G ⟨x⟩ a))
    exact (or_congr Iff.rfl (or_iff_left id)).trans (or_self_iff)
  map_id_comp {x y z} f p q t a := by
    refine (value_functorMap (𝟙 x) (f.toPath.comp p) a).trans
      (Eq.trans (act_congr (fun m w => ?_) a) (value_functorMap f p a).symm)
    rw [mem_sets_chain, mem_sets_chain, isStop_toPath_comp]
    tauto
  isCoherent x q t a y f := by
    refine ⟨fun z z' g p ht => ?_, fun z z' z'' v p g g' p' ht => ?_, fun z v p p' => ?_,
      fun z z' v p g p' ht => ?_⟩
    · rw [value_functorMap, value_functorMap]
      refine act_congr (fun m w => ?_) a
      rw [mem_sets_chain, mem_sets_chain, isStop_toPath_comp, ht]
      exact or_congr Iff.rfl (or_congr Iff.rfl (or_iff_right fun h => Fin.zero_ne_one h.2))
    · rw [value_functorMap, value_functorMap]
      refine act_congr (fun m w => ?_) a
      rw [mem_sets_chain, mem_sets_chain, isStop_comp, isStop_comp]
      refine or_congr Iff.rfl (or_congr Iff.rfl (or_congr ((or_iff_left fun h => ?_).trans
        (isStop_congr fun i hi => (if_pos hi).symm)) (isStop_congr fun i _ => Eq.trans ?_
          (if_neg (Nat.not_lt.2 (Nat.le_add_right _ i))).symm)))
      · rw [ht] at h
        exact Fin.zero_ne_one h.2
      · exact congrArg t (Nat.add_right_comm _ _ _)
    · rw [value_functorMap, value_functorMap]
      refine act_congr (fun m w => ?_) a
      rw [mem_sets_chain, mem_sets_chain, isStop_comp, isStop_comp]
      have h : IsStop t m w p ↔ IsStop (merge p.length t) m w p :=
        isStop_congr fun i hi => (if_pos hi).symm
      obtain ⟨rfl, rfl⟩ | ⟨v', g, p', rfl⟩ := eq_nil_or_eq_comp p'
      · simp only [IsStop, ← h]
        tauto
      · have hm : stdSimplex.asOrderHom (merge p.length t (p.length + 0)) m = 1 ↔
            stdSimplex.asOrderHom (t p.length) m = 1 ∨
              stdSimplex.asOrderHom (t (p.length + 1)) m = 1 := by
          rw [show merge p.length t (p.length + 0) = max (t p.length) (t (p.length + 1)) from
            (if_neg (Nat.lt_irrefl _)).trans (if_pos rfl)]
          exact (by decide : ∀ a b : Fin 2, a ⊔ b = 1 ↔ a = 1 ∨ b = 1) _ _
        have h' : IsStop (skip 0 fun i => merge p.length t (p.length + i)) m w p' ↔
            IsStop (skip 0 fun i => t ((p.cons (𝟙 z)).length + i)) m w p' :=
          isStop_congr fun i _ => (if_neg (by omega)).trans ((if_neg (by omega)).trans
            ((if_neg (by omega)).trans (congrArg t (Nat.add_right_comm p.length (i + 1) 1))))
        rw [isStop_toPath_comp, isStop_toPath_comp, hm, h', ← h, and_or_left]
        simp only [IsStop, or_assoc]
        rfl
    · rw [value_functorMap]
      refine Eq.trans ?_ (value_functorMap g p' _).symm
      refine Eq.trans ?_ (congrArg (act G _) (value_functorMap f p a).symm)
      refine Eq.trans (act_congr (fun m w => ?_) a) (act_glue G (chain f p t)
        (chain g p' fun i => t ((p.cons g).length + i)) a)
      rw [mem_sets_glue, mem_sets_chain, mem_sets_chain, mem_sets_chain, isStop_comp, IsStop, ht]
      have h : stdSimplex.asOrderHom (stdSimplex.const 1 1 q : (Δ[1] : SSet.{u}).obj q) m = 1 := rfl
      tauto

end OfSimplicialFunctor

/-! #### The sequences of all objects between -/

/-- Every morphism of the sequence goes to the next object. -/
def IsFull {x : J} : ∀ {z : J}, Quiver.Path x z → Prop
  | _, .nil => True
  | z, .cons (b := v) r _ => IsFull r ∧ v ⋖ z

theorem isFull_nil (x : J) : IsFull (.nil : Quiver.Path x x) :=
  trivial

theorem IsFull.comp {r : Quiver.Path x y} {r' : Quiver.Path y z} (h : IsFull r) (h' : IsFull r') :
    IsFull (r.comp r') := by
  induction r' with
  | nil => exact h
  | cons r' f ih => exact ⟨ih h'.1, h'.2⟩

theorem IsFull.eq {r r' : Quiver.Path x z} (h : IsFull r) (h' : IsFull r') : r = r' := by
  induction r with
  | nil =>
    cases r' with
    | nil => rfl
    | cons r' f => exact (h'.2.lt.not_ge (leOfHom (composePath r'))).elim
  | cons r g ih =>
    cases r' with
    | nil => exact (h.2.lt.not_ge (leOfHom (composePath r))).elim
    | cons r' f =>
      obtain rfl := h.2.unique_left h'.2
      rw [ih h.1 h'.1, Subsingleton.elim g f]

theorem exists_isFull [LocallyFiniteOrder J] (h : x ≤ z) : ∃ r : Quiver.Path x z, IsFull r := by
  induction le_iff_reflTransGen_covBy.1 h with
  | refl => exact ⟨.nil, trivial⟩
  | tail h₁ h₂ ih =>
    obtain ⟨r, hr⟩ := ih (le_iff_reflTransGen_covBy.2 h₁)
    exact ⟨r.cons (homOfLE h₂.le), hr, h₂⟩

/-- A morphism may be factored, with the coordinates `0` between. -/
theorem exists_refine {x v y : J} (p : Quiver.Path x v) (r : Quiver.Path v y) (hr : r.length ≠ 0)
    (g : v ⟶ y) {z : J} (u : Quiver.Path y z) (t : ℕ → (Δ[1] : SSet.{u}).obj q) :
    ∃ t' : ℕ → (Δ[1] : SSet.{u}).obj q, ∀ {W : J ⥤ Type u} {A : SSet.{u}} {X : J → SSet.{u}}
      {φ : ChainFamily W A X} {F : ∀ x, ChainFamily (coyoneda.obj (op x)) (X x) X},
      φ.IsCoherent F → ∀ (w : W.obj x) (a : A.obj q),
        value (φ w ((p.cons g).comp u)) t a = value (φ w (p.comp (r.comp u))) t' a := by
  induction r generalizing z t with
  | nil => exact (hr rfl).elim
  | cons r f ih =>
    by_cases h : r.length = 0
    · obtain rfl := r.eq_of_length_zero h
      obtain rfl := r.eq_nil_of_length_zero h
      rw [Subsingleton.elim g f]
      exact ⟨t, fun {W A X φ F} _ w a =>
        congrArg (fun P => value (φ w P) t a) (Quiver.Path.comp_assoc p f.toPath u)⟩
    · let i := p.length + 1
      obtain ⟨t', h'⟩ := ih h (composePath r) (f.toPath.comp u)
        (fun k => if k < i then t k else if k = i then stdSimplex.const 1 0 q else t (k - 1))
      refine ⟨t', fun {W A X φ F} h w a => Eq.trans ?_ ((h' h w a).trans (congrArg
        (fun P => value (φ w (p.comp P)) t' a) (Quiver.Path.comp_assoc r f.toPath u).symm))⟩
      refine Eq.trans ?_ (((h _ a w).2.1 p (composePath r) f u ((if_neg (Nat.lt_irrefl _)).trans
        (if_pos rfl))).symm.trans (congrArg (fun P => value (φ w P) _ a)
          (Quiver.Path.comp_assoc (p.cons (composePath r)) f.toPath u)))
      rw [Subsingleton.elim g (composePath r ≫ f)]
      refine value_congr _ (fun k _ => ?_) a
      by_cases hk : k < i
      · exact ((if_pos hk).trans (if_pos hk)).symm
      · exact ((if_neg hk).trans ((if_neg (by omega)).trans (if_neg (by omega)))).symm

/-- Coherent families are equal at all sequences if they are at those of all objects between. -/
theorem value_eq_of_isFull [LocallyFiniteOrder J] {W : J ⥤ Type u} {A : SSet.{u}} {X : J → SSet.{u}}
    {φ φ' : ChainFamily W A X} {F F' : ∀ x, ChainFamily (coyoneda.obj (op x)) (X x) X}
    (h : φ.IsCoherent F) (h' : φ'.IsCoherent F') {x : J} (w : W.obj x) (a : A.obj q)
    (H : ∀ {z : J} (r : Quiver.Path x z), IsFull r → ∀ t, value (φ w r) t a = value (φ' w r) t a)
    {y z : J} (p : Quiver.Path x y) {u : Quiver.Path y z} (hu : IsFull u)
    (t : ℕ → (Δ[1] : SSet.{u}).obj q) :
    value (φ w (p.comp u)) t a = value (φ' w (p.comp u)) t a := by
  induction p generalizing z t with
  | nil =>
    rw [Quiver.Path.nil_comp]
    exact H u hu t
  | @cons v y p g ih =>
    obtain rfl | hv := (leOfHom g).eq_or_lt
    · rw [Subsingleton.elim g (𝟙 v)]
      exact ((h t a w).2.2.1 p u).trans ((ih hu _).trans ((h' t a w).2.2.1 p u).symm)
    · obtain ⟨r, hr⟩ := exists_isFull hv.le
      obtain ⟨t', ht⟩ := exists_refine p r (fun h => hv.ne (r.eq_of_length_zero h)) g u t
      exact (ht h w a).trans ((ih (hr.comp hu) t').trans (ht h' w a).symm)

/-- The coordinates of the objects at which the morphisms of a sequence start. -/
def along (s : J → (Δ[1] : SSet.{u}).obj q) {x : J} :
    ∀ {z : J}, Quiver.Path x z → ℕ → (Δ[1] : SSet.{u}).obj q
  | _, .nil, _ => stdSimplex.const 1 0 q
  | _, .cons (b := v) r _, i => if i < r.length then along s r i else s v

theorem isStop_along {s : J → (Δ[1] : SSet.{u}).obj q} {r : Quiver.Path x z} (hr : IsFull r) :
    IsStop (along s r) m w r ↔ x ≤ w ∧ w < z ∧ stdSimplex.asOrderHom (s w) m = 1 := by
  induction r with
  | nil => exact ⟨False.elim, fun h => (h.1.not_gt h.2.1)⟩
  | @cons v z r g ih =>
    have h : IsStop (along s (r.cons g)) m w r ↔ IsStop (along s r) m w r :=
      isStop_congr fun i hi => if_pos hi
    have h' : along s (r.cons g) r.length = s v := if_neg (Nat.lt_irrefl _)
    rw [IsStop, h, ih hr.1, h']
    constructor
    · rintro (⟨h₁, h₂, h₃⟩ | ⟨rfl, h₃⟩)
      · exact ⟨h₁, h₂.trans hr.2.lt, h₃⟩
      · exact ⟨leOfHom (composePath r), hr.2.lt, h₃⟩
    · rintro ⟨h₁, h₂, h₃⟩
      obtain rfl | h := (hr.2.le_of_lt h₂).eq_or_lt
      · exact .inr ⟨rfl, h₃⟩
      · exact .inl ⟨h₁, h, h₃⟩

theorem sets_mono {x z : SimplicialThickening J} (c : (nerve (x ⟶ z)).obj q) : Monotone (sets c) :=
  fun _ _ h => leOfHom (CategoryTheory.Functor.map c (homOfLE h)).hom

open Classical in
/-- The coordinate of an object in a chain. -/
noncomputable def indicator {x z : SimplicialThickening J} (c : (nerve (x ⟶ z)).obj q) (w : J) :
    (Δ[1] : SSet.{u}).obj q :=
  stdSimplex.objMk ⟨fun m => if w ∈ sets c m then 1 else 0, fun m m' h => by
    dsimp only
    split_ifs with h₁ h₂
    exacts [le_rfl, (h₂ (sets_mono c h h₁)).elim, Fin.zero_le _, le_rfl]⟩

open Classical in
theorem indicator_eq_one {x z : SimplicialThickening J} {c : (nerve (x ⟶ z)).obj q} :
    stdSimplex.asOrderHom (indicator c w) m = 1 ↔ w ∈ sets c m := by
  change (if w ∈ sets c m then (1 : Fin 2) else 0) = 1 ↔ _
  split_ifs with h
  exacts [iff_of_true rfl h, iff_of_false Fin.zero_ne_one h]

theorem simplex_ext {s s' : (Δ[1] : SSet.{u}).obj q}
    (h : ∀ m, stdSimplex.asOrderHom s m = 1 ↔ stdSimplex.asOrderHom s' m = 1) : s = s' :=
  stdSimplex.ext (d := q.unop.len) _ _ fun m =>
    (by decide : ∀ a b : Fin 2, (a = 1 ↔ b = 1) → a = b) _ _ (h m)

theorem indicator_congr {x y x' y' : SimplicialThickening J} {c : (nerve (x ⟶ y)).obj q}
    {d : (nerve (x' ⟶ y')).obj q} (h : ∀ m, w ∈ sets c m ↔ w ∈ sets d m) :
    indicator c w = indicator d w :=
  simplex_ext fun m => indicator_eq_one.trans ((h m).trans indicator_eq_one.symm)

theorem mem_Icc_of_mem_sets {x z : SimplicialThickening J} {c : (nerve (x ⟶ z)).obj q}
    (h : w ∈ sets c m) : w ∈ Set.Icc x.as z.as :=
  ⟨(CategoryTheory.Functor.obj c m).left_le w h, (CategoryTheory.Functor.obj c m).le_right w h⟩

theorem along_congr {s s' : J → (Δ[1] : SSet.{u}).obj q} {r : Quiver.Path x z} (hr : IsFull r)
    (h : ∀ w, x ≤ w → w < z → s w = s' w) {i : ℕ} (hi : i < r.length) :
    along s r i = along s' r i := by
  induction r with
  | nil => exact (Nat.not_lt_zero i hi).elim
  | cons r g ih =>
    exact ite_congr rfl (ih hr.1 fun w h₁ h₂ => h w h₁ (h₂.trans hr.2.lt))
      fun _ => h _ (leOfHom (composePath r)) hr.2.lt

theorem along_comp (s : J → (Δ[1] : SSet.{u}).obj q) (r : Quiver.Path x y) (r' : Quiver.Path y z)
    {i : ℕ} : (i < r.length → along s (r.comp r') i = along s r i) ∧
      (i < r'.length → along s (r.comp r') (r.length + i) = along s r' i) := by
  induction r' with
  | nil => exact ⟨fun _ => rfl, fun h => (Nat.not_lt_zero i h).elim⟩
  | cons r' g ih =>
    refine ⟨fun h => (if_pos ?_).trans (ih.1 h), fun h => ?_⟩
    · rw [Quiver.Path.length_comp]
      exact Nat.lt_add_right _ h
    · refine ite_congr (propext ?_) ih.2 fun _ => rfl
      rw [Quiver.Path.length_comp, Nat.add_lt_add_iff_left]

theorem along_zero (s : J → (Δ[1] : SSet.{u}).obj q) (r : Quiver.Path x z) (h : r.length ≠ 0) :
    along s r 0 = s x := by
  induction r with
  | nil => exact (h rfl).elim
  | cons r g ih =>
    by_cases hr : r.length = 0
    · obtain rfl := r.eq_of_length_zero hr
      exact if_neg (Nat.not_lt.2 hr.le)
    · exact (if_pos (Nat.pos_of_ne_zero hr)).trans (ih hr)

section ToSimplicialFunctor

theorem le_of_chain {x z : SimplicialThickening J} (c : (nerve (x ⟶ z)).obj q) : x.as ≤ z.as :=
  SimplicialThickening.Path.le (CategoryTheory.Functor.obj c 0)

variable {F : CoherentDiagram J}

theorem value_map_comp {x y y' z : J} (f : x ⟶ y) (p : Quiver.Path y y') (p' : Quiver.Path y' z)
    (t : ℕ → (Δ[1] : SSet.{u}).obj q) (ht : p'.length ≠ 0 → t p.length = stdSimplex.const 1 1 q)
    (a : (F.obj x).obj q) : value (F.map x f (p.comp p')) t a =
      value (F.map y' (𝟙 y') p') (fun i => t (p.length + i)) (value (F.map x f p) t a) := by
  obtain ⟨rfl, rfl⟩ | ⟨v, g, p', rfl⟩ := eq_nil_or_eq_comp p'
  · exact (F.map_id _ _ _).symm
  · refine Eq.trans (congrArg (fun P => value (F.map x f P) t a)
      (Quiver.Path.comp_assoc p g.toPath p').symm) (((F.isCoherent x t a f).2.2.2 p g p' ?_).trans
        (Eq.trans ?_ (F.map_id_comp g p' _ _).symm))
    · exact ht fun h => absurd ((Quiver.Path.length_comp _ _).symm.trans h) (by simp)
    · exact congrArg (value (F.map y' g p') · _) (funext fun i => congrArg t (by
        rw [Quiver.Path.length_cons]
        omega))

variable [LocallyFiniteOrder J]

variable (F) in
/-- The map of a chain. -/
noncomputable def follow {x z : SimplicialThickening J} (c : (nerve (x ⟶ z)).obj q)
    (a : (F.obj x.as).obj q) : (F.obj z.as).obj q :=
  value (F.map x.as (𝟙 x.as) (exists_isFull (le_of_chain c)).choose)
    (along (indicator c) (exists_isFull (le_of_chain c)).choose) a

theorem follow_eq {x z : SimplicialThickening J} {r : Quiver.Path x.as z.as} (hr : IsFull r)
    (c : (nerve (x ⟶ z)).obj q) (a : (F.obj x.as).obj q) :
    follow F c a = value (F.map x.as (𝟙 x.as) r) (along (indicator c) r) a :=
  congrArg (fun r => value (F.map x.as (𝟙 x.as) r) (along (indicator c) r) a)
    ((exists_isFull (le_of_chain c)).choose_spec.eq hr)

theorem follow_glue {x y z : SimplicialThickening J} (c : (nerve (x ⟶ y)).obj q)
    (d : (nerve (y ⟶ z)).obj q) (a : (F.obj x.as).obj q) :
    follow F (glue c d) a = follow F d (follow F c a) := by
  obtain ⟨r, hr⟩ := exists_isFull (le_of_chain c)
  obtain ⟨r', hr'⟩ := exists_isFull (le_of_chain d)
  have hl {w : J} (h : w < y.as) : indicator (glue c d) w = indicator c w :=
    indicator_congr fun m => or_iff_left fun h' => h.not_ge (mem_Icc_of_mem_sets h').1
  have hu {w : J} (h : y.as ≤ w) : indicator (glue c d) w = indicator d w := by
    refine indicator_congr fun m => or_iff_right_of_imp fun h' => ?_
    rw [h.antisymm' (mem_Icc_of_mem_sets h').2]
    exact (CategoryTheory.Functor.obj d m).left
  rw [follow_eq (hr.comp hr'), follow_eq hr, follow_eq hr', value_map_comp]
  · refine (value_congr _ (fun i hi => ((along_comp _ r r').2 hi).trans
      (along_congr hr' (fun w h _ => hu h) hi)) _).trans (congrArg (value _ _) ?_)
    exact value_congr _ (fun i hi => ((along_comp _ r r').1 hi).trans
      (along_congr hr (fun w _ h => hl h) hi)) _
  · intro h
    refine ((along_comp _ r r' (i := 0)).2 (Nat.pos_of_ne_zero h)).trans
      ((along_zero _ r' h).trans (simplex_ext fun m => iff_of_true ?_ rfl))
    exact indicator_eq_one.2 (.inl (CategoryTheory.Functor.obj c m).right)

omit [LocallyFiniteOrder J] in
theorem map_along {s : J → (Δ[1] : SSet.{u}).obj q} {r : SimplexCategoryᵒᵖ} (θ : q ⟶ r)
    (p : Quiver.Path x z) (i : ℕ) : (Δ[1] : SSet.{u}).map θ (along s p i) =
      along (fun w => (Δ[1] : SSet.{u}).map θ (s w)) p i := by
  induction p with
  | nil => rfl
  | cons p g ih =>
    unfold along
    split_ifs
    exacts [ih, rfl]

theorem map_follow {x z : SimplicialThickening J} {r : SimplexCategoryᵒᵖ} (θ : q ⟶ r)
    (c : (nerve (x ⟶ z)).obj q) (a : (F.obj x.as).obj q) : (F.obj z.as).map θ (follow F c a) =
      follow F ((nerve (x ⟶ z)).map θ c) ((F.obj x.as).map θ a) := by
  obtain ⟨p, hp⟩ := exists_isFull (le_of_chain c)
  rw [follow_eq hp, follow_eq hp, map_value]
  exact value_congr _ (fun i _ => map_along θ p i) _

variable (F) in
/-- A homotopy coherent diagram as a simplicial functor. -/
noncomputable def toSimplicialFunctor :
    EnrichedFunctor SSet.{u} (SimplicialThickening J) SSet.{u} where
  obj x := F.obj x.as
  map x z :=
    { app q := ↾fun c =>
        { app r θ := ↾fun a => follow F ((nerve (x ⟶ z)).map θ c) a
          naturality f θ := ConcreteCategory.hom_ext _ _ fun a =>
            (map_follow f ((nerve (x ⟶ z)).map θ c) a).symm }
      naturality q r θ := rfl }
  map_id x := by
    refine NatTrans.ext (funext fun q => ConcreteCategory.hom_ext _ _ fun _ => ?_)
    refine CategoryTheory.Functor.functorHom_ext fun r θ => ConcreteCategory.hom_ext _ _ fun a => ?_
    let c : (nerve (x ⟶ x)).obj r := (CategoryTheory.Functor.const _).obj (𝟙 x)
    exact (follow_eq (isFull_nil x.as) c a).trans (F.map_id x.as _ a)
  map_comp x y z := by
    refine NatTrans.ext (funext fun q => ConcreteCategory.hom_ext _ _ fun c => ?_)
    refine CategoryTheory.Functor.functorHom_ext fun r θ => ConcreteCategory.hom_ext _ _ fun a => ?_
    let c' : (nerve (x ⟶ y) ⊗ nerve (y ⟶ z)).obj q := c
    exact follow_glue ((nerve (x ⟶ y)).map θ c'.1) ((nerve (y ⟶ z)).map θ c'.2) a

theorem follow_ofSimplicialFunctor {G : EnrichedFunctor SSet.{u} (SimplicialThickening J) SSet.{u}}
    {x z : SimplicialThickening J} (c : (nerve (x ⟶ z)).obj q) (a : (G.obj x).obj q) :
    follow (ofSimplicialFunctor G) c a = act G c a := by
  obtain ⟨r, hr⟩ := exists_isFull (le_of_chain c)
  refine (follow_eq (F := ofSimplicialFunctor G) hr c a).trans
    ((value_functorMap (G := G) (𝟙 x.as) r a).trans (act_congr (fun m w => ?_) a))
  rw [mem_sets_chain, isStop_along hr, indicator_eq_one]
  constructor
  · rintro (rfl | rfl | h)
    exacts [(CategoryTheory.Functor.obj c m).left, (CategoryTheory.Functor.obj c m).right, h.2.2]
  · intro h
    obtain rfl | h' := (mem_Icc_of_mem_sets h).2.eq_or_lt
    exacts [.inr (.inl rfl), .inr (.inr ⟨(mem_Icc_of_mem_sets h).1, h', h⟩)]

theorem toSimplicialFunctor_ofSimplicialFunctor
    (G : EnrichedFunctor SSet.{u} (SimplicialThickening J) SSet.{u}) :
    toSimplicialFunctor (ofSimplicialFunctor G) = G := by
  have key : (toSimplicialFunctor (ofSimplicialFunctor G)).map = G.map := by
    funext x z
    refine NatTrans.ext (funext fun q => ConcreteCategory.hom_ext _ _ fun c => ?_)
    refine CategoryTheory.Functor.functorHom_ext fun r θ => ConcreteCategory.hom_ext _ _ fun a => ?_
    refine (follow_ofSimplicialFunctor (G := G) ((nerve (x ⟶ z)).map θ c) a).trans ?_
    exact (congrArg (fun f => f.app r (𝟙 r) a) (NatTrans.naturality_apply (G.map x z) θ c)).trans
      (congrArg (fun v => ((G.map x z).app q c).app r v a) (Category.comp_id θ))
  unfold toSimplicialFunctor
  cases G
  congr

omit [LocallyFiniteOrder J] in
theorem IsStop.lt {r : Quiver.Path x z} (hr : IsFull r) (h : IsStop t m w r) : w < z := by
  induction r with
  | nil => exact h.elim
  | cons r g ih =>
    obtain h | ⟨rfl, -⟩ := h
    exacts [(ih hr.1 h).trans hr.2.lt, hr.2.lt]

omit [LocallyFiniteOrder J] in
theorem along_eq {s : J → (Δ[1] : SSet.{u}).obj q} {r : Quiver.Path x z} (hr : IsFull r)
    (h : ∀ w < z, ∀ m, stdSimplex.asOrderHom (s w) m = 1 ↔ IsStop t m w r) {i : ℕ}
    (hi : i < r.length) : along s r i = t i := by
  induction r with
  | nil => exact (Nat.not_lt_zero i hi).elim
  | @cons v z r g ih =>
    by_cases h' : i < r.length
    · refine (if_pos h').trans (ih hr.1 (fun w hw m => (h w (hw.trans hr.2.lt) m).trans ?_) h')
      exact or_iff_left fun h => hw.ne' h.1
    · refine (if_neg h').trans (simplex_ext fun m => (h v hr.2.lt m).trans ?_)
      rw [(Nat.lt_succ_iff.1 hi).antisymm (Nat.not_lt.1 h')]
      exact (or_iff_right fun h => (h.lt hr.1).false).trans (and_iff_right rfl)

omit [LocallyFiniteOrder J] in
variable (F) in
/-- The first coordinate of a sequence that starts with an identity does not matter. -/
theorem value_id_eq (r : Quiver.Path x z) (t : ℕ → (Δ[1] : SSet.{u}).obj q) (a : (F.obj x).obj q) :
    value (F.map x (𝟙 x) r) t a =
      value (F.map x (𝟙 x) r) (prepend (stdSimplex.const 1 1 q) (skip 0 t)) a := by
  obtain ⟨rfl, rfl⟩ | ⟨y, g, r, rfl⟩ := eq_nil_or_eq_comp r
  · exact value_congr _ (fun i h => (Nat.not_lt_zero i h).elim) a
  · refine (F.map_id_comp g r t a).trans (Eq.trans ?_ (F.map_id_comp g r _ a).symm)
    exact congrArg (value (F.map x g r) · a) (funext fun j => (if_neg (Nat.not_lt_zero j)).symm)

theorem value_toSimplicialFunctor {r : Quiver.Path x z} (hr : IsFull r)
    (ht : t 0 = stdSimplex.const 1 1 q) (a : (F.obj x).obj q) :
    value ((ofSimplicialFunctor (toSimplicialFunctor F)).map x (𝟙 x) r) t a =
      value (F.map x (𝟙 x) r) t a := by
  refine (value_functorMap (G := toSimplicialFunctor F) (𝟙 x) r a).trans ?_
  refine (follow_eq (F := F) (x := ⟨x⟩) (z := ⟨z⟩) hr (chain (𝟙 x) r t) a).trans
    (value_congr _ (fun i hi => along_eq hr (fun w hw m => ?_) hi) a)
  rw [indicator_eq_one, mem_sets_chain, or_iff_right hw.ne]
  refine or_iff_right_of_imp ?_
  rintro rfl
  obtain ⟨rfl, -⟩ | ⟨y, g, r, rfl⟩ := eq_nil_or_eq_comp r
  · exact (lt_irrefl _ hw).elim
  · exact isStop_toPath_comp.2 (.inl ⟨rfl, by rw [ht]; rfl⟩)

/-- **On a locally finite linear order, such as `0 → 1 → ⋯ → n`, the homotopy coherent diagrams are
the simplicial functors** on Mathlib's simplicial thickening, the simplices of the homotopy coherent
nerve of the simplicial sets. -/
theorem bijective_ofSimplicialFunctor :
    Function.Bijective (ofSimplicialFunctor (J := J)) := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun F => toSimplicialFunctor F,
    toSimplicialFunctor_ofSimplicialFunctor, fun F => ?_⟩
  have key : functorMap (toSimplicialFunctor F) = F.map := by
    funext x y z f p
    refine value_ext fun q t a => ?_
    let F' := ofSimplicialFunctor (toSimplicialFunctor F)
    refine (F'.map_id_comp f p (prepend (stdSimplex.const 1 1 q) t) a).symm.trans
      (Eq.trans ?_ (F.map_id_comp f p (prepend (stdSimplex.const 1 1 q) t) a))
    refine value_eq_of_isFull (F'.isCoherent x) (F.isCoherent x) (𝟙 x) a (fun r hr t => ?_)
      (f.toPath.comp p) (isFull_nil z) _
    exact (value_id_eq F' r t a).trans ((value_toSimplicialFunctor hr rfl a).trans
      (value_id_eq F r t a).symm)
  unfold ofSimplicialFunctor
  cases F
  congr

end ToSimplicialFunctor

end Thickening

/-- **A homotopy coherent diagram on `0 → 1 → ⋯ → n` is an `n`-simplex of the homotopy coherent
nerve of the simplicial sets,** as Mathlib has it. -/
theorem nonempty_equiv_simplicialNerve (n : ℕ) :
    Nonempty (CoherentDiagram (ULift.{u} (Fin (n + 1))) ≃ (SimplicialNerve SSet.{u}) _⦋n⦌) :=
  have : LocallyFiniteOrder (ULift.{u} (Fin (n + 1))) := Fintype.toLocallyFiniteOrder
  ⟨(Equiv.ofBijective _ bijective_ofSimplicialFunctor).symm⟩

end Published5.CoherentRigidificationTests
