/-
The tensor product of modules over a disk-like A∞ category of dimension one.
-/
import Canon.ChainFactorization.HomotopyColimit
import Canon.Lemmas.StatementNotions.CutDiagram
import Canon.StatementNotions.AInfinityCategoryModule
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.Data.Finset.Sort

/-!
# The tensor product over a disk-like A∞ `1`-category

Let both ends of the unit interval be marked, the first for a right module and the second for a
left module.  A permissible decomposition of this interval is given by a nonempty finite set of
cuts: the first and the last piece have one marked end, the other pieces have none.  The values of
the modules and of the category on the pieces give a diagram of complexes on the decompositions,
and the tensor product is its homotopy colimit.

## Main definitions

* `PLBlob.CutDiagram.diagram`: the diagram on the nonempty finite sets of cuts of an interval.
* `PLBlob.AInfinityCategory.decompositionDiagram M N`: the diagram of two modules.
* `PLBlob.AInfinityCategory.tensorProduct M N`: the tensor product.
-/

open CategoryTheory

noncomputable section

namespace PLBlob.CutDiagram

open Limits MonoidalCategory

universe v u

variable {C Obj : Type} [LinearOrder C] {V : Type u} [Category.{v} V] [MonoidalCategory V]

section Lists

variable {H : ∀ u v : C × Obj, u.1 < v.1 → V} {E S : C × Obj → V}

variable (H E) in
/-- The tensor product over the pieces above the cut `u`, if `l` are the cuts above it. -/
def upper : ∀ (u : C × Obj) (l : List (C × Obj)), (u :: l).Pairwise (·.1 < ·.1) → V
  | u, [], _ => E u
  | u, v :: l, h => H u v ((List.pairwise_cons.1 h).1 v List.mem_cons_self) ⊗
      upper v l (List.pairwise_cons.1 h).2

variable (c : ∀ (u v w : C × Obj) (h : u.1 < v.1) (h' : v.1 < w.1),
    H u v h ⊗ H v w h' ⟶ H u w (h.trans h'))
  (e : ∀ (u v : C × Obj) (h : u.1 < v.1), H u v h ⊗ E v ⟶ E u)

/-- Forgetting the cut `v`: the piece below it is glued to the next piece. -/
def forget : ∀ (u v : C × Obj) (huv : u.1 < v.1) (l : List (C × Obj))
    (hv : (v :: l).Pairwise (·.1 < ·.1)) (hu : (u :: l).Pairwise (·.1 < ·.1)),
    H u v huv ⊗ upper H E v l hv ⟶ upper H E u l hu
  | u, v, huv, [], _, _ => e u v huv
  | u, v, huv, k :: _, hv, _ =>
    (α_ _ _ _).inv ≫ c u v k huv ((List.pairwise_cons.1 hv).1 k List.mem_cons_self) ▷ _

/-- Forgetting cuts above `u`. -/
def upperMap : ∀ (u : C × Obj) (l l' : List (C × Obj)) (h : (u :: l).Pairwise (·.1 < ·.1))
    (hl : l'.Sublist l), upper H E u l h ⟶ upper H E u l' (h.sublist (hl.cons_cons u))
  | _, [], l', _, hl => eqToHom (by cases List.sublist_nil.1 hl; rfl)
  | u, v :: l, [], h, _ =>
    _ ◁ upperMap v l [] (List.pairwise_cons.1 h).2 (List.nil_sublist l) ≫ forget c e u v _ [] _ _
  | u, v :: l, k :: l', h, hl => open scoped Classical in
    if hk : v = k then
      _ ◁ upperMap v l l' (List.pairwise_cons.1 h).2 (List.cons_sublist_cons.1 (hk ▸ hl)) ≫
        eqToHom (by subst hk; rfl)
    else
      _ ◁ upperMap v l (k :: l') (List.pairwise_cons.1 h).2 (hl.of_cons_of_ne (Ne.symm hk)) ≫
        forget c e u v _ (k :: l') _ _

theorem upperMap_keep (u v : C × Obj) (l l' : List (C × Obj))
    (h : (u :: v :: l).Pairwise (·.1 < ·.1)) (hl : l'.Sublist l) :
    upperMap c e u (v :: l) (v :: l') h (hl.cons_cons v) =
      _ ◁ upperMap c e v l l' (List.pairwise_cons.1 h).2 hl := by
  rw [upperMap, dif_pos rfl]
  exact Category.comp_id _

theorem upperMap_drop (u v : C × Obj) (l l' : List (C × Obj))
    (h : (u :: v :: l).Pairwise (·.1 < ·.1)) (hl : l'.Sublist l) :
    upperMap c e u (v :: l) l' h (hl.cons v) =
      _ ◁ upperMap c e v l l' (List.pairwise_cons.1 h).2 hl ≫
        forget c e u v ((List.pairwise_cons.1 h).1 v List.mem_cons_self) l'
          ((List.pairwise_cons.1 h).2.sublist (hl.cons_cons v))
          (h.sublist ((hl.cons v).cons_cons u)) := by
  match l', hl with
  | [], hl => rw [upperMap]; rfl
  | k :: l', hl =>
    have hk : v ≠ k := by
      rintro rfl
      exact lt_irrefl _
        ((List.pairwise_cons.1 (List.pairwise_cons.1 h).2).1 v (hl.subset List.mem_cons_self))
    rw [upperMap, dif_neg hk]; rfl

set_option backward.isDefEq.respectTransparency false in
theorem upperMap_refl : ∀ (u : C × Obj) (l : List (C × Obj))
    (h : (u :: l).Pairwise (·.1 < ·.1)), upperMap c e u l l h (List.Sublist.refl l) = 𝟙 _
  | u, [], h => by rw [upperMap]; rfl
  | u, v :: l, h => by
    rw [upperMap_keep c e u v l l h (List.Sublist.refl l), upperMap_refl v l _]
    exact MonoidalCategory.whiskerLeft_id _ _

section

variable (hc : ∀ (u v w x : C × Obj) (h : u.1 < v.1) (h' : v.1 < w.1) (h'' : w.1 < x.1),
    c u v w h h' ▷ _ ≫ c u w x (h.trans h') h'' =
      (α_ _ _ _).hom ≫ _ ◁ c v w x h' h'' ≫ c u v x h (h'.trans h''))
  (he : ∀ (u v w : C × Obj) (h : u.1 < v.1) (h' : v.1 < w.1),
    c u v w h h' ▷ _ ≫ e u w (h.trans h') = (α_ _ _ _).hom ≫ _ ◁ e v w h' ≫ e u v h)
include hc he

theorem forget_assoc : ∀ (u v k : C × Obj) (huv : u.1 < v.1) (hvk : v.1 < k.1)
    (l : List (C × Obj)) (hk : (k :: l).Pairwise (·.1 < ·.1)) (hv : (v :: l).Pairwise (·.1 < ·.1))
    (hu : (u :: l).Pairwise (·.1 < ·.1)),
    (α_ _ _ _).hom ≫ _ ◁ forget c e v k hvk l hk hv ≫ forget c e u v huv l hv hu =
      c u v k huv hvk ▷ _ ≫ forget c e u k (huv.trans hvk) l hk hu
  | u, v, k, huv, hvk, [], _, _, _ => (he u v k huv hvk).symm
  | u, v, k, huv, hvk, j :: _, hk, _, _ => glue_whiskerRight _ _ _ _
      (hc u v k j huv hvk ((List.pairwise_cons.1 hk).1 j List.mem_cons_self))

set_option backward.isDefEq.respectTransparency false in
theorem forget_naturality (u v : C × Obj) (huv : u.1 < v.1) (l l' : List (C × Obj))
    (hl : l'.Sublist l) (hv : (v :: l).Pairwise (·.1 < ·.1))
    (hu : (u :: l).Pairwise (·.1 < ·.1)) :
    forget c e u v huv l hv hu ≫ upperMap c e u l l' hu hl =
      _ ◁ upperMap c e v l l' hv hl ≫
        forget c e u v huv l' (hv.sublist (hl.cons_cons v)) (hu.sublist (hl.cons_cons u)) := by
  match l, l', hl with
  | [], _, hl =>
    cases List.sublist_nil.1 hl
    simp [upperMap]
  | k :: l, _ :: l', .cons_cons _ hl =>
    rw [upperMap_keep c e u k l l' hu hl, upperMap_keep c e v k l l' hv hl]
    exact glue_naturality _ _
  | k :: l, l', .cons _ hl =>
    rw [upperMap_drop c e u k l l' hu hl, upperMap_drop c e v k l l' hv hl]
    exact glue_glue _ _ _ _ _ (forget_assoc c e hc he u v k huv _ l' _ _ _)

set_option backward.isDefEq.respectTransparency false in
theorem upperMap_comp : ∀ (u : C × Obj) (l l' l'' : List (C × Obj))
    (h : (u :: l).Pairwise (·.1 < ·.1)) (hl : l'.Sublist l) (hl' : l''.Sublist l'),
    upperMap c e u l l' h hl ≫ upperMap c e u l' l'' (h.sublist (hl.cons_cons u)) hl' =
      upperMap c e u l l'' h (hl'.trans hl)
  | u, [], l', l'', h, hl, hl' => by
    cases List.sublist_nil.1 hl
    cases List.sublist_nil.1 hl'
    simp [upperMap]
  | u, v :: l, _ :: l', l'', h, .cons_cons _ hl, hl' => by
    match l'', hl' with
    | _ :: l'', .cons_cons _ hl' =>
      rw [upperMap_keep c e u v l l' h hl, upperMap_keep c e u v l' l'' _ hl',
        upperMap_keep c e u v l l'' h (hl'.trans hl), ← MonoidalCategory.whiskerLeft_comp,
        upperMap_comp v l _ _ _ hl hl']
    | l'', .cons _ hl' =>
      rw [upperMap_keep c e u v l l' h hl, upperMap_drop c e u v l' l'' _ hl',
        upperMap_drop c e u v l l'' h (hl'.trans hl),
        ← MonoidalCategory.whiskerLeft_comp_assoc, upperMap_comp v l _ _ _ hl hl']
  | u, v :: l, l', l'', h, .cons _ hl, hl' => by
    rw [upperMap_drop c e u v l l' h hl, upperMap_drop c e u v l l'' h (hl'.trans hl),
      Category.assoc, forget_naturality c e hc he, ← MonoidalCategory.whiskerLeft_comp_assoc,
      upperMap_comp v l l' l'' _ hl hl']

end

variable (H E S) in
/-- The tensor product over all pieces, if `l` are the labelled cuts. -/
def pieces : ∀ l : List (C × Obj), l.Pairwise (·.1 < ·.1) → V
  | [], _ => 𝟙_ V
  | u :: l, h => S u ⊗ upper H E u l h

variable (s : ∀ (u v : C × Obj) (h : u.1 < v.1), S u ⊗ H u v h ⟶ S v)

/-- Forgetting some, but not all cuts. -/
def glue : ∀ (l l' : List (C × Obj)) (h : l.Pairwise (·.1 < ·.1)) (hl : l'.Sublist l), l' ≠ [] →
    (pieces H E S l h ⟶ pieces H E S l' (h.sublist hl))
  | _, [], _, _, hne => absurd rfl hne
  | [], v :: l', _, hl, _ => absurd (List.sublist_nil.1 hl) (List.cons_ne_nil v l')
  | u :: l, v :: l', h, hl, _ => open scoped Classical in
    if hv : u = v then
      _ ◁ upperMap c e u l l' h (List.cons_sublist_cons.1 (hv ▸ hl)) ≫ eqToHom (by subst hv; rfl)
    else
      have hl' := hl.of_cons_of_ne (Ne.symm hv)
      _ ◁ upperMap c e u l (v :: l') h hl' ≫ (α_ _ _ _).inv ≫
        s u v ((List.pairwise_cons.1 h).1 v (hl'.subset List.mem_cons_self)) ▷ _

theorem glue_keep (u : C × Obj) (l l' : List (C × Obj)) (h : (u :: l).Pairwise (·.1 < ·.1))
    (hl : l'.Sublist l) :
    glue c e s (u :: l) (u :: l') h (hl.cons_cons u) (List.cons_ne_nil u l') =
      _ ◁ upperMap c e u l l' h hl := by
  rw [glue, dif_pos rfl]
  exact Category.comp_id _

theorem glue_drop (u v : C × Obj) (l l' : List (C × Obj)) (h : (u :: l).Pairwise (·.1 < ·.1))
    (hl : (v :: l').Sublist l) :
    glue c e s (u :: l) (v :: l') h (hl.cons u) (List.cons_ne_nil v l') =
      _ ◁ upperMap c e u l (v :: l') h hl ≫ (α_ _ _ _).inv ≫
        s u v ((List.pairwise_cons.1 h).1 v (hl.subset List.mem_cons_self)) ▷ _ := by
  have hv : u ≠ v := by
    rintro rfl
    exact lt_irrefl _ ((List.pairwise_cons.1 h).1 u (hl.subset List.mem_cons_self))
  rw [glue, dif_neg hv]; rfl

set_option backward.isDefEq.respectTransparency false in
theorem glue_refl : ∀ (l : List (C × Obj)) (h : l.Pairwise (·.1 < ·.1)) (hne : l ≠ []),
    glue c e s l l h (List.Sublist.refl l) hne = 𝟙 _
  | [], _, hne => absurd rfl hne
  | u :: l, h, _ => by
    rw [glue_keep c e s u l l h (List.Sublist.refl l), upperMap_refl]
    exact MonoidalCategory.whiskerLeft_id _ _

variable (hc : ∀ (u v w x : C × Obj) (h : u.1 < v.1) (h' : v.1 < w.1) (h'' : w.1 < x.1),
    c u v w h h' ▷ _ ≫ c u w x (h.trans h') h'' =
      (α_ _ _ _).hom ≫ _ ◁ c v w x h' h'' ≫ c u v x h (h'.trans h''))
  (he : ∀ (u v w : C × Obj) (h : u.1 < v.1) (h' : v.1 < w.1),
    c u v w h h' ▷ _ ≫ e u w (h.trans h') = (α_ _ _ _).hom ≫ _ ◁ e v w h' ≫ e u v h)
  (hs : ∀ (u v w : C × Obj) (h : u.1 < v.1) (h' : v.1 < w.1),
    s u v h ▷ _ ≫ s v w h' = (α_ _ _ _).hom ≫ _ ◁ c u v w h h' ≫ s u w (h.trans h'))

include hc he hs in
set_option backward.isDefEq.respectTransparency false in
theorem glue_comp (l l' l'' : List (C × Obj)) (h : l.Pairwise (·.1 < ·.1)) (hl : l'.Sublist l)
    (hl' : l''.Sublist l') (hne : l' ≠ []) (hne' : l'' ≠ []) :
    glue c e s l l' h hl hne ≫ glue c e s l' l'' (h.sublist hl) hl' hne' =
      glue c e s l l'' h (hl'.trans hl) hne' := by
  match l, l', l'', hl, hl' with
  | [], _, _, hl, _ => exact absurd (List.sublist_nil.1 hl) hne
  | _, [], _, _, _ => exact absurd rfl hne
  | _, _, [], _, _ => exact absurd rfl hne'
  | u :: l, _ :: m, _ :: r, .cons_cons _ hf, .cons_cons _ hg =>
    rw [glue_keep c e s u l m h hf, glue_keep c e s u m r _ hg,
      glue_keep c e s u l r h (hg.trans hf), ← MonoidalCategory.whiskerLeft_comp,
      upperMap_comp c e hc he]
  | u :: l, _ :: m, x :: r, .cons_cons _ hf, .cons _ hg =>
    rw [glue_keep c e s u l m h hf, glue_drop c e s u x m r _ hg,
      glue_drop c e s u x l r h (hg.trans hf), ← MonoidalCategory.whiskerLeft_comp_assoc,
      upperMap_comp c e hc he]
  | u :: l, v :: m, _ :: r, .cons _ hf, .cons_cons _ hg =>
    rw [glue_drop c e s u v l m h hf, glue_keep c e s v m r _ hg,
      glue_drop c e s u v l r h ((hg.cons_cons v).trans hf),
      ← upperMap_comp c e hc he u l (v :: m) (v :: r) h hf (hg.cons_cons v),
      upperMap_keep c e u v m r _ hg]
    exact first_naturality (s u v _) (upperMap c e u l (v :: m) h hf) (upperMap c e v m r _ hg)
  | u :: l, v :: m, x :: r, .cons _ hf, .cons _ hg =>
    rw [glue_drop c e s u v l m h hf, glue_drop c e s v x m r _ hg,
      glue_drop c e s u x l r h ((hg.cons v).trans hf),
      ← upperMap_comp c e hc he u l (v :: m) (x :: r) h hf (hg.cons v),
      upperMap_drop c e u v m (x :: r) _ hg]
    exact first_first _ _ _ _ (hs u v x _ _) (upperMap c e u l (v :: m) h hf)
      (upperMap c e v m (x :: r) _ hg)

end Lists

section Sets

/-- The points of a finite set in increasing order, with their labels. -/
def labelled (x : Finset C) (β : x → Obj) : List (C × Obj) :=
  (Finset.univ : Finset x).sort.map fun t => (t.1, β t)

theorem pairwise_labelled (x : Finset C) (β : x → Obj) :
    (labelled x β).Pairwise (·.1 < ·.1) :=
  List.pairwise_map.2 (Finset.sortedLT_sort _).pairwise

theorem labelled_ne_nil {x : Finset C} (hx : x.Nonempty) (β : x → Obj) : labelled x β ≠ [] :=
  have ⟨t, ht⟩ := hx
  List.ne_nil_of_mem
    (List.mem_map_of_mem ((Finset.mem_sort _).2 (Finset.mem_univ (⟨t, ht⟩ : x))))

theorem labelled_sublist {x y : Finset C} (h : y ⊆ x) (β : x → Obj) :
    (labelled y fun t => β ⟨t, h t.2⟩).Sublist (labelled x β) := by
  refine List.sublist_of_subperm_of_pairwise (r := fun a b => a.1 < b.1)
    (List.subperm_of_subset ?_ fun p hp => ?_) (pairwise_labelled _ _) (pairwise_labelled _ _)
  · exact (pairwise_labelled _ _).imp fun h e => h.ne (congrArg Prod.fst e)
  · obtain ⟨t, -, rfl⟩ := List.mem_map.1 hp
    exact List.mem_map.2 ⟨⟨t, h t.2⟩, (Finset.mem_sort _).2 (Finset.mem_univ _), rfl⟩

variable (H : ∀ u v : C × Obj, u.1 < v.1 → V) (E S : C × Obj → V)

/-- The tensor product over the pieces of cuts `x` with labels `β`. -/
abbrev summand (x : Finset C) (β : x → Obj) : V :=
  pieces H E S (labelled x β) (pairwise_labelled x β)

variable {H E S} (c : ∀ (u v w : C × Obj) (h : u.1 < v.1) (h' : v.1 < w.1),
    H u v h ⊗ H v w h' ⟶ H u w (h.trans h'))
  (e : ∀ (u v : C × Obj) (h : u.1 < v.1), H u v h ⊗ E v ⟶ E u)
  (s : ∀ (u v : C × Obj) (h : u.1 < v.1), S u ⊗ H u v h ⟶ S v)
  [∀ x : Finset C, HasCoproductsOfShape (x → Obj) V]

/-- The map of the sums over all labels that forgets cuts. -/
def sumGlue {x y : Finset C} (h : y ⊆ x) (hy : y.Nonempty) :
    ∐ summand H E S x ⟶ ∐ summand H E S y :=
  Sigma.desc fun β => glue c e s _ _ (pairwise_labelled x β) (labelled_sublist h β)
    (labelled_ne_nil hy _) ≫ Sigma.ι (summand H E S y) _

theorem ι_sumGlue {x y : Finset C} (h : y ⊆ x) (hy : y.Nonempty) (β : x → Obj) :
    Sigma.ι (summand H E S x) β ≫ sumGlue c e s h hy =
      glue c e s _ _ (pairwise_labelled x β) (labelled_sublist h β) (labelled_ne_nil hy _) ≫
        Sigma.ι (summand H E S y) fun t => β ⟨t, h t.2⟩ :=
  Sigma.ι_desc _ _

theorem sumGlue_refl {x : Finset C} (hx : x.Nonempty) :
    sumGlue c e s (Finset.Subset.refl x) hx = 𝟙 (∐ summand H E S x) :=
  Sigma.hom_ext _ _ fun β => by
    rw [ι_sumGlue, Category.comp_id]
    exact (congrArg (· ≫ _) (glue_refl c e s _ _ _)).trans (Category.id_comp _)

variable (hc : ∀ (u v w x : C × Obj) (h : u.1 < v.1) (h' : v.1 < w.1) (h'' : w.1 < x.1),
    c u v w h h' ▷ _ ≫ c u w x (h.trans h') h'' =
      (α_ _ _ _).hom ≫ _ ◁ c v w x h' h'' ≫ c u v x h (h'.trans h''))
  (he : ∀ (u v w : C × Obj) (h : u.1 < v.1) (h' : v.1 < w.1),
    c u v w h h' ▷ _ ≫ e u w (h.trans h') = (α_ _ _ _).hom ≫ _ ◁ e v w h' ≫ e u v h)
  (hs : ∀ (u v w : C × Obj) (h : u.1 < v.1) (h' : v.1 < w.1),
    s u v h ▷ _ ≫ s v w h' = (α_ _ _ _).hom ≫ _ ◁ c u v w h h' ≫ s u w (h.trans h'))

include hc he hs in
theorem sumGlue_comp {x y z : Finset C} (h : y ⊆ x) (h' : z ⊆ y) (hy : y.Nonempty)
    (hz : z.Nonempty) :
    sumGlue c e s h hy ≫ sumGlue c e s h' hz = sumGlue c e s (h'.trans h) hz :=
  Sigma.hom_ext _ _ fun β => by
    rw [← Category.assoc, ι_sumGlue, Category.assoc, ι_sumGlue, ι_sumGlue, ← Category.assoc]
    exact congrArg (· ≫ _) (glue_comp c e s hc he hs _ _ _ _ _ _ _ _)

/-- The diagram on the nonempty finite sets of cuts, ordered by inclusion in the reverse
direction: the sums over all labels of the tensor products over the pieces. -/
def diagram : {x : Finset C // x.Nonempty}ᵒᵈ ⥤ V where
  obj x := ∐ summand H E S x.ofDual.1
  map {_ y} f := sumGlue c e s f.le y.ofDual.2
  map_id x := sumGlue_refl c e s x.ofDual.2
  map_comp {_ y z} f g := (sumGlue_comp c e s hc he hs f.le g.le y.ofDual.2 z.ofDual.2).symm

end Sets

end PLBlob.CutDiagram

namespace PLBlob.AInfinityCategory

open Set

universe w

variable {K : Type w} [CommRing K] {Obj : Type}
  {hom : Obj → Obj → OneBall ⥤ ChainComplex (ModuleCat.{w} K) ℕ} {A : AInfinityCategory hom}
  {right left : Obj → OneBall ⥤ ChainComplex (ModuleCat.{w} K) ℕ} (M : A.RightModule right)
  (N : A.LeftModule left)

/-- The **diagram on the permissible decompositions** of the unit interval whose first end is marked
for `M` and whose second end is marked for `N`.  No piece has two marked ends, so the decompositions
are the nonempty finite sets of cuts between `0` and `1`; a set refines its subsets.  The cuts
`t₁ < ⋯ < tₘ` go to the sum, over all labels `x₁, …, xₘ` of the cuts, of
`M x₁ [0, t₁] ⊗ hom x₁ x₂ [t₁, t₂] ⊗ ⋯ ⊗ N xₘ [tₘ, 1]`; forgetting cuts glues the pieces.

See more: morrison-walker-blob-complex p.71 ; morrison-walker-blob-complex p.81
Convention: dimension one, with the unit interval as `J`, the right module at `0` and the left module at `1`. -/
def decompositionDiagram :
    {x : Finset (Ioo (0 : ℝ) 1) // x.Nonempty}ᵒᵈ ⥤ ChainComplex (ModuleCat.{w} K) ℕ :=
  CutDiagram.diagram (C := Ioo (0 : ℝ) 1) (Obj := Obj)
    (H := fun u v h => (hom u.2 v.2).obj (.mk (Subtype.coe_lt_coe.2 h)))
    (E := fun u => (left u.2).obj (.mk u.1.2.2)) (S := fun u => (right u.2).obj (.mk u.1.2.1))
    (fun u v w h h' => A.comp u.2 v.2 w.2 h h') (fun u v h => N.act u.2 v.2 h v.1.2.2)
    (fun u v h => M.act u.2 v.2 u.1.2.1 h)
    (fun u v w x h h' h'' => A.comp_assoc u.2 v.2 w.2 x.2 h h' h'')
    (fun u v w h h' => N.act_assoc u.2 v.2 w.2 h h' w.1.2.2)
    (fun u v w h h' => M.act_assoc u.2 v.2 w.2 u.1.2.1 h h')

/-- The **tensor product** of a right and a left module over a disk-like A∞ `1`-category: the
homotopy colimit of the diagram on the permissible decompositions of the unit interval.

See more: morrison-walker-blob-complex p.81
Convention: dimension one, with the unit interval as `J`, the right module at `0` and the left module at `1`; the homotopy colimit is the usual one of p.73. -/
def tensorProduct : ChainComplex (ModuleCat.{w} K) ℕ :=
  ChainFactorization.hocolim (decompositionDiagram M N)

end PLBlob.AInfinityCategory

end
