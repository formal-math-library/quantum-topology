import Mathlib.CategoryTheory.Groupoid.FreeGroupoid
import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
import Mathlib.GroupTheory.Coxeter.Matrix

/-!
# The twist automorphisms of Crisp and Paris

Let `M` be a Coxeter matrix over a totally ordered set `S`. Crisp and Paris attach to it a surface,
glued from one annulus for each element of `S`, and the Dehn twists along the cores of the annuli.
The fundamental groupoid of the surface, with one base point on each annulus, is the free groupoid
on an oriented graph with vertex set `S`. It has a loop `α_s` at each `s`, which runs around the
annulus of `s`, and an edge `β_{s,t}` from `s` to `t` whenever `M s t = 3` and `s < t`. This file
defines the graph and the automorphisms of the free groupoid that the powers of the Dehn twists
induce.

## Main definitions

* `Published.Coxeter.CrispParis.Edge M`: the edges of the oriented graph.
* `Published.Coxeter.CrispParis.twist M t m`: the automorphism of the free groupoid on the graph
  that the `m`-th power of the Dehn twist along the core of the annulus of `t` induces.
-/

open CategoryTheory Quiver

universe u

namespace Published.Coxeter.CrispParis

variable {S : Type u} [LinearOrder S]

/-- The vertices of the oriented graph of a Coxeter matrix over `S`: the elements of `S`. -/
def Graph (_ : CoxeterMatrix S) : Type u := S

variable (M : CoxeterMatrix S)

/-- The pairs `(s, t)` that the oriented graph joins by an edge from `s` to `t`. -/
def IsJoined (s t : S) : Prop := M s t = 3 ∧ s < t

instance (s t : S) : Decidable (IsJoined M s t) := inferInstanceAs (Decidable (_ ∧ _))

/-- The edges of the oriented graph of a Coxeter matrix: a loop at each vertex, and an edge from
`s` to `t` whenever the entry at `s` and `t` is `3` and `s < t`.
See more: crisp-paris-solution-conjecture-tits p.6 -/
inductive Edge : Graph M → Graph M → Type u
  | loop (s : S) : Edge s s
  | arrow (s t : S) (h : IsJoined M s t) : Edge s t

instance : Quiver (Graph M) := ⟨Edge M⟩

/-- The vertex `s` of the free groupoid on the graph. -/
def vertex (s : S) : Quiver.FreeGroupoid (Graph M) := (FreeGroupoid.of (Graph M)).obj s

/-- The generator `α_s` of the free groupoid: the loop at `s`. -/
def alpha (s : S) : vertex M s ⟶ vertex M s := (FreeGroupoid.of (Graph M)).map (Edge.loop s)

variable {M} in
/-- The generator `β_{s,t}` of the free groupoid: the edge from `s` to `t`. -/
def beta {s t : S} (h : IsJoined M s t) : vertex M s ⟶ vertex M t :=
  (FreeGroupoid.of (Graph M)).map (Edge.arrow s t h)

/-- The path `β_{s,t} α_t ^ m β_{s,t}⁻¹` if there is an edge from `s` to `t`, and the constant path
otherwise. -/
noncomputable def before (t : S) (m : ℤ) (s : S) : vertex M s ⟶ vertex M s :=
  if h : IsJoined M s t then beta h ≫ (End.of (alpha M t) ^ m).asHom ≫ inv (beta h) else 𝟙 _

/-- The path `β_{t,s}⁻¹ α_t ^ m β_{t,s}` if there is an edge from `t` to `s`, and the constant path
otherwise. -/
noncomputable def after (t : S) (m : ℤ) (s : S) : vertex M s ⟶ vertex M s :=
  if h : IsJoined M t s then inv (beta h) ≫ (End.of (alpha M t) ^ m).asHom ≫ beta h else 𝟙 _

/-- The image of the loop `α_s` under the `m`-th power of the twist at `t`: the loop crosses the core
of the annulus of `t` if `s` and `t` are joined. -/
noncomputable def twistAlpha (t : S) (m : ℤ) (s : S) : vertex M s ⟶ vertex M s :=
  before M t m s ≫ alpha M s ≫ after M t (-m) s

variable {M} in
/-- The image of the edge `β_{r,s}` under the `m`-th power of the twist at `t`: for `r < t < s` the
edge crosses the core of the annulus of `t` next to those of its ends that are joined to `t`, and
otherwise it does not meet it. -/
noncomputable def twistBeta (t : S) (m : ℤ) {r s : S} (h : IsJoined M r s) :
    vertex M r ⟶ vertex M s :=
  if r < t ∧ t < s then before M t m r ≫ beta h ≫ after M t (-m) s else beta h

/-- The image of an edge under the `m`-th power of the twist at `t`. -/
noncomputable def twistEdge (t : S) (m : ℤ) :
    ∀ {r s : Graph M}, Edge M r s → (vertex M r ⟶ vertex M s)
  | _, _, .loop s => twistAlpha M t m s
  | _, _, .arrow _ _ h => twistBeta t m h

/-- The `m`-th power of the twist at `t`, as an endofunctor of the free groupoid. -/
noncomputable def twistFunctor (t : S) (m : ℤ) :
    Quiver.FreeGroupoid (Graph M) ⥤ Quiver.FreeGroupoid (Graph M) :=
  FreeGroupoid.lift { obj := vertex M, map := twistEdge M t m }

/-- The image of a path under the `m`-th power of the twist at `t`. -/
noncomputable def act (t : S) (m : ℤ) {r s : S} (f : vertex M r ⟶ vertex M s) :
    vertex M r ⟶ vertex M s :=
  (twistFunctor M t m).map f

section

variable {M} (t : S) (m n : ℤ)

theorem act_id (s : S) : act M t m (𝟙 (vertex M s)) = 𝟙 _ := (twistFunctor M t m).map_id _

theorem act_comp {q r s : S} (f : vertex M q ⟶ vertex M r) (g : vertex M r ⟶ vertex M s) :
    act M t m (f ≫ g) = act M t m f ≫ act M t m g := (twistFunctor M t m).map_comp f g

theorem act_inv {r s : S} (f : vertex M r ⟶ vertex M s) :
    act M t m (inv f) = inv (act M t m f) := (twistFunctor M t m).map_inv f

theorem act_alpha (s : S) : act M t m (alpha M s) = twistAlpha M t m s :=
  Category.id_comp _

theorem act_beta {r s : S} (h : IsJoined M r s) :
    act M t m (beta h) = twistBeta t m h :=
  Category.id_comp _

theorem alpha_zpow_add : (End.of (alpha M t) ^ (m + n)).asHom =
    (End.of (alpha M t) ^ m).asHom ≫ (End.of (alpha M t) ^ n).asHom := by
  rw [add_comm, zpow_add]
  rfl

theorem before_comp_before (s : S) :
    before M t m s ≫ before M t n s = before M t (m + n) s := by
  unfold before
  split_ifs with h <;> simp [alpha_zpow_add]

theorem after_comp_after (s : S) : after M t m s ≫ after M t n s = after M t (m + n) s := by
  unfold after
  split_ifs with h <;> simp [alpha_zpow_add]

theorem not_isJoined_self : ¬ IsJoined M t t := fun h => lt_irrefl t h.2

theorem act_alpha_zpow :
    act M t m (End.of (alpha M t) ^ n).asHom = (End.of (alpha M t) ^ n).asHom := by
  have h : act M t m (alpha M t) = alpha M t := by
    simp [act_alpha, twistAlpha, before, after, not_isJoined_self]
  exact (map_zpow ((twistFunctor M t m).mapEnd (vertex M t)) (End.of (alpha M t)) n).trans
    (congrArg (fun x : End (vertex M t) => x ^ n) h)

theorem act_before (s : S) : act M t m (before M t n s) = before M t n s := by
  unfold before
  split_ifs with h <;> simp [act_comp, act_inv, act_beta, twistBeta, act_alpha_zpow, act_id]

theorem act_after (s : S) : act M t m (after M t n s) = after M t n s := by
  unfold after
  split_ifs with h <;> simp [act_comp, act_inv, act_beta, twistBeta, act_alpha_zpow, act_id]

theorem act_act_alpha (s : S) :
    act M t n (act M t m (alpha M s)) = act M t (m + n) (alpha M s) := by
  simp only [act_alpha, twistAlpha, act_comp, act_before, act_after, Category.assoc,
    after_comp_after]
  rw [← Category.assoc, before_comp_before, neg_add_rev]

theorem act_act_beta {r s : S} (h : IsJoined M r s) :
    act M t n (act M t m (beta h)) = act M t (m + n) (beta h) := by
  by_cases k : r < t ∧ t < s
  · simp only [act_beta, twistBeta, k, and_self, if_true, act_comp, act_before, act_after,
      Category.assoc, after_comp_after]
    rw [← Category.assoc, before_comp_before, neg_add_rev]
  · simp only [act_beta, twistBeta, k, if_false]

end

theorem twistFunctor_comp (t : S) (m n : ℤ) :
    twistFunctor M t m ⋙ twistFunctor M t n = twistFunctor M t (m + n) := by
  refine FreeGroupoid.lift_unique _ _ (Prefunctor.ext (fun _ => rfl) fun r s f => ?_)
  match r, s, f with
  | _, _, .loop s => exact (act_act_alpha t m n s).trans (act_alpha t (m + n) s)
  | _, _, .arrow r s h => exact (act_act_beta t m n h).trans (act_beta t (m + n) h)

theorem id_eq_twistFunctor_zero (t : S) : 𝟭 _ = twistFunctor M t 0 := by
  refine FreeGroupoid.lift_unique _ _ (Prefunctor.ext (fun _ => rfl) fun r s f => ?_)
  match r, s, f with
  | _, _, .loop s =>
    change alpha M s = twistAlpha M t 0 s
    simp [twistAlpha, before, after]
  | _, _, .arrow r s h =>
    change beta h = twistBeta t 0 h
    simp [twistBeta, before, after]

/-- The automorphism of the free groupoid on the graph of the Coxeter matrix `M` that the `m`-th
power of the Dehn twist at `t` induces.
See more: crisp-paris-solution-conjecture-tits p.8 -/
noncomputable def twist (t : S) (m : ℤ) : Aut (Grpd.of (Quiver.FreeGroupoid (Graph M))) where
  hom := twistFunctor M t m
  inv := twistFunctor M t (-m)
  hom_inv_id := (twistFunctor_comp M t m (-m)).trans
    (by rw [add_neg_cancel, ← id_eq_twistFunctor_zero]; rfl)
  inv_hom_id := (twistFunctor_comp M t (-m) m).trans
    (by rw [neg_add_cancel, ← id_eq_twistFunctor_zero]; rfl)

end Published.Coxeter.CrispParis
