import Canon.Lemmas.Links2.Graph.Potential
import Canon.Published2.Graph.Action
import Canon.Published2.Graph.BassSerre
import Mathlib.Algebra.Group.Action.End
import Mathlib.Algebra.Group.Action.Sum
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Tests for the Bass–Serre trees of a free product

* Both graphs are trees on which the free product acts without inversions and freely on the edges.
* In the tree of `A ∗ B` there are two orbits of vertices, with the stabilisers `A` and `B`.
* The ends of the edges, and the edges at a vertex.
-/

namespace Published2.BassSerreTree.Tests

open Monoid.Coprod Published2.Graph
open scoped Monoid.Coprod

section Potential

variable {G : Type*} [Group G]

omit [Group G] in
/-- A graph whose oriented edges are `inl g` and `inr g`, for `g` in `G`, has no circuits, if there
are integers `P x h` at its vertices `x` so that along the edge `inl g` only the number of `g`
changes, and grows by one. -/
theorem eq_nil_of_delta [DecidableEq G] {V : Type*} {Γ : LinkGraph V (G ⊕ G)}
    (hΓ : ∀ e, Γ.reverse e = e.swap) (P : V → G → ℤ)
    (hP : ∀ g h, P (Γ.target (.inl g)) h = P (Γ.target (.inr g)) h + if g = h then 1 else 0)
    {x : V} {p : List (G ⊕ G)} : IsEdgePath Γ x p x → IsReduced Γ p → p = [] := by
  refine eq_nil_of_potential (P := fun x => Sum.elim (P x) fun h => -P x h) fun e f => ?_
  obtain g | g := e <;> obtain h | h := f <;> simp [LinkGraph.source, hΓ, hP, sub_eq_neg_add]

/-- A group that acts on a graph takes edge paths to edge paths. -/
theorem isEdgePath_smul {V L : Type*} {Γ : LinkGraph V L} [MulAction G V] [MulAction G L]
    (hΓ : IsAction G Γ) (g : G) {x y : V} {p : List L} (h : IsEdgePath Γ x p y) :
    IsEdgePath Γ (g • x) (p.map (g • ·)) (g • y) := by
  induction p generalizing x with
  | nil => exact congrArg (g • ·) h
  | cons e p ih =>
    obtain ⟨rfl, h⟩ := h
    refine ⟨?_, hΓ.target_smul g e ▸ ih h⟩
    rw [LinkGraph.source, hΓ.reverse_smul, hΓ.target_smul, LinkGraph.source]

/-- Let `G` act on a graph.  If edge paths lead from `x₀` to its images under generators of `G`, and
from these images to all vertices, then the graph is connected. -/
theorem exists_isEdgePath {V L : Type*} {Γ : LinkGraph V L} [MulAction G V] [MulAction G L]
    (hΓ : IsAction G Γ) (x₀ : V) {S : Set G} (hS : Subgroup.closure S = ⊤)
    (h₀ : ∀ g ∈ S, ∃ p, IsEdgePath Γ x₀ p (g • x₀))
    (h₁ : ∀ x, ∃ (g : G) (p : _), IsEdgePath Γ (g • x₀) p x) (x y : V) :
    ∃ p, IsEdgePath Γ x p y := by
  have h₂ : ∀ g : G, ∃ p, IsEdgePath Γ x₀ p (g • x₀) := fun g => by
    have hg : g ∈ Subgroup.closure S := hS ▸ Subgroup.mem_top g
    induction hg using Subgroup.closure_induction with
    | mem g hg => exact h₀ g hg
    | one => exact ⟨[], (one_smul G x₀).symm⟩
    | mul g h _ _ ihg ihh =>
      obtain ⟨p, hp⟩ := ihg
      obtain ⟨q, hq⟩ := ihh
      exact ⟨_, (isEdgePath_append Γ).2 ⟨_, hp, mul_smul g h x₀ ▸ isEdgePath_smul hΓ g hq⟩⟩
    | inv g _ ih =>
      obtain ⟨p, hp⟩ := ih
      exact ⟨_, inv_smul_smul g x₀ ▸ isEdgePath_smul hΓ g⁻¹ hp.inverse⟩
  have h₃ : ∀ x, ∃ p, IsEdgePath Γ x₀ p x := fun x => by
    obtain ⟨g, p, hp⟩ := h₁ x
    obtain ⟨q, hq⟩ := h₂ g
    exact ⟨_, (isEdgePath_append Γ).2 ⟨_, hq, hp⟩⟩
  obtain ⟨p, hp⟩ := h₃ x
  obtain ⟨q, hq⟩ := h₃ y
  exact ⟨_, (isEdgePath_append Γ).2 ⟨_, hp.inverse, hq⟩⟩

/-- Left translation of the integral functions on a group. -/
def shift : G →* Equiv.Perm (G → ℤ) where
  toFun g := ⟨fun f x => f (g⁻¹ * x), fun f x => f (g * x), fun f => by simp, fun f => by simp⟩
  map_one' := Equiv.ext fun f => funext fun x => by simp
  map_mul' g h := Equiv.ext fun f => funext fun x => by simp [mul_assoc]

/-- If the generators of `G` act on the integral functions on `G` by a translation of the group and
the addition of a function, then so do all elements of `G`. -/
theorem apply_sub_apply (Φ : G →* Equiv.Perm (G → ℤ)) {S : Set G} (hS : Subgroup.closure S = ⊤)
    (h : ∀ g ∈ S, ∀ f f' x, Φ g f x - Φ g f' x = f (g⁻¹ * x) - f' (g⁻¹ * x)) (g : G)
    (f f' : G → ℤ) (x : G) : Φ g f x - Φ g f' x = f (g⁻¹ * x) - f' (g⁻¹ * x) := by
  have hg : g ∈ Subgroup.closure S := hS ▸ Subgroup.mem_top g
  induction hg using Subgroup.closure_induction generalizing f f' x with
  | mem g hg => exact h g hg f f' x
  | one => simp
  | mul g h _ _ ihg ihh => simp [ihg, ihh, mul_assoc]
  | inv g _ ih =>
    have h1 := ih (Φ g⁻¹ f) (Φ g⁻¹ f') (g * x)
    simpa using h1.symm

end Potential

section FreeProduct

variable {A B : Type*} [Group A] [Group B]

/-- The free product `A ∗ B` acts on the integral functions on itself, so that `A` fixes the
function `0` and `B` fixes the function `δ`. -/
def act (δ : A ∗ B → ℤ) : A ∗ B →* Equiv.Perm (A ∗ B → ℤ) :=
  lift (shift.comp inl) ((MulAut.conj (Equiv.addRight δ)).toMonoidHom.comp (shift.comp inr))

variable (A B) in
/-- The tree of the free product `A ∗ B` has no circuits. -/
theorem eq_nil_tree {x : Vertex A B} {p : List ((A ∗ B) ⊕ (A ∗ B))}
    (h : IsEdgePath (tree A B) x p x) (hr : IsReduced (tree A B) p) : p = [] := by
  classical
  let δ : A ∗ B → ℤ := Pi.single 1 1
  have hA : ∀ (g : A ∗ B) (a : A), act δ (g * inl a) 0 = act δ g 0 := fun g a => by
    rw [map_mul]
    exact congrArg (act δ g) (by simp [act, shift]; rfl)
  have hB : ∀ (g : A ∗ B) (b : B), act δ (g * inr b) δ = act δ g δ := fun g b => by
    rw [map_mul]
    exact congrArg (act δ g) (by simp [act, shift]; rfl)
  let P : Vertex A B → A ∗ B → ℤ := Sum.elim (fun q => act δ q.out 0) fun q => act δ q.out δ
  have h1 : ∀ g : A ∗ B, P (.inl g) = act δ g 0 := fun g => by
    obtain ⟨⟨-, a, rfl⟩, ha⟩ := QuotientGroup.mk_out_eq_mul (inl : A →* A ∗ B).range g
    exact (congrArg (act δ · 0) ha).trans (hA g a)
  have h2 : ∀ g : A ∗ B, P (.inr g) = act δ g δ := fun g => by
    obtain ⟨⟨-, b, rfl⟩, hb⟩ := QuotientGroup.mk_out_eq_mul (inr : B →* A ∗ B).range g
    exact (congrArg (act δ · δ) hb).trans (hB g b)
  refine eq_nil_of_delta (fun _ => rfl) P (fun g k => ?_) h hr
  change P (.inr g) k = P (.inl g) k + _
  rw [h1, h2]
  have h3 := apply_sub_apply (act δ) closure_range_inl_union_inr (by
    rintro - (⟨a, rfl⟩ | ⟨b, rfl⟩) f f' x <;> simp [act, shift]) g δ 0 k
  simp only [δ, Pi.single_apply, inv_mul_eq_one, Pi.zero_apply, sub_zero] at h3
  rw [← h3, add_sub_cancel]

variable (A B) in
/-- The free product `A ∗ B` acts on its tree by left multiplication, without inversions. -/
theorem actsWithoutInversions_tree : ActsWithoutInversions (A ∗ B) (tree A B) where
  target_smul g e := by cases e <;> rfl
  reverse_smul g e := by cases e <;> rfl
  smul_ne_reverse g e := by cases e <;> exact nofun

variable (A B) in
/-- The graph `tree A B` is a tree on which `A ∗ B` acts without inversions and freely on the
edges. -/
theorem isEdgeFreeTree_tree : IsEdgeFreeTree (A ∗ B) (tree A B) where
  toActsWithoutInversions := actsWithoutInversions_tree A B
  nonempty := ⟨.inl (1 : A ∗ B)⟩
  eq_nil := eq_nil_tree A B
  exists_isEdgePath := by
    refine exists_isEdgePath (actsWithoutInversions_tree A B).toIsAction (.inl (1 : A ∗ B))
      closure_range_inl_union_inr ?_ fun x => ?_
    · rintro _ (⟨a, rfl⟩ | ⟨b, rfl⟩)
      · exact ⟨[], congrArg Sum.inl (QuotientGroup.eq.2 ⟨a, by simp⟩)⟩
      · refine ⟨[.inl 1, .inr (inr b)], rfl, ?_, congrArg Sum.inl (congrArg _ (mul_one _).symm)⟩
        exact congrArg Sum.inr (QuotientGroup.eq.2 ⟨b⁻¹, by simp⟩)
    · obtain q | q := x <;> obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      · exact ⟨g, [], congrArg Sum.inl (congrArg _ (mul_one g))⟩
      · exact ⟨g, [.inl g], congrArg Sum.inl (congrArg _ (mul_one g).symm), rfl⟩
  eq_one_of_smul_eq g e h := by
    cases e
    · exact mul_eq_right.1 (Sum.inl_injective h)
    · exact mul_eq_right.1 (Sum.inr_injective h)

/-- The oriented edge `inl g` runs from `g A` to `g B`. -/
theorem ends_inl (g : A ∗ B) :
    (tree A B).source (.inl g) = .inl (g : (A ∗ B) ⧸ (inl : A →* A ∗ B).range) ∧
      (tree A B).target (.inl g) = .inr (g : (A ∗ B) ⧸ (inr : B →* A ∗ B).range) :=
  ⟨rfl, rfl⟩

/-- The edges at the vertex `g A` are the elements `g a`, for `a` in `A`. -/
theorem ends_fst_eq_iff (g h : A ∗ B) :
    (ends A B h).1 = (ends A B g).1 ↔ ∃ a : A, h = g * inl a := by
  rw [ends, ends, Sum.inl_injective.eq_iff, eq_comm, QuotientGroup.eq]
  exact exists_congr fun a => by rw [eq_inv_mul_iff_mul_eq, eq_comm]

/-- The edges at the vertex `g B` are the elements `g b`, for `b` in `B`. -/
theorem ends_snd_eq_iff (g h : A ∗ B) :
    (ends A B h).2 = (ends A B g).2 ↔ ∃ b : B, h = g * inr b := by
  rw [ends, ends, Sum.inr_injective.eq_iff, eq_comm, QuotientGroup.eq]
  exact exists_congr fun b => by rw [eq_inv_mul_iff_mul_eq, eq_comm]

variable (A B) in
/-- The stabiliser of the vertex `A` is the factor `A`. -/
theorem stabilizer_inl : MulAction.stabilizer (A ∗ B) (.inl (1 : A ∗ B) : Vertex A B) =
    (inl : A →* A ∗ B).range := by
  ext g
  refine Sum.inl_injective.eq_iff.trans ?_
  exact MulAction.mem_stabilizer_iff.symm.trans (by rw [MulAction.stabilizer_quotient])

variable (A B) in
/-- The stabiliser of the vertex `B` is the factor `B`. -/
theorem stabilizer_inr : MulAction.stabilizer (A ∗ B) (.inr (1 : A ∗ B) : Vertex A B) =
    (inr : B →* A ∗ B).range := by
  ext g
  refine Sum.inr_injective.eq_iff.trans ?_
  exact MulAction.mem_stabilizer_iff.symm.trans (by rw [MulAction.stabilizer_quotient])

/-- Every vertex lies in the orbit of `A` or in that of `B`. -/
theorem exists_smul_eq (x : Vertex A B) :
    ∃ g : A ∗ B, g • .inl (1 : A ∗ B) = x ∨ g • .inr (1 : A ∗ B) = x := by
  obtain q | q := x <;> obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  · exact ⟨g, Or.inl (congrArg Sum.inl (congrArg _ (mul_one g)))⟩
  · exact ⟨g, Or.inr (congrArg Sum.inr (congrArg _ (mul_one g)))⟩

end FreeProduct

section HNN

variable {A : Type*} [Group A]

/-- The stable letter `t` of `A ∗ ℤ`. -/
def stable (A : Type*) [Group A] : A ∗ Multiplicative ℤ := inr (.ofAdd 1)

/-- The group `A ∗ ℤ` is generated by `A` and the stable letter. -/
theorem closure_stable :
    Subgroup.closure (Set.range (inl : A →* A ∗ Multiplicative ℤ) ∪ {stable A}) = ⊤ := by
  rw [eq_top_iff, ← closure_range_inl_union_inr, Subgroup.closure_le]
  rintro - (⟨a, rfl⟩ | ⟨n, rfl⟩)
  · exact Subgroup.subset_closure (Or.inl ⟨a, rfl⟩)
  · have hn : (inr n : A ∗ Multiplicative ℤ) = stable A ^ n.toAdd := by
      rw [stable, ← map_zpow, ← ofAdd_zsmul]
      simp
    rw [hn]
    refine SetLike.mem_coe.2 (Subgroup.zpow_mem _ (Subgroup.subset_closure ?_) _)
    exact Or.inr rfl

/-- The group `A ∗ ℤ` acts on the integral functions on itself, so that `A` fixes the function `0`
and the stable letter takes `0` to `δ`. -/
def actHNN (δ : A ∗ Multiplicative ℤ → ℤ) :
    A ∗ Multiplicative ℤ →* Equiv.Perm (A ∗ Multiplicative ℤ → ℤ) :=
  lift (shift.comp inl) (zpowersHom _ (Equiv.addRight δ * shift (stable A)))

variable (A) in
/-- The tree of the HNN extension has no circuits. -/
theorem eq_nil_hnnTree {x : (A ∗ Multiplicative ℤ) ⧸ (inl : A →* A ∗ Multiplicative ℤ).range}
    {p : List ((A ∗ Multiplicative ℤ) ⊕ (A ∗ Multiplicative ℤ))}
    (h : IsEdgePath (hnnTree A) x p x) (hr : IsReduced (hnnTree A) p) : p = [] := by
  classical
  let δ : A ∗ Multiplicative ℤ → ℤ := Pi.single 1 1
  let P : (A ∗ Multiplicative ℤ) ⧸ (inl : A →* A ∗ Multiplicative ℤ).range →
    A ∗ Multiplicative ℤ → ℤ := fun q => actHNN δ q.out 0
  have h1 : ∀ g : A ∗ Multiplicative ℤ, P g = actHNN δ g 0 := fun g => by
    obtain ⟨⟨-, a, rfl⟩, ha⟩ :=
      QuotientGroup.mk_out_eq_mul (inl : A →* A ∗ Multiplicative ℤ).range g
    refine (congrArg (actHNN δ · 0) ha).trans ?_
    simp only [map_mul]
    exact congrArg (actHNN δ g) (by simp [actHNN, shift]; rfl)
  refine eq_nil_of_delta (fun _ => rfl) P (fun g k => ?_) h hr
  change P (g * stable A : A ∗ Multiplicative ℤ) k = P g k + _
  have ht : actHNN δ (stable A) 0 = δ := by
    simp [actHNN, stable, shift]
    rfl
  rw [h1, h1, map_mul, Equiv.Perm.mul_apply, ht]
  have h3 := apply_sub_apply (actHNN δ) closure_stable (by
    rintro - (⟨a, rfl⟩ | rfl) f f' x <;> simp [actHNN, shift, stable]) g δ 0 k
  simp only [δ, Pi.single_apply, inv_mul_eq_one, Pi.zero_apply, sub_zero] at h3
  rw [← h3, add_sub_cancel]

variable (A) in
/-- The HNN extension acts on its tree by left multiplication, without inversions. -/
theorem actsWithoutInversions_hnnTree :
    ActsWithoutInversions (A ∗ Multiplicative ℤ) (hnnTree A) where
  target_smul g e := by
    obtain k | k := e
    · exact congrArg _ (mul_assoc g k (stable A))
    · rfl
  reverse_smul g e := by cases e <;> rfl
  smul_ne_reverse g e := by cases e <;> exact nofun

variable (A) in
/-- The graph `hnnTree A` is a tree on which `A ∗ ℤ` acts without inversions and freely on the
edges. -/
theorem isEdgeFreeTree_hnnTree : IsEdgeFreeTree (A ∗ Multiplicative ℤ) (hnnTree A) where
  toActsWithoutInversions := actsWithoutInversions_hnnTree A
  nonempty := ⟨(1 : A ∗ Multiplicative ℤ)⟩
  eq_nil := eq_nil_hnnTree A
  exists_isEdgePath := by
    refine exists_isEdgePath (actsWithoutInversions_hnnTree A).toIsAction (1 : A ∗ Multiplicative ℤ)
      closure_stable ?_ fun x => ?_
    · rintro _ (⟨a, rfl⟩ | rfl)
      · exact ⟨[], QuotientGroup.eq.2 ⟨a, by simp⟩⟩
      · refine ⟨[.inl 1], rfl, ?_⟩
        exact congrArg (QuotientGroup.mk (s := (inl : A →* A ∗ Multiplicative ℤ).range))
          ((one_mul (stable A)).trans (mul_one _).symm)
    · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      exact ⟨g, [], congrArg _ (mul_one g)⟩
  eq_one_of_smul_eq g e h := by
    cases e
    · exact mul_eq_right.1 (Sum.inl_injective h)
    · exact mul_eq_right.1 (Sum.inr_injective h)

/-- The oriented edge `inl g` runs from `g A` to `g t A`. -/
theorem ends_hnnTree (g : A ∗ Multiplicative ℤ) :
    (hnnTree A).source (.inl g) = g ∧
      (hnnTree A).target (.inl g) = (g * inr (.ofAdd 1) : A ∗ Multiplicative ℤ) :=
  ⟨rfl, rfl⟩

end HNN

end Published2.BassSerreTree.Tests
