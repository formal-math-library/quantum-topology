/-
Tests for the fundamental groupoid relative to contractible subspaces.
-/
import Canon.Topology.RelativeFundamentalGroupoid
import Canon.AlgebraicTopology.FundamentalGroupoid.Vertices
import Canon.Lemmas.FundamentalGroup.Circle
import Mathlib.Analysis.Convex.Contractible

/-!
# Tests for the fundamental groupoid relative to contractible subspaces

* the morphisms from `E i` to `E j` of `Topology.relativeFundamentalGroupoid E` are the classes
  of the oriented paths from `E i` to `E j`; two of them give the same morphism exactly when a
  map on the square joins them with its two side edges in `E i` and in `E j`;
* the composite of the classes of `α` and `β` is the class of `α · δ · β` for every path `δ`
  inside the middle subspace; the identity is the class of the constant path at any point; the
  inverse is the class of the reversed path;
* the end points slide: a path inside `E i` in front and a path inside `E j` behind do not
  change the class, and a path that stays inside `E i` is the identity;
* between chosen base points the morphisms are the classes of the paths of `X` with fixed end
  points, composed by concatenation; for subspaces that are points this is the fundamental
  groupoid of `X` on a set of vertices;
* on the circle with a contractible subspace the endomorphisms are the classes of the loops
  that run `k` times around, one for each integer `k`, and they compose by addition; the loop
  that runs once around is not the identity;
* on the real line with the subspaces `[0, 1]` and `[2, 3]` there is exactly one morphism
  between any two of the subspaces;
* there is a morphism from `E i` to `E j` exactly when a path of `X` joins the two subspaces;
  the two points of a discrete space are joined by none.
-/

namespace Topology.RelativeFundamentalGroupoidSanity

open unitInterval CategoryTheory OrientedPath

section general

variable {X : Type*} [TopologicalSpace X] {ι : Type*} (E : ι → Set X)
  [∀ i, ContractibleSpace (E i)]

/-! ### The notion unfolded -/

/-- Every morphism from `E i` to `E j` is the class of an oriented path from `E i` to `E j`. -/
theorem exists_homOfPath_eq {i j : ι} (f : (relativeFundamentalGroupoid E).Hom i j) :
    ∃ α : OrientedPath (E i) (E j), relativeFundamentalGroupoid.homOfPath E α = f :=
  Quotient.exists_rep f

/-- **The homotopy relation in the form of the source.**  Two oriented paths `α`, `α'` from
`E i` to `E j` give the same morphism exactly when there is a continuous map `H` on the square
with `H (t, 0) = α t`, `H (t, 1) = α' t`, `H (0, s) ∈ E i` and `H (1, s) ∈ E j`. -/
theorem homOfPath_eq_iff_square {i j : ι} (α α' : OrientedPath (E i) (E j)) :
    relativeFundamentalGroupoid.homOfPath E α = relativeFundamentalGroupoid.homOfPath E α' ↔
      ∃ H : C(I × I, X), (∀ t, H (t, 0) = α.path t) ∧ (∀ t, H (t, 1) = α'.path t) ∧
        ∀ s, H (0, s) ∈ E i ∧ H (1, s) ∈ E j := by
  constructor
  · intro h
    obtain ⟨F⟩ : α.Homotopic α' := Quotient.exact h
    exact ⟨⟨fun ts => F (ts.2, ts.1), by fun_prop⟩, fun t => by simp, fun t => by simp,
      fun s => F.prop s⟩
  · rintro ⟨H, h0, h1, hH⟩
    exact Quotient.sound ⟨⟨⟨⟨fun st => H (st.2, st.1), by fun_prop⟩, h0, h1⟩, hH⟩⟩

/-- **Composition.**  The composite of the classes of `α`, from `E i` to `E j`, and of `β`,
from `E j` to `E k`, is the class of `α · δ · β` for every path `δ` inside `E j` from the end
point of `α` to the starting point of `β`: the choice of `δ` does not matter. -/
theorem homOfPath_comp_homOfPath {i j k : ι} (α : OrientedPath (E i) (E j))
    (β : OrientedPath (E j) (E k)) (δ : Path α.target β.source) :
    (relativeFundamentalGroupoid E).comp (relativeFundamentalGroupoid.homOfPath E α)
        (relativeFundamentalGroupoid.homOfPath E β) =
      relativeFundamentalGroupoid.homOfPath E
        ⟨α.source, β.target, α.path.trans ((δ.map continuous_subtype_val).trans β.path)⟩ := by
  refine Quotient.sound ((homotopic_iff _ _).2 ?_)
  show (cls α.path ≫ link α.target β.source ≫ cls β.path) ≫ link β.target β.target =
    link α.source α.source ≫ cls α.path ≫ cls (δ.map continuous_subtype_val) ≫ cls β.path
  simp [link_self, cls_map_eq_link]

/-- **Identities.**  The identity of `E i` is the class of the constant path at any point of
`E i`. -/
theorem id_eq_homOfPath_const (i : ι) (x : E i) :
    (relativeFundamentalGroupoid E).id i =
      relativeFundamentalGroupoid.homOfPath E (OrientedPath.const x) := by
  refine Quotient.sound ((homotopic_iff _ _).2 ?_)
  show 𝟙 _ ≫ link _ x = link _ x ≫ 𝟙 _
  simp

/-- **Inverses.**  The inverse of the class of `α` is the class of the reversed path. -/
theorem inv_homOfPath {i j : ι} (α : OrientedPath (E i) (E j)) :
    (relativeFundamentalGroupoid E).inv (relativeFundamentalGroupoid.homOfPath E α) =
      relativeFundamentalGroupoid.homOfPath E α.reverse :=
  rfl

/-- The reversed path runs through the path backwards. -/
theorem reverse_path_apply {A B : Set X} (α : OrientedPath A B) (t : I) :
    α.reverse.path t = α.path (σ t) :=
  rfl

/-! ### End points slide inside the subspaces -/

/-- The class of an oriented path does not change when a path inside `E i` is put in front of
it and a path inside `E j` behind it. -/
theorem homOfPath_slide {i j : ι} (α : OrientedPath (E i) (E j)) {x : E i} {y : E j}
    (a : Path x α.source) (b : Path α.target y) :
    relativeFundamentalGroupoid.homOfPath E ⟨x, y, (a.map continuous_subtype_val).trans
        (α.path.trans (b.map continuous_subtype_val))⟩ =
      relativeFundamentalGroupoid.homOfPath E α := by
  refine Quotient.sound ((homotopic_iff _ _).2 ?_)
  show (cls (a.map continuous_subtype_val) ≫ cls α.path ≫ cls (b.map continuous_subtype_val)) ≫
    link y α.target = link x α.source ≫ cls α.path
  simp [cls_map_eq_link, link_comp, link_self]

/-- A path that stays inside `E i` gives the identity of `E i`. -/
theorem homOfPath_eq_id_of_path_mem (i : ι) {x y : E i} (a : Path x y) :
    relativeFundamentalGroupoid.homOfPath E ⟨x, y, a.map continuous_subtype_val⟩ =
      (relativeFundamentalGroupoid E).id i := by
  rw [id_eq_homOfPath_const E i x]
  refine Quotient.sound ((homotopic_iff _ _).2 ?_)
  show cls (a.map continuous_subtype_val) ≫ link y x = link x x ≫ 𝟙 _
  simp [cls_map_eq_link, link_comp]

/-! ### Base points: the morphisms are the path classes of `X` between chosen points -/

/-- Between fixed points `x` of `E i` and `y` of `E j`, two paths give the same morphism exactly
when they are homotopic with fixed end points. -/
theorem homOfPath_eq_iff_of_points {i j : ι} (x : E i) (y : E j) (p q : Path (x : X) (y : X)) :
    relativeFundamentalGroupoid.homOfPath E ⟨x, y, p⟩ =
      relativeFundamentalGroupoid.homOfPath E ⟨x, y, q⟩ ↔ p.Homotopic q := by
  rw [← Path.Homotopic.Quotient.eq]
  refine ⟨fun h => ?_, fun h => Quotient.sound ((homotopic_iff _ _).2 ?_)⟩
  · have h' := (homotopic_iff _ _).1 (Quotient.exact h)
    have h'' : cls p ≫ link y y = link x x ≫ cls q := h'
    simpa [link_self] using h''
  · show cls p ≫ link y y = link x x ≫ cls q
    simpa [link_self] using h

/-- Every morphism from `E i` to `E j` is the class of a path between any chosen points `x` of
`E i` and `y` of `E j`. -/
theorem exists_path_homOfPath_eq {i j : ι} (x : E i) (y : E j)
    (f : (relativeFundamentalGroupoid E).Hom i j) :
    ∃ p : Path (x : X) (y : X), relativeFundamentalGroupoid.homOfPath E ⟨x, y, p⟩ = f := by
  obtain ⟨α, rfl⟩ := exists_homOfPath_eq E f
  exact ⟨_, homOfPath_slide E α (PathConnectedSpace.somePath x α.source)
    (PathConnectedSpace.somePath α.target y)⟩

/-- Between chosen base points the composition is the concatenation of paths. -/
theorem homOfPath_comp_of_points {i j k : ι} (x : E i) (y : E j) (z : E k)
    (p : Path (x : X) (y : X)) (q : Path (y : X) (z : X)) :
    (relativeFundamentalGroupoid E).comp (relativeFundamentalGroupoid.homOfPath E ⟨x, y, p⟩)
        (relativeFundamentalGroupoid.homOfPath E ⟨y, z, q⟩) =
      relativeFundamentalGroupoid.homOfPath E ⟨x, z, p.trans q⟩ := by
  refine Quotient.sound ((homotopic_iff _ _).2 ?_)
  show (cls p ≫ link y y ≫ cls q) ≫ link z z = link x x ≫ cls p ≫ cls q
  simp [link_self]

/-! ### Existence and uniqueness of morphisms -/

/-- There is a morphism from `E i` to `E j` exactly when some point of `E i` is joined to some
point of `E j` by a path of `X`. -/
theorem nonempty_hom_iff (i j : ι) :
    Nonempty ((relativeFundamentalGroupoid E).Hom i j) ↔ ∃ x ∈ E i, ∃ y ∈ E j, Joined x y := by
  constructor
  · rintro ⟨f⟩
    obtain ⟨α, -⟩ := exists_homOfPath_eq E f
    exact ⟨α.source, α.source.2, α.target, α.target.2, ⟨α.path⟩⟩
  · rintro ⟨x, hx, y, hy, ⟨p⟩⟩
    exact ⟨relativeFundamentalGroupoid.homOfPath E ⟨⟨x, hx⟩, ⟨y, hy⟩, p⟩⟩

/-- In a path connected space, as in the source, any two of the subspaces are joined by a
morphism. -/
theorem nonempty_hom [PathConnectedSpace X] (i j : ι) :
    Nonempty ((relativeFundamentalGroupoid E).Hom i j) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty (E i))
  obtain ⟨y⟩ := (inferInstance : Nonempty (E j))
  exact (nonempty_hom_iff E i j).2 ⟨x, x.2, y, y.2, PathConnectedSpace.joined _ _⟩

/-- In a simply connected space there is at most one morphism between two of the subspaces. -/
theorem subsingleton_hom [SimplyConnectedSpace X] (i j : ι) :
    Subsingleton ((relativeFundamentalGroupoid E).Hom i j) := by
  refine ⟨fun f g => ?_⟩
  obtain ⟨α, rfl⟩ := exists_homOfPath_eq E f
  obtain ⟨β, rfl⟩ := exists_homOfPath_eq E g
  exact Quotient.sound ((homotopic_iff _ _).2 (Subsingleton.elim (α := Path.Homotopic.Quotient
    (α.source : X) (β.target : X)) _ _))

end general

/-! ### The subspaces are points: the fundamental groupoid on a set of vertices -/

section vertices

universe u

variable {X : Type u} [TopologicalSpace X]

/-- When the subspaces are the points of a set `V`, the groupoid is the fundamental groupoid of
`X` on the set `V` of vertices: the morphisms correspond, the class of a path to the class of
the path, and the correspondence respects composition. -/
theorem exists_equiv_fundamentalGroupoidOn (V : Set X) :
    ∃ Φ : ∀ v w : V, (relativeFundamentalGroupoid fun v : V => ({(v : X)} : Set X)).Hom v w ≃
        @Quiver.Hom (fundamentalGroupoidOn X V) _ v w,
      (∀ (v w : V) (p : Path (v : X) (w : X)),
        Φ v w (relativeFundamentalGroupoid.homOfPath (fun v : V => ({(v : X)} : Set X))
          ⟨⟨v, rfl⟩, ⟨w, rfl⟩, p⟩) = fundamentalGroupoidOn.homOfPath p) ∧
      ∀ (u v w : V) (f : (relativeFundamentalGroupoid fun v : V => ({(v : X)} : Set X)).Hom u v)
        (g : (relativeFundamentalGroupoid fun v : V => ({(v : X)} : Set X)).Hom v w),
        Φ u w ((relativeFundamentalGroupoid fun v : V => ({(v : X)} : Set X)).comp f g) =
          CategoryStruct.comp (obj := fundamentalGroupoidOn X V) (Φ u v f) (Φ v w g) := by
  classical
  let E : V → Set X := fun v => {(v : X)}
  let Ψ : ∀ v w : V, @Quiver.Hom (fundamentalGroupoidOn X V) _ v w →
      (relativeFundamentalGroupoid E).Hom v w := fun v w q =>
    Quotient.lift (fun p : Path (v : X) (w : X) =>
      relativeFundamentalGroupoid.homOfPath E ⟨⟨v, rfl⟩, ⟨w, rfl⟩, p⟩)
      (fun p p' h => (homOfPath_eq_iff_of_points E ⟨v, rfl⟩ ⟨w, rfl⟩ p p').2 h) q.hom
  have hΨ : ∀ v w, Function.Bijective (Ψ v w) := by
    intro v w
    constructor
    · rintro ⟨q⟩ ⟨q'⟩ h
      induction q using Quotient.inductionOn with | h p => ?_
      induction q' using Quotient.inductionOn with | h p' => ?_
      exact congrArg InducedCategory.homMk
        (Quotient.sound ((homOfPath_eq_iff_of_points E ⟨v, rfl⟩ ⟨w, rfl⟩ p p').1 h))
    · intro f
      obtain ⟨p, rfl⟩ := exists_path_homOfPath_eq E ⟨v, rfl⟩ ⟨w, rfl⟩ f
      exact ⟨fundamentalGroupoidOn.homOfPath p, rfl⟩
  have h1 : ∀ (v w : V) (p : Path (v : X) (w : X)),
      (Equiv.ofBijective (Ψ v w) (hΨ v w)).symm (relativeFundamentalGroupoid.homOfPath E
        ⟨⟨v, rfl⟩, ⟨w, rfl⟩, p⟩) = fundamentalGroupoidOn.homOfPath p :=
    fun v w p => (Equiv.symm_apply_eq _).2 rfl
  refine ⟨fun v w => (Equiv.ofBijective (Ψ v w) (hΨ v w)).symm, h1, fun u v w f g => ?_⟩
  obtain ⟨p, rfl⟩ := exists_path_homOfPath_eq E ⟨u, rfl⟩ ⟨v, rfl⟩ f
  obtain ⟨q, rfl⟩ := exists_path_homOfPath_eq E ⟨v, rfl⟩ ⟨w, rfl⟩ g
  rw [homOfPath_comp_of_points E, h1, h1, h1]
  rfl

end vertices

/-! ### The circle with one contractible subspace -/

section circle

variable (E : Set Circle) [ContractibleSpace E] (a : ℝ) (ha : Circle.exp a ∈ E)

/-- On the circle with one contractible subspace `E`, a point or an arc, containing the point
`exp a`: the loops that run `k` and `l` times around the circle give the same endomorphism of
`E` only if `k = l`.  So the homotopies do not let the end points leave `E`. -/
theorem circle_loop_eq_iff (k l : ℤ) :
    relativeFundamentalGroupoid.homOfPath (fun _ : Unit => E) (i := ()) (j := ())
        ⟨⟨_, ha⟩, ⟨_, ha⟩, Circle.loop a k⟩ =
      relativeFundamentalGroupoid.homOfPath (fun _ : Unit => E) (i := ()) (j := ())
        ⟨⟨_, ha⟩, ⟨_, ha⟩, Circle.loop a l⟩ ↔ k = l := by
  rw [homOfPath_eq_iff_of_points (fun _ : Unit => E) (i := ()) (j := ())]
  constructor
  · intro h
    have h' := congrArg (fun q => Circle.fundamentalGroupEquiv (Circle.exp a)
      (FundamentalGroup.fromPath q)) (Path.Homotopic.Quotient.eq.2 h)
    simp only [Circle.fundamentalGroupEquiv_loop] at h'
    exact Multiplicative.ofAdd.injective h'
  · rintro rfl
    exact Path.Homotopic.refl _

/-- Every endomorphism of `E` is the class of a loop running `k` times around the circle, for
exactly one integer `k`. -/
theorem circle_existsUnique_loop
    (f : (relativeFundamentalGroupoid fun _ : Unit => E).Hom () ()) :
    ∃! k : ℤ, relativeFundamentalGroupoid.homOfPath (fun _ : Unit => E) (i := ()) (j := ())
      ⟨⟨_, ha⟩, ⟨_, ha⟩, Circle.loop a k⟩ = f := by
  obtain ⟨p, rfl⟩ := exists_path_homOfPath_eq (fun _ : Unit => E) (i := ()) (j := ())
    ⟨_, ha⟩ ⟨_, ha⟩ f
  refine ⟨Multiplicative.toAdd (Circle.fundamentalGroupEquiv (Circle.exp a)
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))), ?_, fun l hl => ?_⟩
  · beta_reduce
    rw [homOfPath_eq_iff_of_points (fun _ : Unit => E) (i := ()) (j := ()),
      ← Path.Homotopic.Quotient.eq]
    refine (Circle.fundamentalGroupEquiv (Circle.exp a)).injective ?_
    exact (Circle.fundamentalGroupEquiv_loop a _).trans (ofAdd_toAdd _)
  · beta_reduce at hl
    rw [homOfPath_eq_iff_of_points (fun _ : Unit => E) (i := ()) (j := ()),
      ← Path.Homotopic.Quotient.eq] at hl
    rw [← hl]
    exact (congrArg Multiplicative.toAdd (Circle.fundamentalGroupEquiv_loop a l)).symm

/-- The loops compose by adding the numbers of turns. -/
theorem circle_loop_comp_loop (k l : ℤ) :
    (relativeFundamentalGroupoid fun _ : Unit => E).comp
        (relativeFundamentalGroupoid.homOfPath (fun _ : Unit => E) (i := ()) (j := ())
          ⟨⟨_, ha⟩, ⟨_, ha⟩, Circle.loop a k⟩)
        (relativeFundamentalGroupoid.homOfPath (fun _ : Unit => E) (i := ()) (j := ())
          ⟨⟨_, ha⟩, ⟨_, ha⟩, Circle.loop a l⟩) =
      relativeFundamentalGroupoid.homOfPath (fun _ : Unit => E) (i := ()) (j := ())
        ⟨⟨_, ha⟩, ⟨_, ha⟩, Circle.loop a (k + l)⟩ := by
  rw [homOfPath_comp_of_points (fun _ : Unit => E) (i := ()) (j := ()) (k := ()),
    homOfPath_eq_iff_of_points (fun _ : Unit => E) (i := ()) (j := ()),
    ← Path.Homotopic.Quotient.eq]
  refine (Circle.fundamentalGroupEquiv (Circle.exp a)).injective ?_
  have h : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((Circle.loop a k).trans (Circle.loop a l))) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Circle.loop a l)) *
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Circle.loop a k)) := rfl
  have key : Circle.fundamentalGroupEquiv (Circle.exp a) (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk ((Circle.loop a k).trans (Circle.loop a l)))) =
      Circle.fundamentalGroupEquiv (Circle.exp a) (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (Circle.loop a (k + l)))) := by
    rw [h, map_mul, Circle.fundamentalGroupEquiv_loop, Circle.fundamentalGroupEquiv_loop,
      Circle.fundamentalGroupEquiv_loop, ← ofAdd_add, add_comm]
  exact key

/-- The loop that runs once around the circle is not the identity of `E`. -/
theorem circle_loop_one_ne_id :
    relativeFundamentalGroupoid.homOfPath (fun _ : Unit => E) (i := ()) (j := ())
        ⟨⟨_, ha⟩, ⟨_, ha⟩, Circle.loop a 1⟩ ≠
      (relativeFundamentalGroupoid fun _ : Unit => E).id () := by
  have h0 : (relativeFundamentalGroupoid fun _ : Unit => E).id () =
      relativeFundamentalGroupoid.homOfPath (fun _ : Unit => E) (i := ()) (j := ())
        ⟨⟨_, ha⟩, ⟨_, ha⟩, Circle.loop a 0⟩ := by
    have hp : Path.refl (Circle.exp a) = Circle.loop a 0 := by
      ext t
      simp [Circle.loop]
    rw [id_eq_homOfPath_const (fun _ : Unit => E) () ⟨_, ha⟩, ← hp]
    rfl
  rw [h0, Ne, circle_loop_eq_iff]
  exact one_ne_zero

end circle

/-- The circle with the base point `exp 0`, the subspace being this point: the loop that runs
once around the circle is not the identity. -/
theorem circle_point_loop_ne_id :
    relativeFundamentalGroupoid.homOfPath (fun _ : Unit => ({Circle.exp 0} : Set Circle))
        (i := ()) (j := ()) ⟨⟨_, rfl⟩, ⟨_, rfl⟩, Circle.loop 0 1⟩ ≠
      (relativeFundamentalGroupoid fun _ : Unit => ({Circle.exp 0} : Set Circle)).id () :=
  circle_loop_one_ne_id ({Circle.exp 0} : Set Circle) 0 rfl

/-! ### Two disjoint intervals of the real line -/

section intervals

/-- The intervals `[0, 1]` and `[2, 3]` of the real line, indexed by the truth values. -/
def intervals (b : Bool) : Set ℝ :=
  if b then Set.Icc 2 3 else Set.Icc 0 1

/-- The two intervals are contractible. -/
theorem contractibleSpace_intervals (b : Bool) : ContractibleSpace (intervals b) := by
  cases b
  · exact (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by norm_num⟩
  · exact (convex_Icc (2 : ℝ) 3).contractibleSpace ⟨2, by norm_num⟩

attribute [local instance] contractibleSpace_intervals

/-- The two intervals are disjoint, as the source asks of the subspaces. -/
theorem disjoint_intervals : Disjoint (intervals false) (intervals true) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  have h1 : x ≤ 1 := hx.2
  have h2 : (2 : ℝ) ≤ x := hx'.1
  linarith

/-- An example of the kind of the source: the real line, a path connected space, with the two
disjoint contractible subspaces `[0, 1]` and `[2, 3]`.  There is exactly one morphism between
any two of the subspaces; the one from `[0, 1]` to `[2, 3]` is the class of a path that leaves
both of them. -/
theorem nonempty_unique_hom_intervals (b c : Bool) :
    Nonempty (Unique ((relativeFundamentalGroupoid intervals).Hom b c)) := by
  obtain ⟨f⟩ := nonempty_hom intervals b c
  exact ⟨{ default := f, uniq := fun g => (subsingleton_hom intervals b c).elim g f }⟩

end intervals

/-! ### A space that is not path connected -/

/-- In the discrete space of the two truth values, with its two points as the subspaces, there
is no morphism from one point to the other: no path joins them. -/
theorem isEmpty_hom_bool :
    IsEmpty ((relativeFundamentalGroupoid fun b : Bool => ({b} : Set Bool)).Hom false true) := by
  rw [← not_nonempty_iff, nonempty_hom_iff]
  rintro ⟨x, hx, y, hy, ⟨p⟩⟩
  have h := (isPreconnected_range p.continuous).subsingleton (Set.mem_range_self 0)
    (Set.mem_range_self 1)
  rw [p.source, p.target, Set.mem_singleton_iff.1 hx, Set.mem_singleton_iff.1 hy] at h
  exact Bool.false_ne_true h

end Topology.RelativeFundamentalGroupoidSanity
