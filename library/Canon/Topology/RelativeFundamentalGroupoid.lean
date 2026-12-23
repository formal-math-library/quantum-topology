/-
The fundamental groupoid of a space relative to a family of contractible subspaces.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Homotopy.Contractible

/-!
# The fundamental groupoid relative to contractible subspaces

Let `X` be a space with a family `E i` of contractible subspaces.  The fundamental groupoid
`π₁(X, {E i})` has one object for each member of the family.  A morphism from `E i` to `E j` is
a class of paths in `X` that start in `E i` and end in `E j`, two paths being in one class when
one can be deformed into the other while the starting point stays in `E i` and the end point
stays in `E j`.  Two classes are composed by joining representatives through a path inside the
middle subspace.

## Main definitions

* `Topology.OrientedPath A B`: the paths of `X` from the subset `A` to the subset `B`.
* `Topology.OrientedPath.Homotopic`: the homotopy relation, with end points sliding in `A` and
  in `B`.
* `Topology.relativeFundamentalGroupoid E`: the groupoid `π₁(X, {E i})`, on the index type.
* `Topology.relativeFundamentalGroupoid.homOfPath E α`: the morphism given by an oriented path.
-/

open unitInterval CategoryTheory

namespace Topology

variable {X : Type*} [TopologicalSpace X]

/-- An *oriented path from `A` to `B`* in the space `X`: a point of the subset `A`, a point of
the subset `B` and a path from the first to the second, that is, a continuous map
`α : [0, 1] → X` with `α 0 ∈ A` and `α 1 ∈ B`. -/
abbrev OrientedPath (A B : Set X) : Type _ :=
  Σ (x : A) (y : B), Path (x : X) (y : X)

namespace OrientedPath

variable {A B C D : Set X}

/-- The starting point of an oriented path, a point of `A`. -/
abbrev source (α : OrientedPath A B) : A :=
  α.1

/-- The end point of an oriented path, a point of `B`. -/
abbrev target (α : OrientedPath A B) : B :=
  α.2.1

/-- The path of `X` from the starting point to the end point. -/
abbrev path (α : OrientedPath A B) : Path (α.source : X) (α.target : X) :=
  α.2.2

/-- Two oriented paths from `A` to `B` are *homotopic* when there is a homotopy from the one to
the other through continuous maps `γ : [0, 1] → X` with `γ 0 ∈ A` and `γ 1 ∈ B`: the end
points may slide inside `A` and inside `B`. -/
def Homotopic (α α' : OrientedPath A B) : Prop :=
  ContinuousMap.HomotopicWith (α.path : C(I, X)) (α'.path : C(I, X)) fun γ => γ 0 ∈ A ∧ γ 1 ∈ B

/-- Every oriented path is homotopic to itself. -/
theorem Homotopic.refl (α : OrientedPath A B) : α.Homotopic α :=
  ContinuousMap.HomotopicWith.refl _ ⟨by simp, by simp⟩

/-- The homotopy relation of oriented paths is symmetric. -/
theorem Homotopic.symm {α α' : OrientedPath A B} (h : α.Homotopic α') : α'.Homotopic α :=
  ContinuousMap.HomotopicWith.symm h

/-- The homotopy relation of oriented paths is transitive. -/
theorem Homotopic.trans {α α' α'' : OrientedPath A B} (h : α.Homotopic α')
    (h' : α'.Homotopic α'') : α.Homotopic α'' :=
  ContinuousMap.HomotopicWith.trans h h'

/-- The homotopy relation on the oriented paths from `A` to `B`, as a setoid. -/
def setoid (A B : Set X) : Setoid (OrientedPath A B) :=
  ⟨Homotopic, Homotopic.refl, Homotopic.symm, Homotopic.trans⟩

/-- The constant oriented path at a point of `A`. -/
def const (x : A) : OrientedPath A A :=
  ⟨x, x, Path.refl (x : X)⟩

/-- The reversed oriented path `t ↦ α (1 - t)`. -/
def reverse (α : OrientedPath A B) : OrientedPath B A :=
  ⟨α.target, α.source, α.path.symm⟩

/-- The concatenation `α · δ · β` of an oriented path `α` from `A` to `B` and an oriented path
`β` from `B` to `C`, through a path `δ` inside `B` from the end point of `α` to the starting
point of `β`. -/
noncomputable def concat [PathConnectedSpace B] (α : OrientedPath A B) (β : OrientedPath B C) :
    OrientedPath A C :=
  ⟨α.source, β.target, α.path.trans
    (((PathConnectedSpace.somePath α.target β.source).map continuous_subtype_val).trans β.path)⟩

/-! ### Sliding an end point along a path -/

/-- A path `p` followed by a path `q` inside `B` is homotopic to `p`, the end point sliding
along `q`. -/
theorem homotopicWith_trans_right {x y z : X} (p : Path x y) (q : Path y z) (hx : x ∈ A)
    (hq : ∀ t, q t ∈ B) :
    ContinuousMap.HomotopicWith (p : C(I, X)) (p.trans q : C(I, X))
      fun γ => γ 0 ∈ A ∧ γ 1 ∈ B := by
  refine ⟨⟨⟨⟨fun st => (p.trans q).extend ((st.2 : ℝ) * (1 + (st.1 : ℝ)) / 2), ?_⟩, ?_, ?_⟩, ?_⟩⟩
  · exact (p.trans q).continuous_extend.comp (by fun_prop)
  · intro t
    show (p.trans q).extend ((t : ℝ) * (1 + ((0 : I) : ℝ)) / 2) = p t
    rw [Path.extend_trans_of_le_half _ _ (by have := t.2.2; simp; linarith)]
    have : 2 * ((t : ℝ) * (1 + ((0 : I) : ℝ)) / 2) = t := by simp; ring
    rw [this, Path.extend_extends']
  · intro t
    show (p.trans q).extend ((t : ℝ) * (1 + ((1 : I) : ℝ)) / 2) = (p.trans q) t
    have : (t : ℝ) * (1 + ((1 : I) : ℝ)) / 2 = t := by simp; ring
    rw [this, Path.extend_extends']
  · intro s
    refine ⟨?_, ?_⟩
    · show (p.trans q).extend (((0 : I) : ℝ) * (1 + (s : ℝ)) / 2) ∈ A
      simpa using hx
    · show (p.trans q).extend (((1 : I) : ℝ) * (1 + (s : ℝ)) / 2) ∈ B
      rw [Path.extend_trans_of_half_le _ _ (by have := s.2.1; simp; linarith)]
      have : 2 * (((1 : I) : ℝ) * (1 + (s : ℝ)) / 2) - 1 = s := by simp; ring
      rw [this, Path.extend_extends']
      exact hq s

/-- A path `a` inside `A` followed by a path `q` is homotopic to `q`, the starting point
sliding along `a`. -/
theorem homotopicWith_trans_left {x y z : X} (a : Path x y) (q : Path y z)
    (ha : ∀ t, a t ∈ A) (hz : z ∈ B) :
    ContinuousMap.HomotopicWith (a.trans q : C(I, X)) (q : C(I, X))
      fun γ => γ 0 ∈ A ∧ γ 1 ∈ B := by
  refine ⟨⟨⟨⟨fun st => (a.trans q).extend ((st.2 : ℝ) + (st.1 : ℝ) * (1 - (st.2 : ℝ)) / 2), ?_⟩,
    ?_, ?_⟩, ?_⟩⟩
  · exact (a.trans q).continuous_extend.comp (by fun_prop)
  · intro t
    show (a.trans q).extend ((t : ℝ) + ((0 : I) : ℝ) * (1 - (t : ℝ)) / 2) = (a.trans q) t
    have : (t : ℝ) + ((0 : I) : ℝ) * (1 - (t : ℝ)) / 2 = t := by simp
    rw [this, Path.extend_extends']
  · intro t
    show (a.trans q).extend ((t : ℝ) + ((1 : I) : ℝ) * (1 - (t : ℝ)) / 2) = q t
    rw [Path.extend_trans_of_half_le _ _ (by have := t.2.1; simp; linarith)]
    have : 2 * ((t : ℝ) + ((1 : I) : ℝ) * (1 - (t : ℝ)) / 2) - 1 = t := by simp; ring
    rw [this, Path.extend_extends']
  · intro s
    refine ⟨?_, ?_⟩
    · show (a.trans q).extend (((0 : I) : ℝ) + (s : ℝ) * (1 - ((0 : I) : ℝ)) / 2) ∈ A
      rw [Path.extend_trans_of_le_half _ _ (by have := s.2.2; simp; linarith)]
      have : 2 * (((0 : I) : ℝ) + (s : ℝ) * (1 - ((0 : I) : ℝ)) / 2) = s := by simp; ring
      rw [this, Path.extend_extends']
      exact ha s
    · show (a.trans q).extend (((1 : I) : ℝ) + (s : ℝ) * (1 - ((1 : I) : ℝ)) / 2) ∈ B
      simpa using hz

/-! ### Classes in the fundamental groupoid of `X` -/

/-- The class of a path of `X`, as a morphism of the fundamental groupoid of `X`. -/
abbrev cls {x y : X} (p : Path x y) : (⟨x⟩ : FundamentalGroupoid X) ⟶ ⟨y⟩ :=
  Path.Homotopic.Quotient.mk p

/-- The class in `X` of the paths inside the subspace `A` from `u` to `v`. -/
noncomputable abbrev link [PathConnectedSpace A] (u v : A) :
    (⟨(u : X)⟩ : FundamentalGroupoid X) ⟶ ⟨(v : X)⟩ :=
  cls ((PathConnectedSpace.somePath u v).map continuous_subtype_val)

/-- In a contractible subspace, every path from `u` to `v` has the class `link u v`. -/
theorem cls_map_eq_link [ContractibleSpace A] {u v : A} (a : Path u v) :
    cls (a.map continuous_subtype_val) = link u v :=
  Path.Homotopic.Quotient.eq.2
    ((SimplyConnectedSpace.paths_homotopic a _).map ⟨_, continuous_subtype_val⟩)

/-- The class of the paths inside `A` from a point to itself is the identity. -/
theorem link_self [ContractibleSpace A] (u : A) :
    link u u = 𝟙 (⟨(u : X)⟩ : FundamentalGroupoid X) := by
  rw [← cls_map_eq_link (Path.refl u)]
  rfl

/-- The classes of the paths inside `A` compose. -/
theorem link_comp [ContractibleSpace A] (u v w : A) : link u v ≫ link v w = link u w := by
  rw [← cls_map_eq_link ((PathConnectedSpace.somePath u v).trans (PathConnectedSpace.somePath v w)),
    Path.map_trans]
  rfl

/-- The classes of the paths inside `A` compose, in a longer composite. -/
theorem link_comp_assoc [ContractibleSpace A] (u v w : A) {Z : FundamentalGroupoid X}
    (f : (⟨(w : X)⟩ : FundamentalGroupoid X) ⟶ Z) : link u v ≫ link v w ≫ f = link u w ≫ f := by
  rw [← Category.assoc, link_comp]

/-- Two oriented paths between contractible subspaces are homotopic exactly when their
classes in the fundamental groupoid of `X` differ by the classes of the paths inside the two
subspaces that join their end points. -/
theorem homotopic_iff [ContractibleSpace A] [ContractibleSpace B] (α α' : OrientedPath A B) :
    α.Homotopic α' ↔
      cls α.path ≫ link α.target α'.target = link α.source α'.source ≫ cls α'.path := by
  constructor
  · rintro ⟨F⟩
    let a : Path α.source α'.source :=
      { toFun := fun t => ⟨F (t, 0), (F.prop t).1⟩
        continuous_toFun := by fun_prop
        source' := Subtype.ext (by simp)
        target' := Subtype.ext (by simp) }
    let b : Path α.target α'.target :=
      { toFun := fun t => ⟨F (t, 1), (F.prop t).2⟩
        continuous_toFun := by fun_prop
        source' := Subtype.ext (by simp)
        target' := Subtype.ext (by simp) }
    rw [← cls_map_eq_link a, ← cls_map_eq_link b]
    have h := (Path.Homotopic.map_trans_evalAt F.toHomotopy Path.id).pathCast
      (x₂ := (α.source : X)) (x₃ := (α'.target : X)) (by simp) (by simp)
    refine (Path.Homotopic.Quotient.eq.2 ?_ : Path.Homotopic.Quotient.mk
      (α.path.trans (b.map continuous_subtype_val)) =
        Path.Homotopic.Quotient.mk ((a.map continuous_subtype_val).trans α'.path))
    convert h using 1 <;>
    · ext t
      simp only [Path.trans_apply, Path.cast_coe]
      split_ifs <;> rfl
  · intro h
    have h1 := homotopicWith_trans_right (A := A) (B := B) α.path
      ((PathConnectedSpace.somePath α.target α'.target).map continuous_subtype_val) α.source.2
      (fun t => Subtype.coe_prop _)
    have h3 := homotopicWith_trans_left (A := A) (B := B)
      ((PathConnectedSpace.somePath α.source α'.source).map continuous_subtype_val) α'.path
      (fun t => Subtype.coe_prop _) α'.target.2
    obtain ⟨G⟩ := Path.Homotopic.Quotient.exact h
    have h2 : ContinuousMap.HomotopicWith
        (α.path.trans ((PathConnectedSpace.somePath α.target α'.target).map
          continuous_subtype_val) : C(I, X))
        (((PathConnectedSpace.somePath α.source α'.source).map continuous_subtype_val).trans
          α'.path : C(I, X)) fun γ => γ 0 ∈ A ∧ γ 1 ∈ B :=
      ⟨⟨G.toHomotopy, fun t => ⟨by simp, by simp⟩⟩⟩
    exact h1.trans (h2.trans h3)

/-- The class of a concatenation: the class of the first path, the class of the paths inside
the middle subspace, the class of the second path. -/
theorem cls_concat [PathConnectedSpace B] (α : OrientedPath A B) (β : OrientedPath B C) :
    cls (α.concat β).path = cls α.path ≫ link α.target β.source ≫ cls β.path :=
  rfl

/-- Reversal respects the homotopy relation. -/
theorem Homotopic.reverse [ContractibleSpace A] [ContractibleSpace B] {α α' : OrientedPath A B}
    (h : α.Homotopic α') : α.reverse.Homotopic α'.reverse := by
  rw [homotopic_iff] at h
  refine (homotopic_iff _ _).2 ?_
  show Groupoid.inv (cls α.path) ≫ link α.source α'.source =
    link α.target α'.target ≫ Groupoid.inv (cls α'.path)
  calc Groupoid.inv (cls α.path) ≫ link α.source α'.source
      = Groupoid.inv (cls α.path) ≫ (link α.source α'.source ≫ cls α'.path) ≫
          Groupoid.inv (cls α'.path) := by simp
    _ = link α.target α'.target ≫ Groupoid.inv (cls α'.path) := by rw [← h]; simp

/-- Concatenation respects the homotopy relation. -/
theorem Homotopic.concat [ContractibleSpace A] [ContractibleSpace B] [ContractibleSpace C]
    {α α' : OrientedPath A B} {β β' : OrientedPath B C} (h : α.Homotopic α')
    (h' : β.Homotopic β') : (α.concat β).Homotopic (α'.concat β') := by
  rw [homotopic_iff] at h h'
  refine (homotopic_iff _ _).2 ?_
  show (cls α.path ≫ link α.target β.source ≫ cls β.path) ≫ link β.target β'.target =
    link α.source α'.source ≫ cls α'.path ≫ link α'.target β'.source ≫ cls β'.path
  rw [Category.assoc, Category.assoc, h', link_comp_assoc, ← link_comp_assoc α.target α'.target,
    ← Category.assoc, h, Category.assoc]

/-! ### The laws of a groupoid, on representatives -/

/-- A constant path is a left unit for the concatenation, up to homotopy. -/
theorem const_concat [ContractibleSpace A] [ContractibleSpace B] (x : A)
    (β : OrientedPath A B) : ((const x).concat β).Homotopic β := by
  refine (homotopic_iff _ _).2 ?_
  show (𝟙 _ ≫ link x β.source ≫ cls β.path) ≫ link β.target β.target =
    link x β.source ≫ cls β.path
  simp [link_self]

/-- A constant path is a right unit for the concatenation, up to homotopy. -/
theorem concat_const [ContractibleSpace A] [ContractibleSpace B] (α : OrientedPath A B)
    (y : B) : (α.concat (const y)).Homotopic α := by
  refine (homotopic_iff _ _).2 ?_
  show (cls α.path ≫ link α.target y ≫ 𝟙 _) ≫ link y α.target =
    link α.source α.source ≫ cls α.path
  simp [link_self, link_comp]

/-- The concatenation is associative, up to homotopy. -/
theorem concat_assoc [ContractibleSpace A] [ContractibleSpace B] [ContractibleSpace C]
    [ContractibleSpace D] (α : OrientedPath A B) (β : OrientedPath B C)
    (γ : OrientedPath C D) : ((α.concat β).concat γ).Homotopic (α.concat (β.concat γ)) := by
  refine (homotopic_iff _ _).2 ?_
  show ((cls α.path ≫ link α.target β.source ≫ cls β.path) ≫ link β.target γ.source ≫
      cls γ.path) ≫ link γ.target γ.target =
    link α.source α.source ≫ cls α.path ≫ link α.target β.source ≫ cls β.path ≫
      link β.target γ.source ≫ cls γ.path
  simp [link_self]

/-- The reversed path followed by the path is homotopic to a constant path. -/
theorem reverse_concat [ContractibleSpace A] [ContractibleSpace B] (α : OrientedPath A B)
    (y : B) : (α.reverse.concat α).Homotopic (const y) := by
  refine (homotopic_iff _ _).2 ?_
  show (Groupoid.inv (cls α.path) ≫ link α.source α.source ≫ cls α.path) ≫ link α.target y =
    link α.target y ≫ 𝟙 _
  simp [link_self]

/-- The path followed by the reversed path is homotopic to a constant path. -/
theorem concat_reverse [ContractibleSpace A] [ContractibleSpace B] (α : OrientedPath A B)
    (x : A) : (α.concat α.reverse).Homotopic (const x) := by
  refine (homotopic_iff _ _).2 ?_
  show (cls α.path ≫ link α.target α.target ≫ Groupoid.inv (cls α.path)) ≫ link α.source x =
    link α.source x ≫ 𝟙 _
  simp [link_self]

end OrientedPath

variable {ι : Type*}

/-- The *fundamental groupoid* `π₁(X, {E i})` of a space `X` relative to a family of contractible
subspaces `E i`, as a groupoid structure on the index type: there is one object for each
subspace `E i`.

* A morphism from `E i` to `E j` is a homotopy class of oriented paths from `E i` to `E j`, that
  is, of continuous maps `α : [0, 1] → X` with `α 0 ∈ E i` and `α 1 ∈ E j`; in a homotopy the
  end points may slide, the starting point inside `E i` and the end point inside `E j`.
* The composite of the class of `α`, from `E i` to `E j`, and the class of `β`, from `E j` to
  `E k`, is the class of the concatenation `α · δ · β`, where `δ` is a path inside `E j` from
  the end point of `α` to the starting point of `β`.
* The identity of `E i` is the class of a constant path at a point of `E i`.
* The inverse of the class of `α` is the class of the reversed path `t ↦ α (1 - t)`.

See more: costantino-le-stated-skein p.64
See more: costantino-le-stated-skein p.64
Convention: the composite `f ≫ g` is in diagrammatic order, first `f` from `E i` to `E j`, then `g` from `E j` to `E k`; the space need not be path connected and the subspaces need not be disjoint, neither being used. -/
@[instance_reducible]
noncomputable def relativeFundamentalGroupoid (E : ι → Set X) [∀ i, ContractibleSpace (E i)] :
    Groupoid ι where
  Hom i j := Quotient (OrientedPath.setoid (E i) (E j))
  id i := Quotient.mk _ (OrientedPath.const (Classical.arbitrary (E i)))
  comp f g := Quotient.map₂ OrientedPath.concat
    (fun _ _ h _ _ h' => OrientedPath.Homotopic.concat h h') f g
  inv f := Quotient.map OrientedPath.reverse (fun _ _ h => OrientedPath.Homotopic.reverse h) f
  id_comp f := Quotient.inductionOn f fun β => Quotient.sound (OrientedPath.const_concat _ β)
  comp_id f := Quotient.inductionOn f fun α => Quotient.sound (OrientedPath.concat_const α _)
  assoc f g h := Quotient.inductionOn₃ f g h fun α β γ =>
    Quotient.sound (OrientedPath.concat_assoc α β γ)
  inv_comp f := Quotient.inductionOn f fun α => Quotient.sound (OrientedPath.reverse_concat α _)
  comp_inv f := Quotient.inductionOn f fun α => Quotient.sound (OrientedPath.concat_reverse α _)

/-- The morphism of `π₁(X, {E i})` from `E i` to `E j` given by an oriented path from `E i` to
`E j`: its homotopy class. -/
def relativeFundamentalGroupoid.homOfPath (E : ι → Set X) [∀ i, ContractibleSpace (E i)]
    {i j : ι} (α : OrientedPath (E i) (E j)) : (relativeFundamentalGroupoid E).Hom i j :=
  Quotient.mk _ α

end Topology
