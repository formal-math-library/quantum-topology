import Canon.Lemmas.StringNet.GraphBimodule
import Canon.Lemmas.TensorCat.SimpleClass
import Canon.StringNet.DualGraphMap
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.Sigma

/-!
# The sites of the Levin–Wen model with split links

Let `Γ` be a graph on a closed oriented surface whose faces are discs, given as a combinatorial
map, and `C` a fusion category over `ℂ`. The Levin–Wen model has a site on every link, with the
simple objects of `C` as basis states, and a site at every vertex, with a labelling of the
half-edges at it and a vector of a basis of the morphism space of these labels. With split links
the site of every link is replaced by the sites of its two halves, with the same states. The
graph `Γ` is dual to the cell decomposition `Γ.dual`, so a configuration in which the two halves
of every link agree and the vertices fit the half-edges is a vector of the string-net space of
`Γ.dual`.

## Main definitions

* `StringNet.SplitEdgeSite`: the basis of the local space of a link site or a vertex.
-/

universe v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat

section Basic

variable (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [RightRigidCategory C]
  {D V E F : Type t} [Finite D] (Γ : CombinatorialMapB D V E F) (o : Orientation Γ.dual)
  (first : {a : V → D // ∀ v, Γ.vert (a v) = v})

open Classical in
/-- The product of the objects that the half-edges at the vertex `v` show to it, in the cyclic
order of the map from the half-edge `first v`: a half-edge labelled `i` shows the representative
of `i` or its dual, according to the orientation of its link. -/
noncomputable def vertexWord (v : V) (x : {h : D // Γ.vert h = v} → SimpleClass C) : C :=
  listObj (fun d => if h : Γ.vert (Γ.flip d) = v then signed (o.1 d) (x ⟨Γ.flip d, h⟩).out
    else 𝟙_ C) (walk Γ.dual (Γ.flip (first.1 v)))

/-- The basis of the local Hilbert space of the Levin–Wen model of a fusion category `C` at a
site of the graph `Γ`: an element of `E`, that is a link, or, when the links are `split`, of `D`,
that is a half of a link, or else a vertex.
At a link, and at each half of a split link, it is the set of simple objects up to isomorphism,
the label read along the orientation `o` of the link, so that reading against the orientation
gives the dual label. At a vertex it is, for every labelling of the half-edges at the vertex, a
basis of the space of morphisms from the unit object to the product of the labels around the
vertex: the multiplicity space, which is zero unless the labels obey the branching rules. Without
split links these are the factors of the Hilbert space of Qiu–Wang on the dual cell decomposition;
with split links the factor of a link occurs twice, once for each half.

See more: levin-wen-detecting-topological-order p.4
See more: kirillov-string-net-turaev-viro p.10
See more: qiu-wang-ground-subspaces-codes p.14
Convention: all links are split at once, serving every region, where levin-wen splits those crossing the boundary of one region; vertex spaces are qiu-wang's for any multiplicities, read from `first v` in rotation order, and without multiplicities add nothing to labels obeying the branching rules. -/
@[nolint unusedArguments]
def SplitEdgeSite [IsFusion ℂ C] (split : Bool) :
    (Bool.rec (motive := fun _ => Type t) E D split) ⊕ V → Type (max u t)
  | Sum.inl _ => ULift.{max u t} (SimpleClass C)
  | Sum.inr v => Σ x : {h : D // Γ.vert h = v} → SimpleClass C,
      Fin (Module.finrank ℂ (𝟙_ C ⟶ vertexWord C Γ o first v x))

variable [IsFusion ℂ C]

noncomputable instance (split : Bool) (s : (Bool.rec (motive := fun _ => Type t) E D split) ⊕ V) :
    Fintype (SplitEdgeSite C Γ o first split s) :=
  haveI := SimpleClass.finite_of_isFiniteAbelian ℂ C
  letI := Fintype.ofFinite (SimpleClass C)
  match s with
  | Sum.inl _ => inferInstanceAs (Fintype (ULift.{max u t} _))
  | Sum.inr v =>
    letI := Fintype.ofFinite ({h : D // Γ.vert h = v} → SimpleClass C)
    inferInstanceAs (Fintype (Σ _ : {h : D // Γ.vert h = v} → SimpleClass C, Fin _))

noncomputable instance (split : Bool) (s : (Bool.rec (motive := fun _ => Type t) E D split) ⊕ V) :
    DecidableEq (SplitEdgeSite C Γ o first split s) :=
  Classical.decEq _

variable {C Γ o first}

/-- The configuration on half-edges and vertices that a configuration shows: itself when the
links are split, and otherwise the one in which both halves of a link have the label of the
link. -/
def halfConfig : ∀ split : Bool,
    (∀ s : (Bool.rec (motive := fun _ => Type t) E D split) ⊕ V,
      SplitEdgeSite C Γ o first split s) →
      ∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s
  | true, c => c
  | false, c => fun s =>
    match s with
    | Sum.inl h => ⟨(c (Sum.inl (Γ.edge h))).down⟩
    | Sum.inr v => c (Sum.inr v)

/-- When the links are split a configuration shows itself. -/
@[simp]
theorem halfConfig_true (c : ∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s) :
    halfConfig true c = c :=
  funext fun _ => rfl

/-- The label of a half-edge in a configuration. -/
def halfLabel (c : ∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s) (h : D) : SimpleClass C :=
  (c (Sum.inl h)).down

/-- The two halves of the link `e` have the same label. -/
def LinkAgrees (c : ∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s) (e : E) : Prop :=
  ∀ h, Γ.edge h = e → halfLabel c (Γ.flip h) = halfLabel c h

/-- The vertex `v` holds a morphism for the labels of the half-edges at it. -/
def VertexFits (c : ∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s) (v : V) : Prop :=
  ∀ h : {h : D // Γ.vert h = v}, (c (Sum.inr v)).1 h = halfLabel c h.1

/-- All links agree and all vertices fit. -/
def IsNet (c : ∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s) : Prop :=
  (∀ e, LinkAgrees c e) ∧ ∀ v, VertexFits c v

/-- The label of a link of a configuration, read off one of its halves. -/
noncomputable def linkLabel (c : ∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s) (e : E) : SimpleClass C :=
  halfLabel c (Function.surjInv Γ.edge_surjective e)

omit [IsFusion ℂ C] [Linear ℂ C] in
/-- The word of a vertex whose half-edges carry the labels of their links is the product of
the colours of the sides of its cell in the dual decomposition. -/
theorem vertexWord_edge (l : E → SimpleClass C) (v : V) :
    vertexWord C Γ o first v (fun h => l (Γ.edge h.1)) =
      boundaryWord Γ.dual o (fun v => Γ.flip (first.1 v)) (fun e => (l e).out) v := by
  classical
  have hbase : ∀ v, Γ.dual.face (Γ.flip (first.1 v)) = v := fun v =>
    (congrArg Γ.vert (Γ.flip_flip (first.1 v))).trans (first.2 v)
  have hobj : ∀ {f g : D → C} {L : List D}, (∀ d ∈ L, f d = g d) → listObj f L = listObj g L := by
    intro f g L h
    induction L with
    | nil => rfl
    | cons a L ih =>
      change f a ⊗ listObj f L = g a ⊗ listObj g L
      rw [h a List.mem_cons_self, ih fun d hd => h d (List.mem_cons_of_mem a hd)]
  refine hobj fun d hd => ?_
  have hd' : Γ.vert (Γ.flip d) = v := (mem_walk_base_iff Γ.dual hbase v d).1 hd
  rw [dif_pos hd']
  exact congrArg (fun e => signed (o.1 d) (l e).out)
    ((Γ.edge_eq_iff (Γ.flip d) d).2 (Or.inr (Γ.flip_flip d).symm))

/-- Without defects a half-edge has the label of its link. -/
theorem IsNet.halfLabel_eq {c : ∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s} (hc : IsNet c)
    (h : D) :
    halfLabel c h = linkLabel c (Γ.edge h) := by
  have hs : Γ.edge (Function.surjInv Γ.edge_surjective (Γ.edge h)) = Γ.edge h :=
    Function.surjInv_eq _ _
  rcases (Γ.edge_eq_iff h _).1 hs.symm with h' | h'
  · exact (congrArg (halfLabel c) h').symm
  · exact ((congrArg (halfLabel c) h').trans (hc.1 _ h rfl)).symm

/-- In a configuration without defects the word of a vertex is the product of the colours of the
sides of its cell in the dual decomposition. -/
theorem vertexWord_eq_boundaryWord {c : ∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s} (hc : IsNet c)
    (v : V) :
    vertexWord C Γ o first v (c (Sum.inr v)).1 =
      boundaryWord Γ.dual o (fun v => Γ.flip (first.1 v)) (fun e => (linkLabel c e).out) v :=
  (congrArg (vertexWord C Γ o first v)
    (funext fun h => (hc.2 v h).trans (hc.halfLabel_eq h.1))).trans (vertexWord_edge _ v)

end Basic

section Nets

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsFusion ℂ C]
  {D V E F : Type t} [Fintype D] [Fintype E] (Γ : CombinatorialMapB D V E F)
  (o : Orientation Γ.dual) (first : {a : V → D // ∀ v, Γ.vert (a v) = v})
  (B : ∀ W : C, Fin (Module.finrank ℂ (𝟙_ C ⟶ W)) → (𝟙_ C ⟶ W))

open Classical in
/-- The string net of a configuration: the dual graph with the link labels and the vertex
morphisms, weighted by the positive square root of the dimension of every link label, and zero
for a configuration with a defect. -/
noncomputable def netState (c : ∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s) :
    space ℂ C Γ.dual o (fun v => Γ.flip (first.1 v)) :=
  if hc : IsNet c then
    (∏ e, (Real.sqrt (PivotalCategoryB.scalarDim ℂ (linkLabel c e).out).re : ℂ)) •
      mk ℂ Γ.dual o _ (fun e => (linkLabel c e).out) fun v =>
        B _ (c (Sum.inr v)).2 ≫ eqToHom (vertexWord_eq_boundaryWord hc v)
  else 0

end Nets

end StringNet
