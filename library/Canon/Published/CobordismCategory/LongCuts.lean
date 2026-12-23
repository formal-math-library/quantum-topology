import Canon.CobordismProgram.CobordismCategory

/-!
# Long manifolds with cuts

Galatius, Madsen, Tillmann and Weiss compare the classifying space of the cobordism category with
a space of long manifolds: manifolds in `ℝ^q × ℝ` that are proper over the line, where the dimension
`q` of the background space is finite at a stage, and infinite in the end. In between stands
the choice of cuts, the regular values of the projection to the line, at which a long manifold
may be cut into bordisms. The long manifolds with a cut, in smooth families, are a simplicial
partially ordered set, in which a cut may be moved up on a fixed long manifold. Its nerves form a
bisimplicial set: families of long manifolds with a chain of cuts. This file defines its diagonal,
for manifolds with a tangential structure.

## Main definitions

* `Published.CobordismCategory.LongCut F E d q l`: families over the extended `l`-simplex of long
  manifolds with a cut.
* `Published.CobordismCategory.longCutPosets F E d q`: the simplicial partially ordered set that
  they form.
* `Published.CobordismCategory.longCutSpace F E d q`: the diagonal of the bisimplicial set of long
  manifolds with chains of cuts.
-/

namespace Published.CobordismCategory

open CategoryTheory Bundle HigherBord CobordismProgram

variable {X : Type} (F : Type) (E : X → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)]

/-- A smooth family over the extended simplex of dimension `l` of **long manifolds with a cut**:
submanifolds `W` of dimension `d` of `ℝ^q × ℝ` with an `E`-structure, proper over the line, and a
smooth function `cut` of the parameter, such that the projection of each member to the line is
transverse to the value of `cut`: at every point over that value some tangent vector of the member
is not horizontal. For `q = ∞` the manifolds over a compact set of parameters lie in one finite
stage of `ℝ^∞ × ℝ`.

See more: gmtw-homotopy-type-cobordism p.16
See more: gmtw-homotopy-type-cobordism p.14
See more: gmtw-homotopy-type-cobordism p.22
Convention: q is the source's d - 1 + n, or d - 1 + ∞; parameters are extended simplices; W with its structure is recorded by the graph of a bundle map from the vertical tangent bundle to E, which is θ*U_d in the source, the strict lifts being those that keep each vector. -/
@[ext]
structure LongCut (d : ℕ) (q : ℕ∞) (l : ℕ) where
  /-- The graph of the structure of the long manifolds. -/
  graph : Set (GraphInf F E 1 l)
  /-- They form a structured family over the whole line. -/
  isFamily : IsStructuredFamily F E d Set.univ graph
  /-- They lie in `ℝ^q × ℝ`. -/
  coordinate_eq_zero : ∀ z ∈ graph, ∀ i : ℕ, q ≤ i → z.1.1.1 i = 0
  /-- The cut of each member. -/
  cut : ExtSimplex l → ℝ
  /-- The cuts vary smoothly. -/
  isSmooth_cut : ExtSimplex.IsSmooth cut
  /-- The cuts are regular values of the projection to the line, member by member. -/
  transverse : ∀ z ∈ graph, graphTime z = cut (graphParam z) → ∃ w ∈ graph,
    w.1.1 = z.1.1 ∧ w.1.2.2 0 ≠ 0

variable {F E} {d l m : ℕ} {q : ℕ∞}

namespace LongCut

/-- Long manifolds with a cut are ordered by moving the cut up on the same manifolds, where the
set of parameters at which it stays is open. -/
instance : PartialOrder (LongCut F E d q l) where
  le A B := A.graph = B.graph ∧ A.cut ≤ B.cut ∧ IsOpen {s | A.cut s = B.cut s}
  le_refl A := ⟨rfl, le_rfl, by simp⟩
  le_trans A B C h h' := by
    refine ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, ?_⟩
    convert h.2.2.inter h'.2.2 using 1
    ext s
    refine ⟨fun hs => ?_, fun hs => Eq.trans hs.1 hs.2⟩
    have hAB : A.cut s = B.cut s := le_antisymm (h.2.1 s) ((h'.2.1 s).trans_eq hs.symm)
    exact ⟨hAB, hAB.symm.trans hs⟩
  le_antisymm A B h h' := LongCut.ext h.1 (le_antisymm h.2.1 h'.2.1)

/-- Pullback of a family of long manifolds with a cut along a map of extended simplices. -/
def pullback (f : Fin (m + 1) → Fin (l + 1)) (A : LongCut F E d q l) : LongCut F E d q m where
  graph := GraphInf.map f ⁻¹' A.graph
  isFamily := A.isFamily.pullback f
  coordinate_eq_zero z hz := A.coordinate_eq_zero _ hz
  cut s := A.cut (ExtSimplex.map f s)
  isSmooth_cut := by
    obtain ⟨G, hG, hGA⟩ := A.isSmooth_cut
    exact ⟨G ∘ ExtSimplex.pushforward f, hG.comp (ExtSimplex.pushforward f).contDiff,
      fun s => hGA (ExtSimplex.map f s)⟩
  transverse z hz h := by
    obtain ⟨w, hw, hwz, hne⟩ := A.transverse _ hz h
    have hw' : GraphInf.map f ((z.1.1, w.1.2), w.2) = w := Prod.ext (Prod.ext hwz.symm rfl) rfl
    exact ⟨((z.1.1, w.1.2), w.2), by rwa [Set.mem_preimage, hw'], rfl, hne⟩

/-- Pullback along the identity changes nothing. -/
theorem pullback_id (A : LongCut F E d q l) : A.pullback id = A :=
  LongCut.ext (Set.ext fun z => Iff.of_eq (congrArg (· ∈ A.graph) (GraphInf.map_id z)))
    (funext fun s => congrArg A.cut (ExtSimplex.map_id s))

/-- Pullback along a composite is pullback in two steps. -/
theorem pullback_comp {k : ℕ} (f : Fin (k + 1) → Fin (m + 1)) (g : Fin (m + 1) → Fin (l + 1))
    (A : LongCut F E d q l) : A.pullback (g ∘ f) = (A.pullback g).pullback f :=
  LongCut.ext (Set.ext fun z => Iff.of_eq (congrArg (· ∈ A.graph) (GraphInf.map_comp f g z)))
    (funext fun s => congrArg A.cut (ExtSimplex.map_comp f g s))

/-- Pullback keeps the order. -/
theorem monotone_pullback (f : Fin (m + 1) → Fin (l + 1)) :
    Monotone (pullback f : LongCut F E d q l → LongCut F E d q m) := fun _ _ h =>
  ⟨congrArg (GraphInf.map f ⁻¹' ·) h.1, fun _ => h.2.1 _,
    h.2.2.preimage (ExtSimplex.continuous_map f)⟩

end LongCut

variable (F E)

/-- The **simplicial partially ordered set of long manifolds with a cut**: at `[l]` the families
over the extended `l`-simplex, ordered by moving the cut up on the same manifolds; simplicial
operators act by pullback.

See more: gmtw-homotopy-type-cobordism p.16
Convention: the source has a sheaf of partially ordered sets on all manifolds; its values at the extended simplices, kept here, form its representing space. -/
def longCutPosets (d : ℕ) (q : ℕ∞) : SimplexCategoryᵒᵖ ⥤ PartOrd.{0} where
  obj L := PartOrd.of (LongCut F E d q L.unop.len)
  map f := PartOrd.ofHom ⟨LongCut.pullback f.unop.toOrderHom, LongCut.monotone_pullback _⟩
  map_id _ := PartOrd.ext fun A => A.pullback_id
  map_comp f g := PartOrd.ext fun A => A.pullback_comp g.unop.toOrderHom f.unop.toOrderHom

/-- The **space of long manifolds with chains of cuts** in `ℝ^q × ℝ`: the diagonal of the
bisimplicial set whose simplices of bidegree `(p, l)` are the families over the extended
`l`-simplex of long manifolds with a chain of `p + 1` cuts, the nerve of the partially ordered set
of families over that simplex. It is the classifying space of the simplicial partially ordered
set `longCutPosets`.

See more: gmtw-homotopy-type-cobordism p.16
See more: gmtw-homotopy-type-cobordism p.11
Convention: the realisation is formed in simplicial sets, as the diagonal. -/
def longCutSpace (d : ℕ) (q : ℕ∞) : SSet.{0} :=
  (realisation 1).obj ((Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙
    (longCutPosets F E d q ⋙ PartOrd.nerveFunctor).flip)

end Published.CobordismCategory
