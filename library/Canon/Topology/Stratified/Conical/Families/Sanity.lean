/-
Tests for families of singular manifolds under disjoint union.
-/
import Canon.Topology.Stratified.Conical.Families
import Canon.AlgebraicTopology.FactorizationHomology.Conical.Sanity
import Canon.Lemmas.Checks.SnglrUnderlying
import Canon.Lemmas.FurtherTheory.ConicalFamilies.Generated
import Canon.Lemmas.InfinityCat.CoherentFullCoCartesian
import Canon.Lemmas.Topology.Conical.DisjointUnionFamily
import Canon.Lemmas.Topology.Conical.FamilyLift
import Canon.Lemmas.Topology.Conical.FamilySegal
import Canon.Lemmas.Topology.Conical.FamilyVertices
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Assembly.EmbeddingSpace
import Canon.InfinityCat.SymmetricMonoidal

/-!
# Tests for families of singular manifolds

* The objects over `⟨n⟩` are the families of `n` singular manifolds.  There is one over `⟨0⟩`.
  What lies over `⟨1⟩` is the ∞-category of singular manifolds and embeddings, those that are not
  second countable included.
* The edges are the morphisms of families.  Over the fold two points go disjointly into two points
  and never into one; a member may be dropped; isotopic embeddings are homotopic.
* The edges over the fold into one manifold are the embeddings of the disjoint union of the members,
  and so are the simplices of morphisms, compatibly with the operators and with composition.
  An embedding of a connected manifold in a disjoint union is one in exactly one member.
* Each map of index sets has a coCartesian lift, by disjoint unions; the empty manifold is the unit
  and initial; the families over `⟨m⟩` are the `m`-tuples of those over `⟨1⟩`.  So the map to
  pointed finite sets is a symmetric monoidal ∞-category.
-/

noncomputable section

namespace SnglrFamSanity

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet Topology
open Topology.ConicalLevel InfinityCat Topology.SnglrFam

/-! ### Objects -/

/-- The finite family of singular manifolds that an object is. -/
def family (v : snglrTensorNerve _⦋0⦌) : SnglrFam :=
  EnrichedFunctor.obj v ⟨⟨0⟩⟩

/-- The objects are the finite families of singular manifolds. -/
theorem bijective_family : Function.Bijective family :=
  ⟨fun v w h => (eq_ofNerve_mk₀ v).trans ((congrArg famVertex h).trans (eq_ofNerve_mk₀ w).symm),
    fun X => ⟨famVertex X, rfl⟩⟩

/-- An object lies over the pointed set of its members. -/
theorem proj_eq_pt_iff (v : snglrTensorNerve _⦋0⦌) (n : ℕ) :
    snglrTensorNerve.proj.app _ v = NFin.pt n ↔ (family v).card = n :=
  ⟨fun h => congrArg (fun s : ComposableArrows FinPtd.{1} 0 => (s.obj 0).card) h,
    fun h => ComposableArrows.ext₀ (congrArg FinPtd.of h)⟩

/-- Over the pointed set of no elements lies one object, the empty family. -/
theorem existsUnique_over_zero :
    ∃! v : snglrTensorNerve _⦋0⦌, snglrTensorNerve.proj.app _ v = NFin.pt 0 := by
  obtain ⟨v, hv⟩ := bijective_family.2 ⟨0, fun i => Fin.elim0 i⟩
  refine ⟨v, (proj_eq_pt_iff v 0).2 (congrArg _ hv), fun w hw => bijective_family.1 ?_⟩
  have h := (proj_eq_pt_iff w 0).1 hw
  rw [hv]
  generalize family w = X at h
  obtain ⟨n, f⟩ := X
  obtain rfl : n = 0 := h
  exact congrArg (Sigma.mk 0) (funext fun i => Fin.elim0 i)

/-- Every singular manifold is the one member of exactly one object over the pointed set of one
element. -/
theorem existsUnique_over_one (M : SnglrInfty) :
    ∃! v : snglrTensorNerve _⦋0⦌, snglrTensorNerve.proj.app _ v = NFin.pt 1 ∧
      ∀ i, (family v).mem i = M := by
  obtain ⟨v, hv⟩ := bijective_family.2 (SnglrFam.single M)
  refine ⟨v, ⟨(proj_eq_pt_iff v 1).2 (congrArg _ hv), hv ▸ fun _ => rfl⟩, fun w ⟨hw, hM⟩ =>
    bijective_family.1 ?_⟩
  have h := (proj_eq_pt_iff w 1).1 hw
  rw [hv]
  generalize family w = X at h hM
  obtain ⟨n, f⟩ := X
  obtain rfl : n = 1 := h
  exact congrArg (Sigma.mk 1) (funext hM)

/-- The underlying ∞-category, which lies over `⟨1⟩`, is that of singular manifolds and embeddings,
by taking the one member. -/
theorem exists_underlying :
    ∃ m : (fibre snglrTensorNerve.proj (NFin.pt 1) : SSet.{1}) ≅ snglrNerve,
      ∀ v i, (m.hom.app (op ⦋0⦌) v).obj ⟨⟨0⟩⟩ = (family v.1).mem i :=
  have := Checks.SnglrUnderlying.isIso_theMember
  ⟨asIso Checks.SnglrUnderlying.theMember, fun v i => congrArg (family v.1).mem <| by
    have h : (family v.1).card = 1 := (isOverPt_of_mem v.2).1 _
    exact (finCongr h).injective (Subsingleton.elim _ _)⟩

/-- Members need not be second countable: an uncountable discrete singular manifold is one. -/
theorem exists_mem_not_secondCountable :
    ∃ (X : SnglrFam) (i : Fin X.card), ¬ SecondCountableTopology (X.mem i).space.carrier := by
  obtain ⟨M, hM⟩ := FurtherTheory.exists_singularManifold_not_secondCountable
  exact ⟨SnglrFam.single M, (0 : Fin 1), hM⟩

/-! ### Morphisms -/

/-- The vertex of a family is that family. -/
theorem family_famVertex (X : SnglrFam) : family (famVertex X) = X :=
  rfl

/-- The edge of a morphism of families. -/
def famEdge {X Y : SnglrFam} (f : X ⟶ Y) : snglrTensorNerve _⦋1⦌ :=
  (CoherentNerve.ofNerve SnglrFam).app (op ⦋1⦌) (ComposableArrows.mk₁ f)

/-- The edge of a morphism leads from its source to its target. -/
theorem δ_famEdge {X Y : SnglrFam} (f : X ⟶ Y) :
    snglrTensorNerve.δ 1 (famEdge f) = famVertex X ∧
      snglrTensorNerve.δ 0 (famEdge f) = famVertex Y :=
  ⟨(SSet.δ_naturality_apply (CoherentNerve.ofNerve SnglrFam) (n := 0) 1 _).symm.trans
      (congrArg _ (ComposableArrows.ext₀ rfl)),
    (SSet.δ_naturality_apply (CoherentNerve.ofNerve SnglrFam) (n := 0) 0 _).symm.trans
      (congrArg _ (ComposableArrows.ext₀ rfl))⟩

/-- An edge of families over a map of index sets is a morphism over it. -/
theorem exists_hom_of_edge {X Y : SnglrFam} {e : snglrTensorNerve _⦋1⦌}
    (h₁ : snglrTensorNerve.δ 1 e = famVertex X) (h₀ : snglrTensorNerve.δ 0 e = famVertex Y) :
    ∃ f : X ⟶ Y, e = famEdge f := by
  obtain ⟨X', Y', f, rfl⟩ : ∃ (X' Y' : SnglrFam) (f : X' ⟶ Y'), e = famEdge f :=
    ⟨_, _, _, CoherentNerve.eq_ofOrderFunctor_mk₁ e⟩
  obtain rfl := famVertex_injective ((δ_famEdge f).1.symm.trans h₁)
  obtain rfl := famVertex_injective ((δ_famEdge f).2.symm.trans h₀)
  exact ⟨f, rfl⟩

/-- The edge of a morphism lies over its map of index sets. -/
theorem proj_famEdge {X Y : SnglrFam} (f : X ⟶ Y) :
    snglrTensorNerve.proj.app _ (famEdge f) =
      ComposableArrows.mk₁ (show FinPtd.of.{1} X.card ⟶ FinPtd.of Y.card from f.index) :=
  CoherentNerve.toNerveApp_ofNerve_mk₁ _ f

/-- The edges from one family to another over a map of pointed index sets. -/
def edges (X Y : SnglrFam) (α : NFin.{1} _⦋1⦌) : Set (snglrTensorNerve _⦋1⦌) :=
  {e | snglrTensorNerve.δ 1 e = famVertex X ∧ snglrTensorNerve.δ 0 e = famVertex Y ∧
    snglrTensorNerve.proj.app _ e = α}

/-- Different morphisms of families are different edges. -/
theorem famEdge_injective {X Y : SnglrFam} : Function.Injective (famEdge (X := X) (Y := Y)) :=
  fun f g h => by
    obtain ⟨_, _, e⟩ := (InfinityCat.mk₁_eq_mk₁_iff _ _).1
      (CoherentNerve.ofNerve_app_injective SnglrFam _ h)
    simpa using e

/-- The edges over a map of pointed index sets are the morphisms with this map. -/
theorem mem_edges_iff {X Y : SnglrFam} (α : FinPtd.of.{1} X.card ⟶ FinPtd.of Y.card)
    {e : snglrTensorNerve _⦋1⦌} :
    e ∈ edges X Y (ComposableArrows.mk₁ α) ↔ ∃ f : X ⟶ Y, f.index = α ∧ famEdge f = e := by
  refine ⟨fun ⟨h₁, h₀, h⟩ => ?_, ?_⟩
  · obtain ⟨f, rfl⟩ := exists_hom_of_edge h₁ h₀
    obtain ⟨_, _, h'⟩ := (InfinityCat.mk₁_eq_mk₁_iff _ _).1 ((proj_famEdge f).symm.trans h)
    exact ⟨f, by simpa using h', rfl⟩
  · rintro ⟨f, rfl, rfl⟩
    exact ⟨(δ_famEdge f).1, (δ_famEdge f).2, proj_famEdge f⟩

/-- The point. -/
def pt : SnglrInfty :=
  Conical.euclidean 0

/-- Two points. -/
def two : SnglrInfty :=
  Conical.finiteSet Bool

/-- The two embeddings of the point in two points. -/
def pointEmb (k : Bool) : pt ⟶ two :=
  let φ : BasicChart ConicallySmoothStructure (Conical.finiteSet Bool).toStratifiedSpace :=
    BasicChart.mapStr (fun _ => toStructure 1) (Conical.pointChart k)
  haveI : IsEmpty φ.link.carrier := inferInstanceAs (IsEmpty PEmpty)
  ⟨fun _ => k,
    isOpenEmbeddingFamily_chart (Y := Conical.finiteSet Bool) (φ := φ)
      (Set.mem_image_of_mem (BasicChart.mapStr fun _ => toStructure 1)
        ((Conical.exists_finiteSet Bool).choose_spec ⟨k, rfl⟩))
      (Fin 0 → ℝ)⟩

/-- Two points, as a family of two. -/
def pair : SnglrFam :=
  ⟨2, fun _ => pt⟩

/-- The two points embedded disjointly in the space of two points. -/
def pairToTwo : pair ⟶ SnglrFam.single two :=
  ⟨⟨fun _ => some (0 : Fin 1), fun i j _ => pointEmb (decide (i.1 = 1))⟩,
    fun i i' _ _ _ hne _ => by
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨_, rfl⟩ ⟨_, h⟩
      exact hne (show (i : Fin 2) = i' from
        (by decide : ∀ a b : Fin 2, decide (b.1 = 1) = decide (a.1 = 1) → a = b) i i' h)⟩

/-- No morphism sends both of two points to one point, their images being disjoint. -/
theorem index_pair_ne (f : pair ⟶ SnglrFam.single pt) (h : ∀ i, f.index i = some (0 : Fin 1)) :
    False := by
  have hd := f.disjoint (0 : Fin 2) (1 : Fin 2) (0 : Fin 1) (h _) (h _)
    (show (0 : Fin 2) ≠ 1 by decide) (0 : Fin 0 → ℝ)
  refine Set.disjoint_left.1 hd ⟨(0 : EuclideanSpace ℝ (Fin 0)), rfl⟩
    ⟨(0 : EuclideanSpace ℝ (Fin 0)), ?_⟩
  exact Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _

/-- The map of index sets that folds two points to one. -/
def foldPair : NFin.{1} _⦋1⦌ :=
  ComposableArrows.mk₁ (FinPtd.fold.{1} 2)

/-- Two points go to the space of two points over the fold and to no point over it: morphisms
over the fold are disjointly embedded. -/
theorem edges_over_fold :
    (edges pair (SnglrFam.single two) foldPair).Nonempty ∧
      ¬ (edges pair (SnglrFam.single pt) foldPair).Nonempty := by
  refine ⟨⟨_, (mem_edges_iff _).2 ⟨pairToTwo, rfl, rfl⟩⟩, ?_⟩
  rintro ⟨e, he⟩
  obtain ⟨f, hf, -⟩ := (mem_edges_iff (X := pair) (Y := SnglrFam.single pt) (FinPtd.fold 2)).1 he
  exact index_pair_ne f (congrFun hf)

/-- The morphism that forgets the second of two points. -/
def pairToPt : pair ⟶ SnglrFam.single pt :=
  ⟨⟨fun i => if i.1 = 0 then some (0 : Fin 1) else none, fun _ _ _ => 𝟙 pt⟩,
    fun i i' _ h h' hne _ => by
      exact absurd ((by decide : ∀ (a b : Fin 2) (c : Fin 1),
        (if a.1 = 0 then some (0 : Fin 1) else none) = some c →
        (if b.1 = 0 then some (0 : Fin 1) else none) = some c → a = b) i i' _ h h') hne⟩

/-- The morphism that keeps the first of two points lies over the map that keeps the first of two
and sends the second to the base point. -/
theorem proj_pairToPt :
    snglrTensorNerve.proj.app _ (famEdge pairToPt) = (NFin.rho 2 0).edge := by
  refine (proj_famEdge pairToPt).trans ?_
  exact congrArg ComposableArrows.mk₁ (funext fun i => (by decide : ∀ a : Fin 2,
    (if a.1 = 0 then some (0 : Fin 1) else none) = if a = 0 then some (0 : Fin 1) else none) i)

/-- A member may also be dropped. -/
theorem edge_over_rho :
    (edges pair (SnglrFam.single pt) (NFin.rho 2 0).edge).Nonempty :=
  ⟨famEdge pairToPt, (δ_famEdge _).1, (δ_famEdge _).2, proj_pairToPt⟩

/-- The empty family. -/
def noFam : SnglrFam :=
  ⟨0, Fin.elim0⟩

/-- From the empty family exactly one edge leads to a family of one. -/
theorem edge_from_empty (M : SnglrInfty) :
    ∃! e, snglrTensorNerve.δ 1 e = famVertex noFam ∧
      snglrTensorNerve.δ 0 e = famVertex (SnglrFam.single M) := by
  let f : noFam ⟶ SnglrFam.single M :=
    ⟨⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩, fun i => Fin.elim0 i⟩
  refine ⟨famEdge f, δ_famEdge f, fun e he => ?_⟩
  obtain ⟨g, rfl⟩ := exists_hom_of_edge he.1 he.2
  exact congrArg famEdge
    (SnglrFam.HomSimplex.ext' (funext fun i => Fin.elim0 i) fun i => Fin.elim0 i)

/-- The line. -/
def line : SnglrFam :=
  SnglrFam.single (Conical.euclidean 1)

/-- An edge of embeddings of the line as an edge of morphisms of the family of the line. -/
def lineEdge (e : (embeddingSpace (Conical.euclidean 1) (Conical.euclidean 1)) _⦋1⦌) :
    (SnglrFam.homSpace line line) _⦋1⦌ :=
  ⟨⟨some, fun _ _ _ => e⟩, fun i i' _ _ _ hne _ =>
    absurd (Subsingleton.elim (α := Fin 1) i i') hne⟩

/-- No edge from the line to the point lies over the map of index sets that keeps the member: the
line has a conically smooth map to the point but no embedding in it. -/
theorem no_edge_line_pt :
    ¬ (edges line (SnglrFam.single pt) (NFin.rho 1 0).edge).Nonempty := by
  rintro ⟨e, he⟩
  obtain ⟨f, hf, -⟩ := (mem_edges_iff (X := line) (Y := SnglrFam.single pt) (FinPtd.rho 1 0)).1 he
  have hi : f.index (0 : Fin 1) = some (0 : Fin 1) := congrFun hf (0 : Fin 1)
  have hinj := (f.map (0 : Fin 1) (0 : Fin 1) hi).2.1.injective
    (a₁ := ((0 : Fin 0 → ℝ), (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))))
    (a₂ := ((0 : Fin 0 → ℝ), (0 : EuclideanSpace ℝ (Fin 1))))
    (Prod.ext rfl (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _))
  simpa using congrArg (fun q : (Fin 0 → ℝ) × EuclideanSpace ℝ (Fin 1) => q.2 0) hinj

/-- Two different translations of the line are joined by a 2-simplex. -/
theorem exists_isotopy : ∃ (f g : line ⟶ line), f ≠ g ∧
    ∃ S : snglrTensorNerve _⦋2⦌,
      snglrTensorNerve.δ 0 S = famEdge (𝟙 line) ∧ snglrTensorNerve.δ 1 S = famEdge f ∧
        snglrTensorNerve.δ 2 S = famEdge g := by
  obtain ⟨e, he⟩ := BManifoldSanity.exists_translations
  let E : (SimplicialCategory.sHom line line) _⦋1⦌ := lineEdge e
  let f : line ⟶ line := (SimplicialCategory.homEquiv' line line).symm
    ((SimplicialCategory.sHom line line).δ 1 E)
  let g : line ⟶ line := (SimplicialCategory.homEquiv' line line).symm
    ((SimplicialCategory.sHom line line).δ 0 E)
  refine ⟨f, g, fun hfg => ?_, (CoherentNerve.exists_two_simplex_iff f g).2
    ⟨E, (Equiv.apply_symm_apply _ _).symm, (Equiv.apply_symm_apply _ _).symm⟩⟩
  have hfg' := (SimplicialCategory.homEquiv' line line).symm.injective hfg
  have h' : ∀ (a b : (SnglrFam.homSpace line line) _⦋0⦌), a = b → ∀ ha hb,
      (a.map (0 : Fin 1) (0 : Fin 1) ha).1 ((fun _ => 0), (0 : EuclideanSpace ℝ (Fin 1))) =
        (b.map (0 : Fin 1) (0 : Fin 1) hb).1 ((fun _ => 0), (0 : EuclideanSpace ℝ (Fin 1))) := by
    rintro a _ rfl ha hb
    rfl
  have h2 := h' _ _ hfg' rfl rfl
  change e.1 (_, _) = e.1 (_, _) at h2
  have h3 := (he _ (0 : EuclideanSpace ℝ (Fin 1))).symm.trans (h2.trans (he _ _))
  simpa [simplexMap, barycentric, SimplexCategory.δ, Fin.succAbove] using
    congrArg (fun p : EuclideanSpace ℝ (Fin 1) => p 0) h3

/-- There is a 2-simplex with a degenerate last edge and different other edges: the families
form no ordinary category. -/
theorem exists_nondiscrete : ∃ S : snglrTensorNerve _⦋2⦌,
    (∃ v : snglrTensorNerve _⦋0⦌, snglrTensorNerve.δ 0 S = snglrTensorNerve.σ 0 v) ∧
      snglrTensorNerve.δ 1 S ≠ snglrTensorNerve.δ 2 S := by
  obtain ⟨f, g, hfg, S, h₀, h₁, h₂⟩ := exists_isotopy
  refine ⟨S, ⟨famVertex line, h₀.trans ?_⟩, fun h => hfg ?_⟩
  · refine Eq.trans ?_ (SSet.σ_naturality_apply (CoherentNerve.ofNerve SnglrFam) (n := 0) 0 _)
    exact congrArg _ (nerve.σ₀_mk₀_eq _).symm
  · have h' := CoherentNerve.ofNerve_app_injective SnglrFam _ (h₁.symm.trans (h.trans h₂))
    obtain ⟨_, _, e⟩ := (InfinityCat.mk₁_eq_mk₁_iff _ _).1 h'
    simpa using e

/-! ### Disjoint union -/

/-- The disjoint union of the members of a family. -/
def unionSpace (X : SnglrFam) : ConicallySmoothStratifiedSpace :=
  ConicallySmoothStratifiedSpace.disjointUnion fun i => (X.mem i).space

/-- The simplices of morphisms from a family to one manifold over the fold. -/
abbrev OverFold (X : SnglrFam) (M : SnglrInfty) (n : SimplexCategoryᵒᵖ) : Type :=
  {f : SnglrFam.HomSimplex X (SnglrFam.single M) n // f.index = fun _ => some (0 : Fin 1)}

variable {X : SnglrFam} {M N : SnglrInfty} {n : SimplexCategoryᵒᵖ}

/-- The members' embeddings as one embedding of the disjoint union. -/
def toUnion (f : OverFold X M n) : (embeddingSpace (unionSpace X) M.space).obj n :=
  ⟨ConicallySmoothStratifiedSpace.copair (fun i => (X.mem i).space)
      (fun i => (f.1.map i (0 : Fin 1) (congrFun f.2 i)).1),
    ConicallySmoothStratifiedSpace.isOpenEmbeddingFamily_copair
      (fun i => (f.1.map i (0 : Fin 1) (congrFun f.2 i)).2)
      fun i i' hne t =>
        f.1.disjoint i i' (0 : Fin 1) (congrFun f.2 i) (congrFun f.2 i') hne t⟩

/-- An embedding of the disjoint union as embeddings of the members. -/
def ofUnion (e : (embeddingSpace (unionSpace X) M.space).obj n) : OverFold X M n :=
  ⟨⟨⟨fun _ => some (0 : Fin 1), fun i j _ =>
      ⟨fun z => e.1 (z.1, ConicallySmoothStratifiedSpace.pointMk
          (fun k => (X.mem k).space) i z.2),
        (e.2.comp (ConicallySmoothStratifiedSpace.isOpenEmbeddingFamily_pointMk
          (fun k => (X.mem k).space) i) :)⟩⟩,
    fun i i' _ _ _ hne t => Set.disjoint_left.2 fun _ ⟨x, hx⟩ ⟨y, hy⟩ => by
      have h := congrArg Prod.snd (e.2.1.injective
        (a₁ := (t, ConicallySmoothStratifiedSpace.pointMk (fun k => (X.mem k).space) i x))
        (a₂ := (t, ConicallySmoothStratifiedSpace.pointMk (fun k => (X.mem k).space) i' y))
        (Prod.ext rfl (hx.trans hy.symm)))
      exact hne (congrArg Sigma.fst h)⟩,
    rfl⟩

/-- A simplex of morphisms over the fold is the same as a simplex of embeddings of the disjoint
union of the members: an open embedding family out of one manifold. -/
def unionEquiv : OverFold X M n ≃ (embeddingSpace (unionSpace X) M.space).obj n where
  toFun := toUnion
  invFun := ofUnion
  left_inv f := Subtype.ext (SnglrFam.HomSimplex.ext' f.2.symm fun i j _ _ => by
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rfl)
  right_inv e := Subtype.ext rfl

/-- The identification commutes with the simplicial operators. -/
theorem unionEquiv_map {m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (f : OverFold X M n) :
    unionEquiv (⟨(SnglrFam.homSpace X (SnglrFam.single M)).map θ f.1, f.2⟩ : OverFold X M m) =
      (embeddingSpace (unionSpace X) M.space).map θ (unionEquiv f) :=
  Subtype.ext rfl

/-- A simplex of embeddings in one member, as one in the disjoint union. -/
def inUnion {U : SnglrInfty} (e : Σ i, (embeddingSpace U.space (X.mem i).space).obj n) :
    (embeddingSpace U.space (unionSpace X)).obj n :=
  ⟨fun z => ConicallySmoothStratifiedSpace.pointMk (fun i => (X.mem i).space) e.1 (e.2.1 z),
    ((ConicallySmoothStratifiedSpace.isOpenEmbeddingFamily_pointMk
      (fun i => (X.mem i).space) e.1).comp e.2.2 :)⟩

/-- Every embedding of a connected manifold in a disjoint union is one in exactly one member, and so
is every simplex of embeddings. -/
theorem bijective_inUnion {U : SnglrInfty} [ConnectedSpace U.space.carrier] :
    Function.Bijective (inUnion (X := X) (n := n) (U := U)) := by
  have u : (Fin n.unop.len → ℝ) × U.space.carrier := (0, Classical.arbitrary _)
  refine ⟨fun e e' h => ?_, fun e => ?_⟩
  · obtain ⟨i, f⟩ := e
    obtain ⟨i', f'⟩ := e'
    have hz := fun z => congrFun (congrArg Subtype.val h) z
    obtain rfl : i = i' := congrArg Sigma.fst (hz u)
    exact congrArg (Sigma.mk i) (Subtype.ext (funext fun z =>
      eq_of_heq (Sigma.mk.inj (hz z)).2))
  · have hc : Continuous fun z => (e.1 z).1 :=
      (continuous_sigma fun _ => continuous_const).comp (continuous_snd.comp e.2.1.continuous)
    have hy : ∀ z, ∃ y, e.1 z = ConicallySmoothStratifiedSpace.pointMk
        (fun i => (X.mem i).space) (e.1 u).1 y := fun z => by
      have h : (e.1 z).1 = (e.1 u).1 := PreconnectedSpace.constant inferInstance hc
      generalize e.1 z = p at h ⊢
      obtain ⟨i, y⟩ := p
      obtain rfl : i = _ := h
      exact ⟨y, rfl⟩
    choose f hf using hy
    exact ⟨⟨(e.1 u).1, f, (ConicallySmoothStratifiedSpace.isOpenEmbeddingFamily_pointMk
      (fun i => (X.mem i).space) _).of_comp e.2 fun z => (hf z).symm⟩,
      Subtype.ext (funext fun z => (hf z).symm)⟩

/-- An embedding of manifolds as a morphism of families of one. -/
def oneHom (g : (embeddingSpace M.space N.space).obj n) :
    SnglrFam.HomSimplex (SnglrFam.single M) (SnglrFam.single N) n :=
  ⟨⟨some, fun _ _ _ => g⟩, fun i i' _ _ _ hne _ =>
    absurd (Subsingleton.elim (α := Fin 1) i i') hne⟩

/-- The identification takes composition of families to composition of embeddings. -/
theorem unionEquiv_comp (f : OverFold X M n) (g : (embeddingSpace M.space N.space).obj n) :
    ∃ h : (SnglrFam.compSimplex f.1 (oneHom g)).index = fun _ => some (0 : Fin 1),
      unionEquiv (⟨_, h⟩ : OverFold X N n) =
        (embeddingSpace.comp (unionSpace X) M.space N.space).app n (unionEquiv f, g) := by
  refine ⟨funext fun i => congrArg (fun o : Option (Fin 1) => o.bind some) (congrFun f.2 i),
    Subtype.ext (funext fun z => ?_)⟩
  obtain ⟨t, i, x⟩ := z
  have key := SnglrFam.compMap_eq f.1 (oneHom g) (i := i) (j := (0 : Fin 1)) (l := (0 : Fin 1))
    (congrArg (fun o : Option (Fin 1) => o.bind some) (congrFun f.2 i))
    (congrFun f.2 i) (show (oneHom g).index (0 : Fin 1) = some (0 : Fin 1) from rfl)
  exact congrFun (congrArg Subtype.val key) (t, x)

/-- The edge of an embedding of the disjoint union of the members in a manifold. -/
def unionEdge (g : (embeddingSpace (unionSpace X) M.space) _⦋0⦌) : snglrTensorNerve _⦋1⦌ :=
  famEdge (show X ⟶ SnglrFam.single M from (ofUnion (M := M) g).1)

/-- The edges over the fold from a family to one manifold are the embeddings of the disjoint union
of the members. -/
theorem bijOn_unionEdge :
    Set.BijOn (unionEdge (X := X) (M := M)) Set.univ
      (edges X (SnglrFam.single M) (NFin.fold X.card).edge) := by
  refine ⟨fun g _ => (mem_edges_iff (Y := SnglrFam.single M) (FinPtd.fold X.card)).2 ⟨_, rfl, rfl⟩,
    fun g _ g' _ hg => ?_, fun e he => ?_⟩
  · exact (unionEquiv (X := X) (M := M)).symm.injective (Subtype.ext (famEdge_injective hg))
  · obtain ⟨f, hf, rfl⟩ := (mem_edges_iff (Y := SnglrFam.single M) (FinPtd.fold X.card)).1 he
    exact ⟨unionEquiv (X := X) (M := M) ⟨f, hf⟩, trivial,
      congrArg famEdge (congrArg Subtype.val (unionEquiv.symm_apply_apply
        (⟨f, hf⟩ : OverFold X M (op ⦋0⦌))))⟩

/-- Two such edges are homotopic if and only if the embeddings are isotopic. -/
theorem exists_homotopy_iff (f g : (embeddingSpace (unionSpace X) M.space) _⦋0⦌) :
    (∃ S : snglrTensorNerve _⦋2⦌, snglrTensorNerve.δ 0 S = famEdge (𝟙 (SnglrFam.single M)) ∧
      snglrTensorNerve.δ 1 S = unionEdge f ∧ snglrTensorNerve.δ 2 S = unionEdge g) ↔
    ∃ e : (embeddingSpace (unionSpace X) M.space) _⦋1⦌,
      (embeddingSpace (unionSpace X) M.space).δ 1 e = f ∧
        (embeddingSpace (unionSpace X) M.space).δ 0 e = g := by
  have key (f : X ⟶ SnglrFam.single M) :
      SimplicialCategory.homEquiv' X (SnglrFam.single M) f = f :=
    (SSet.unitHomEquiv _).apply_symm_apply f
  refine (CoherentNerve.exists_two_simplex_iff _ _).trans ?_
  rw [key, key]
  constructor
  · rintro ⟨E, h₁, h₀⟩
    have hE : SnglrFam.HomSimplex.index E = fun _ => some (0 : Fin 1) :=
      congrArg (fun F : SnglrFam.HomSimplex X (SnglrFam.single M) (op ⦋0⦌) => F.index) h₁
    have hδ (i : Fin 2) (f : (embeddingSpace (unionSpace X) M.space) _⦋0⦌)
        (hf : (SimplicialCategory.sHom X (SnglrFam.single M)).δ i E =
          (ofUnion (M := M) f).1) :
        (embeddingSpace (unionSpace X) M.space).δ i
          (unionEquiv (⟨E, hE⟩ : OverFold X M (op ⦋1⦌))) = f :=
      (unionEquiv_map (SimplexCategory.δ i).op (⟨E, hE⟩ : OverFold X M (op ⦋1⦌))).symm.trans
        ((congrArg unionEquiv (Subtype.ext hf)).trans
          ((unionEquiv (M := M)).right_inv f))
    exact ⟨_, hδ 1 f h₁, hδ 0 g h₀⟩
  · rintro ⟨e, rfl, rfl⟩
    exact ⟨(unionEquiv.symm e : OverFold X M (op ⦋1⦌)).1, rfl, rfl⟩

/-- Disjointly embedded families are families of embeddings of the disjoint union. -/
theorem hasCopairs : HasCopairs := fun _ _ _ _ hf hd =>
  ConicallySmoothStratifiedSpace.isOpenEmbeddingFamily_copair hf hd

/-- The edge of a strictly coCartesian morphism is coCartesian. -/
theorem isCoCartesianEdge_famEdge {X Y : SnglrFam} {f : X ⟶ Y}
    (hf : CoherentNerve.IsStrictlyCoCartesian indexFunctor f) :
    IsCoCartesianEdge snglrTensorNerve.proj (famEdge f) :=
  CoherentNerve.isCoCartesianEdge_ofNerve_app_mk₁ indexFunctor isConstantOnEdges_indexFunctor _
    (fun _ _ => rfl) f hf

/-- The disjoint unions of the members of a family that are sent to each index. -/
def unions (X : SnglrFam) {l : ℕ} (α : FinPtd.of.{1} X.card ⟶ FinPtd.of l) : SnglrFam :=
  ⟨l, fun j => ConicallySmoothStratifiedSpace.disjointUnion
    fun i : {i : Fin X.card // α i = some j} => (X.mem i.1).space⟩

/-- Every map of pointed index sets out of those of a family is covered by a coCartesian edge to
the disjoint unions of the members that are sent to each index. -/
theorem exists_coCartesian_lift (X : SnglrFam) {l : ℕ}
    (α : FinPtd.of.{1} X.card ⟶ FinPtd.of l) :
    ∃ e ∈ edges X (unions X α) (ComposableArrows.mk₁ α),
      IsCoCartesianEdge snglrTensorNerve.proj e :=
  ⟨_, (mem_edges_iff (Y := unions X α) α).2 ⟨pushHom X α, rfl, rfl⟩,
    isCoCartesianEdge_famEdge (isStrictlyCoCartesian_pushHom X α hasCopairs)⟩

/-- The disjoint union of no manifolds, which is the unit of disjoint union, is initial. -/
theorem edge_from_unit (M : SnglrInfty) :
    ∃! e, e ∈ edges (unions noFam (FinPtd.fold 0)) (SnglrFam.single M) (NFin.rho 1 0).edge := by
  have hno (a b : SnglrFam.HomSimplex noFam (SnglrFam.single M) (op ⦋0⦌)) : a = b :=
    SnglrFam.HomSimplex.ext' (funext fun i => Fin.elim0 i) fun i => Fin.elim0 i
  obtain ⟨y, ⟨hy, -⟩, hu⟩ := isStrictlyCoCartesian_pushHom noFam (FinPtd.fold.{1} 0) hasCopairs
    (SnglrFam.single M) (FinPtd.rho 1 0) (op ⦋0⦌)
    (⟨⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩, fun i => Fin.elim0 i⟩ :
      SnglrFam.HomSimplex noFam (SnglrFam.single M) (op ⦋0⦌))
    fun _ => funext fun i => Fin.elim0 i
  have key {e} := mem_edges_iff (X := unions noFam (FinPtd.fold 0)) (Y := SnglrFam.single M)
    (FinPtd.rho 1 0) (e := e)
  refine ⟨famEdge y, key.2 ⟨y, (over_iff _ _).1 hy, rfl⟩, fun e he => ?_⟩
  obtain ⟨f, hf, rfl⟩ := key.1 he
  exact congrArg famEdge (hu f ⟨(over_iff _ _).2 hf, hno _ _⟩)

/-- The edge from a family to one of its members lies over `ρ^i` and is coCartesian. -/
theorem member_coCartesian (X : SnglrFam) (i : Fin X.card) :
    ∃ e ∈ edges X (SnglrFam.single (X.mem i)) (NFin.rho X.card i).edge,
      IsCoCartesianEdge snglrTensorNerve.proj e :=
  ⟨_, ⟨(δ_famEdge _).1, (δ_famEdge _).2, proj_app_memberHom X rfl i⟩,
    isCoCartesianEdge_famEdge (isStrictlyCoCartesian_memberHom X i)⟩

/-- The Segal condition holds on the nose: over `⟨m⟩` lie the `m`-tuples of what lies over
`⟨1⟩`. -/
theorem isIso_members (m : ℕ) : IsIso (Limits.Pi.lift (memberFunctor m)) := by
  refine isIso_pi_lift_of_bijective _ _ (fun d x y h => ?_) fun d z => ?_
  · refine Subtype.ext (eq_of_memberSimplex_eq (isOverPt_of_mem x.2) (isOverPt_of_mem y.2)
      fun i => ?_)
    exact congrArg Subtype.val (h i)
  · obtain ⟨σ, hσ, hτ⟩ := exists_memberSimplex_eq (fun i => (z i).1)
      (fun i => isOverPt_of_mem (z i).2)
    exact ⟨⟨σ, mem_of_isOverPt hσ⟩, fun i => Subtype.ext (hτ i)⟩

/-- Disjoint union is symmetric monoidal: the map to pointed finite sets presents a symmetric
monoidal ∞-category. -/
theorem isSymmetricMonoidal_snglrTensorNerve : IsSymmetricMonoidal snglrTensorNerve.proj :=
  isSymmetricMonoidal_proj hasCopairs

end SnglrFamSanity

end
