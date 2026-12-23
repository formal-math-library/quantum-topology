/-
Tests of the operad of little discs and of the isometries that act on it.
-/
import Canon.AlgebraicTopology.Operad.LittleDisks.Composition
import Canon.AlgebraicTopology.Quasicategory.Algebra.Associative
import Canon.InfinityCat.InfinityOperad
import Canon.Lemmas.Checks.FactorizationHomology.CubesAndDisks
import Canon.Lemmas.FurtherTheory.CubeNerve.LittleIntervals
import Canon.Lemmas.FoundationalLemmas.CoherentProduct.RelativeProduct
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.CoherentNerveClasses
import Canon.Lemmas.InfinityCat.CoherentPathLift
import Canon.Lemmas.InfinityCat.EdgeSubcomplexHomotopy
import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.InfinityCat.NerveInnerFibration
import Canon.Lemmas.InfinityCat.UnitalLifts.Basic
import Canon.Lemmas.Published5.LittleDiscs.InertEdges
import Canon.Published5.LittleDiscs

/-!
# Tests of the operad of little discs and of the isometries that act on it

* The spaces of configurations of the little disks operad are subspaces of the spaces of morphisms
  to one disc, and the composition is that of the little disks operad.
* Little discs over the pointed finite sets are an ∞-operad.  Its edges over inert maps are inert,
  and its operations on one disc are invertible.  In dimension zero no operation takes two discs.
* An isometry moves a configuration as the functoriality of the little disks operad says, and a
  little disc to its conjugate.  On the ∞-operad it fixes the vertices and moves the edges.
* The linear isometries act as a group, and different ones act differently.  Isometries that a path
  joins act by equivalent maps.
* In dimension one the ∞-operad is equivalent to the associative one, and the reflection acts as the
  involution that reverses all orders.  It moves an operation on two discs out of its component.
* The ∞-operad of little discs is the operadic nerve of the unit ball, and it is equivalent to the
  ∞-operad of little cubes.  In dimension one these two are isomorphic.
-/

noncomputable section

namespace Published5.LittleDiscsSanity

universe v u

open CategoryTheory SSet Simplicial Opposite Operad InfinityCat Topology LittleDiscs
open SimplicialCategory MonoidalCategory CartesianMonoidalCategory MorphismProperty
open Links5.LittleDiscs (along exists_eq_along index_slotAlong isCoCartesianEdge_of_isInert
  joined_along slotAlong_of_some familyOf familyOf_constSimplex familyOf_ext familyOf_sComp
  index_familyOf)

variable {n : ℕ}

/-! ### Configurations of little discs as morphisms -/

/-- The object `⟨p⟩` of `p` discs. -/
abbrev discs (n p : ℕ) : LittleDiscs n := p

/-- A configuration of `p` little discs as a morphism from `p` discs to one disc. -/
def ofConfig {p : ℕ} (c : LittleDiskConfig (EuclideanSpace ℝ (Fin n)) p) :
    discs n p ⟶ discs n 1 :=
  ⟨fun i => Sum.inr ⟨(0 : Fin 1), c.1 i⟩, fun i i' j d d' hne h h' => by
    obtain rfl := eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2
    obtain rfl := eq_of_heq (Sigma.mk.inj (Sum.inr.inj h')).2
    exact c.2 hne⟩

/-- The spaces of configurations of the little disks operad are subspaces of the spaces of
morphisms to one disc. -/
theorem isEmbedding_ofConfig {p : ℕ} : IsEmbedding (ofConfig (n := n) (p := p)) := by
  have h : ∀ _ : Fin p, IsEmbedding fun d : Disc n =>
      (Sum.inr ⟨(0 : Fin 1), d⟩ : Slot (discs n 1)) :=
    fun _ => IsEmbedding.inr.comp IsEmbedding.sigmaMk
  exact (IsEmbedding.subtypeVal.of_comp_iff).1 ((IsEmbedding.piMap h).comp IsEmbedding.subtypeVal)

/-- They consist of the morphisms that send no disc to the base point. -/
theorem mem_range_ofConfig_iff {p : ℕ} (f : discs n p ⟶ discs n 1) :
    f ∈ Set.range ofConfig ↔ ∀ i, (indexFunctor n).map f i ≠ none := by
  constructor
  · rintro ⟨c, rfl⟩ i
    exact Option.some_ne_none _
  · intro h
    have h' : ∀ i : Fin p, ∃ d : Disc n, f.1 i = Sum.inr ⟨(0 : Fin 1), d⟩ := fun i => by
      rcases hi : f.1 i with u | ⟨k, d⟩
      · exact (h i (congrArg Slot.index hi)).elim
      · obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        exact ⟨d, rfl⟩
    choose d hd using h'
    exact ⟨⟨d, fun i i' hne => f.2 i i' (0 : Fin 1) _ _ hne (hd i) (hd i')⟩,
      Subtype.ext (funext fun i => (hd i).symm)⟩

/-- Configurations of little discs in each of `k` discs as a morphism to `k` discs. -/
def ofConfigs {k : ℕ} {m : Fin k → ℕ}
    (c : ∀ i, LittleDiskConfig (EuclideanSpace ℝ (Fin n)) (m i)) :
    discs n (∑ i, m i) ⟶ discs n k :=
  ⟨fun a => Sum.inr ⟨(finSigmaFinEquiv.symm a).1,
    (c (finSigmaFinEquiv.symm a).1).1 (finSigmaFinEquiv.symm a).2⟩, by
    have key : ∀ (x x' : Σ i, Fin (m i)) (j : Fin k) (d d' : Disc n), x ≠ x' →
        (⟨x.1, (c x.1).1 x.2⟩ : Σ _ : Fin k, Disc n) = ⟨j, d⟩ →
        (⟨x'.1, (c x'.1).1 x'.2⟩ : Σ _ : Fin k, Disc n) = ⟨j, d'⟩ → d.Apart d' := by
      rintro ⟨i, l⟩ ⟨i', l'⟩ j d d' hne h h'
      obtain rfl : i = j := (Sigma.mk.inj h).1
      obtain rfl : i' = i := (Sigma.mk.inj h').1
      obtain rfl := eq_of_heq (Sigma.mk.inj h).2
      obtain rfl := eq_of_heq (Sigma.mk.inj h').2
      exact (c i').2 fun e => hne (congrArg (Sigma.mk i') e)
    exact fun a a' j d d' hne h h' => key _ _ j d d' (finSigmaFinEquiv.symm.injective.ne hne)
      (Sum.inr.inj h) (Sum.inr.inj h')⟩

/-- Composition of morphisms is the composition of the operad of little discs. -/
theorem ofConfigs_comp_ofConfig {k : ℕ} {m : Fin k → ℕ}
    (c : LittleDiskConfig (EuclideanSpace ℝ (Fin n)) k)
    (d : ∀ i, LittleDiskConfig (EuclideanSpace ℝ (Fin n)) (m i)) :
    ofConfigs d ≫ ofConfig c = ofConfig (LittleDiskConfig.comp m c d) :=
  rfl

/-! ### The ∞-operad -/

/-- The structure map sends the vertex of `⟨p⟩` to `⟨p⟩`. -/
theorem proj_vertex (p : LittleDiscs n) :
    (LittleDiscsOperad.proj n).app _ (CoherentNerve.objVertex p) = NFin.pt p.card :=
  ComposableArrows.ext₀ rfl

/-- The structure map sends the edge of a morphism to that of its map of pointed sets. -/
theorem proj_edge {p q : LittleDiscs n} (f : p ⟶ q) :
    (LittleDiscsOperad.proj n).app _ (CoherentNerve.nerveEdge f).edge =
      (nerve.edgeMk ((indexFunctor n).map f)).edge :=
  (CoherentNerve.toNerveApp_ofOrderFunctor (isConstantOnEdges_indexFunctor n) 1 _).trans
    (ComposableArrows.ext₁ rfl rfl (((Category.id_comp _).trans (Category.comp_id _)).symm))

/-- The edges over a map of pointed sets are the edges of the morphisms over it. -/
theorem exists_edge_eq {p q : ℕ} {α : FinPtd.of.{0} p ⟶ FinPtd.of q} {e : LittleDiscsOperad n _⦋1⦌}
    (he : (LittleDiscsOperad.proj n).app _ e = (nerve.edgeMk α).edge) :
    ∃ f : discs n p ⟶ discs n q, (indexFunctor n).map f = α ∧
      (CoherentNerve.nerveEdge f).edge = e := by
  obtain ⟨p', q', f, rfl⟩ : ∃ (p q : LittleDiscs n) (f : p ⟶ q),
    e = (CoherentNerve.nerveEdge f).edge := ⟨_, _, _, CoherentNerve.eq_ofOrderFunctor_mk₁ e⟩
  have h := (proj_edge f).symm.trans he
  obtain rfl : p' = discs n p :=
    congrArg (fun s : ComposableArrows FinPtd.{0} 1 => (s.obj 0).card) h
  obtain rfl : q' = discs n q :=
    congrArg (fun s : ComposableArrows FinPtd.{0} 1 => (s.obj 1).card) h
  exact ⟨f, eq_of_heq (congr_arg_heq (fun s : ComposableArrows FinPtd.{0} 1 => s.hom) h), rfl⟩

local instance kanComplex_sHom (p q : LittleDiscs n) : KanComplex (sHom p q) :=
  inferInstanceAs (KanComplex (TopCat.toSSet.obj (TopCat.of (p ⟶ q))))

local instance quasicategory (n : ℕ) : Quasicategory (LittleDiscsOperad n) :=
  CoherentNerve.quasicategory_simplicialNerve

section Operad

variable {m : ℕ}

/-- The morphism from `m` discs to one disc that embeds the disc `i` as `d` and forgets the
others. -/
def keep (i : Fin m) (d : Disc n) : discs n m ⟶ discs n 1 :=
  ⟨fun j : Fin m => if j = i then Sum.inr ⟨(0 : Fin 1), d⟩ else Sum.inl PUnit.unit,
    fun a a' _ _ _ hne h h' => by
      have key : ∀ (b : Fin m) (x : Σ _ : Fin 1, Disc n), (if b = i then Sum.inr ⟨(0 : Fin 1), d⟩
          else Sum.inl PUnit.unit : Slot (discs n 1)) = Sum.inr x → b = i := fun b x hb => by
        by_contra hbi
        rw [if_neg hbi] at hb
        exact Sum.inl_ne_inr hb
      exact (hne ((key a _ h).trans (key a' _ h').symm)).elim⟩

/-- The map of pointed sets of such a morphism is `ρ^i`. -/
theorem index_keep (i : Fin m) (d : Disc n) :
    (indexFunctor n).map (keep i d) = FinPtd.rho.{0} m i := by
  funext j
  change Slot.index (if (show Fin m from j) = i then _ else _) = ite ((show Fin m from j) = i) _ _
  split_ifs <;> rfl

/-- A simplex of morphisms lies over a map of pointed sets exactly if all its morphisms do. -/
theorem over_iff {p q : LittleDiscs n} {d : SimplexCategoryᵒᵖ}
    (γ : (indexFunctor n).obj p ⟶ (indexFunctor n).obj q) (x : (sHom p q).obj d) :
    CoherentNerve.Over (indexFunctor n) γ x ↔ ∀ t, (indexFunctor n).map (familyOf x t) = γ := by
  refine ⟨index_familyOf, fun h i => ?_⟩
  rw [homEquiv'_symm_eq]
  exact h _

/-- A slot of one disc, read in the disc `i` of `m`. -/
def retarget (i : Fin m) : Slot (discs n 1) → Slot (discs n m) :=
  Sum.map id fun x => ⟨i, x.2⟩

theorem retarget_eq_inr_iff {i j : Fin m} {s : Slot (discs n 1)} {d : Disc n} :
    retarget i s = Sum.inr ⟨j, d⟩ ↔ i = j ∧ s = Sum.inr ⟨(0 : Fin 1), d⟩ := by
  rcases s with u | ⟨k, e⟩
  · simp [retarget]
  · obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    simp [retarget]

/-- A slot in the disc `i` followed by the morphism that keeps the disc `i`. -/
theorem retarget_comp_keep (i : Fin m) (s : Slot (discs n 1)) :
    (retarget i s).comp (keep i (Disc.id n)).1 = s := by
  rcases s with u | ⟨k, e⟩
  · rfl
  · obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    refine Slot.comp_eq_inr_iff.2 ⟨i, e, Disc.id n, rfl, if_pos rfl, Disc.id_comp e⟩

/-- A slot in another disc followed by this morphism. -/
theorem comp_keep_of_ne {i : Fin m} {s : Slot (discs n m)} (h : s.index ≠ some i) :
    s.comp (keep i (Disc.id n)).1 = Sum.inl PUnit.unit := by
  rcases hs : s.comp (keep i (Disc.id n)).1 with u | ⟨k, c⟩
  · rfl
  · obtain ⟨j, e, d, rfl, h₂, -⟩ := Slot.comp_eq_inr_iff.1 hs
    have hj : (show Fin m from j) = i := by
      by_contra hj
      exact Sum.inl_ne_inr ((if_neg hj).symm.trans h₂)
    exact (h (congrArg some hj)).elim

section Glue

variable {Z : LittleDiscs n} (β : Fin Z.card → Option (Fin m)) (f : Fin m → (Z ⟶ discs n 1))

/-- Morphisms to one disc for each of `m` discs, together as a morphism to `m` discs. -/
def glue : Z ⟶ discs n m :=
  ⟨fun a => (β a).elim (Sum.inl PUnit.unit) fun i => retarget i ((f i).1 a),
    fun a a' j d d' hne h h' => by
      have key : ∀ b (e : Disc n), ((β b).elim (Sum.inl PUnit.unit) fun i =>
          retarget i ((f i).1 b)) = Sum.inr ⟨j, e⟩ → (f j).1 b = Sum.inr ⟨(0 : Fin 1), e⟩ := by
        intro b e hb
        rcases hβ : β b with _ | i
        · rw [hβ] at hb
          exact (Sum.inl_ne_inr hb).elim
        · rw [hβ] at hb
          obtain ⟨rfl, hs⟩ := retarget_eq_inr_iff.1 hb
          exact hs
      exact (f j).2 a a' (0 : Fin 1) d d' hne (key a d h) (key a' d' h')⟩

theorem glue_of_none {a : Fin Z.card} (h : β a = none) :
    (glue β f).1 a = Sum.inl PUnit.unit := by
  change (β a).elim _ _ = _
  rw [h]
  rfl

theorem glue_of_some {a : Fin Z.card} {i : Fin m} (h : β a = some i) :
    (glue β f).1 a = retarget i ((f i).1 a) := by
  change (β a).elim _ _ = _
  rw [h]
  rfl

variable {β f} (hf : ∀ i a, ((f i).1 a).index = (β a).bind (FinPtd.rho.{0} m i))

include hf in
theorem index_glue (a : Fin Z.card) : ((glue β f).1 a).index = β a := by
  rcases h : β a with _ | i
  · rw [glue_of_none β f h]
    rfl
  · rw [glue_of_some β f h]
    have hi := hf i a
    rw [h] at hi
    change _ = FinPtd.rho.{0} m i i at hi
    rw [show FinPtd.rho.{0} m i i = some (0 : Fin 1) from if_pos rfl] at hi
    rcases hs : (f i).1 a with u | x
    · rw [hs] at hi
      exact (Option.some_ne_none _ hi.symm).elim
    · rfl

include hf in
theorem glue_comp_keep (i : Fin m) : glue β f ≫ keep i (Disc.id n) = f i := by
  refine Subtype.ext (funext fun a => ?_)
  change ((glue β f).1 a).comp (keep i (Disc.id n)).1 = _
  by_cases h : β a = some i
  · rw [glue_of_some β f h, retarget_comp_keep]
  · rw [comp_keep_of_ne (by rwa [index_glue hf])]
    have hi := hf i a
    rcases hs : (f i).1 a with u | x
    · rfl
    · exfalso
      rw [hs] at hi
      rcases hb : β a with _ | j
      · rw [hb] at hi
        exact Option.some_ne_none _ hi
      · rw [hb] at hi
        have hj : FinPtd.rho.{0} m i j = none := if_neg fun hj => h (hb.trans (congrArg some hj))
        exact Option.some_ne_none _ (hi.trans hj)

theorem eq_glue {h : Z ⟶ discs n m} (hi : ∀ a, (h.1 a).index = β a)
    (hc : ∀ i, h ≫ keep i (Disc.id n) = f i) : h = glue β f := by
  refine Subtype.ext (funext fun a => ?_)
  have ha := hi a
  rcases hs : h.1 a with u | ⟨i, d⟩
  · rw [hs] at ha
    exact (glue_of_none β f ha.symm).symm
  · rw [hs] at ha
    rw [glue_of_some β f ha.symm, ← hc i]
    refine (retarget_eq_inr_iff.2 ⟨rfl, ?_⟩).symm
    change Slot.comp (h.1 a) _ = _
    exact Slot.comp_eq_inr_iff.2 ⟨i, d, Disc.id n, hs, if_pos rfl, Disc.id_comp d⟩

end Glue

/-- Composition with the morphisms that keep one of `m` discs identifies the simplices of morphisms
to `m` discs with the families of simplices of morphisms to one disc. -/
theorem existsUnique_comp_keep (Z : LittleDiscs n)
    (β : (indexFunctor n).obj Z ⟶ (indexFunctor n).obj (discs n m)) (d : SimplexCategoryᵒᵖ)
    (g : Fin m → (sHom Z (discs n 1)).obj d)
    (hg : ∀ i, CoherentNerve.Over (indexFunctor n)
      (β ≫ (indexFunctor n).map (keep i (Disc.id n))) (g i)) :
    ∃! f : (sHom Z (discs n m)).obj d, CoherentNerve.Over (indexFunctor n) β f ∧
      ∀ i, CoherentNerve.sComp f (CoherentNerve.constSimplex (keep i (Disc.id n)) d) = g i := by
  simp only [over_iff] at hg ⊢
  let α : Fin Z.card → Option (Fin m) := β
  have hf : ∀ t i a, ((familyOf (g i) t).1 a).index = (α a).bind (FinPtd.rho.{0} m i) :=
    fun t i a => (congrFun (hg i t) a).trans
      (congrArg (fun γ => (β a).bind γ) (index_keep i (Disc.id n)))
  have hc : Continuous fun t => glue α fun i => familyOf (g i) t := by
    refine Continuous.subtype_mk (continuous_pi fun a => ?_) _
    rcases α a with _ | i
    · exact continuous_const
    · exact (continuous_id.sumMap (continuous_sigma fun _ =>
        continuous_sigmaMk (σ := fun _ : Fin m => Disc n) (i := i))).comp
          ((continuous_slot a).comp (familyOf (g i)).continuous)
  let y : (sHom Z (discs n m)).obj d :=
    (TopCat.toSSetObjEquiv (TopCat.of (Z ⟶ discs n m)) d).symm ⟨_, hc⟩
  have hy : ∀ t, familyOf y t = glue α fun i => familyOf (g i) t := fun t =>
    congrArg (fun F => F t)
      ((TopCat.toSSetObjEquiv (TopCat.of (Z ⟶ discs n m)) d).apply_symm_apply ⟨_, hc⟩)
  refine ⟨y, ⟨fun t => ?_, fun i => familyOf_ext fun t => ?_⟩, fun f hf' =>
    familyOf_ext fun t => ?_⟩
  · rw [hy]
    exact funext (index_glue (hf t))
  · rw [familyOf_sComp, familyOf_constSimplex, hy]
    exact glue_comp_keep (hf t) i
  · rw [hy]
    refine eq_glue (fun a => congrFun (hf'.1 t) a) fun i => ?_
    rw [← hf'.2 i, familyOf_sComp, familyOf_constSimplex]

/-- The morphisms that keep one disc are joined by paths. -/
theorem joined_keep (i : Fin m) (d : Disc n) : Joined (keep i (Disc.id n)) (keep i d) := by
  refine (Links5.LittleDiscs.joined_id d).map (f := fun d => keep i d) ?_
  refine Continuous.subtype_mk (continuous_pi fun j : Fin m => ?_) _
  by_cases hj : j = i
  · simp only [if_pos hj]
    exact continuous_inr.comp continuous_sigmaMk
  · simp only [if_neg hj]
    exact continuous_const

/-- The morphisms over `ρ^i` are those that keep the disc `i` alone. -/
theorem exists_eq_keep {i : Fin m} {f : discs n m ⟶ discs n 1}
    (hf : (indexFunctor n).map f = FinPtd.rho.{0} m i) : ∃ d, f = keep i d := by
  have h (j : Fin m) : (f.1 j).index = if j = i then some (0 : Fin 1) else none := congrFun hf j
  rcases hi : f.1 i with u | ⟨k, d⟩
  · have hi' := h i
    rw [hi, if_pos rfl] at hi'
    exact (Option.some_ne_none _ hi'.symm).elim
  · obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    refine ⟨d, Subtype.ext (funext fun j : Fin m => ?_)⟩
    change f.1 j = if j = i then _ else _
    split_ifs with hj
    · rw [hj, hi]
    · have hj' := h j
      rw [if_neg hj] at hj'
      rcases hs : f.1 j with u | x
      · rfl
      · rw [hs] at hj'
        exact (Option.some_ne_none _ hj').elim

/-- Little discs over the pointed finite sets are an ∞-operad. -/
theorem isInfinityOperad_proj (n : ℕ) : IsInfinityOperad (LittleDiscsOperad.proj n) := by
  refine ⟨inferInstance, fun x g hi hg => ?_, fun m x e hx he => ?_, fun m c hc => ?_⟩
  · obtain ⟨p, rfl⟩ : ∃ p, CoherentNerve.objVertex p = x :=
      ⟨_, (CoherentNerve.eq_ofNerve_zero x).symm⟩
    obtain ⟨a, ⟨q⟩, α, rfl⟩ := ComposableArrows.mk₁_surjective g
    obtain rfl : a = FinPtd.of p.card :=
      congrArg (fun s : ComposableArrows FinPtd.{0} 0 => s.obj 0) (hg.trans (proj_vertex p))
    let β : Fin p.card → Option (Fin q) := α
    let f : p ⟶ discs n q := along (α := β)
      (fun i i' j h h' => (hi j).unique h h') fun _ => Disc.id n
    have hf : (indexFunctor n).map f = α :=
      funext (index_slotAlong β fun _ => Disc.id n)
    refine ⟨(CoherentNerve.nerveEdge f).edge, (CoherentNerve.nerveEdge f).src_eq,
      (proj_edge f).trans ?_, isCoCartesianEdge_of_isInert f ?_⟩
    · rw [hf]
      rfl
    · rw [hf]
      exact hi
  · obtain ⟨p, rfl⟩ : ∃ p, CoherentNerve.objVertex p = x :=
      ⟨_, (CoherentNerve.eq_ofNerve_zero x).symm⟩
    obtain rfl : discs n m = p := NFin.pt_injective (hx.symm.trans (proj_vertex p))
    have hd (i : Fin m) : ∃ d, (CoherentNerve.nerveEdge (keep i d)).edge = e i := by
      obtain ⟨f, hf, hfe⟩ := exists_edge_eq (he i).2.1
      obtain ⟨d, rfl⟩ := exists_eq_keep hf
      exact ⟨d, hfe⟩
    choose d hd using hd
    obtain rfl : (fun i => (CoherentNerve.nerveEdge (keep i (d i))).edge) = e := funext hd
    refine FoundationalLemmas.CoherentNerve.isRelativeProduct_ofNerve (indexFunctor n)
      (isConstantOnEdges_indexFunctor n) (LittleDiscsOperad.proj n) (fun _ _ => rfl)
      (X := discs n m) (Y := fun _ => discs n 1) (fun i => keep i (Disc.id n))
      (fun i => keep i (d i)) (fun i => ?_) existsUnique_comp_keep
    rw [Links5.LittleDiscs.homEquiv'_eq, Links5.LittleDiscs.homEquiv'_eq]
    exact (FactorizationHomology.exists_edge_toSSet_iff_joined
      (TopCat.of (discs n m ⟶ discs n 1)) _ _).2 (joined_keep i (d i))
  · refine ⟨CoherentNerve.objVertex (discs n m),
      fun i => (CoherentNerve.nerveEdge (keep i (Disc.id n))).edge, proj_vertex _,
      fun i => ⟨(CoherentNerve.nerveEdge _).src_eq, (CoherentNerve.nerveEdge _).tgt_eq.trans ?_,
        (proj_edge _).trans ?_, isCoCartesianEdge_of_isInert _ ?_⟩⟩
    · obtain ⟨p, hp⟩ : ∃ p, CoherentNerve.objVertex p = c i :=
        ⟨_, (CoherentNerve.eq_ofNerve_zero (c i)).symm⟩
      obtain rfl : p = discs n 1 :=
        NFin.pt_injective ((proj_vertex p).symm.trans ((congrArg _ hp).trans (hc i)))
      exact hp
    · rw [index_keep]
      rfl
    · rw [index_keep]
      exact NFin.isInertEdge_rho m i

end Operad

/-- The inert edges are all edges over inert maps. -/
theorem isInertEdgeOver_iff (e : LittleDiscsOperad.lift.{u} n _⦋1⦌) :
    IsInertEdgeOver (LittleDiscsOperad.liftProj.{u} n) e ↔
      NFin.IsInertEdge ((LittleDiscsOperad.liftProj.{u} n).app _ e) :=
  Links5.LittleDiscs.isInertEdgeOver_liftProj_iff e

/-- Every morphism over an identity is joined to the identity by a path. -/
theorem joined_id {p : LittleDiscs n} {c : p ⟶ p} (hc : (indexFunctor n).map c = 𝟙 _) :
    Joined (𝟙 p) c := by
  have hi (i : Fin p.card) : (c.1 i).index = some i := congrFun hc i
  have hα (i i' j : Fin p.card) (h : (c.1 i).index = some j) (h' : (c.1 i').index = some j) :
      i = i' := Option.some_injective _ ((hi i).symm.trans (h.trans (h'.symm.trans (hi i'))))
  obtain ⟨d, hd⟩ := exists_eq_along c hα
  have h₁ : 𝟙 p = along hα fun _ => Disc.id n := Subtype.ext <| funext fun i =>
    (slotAlong_of_some (q := p) (fun i => (c.1 i).index) (fun _ => Disc.id n) (hi i)).symm
  rw [hd, h₁]
  exact joined_along _ hα d

/-- Two morphisms have one class exactly if a path joins them. -/
theorem homMk_eq_iff_joined {p q : LittleDiscs n} (f g : p ⟶ q) :
    Truncated.HomotopyCategory.homMk (CoherentNerve.nerveEdge g).toTruncated =
      Truncated.HomotopyCategory.homMk (CoherentNerve.nerveEdge f).toTruncated ↔ Joined f g := by
  have : Quasicategory (SimplicialNerve (LittleDiscs n)) := quasicategory n
  rw [CoherentNerve.homMk_nerveEdge_eq_iff, Links5.LittleDiscs.homEquiv'_eq,
    Links5.LittleDiscs.homEquiv'_eq]
  exact FactorizationHomology.exists_edge_toSSet_iff_joined (TopCat.of (p ⟶ q)) f g

/-- The class of a morphism over an identity is an identity. -/
theorem homMk_eq_id {p : LittleDiscs n} {c : p ⟶ p} (hc : (indexFunctor n).map c = 𝟙 _) :
    Truncated.HomotopyCategory.homMk (CoherentNerve.nerveEdge c).toTruncated = 𝟙 _ := by
  rw [(homMk_eq_iff_joined (𝟙 p) c).2 (joined_id hc), show CoherentNerve.nerveEdge (𝟙 p) =
    SSet.Edge.id _ from SSet.Edge.ext (CoherentNerve.nerveEdge_id _)]
  exact Truncated.HomotopyCategory.homMk_id _

/-- The edges over identities are invertible. -/
theorem isInvertibleEdge_of_proj_eq {p : ℕ} {e : LittleDiscsOperad n _⦋1⦌}
    (he : (LittleDiscsOperad.proj n).app _ e = (nerve.edgeMk (𝟙 (FinPtd.of.{0} p))).edge) :
    IsInvertibleEdge (SSet.Edge.mk' e) := by
  obtain ⟨c, hc, rfl⟩ := exists_edge_eq he
  have : Quasicategory (SimplicialNerve (LittleDiscs n)) := quasicategory n
  refine isInvertibleEdge_of_edge_eq (f := CoherentNerve.nerveEdge c) rfl ?_
  rw [isInvertibleEdge_iff_isIso_class, homMk_eq_id hc]
  infer_instance

/-- In dimension zero no operation takes two discs. -/
theorem proj_ne_fold (e : LittleDiscsOperad 0 _⦋1⦌) :
    (LittleDiscsOperad.proj 0).app _ e ≠ (NFin.fold 2).edge := fun he => by
  obtain ⟨f, hf, -⟩ := exists_edge_eq he
  have h : ∀ i : Fin 2, ∃ d, f.1 i = Sum.inr ⟨(0 : Fin 1), d⟩ := fun i => by
    have hi : (f.1 i).index = some (0 : Fin 1) := congrFun hf i
    rcases hs : f.1 i with u | ⟨j, d⟩
    · rw [hs] at hi
      exact (Option.some_ne_none _ hi.symm).elim
    · obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact ⟨d, rfl⟩
  obtain ⟨d, hd⟩ := h 0
  obtain ⟨d', hd'⟩ := h 1
  have ha := (LittleDisk.apart_iff _ _).1
    (f.2 (0 : Fin 2) (1 : Fin 2) (0 : Fin 1) d d' (by decide) hd hd')
  rw [Subsingleton.elim (d.centre - d'.centre) 0, norm_zero] at ha
  linarith [d.radius_pos, d'.radius_pos]

/-! ### Moved discs -/

section Moved

variable (g : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))

/-- On configurations the action moves the discs as the functoriality of the little disks operad
in linear isometries does. -/
theorem moveHom_ofConfig {p : ℕ} (c : LittleDiskConfig (EuclideanSpace ℝ (Fin n)) p) :
    moveHom g (ofConfig c) = ofConfig (c.map g.toLinearIsometry) :=
  rfl

/-- The map `v ↦ a v + b` of a little disc. -/
def affine (d : Disc n) (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  d.radius • v + d.centre

/-- The action replaces the embedding of a disc by its conjugate under the isometry. -/
theorem exists_affine_eq_conj {p q : LittleDiscs n} {f : p ⟶ q} {i : Fin p.card} {j : Fin q.card}
    {d : Disc n} (hi : f.1 i = Sum.inr ⟨j, d⟩) :
    ∃ d', ((CoherentNerve.underlying (moveFunctor g)).map f).1 i = Sum.inr ⟨j, d'⟩ ∧
      ∀ v, affine d' v = g (affine d (g.symm v)) := by
  refine ⟨Disc.move g d, ?_, fun v => by simp [affine, Disc.move]⟩
  rw [underlying_moveFunctor_map]
  exact (Slot.move_eq_inr_iff g).2 ⟨d, hi, rfl⟩

/-- The map of a singular simplex of morphisms is the simplex of the moved morphisms. -/
theorem moveFunctor_map_apply {p q : LittleDiscs n} (m : SimplexCategoryᵒᵖ)
    (s : (TopCat.toSSet.obj (TopCat.of (p ⟶ q))).obj m)
    (x : _root_.stdSimplex ℝ (Fin (m.unop.len + 1))) :
    TopCat.toSSetObjEquiv (TopCat.of (p ⟶ q)) m (((moveFunctor g).map p q).app m s) x =
      moveHom g (TopCat.toSSetObjEquiv (TopCat.of (p ⟶ q)) m s x) :=
  rfl

/-- The action on the ∞-operad fixes the vertices. -/
theorem moveMap_objVertex (p : LittleDiscs n) :
    (moveMap g).app _ (CoherentNerve.objVertex p) = CoherentNerve.objVertex p :=
  CoherentNerve.map_app_objVertex (moveFunctor g) p

/-- The action on the ∞-operad takes the edge of a morphism to that of the moved morphism. -/
theorem moveMap_nerveEdge {p q : LittleDiscs n} (f : p ⟶ q) :
    (moveMap g).app _ (CoherentNerve.nerveEdge f).edge =
      (CoherentNerve.nerveEdge (moveHom g f)).edge :=
  (CoherentNerve.nerveEdge_map (moveFunctor g) f).trans
    (congrArg (fun f : p ⟶ q => (CoherentNerve.nerveEdge f).edge) (underlying_moveFunctor_map g f))

end Moved

/-! ### The group of isometries -/

/-- The linear isometries of `ℝ^n` act on the ∞-operad of little discs as a group. -/
def moveAut (n : ℕ) : (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) →*
    Aut (LittleDiscsOperad n) where
  toFun := moveIso
  map_one' := Iso.ext moveMap_refl
  map_mul' g h := Iso.ext (moveMap_trans h g)

/-- Different isometries act differently. -/
theorem moveMap_injective (n : ℕ) :
    Function.Injective (moveMap (n := n) : _ → (LittleDiscsOperad n ⟶ LittleDiscsOperad n)) := by
  intro g h hgh
  ext1 v
  by_cases hE : Subsingleton (EuclideanSpace ℝ (Fin n))
  · exact Subsingleton.elim _ _
  let a : ℝ := 1 / (2 * (‖v‖ + 1))
  have ha : 0 < a := by positivity
  let d : Disc n :=
    { radius := 1 / 2
      centre := a • v
      radius_pos := by norm_num
      radius_add_norm_le := by
        have : a * ‖v‖ ≤ 1 / 2 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        rw [norm_smul, Real.norm_of_nonneg ha.le]
        linarith
      radius_eq_one := fun h => (hE h).elim }
  let f : discs n 1 ⟶ discs n 1 := ofConfig ⟨fun _ => d, fun i j hij =>
    (hij (Subsingleton.elim i j)).elim⟩
  have h₁ := congrArg (fun F => F.app (op ⦋1⦌) (CoherentNerve.nerveEdge f).edge) hgh
  have h₂ := CoherentNerve.nerveEdge_injective
    ((moveMap_nerveEdge g f).symm.trans (h₁.trans (moveMap_nerveEdge h f)))
  have h₃ : Disc.move g d = Disc.move h d := eq_of_heq (Sigma.mk.inj (Sum.inr.inj
    (congrArg (fun f : discs n 1 ⟶ discs n 1 => f.1 (0 : Fin 1)) h₂))).2
  have h₄ : g (a • v) = h (a • v) := congrArg LittleDisk.centre h₃
  rw [map_smul, map_smul] at h₄
  exact smul_right_injective _ ha.ne' h₄

/-- The reflection in a hyperplane, as in any subspace, acts as an involution. -/
theorem moveMap_reflection_comp_self (K : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    moveMap K.reflection ≫ moveMap K.reflection = 𝟙 (LittleDiscsOperad n) := by
  rw [← moveMap_trans, K.reflection_trans_reflection, moveMap_refl]

/-! ### Paths of isometries -/

section Homotopies

variable {C D : Type u} [Category.{v} C] [SimplicialCategory C] [Category.{v} D]
  [SimplicialCategory D] {G G' : EnrichedFunctor SSet.{v} C D}

/-- Two simplicial functors that a homotopy joins, constant on objects, give naturally equivalent
maps of coherent nerves, over any base on which paths of simplices are constant. -/
theorem areNaturallyEquivalentOver_of_homotopy [∀ X Y : D, KanComplex (sHom X Y)]
    {S : SSet.{max u v}} {π : SimplicialNerve D ⟶ S} (hi : InnerFibration π)
    (hπ : CoherentNerve.mapOfEnriched (CoherentNerve.Paths.target G) ≫ π =
      CoherentNerve.mapOfEnriched (CoherentNerve.Paths.source G) ≫
        CoherentNerve.mapOfEnriched G ≫ π)
    (H : ∀ X Y : C, sHom X Y ⊗ Δ[1] ⟶ sHom (G.obj X) (G.obj Y))
    (hid : ∀ (X : C) (e : SimplexCategoryᵒᵖ) (i : (Δ[1] : SSet.{v}).obj e),
      (H X X).app e (CoherentNerve.sId X e, i) = CoherentNerve.sId (G.obj X) e)
    (hcomp : ∀ (X Y Z : C) (e : SimplexCategoryᵒᵖ) (a : (sHom X Y).obj e) (b : (sHom Y Z).obj e)
      (i : (Δ[1] : SSet.{v}).obj e), (H X Z).app e (CoherentNerve.sComp a b, i) =
        CoherentNerve.sComp ((H X Y).app e (a, i)) ((H Y Z).app e (b, i)))
    (h₀ : ∀ X Y, ι₀ ≫ H X Y = G.map X Y)
    (h₁ : ∀ X Y (d : SimplexCategoryᵒᵖ) (x : (sHom X Y).obj d),
      (⟨_, _, (ι₁ ≫ H X Y).app d x⟩ : Σ A B : D, (sHom A B).obj d) =
        ⟨_, _, (G'.map X Y).app d x⟩) :
    AreNaturallyEquivalentOver π (CoherentNerve.mapOfEnriched G)
      (CoherentNerve.mapOfEnriched G') := by
  let A : EnrichedFunctor SSet.{v} C (CoherentNerve.Paths G) :=
    { obj := fun X => ⟨X⟩
      map := fun X Y => CoherentNerve.Paths.toSpace (X := ⟨X⟩) (Y := ⟨Y⟩) (𝟙 (sHom X Y)) (H X Y)
        ((h₀ X Y).trans (Category.id_comp _).symm)
      map_id := fun X => by
        ext d ⟨⟩
        refine Subtype.ext (Prod.ext rfl (CoherentNerve.Paths.hom_ext_app fun e x => ?_))
        refine Eq.trans ?_ (CoherentNerve.Paths.constPath_app x).symm
        exact (congrArg (fun s => (H X X).app e (s, x.2))
          (NatTrans.naturality_apply (eId SSet X) _ PUnit.unit).symm).trans (hid X e x.2)
      map_comp := fun X Y Z => by
        ext d ⟨a, b⟩
        refine Subtype.ext (Prod.ext rfl (CoherentNerve.Paths.hom_ext_app fun e x => ?_))
        exact (congrArg (fun s => (H X Z).app e (s, x.2)) (CoherentNerve.sComp_map _ a b)).trans
          (hcomp X Y Z e _ _ x.2) }
  have hA₁ : A.comp SSet (CoherentNerve.Paths.target G) = G' := by
    refine CoherentNerve.enrichedFunctor_ext_of_sigma fun X Y d x => Eq.trans ?_ (h₁ X Y d x)
    refine congrArg (fun z => (⟨G.obj X, G.obj Y, z⟩ : Σ A B : D, (sHom A B).obj d)) ?_
    exact congrArg (fun z => (H X Y).app d (z, _))
      ((SSet.yonedaEquiv_symm_app_objEquiv_symm x (𝟙 d.unop)).trans ((sHom X Y).map_id_apply d x))
  have hG : trivialFibrations (CoherentNerve.mapOfEnriched (CoherentNerve.Paths.source G)) :=
    CoherentNerve.rlp_monomorphisms_mapOfEnriched _ (fun X => ⟨⟨X⟩, rfl⟩)
      CoherentNerve.Paths.rlp_monomorphisms_source
  have hc : CoherentNerve.mapOfEnriched (CoherentNerve.Paths.constant G) ≫
      CoherentNerve.mapOfEnriched (CoherentNerve.Paths.source G) = 𝟙 _ := by
    rw [← CoherentNerve.mapOfEnriched_comp, CoherentNerve.Paths.constant_comp_source,
      CoherentNerve.mapOfEnriched_id]
  have hA : CoherentNerve.mapOfEnriched A ≫
      CoherentNerve.mapOfEnriched (CoherentNerve.Paths.source G) = 𝟙 _ := by
    rw [← CoherentNerve.mapOfEnriched_comp]
    exact CoherentNerve.mapOfEnriched_id
  obtain ⟨K, hK₀, hK₁, hK, hinv⟩ := exists_invertibleTransformation_of_comp_eq hG
    (hc.trans hA.symm)
  refine areNaturallyEquivalentOver_of_transformation
    (K ≫ CoherentNerve.mapOfEnriched (CoherentNerve.Paths.target G)) ?_ ?_ ?_ fun k => ?_
  · rw [← Category.assoc, hK₀, ← CoherentNerve.mapOfEnriched_comp,
      CoherentNerve.Paths.constant_comp_target]
  · rw [← Category.assoc, hK₁, ← CoherentNerve.mapOfEnriched_comp, hA₁]
  · rw [Category.assoc, hπ, ← Category.assoc K, hK, hc, Category.comp_id]
  · let T := CoherentNerve.mapOfEnriched (CoherentNerve.Paths.target G)
    refine isInvertibleEdge_of_edge_eq (f := (Edge.mk' _).map T) ?_ ((hinv k).map T)
    exact (SSet.yonedaEquiv_comp (lift (const k) (𝟙 _) ≫ K) T).symm.trans
      (congrArg SSet.yonedaEquiv (Category.assoc _ _ _))

end Homotopies

section PathOfIsometries

variable (γ : unitInterval → EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
  (hγ : ∀ v, Continuous fun t => γ t v)

include hγ in
/-- The moved morphism depends continuously on the isometry and the morphism. -/
theorem continuous_moveHom_path (p q : LittleDiscs n) :
    Continuous fun x : unitInterval × (p ⟶ q) => moveHom (γ x.1) x.2 := by
  have h₁ : Continuous fun x : unitInterval × EuclideanSpace ℝ (Fin n) => γ x.1 x.2 :=
    (continuous_prod_of_continuous_lipschitzWith
      (fun x : EuclideanSpace ℝ (Fin n) × unitInterval => γ x.2 x.1) 1 hγ
      fun t => (γ t).isometry.lipschitz).comp continuous_swap
  have hr : Continuous fun x : unitInterval × Disc n => x.2.radius :=
    LittleDisk.continuous_radius.comp continuous_snd
  have h₂ : Continuous fun x : unitInterval × Disc n => Disc.move (γ x.1) x.2 :=
    LittleDisk.continuous_iff.2
      ⟨hr, h₁.comp (continuous_fst.prodMk (LittleDisk.continuous_centre.comp continuous_snd))⟩
  have h₃ : Continuous fun x : unitInterval × Slot q => Slot.move (γ x.1) x.2 :=
    ProdSumDom.continuous_prod_sum (continuous_inl.comp continuous_snd)
      (ProdSumDom.continuous_prod_sigma fun j =>
        continuous_inr.comp (continuous_sigmaMk.comp h₂))
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  exact h₃.comp (continuous_fst.prodMk ((continuous_slot i).comp continuous_snd))

/-- The homotopy of mapping objects that moves all morphisms along a path of isometries. -/
def moveAlong (p q : LittleDiscs n) : sHom p q ⊗ Δ[1] ⟶ sHom p q :=
  (TopCat.Homotopy.toSSet (f := TopCat.ofHom ⟨moveHom (γ 0), continuous_moveHom (γ 0) p q⟩)
    (g := TopCat.ofHom ⟨moveHom (γ 1), continuous_moveHom (γ 1) p q⟩)
    { toFun := fun x => moveHom (γ x.1) x.2
      continuous_toFun := continuous_moveHom_path γ hγ p q
      map_zero_left := fun _ => rfl
      map_one_left := fun _ => rfl }).h

/-- The point of the unit interval that a simplex of `Δ[1]` gives at a point of the topological
simplex. -/
def point {d : SimplexCategoryᵒᵖ} (i : (Δ[1] : SSet.{0}).obj d)
    (t : stdSimplex ℝ (Fin (d.unop.len + 1))) : unitInterval :=
  TopCat.I.homeomorph (TopCat.toSSetObjEquiv TopCat.I d (SSet.stdSimplex.toSSetObjI.app d i) t)

theorem familyOf_moveAlong {p q : LittleDiscs n} {d : SimplexCategoryᵒᵖ}
    (a : (sHom p q).obj d) (i : (Δ[1] : SSet.{0}).obj d)
    (t : stdSimplex ℝ (Fin (d.unop.len + 1))) :
    familyOf ((moveAlong γ hγ p q).app d (a, i)) t = moveHom (γ (point i t)) (familyOf a t) := by
  set w := (Functor.LaxMonoidal.μ TopCat.toSSet (TopCat.of (p ⟶ q)) TopCat.I).app d
    (a, SSet.stdSimplex.toSSetObjI.app d i)
  have h1 : (TopCat.toSSet.map (fst (TopCat.of (p ⟶ q)) TopCat.I)).app d w = a :=
    congrArg (fun φ => φ.app d (a, SSet.stdSimplex.toSSetObjI.app d i))
      (Functor.Monoidal.μ_fst TopCat.toSSet (TopCat.of (p ⟶ q)) TopCat.I)
  have h2 : (TopCat.toSSet.map (snd (TopCat.of (p ⟶ q)) TopCat.I)).app d w =
      SSet.stdSimplex.toSSetObjI.app d i :=
    congrArg (fun φ => φ.app d (a, SSet.stdSimplex.toSSetObjI.app d i))
      (Functor.Monoidal.μ_snd TopCat.toSSet (TopCat.of (p ⟶ q)) TopCat.I)
  change moveHom (γ (TopCat.I.homeomorph (TopCat.toSSetObjEquiv _ d w t).2))
    (TopCat.toSSetObjEquiv _ d w t).1 = _
  unfold point
  rw [← h2]
  conv_rhs => rw [← h1]
  rfl

/-- The ends of paths of simplices lie over the same simplices of the nerve of pointed finite sets
as their starts. -/
theorem target_comp_proj (G : EnrichedFunctor SSet.{0} (LittleDiscs n) (LittleDiscs n)) :
    CoherentNerve.mapOfEnriched (CoherentNerve.Paths.target G) ≫ LittleDiscsOperad.proj n =
      CoherentNerve.mapOfEnriched (CoherentNerve.Paths.source G) ≫
        CoherentNerve.mapOfEnriched G ≫ LittleDiscsOperad.proj n := by
  ext d S
  exact CoherentNerve.Paths.toNerveApp_target_eq (isConstantOnEdges_indexFunctor n) d.unop.len S

/-- The homotopy respects composition. -/
theorem moveAlong_sComp {p q r : LittleDiscs n} {d : SimplexCategoryᵒᵖ} (a : (sHom p q).obj d)
    (b : (sHom q r).obj d) (i : (Δ[1] : SSet.{0}).obj d) :
    (moveAlong γ hγ p r).app d (CoherentNerve.sComp a b, i) = CoherentNerve.sComp
      ((moveAlong γ hγ p q).app d (a, i)) ((moveAlong γ hγ q r).app d (b, i)) :=
  familyOf_ext fun t => by
    rw [familyOf_moveAlong, familyOf_sComp, familyOf_sComp, familyOf_moveAlong, familyOf_moveAlong,
      moveHom_comp]

include hγ in
/-- Isometries that a path joins act on the ∞-operad by naturally equivalent maps over the nerve of
pointed finite sets. -/
theorem areNaturallyEquivalentOver_moveMap :
    AreNaturallyEquivalentOver (LittleDiscsOperad.proj n) (moveMap (γ 0)) (moveMap (γ 1)) :=
  areNaturallyEquivalentOver_of_homotopy (G := moveFunctor (γ 0))
    (G' := moveFunctor (γ 1)) (innerFibration_of_quasicategory_nerve (D := FinPtd.{0}) _)
    (target_comp_proj (moveFunctor (γ 0))) (moveAlong γ hγ)
    (fun p _ i => familyOf_ext fun t => (familyOf_moveAlong γ hγ _ i t).trans (moveHom_id _ p))
    (fun _ _ _ _ a b i => moveAlong_sComp γ hγ a b i) (fun _ _ => SSet.Homotopy.h₀ _)
    fun p q d x => congrArg (fun φ : sHom p q ⟶ sHom p q => (⟨p, q, φ.app d x⟩ :
      Σ p q : LittleDiscs n, (sHom p q).obj d)) (SSet.Homotopy.h₁ _)

end PathOfIsometries

/-- Isometries that act by equivalent maps move a morphism to morphisms that a path joins. -/
theorem joined_of_areNaturallyEquivalentOver
    {g h : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}
    (hgh : AreNaturallyEquivalentOver (LittleDiscsOperad.proj n) (moveMap g) (moveMap h))
    {p q : LittleDiscs n} (f : p ⟶ q) : Joined (moveHom g f) (moveHom h f) := by
  obtain ⟨H, h₀, h₁, hH, -⟩ := hgh.exists_invertibleTransformation
  have hH' (p : LittleDiscs n) : ∃ c : p ⟶ p, (indexFunctor n).map c = 𝟙 _ ∧
      (CoherentNerve.nerveEdge c).edge =
        (MapEdge.component H h₀ h₁ (CoherentNerve.objVertex p)).edge := by
    refine exists_edge_eq (p := p.card) (q := p.card)
      ((app_component_eq hH (CoherentNerve.objVertex p)).trans ?_)
    refine (congrArg (NFin.σ 0) (?_ : _ = NFin.pt p.card)).trans
      (congrArg SSet.Edge.edge (nerve.edgeMk_id (FinPtd.of p.card))).symm
    exact (congrArg (fun F => F.app _ (CoherentNerve.objVertex p)) (moveMap_comp_proj g)).trans
      (proj_vertex p)
  obtain ⟨c, hc, hcp⟩ := hH' p
  obtain ⟨c', hc', hcq⟩ := hH' q
  have key := homMk_comp_eq_of_edge_eq (a₁ := CoherentNerve.nerveEdge (moveHom g f))
    (b₁ := CoherentNerve.nerveEdge c') (c₁ := CoherentNerve.nerveEdge c)
    (d₁ := CoherentNerve.nerveEdge (moveHom h f))
    (MapEdge.edgeClass_component_natural H h₀ h₁ (CoherentNerve.nerveEdge f))
    (moveMap_nerveEdge g f).symm hcq hcp (moveMap_nerveEdge h f).symm
  rw [homMk_eq_id hc, homMk_eq_id hc', Category.comp_id, Category.id_comp] at key
  exact ((homMk_eq_iff_joined _ _).1 key).symm

/-! ### The line -/

/-- The norm of a vector of the line. -/
theorem norm_line (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs]

/-- The interval of length `1` about a point `b` of `[-1 / 2, 1 / 2]`, as a little disc. -/
def interval (b : ℝ) (hb : |b| ≤ 1 / 2) : Disc 1 where
  radius := 1 / 2
  centre := !₂[b]
  radius_pos := by norm_num
  radius_add_norm_le := by
    rw [norm_line]
    change 1 / 2 + |b| ≤ 1
    linarith
  radius_eq_one h := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) (h.elim (!₂[1]) 0)
    simp at this

/-- The operation that puts a first interval in the left half of an interval and a second one in
the right half. -/
def leftRight : discs 1 2 ⟶ discs 1 1 :=
  ofConfig ⟨![interval (-1 / 2) (by norm_num [abs_div]), interval (1 / 2) (by norm_num [abs_div])],
    by
      intro i j hij
      rw [LittleDisk.apart_iff, norm_line]
      fin_cases i <;> fin_cases j <;> first
        | exact (hij rfl).elim
        | norm_num [interval]⟩

/-- The reflection of the line moves this operation out of its component: it exchanges left and
right. -/
theorem not_joined_moveHom_neg : ¬ Joined leftRight (moveHom (.neg ℝ) leftRight) := by
  rintro ⟨γ⟩
  let c : Slot (discs 1 1) → ℝ := Sum.elim (fun _ => 0) fun x => x.2.centre 0
  have hc : Continuous c := continuous_sum_dom.2 ⟨continuous_const, continuous_sigma fun _ =>
    (EuclideanSpace.proj (0 : Fin 1)).continuous.comp LittleDisk.continuous_centre⟩
  have hγ : ∀ i : Fin 2, Continuous fun t => (γ t).1 i := fun i =>
    (continuous_slot (p := discs 1 2) (q := discs 1 1) i).comp γ.continuous
  have hs : ∀ (i : Fin 2) (t : unitInterval),
      ∃ d : Disc 1, (γ t).1 i = Sum.inr ⟨(0 : Fin 1), d⟩ := by
    intro i t
    have h := Slot.index_eq_of_continuous (hγ i) t 0
    simp only [γ.source] at h
    rcases hi : (γ t).1 i with u | ⟨k, d⟩
    · rw [hi] at h
      exact (Option.some_ne_none _ h.symm).elim
    · obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact ⟨d, rfl⟩
  let D : unitInterval → ℝ := fun t => c ((γ t).1 (1 : Fin 2)) - c ((γ t).1 (0 : Fin 2))
  have hD : Continuous D := (hc.comp (hγ 1)).sub (hc.comp (hγ 0))
  have h0 : D 0 = 1 := by
    change c ((γ 0).1 (1 : Fin 2)) - c ((γ 0).1 (0 : Fin 2)) = 1
    rw [γ.source]
    change (1 / 2 : ℝ) - -1 / 2 = 1
    norm_num
  have h1 : D 1 = -1 := by
    change c ((γ 1).1 (1 : Fin 2)) - c ((γ 1).1 (0 : Fin 2)) = -1
    rw [γ.target]
    change -(1 / 2 : ℝ) - -(-1 / 2) = -1
    norm_num
  obtain ⟨t, ht⟩ := intermediate_value_univ 1 0 hD
    (show (0 : ℝ) ∈ Set.Icc (D 1) (D 0) by rw [h0, h1]; norm_num)
  obtain ⟨d, hd⟩ := hs 0 t
  obtain ⟨d', hd'⟩ := hs 1 t
  have ha := (LittleDisk.apart_iff _ _).1
    ((γ t).2 (0 : Fin 2) (1 : Fin 2) (0 : Fin 1) d d' (by decide) hd hd')
  have ht' : d'.centre 0 - d.centre 0 = 0 := by
    have : c ((γ t).1 (1 : Fin 2)) - c ((γ t).1 (0 : Fin 2)) = 0 := ht
    rwa [hd, hd'] at this
  rw [norm_line] at ha
  have : (d.centre - d'.centre) 0 = 0 := by
    change d.centre 0 - d'.centre 0 = 0
    linarith
  rw [this, abs_zero] at ha
  linarith [d.radius_pos, d'.radius_pos]

/-- The reflection does not act like the identity, not even up to equivalence. -/
theorem not_areNaturallyEquivalentOver_moveMap_neg :
    ¬ AreNaturallyEquivalentOver (LittleDiscsOperad.proj 1) (𝟙 _) (moveMap (.neg ℝ)) := fun h => by
  rw [← moveMap_refl] at h
  have h₁ := joined_of_areNaturallyEquivalentOver h leftRight
  rw [moveHom_refl] at h₁
  exact not_joined_moveHom_neg h₁

/-! ### Little discs of the line are little intervals -/

/-- The space of little discs of the line is that of the little intervals. -/
def intervalHomeo : Disc 1 ≃ₜ RectEmb 1 where
  toFun d := RectEmb.ofCoeff (fun _ => d.radius) (fun _ => d.centre 0) (fun _ => d.radius_pos)
    fun _ => by
      have h := d.radius_add_norm_le
      rw [norm_line] at h
      constructor <;> linarith [neg_abs_le (d.centre 0), le_abs_self (d.centre 0)]
  invFun c :=
    { radius := c.scale 0
      centre := !₂[c.shift 0]
      radius_pos := c.scale_pos 0
      radius_add_norm_le := by
        have h := c.shift_bounds 0
        rw [norm_line]
        change c.scale 0 + |c.shift 0| ≤ 1
        rcases abs_cases (c.shift 0) with ⟨h', -⟩ | ⟨h', -⟩ <;> rw [h'] <;> linarith
      radius_eq_one := fun h => by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) (h.elim (!₂[1]) 0)
        simp at this }
  left_inv d := LittleDisk.ext rfl (by
    ext i
    rw [Subsingleton.elim i 0]
    rfl)
  right_inv c := RectEmb.ext (funext fun i => by rw [Subsingleton.elim i 0]; rfl)
    (funext fun i => by rw [Subsingleton.elim i 0]; rfl)
  continuous_toFun := Continuous.subtype_mk
    ((continuous_pi fun _ => LittleDisk.continuous_radius).prodMk (continuous_pi fun _ =>
      (EuclideanSpace.proj (0 : Fin 1)).continuous.comp LittleDisk.continuous_centre)) _
  continuous_invFun := LittleDisk.continuous_iff.2
    ⟨(continuous_apply 0).comp RectEmb.continuous_scale,
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
        rw [Subsingleton.elim i 0]
        change Continuous fun c : RectEmb 1 => c.shift 0
        exact (continuous_apply 0).comp RectEmb.continuous_shift)⟩

/-- The map of little discs of the line to little intervals respects composition. -/
theorem intervalHomeo_comp (d e : Disc 1) :
    intervalHomeo (d.comp e) = (intervalHomeo d).comp (intervalHomeo e) :=
  RectEmb.ext rfl rfl

/-- Little discs of the line do not overlap exactly if the little intervals are disjoint. -/
theorem disjoint_intervalHomeo_iff (d e : Disc 1) :
    Disjoint (intervalHomeo d).image (intervalHomeo e).image ↔ d.Apart e := by
  have h : ∀ d : Disc 1, (intervalHomeo d).image =
      WithLp.toLp 2 ⁻¹' Metric.ball d.centre d.radius := fun d => by
    ext x
    rw [RectEmb.image_eq, Set.mem_preimage, Metric.mem_ball, dist_eq_norm, norm_line]
    change (∀ i ∈ Set.univ, d.centre 0 - d.radius < x i ∧ x i < d.centre 0 + d.radius) ↔
      |x 0 - d.centre 0| < d.radius
    rw [abs_lt]
    constructor
    · intro h
      have := h 0 trivial
      constructor <;> linarith
    · rintro ⟨h, h'⟩ i -
      rw [Subsingleton.elim i 0]
      constructor <;> linarith
  rw [h, h]
  exact Set.disjoint_preimage_iff (WithLp.toLp_surjective 2)

/-- The slots of little discs of the line are those of little intervals. -/
def slotHomeo (q : ℕ) : Slot (discs 1 q) ≃ₜ CubeFam.Slot 1 q where
  toFun := Sum.map id (Sigma.map id fun _ => intervalHomeo)
  invFun := Sum.map id (Sigma.map id fun _ => intervalHomeo.symm)
  left_inv := by
    rintro (u | ⟨j, d⟩)
    · rfl
    · simp [Sigma.map]
  right_inv := by
    rintro (u | ⟨j, d⟩)
    · rfl
    · simp [Sigma.map]
  continuous_toFun := continuous_id.sumMap (Continuous.sigma_map fun _ => intervalHomeo.continuous)
  continuous_invFun :=
    continuous_id.sumMap (Continuous.sigma_map fun _ => intervalHomeo.symm.continuous)

theorem slotHomeo_eq_inr_iff {q : ℕ} {s : Slot (discs 1 q)} {j : Fin q} {c : RectEmb 1} :
    slotHomeo q s = Sum.inr ⟨j, c⟩ ↔ ∃ d, s = Sum.inr ⟨j, d⟩ ∧ intervalHomeo d = c := by
  rcases s with u | ⟨k, e⟩ <;> simp [slotHomeo, Sigma.map]

/-- The space of morphisms of little discs of the line is that of the little intervals. -/
def homHomeo (p q : ℕ) : (discs 1 p ⟶ discs 1 q) ≃ₜ CubeFam.Hom 1 p q :=
  (Homeomorph.piCongrRight fun _ : Fin p => slotHomeo q).subtype fun f => by
    constructor
    · intro hf i i' j _ _ hne h h'
      obtain ⟨d, hd, rfl⟩ := slotHomeo_eq_inr_iff.1 h
      obtain ⟨d', hd', rfl⟩ := slotHomeo_eq_inr_iff.1 h'
      exact (disjoint_intervalHomeo_iff d d').2 (hf i i' j d d' hne hd hd')
    · intro hf i i' j d d' hne hd hd'
      exact (disjoint_intervalHomeo_iff d d').1 (hf i i' j _ _ hne
        (slotHomeo_eq_inr_iff.2 ⟨d, hd, rfl⟩) (slotHomeo_eq_inr_iff.2 ⟨d', hd', rfl⟩))

theorem homHomeo_id (p : ℕ) : homHomeo p p (𝟙 (discs 1 p)) = CubeFam.Hom.id 1 p :=
  Subtype.ext <| funext fun i =>
    congrArg (fun c => (Sum.inr ⟨i, c⟩ : CubeFam.Slot 1 p)) (RectEmb.ext rfl rfl)

theorem homHomeo_comp {p q r : ℕ} (f : discs 1 p ⟶ discs 1 q) (f' : discs 1 q ⟶ discs 1 r) :
    homHomeo p r (f ≫ f') = (homHomeo p q f).comp (homHomeo q r f') :=
  Subtype.ext <| funext fun i => by
    change slotHomeo r ((f.1 i).comp f'.1) =
      CubeFam.Slot.comp (fun j => slotHomeo r (f'.1 j)) (slotHomeo q (f.1 i))
    rcases f.1 i with u | ⟨j, d⟩
    · rfl
    · change slotHomeo r (Sum.map id (Sigma.map id fun _ c => c.comp d) (f'.1 j)) =
        Sum.map id _ (slotHomeo r (f'.1 j))
      rcases f'.1 j with u | ⟨k, c⟩ <;> rfl

/-- The number of intervals as an object of the category of little intervals. -/
abbrev intervals (p : ℕ) : CubeFam 1 := p

/-- The morphisms of little discs of the line and those of the little intervals, as objects of the
category of spaces. -/
def lineIso (p q : ℕ) : TopCat.of (discs 1 p ⟶ discs 1 q) ≅ TopCat.of (intervals p ⟶ intervals q) :=
  TopCat.isoOfHomeo (homHomeo p q)

/-- The functor from little discs of the line to little intervals. -/
def toIntervals : EnrichedFunctor SSet.{0} (LittleDiscs 1) (CubeFam 1) where
  obj p := intervals p.card
  map p q := TopCat.toSSet.map (lineIso p.card q.card).hom
  map_id p := by
    refine (Category.assoc _ _ _).trans ?_
    rw [← Functor.map_comp]
    congr 2
  map_comp p q r := by
    refine (Category.assoc _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _)
    rw [Functor.LaxMonoidal.μ_natural]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 2
    ext x
    exact homHomeo_comp (p := p.card) (q := q.card) (r := r.card) x.1 x.2

/-- The functor from little intervals to little discs of the line. -/
def ofIntervals : EnrichedFunctor SSet.{0} (CubeFam 1) (LittleDiscs 1) where
  obj (p : ℕ) := discs 1 p
  map (p q : ℕ) := TopCat.toSSet.map (lineIso p q).inv
  map_id (p : ℕ) := by
    refine (Category.assoc _ _ _).trans ?_
    rw [← Functor.map_comp]
    congr 2
    ext
    exact (homHomeo p p).symm_apply_eq.2 (homHomeo_id p).symm
  map_comp (p q r : ℕ) := by
    refine (Category.assoc _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _)
    rw [Functor.LaxMonoidal.μ_natural]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 2
    ext x
    refine (homHomeo p r).symm_apply_eq.2 ((homHomeo_comp _ _).trans ?_).symm
    exact congrArg₂ CubeFam.Hom.comp ((homHomeo p q).apply_symm_apply x.1)
      ((homHomeo q r).apply_symm_apply x.2)

/-- The ∞-operad of little discs of the line is that of the little intervals. -/
def operadLineIso : LittleDiscsOperad 1 ≅ LittleCubesOperad 1 where
  hom := CoherentNerve.mapOfEnriched toIntervals
  inv := CoherentNerve.mapOfEnriched ofIntervals
  hom_inv_id := by
    refine (CoherentNerve.mapOfEnriched_comp toIntervals ofIntervals).symm.trans
      ((congrArg CoherentNerve.mapOfEnriched ?_).trans CoherentNerve.mapOfEnriched_id)
    exact EnrichedFunctor.ext SSet (fun _ => rfl) fun p q => (Category.comp_id _).trans
      (TopCat.toSSet.mapIso (lineIso p.card q.card)).hom_inv_id
  inv_hom_id := by
    refine (CoherentNerve.mapOfEnriched_comp ofIntervals toIntervals).symm.trans
      ((congrArg CoherentNerve.mapOfEnriched ?_).trans CoherentNerve.mapOfEnriched_id)
    exact EnrichedFunctor.ext SSet (fun _ => rfl) fun (p q : ℕ) => (Category.comp_id _).trans
      (TopCat.toSSet.mapIso (lineIso p q)).inv_hom_id

theorem underlying_toIntervals_map {p q : ℕ} (f : discs 1 p ⟶ discs 1 q) :
    (CoherentNerve.underlying toIntervals).map f = homHomeo p q f := by
  refine (CoherentNerve.underlying_map toIntervals f).trans
    ((CubeFam.homEquiv'_symm_eq (m := intervals p) (n := intervals q) _).trans ?_)
  rw [← (SimplicialCategory.homEquiv' (discs 1 p) (discs 1 q)).symm_apply_apply f,
    homEquiv'_symm_eq]
  rfl

theorem index_slotHomeo {q : ℕ} (s : Slot (discs 1 q)) : (slotHomeo q s).index = s.index := by
  rcases s with u | ⟨j, d⟩ <;> rfl

/-- The isomorphism lies over the nerve of pointed finite sets. -/
theorem operadLineIso_hom_comp_proj :
    operadLineIso.hom ≫ LittleCubesOperad.proj 1 = LittleDiscsOperad.proj 1 := by
  ext d S
  change CoherentNerve.toNerveApp (CubeFam.isConstantOnEdges_indexFunctor 1) d.unop.len
      (EnrichedFunctor.comp SSet S toIntervals) =
    CoherentNerve.toNerveApp (isConstantOnEdges_indexFunctor 1) d.unop.len S
  unfold CoherentNerve.toNerveApp
  congr 1
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j f => heq_of_eq ?_
  refine (congrArg (CubeFam.indexFunctor 1).map ((CoherentNerve.underlying_comp_map S toIntervals
    _).trans (underlying_toIntervals_map _))).trans (funext fun i => index_slotHomeo _)

/-! ### Little discs of the line and the associative ∞-operad -/

section Associative

open FurtherTheory.LittleIntervals (orderMap toAssoc isEquivalence_toAssoc isConstantOnEdges_orders)
open LittleCubesTensor (fibreOf leftEnd_of exists_of_fibreOf mem_fibreList
  nodup_fibreList pairwise_fibreList eq_fibreList hi_le_lo_of_disjoint)

/-- The reflection reverses the order of the intervals of an operation. -/
theorem orderMap_moveHom_neg {p q : ℕ} (f : discs 1 p ⟶ discs 1 q) :
    orderMap (homHomeo p q (moveHom (.neg ℝ) f)) = (orderMap (homHomeo p q f)).reverse := by
  let F := FoundationalLemmas.LittleCubes.homHomeo 1 p q (homHomeo p q f)
  let G := FoundationalLemmas.LittleCubes.homHomeo 1 p q (homHomeo p q (moveHom (.neg ℝ) f))
  have hFG : ∀ a j c, F.1 a = some (j, c) → ∃ c', G.1 a = some (j, c') ∧ c'.lo 0 = 1 - c.hi 0 := by
    intro a j c
    change FoundationalLemmas.LittleCubes.slotEquiv 1 q (slotHomeo q (f.1 a)) = _ →
      ∃ c', FoundationalLemmas.LittleCubes.slotEquiv 1 q (slotHomeo q (Slot.move _ (f.1 a))) =
        some (j, c') ∧ _
    rcases f.1 a with u | ⟨k, d⟩
    · exact fun h => (Option.some_ne_none _ h.symm).elim
    · intro h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some_injective _ h)
      refine ⟨_, rfl, ?_⟩
      change (-(d.centre 0) - d.radius + 1) / 2 = 1 - (d.centre 0 + d.radius + 1) / 2
      ring
  have hfib : ∀ a, fibreOf G a = fibreOf F a := by
    intro a
    change (FoundationalLemmas.LittleCubes.slotEquiv 1 q (slotHomeo q (Slot.move _ (f.1 a)))).map
        Prod.fst =
      (FoundationalLemmas.LittleCubes.slotEquiv 1 q (slotHomeo q (f.1 a))).map Prod.fst
    rcases f.1 a with u | ⟨k, d⟩ <;> rfl
  refine Ass.Hom.ext (congrArg FinPointed.ofPartial (funext hfib)) (funext fun j => Eq.symm ?_)
  refine eq_fibreList (f := G) (List.nodup_reverse.2 (nodup_fibreList F j))
    (fun a => List.mem_reverse.trans ((mem_fibreList F).trans (by rw [hfib])))
    (List.pairwise_reverse.2 ((pairwise_fibreList F j).imp_of_mem fun {a b} ha hb hlt => ?_))
  obtain ⟨c, hc⟩ := exists_of_fibreOf ((mem_fibreList F).1 ha)
  obtain ⟨d, hd⟩ := exists_of_fibreOf ((mem_fibreList F).1 hb)
  obtain ⟨c', hc', hlo⟩ := hFG a j c hc
  obtain ⟨d', hd', hlo'⟩ := hFG b j d hd
  have hne : a ≠ b := fun h => lt_irrefl _ (h ▸ hlt)
  rw [leftEnd_of hc, leftEnd_of hd] at hlt
  rw [leftEnd_of hc', leftEnd_of hd', hlo, hlo']
  linarith [hi_le_lo_of_disjoint (F.2 a b j c d hne hc hd) hlt.le, d.lo_lt_hi 0]

/-- The ∞-operad of little discs of the line is equivalent to the associative one. -/
theorem isEquivalence_lineToAssoc : IsEquivalence (operadLineIso.hom ≫ toAssoc) :=
  (isEquivalence_of_isIso operadLineIso.hom).comp isEquivalence_toAssoc

/-- On the line the reflection is the involution of the associative ∞-operad that reverses all
orders. -/
theorem moveMap_neg_comp_toAssoc :
    moveMap (.neg ℝ) ≫ operadLineIso.hom ≫ toAssoc =
      (operadLineIso.hom ≫ toAssoc) ≫ nerveMap Ass.reverse := by
  ext d S
  let T : EnrichedFunctor SSet.{0} (SimplicialThickening (ULift.{0} (Fin (d.unop.len + 1))))
    (LittleDiscs 1) := S
  have h : CoherentNerve.orderFunctor isConstantOnEdges_orders
      (EnrichedFunctor.comp SSet (EnrichedFunctor.comp SSet T (moveFunctor (.neg ℝ))) toIntervals) =
    CoherentNerve.orderFunctor isConstantOnEdges_orders (EnrichedFunctor.comp SSet T toIntervals) ⋙
      Ass.reverse := by
    refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j f => heq_of_eq ?_
    let e := CoherentNerve.edgePath i j (leOfHom f)
    have h : (CoherentNerve.underlying (EnrichedFunctor.comp SSet
        (EnrichedFunctor.comp SSet T (moveFunctor (.neg ℝ))) toIntervals)).map e =
          homHomeo _ _ (moveHom (.neg ℝ) ((CoherentNerve.underlying T).map e)) :=
      (CoherentNerve.underlying_comp_map _ toIntervals e).trans
        ((underlying_toIntervals_map _).trans
          (congrArg (homHomeo _ _) ((CoherentNerve.underlying_comp_map T (moveFunctor (.neg ℝ))
            e).trans (underlying_moveFunctor_map (.neg ℝ) _))))
    have h' : (CoherentNerve.underlying (EnrichedFunctor.comp SSet T toIntervals)).map e =
        homHomeo _ _ ((CoherentNerve.underlying T).map e) :=
      (CoherentNerve.underlying_comp_map T toIntervals e).trans (underlying_toIntervals_map _)
    exact (congrArg orderMap h).trans ((orderMap_moveHom_neg _).trans
      (congrArg (fun g => (orderMap g).reverse) h').symm)
  exact congrArg (CoherentNerve.up d.unop.len ⋙ ·) h

end Associative

/-! ### Little discs and little cubes -/

open Checks.CubesAndDisks

/-- The finite families of copies of the unit ball of `ℝ^n`, with little discs that do not overlap
as morphisms. -/
abbrev Balls (n : ℕ) : Type 1 :=
  OperadicNerve.Fam (SingleDisk.points (EuclideanSpace ℝ (Fin n))) SingleDisk.continuous_comp

/-- Components make a morphism of families of balls exactly if they make a morphism of little
discs. -/
theorem isHom_iff {X Y : Balls n} (F : ∀ i : Fin X.1, OperadicNerve.Fam.Component X Y i) :
    OperadicNerve.Fam.IsHom F ↔ IsApart (p := discs n X.1) (q := discs n Y.1) F :=
  ⟨fun h i i' j d d' hne hi hi' =>
      (SingleDisk.disjoint_range_iff d d').1 (h.2 i i' j d d' hne hi hi'),
    fun h => ⟨fun _ _ d _ => SingleDisk.injective_map d,
      fun i i' j d d' hne hi hi' =>
        (SingleDisk.disjoint_range_iff d d').2 (h i i' j d d' hne hi hi')⟩⟩

/-- The morphisms between two families of balls are the morphisms of little discs, as spaces. -/
def homIso (X Y : Balls n) : TopCat.of (X ⟶ Y) ≅ TopCat.of (discs n X.1 ⟶ discs n Y.1) :=
  TopCat.isoOfHomeo ((Homeomorph.refl _).subtype isHom_iff)

/-- The families of balls as objects of the category of little discs. -/
def toDiscs (n : ℕ) : EnrichedFunctor SSet.{0} (Balls n) (LittleDiscs n) where
  obj X := discs n X.1
  map X Y := TopCat.toSSet.map (homIso X Y).hom
  map_id X := by
    refine (Category.assoc _ _ _).trans ?_
    rw [← Functor.map_comp]
    rfl
  map_comp X Y Z := by
    refine (Category.assoc _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _)
    rw [Functor.LaxMonoidal.μ_natural]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl

/-- The family of `m` balls. -/
abbrev balls (n m : ℕ) : Balls n :=
  OperadicNerve.Fam.copies _ _ m PUnit.unit

/-- The objects of the category of little discs as families of balls. -/
def ofDiscs (n : ℕ) : EnrichedFunctor SSet.{0} (LittleDiscs n) (Balls n) where
  obj p := balls n p.card
  map p q := TopCat.toSSet.map (homIso (balls n p.card) (balls n q.card)).inv
  map_id p := by
    refine (Category.assoc _ _ _).trans ?_
    rw [← Functor.map_comp]
    rfl
  map_comp p q r := by
    refine (Category.assoc _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _)
    rw [Functor.LaxMonoidal.μ_natural]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl

/-- The ∞-operad of little discs is the operadic nerve of the unit ball with its little discs. -/
def liftIso (n : ℕ) : LittleDiscsOperad.lift.{1} n ≅
    OperadicNerve (SingleDisk.points (EuclideanSpace ℝ (Fin n))) SingleDisk.continuous_comp where
  hom :=
    { app := fun _ => ↾fun S => EnrichedFunctor.comp SSet S.down (ofDiscs n)
      naturality := fun _ _ _ => rfl }
  inv :=
    { app := fun _ => ↾fun S => ⟨EnrichedFunctor.comp SSet S (toDiscs n)⟩
      naturality := fun _ _ _ => rfl }
  hom_inv_id := by
    ext d S
    refine congrArg ULift.up (EnrichedFunctor.ext _ (fun _ => rfl) fun i j =>
      (Category.comp_id _).trans ((Category.assoc _ _ _).trans ?_))
    exact (congrArg (S.down.map i j ≫ ·) ((TopCat.toSSet.mapIso (homIso
      (balls n (S.down.obj i)) (balls n (S.down.obj j)))).inv_hom_id)).trans (Category.comp_id _)
  inv_hom_id := by
    ext d S
    refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j =>
      (Category.comp_id _).trans ((Category.assoc _ _ _).trans ?_)
    exact (congrArg (S.map i j ≫ ·)
      ((TopCat.toSSet.mapIso (homIso (S.obj i) (S.obj j))).hom_inv_id)).trans (Category.comp_id _)

/-- The functor underlying `ofDiscs n` does not change the little discs of a morphism. -/
theorem underlying_ofDiscs_map {p q : LittleDiscs n} (f : p ⟶ q) :
    (CoherentNerve.underlying (ofDiscs n)).map f =
      (homIso (balls n p.card) (balls n q.card)).inv f := by
  refine (CoherentNerve.underlying_map (ofDiscs n) f).trans
    ((OperadicNerve.Fam.homEquiv'_symm_eq _).trans ?_)
  rw [← (SimplicialCategory.homEquiv' p q).symm_apply_apply f, homEquiv'_symm_eq]
  rfl

/-- The isomorphism lies over the nerve of pointed finite sets. -/
theorem liftIso_hom_comp_proj (n : ℕ) :
    (liftIso n).hom ≫ OperadicNerve.proj _ _ = LittleDiscsOperad.liftProj.{1} n := by
  ext d ⟨S⟩
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j f => heq_of_eq ?_
  exact congrArg (OperadicNerve.Fam.indexFunctor _ _).map
    ((CoherentNerve.underlying_comp_map S (ofDiscs n) _).trans (underlying_ofDiscs_map _))

/-- The ∞-operad of little `n`-discs is equivalent to that of little `n`-cubes, over the nerve of
pointed finite sets. -/
theorem exists_isEquivalenceOver_littleCubes (n : ℕ) :
    ∃ e : LittleDiscsOperad.lift.{1} n ⟶ LittleCubesOperad.lift.{1} n,
      IsEquivalenceOver (LittleDiscsOperad.liftProj n) (LittleCubesOperad.liftProj n) e := by
  obtain ⟨e, he, g, hg, h₁, h₂⟩ := Checks.CubesAndDisks.exists_isEquivalenceOver_littleCubes n
  have hi : (liftIso n).inv ≫ LittleDiscsOperad.liftProj.{1} n = OperadicNerve.proj _ _ :=
    (Iso.inv_comp_eq _).2 (liftIso_hom_comp_proj n).symm
  have hinner : InnerFibration (LittleDiscsOperad.liftProj.{1} n) := by
    rw [← liftIso_hom_comp_proj]
    exact ⟨innerFibrations.comp_mem _ _ (innerFibrations.of_isIso _) h₁.1.mem⟩
  refine ⟨(liftIso n).hom ≫ e, by rw [Category.assoc, he, liftIso_hom_comp_proj],
    g ≫ (liftIso n).inv, by rw [Category.assoc, hi, hg], ?_, ?_⟩
  · have h := CatTransfer.areNaturallyEquivalentOver_comp_left (liftIso n).hom
      (CatTransfer.areNaturallyEquivalentOver_comp_right (liftIso n).inv hi h₁)
    simpa using h
  · simpa using h₂

end Published5.LittleDiscsSanity

end
