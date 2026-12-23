/-
Isometries acting on the operad of little discs.
-/
import Canon.InfinityCat.LittleCubesAlgebras
import Canon.Lemmas.AlgebraicTopology.LittleDiskColimit
import Canon.Lemmas.InfinityCat.CoherentAdjunction

/-!
# Isometries acting on little discs

The simplicial category of operators of the little `n`-discs operad and its homotopy coherent
nerve, with the automorphisms that a linear isometry of `ℝ^n` gives by moving the discs.

## Main definitions

* `Published5.LittleDiscs n`: the topological category whose objects are the pointed sets `⟨p⟩`
  and whose morphisms from `⟨p⟩` to `⟨q⟩` embed some of `p` discs in `q` discs.
* `Published5.LittleDiscsOperad n`: its homotopy coherent nerve, the ∞-operad of little `n`-discs,
  with its structure map `Published5.LittleDiscsOperad.proj n`; `Published5.LittleDiscsOperad.lift`
  and `Published5.LittleDiscsOperad.liftProj` are the same in any universe.
* `Published5.LittleDiscs.moveFunctor g`: the action of a linear isometry `g` of `ℝ^n` on the
  simplicial category.
* `Published5.LittleDiscs.moveMap g`: the action of `g` on the ∞-operad.
-/

universe u

open CategoryTheory Simplicial Opposite Operad InfinityCat

noncomputable section

namespace Published5

/-- The objects of the category of operators of the little `n`-discs operad: the natural
numbers, `p` standing for the pointed set `⟨p⟩ = {*, 1, …, p}`, or for `p` discs. -/
def LittleDiscs (_n : ℕ) : Type := ℕ

namespace LittleDiscs

variable {n : ℕ}

/-- The number of discs that an object stands for. -/
abbrev card (p : LittleDiscs n) : ℕ := p

/-- The little discs in the unit disc of `ℝ^n`: the maps `v ↦ a v + b` from the unit disc to
itself with `a > 0`. -/
abbrev Disc (n : ℕ) : Type := LittleDisk (EuclideanSpace ℝ (Fin n))

/-- The identity of the unit disc as a little disc. -/
def Disc.id (n : ℕ) : Disc n where
  radius := 1
  centre := 0
  radius_pos := one_pos
  radius_add_norm_le := by rw [norm_zero, add_zero]
  radius_eq_one _ := rfl

theorem Disc.id_comp (d : Disc n) : (Disc.id n).comp d = d :=
  LittleDisk.ext (one_mul _) (by simp [LittleDisk.comp, Disc.id])

theorem Disc.comp_id (d : Disc n) : d.comp (Disc.id n) = d :=
  LittleDisk.ext (mul_one _) (by simp [LittleDisk.comp, Disc.id])

theorem Disc.comp_assoc (d e f : Disc n) : (d.comp e).comp f = d.comp (e.comp f) :=
  LittleDisk.ext (mul_assoc _ _ _) (by simp [LittleDisk.comp, mul_smul, smul_add, add_assoc])

theorem Disc.ball_comp_subset (d e : Disc n) :
    Metric.ball (d.comp e).centre (d.comp e).radius ⊆ Metric.ball d.centre d.radius := by
  refine Metric.ball_subset_ball' ?_
  have h := mul_le_mul_of_nonneg_left e.radius_add_norm_le d.radius_pos.le
  simp only [LittleDisk.comp, dist_eq_norm, add_sub_cancel_right, norm_smul,
    Real.norm_of_nonneg d.radius_pos.le]
  linarith

theorem Disc.apart_comp_comp (d : Disc n) {e e' : Disc n} (h : e.Apart e') :
    (d.comp e).Apart (d.comp e') := by
  rw [LittleDisk.apart_iff] at h ⊢
  simp only [LittleDisk.comp, add_sub_add_right_eq_sub, ← smul_sub, norm_smul,
    Real.norm_of_nonneg d.radius_pos.le, ← mul_add]
  exact mul_le_mul_of_nonneg_left h d.radius_pos.le

/-- What a morphism to `⟨q⟩` does with one disc of its source: it sends the disc to the base
point, `Sum.inl`, or it embeds it in the disc with the index `j` as the little disc `d`, written
`Sum.inr ⟨j, d⟩`. -/
abbrev Slot (q : LittleDiscs n) : Type :=
  PUnit.{1} ⊕ (Σ _ : Fin q.card, Disc n)

/-- The slots of `p` discs are *apart* if two different discs that are embedded in the same disc
do not overlap. -/
def IsApart {p q : LittleDiscs n} (f : Fin p.card → Slot q) : Prop :=
  ∀ (i i' : Fin p.card) (j : Fin q.card) (d d' : Disc n), i ≠ i' → f i = Sum.inr ⟨j, d⟩ →
    f i' = Sum.inr ⟨j, d'⟩ → d.Apart d'

/-- A slot in `⟨q⟩` followed by a morphism from `⟨q⟩` to `⟨r⟩`: the disc goes to the base point if
one of the two sends it there, and the two embeddings are composed otherwise. -/
def Slot.comp {q r : LittleDiscs n} (s : Slot q) (g : Fin q.card → Slot r) : Slot r :=
  Sum.elim Sum.inl (fun x => Sum.map id (Sigma.map id fun _ d => d.comp x.2) (g x.1)) s

theorem Slot.comp_eq_inr_iff {q r : LittleDiscs n} {s : Slot q} {g : Fin q.card → Slot r}
    {k : Fin r.card} {c : Disc n} : s.comp g = Sum.inr ⟨k, c⟩ ↔
      ∃ (j : Fin q.card) (e d : Disc n),
        s = Sum.inr ⟨j, e⟩ ∧ g j = Sum.inr ⟨k, d⟩ ∧ d.comp e = c := by
  rcases s with u | ⟨j, e⟩
  · simp [Slot.comp]
  · rcases hg : g j with u | ⟨k', d⟩ <;> simp [Slot.comp, hg, Sigma.map]

theorem Slot.id_comp {p q : LittleDiscs n} (f : Fin p.card → Slot q) (i : Fin p.card) :
    Slot.comp (Sum.inr ⟨i, Disc.id n⟩ : Slot p) f = f i := by
  rcases hf : f i with u | ⟨j, d⟩ <;> simp [Slot.comp, hf, Sigma.map, Disc.comp_id]

theorem Slot.comp_id {q : LittleDiscs n} (s : Slot q) :
    s.comp (fun j => (Sum.inr ⟨j, Disc.id n⟩ : Slot q)) = s := by
  rcases s with u | ⟨j, d⟩ <;> simp [Slot.comp, Sigma.map, Disc.id_comp]

theorem Slot.comp_assoc {o p q : LittleDiscs n} (s : Slot o) (f : Fin o.card → Slot p)
    (g : Fin p.card → Slot q) : (s.comp f).comp g = s.comp fun i => (f i).comp g := by
  rcases s with u | ⟨i, e⟩
  · rfl
  · rcases hf : f i with u | ⟨j, d⟩
    · simp [Slot.comp, hf]
    · rcases hg : g j with u | ⟨k, c⟩ <;>
        simp [Slot.comp, hf, hg, Sigma.map, Disc.comp_assoc]

theorem isApart_id (p : LittleDiscs n) :
    IsApart fun i : Fin p.card => (Sum.inr ⟨i, Disc.id n⟩ : Slot p) := by
  intro i i' j d d' hne h h'
  simp only [Sum.inr.injEq, Sigma.mk.injEq] at h h'
  exact absurd (h.1.trans h'.1.symm) hne

theorem IsApart.comp {p q r : LittleDiscs n} {f : Fin p.card → Slot q} {g : Fin q.card → Slot r}
    (hf : IsApart f) (hg : IsApart g) : IsApart fun i => (f i).comp g := by
  intro i i' k _ _ hne h h'
  obtain ⟨j, e, d, h₁, h₂, rfl⟩ := Slot.comp_eq_inr_iff.1 h
  obtain ⟨j', e', d', h₁', h₂', rfl⟩ := Slot.comp_eq_inr_iff.1 h'
  by_cases hj : j = j'
  · subst hj
    obtain rfl : d = d' := by simpa using h₂.symm.trans h₂'
    exact d.apart_comp_comp (hf i i' j e e' hne h₁ h₁')
  · exact (hg j j' k d d' hj h₂ h₂').mono (d.ball_comp_subset e) (d'.ball_comp_subset e')

/-- The category of operators of the little `n`-discs operad.  A morphism from `⟨p⟩` to `⟨q⟩`
sends each of `p` discs to the base point or embeds it in one of `q` discs, so that discs embedded
in the same disc do not overlap. -/
instance instCategory : Category.{0} (LittleDiscs n) where
  Hom p q := {f : Fin p.card → Slot q // IsApart f}
  id p := ⟨fun i => Sum.inr ⟨i, Disc.id n⟩, isApart_id p⟩
  comp f g := ⟨fun i => (f.1 i).comp g.1, f.2.comp g.2⟩
  id_comp f := Subtype.ext <| funext fun i => Slot.id_comp f.1 i
  comp_id f := Subtype.ext <| funext fun i => (f.1 i).comp_id
  assoc f g h := Subtype.ext <| funext fun i => (f.1 i).comp_assoc g.1 h.1

/-- The topology on the set of morphisms from `⟨p⟩` to `⟨q⟩`: that of a subspace of the product
over `p` discs of the disjoint unions of a point and `q` copies of the space of little discs,
which has the topology of radii and centres. -/
instance instTopologicalSpaceHom (p q : LittleDiscs n) : TopologicalSpace (p ⟶ q) :=
  instTopologicalSpaceSubtype

theorem continuous_slot {p q : LittleDiscs n} (i : Fin p.card) :
    Continuous fun f : p ⟶ q => f.1 i :=
  (continuous_apply i).comp continuous_subtype_val

theorem Slot.continuous_comp {q r : LittleDiscs n} :
    Continuous fun x : (Fin q.card → Slot r) × Slot q => x.2.comp x.1 := by
  refine ProdSumDom.continuous_prod_sum (continuous_inl.comp continuous_snd)
    (ProdSumDom.continuous_prod_sigma fun j => ?_)
  have h : Continuous fun x : Disc n × Slot r =>
      (Sum.map id (Sigma.map id fun _ d => d.comp x.1) x.2 : Slot r) :=
    ProdSumDom.continuous_prod_sum (continuous_inl.comp continuous_snd)
      (ProdSumDom.continuous_prod_sigma fun k => continuous_inr.comp (continuous_sigmaMk.comp
        (LittleDisk.continuous_comp.comp continuous_swap)))
  exact h.comp (continuous_snd.prodMk ((continuous_apply j).comp continuous_fst))

theorem continuous_comp (p q r : LittleDiscs n) :
    Continuous fun x : (p ⟶ q) × (q ⟶ r) => x.1 ≫ x.2 := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  exact Slot.continuous_comp.comp ((continuous_subtype_val.comp continuous_snd).prodMk
    ((continuous_slot i).comp continuous_fst))

/-- The category of operators of the little `n`-discs operad is enriched in topological spaces:
the morphisms between two objects form a space and composition is continuous. -/
instance instEnrichedOrdinaryCategory : EnrichedOrdinaryCategory TopCat.{0} (LittleDiscs n) where
  Hom p q := TopCat.of (p ⟶ q)
  id p := TopCat.ofHom ⟨fun _ => 𝟙 p, continuous_const⟩
  comp p q r := TopCat.ofHom ⟨fun x => x.1 ≫ x.2, continuous_comp p q r⟩
  id_comp p q := by ext f; exact Category.id_comp (f : p ⟶ q)
  comp_id p q := by ext f; exact Category.comp_id (f : p ⟶ q)
  assoc o p q r := by ext f; exact Category.assoc (f.1 : o ⟶ p) f.2.1 f.2.2
  homEquiv {p q} :=
    { toFun := fun f => TopCat.ofHom ⟨fun _ => f, continuous_const⟩
      invFun := fun g => g PUnit.unit
      left_inv := fun f => rfl
      right_inv := fun g => by ext; rfl }
  homEquiv_id p := rfl
  homEquiv_comp f g := rfl

/-- The simplicial category of operators of the little `n`-discs operad: the simplicial set of
morphisms between two objects is the singular simplicial set of their space of morphisms. -/
instance instSimplicialCategory : SimplicialCategory (LittleDiscs n) :=
  TransportEnrichment.enrichedOrdinaryCategory (C := LittleDiscs n) TopCat.toSSet
    SingularUnit.unitHomEquiv (fun _ _ => rfl)

/-- The index of the disc in which a disc is embedded, or `none` if it is sent to the base
point. -/
def Slot.index {q : LittleDiscs n} : Slot q → Option (Fin q.card) :=
  Sum.elim (fun _ => none) fun x => some x.1

theorem Slot.index_comp {q r : LittleDiscs n} (s : Slot q) (g : Fin q.card → Slot r) :
    (s.comp g).index = s.index.bind fun j => (g j).index := by
  rcases s with u | ⟨j, e⟩
  · rfl
  · rcases hg : g j with u | ⟨k, d⟩ <;> simp [Slot.comp, Slot.index, hg, Sigma.map]

theorem Slot.index_eq_of_continuous {q : LittleDiscs n} {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] {f : X → Slot q} (hf : Continuous f) (x y : X) :
    (f x).index = (f y).index := by
  let _ : TopologicalSpace (Option (Fin q.card)) := ⊥
  have : DiscreteTopology (Option (Fin q.card)) := ⟨rfl⟩
  have h : Continuous (Slot.index : Slot q → Option (Fin q.card)) :=
    continuous_sum_dom.2 ⟨continuous_const, continuous_sigma fun j => by
      change Continuous fun _ => some j
      exact continuous_const⟩
  exact ((IsLocallyConstant.iff_continuous _).2 (h.comp hf)).apply_eq_of_preconnectedSpace x y

/-- The functor from the category of operators of the little `n`-discs operad to pointed finite
sets that sends `⟨p⟩` to `⟨p⟩` and a morphism to its map of pointed sets. -/
def indexFunctor (n : ℕ) : LittleDiscs n ⥤ FinPtd.{0} where
  obj p := FinPtd.of p.card
  map f := fun i => (f.1 i).index
  map_id _ := rfl
  map_comp f g := funext fun i => (f.1 i).index_comp g.1

theorem homEquiv'_symm_eq {p q : LittleDiscs n} (s : (SimplicialCategory.sHom p q) _⦋0⦌) :
    (SimplicialCategory.homEquiv' p q).symm s = TopCat.toSSetObj₀Equiv s := by
  refine (SimplicialCategory.homEquiv' p q).symm_apply_eq.2 ?_
  have hs : (Functor.LaxMonoidal.ε TopCat.toSSet).app _ PUnit.unit =
      TopCat.toSSetObj₀Equiv.symm PUnit.unit :=
    TopCat.toSSetObj₀Equiv.injective (Subsingleton.elim (α := PUnit) _ _)
  change _ = (TopCat.toSSet.map (eHomEquiv TopCat (TopCat.toSSetObj₀Equiv s : p ⟶ q))).app _
    ((Functor.LaxMonoidal.ε TopCat.toSSet).app _ PUnit.unit)
  rw [hs]
  exact (TopCat.toSSetObj₀Equiv.symm_apply_apply s).symm

theorem isConstantOnEdges_indexFunctor (n : ℕ) :
    CoherentNerve.IsConstantOnEdges (indexFunctor n) := by
  intro p q e
  rw [homEquiv'_symm_eq, homEquiv'_symm_eq]
  have : PreconnectedSpace (stdSimplex ℝ (Fin 2)) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_stdSimplex ℝ (Fin 2)).isPreconnected
  exact funext fun i => Slot.index_eq_of_continuous ((continuous_slot (p := p) (q := q) i).comp
    (TopCat.toSSetObjEquiv (TopCat.of (p ⟶ q)) (op ⦋1⦌) e).continuous) _ _

end LittleDiscs

/-- The ∞-operad of little `n`-discs: the homotopy coherent nerve of the simplicial category of
operators of the little `n`-discs operad.

The objects of this category are the pointed sets `⟨p⟩ = {*, 1, …, p}`, for the natural numbers
`p`.  A morphism from `⟨p⟩` to `⟨q⟩` is a map of pointed sets `α` together with, for every `i` with
`α i = j ≠ *`, an embedding `v ↦ a v + b` of the unit disc of `ℝ^n` in the unit disc with the index
`j`, where `a > 0`; the images for different `i` with the same `j` do not overlap.  The simplicial
sets of morphisms are the singular simplicial sets of the spaces of morphisms, with the topology
of the numbers `a` and the vectors `b`.

See more: lurie-ha p.758
See more: lurie-classification-tft-cobordism-hypothesis p.89
Convention: the operad of little discs is given as in Higher Algebra, Definition 5.1.0.2, with discs in place of cubes: by its category of operators, which may send discs to the base point. -/
def LittleDiscsOperad (n : ℕ) : SSet.{0} :=
  SimplicialNerve (LittleDiscs n)

namespace LittleDiscsOperad

/-- The structure map of the ∞-operad of little `n`-discs: the map to the nerve of pointed finite
sets that sends the vertex of `⟨p⟩` to `⟨p⟩` and the edge of a morphism to its map of pointed
sets. -/
def proj (n : ℕ) : LittleDiscsOperad n ⟶ NFin.{0} where
  app d := ↾fun S =>
    CoherentNerve.toNerveApp (LittleDiscs.isConstantOnEdges_indexFunctor n) d.unop.len S
  naturality d d' g := by
    ext S
    exact CoherentNerve.toNerveApp_naturality (LittleDiscs.isConstantOnEdges_indexFunctor n)
      g.unop S

/-- The ∞-operad of little `n`-discs in the universe `u`: its simplices are those of
`Published5.LittleDiscsOperad n`. -/
def lift (n : ℕ) : SSet.{u} :=
  SSet.uliftFunctor.{u, 0}.obj (LittleDiscsOperad n)

/-- The structure map of the ∞-operad of little `n`-discs in the universe `u`. -/
def liftProj (n : ℕ) : lift.{u} n ⟶ NFin.{u} where
  app _ := ↾fun x => ((proj n).app _ x.down ⋙ LittleCubesOperad.liftFinPtd :
    ComposableArrows FinPtd.{u} _)
  naturality _ _ f := by
    ext x
    exact congrArg (fun y => (y ⋙ LittleCubesOperad.liftFinPtd : ComposableArrows FinPtd.{u} _))
      ((proj n).naturality_apply f x.down)

end LittleDiscsOperad

namespace LittleDiscs

variable {n : ℕ} (g : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))

/-- The little disc `v ↦ a v + b` moved by a linear isometry `g` of `ℝ^n`: the little disc
`v ↦ a v + g b`, with the same radius and the moved centre. -/
def Disc.move (d : Disc n) : Disc n where
  radius := d.radius
  centre := g d.centre
  radius_pos := d.radius_pos
  radius_add_norm_le := by rw [g.norm_map]; exact d.radius_add_norm_le
  radius_eq_one := d.radius_eq_one

theorem Disc.move_id : Disc.move g (Disc.id n) = Disc.id n :=
  LittleDisk.ext rfl (map_zero g)

theorem Disc.move_comp (d e : Disc n) :
    Disc.move g (d.comp e) = (Disc.move g d).comp (Disc.move g e) :=
  LittleDisk.ext rfl (by simp [LittleDisk.comp, Disc.move])

theorem Disc.apart_move {d e : Disc n} (h : d.Apart e) :
    (Disc.move g d).Apart (Disc.move g e) := by
  rw [LittleDisk.apart_iff] at h ⊢
  simpa only [Disc.move, ← map_sub, g.norm_map] using h

theorem Disc.continuous_move : Continuous (Disc.move g) :=
  LittleDisk.continuous_iff.2
    ⟨LittleDisk.continuous_radius, g.continuous.comp LittleDisk.continuous_centre⟩

/-- A slot with its little disc moved by a linear isometry. -/
def Slot.move {q : LittleDiscs n} : Slot q → Slot q :=
  Sum.map id (Sigma.map id fun _ => Disc.move g)

theorem Slot.move_comp {q r : LittleDiscs n} (s : Slot q) (f : Fin q.card → Slot r) :
    (s.comp f).move g = (s.move g).comp fun j => (f j).move g := by
  rcases s with u | ⟨j, e⟩
  · rfl
  · rcases hf : f j with u | ⟨k, d⟩ <;> simp [Slot.comp, Slot.move, hf, Sigma.map, Disc.move_comp]

theorem Slot.move_eq_inr_iff {q : LittleDiscs n} {s : Slot q} {j : Fin q.card} {d : Disc n} :
    s.move g = Sum.inr ⟨j, d⟩ ↔ ∃ e, s = Sum.inr ⟨j, e⟩ ∧ Disc.move g e = d := by
  rcases s with u | ⟨k, e⟩ <;> simp [Slot.move, Sigma.map]

theorem IsApart.move {p q : LittleDiscs n} {f : Fin p.card → Slot q} (hf : IsApart f) :
    IsApart fun i => (f i).move g := by
  intro i i' j _ _ hne h h'
  obtain ⟨e, he, rfl⟩ := (Slot.move_eq_inr_iff g).1 h
  obtain ⟨e', he', rfl⟩ := (Slot.move_eq_inr_iff g).1 h'
  exact Disc.apart_move g (hf i i' j e e' hne he he')

/-- A morphism with all its little discs moved by a linear isometry. -/
def moveHom {p q : LittleDiscs n} (f : p ⟶ q) : p ⟶ q :=
  ⟨fun i => (f.1 i).move g, f.2.move g⟩

theorem moveHom_id (p : LittleDiscs n) : moveHom g (𝟙 p) = 𝟙 p :=
  Subtype.ext <| funext fun i =>
    congrArg (fun d => (Sum.inr ⟨i, d⟩ : Slot p)) (Disc.move_id g)

theorem moveHom_comp {p q r : LittleDiscs n} (f : p ⟶ q) (f' : q ⟶ r) :
    moveHom g (f ≫ f') = moveHom g f ≫ moveHom g f' :=
  Subtype.ext <| funext fun i => (f.1 i).move_comp g f'.1

theorem continuous_moveHom (p q : LittleDiscs n) :
    Continuous (moveHom g : (p ⟶ q) → (p ⟶ q)) := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  have h : Continuous (Slot.move g : Slot q → Slot q) :=
    continuous_id.sumMap (Continuous.sigma_map fun _ => Disc.continuous_move g)
  exact h.comp (continuous_slot i)

/-- The action of a linear isometry `g` of `ℝ^n` on the simplicial category of operators of the
little `n`-discs operad.  It fixes the objects `⟨p⟩`, and it replaces every embedding of a disc
by its conjugate under `g`: `v ↦ a v + b` becomes `v ↦ a v + g b`, so the radii stay and `g` moves
the centres.  On the simplicial sets of morphisms it is the map induced by this continuous map on
the spaces of morphisms.

See more: lurie-classification-tft-cobordism-hypothesis p.89
See more: lurie-ha p.863
Convention: the automorphism that Higher Algebra, Construction 5.2.5.18, writes for little cubes and one reflection, here for little discs and every linear isometry. -/
def moveFunctor : EnrichedFunctor SSet.{0} (LittleDiscs n) (LittleDiscs n) where
  obj p := p
  map p q := TopCat.toSSet.map (TopCat.ofHom ⟨moveHom g, continuous_moveHom g p q⟩)
  map_id p := by
    refine (Category.assoc _ _ _).trans ?_
    rw [← Functor.map_comp]
    congr 2
    ext
    exact moveHom_id g p
  map_comp p q r := by
    refine (Category.assoc _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _)
    rw [Functor.LaxMonoidal.μ_natural]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 2
    ext x
    exact moveHom_comp g x.1 x.2

/-- The action of a linear isometry `g` of `ℝ^n` on the ∞-operad of little `n`-discs: the map of
homotopy coherent nerves induced by the action of `g` on the simplicial category of operators.

See more: lurie-classification-tft-cobordism-hypothesis p.89
See more: lurie-ha p.863
Convention: the map `rev` of Higher Algebra, Construction 5.2.5.18, is written there for little cubes and one reflection; here it is for little discs and every linear isometry. -/
def moveMap : LittleDiscsOperad n ⟶ LittleDiscsOperad n :=
  CoherentNerve.mapOfEnriched (moveFunctor g)

theorem moveHom_trans (h : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {p q : LittleDiscs n} (f : p ⟶ q) : moveHom (g.trans h) f = moveHom h (moveHom g f) :=
  Subtype.ext <| funext fun i => by
    change Slot.move _ (f.1 i) = Slot.move h (Slot.move g (f.1 i))
    rcases f.1 i with u | ⟨j, d⟩ <;> rfl

theorem moveHom_refl {p q : LittleDiscs n} (f : p ⟶ q) : moveHom (.refl ℝ _) f = f :=
  Subtype.ext <| funext fun i => by
    change Slot.move _ (f.1 i) = f.1 i
    rcases f.1 i with u | ⟨j, d⟩ <;> rfl

theorem moveFunctor_trans (h : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    moveFunctor (g.trans h) = (moveFunctor g).comp SSet (moveFunctor h) :=
  EnrichedFunctor.ext SSet (fun _ => rfl) fun p q => by
    refine (Category.comp_id _).trans ((congrArg TopCat.toSSet.map ?_).trans
      (TopCat.toSSet.map_comp (TopCat.ofHom ⟨moveHom g, continuous_moveHom g p q⟩)
        (TopCat.ofHom ⟨moveHom h, continuous_moveHom h p q⟩)))
    ext f
    exact moveHom_trans g h f

theorem moveFunctor_refl :
    moveFunctor (.refl ℝ (EuclideanSpace ℝ (Fin n))) = EnrichedFunctor.id SSet (LittleDiscs n) :=
  EnrichedFunctor.ext SSet (fun _ => rfl) fun p q => by
    refine (Category.comp_id _).trans ((congrArg TopCat.toSSet.map ?_).trans
      (TopCat.toSSet.map_id (TopCat.of (p ⟶ q))))
    ext f
    exact moveHom_refl f

theorem moveMap_trans (h : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    moveMap (g.trans h) = moveMap g ≫ moveMap h :=
  (congrArg CoherentNerve.mapOfEnriched (moveFunctor_trans g h)).trans
    (CoherentNerve.mapOfEnriched_comp _ _)

theorem moveMap_refl :
    moveMap (.refl ℝ (EuclideanSpace ℝ (Fin n))) = 𝟙 (LittleDiscsOperad n) :=
  (congrArg CoherentNerve.mapOfEnriched moveFunctor_refl).trans CoherentNerve.mapOfEnriched_id

/-- The action of a linear isometry on the ∞-operad of little discs is an automorphism, with the
action of the inverse as its inverse. -/
def moveIso : LittleDiscsOperad n ≅ LittleDiscsOperad n where
  hom := moveMap g
  inv := moveMap g.symm
  hom_inv_id := by rw [← moveMap_trans, g.self_trans_symm, moveMap_refl]
  inv_hom_id := by rw [← moveMap_trans, g.symm_trans_self, moveMap_refl]

theorem underlying_moveFunctor_map {p q : LittleDiscs n} (f : p ⟶ q) :
    (CoherentNerve.underlying (moveFunctor g)).map f = moveHom g f := by
  refine (CoherentNerve.underlying_map (moveFunctor g) f).trans
    ((homEquiv'_symm_eq (p := p) (q := q) _).trans ?_)
  rw [← (SimplicialCategory.homEquiv' p q).symm_apply_apply f, homEquiv'_symm_eq]
  rfl

theorem indexFunctor_map_moveHom {p q : LittleDiscs n} (f : p ⟶ q) :
    (indexFunctor n).map (moveHom g f) = (indexFunctor n).map f := funext fun i => by
  change Slot.index (Slot.move g (f.1 i)) = Slot.index (f.1 i)
  rcases f.1 i with u | ⟨j, d⟩ <;> rfl

theorem toNerveApp_comp_moveFunctor (m : ℕ) (S : EnrichedFunctor SSet.{0}
      (SimplicialThickening (ULift.{0} (Fin (m + 1)))) (LittleDiscs n)) :
    CoherentNerve.toNerveApp (isConstantOnEdges_indexFunctor n) m (S.comp SSet (moveFunctor g)) =
      CoherentNerve.toNerveApp (isConstantOnEdges_indexFunctor n) m S := by
  unfold CoherentNerve.toNerveApp
  congr 1
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j f => heq_of_eq ?_
  exact (congrArg (indexFunctor n).map ((CoherentNerve.underlying_comp_map S (moveFunctor g)
    _).trans (underlying_moveFunctor_map g _))).trans (indexFunctor_map_moveHom g _)

theorem moveMap_comp_proj : moveMap g ≫ LittleDiscsOperad.proj n = LittleDiscsOperad.proj n := by
  ext d S
  exact toNerveApp_comp_moveFunctor g d.unop.len S

end LittleDiscs

end Published5
