/-
Models after a 2–3 move.
-/
import Canon.ThreeDIndex.Invariance.Proofs.CellFlips.Models
import Canon.ThreeDIndex.Invariance.Proofs.CellFlips.Subdivide

/-!
# Systems after a 2–3 move

A substitution puts the three nodes round a segment in place of two nodes on a triangle, in all
translates, and takes the other nodes along.  When it respects mates, a development modelled on
the first system in which the two nodes are next to each other gives, after the move, a
development modelled on the second.

## Main definitions

* `SpineCalculus.CellFlips.Substitution`, `SpineCalculus.CellFlips.Substitution.IsValid`

## Main results

* `SpineCalculus.CellFlips.Substitution.IsValid.isNodeModel_development`
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra SpineCalculus.Filling
open scoped Classical

namespace SpineCalculus.CellFlips

variable {ι G : Type*} [DecidableEq ι] [Group G] [MulAction G ι]

/-- Two nodes on the triangle `base` with the apexes `pole`, the maps of the kept nodes and of
the sets of vertices of the three new ones. -/
structure Substitution (ι : Type*) where
  /-- The two nodes. -/
  old : Fin 2 → Node ι
  /-- Their apexes. -/
  pole : Fin 2 → ι
  /-- The common triangle. -/
  base : Finset ι
  /-- The node of a kept node. -/
  keep : Node ι → Node ι
  /-- The new node with given vertices. -/
  new : Finset ι → Node ι

namespace Substitution

variable (σ : Substitution ι)

/-- The vertices of the three nodes round the segment of the apexes. -/
def three : Finset (Finset ι) :=
  σ.base.image fun x => (insert (σ.pole 0) (insert (σ.pole 1) σ.base)).erase x

variable (G) in
/-- The node is no translate of the two. -/
def Kept (u : Node ι) : Prop := ∀ (g : G) j, moveNode g (σ.old j) ≠ u

variable (G) in
/-- The node `w` takes the place of `u` at the triangle `t`. -/
def Replaces (u : Node ι) (t : Finset ι) (w : Node ι) : Prop :=
  (σ.Kept G u ∧ w = σ.keep u) ∨ ∃ (g : G) (j : Fin 2), ∃ s ∈ σ.three,
    u = moveNode g (σ.old j) ∧ w = moveNode g (σ.new s) ∧ t ⊆ s.image (g • ·)

variable (G) in
/-- The substitution carries the system `ok, vs, R` to `ok', vs', R'`. -/
structure IsValid (ok : Node ι → Prop) (vs : Node ι → Finset ι)
    (R : Node ι → Node ι → Finset ι → Prop) (ok' : Node ι → Prop) (vs' : Node ι → Finset ι)
    (R' : Node ι → Node ι → Finset ι → Prop) : Prop where
  keep_ok : ∀ u, ok u → σ.Kept G u → ok' (σ.keep u) ∧ vs' (σ.keep u) = vs u
  keep_move : ∀ (g : G) u, ok u → σ.keep (moveNode g u) = moveNode g (σ.keep u)
  new_ok : ∀ s ∈ σ.three, ok' (σ.new s) ∧ vs' (σ.new s) = s
  cover : ∀ w, ok' w → (∃ u, ok u ∧ σ.Kept G u ∧ σ.keep u = w) ∨
    ∃ g : G, ∃ s ∈ σ.three, moveNode g (σ.new s) = w
  keep_injective : ∀ u u', ok u → ok u' → σ.Kept G u → σ.Kept G u' → σ.keep u = σ.keep u' → u = u'
  keep_ne : ∀ u (g : G), ∀ s ∈ σ.three, ok u → σ.Kept G u → σ.keep u ≠ moveNode g (σ.new s)
  new_injective : ∀ g g' : G, ∀ s ∈ σ.three, ∀ s' ∈ σ.three,
    moveNode g (σ.new s) = moveNode g' (σ.new s') → g = g' ∧ s = s'
  inner : ∀ s ∈ σ.three, ∀ s' ∈ σ.three, s ≠ s' → R' (σ.new s) (σ.new s') (s ∩ s')
  subst : ∀ u u' t, R u u' t → ∀ w w', σ.Replaces G u t w → σ.Replaces G u' t w' → R' w w' t

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} (B : Bipyramid T)

/-- The nodes of the tetrahedra after the move. -/
def subNode (D : Development T G ι) (node : T.Tet → Node ι) : B.NewTet → Node ι
  | .inl t => σ.keep (node t.1)
  | .inr k => σ.new (Finset.univ.image fun a => B.point D (Bipyramid.newName k a))

variable {σ B}
variable {ok : Node ι → Prop} {vs : Node ι → Finset ι} {R : Node ι → Node ι → Finset ι → Prop}
  {ok' : Node ι → Prop} {vs' : Node ι → Finset ι} {R' : Node ι → Node ι → Finset ι → Prop}
  {D : Development T G ι} {node : T.Tet → Node ι}
  (hp : Function.Injective (B.point D)) (hpole : σ.pole = ![B.point D 0, B.point D 4])
  (hbase : σ.base = {B.point D 1, B.point D 2, B.point D 3})

include hp in
/-- The vertices of a new tetrahedron are all points but one. -/
theorem image_newName (k : Fin 3) :
    (Finset.univ.image fun a => B.point D (Bipyramid.newName k a)) =
      (Finset.univ.image (B.point D)).erase (B.point D (missedNew k)) := by
  have h : ∀ k : Fin 3, Finset.univ.image (Bipyramid.newName k) =
      Finset.univ.erase (missedNew k) := by
    unfold Bipyramid.newName Bipyramid.newOrder
    decide +kernel
  rw [← Finset.image_erase hp, ← h, Finset.image_image]
  rfl

variable (hM : IsNodeModel D node ok vs R) (hold : ∀ j, node (B.tet j) = σ.old j)
include hM hold

/-- The tetrahedra that are not moved are kept. -/
theorem kept_node {t : T.Tet} (ht : t ∉ Set.range B.tet) : σ.Kept G (node t) := by
  intro g j he
  have := (hM.existsUnique (node t) (hM.ok_node t)).unique (y₁ := ((1 : G), t))
    (y₂ := (g, B.tet j)) (moveNode_one _) (by rw [hold]; exact he)
  exact ht ⟨j, (congrArg Prod.snd this).symm⟩

/-- The translate of a kept tetrahedron is kept. -/
theorem kept_move {t : T.Tet} (ht : t ∉ Set.range B.tet) (g : G) :
    σ.Kept G (moveNode g (node t)) := by
  intro g' j he
  refine kept_node hM hold ht (g⁻¹ * g') j ?_
  rw [moveNode_mul, he, ← moveNode_mul, inv_mul_cancel, moveNode_one]

omit hM hold

include hp hpole hbase

/-- The new tetrahedra have the sets of vertices of the substitution, each once. -/
theorem three_eq : σ.three = Finset.univ.image (fun k : Fin 3 =>
      Finset.univ.image fun a => B.point D (Bipyramid.newName k a)) ∧
    Function.Injective fun k : Fin 3 =>
      Finset.univ.image fun a => B.point D (Bipyramid.newName k a) := by
  have hm : (Finset.univ : Finset (Fin 3)).image missedNew = {1, 2, 3} := by decide
  have hall : insert (σ.pole 0) (insert (σ.pole 1) σ.base) = Finset.univ.image (B.point D) := by
    rw [hpole, hbase]
    ext x
    simp [Fin.exists_fin_succ, eq_comm]
    tauto
  refine ⟨?_, fun k l h => ?_⟩
  · simp only [three, hall, image_newName hp]
    rw [show σ.base = ((Finset.univ : Finset (Fin 3)).image missedNew).image (B.point D) by
      rw [hm, hbase]; simp [Finset.image_insert], Finset.image_image, Finset.image_image]
    rfl
  · simp only [image_newName hp] at h
    refine missedNew_injective (hp ?_)
    by_contra hne
    have : B.point D (missedNew k) ∈ (Finset.univ.image (B.point D)).erase
        (B.point D (missedNew k)) := h ▸ Finset.mem_erase.2
      ⟨hne, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    simp at this

variable (hσ : σ.IsValid G ok vs R ok' vs' R') (hR : IsNodeSystem G ok vs R)
  (hg : B.IsGauged D) (hT : ∀ t a, T.ideal t a)
include hσ hM hold

/-- The vertices of the nodes after the move. -/
theorem ok_subNode (t : B.NewTet) : ok' (σ.subNode B D node t) ∧
    vs' (σ.subNode B D node t) = Finset.univ.image (B.newVertex D t) := by
  rcases t with ⟨t, ht⟩ | k
  · obtain ⟨h1, h2⟩ := hσ.keep_ok _ (hM.ok_node t) (kept_node hM hold ht)
    exact ⟨h1, h2.trans (hM.verts t)⟩
  · exact hσ.new_ok _ ((three_eq hp hpole hbase).1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k))

include hR hg

/-- **After the move the development is modelled on the new system.** -/
theorem IsValid.isNodeModel_development :
    IsNodeModel (B.development hg hT) (σ.subNode B D node) ok' vs' R' := by
  obtain ⟨hthree, hinj3⟩ := three_eq hp hpole hbase
  have hmem : ∀ k, (Finset.univ.image fun a => B.point D (Bipyramid.newName k a)) ∈ σ.three :=
    fun k => hthree ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k)
  refine ⟨?_, fun t => (ok_subNode hp hpole hbase hM hold hσ t).1,
    fun t => (ok_subNode hp hpole hbase hM hold hσ t).2, ?_, ?_⟩
  · rintro (⟨t, ht⟩ | k)
    · exact hM.injective t
    · exact hp.comp (Fin.succAbove_right_injective.comp (Bipyramid.newOrder k).injective)
  · intro w hw
    rcases hσ.cover w hw with ⟨u, hu, hk, rfl⟩ | ⟨g, s, hs, rfl⟩
    · obtain ⟨⟨g, t⟩, ht, huniq⟩ := hM.existsUnique u hu
      simp only at ht
      subst ht
      have hnt : t ∉ Set.range B.tet := by
        rintro ⟨j, rfl⟩
        exact hk g j (by rw [hold])
      refine ⟨(g, .inl ⟨t, hnt⟩), (hσ.keep_move g _ (hM.ok_node t)).symm, ?_⟩
      rintro ⟨g', t' | k⟩ (he : moveNode g' _ = _)
      · have h' : moveNode g' (node t'.1) = moveNode g (node t) :=
          hσ.keep_injective _ _ (hR.ok_move g' _ (hM.ok_node _)).1 hu
            (kept_move hM hold t'.2 g') hk
            ((hσ.keep_move g' _ (hM.ok_node _)).trans he)
        have := huniq (g', t'.1) h'
        obtain ⟨rfl, h2⟩ := Prod.ext_iff.1 this
        exact Prod.ext rfl (congrArg Sum.inl (Subtype.ext h2))
      · exact absurd he.symm (hσ.keep_ne _ g' _ (hmem k) hu hk)
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 (hthree ▸ hs)
      refine ⟨(g, .inr k), rfl, ?_⟩
      rintro ⟨g', t' | k'⟩ (he : moveNode g' _ = _)
      · exact absurd ((hσ.keep_move g' _ (hM.ok_node _)).trans he)
          (hσ.keep_ne _ g _ (hmem k) (hR.ok_move g' _ (hM.ok_node _)).1
            (kept_move hM hold t'.2 g'))
      · obtain ⟨rfl, h2⟩ := hσ.new_injective g' g _ (hmem k') _ (hmem k) he
        exact Prod.ext rfl (congrArg Sum.inr (hinj3 h2))
  · intro t a
    obtain ⟨⟨z, b⟩, he⟩ := B.newSide.surjective (t, a)
    obtain rfl : (B.newSide (z, b)).1 = t := congrArg Prod.fst he
    obtain rfl : (B.newSide (z, b)).2 = a := congrArg Prod.snd he
    rw [show (B.subdivide hT).neighbourSide (B.newSide (z, b)).1 (B.newSide (z, b)).2 =
      B.newSide (z, !b) from (B.pattern_neighbourSide z b).1]
    rcases z with i | ⟨f, hf⟩
    · -- two new tetrahedra meet in the triangle of their common vertices
      have key : ∀ k l : Fin 3, k ≠ l →
          R' (σ.subNode B D node (.inr k)) (σ.subNode B D node (.inr l))
            ((Finset.univ.erase (Bipyramid.newPlace k (missedNew l))).image
              (B.newVertex D (.inr k))) := by
        intro k l hkl
        have h : ∀ k l : Fin 3, k ≠ l →
            (Finset.univ.erase (Bipyramid.newPlace k (missedNew l))).image (Bipyramid.newName k) =
              Finset.univ.image (Bipyramid.newName k) ∩
                Finset.univ.image (Bipyramid.newName l) := by
          unfold Bipyramid.newName Bipyramid.newPlace Bipyramid.newOrder
          decide +kernel
        have e : (Finset.univ.erase (Bipyramid.newPlace k (missedNew l))).image
            (B.newVertex D (.inr k)) =
            (Finset.univ.image fun a => B.point D (Bipyramid.newName k a)) ∩
              Finset.univ.image fun a => B.point D (Bipyramid.newName l a) := by
          show (Finset.univ.erase _).image (B.point D ∘ Bipyramid.newName k) =
            Finset.univ.image (B.point D ∘ _) ∩ Finset.univ.image (B.point D ∘ _)
          rw [← Finset.image_image, ← Finset.image_image, ← Finset.image_image,
            ← Finset.image_inter _ _ hp, h k l hkl]
        rw [e]
        exact hσ.inner _ (hmem k) _ (hmem l) (hinj3.ne hkl)
      have hone : ∀ b, B.faceDeck D (.inl i, b) = 1 := fun _ => rfl
      show R' _ (moveNode (B.faceDeck D (B.newSide.symm (B.newSide (.inl i, b)))) _) _
      rw [Equiv.symm_apply_apply, hone, moveNode_one]
      cases b
      · exact key i (i + 1) (Bipyramid.add_one_ne i)
      · exact key (i + 1) i (Bipyramid.add_one_ne i).symm
    · show R' _ (moveNode (B.faceDeck D (B.newSide.symm (B.newSide (.inr ⟨f, hf⟩, b)))) _)
        ((Finset.univ.erase (B.sideMap (T.side (f, b)) (T.side (f, b)).2)).image
          (B.newVertex D (B.sideTet (T.side (f, b)))))
      rw [Equiv.symm_apply_apply]
      set x := T.side (f, b)
      set y := T.side (f, !b)
      have hxy : T.neighbourSide x.1 x.2 = y := by
        cases b
        · exact T.neighbourSide_side_false f
        · exact T.neighbourSide_side_true f
      have htri : ∀ z : T.Tet × Fin 4, (∀ j, z.1 = B.tet j → ¬IsPole (B.label j z.2)) →
          (Finset.univ.erase (B.sideMap z z.2)).image (B.newVertex D (B.sideTet z)) =
            (Finset.univ.erase z.2).image (D.vertex z.1) := fun z hz => by
        have e : (Finset.univ.erase (B.sideMap z z.2)) =
            (Finset.univ.erase z.2).image (B.sideMap z) := by
          rw [Finset.image_erase (B.sideMap z).injective, Finset.image_univ_equiv]
        rw [e, Finset.image_image]
        exact Finset.image_congr fun v hv => (Function.comp_apply).trans
          (Bipyramid.newVertex_sideTet (D := D) hg hz (Finset.ne_of_mem_erase hv))
      -- the side and the moved side are replaced
      have hrep : ∀ (g : G) (z : T.Tet × Fin 4),
          (∀ j, z.1 = B.tet j → ¬IsPole (B.label j z.2)) →
          σ.Replaces G (moveNode g (node z.1))
            (((Finset.univ.erase z.2).image (D.vertex z.1)).image (g • ·))
            (moveNode g (σ.subNode B D node (B.sideTet z))) := by
        intro g z hz
        obtain ⟨t, a⟩ := z
        by_cases ht : t ∈ Set.range B.tet
        · obtain ⟨j, rfl⟩ := ht
          obtain hpl | ⟨k, hk⟩ := isPole_or_eq_missedNew (B.label j a)
          · exact absurd hpl (hz j rfl)
          obtain ⟨e1, e2⟩ := B.sideTet_tet hk
          refine .inr ⟨g, j, _, hmem k, by rw [hold], by rw [e1]; rfl, ?_⟩
          refine Finset.image_subset_image ?_
          rw [← htri _ hz, e1]
          exact Finset.image_subset_image (Finset.subset_univ _)
        · refine .inl ⟨kept_move hM hold ht g, ?_⟩
          rw [(B.sideTet_keep ht a).1, hσ.keep_move g _ (hM.ok_node t)]
          rfl
      have hx := Bipyramid.not_isPole_of_ne_innerFace (B := B) hf b
      have hy := Bipyramid.not_isPole_of_ne_innerFace (B := B) hf !b
      have hm := hM.mate x.1 x.2
      rw [hxy] at hm
      rw [htri x hx]
      refine hσ.subst _ _ _ hm _ _ ?_ ?_
      · have := hrep 1 x hx
        simp only [moveNode_one, one_smul, Finset.image_id'] at this
        exact this
      · have ht : ((Finset.univ.erase y.2).image (D.vertex y.1)).image (D.deck x.1 x.2 • ·) =
            (Finset.univ.erase x.2).image (D.vertex x.1) := by
          have e : Finset.univ.erase y.2 =
              (Finset.univ.erase x.2).image (T.gluingPerm x.1 x.2) := by
            rw [Finset.image_erase (T.gluingPerm x.1 x.2).injective, Finset.image_univ_equiv,
              T.gluingPerm_apply_self, hxy]
          rw [e, Finset.image_image, Finset.image_image]
          refine Finset.image_congr fun v hv => ?_
          have := D.vertex_neighbour x.1 x.2 v (Finset.ne_of_mem_erase hv)
          rwa [hxy] at this
        have := hrep (D.deck x.1 x.2) y hy
        rwa [ht] at this

end Substitution

end SpineCalculus.CellFlips

end
