/-
Triangulated 3-manifolds as glued tetrahedra.
-/
import Canon.Topology.ThreeManifold.Moise.Proofs.Smoothing.Weights
import Canon.Lemmas.TuraevViro.GluedTetrahedra
import Canon.QuantumHyperbolic.DTriangulation
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Triangulations by barycentric weights as glued tetrahedra

A 3-manifold with barycentric weights and vertex maps is glued from the tetrahedra of the
triangulation, each with its vertices in increasing order, as soon as every triangle is on exactly
two of them and any two tetrahedra at a common vertex or edge are joined by a chain of tetrahedra
through triangles at it.

## Main result

* `QuantumHyperbolic.exists_gluedTetrahedra_of_cover`, `QuantumHyperbolic.exists_gluedTetrahedra`.
-/

noncomputable section

open Set TuraevViro Manifold3

namespace QuantumHyperbolic

variable {T : Finset (Finset ℕ)}

/-- The vertices of a tetrahedron in increasing order. -/
private def vtx (h4 : ∀ t ∈ T, t.card = 4) (t : ↥T) : Fin 4 ↪o ℕ :=
  t.1.orderEmbOfFin (h4 _ t.2)

/-- The triangles of the tetrahedra. -/
private def triangles (T : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  T.biUnion fun t => t.image t.erase

section Gluing

variable (h4 : ∀ t ∈ T, t.card = 4)

/-- The listed vertices are those of the tetrahedron. -/
private theorem image_vtx (t : ↥T) : Finset.univ.image (vtx h4 t) = t.1 :=
  Finset.image_orderEmbOfFin_univ _ _

/-- A listed vertex lies in its tetrahedron. -/
private theorem vtx_mem (t : ↥T) (a : Fin 4) : vtx h4 t a ∈ t.1 :=
  Finset.orderEmbOfFin_mem _ _ a

/-- Every vertex of a tetrahedron is listed. -/
private theorem exists_vtx_eq (t : ↥T) {u : ℕ} (hu : u ∈ t.1) : ∃ a, vtx h4 t a = u := by
  rw [← image_vtx h4 t] at hu
  simpa using hu

include h4 in
/-- A triangle of the tetrahedra has three vertices. -/
private theorem card_triangle {σ : Finset ℕ} (hσ : σ ∈ triangles T) : σ.card = 3 := by
  obtain ⟨t, ht, u, hu, rfl⟩ := by simpa [triangles] using hσ
  rw [Finset.card_erase_of_mem hu, h4 t ht]

/-- A three-element subset of a tetrahedron leaves out one listed vertex. -/
private theorem exists_eq_erase_vtx {σ : Finset ℕ} (t : ↥T) (h3 : σ.card = 3) (hσ : σ ⊆ t.1) :
    ∃ a, σ = t.1.erase (vtx h4 t a) := by
  obtain ⟨u, hut, hus⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show σ.card < t.1.card by rw [h3, h4 _ t.2]; norm_num)
  obtain ⟨a, rfl⟩ := exists_vtx_eq h4 t hut
  refine ⟨a, Finset.eq_of_subset_of_card_le (Finset.subset_erase.2 ⟨hσ, hus⟩) ?_⟩
  rw [Finset.card_erase_of_mem hut, h4 _ t.2, h3]

/-- The pairing of the sides of the tetrahedra and the gluing of their vertices. -/
private theorem exists_gluing
    (htri : ∀ t ∈ T, ∀ a ∈ t, (T.filter fun s => t.erase a ⊆ s).card = 2) :
    ∃ (side : ↥(triangles T) × Bool ≃ ↥T × Fin 4) (π : ↥(triangles T) → Equiv.Perm (Fin 4)),
      (∀ f b, f.1 = (side (f, b)).1.1.erase (vtx h4 (side (f, b)).1 (side (f, b)).2)) ∧
      (∀ f, π f (side (f, false)).2 = (side (f, true)).2) ∧
      ∀ f b, b ≠ (side (f, false)).2 →
        vtx h4 (side (f, true)).1 (π f b) = vtx h4 (side (f, false)).1 b := by
  classical
  have hpair : ∀ σ : ↥(triangles T), ∃ pick : Bool → ↥T, Function.Injective pick ∧
      ∀ t : ↥T, σ.1 ⊆ t.1 ↔ ∃ b, pick b = t := by
    rintro ⟨σ, hσ⟩
    obtain ⟨t, ht, u, hu, rfl⟩ := by simpa [triangles] using hσ
    obtain ⟨x, y, hxy, he⟩ := Finset.card_eq_two.1 (htri t ht u hu)
    have hmem : ∀ s, s ∈ T ∧ t.erase u ⊆ s ↔ s = x ∨ s = y := fun s => by
      simpa using Finset.ext_iff.1 he s
    refine ⟨fun b => cond b ⟨y, ((hmem y).2 (Or.inr rfl)).1⟩ ⟨x, ((hmem x).2 (Or.inl rfl)).1⟩,
      ?_, fun s => ⟨fun hs => ?_, ?_⟩⟩
    · intro b b' h
      cases b <;> cases b' <;>
        simp only [cond_true, cond_false, Subtype.mk.injEq] at h <;>
        first | rfl | exact absurd h hxy | exact absurd h.symm hxy
    · rcases (hmem s.1).1 ⟨s.2, hs⟩ with h | h
      · exact ⟨false, Subtype.ext h.symm⟩
      · exact ⟨true, Subtype.ext h.symm⟩
    · rintro ⟨b, rfl⟩
      cases b
      · exact ((hmem x).2 (Or.inl rfl)).2
      · exact ((hmem y).2 (Or.inr rfl)).2
  choose pick hinj hpick using hpair
  choose apex hapex using fun (σ : ↥(triangles T)) (b : Bool) =>
    exists_eq_erase_vtx h4 (pick σ b) (card_triangle h4 σ.2) ((hpick σ _).2 ⟨b, rfl⟩)
  let side : ↥(triangles T) × Bool → ↥T × Fin 4 := fun p => (pick p.1 p.2, apex p.1 p.2)
  have hside : Function.Bijective side := by
    constructor
    · rintro ⟨σ, b⟩ ⟨σ', b'⟩ h
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      simp only at h1 h2
      obtain rfl : σ = σ' := Subtype.ext (by rw [hapex σ b, hapex σ' b', h1, h2])
      rw [hinj σ h1]
    · rintro ⟨t, a⟩
      let σ : ↥(triangles T) := ⟨t.1.erase (vtx h4 t a), by
        simp only [triangles, Finset.mem_biUnion, Finset.mem_image]
        exact ⟨t, t.2, _, vtx_mem h4 t a, rfl⟩⟩
      obtain ⟨b, hb⟩ := (hpick σ t).1 (Finset.erase_subset _ _)
      refine ⟨(σ, b), Prod.ext hb ((vtx h4 t).injective ?_)⟩
      have h := hapex σ b
      rw [hb] at h
      exact ((Finset.erase_inj _ (vtx_mem h4 t a)).1 h).symm
  have hperm : ∀ f, ∃ π : Equiv.Perm (Fin 4), π (apex f false) = apex f true ∧
      ∀ b, b ≠ apex f false → vtx h4 (pick f true) (π b) = vtx h4 (pick f false) b := by
    intro f
    have hmem : ∀ b, b ≠ apex f false → vtx h4 (pick f false) b ∈ f.1 := fun b hb => by
      rw [hapex f false]
      exact Finset.mem_erase.2 ⟨(vtx h4 _).injective.ne hb, vtx_mem h4 _ b⟩
    have hex : ∀ b, ∃ c, (b = apex f false → c = apex f true) ∧ (b ≠ apex f false →
        c ≠ apex f true ∧ vtx h4 (pick f true) c = vtx h4 (pick f false) b) := by
      intro b
      rcases eq_or_ne b (apex f false) with hb | hb
      · exact ⟨apex f true, fun _ => rfl, fun h => absurd hb h⟩
      · have h := hmem b hb
        rw [hapex f true, Finset.mem_erase] at h
        obtain ⟨c, hc⟩ := exists_vtx_eq h4 _ h.2
        exact ⟨c, fun h' => absurd h' hb, fun _ => ⟨fun e => h.1 (by rw [← hc, e]), hc⟩⟩
    choose g hg hg' using hex
    have hgi : Function.Injective g := by
      intro b b' h
      rcases eq_or_ne b (apex f false) with hb | hb <;>
        rcases eq_or_ne b' (apex f false) with hb' | hb'
      · rw [hb, hb']
      · exact absurd (h.symm.trans (hg b hb)) (hg' b' hb').1
      · exact absurd (h.trans (hg b' hb')) (hg' b hb).1
      · exact (vtx h4 _).injective ((hg' b hb).2.symm.trans (h ▸ (hg' b' hb').2))
    exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.1 hgi), hg _ rfl,
      fun b hb => (hg' b hb).2⟩
  choose π hπ hπ' using hperm
  exact ⟨Equiv.ofBijective side hside, π, hapex, hπ, hπ'⟩

variable {side : ↥(triangles T) × Bool ≃ ↥T × Fin 4}
  (hside : ∀ f b, f.1 = (side (f, b)).1.1.erase (vtx h4 (side (f, b)).1 (side (f, b)).2))

include hside

/-- A triangle lies in the tetrahedron on either of its sides. -/
private theorem subset_side (f : ↥(triangles T)) (b : Bool) : f.1 ⊆ (side (f, b)).1.1 :=
  (hside f b).subset.trans (Finset.erase_subset _ _)

/-- Data attached to the tetrahedra at a simplex which agrees across the triangles at it agrees
on all of them, if they are joined by chains. -/
private theorem eq_of_chain {c : Finset ℕ} {β : Type*} (F : ∀ t : ↥T, c ⊆ t.1 → β)
    (hF : ∀ f (h0 : c ⊆ (side (f, false)).1.1) (h1 : c ⊆ (side (f, true)).1.1), c ⊆ f.1 →
      F _ h0 = F _ h1) {t t' : ↥T} (ht : c ⊆ t.1) (ht' : c ⊆ t'.1)
    (hch : Relation.ReflTransGen
      (fun s s' => s ∈ T ∧ s' ∈ T ∧ c ⊆ s ∩ s' ∧ 3 ≤ (s ∩ s').card) t.1 t'.1) :
    F t ht = F t' ht' := by
  suffices H : ∀ x, Relation.ReflTransGen
      (fun s s' => s ∈ T ∧ s' ∈ T ∧ c ⊆ s ∩ s' ∧ 3 ≤ (s ∩ s').card) t.1 x →
      ∀ (hx : x ∈ T) (hcx : c ⊆ x), F t ht = F ⟨x, hx⟩ hcx from H t'.1 hch t'.2 ht'
  intro x hx
  induction hx with
  | refl => exact fun _ _ => rfl
  | @tail s s' _ hstep ih =>
    intro hs' hcs'
    obtain ⟨hs, -, hcss, hcard⟩ := hstep
    rw [ih hs (hcss.trans Finset.inter_subset_left)]
    rcases eq_or_ne s s' with rfl | hne
    · rfl
    have h3 : (s ∩ s').card = 3 := by
      refine le_antisymm (Nat.lt_succ_iff.1 ?_) hcard
      refine lt_of_le_of_ne ((Finset.card_le_card Finset.inter_subset_left).trans (h4 s hs).le)
        fun he => hne ?_
      exact (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (h4 s hs ▸ he.ge)).symm.trans
        (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (h4 s' hs' ▸ he.ge))
    obtain ⟨a, ha⟩ := exists_eq_erase_vtx h4 ⟨s, hs⟩ h3 Finset.inter_subset_left
    obtain ⟨a', ha'⟩ := exists_eq_erase_vtx h4 ⟨s', hs'⟩ h3 Finset.inter_subset_right
    obtain ⟨⟨f, b⟩, hb⟩ := side.surjective (⟨s, hs⟩, a)
    obtain ⟨⟨f', b'⟩, hb'⟩ := side.surjective (⟨s', hs'⟩, a')
    have hf : f.1 = s ∩ s' := by rw [hside f b, hb, ← ha]
    obtain rfl : f = f' := Subtype.ext (hf.trans (by rw [hside f' b', hb', ← ha']))
    have hsb : (side (f, b)).1 = ⟨s, hs⟩ := congrArg Prod.fst hb
    have hsb' : (side (f, b')).1 = ⟨s', hs'⟩ := congrArg Prod.fst hb'
    have hcf : c ⊆ f.1 := hf ▸ hcss
    have key := hF f (hcf.trans (subset_side h4 hside f false))
      (hcf.trans (subset_side h4 hside f true)) hcf
    have congrF : ∀ (u u' : ↥T) (h : c ⊆ u.1) (h' : c ⊆ u'.1), u = u' → F u h = F u' h' := by
      rintro u u' h h' rfl
      rfl
    cases b <;> cases b'
    · exact absurd (congrArg Subtype.val (hsb.symm.trans hsb')) hne
    · exact (congrF _ _ _ _ hsb.symm).trans (key.trans (congrF _ _ _ _ hsb'))
    · exact (congrF _ _ _ _ hsb.symm).trans (key.symm.trans (congrF _ _ _ _ hsb'))
    · exact absurd (congrArg Subtype.val (hsb.symm.trans hsb')) hne

end Gluing

variable {M : Type*} [TopologicalSpace M]

/-- The weights at its vertices identify a closed tetrahedron with the standard one. -/
private theorem exists_tetChart {W : Weights M ℕ} (h4 : ∀ t ∈ T, t.card = 4)
    (hface : ∀ t ∈ T, t ∈ W.faces) (t : ↥T) :
    ∃ e : W.closedFace t.1 ≃ₜ stdSimplex ℝ (Fin 4),
      ∀ p a, (e p).1 a = W.weight (vtx h4 t a) p.1 := by
  classical
  have : CompactSpace (W.closedFace t.1) :=
    isCompact_iff_compactSpace.1 (W.isCompact_face _ (hface _ t.2))
  have hsum : ∀ g : ℕ → ℝ, ∑ a, g (vtx h4 t a) = ∑ u ∈ t.1, g u := fun g => by
    conv_rhs => rw [← image_vtx h4 t]
    rw [Finset.sum_image (vtx h4 t).injective.injOn]
  let w : W.closedFace t.1 → stdSimplex ℝ (Fin 4) := fun p =>
    ⟨fun a => W.weight (vtx h4 t a) p.1, fun a => W.weight_nonneg _ _,
      (hsum fun u => W.weight u p.1).trans (Weights.sum_eq_one p.2)⟩
  have hw : Continuous w := Continuous.subtype_mk
    (continuous_pi fun a => (W.continuous_weight _).comp continuous_subtype_val) _
  have hb : Function.Bijective w := by
    constructor
    · intro p q h
      refine Subtype.ext (Weights.wt_injOn t.1 p.2 q.2 (funext fun u => ?_))
      obtain ⟨a, ha⟩ := exists_vtx_eq h4 t u.2
      simpa [Weights.wt, w, ha] using congrFun (congrArg Subtype.val h) a
    · intro x
      let g : ℕ → ℝ := fun u => ∑ a, if vtx h4 t a = u then x.1 a else 0
      have hg : ∀ a, g (vtx h4 t a) = x.1 a := fun a => by
        simp only [g, (vtx h4 t).injective.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      obtain ⟨p, hp⟩ := W.exists_point t.1 (hface _ t.2) g
        (fun u _ => Finset.sum_nonneg fun a _ => by split_ifs <;> [exact x.2.1 a; exact le_rfl])
        (by rw [← hsum g]; simp only [hg]; exact x.2.2)
      refine ⟨⟨p, fun u hu => ?_⟩, Subtype.ext (funext fun a => ?_)⟩
      · by_contra hut
        have h := W.mem_carrier.1 hu
        rw [hp u, Set.indicator_of_notMem (fun h => hut (Finset.mem_coe.1 h))] at h
        exact lt_irrefl _ h
      · simp only [w]
        rw [hp, Set.indicator_of_mem (Finset.mem_coe.2 (vtx_mem h4 t a)), hg]
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective w hb) hw, fun _ _ => rfl⟩

/-- A triangulated space is glued from its tetrahedra, each with its vertices in increasing order,
when they cover it, every triangle is on exactly two of them and the tetrahedra at a vertex and at
an edge are connected through triangles at it. -/
theorem exists_gluedTetrahedra_of_cover [T2Space M] {W : Weights M ℕ} {T : Finset (Finset ℕ)}
    (hcov : ∀ p, ∃ t ∈ T, W.carrier p ⊆ t)
    (hT : ∀ t, t ∈ T ↔ t ∈ W.faces ∧ t.card = 4)
    (htri : ∀ t ∈ T, ∀ a ∈ t, (T.filter fun s => t.erase a ⊆ s).card = 2)
    (hlink : ∀ a, ∀ t ∈ T, ∀ t' ∈ T, a ∈ t → a ∈ t' →
      Relation.ReflTransGen (fun s s' => s ∈ T ∧ s' ∈ T ∧ a ∈ s ∩ s' ∧ 3 ≤ (s ∩ s').card) t t')
    (hfan : ∀ e : Finset ℕ, e.card = 2 → ∀ t ∈ T, ∀ t' ∈ T, e ⊆ t → e ⊆ t' →
      Relation.ReflTransGen (fun s s' => s ∈ T ∧ s' ∈ T ∧ e ⊆ s ∩ s' ∧ 3 ≤ (s ∩ s').card) t t') :
    ∃ (G : GluedTetrahedra M) (h : ∀ t a, ¬ G.ideal t a) (v : G.Tet → Fin 4 → ℕ),
      (∀ t, StrictMono (v t)) ∧
      (∀ t t', Finset.univ.image (v t) = Finset.univ.image (v t') → t = t') ∧
      (∀ s, s ∈ T ↔ ∃ t, Finset.univ.image (v t) = s) ∧
      (∀ f b, b ≠ (G.side (f, false)).2 →
        v (G.side (f, true)).1 (G.perm f b) = v (G.side (f, false)).1 b) ∧
      (∀ t t' (s s' : TetEdge), G.edge t s = G.edge t' s' ↔ s.1.image (v t) = s'.1.image (v t')) ∧
      (∀ t x a, W.weight (v t a) (point G h t x) = x.1 a) ∧
      ∀ t a b, range (edgePath G h t a b) = W.closedFace {v t a, v t b} := by
  classical
  have h4 : ∀ t ∈ T, t.card = 4 := fun t ht => ((hT t).1 ht).2
  have hchain : ∀ c : Finset ℕ, c.Nonempty → ∀ t t' : ↥T, c ⊆ t.1 → c ⊆ t'.1 →
      Relation.ReflTransGen
        (fun s s' => s ∈ T ∧ s' ∈ T ∧ c ⊆ s ∩ s' ∧ 3 ≤ (s ∩ s').card) t.1 t'.1 := by
    intro c hc t t' ht ht'
    rcases lt_or_ge c.card 3 with hlt | hge
    · rcases (show c.card = 1 ∨ c.card = 2 by have := hc.card_pos; omega) with h1 | h2
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h1
        simpa only [Finset.singleton_subset_iff] using hlink a t.1 t.2 t'.1 t'.2 (ht (by simp))
          (ht' (by simp))
      · exact hfan c h2 t.1 t.2 t'.1 t'.2 ht ht'
    · exact Relation.ReflTransGen.single ⟨t.2, t'.2, Finset.subset_inter ht ht',
        hge.trans (Finset.card_le_card (Finset.subset_inter ht ht'))⟩
  obtain ⟨side, π, hside, hπ, hπv⟩ := exists_gluing h4 htri
  choose e he using exists_tetChart h4 fun t ht => ((hT t).1 ht).1
  let Z := Σ t : ↥T, truncatedTetrahedron ((fun _ _ => False : ↥T → Fin 4 → Prop) t)
  let r := GlueStep side π fun _ _ => False
  let q : Z → M := fun z => ((e z.1).symm ⟨z.2.1, z.2.2.1⟩).1
  have hcar : ∀ z, W.carrier (q z) ⊆ z.1.1 := fun z => ((e z.1).symm ⟨z.2.1, z.2.2.1⟩).2
  have hwt : ∀ z a, W.weight (vtx h4 z.1 a) (q z) = z.2.1 a := fun z a => by
    rw [← he z.1, Homeomorph.apply_symm_apply]
  have hchar : ∀ (z : Z) p, W.carrier p ⊆ z.1.1 →
      (∀ a, W.weight (vtx h4 z.1 a) p = z.2.1 a) → q z = p := fun z p hp h => by
    refine congrArg Subtype.val ((Homeomorph.symm_apply_eq (e z.1)).2
      (Subtype.ext (funext fun a => ?_) : _ = e z.1 ⟨p, hp⟩))
    exact (h a).symm.trans (he z.1 ⟨p, hp⟩ a).symm
  have hzero : ∀ f p, W.carrier p ⊆ f.1 → ∀ b,
      W.weight (vtx h4 (side (f, b)).1 (side (f, b)).2) p = 0 := fun f p hp b => by
    refine Weights.weight_eq_zero fun hmem => ?_
    have := hp hmem
    rw [hside f b] at this
    exact Finset.ne_of_mem_erase this rfl
  have htrans : ∀ f p, W.carrier p ⊆ f.1 → ∀ c, W.weight (vtx h4 (side (f, true)).1 c) p =
      W.weight (vtx h4 (side (f, false)).1 ((π f).symm c)) p := by
    intro f p hp c
    rcases eq_or_ne ((π f).symm c) (side (f, false)).2 with hc | hc
    · rw [hc, hzero f p hp false, ← (π f).apply_symm_apply c, hc, hπ, hzero f p hp true]
    · rw [← hπv f _ hc, Equiv.apply_symm_apply]
  have hglue : ∀ z z', r z z' → q z = q z' := by
    rintro ⟨t, x⟩ ⟨t', y⟩ ⟨f, h1, h0, h2, hy⟩
    dsimp only at h1 h0 h2 hy
    subst h1 h2
    have hp : W.carrier (q ⟨(side (f, false)).1, x⟩) ⊆ f.1 := by
      intro u hu
      rw [hside f false]
      refine Finset.mem_erase.2 ⟨fun he => ?_, hcar _ hu⟩
      have := W.mem_carrier.1 hu
      rw [he] at this
      rw [hwt ⟨(side (f, false)).1, x⟩, h0] at this
      exact lt_irrefl _ this
    refine (hchar _ _ (hp.trans (subset_side h4 hside f true)) fun c => ?_).symm
    rw [htrans f _ hp, hwt ⟨(side (f, false)).1, x⟩]
    exact (congrFun hy c).symm
  let rep : ∀ p (t : ↥T), W.carrier p ⊆ t.1 → Quot r := fun p t hp =>
    Quot.mk r ⟨t, ⟨(e t ⟨p, hp⟩).1, (e t ⟨p, hp⟩).2, fun _ h => h.elim⟩⟩
  have hrep : ∀ p (t t' : ↥T) (hp : W.carrier p ⊆ t.1) (hp' : W.carrier p ⊆ t'.1),
      rep p t hp = rep p t' hp' := by
    intro p t t' hp hp'
    refine eq_of_chain h4 hside (fun u hu => rep p u hu) (fun f h0 h1 hf => ?_) hp hp'
      (hchain _ (Weights.carrier_nonempty p) t t' hp hp')
    refine Quot.sound ⟨f, rfl, ?_, rfl, funext fun c => ?_⟩
    · exact (he _ _ _).trans (hzero f p hf false)
    · simp only [Function.comp_apply, he]
      exact htrans f p hf c
  have hqc : Continuous (Quot.lift q hglue) :=
    continuous_quot_lift _ (continuous_sigma fun t => continuous_subtype_val.comp
      ((e t).symm.continuous.comp (Continuous.subtype_mk continuous_subtype_val _)))
  have hmk : ∀ z : Z, Quot.mk r z = rep (q z) z.1 (hcar z) := fun z => by
    refine congrArg (Quot.mk r) (Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun a => ?_))))
    exact (hwt z a).symm.trans (he z.1 ⟨q z, hcar z⟩ a).symm
  have hqb : Function.Bijective (Quot.lift q hglue) := by
    constructor
    · intro x y
      induction x using Quot.ind with | mk z =>
      induction y using Quot.ind with | mk z' =>
      intro (h : q z = q z')
      rw [hmk z, hmk z']
      have hcongr : ∀ p p' (u : ↥T) (hu : W.carrier p ⊆ u.1) (hu' : W.carrier p' ⊆ u.1),
          p = p' → rep p u hu = rep p' u hu' := by
        rintro p p' u hu hu' rfl
        rfl
      exact (hrep _ z.1 z'.1 (hcar z) (h ▸ hcar z')).trans (hcongr _ _ _ _ _ h)
    · intro p
      obtain ⟨t, ht, hpt⟩ := hcov p
      refine ⟨rep p ⟨t, ht⟩ hpt, hchar _ _ hpt fun a => ?_⟩
      exact (he ⟨t, ht⟩ ⟨p, hpt⟩ a).symm
  have : CompactSpace (GluedSpace side π fun _ _ => False) := by
    have hc : CompactSpace (truncatedTetrahedron fun _ : Fin 4 => False) := by
      rw [← isCompact_iff_compactSpace]
      convert isCompact_stdSimplex ℝ (Fin 4) using 1
      exact Set.ext fun x => ⟨fun hx => hx.1, fun hx => ⟨hx, fun _ h => h.elim⟩⟩
    exact inferInstanceAs (CompactSpace (Quot r))
  let G : GluedTetrahedra M :=
    { Tet := ↥T
      Face := ↥(triangles T)
      side := side
      perm := π
      perm_apex := hπ
      ideal := fun _ _ => False
      ideal_perm := fun _ _ _ => Iff.rfl
      homeo := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hqb) hqc }
  let hG : ∀ t a, ¬ G.ideal t a := fun _ _ => id
  have hpt : ∀ t x, point G hG t x = ((e t).symm x).1 := fun t x => rfl
  have hw' : ∀ t x a, W.weight (vtx h4 t a) (point G hG t x) = x.1 a := fun t x a => by
    rw [hpt, ← he t, Homeomorph.apply_symm_apply]
  refine ⟨G, hG, fun t => vtx h4 t, fun t => (vtx h4 t).strictMono, fun t t' h => ?_,
    fun s => ?_, hπv, fun t t' s s' => ?_, hw', fun t a b => ?_⟩
  · exact Subtype.ext ((image_vtx h4 t).symm.trans (h.trans (image_vtx h4 t')))
  · exact ⟨fun hs => ⟨⟨s, hs⟩, image_vtx h4 ⟨s, hs⟩⟩,
      fun ⟨t, ht⟩ => ht ▸ (image_vtx h4 t).symm ▸ t.2⟩
  · constructor
    · refine QuotInvariant.apply_eq_of_mk_eq (f := fun y : ↥T × TetEdge => y.2.1.image (vtx h4 y.1))
        ?_ (a := (t, s)) (b := (t', s'))
      rintro ⟨u, d⟩ ⟨u', d'⟩ ⟨f, h1, hd, h2, hd'⟩
      dsimp only at h1 hd h2 hd' ⊢
      subst h1 h2
      rw [hd', Finset.image_image]
      exact Finset.image_congr fun b hb => (hπv f b (ne_of_mem_of_not_mem hb hd)).symm
    · intro (h : s.1.image (vtx h4 t) = s'.1.image (vtx h4 t'))
      let c := s.1.image (vtx h4 t)
      have hsub : ∀ (u : ↥T) (d : TetEdge), d.1.image (vtx h4 u) ⊆ u.1 := fun u d =>
        Finset.image_subset_iff.2 fun b _ => vtx_mem h4 u b
      have himg : ∀ u : ↥T, c ⊆ u.1 →
          (Finset.univ.filter fun b => vtx h4 u b ∈ c).image (vtx h4 u) = c := fun u hu => by
        ext w
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun ⟨b, hb, hbw⟩ => hbw ▸ hb, fun hw => ?_⟩
        obtain ⟨b, rfl⟩ := exists_vtx_eq h4 u (hu hw)
        exact ⟨b, hw, rfl⟩
      have hc2 : c.card = 2 := (Finset.card_image_of_injective _ (vtx h4 t).injective).trans s.2
      let F : ∀ u : ↥T, c ⊆ u.1 → G.Edge := fun u hu =>
        G.edge u ⟨Finset.univ.filter fun b => vtx h4 u b ∈ c, by
          rw [← Finset.card_image_of_injective _ (vtx h4 u).injective, himg u hu, hc2]⟩
      have hF : ∀ u (d : TetEdge) (hd : d.1.image (vtx h4 u) = c),
          G.edge u d = F u (hd ▸ hsub u d) := fun u d hd => by
        refine congrArg (G.edge u) (Subtype.ext (Finset.image_injective (vtx h4 u).injective ?_))
        exact hd.trans (himg u (hd ▸ hsub u d)).symm
      rw [hF t s rfl, hF t' s' h.symm]
      refine eq_of_chain h4 hside F (fun f h0 h1 hf => ?_) (hsub t s) (h.subset.trans (hsub t' s'))
        (hchain c (Finset.card_pos.1 (by omega)) t t' (hsub t s) (h.subset.trans (hsub t' s')))
      have h00 : ∀ b, vtx h4 (side (f, false)).1 b ∈ c → b ≠ (side (f, false)).2 := by
        intro b hb hba
        have := hf hb
        rw [hside f false, hba] at this
        exact Finset.ne_of_mem_erase this rfl
      refine Quot.sound ⟨f, rfl, fun hm => h00 _ (Finset.mem_filter.1 hm).2 rfl, rfl, ?_⟩
      refine Finset.image_injective (vtx h4 (side (f, true)).1).injective ?_
      rw [himg _ h1, Finset.image_image]
      refine (himg _ h0).symm.trans (Finset.image_congr fun b hb => ?_)
      exact (hπv f b (h00 b (Finset.mem_filter.1 hb).2)).symm
  · ext p
    constructor
    · rintro ⟨s, rfl⟩ u hu
      obtain ⟨k, rfl⟩ := exists_vtx_eq h4 t
        ((((e t).symm _).2 : W.carrier (edgePath G hG t a b s) ⊆ t.1) hu)
      have hpos := W.mem_carrier.1 hu
      rcases eq_or_ne k a with rfl | hka
      · simp
      rcases eq_or_ne k b with rfl | hkb
      · simp
      refine absurd hpos (not_lt.2 (le_of_eq ((hw' t _ k).trans ?_)))
      simp [hka, hkb]
    · intro hp
      have hpt' : W.carrier p ⊆ t.1 := (show W.carrier p ⊆ {vtx h4 t a, vtx h4 t b} from hp).trans
        (by simp [Finset.insert_subset_iff, vtx_mem])
      have hz : ∀ k, k ≠ a → k ≠ b → W.weight (vtx h4 t k) p = 0 := fun k hka hkb => by
        refine Weights.weight_eq_zero fun hm => ?_
        have := hp hm
        simp [(vtx h4 t).injective.eq_iff, hka, hkb] at this
      have hone := Weights.sum_eq_one (show W.carrier p ⊆ {vtx h4 t a, vtx h4 t b} from hp)
      refine ⟨⟨if a = b then 0 else W.weight (vtx h4 t b) p, ?_, ?_⟩, ?_⟩
      · split_ifs <;> [exact le_rfl; exact W.weight_nonneg _ _]
      · split_ifs <;> [exact zero_le_one; exact Weights.weight_le_one _ _]
      refine congrArg Subtype.val ((Homeomorph.symm_apply_eq (e t)).2
        (Subtype.ext (funext fun k => ?_) : _ = e t ⟨p, hpt'⟩))
      refine Eq.trans ?_ (he t ⟨p, hpt'⟩ k).symm
      rcases eq_or_ne a b with rfl | hab
      · rcases eq_or_ne k a with rfl | hka
        · simpa using hone.symm
        · simpa [hka] using (hz k hka hka).symm
      · rw [Finset.sum_pair ((vtx h4 t).injective.ne hab)] at hone
        rcases eq_or_ne k a with rfl | hka
        · simp [hab]
          linarith
        rcases eq_or_ne k b with rfl | hkb
        · simp [hab, hka]
        · simpa [hab, hka, hkb] using (hz k hka hkb).symm

/-- A triangulated 3-manifold is glued from its tetrahedra, each with its vertices in increasing
order, when every triangle is on exactly two of them and the tetrahedra at a vertex and at an edge
are connected through triangles at it. -/
theorem exists_gluedTetrahedra [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {W : Weights M ℕ} (P : VertexMaps W) {T : Finset (Finset ℕ)}
    (hT : ∀ t, t ∈ T ↔ t ∈ W.faces ∧ t.card = 4)
    (htri : ∀ t ∈ T, ∀ a ∈ t, (T.filter fun s => t.erase a ⊆ s).card = 2)
    (hlink : ∀ a, ∀ t ∈ T, ∀ t' ∈ T, a ∈ t → a ∈ t' →
      Relation.ReflTransGen (fun s s' => s ∈ T ∧ s' ∈ T ∧ a ∈ s ∩ s' ∧ 3 ≤ (s ∩ s').card) t t')
    (hfan : ∀ e : Finset ℕ, e.card = 2 → ∀ t ∈ T, ∀ t' ∈ T, e ⊆ t → e ⊆ t' →
      Relation.ReflTransGen (fun s s' => s ∈ T ∧ s' ∈ T ∧ e ⊆ s ∩ s' ∧ 3 ≤ (s ∩ s').card) t t') :
    ∃ (G : GluedTetrahedra M) (h : ∀ t a, ¬ G.ideal t a) (v : G.Tet → Fin 4 → ℕ),
      (∀ t, StrictMono (v t)) ∧
      (∀ t t', Finset.univ.image (v t) = Finset.univ.image (v t') → t = t') ∧
      (∀ s, s ∈ T ↔ ∃ t, Finset.univ.image (v t) = s) ∧
      (∀ f b, b ≠ (G.side (f, false)).2 →
        v (G.side (f, true)).1 (G.perm f b) = v (G.side (f, false)).1 b) ∧
      (∀ t t' (s s' : TetEdge), G.edge t s = G.edge t' s' ↔ s.1.image (v t) = s'.1.image (v t')) ∧
      (∀ t x a, W.weight (v t a) (point G h t x) = x.1 a) ∧
      ∀ t a b, range (edgePath G h t a b) = W.closedFace {v t a, v t b} :=
  exists_gluedTetrahedra_of_cover (fun p =>
    let ⟨t, ht, hpt, htc⟩ := P.exists_tetrahedron (W.carrier_mem p)
    ⟨t, (hT t).2 ⟨ht, htc⟩, hpt⟩) hT htri hlink hfan

end QuantumHyperbolic
