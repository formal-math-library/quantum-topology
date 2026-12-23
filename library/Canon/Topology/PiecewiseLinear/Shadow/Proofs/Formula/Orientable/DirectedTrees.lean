/-
The trees in the three-cells, directed by the signs of the triangles.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Orientable.SignedComplex
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Trees.VertexGraph

/-!
# Directed trees

Over a signed complex the trees in the three-cells are directed as seen from either end of their
edge, oppositely from the two ends: at the centre of a triangle `v w z` the tree of `v w`, seen
from `v`, arrives exactly when the sign of `v w z` is `1`.  So at every vertex the trees there make
up a directed graph without sources or sinks of valence two.

* `HandleCalculus.Shadow.BlockDecomposition.exists_treeFlows`: the directions.
* `HandleCalculus.Shadow.BlockDecomposition.isFlow_vertexFlow`: the graph of a vertex.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex

namespace HandleCalculus.Shadow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {W N : Set E}

/-- The same arcs, run backwards. -/
def reverseArcs (𝒜 : Finset (Set E × (E → ℝ))) : Finset (Set E × (E → ℝ)) :=
  open scoped Classical in 𝒜.image fun a => (a.1, fun x => 1 - a.2 x)

namespace BlockDecomposition

variable [DecidableEq E] (B : BlockDecomposition W N) {K : SimplicialComplex ℝ E}

/-- The value, at a point, of the parameter of the tree of `v w` as seen from `v`: one at the
centres of the triangles `v w z` of sign `1`, zero elsewhere. -/
def leafValue (O : K.RegionOrientation) (ψ : Finset E → (Fin 2 → ℝ) → E) (v w x : E) : ℝ :=
  open scoped Classical in
  if ∃ z, ({v, w, z} : Finset E) ∈ B.simplices ∧ ψ {v, w, z} 0 = x ∧ O.toFun ![v, w, z] = 1
  then 1 else 0

variable {B} {ψ : Finset E → (Fin 2 → ℝ) → E} {O : K.RegionOrientation}

/-- The values are zero and one. -/
theorem leafValue_eq_zero_or (v w x : E) :
    B.leafValue O ψ v w x = 0 ∨ B.leafValue O ψ v w x = 1 := by
  unfold leafValue
  split_ifs <;> simp

/-- The third vertex of a triangle. -/
theorem eq_of_triangle_eq {v w z z' : E} (h : ({v, w, z} : Finset E).card = 3)
    (e : ({v, w, z'} : Finset E) = {v, w, z}) : z' = z := by
  have hmem : z' ∈ ({v, w, z} : Finset E) := e ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  have h2 : ({v, w} : Finset E).card ≤ 2 := Finset.card_le_two
  rcases hmem with h1 | h1 | h1
  iterate 2
    have := Finset.card_le_card
      (show ({v, w, z'} : Finset E) ⊆ {v, w} by simp [h1, Finset.insert_subset_iff])
    rw [e] at this
    omega
  exact h1

variable (hK : ∀ s, s ∈ K.faces ↔ s ∈ B.simplices)
  (hψ : ∀ t ∈ B.simplices, t.card = 3 →
    IsPLEmbeddingOn (Icc (-1) 1) (ψ t) ∧ ψ t '' Icc (-1) 1 = B.cell t)

include hψ in
/-- The centres of different triangles differ. -/
theorem centre_injective {t t' : Finset E} (ht : t ∈ B.simplices) (ht' : t' ∈ B.simplices)
    (h3 : t.card = 3) (h3' : t'.card = 3) (e : ψ t 0 = ψ t' 0) : t = t' := by
  by_contra hne
  have h0 : (0 : Fin 2 → ℝ) ∈ Icc (-1 : Fin 2 → ℝ) 1 := by simp
  refine disjoint_left.1 (B.disjoint_triangles ht ht' h3 h3' hne)
    ((hψ t ht h3).2 ▸ mem_image_of_mem _ h0) (e ▸ ?_)
  exact (hψ t' ht' h3').2 ▸ mem_image_of_mem _ h0

include hψ in
/-- At a centre the value is one exactly for the sign one. -/
theorem leafValue_apply {v w z : E} (ht : ({v, w, z} : Finset E) ∈ B.simplices)
    (h3 : ({v, w, z} : Finset E).card = 3) :
    B.leafValue O ψ v w (ψ {v, w, z} 0) = if O.toFun ![v, w, z] = 1 then 1 else 0 := by
  classical
  by_cases h : O.toFun ![v, w, z] = 1
  · rw [if_pos h, leafValue, if_pos ⟨z, ht, rfl, h⟩]
  · rw [if_neg h, leafValue, if_neg]
    rintro ⟨z', ht', e, h'⟩
    have hc : ({v, w, z'} : Finset E).card = 3 := by
      by_contra hne
      refine zero_ne_one ((O.toFun_eq_zero ![v, w, z'] fun hf => hne ?_).symm.trans h')
      have hcard := Finset.card_image_of_injective Finset.univ hf.1
      rw [show Finset.univ.image ![v, w, z'] = ({v, w, z'} : Finset E) by
        ext u; simp [Fin.exists_fin_succ, eq_comm]] at hcard
      simpa using hcard
    exact h (eq_of_triangle_eq h3 (centre_injective hψ ht' ht hc h3 e) ▸ h')

include hK in
/-- A listing of a triangle lists a face. -/
theorem isOrderedFace_of_card {v w z : E} (ht : ({v, w, z} : Finset E) ∈ B.simplices)
    (h3 : ({v, w, z} : Finset E).card = 3) : K.IsOrderedFace ![v, w, z] := by
  have himg : Finset.univ.image ![v, w, z] = ({v, w, z} : Finset E) := by
    ext u; simp [Fin.exists_fin_succ, eq_comm]
  refine ⟨?_, himg.symm ▸ (hK _).2 ht⟩
  have := Finset.card_image_iff.1 (show (Finset.univ.image ![v, w, z]).card =
    (Finset.univ : Finset (Fin 3)).card by rw [himg, h3]; rfl)
  exact fun i j e => this (Finset.mem_univ i) (Finset.mem_univ j) e

include hK hψ in
/-- Seen from the other end, or along the other edge at a vertex, the value is the opposite. -/
theorem leafValue_add {a b c a' b' c' : E} {π : Equiv.Perm (Fin 3)}
    (hπ : Equiv.Perm.sign π = -1) (he : ![a', b', c'] = ![a, b, c] ∘ π)
    (ht : ({a, b, c} : Finset E) ∈ B.simplices) (h3 : ({a, b, c} : Finset E).card = 3) :
    B.leafValue O ψ a b (ψ {a, b, c} 0) + B.leafValue O ψ a' b' (ψ {a, b, c} 0) = 1 := by
  have hset : ({a', b', c'} : Finset E) = {a, b, c} := by
    have h1 : ∀ x y z : E, Finset.univ.image ![x, y, z] = ({x, y, z} : Finset E) := fun x y z => by
      ext u; simp [Fin.exists_fin_succ, eq_comm]
    rw [← h1, ← h1, he, ← Finset.image_image, Finset.image_univ_equiv]
  rw [leafValue_apply hψ ht h3]
  nth_rw 1 [← hset]
  rw [leafValue_apply hψ (hset ▸ ht) (hset ▸ h3), he, O.toFun_comp_perm, hπ]
  rcases O.toFun_eq_one_or _ (isOrderedFace_of_card hK ht h3) with e | e <;> simp [e]

variable {T : Finset E → Set E} (hT : ∀ e ∈ B.simplices, e.card = 2 → B.IsEdgeTree ψ e (T e))
  (hcore : IsSignedCore K)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] in
/-- Reversing twice. -/
theorem _root_.HandleCalculus.Shadow.reverseArcs_reverseArcs
    (𝒜 : Finset (Set E × (E → ℝ))) : reverseArcs (reverseArcs 𝒜) = 𝒜 := by
  simp [reverseArcs, Finset.image_image, Function.comp_def]

include hK hψ hT hcore in
/-- The directions of the trees seen from the ends of their edges. -/
theorem exists_treeFlows :
    ∃ F : Finset E → E → Finset (Set E × (E → ℝ)),
      ∀ v w, v ≠ w → ({v, w} : Finset E) ∈ B.simplices →
        IsFlow (T {v, w}) {x | ∃ t ∈ B.simplices, ({v, w} : Finset E) ⊂ t ∧ ψ t 0 = x}
          (B.leafValue O ψ v w) (F {v, w} v) ∧ F {v, w} w = reverseArcs (F {v, w} v) := by
  classical
  have hone : ∀ e : Finset E, e ∈ B.simplices ∧ e.card = 2 → ∃ (u w : E) (𝒜 : _), u ≠ w ∧
      e = {u, w} ∧ IsFlow (T e) {x | ∃ t ∈ B.simplices, e ⊂ t ∧ ψ t 0 = x}
        (B.leafValue O ψ u w) 𝒜 := by
    rintro e ⟨he, hc⟩
    obtain ⟨u, w, huw, rfl⟩ := Finset.card_eq_two.1 hc
    have hset : {t | t ∈ K.faces ∧ t.card = 3 ∧ u ∈ t ∧ w ∈ t} =
        {t | t ∈ B.simplices ∧ ({u, w} : Finset E) ⊂ t} := by
      ext t
      simp only [mem_ofPred_eq, hK]
      constructor
      · rintro ⟨ht, h3, hu, hw⟩
        exact ⟨ht, ssubset_of_card (by simp [Finset.insert_subset_iff, hu, hw]) hc h3⟩
      · rintro ⟨ht, hlt⟩
        have := Finset.card_lt_card hlt
        have := B.card_le t ht
        exact ⟨ht, by omega, hlt.subset (by simp), hlt.subset (by simp)⟩
    have hcard : Nat.card {t // t ∈ B.simplices ∧ ({u, w} : Finset E) ⊂ t} =
        {t | t ∈ K.faces ∧ t.card = 3 ∧ u ∈ t ∧ w ∈ t}.ncard :=
      hset ▸ Nat.card_coe_set_eq _
    obtain ⟨𝒜, h⟩ := (hT _ he hc).exists_flow (B.leafValue O ψ u w)
      (hcard ▸ hcore.two_le u w huw ((hK _).2 he)) (fun t _ _ => leafValue_eq_zero_or ..) (by
      intro h2 t ht t' ht' hlt hlt' hne
      obtain ⟨htK, h3, hu, hw⟩ := hset.symm.subset ⟨ht, hlt⟩
      obtain ⟨htK', h3', hu', hw'⟩ := hset.symm.subset ⟨ht', hlt'⟩
      have third : ∀ t : Finset E, t.card = 3 → u ∈ t → w ∈ t → ∃ z, t = {u, w, z} := by
        intro t h3 hu hw
        obtain ⟨z, hz⟩ := Finset.card_eq_one.1 (show (t \ {u, w}).card = 1 by
          rw [Finset.card_sdiff_of_subset (by simp [Finset.insert_subset_iff, hu, hw]), h3, hc])
        refine ⟨z, ?_⟩
        rw [← Finset.sdiff_union_of_subset
          (show ({u, w} : Finset E) ⊆ t by simp [Finset.insert_subset_iff, hu, hw]), hz]
        ext; simp; tauto
      obtain ⟨z, rfl⟩ := third t h3 hu hw
      obtain ⟨z', rfl⟩ := third t' h3' hu' hw'
      rw [leafValue_apply hψ ht h3, leafValue_apply hψ ht' h3']
      have hrot : ∀ z, ({u, w, z} : Finset E) ∈ B.simplices →
          ({u, w, z} : Finset E).card = 3 → K.IsOrderedFace ![z, u, w] ∧
            O.toFun ![u, w, z] = O.toFun ![z, u, w] := by
        intro z hz hz3
        have hf := isOrderedFace_of_card hK hz hz3
        have e : ![z, u, w] = ![u, w, z] ∘
            ⇑(Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 2 : Equiv.Perm (Fin 3)) :=
          funext fun i => by fin_cases i <;> rfl
        refine ⟨⟨e ▸ hf.1.comp (Equiv.injective _), ?_⟩, ?_⟩
        · rw [e, ← Finset.image_image, Finset.image_univ_equiv]; exact hf.2
        · rw [e, O.toFun_comp_perm]
          simp
      obtain ⟨hf, e1⟩ := hrot z ht h3
      obtain ⟨hf', e2⟩ := hrot z' ht' h3'
      have hopp := O.opposite z z' u w (fun e => hne (by rw [e])) (fun hs => by
        have := hs.2
        have hn : {t | t ∈ K.faces ∧ t.card = 3 ∧ u ∈ t ∧ w ∈ t}.ncard = 2 := hcard ▸ h2
        rw [← (Set.finite_of_ncard_ne_zero (by omega)).cast_ncard_eq, hn] at this
        norm_num at this) hf hf'
      rw [← e1, ← e2] at hopp
      rcases O.toFun_eq_one_or _ (isOrderedFace_of_card hK ht' h3') with e | e <;>
        rw [hopp, e] <;> simp)
    exact ⟨u, w, 𝒜, huw, rfl, h⟩
  choose! u w 𝒜 huw heq hflow using hone
  let F : Finset E → E → Finset (Set E × (E → ℝ)) := fun e v =>
    if v = u e then 𝒜 e else reverseArcs (𝒜 e)
  refine ⟨F, fun v v' hvv he => ?_⟩
  have hc : ({v, v'} : Finset E).card = 2 := Finset.card_pair hvv
  have h' := huw _ ⟨he, hc⟩
  have e := heq _ ⟨he, hc⟩
  have hflow' := hflow _ ⟨he, hc⟩
  set u₀ := u {v, v'}
  set w₀ := w {v, v'}
  set 𝒜₀ := 𝒜 {v, v'}
  have hF : ∀ x, F {v, v'} x = if x = u₀ then 𝒜₀ else reverseArcs 𝒜₀ := fun x => rfl
  rcases (show v = u₀ ∧ v' = w₀ ∨ v = w₀ ∧ v' = u₀ by
    have h1 : v ∈ ({u₀, w₀} : Finset E) := e ▸ by simp
    have h2 : v' ∈ ({u₀, w₀} : Finset E) := e ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with h | h <;> rcases h2 with h' | h'
    exacts [absurd (h.trans h'.symm) hvv, Or.inl ⟨h, h'⟩, Or.inr ⟨h, h'⟩,
      absurd (h.trans h'.symm) hvv]) with ⟨a, b⟩ | ⟨a, b⟩
  · rw [hF, hF, if_pos a, if_neg (fun h => hvv (a.trans h.symm))]
    rw [← a, ← b] at hflow'
    exact ⟨hflow', rfl⟩
  · rw [hF, hF, if_pos b, if_neg (fun h => hvv (h.trans b.symm)), reverseArcs_reverseArcs]
    refine ⟨?_, rfl⟩
    have hs := hflow'.symm
    refine { hs with leaf := fun x hx => ?_ }
    obtain ⟨t, ht, hlt, rfl⟩ := id hx
    obtain ⟨z, hz⟩ : ∃ z, t = {u₀, w₀, z} := by
      obtain ⟨z, hz⟩ := Finset.card_eq_one.1 (show (t \ {v, v'}).card = 1 by
        have := Finset.card_lt_card hlt
        have := B.card_le t ht
        rw [Finset.card_sdiff_of_subset hlt.subset, hc]
        omega)
      refine ⟨z, ?_⟩
      rw [← Finset.sdiff_union_of_subset hlt.subset, hz, e]
      ext; simp; tauto
    subst hz
    have h3 : ({u₀, w₀, z} : Finset E).card = 3 := by
      have := Finset.card_lt_card hlt
      have := B.card_le _ ht
      omega
    have key := leafValue_add hK hψ (O := O) (π := Equiv.swap 0 1) (a' := w₀) (b' := u₀)
      (c' := z) (Equiv.Perm.sign_swap (by decide)) (funext fun i => by fin_cases i <;> rfl) ht h3
    obtain ⟨arc, harc, hxarc, e1, e2, huniq⟩ := hs.leaf _ hx
    have hval : B.leafValue O ψ v v' (ψ {u₀, w₀, z} 0) =
        1 - B.leafValue O ψ u₀ w₀ (ψ {u₀, w₀, z} 0) := by
      rw [a, b]; linarith
    exact ⟨arc, harc, hxarc, e1.trans hval.symm, hval ▸ e2, huniq⟩

include hK hψ hT in
/-- The trees at a vertex, directed, make up a directed graph without leaves. -/
theorem isFlow_vertexFlow {F : Finset E → E → Finset (Set E × (E → ℝ))}
    (hF : ∀ v w, v ≠ w → ({v, w} : Finset E) ∈ B.simplices →
      IsFlow (T {v, w}) {x | ∃ t ∈ B.simplices, ({v, w} : Finset E) ⊂ t ∧ ψ t 0 = x}
        (B.leafValue O ψ v w) (F {v, w} v))
    [DecidableEq (Set E × (E → ℝ))] (v : E) [Fintype (B.EdgesAt v)] :
    IsFlow (B.vertexGraph T v) ∅ 0 (Finset.univ.biUnion fun e : B.EdgesAt v => F e v) := by
  classical
  have hedge : ∀ e : B.EdgesAt v, ∃ w, v ≠ w ∧ e.1 = {v, w} := fun e => by
    obtain ⟨a, b, hab, h⟩ := Finset.card_eq_two.1 e.2.2.1
    have hv : v ∈ ({a, b} : Finset E) := h ▸ e.2.2.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact ⟨b, hab, h⟩
    · exact ⟨a, hab.symm, h.trans (Finset.pair_comm _ _)⟩
  choose w hvw hew using hedge
  have hflow : ∀ e : B.EdgesAt v, IsFlow (T e.1)
      {x | ∃ t ∈ B.simplices, e.1 ⊂ t ∧ ψ t 0 = x} (B.leafValue O ψ v (w e)) (F e.1 v) :=
    fun e => by rw [hew e]; exact hF v (w e) (hvw e) (hew e ▸ e.2.1)
  have hmeet : ∀ e e' : B.EdgesAt v, e ≠ e' → ∀ x ∈ T e.1, x ∈ T e'.1 →
      ∃ z z', ({v, w e, z} : Finset E) ∈ B.simplices ∧ ({v, w e, z} : Finset E).card = 3 ∧
        z = w e' ∧ z' = w e ∧ x = ψ {v, w e, z} 0 := by
    intro e e' hne x hx hx'
    obtain ⟨t, ht, h3, het, het', rfl⟩ := (hT _ e.2.1 e.2.2.1).eq_centre (hT _ e'.2.1 e'.2.2.1)
      e.2.1 e'.2.1 e.2.2.1 e'.2.2.1 (fun h => hne (Subtype.ext h)) hx hx'
    have hww : w e' ≠ w e := fun h => hne (Subtype.ext (by rw [hew e, hew e', h]))
    have hteq : t = {v, w e, w e'} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · have h1 := het.subset
        have h2 := het'.subset
        rw [hew e] at h1
        rw [hew e'] at h2
        simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff] at h1 h2 ⊢
        exact ⟨h1.1, h1.2, h2.2⟩
      · rw [h3]
        exact (Finset.card_eq_three.2 ⟨v, w e, w e', hvw e, hvw e', hww.symm, rfl⟩).ge
    exact ⟨w e', w e, hteq ▸ ht, hteq ▸ h3, rfl, rfl, by rw [hteq]⟩
  have hend : ∀ e : B.EdgesAt v, ∀ t ∈ B.simplices, e.1 ⊂ t → ∀ a ∈ F e.1 v, ψ t 0 ∈ a.1 →
      a.2 (ψ t 0) = B.leafValue O ψ v (w e) (ψ t 0) ∧
        (a.2 (ψ t 0) = 0 ∨ a.2 (ψ t 0) = 1) := fun e t ht het a ha hxa => by
    obtain ⟨b, hb, -, e1, e2, hu⟩ := (hflow e).leaf _ ⟨t, ht, het, rfl⟩
    rw [hu a ha hxa]
    exact ⟨e1, e1 ▸ e2⟩
  have hcross : ∀ e e' : B.EdgesAt v, e ≠ e' → ∀ a ∈ F e.1 v, ∀ b ∈ F e'.1 v, ∀ x ∈ a.1,
      x ∈ b.1 → (a.2 x = 0 ∨ a.2 x = 1) ∧ a.2 x + b.2 x = 1 := by
    intro e e' hne a ha b hb x hxa hxb
    obtain ⟨z, z', ht, h3, rfl, rfl, rfl⟩ :=
      hmeet e e' hne x ((hflow e).subset ha hxa) ((hflow e').subset hb hxb)
    have hne' : w e ≠ w e' := fun h => hne (Subtype.ext (by rw [hew e, hew e', h]))
    have het : e.1 ⊂ ({v, w e, w e'} : Finset E) :=
      ssubset_of_card (by rw [hew e]; simp [Finset.insert_subset_iff]) e.2.2.1 h3
    have het' : e'.1 ⊂ ({v, w e, w e'} : Finset E) :=
      ssubset_of_card (by rw [hew e']; simp [Finset.insert_subset_iff]) e'.2.2.1 h3
    obtain ⟨e1, e1'⟩ := hend e _ ht het a ha hxa
    obtain ⟨e2, -⟩ := hend e' _ ht het' b hb hxb
    refine ⟨e1', ?_⟩
    rw [e1, e2]
    exact leafValue_add hK hψ (π := Equiv.swap 1 2) (c' := w e)
      (Equiv.Perm.sign_swap (by decide)) (funext fun i => by fin_cases i <;> rfl) ht h3
  constructor
  · rw [Finset.set_biUnion_biUnion]
    simp only [Finset.mem_univ, iUnion_true, vertexGraph]
    exact iUnion_congr fun e => (hflow e).iUnion_eq
  all_goals simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, forall_exists_index]
  · exact fun a e ha => (hflow e).compact a ha
  · exact fun a e ha => (hflow e).continuous a ha
  · exact fun a e ha => (hflow e).injective a ha
  · exact fun a e ha => (hflow e).image_eq a ha
  · intro a e ha b e' hb hab x hxa hxb
    rcases eq_or_ne e e' with rfl | hne
    · exact (hflow e).meet a ha b hb hab x hxa hxb
    · exact (hcross e e' hne a ha b hb x hxa hxb).1
  · intro a e ha b e' hb hab x hxa hxb hc
    rcases eq_or_ne e e' with rfl | hne
    · exact (hflow e).flow a ha b hb hab x hxa hxb fun c hc' => hc c e hc'
    · exact (hcross e e' hne a ha b hb x hxa hxb).2
  · exact fun x hx => absurd hx (notMem_empty x)
  · intro a e ha x hxa _ he
    by_cases hleaf : ∃ t ∈ B.simplices, e.1 ⊂ t ∧ ψ t 0 = x
    · obtain ⟨t, ht, het, rfl⟩ := hleaf
      obtain ⟨z, hz, hze⟩ := Finset.exists_of_ssubset het
      have hvt : v ∈ t := het.subset e.2.2.2
      have hsub : ({v, z} : Finset E) ⊆ t := by simp [Finset.insert_subset_iff, hvt, hz]
      have hvz : v ≠ z := fun h => hze (h ▸ e.2.2.2)
      let e' : B.EdgesAt v := ⟨{v, z}, B.down_closed t ht _ hsub (Finset.insert_nonempty _ _),
        Finset.card_pair hvz, by simp⟩
      have h3 : t.card = 3 := by
        have := Finset.card_lt_card het
        have := B.card_le t ht
        have := e.2.2.1
        omega
      have het' : e'.1 ⊂ t := ssubset_of_card hsub e'.2.2.1 h3
      obtain ⟨b, hb, hxb, -⟩ := (hflow e').leaf _ ⟨t, ht, het', rfl⟩
      refine ⟨b, ⟨e', hb⟩, ?_, hxb⟩
      rintro rfl
      have hne : e ≠ e' := fun h => hze (h ▸ by simp [e'])
      rcases (hflow e).image_eq b ha ▸ (show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num) with
        ⟨y, hy, hy'⟩
      rcases (hcross e e' hne b ha b hb y hy hy).1 with h | h <;> rw [hy'] at h <;> norm_num at h
    · obtain ⟨b, hb, hba, hxb⟩ := (hflow e).inner a ha x hxa hleaf he
      exact ⟨b, ⟨e, hb⟩, hba, hxb⟩

end BlockDecomposition

end HandleCalculus.Shadow
