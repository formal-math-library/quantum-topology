/-
Coherence of orientations checked star by star.
-/
import Canon.Lemmas.StringNet.Walk
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Coherence

/-!
# Coherent orderings, star by star

A complex with orderings is coherent when at every vertex it looks like a coherent complex at
one of its vertices.  So a subcomplex which at each vertex is either the whole complex or a part
known to be coherent is coherent.  The sides of a disc are the free darts met from its marked
vertex.

## Main definitions

* `TuraevViro.Surfaces.IsStarMap`: one complex looks at a vertex like another one.

## Main results

* `TuraevViro.Surfaces.IsStarMap.isFree_iff`: free darts at such a vertex.
* `TuraevViro.Surfaces.IsCoherent.of_starMaps`: **coherence is local**.
* `TuraevViro.Surfaces.walk_disc_eq`: the sides of a disc.
-/

open PreAbstractSimplicialComplex

namespace TuraevViro.Surfaces

variable {n n₂ : ℕ} {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
  {K₂ : PreAbstractSimplicialComplex (Fin n₂)} {P₂ : Set (Fin 3 → Fin n₂)}

/-- At the vertex `e w` the complex `K` with the orderings `P` looks like `K₂` with `P₂` at `w`. -/
structure IsStarMap (K : PreAbstractSimplicialComplex (Fin n)) (P : Set (Fin 3 → Fin n))
    (K₂ : PreAbstractSimplicialComplex (Fin n₂)) (P₂ : Set (Fin 3 → Fin n₂))
    (e : Fin n₂ → Fin n) (w : Fin n₂) : Prop where
  injective : Function.Injective e
  mem : ∀ s ∈ K₂.faces, w ∈ s → s.image e ∈ K.faces
  exists_mem : ∀ s ∈ K.faces, e w ∈ s → ∃ t ∈ K₂.faces, t.image e = s
  orientation : ∀ a b c, (w = a ∨ w = b ∨ w = c) →
    (![e a, e b, e c] ∈ P ↔ ![a, b, c] ∈ P₂)

namespace IsStarMap

variable {e : Fin n₂ → Fin n} {w : Fin n₂} (h : IsStarMap K P K₂ P₂ e w)
include h

/-- The preimage of a simplex at the vertex. -/
theorem exists_preimage {s : Finset (Fin n)} (hs : s ∈ K.faces) (hw : e w ∈ s) :
    ∃ t ∈ K₂.faces, w ∈ t ∧ t.image e = s := by
  obtain ⟨t, ht, rfl⟩ := h.exists_mem s hs hw
  exact ⟨t, ht, (Finset.mem_image.1 hw).elim fun x hx => h.injective hx.2 ▸ hx.1, rfl⟩

/-- A vertex of a simplex at the vertex is the image of one. -/
theorem exists_vertex {s : Finset (Fin n)} (hs : s ∈ K.faces) (hw : e w ∈ s) {x : Fin n}
    (hx : x ∈ s) : ∃ y, e y = x := by
  obtain ⟨t, -, rfl⟩ := h.exists_mem s hs hw
  exact (Finset.mem_image.1 hx).imp fun _ hy => hy.2

/-- A simplex at the vertex of three given vertices. -/
theorem mem_triple {a b c : Fin n₂} (hw : w = a ∨ w = b ∨ w = c) :
    ({e a, e b, e c} : Finset (Fin n)) ∈ K.faces ↔ {a, b, c} ∈ K₂.faces := by
  have he : ({a, b, c} : Finset (Fin n₂)).image e = {e a, e b, e c} := by simp
  constructor
  · intro hs
    obtain ⟨t, ht, hwt⟩ := h.exists_mem _ hs (by rcases hw with rfl | rfl | rfl <;> simp)
    rwa [← Finset.image_injective h.injective (hwt.trans he.symm)]
  · intro hs
    rw [← he]
    exact h.mem _ hs (by rcases hw with rfl | rfl | rfl <;> simp)

/-- A dart at the vertex is the image of one. -/
theorem exists_dart (d : K.Dart) (hd : d.1.1 = e w ∨ d.1.2 = e w) :
    ∃ d₂ : K₂.Dart, d.1 = (e d₂.1.1, e d₂.1.2) ∧ (d₂.1.1 = w ∨ d₂.1.2 = w) := by
  have hmem : e w ∈ ({d.1.1, d.1.2} : Finset (Fin n)) := by
    rcases hd with hd | hd <;> simp [hd]
  obtain ⟨a, ha⟩ := h.exists_vertex d.2.2 hmem (x := d.1.1) (by simp)
  obtain ⟨b, hb⟩ := h.exists_vertex d.2.2 hmem (x := d.1.2) (by simp)
  have hab : a ≠ b := fun hab => d.2.1 (by rw [← ha, ← hb, hab])
  obtain ⟨t, ht, htd⟩ := h.exists_mem _ d.2.2 hmem
  have htab : t = {a, b} := Finset.image_injective h.injective
    (htd.trans (by simp [ha, hb]))
  exact ⟨⟨(a, b), hab, htab ▸ ht⟩, Prod.ext ha.symm hb.symm,
    hd.imp (fun hd => h.injective (ha.trans hd)) (fun hd => h.injective (hb.trans hd))⟩

/-- A dart at the vertex is free exactly when its preimage is. -/
theorem isFree_iff (htri : ∀ a b c, ![a, b, c] ∈ P → {a, b, c} ∈ K.faces) {d : K.Dart}
    {d₂ : K₂.Dart} (hd : d.1 = (e d₂.1.1, e d₂.1.2)) (hw : d₂.1.1 = w ∨ d₂.1.2 = w) :
    IsFree P d ↔ IsFree P₂ d₂ := by
  have hw' : ∀ c, w = d₂.1.1 ∨ w = d₂.1.2 ∨ w = c := fun c =>
    hw.elim (fun hw => Or.inl hw.symm) fun hw => Or.inr (Or.inl hw.symm)
  constructor
  · intro hf c hc
    refine hf (e c) ?_
    rw [hd]
    exact (h.orientation _ _ _ (hw' c)).2 hc
  · intro hf c hc
    rw [hd] at hc
    obtain ⟨y, rfl⟩ := h.exists_vertex (htri _ _ _ hc)
      (by rcases hw with hw | hw <;> simp [← hw]) (x := c) (by simp)
    exact hf y ((h.orientation _ _ _ (hw' y)).1 hc)

end IsStarMap

/-- **Coherence is local.**  A complex whose orderings are of triangles is coherent when at every
vertex it looks like a coherent complex. -/
theorem IsCoherent.of_starMaps (htri : ∀ a b c, ![a, b, c] ∈ P → {a, b, c} ∈ K.faces)
    (hloc : ∀ x : Fin n, ∃ (n₂ : ℕ) (K₂ : PreAbstractSimplicialComplex (Fin n₂))
      (P₂ : Set (Fin 3 → Fin n₂)) (e : Fin n₂ → Fin n) (w : Fin n₂),
      IsCoherent K₂ P₂ ∧ IsStarMap K P K₂ P₂ e w ∧ e w = x) :
    IsCoherent K P where
  rotate a b c habc := by
    obtain ⟨n₂, K₂, P₂, e, a₂, hc, h, rfl⟩ := hloc a
    obtain ⟨b₂, rfl⟩ := h.exists_vertex (htri _ _ _ habc) (by simp) (x := b) (by simp)
    obtain ⟨c₂, rfl⟩ := h.exists_vertex (htri _ _ _ habc) (by simp) (x := c) (by simp)
    exact (h.orientation _ _ _ (Or.inr (Or.inr rfl))).2
      (hc.rotate _ _ _ ((h.orientation _ _ _ (Or.inl rfl)).1 habc))
  triangle a b c habc := by
    obtain ⟨n₂, K₂, P₂, e, a₂, hc, h, rfl⟩ := hloc a
    obtain ⟨b₂, rfl⟩ := h.exists_vertex (htri _ _ _ habc) (by simp) (x := b) (by simp)
    obtain ⟨c₂, rfl⟩ := h.exists_vertex (htri _ _ _ habc) (by simp) (x := c) (by simp)
    obtain ⟨h₁, h₂, h₃, -⟩ := hc.triangle _ _ _ ((h.orientation _ _ _ (Or.inl rfl)).1 habc)
    exact ⟨h.injective.ne h₁, h.injective.ne h₂, h.injective.ne h₃, htri _ _ _ habc⟩
  positive a b c hab hac hbc hf := by
    obtain ⟨n₂, K₂, P₂, e, a₂, hc, h, rfl⟩ := hloc a
    obtain ⟨b₂, rfl⟩ := h.exists_vertex hf (by simp) (x := b) (by simp)
    obtain ⟨c₂, rfl⟩ := h.exists_vertex hf (by simp) (x := c) (by simp)
    exact (hc.positive _ _ _ (fun e' => hab (congrArg e e')) (fun e' => hac (congrArg e e'))
      (fun e' => hbc (congrArg e e')) ((h.mem_triple (Or.inl rfl)).1 hf)).imp
      (h.orientation _ _ _ (Or.inl rfl)).2 (h.orientation _ _ _ (Or.inl rfl)).2
  asymm a b c habc := by
    obtain ⟨n₂, K₂, P₂, e, a₂, hc, h, rfl⟩ := hloc a
    obtain ⟨b₂, rfl⟩ := h.exists_vertex (htri _ _ _ habc) (by simp) (x := b) (by simp)
    obtain ⟨c₂, rfl⟩ := h.exists_vertex (htri _ _ _ habc) (by simp) (x := c) (by simp)
    exact fun hcba => hc.asymm _ _ _ ((h.orientation _ _ _ (Or.inl rfl)).1 habc)
      ((h.orientation _ _ _ (Or.inl rfl)).1 hcba)
  unique a b c c' hc₁ hc₁' := by
    obtain ⟨n₂, K₂, P₂, e, a₂, hc, h, rfl⟩ := hloc a
    obtain ⟨b₂, rfl⟩ := h.exists_vertex (htri _ _ _ hc₁) (by simp) (x := b) (by simp)
    obtain ⟨c₂, rfl⟩ := h.exists_vertex (htri _ _ _ hc₁) (by simp) (x := c) (by simp)
    obtain ⟨c₂', rfl⟩ := h.exists_vertex (htri _ _ _ hc₁') (by simp) (x := c') (by simp)
    exact congrArg e (hc.unique _ _ _ _ ((h.orientation _ _ _ (Or.inl rfl)).1 hc₁)
      ((h.orientation _ _ _ (Or.inl rfl)).1 hc₁'))
  oneSided d hd hd' := by
    obtain ⟨n₂, K₂, P₂, e, w, hc, h, hw⟩ := hloc d.1.1
    obtain ⟨d₂, hd₂, hw₂⟩ := h.exists_dart d (Or.inl hw.symm)
    exact hc.oneSided d₂ ((h.isFree_iff htri hd₂ hw₂).1 hd)
      ((h.isFree_iff htri (d := d.swap) (d₂ := d₂.swap)
        (by simp only [Dart.swap, hd₂]) hw₂.symm).1 hd')
  twoFree d d' f hd hd' hf he hfe := by
    obtain ⟨n₂, K₂, P₂, e, w, hc, h, hw⟩ := hloc d.1.1
    obtain ⟨d₂, hd₂, hw₂⟩ := h.exists_dart d (Or.inl hw.symm)
    obtain ⟨d₂', hd₂', hw₂'⟩ := h.exists_dart d' (Or.inl (he.symm.trans hw.symm))
    obtain ⟨f₂, hf₂, hwf⟩ := h.exists_dart f (Or.inr (hfe.trans hw.symm))
    rw [hd₂, hd₂'] at he
    rw [hf₂, hd₂] at hfe
    have := hc.twoFree d₂ d₂' f₂ ((h.isFree_iff htri hd₂ hw₂).1 hd)
      ((h.isFree_iff htri hd₂' hw₂').1 hd') ((h.isFree_iff htri hf₂ hwf).1 hf)
      (h.injective he) (h.injective hfe)
    exact Subtype.ext (hd₂.trans (this ▸ hd₂'.symm))
  card_le_three s hs := by
    obtain ⟨x, hx⟩ := (K.isRelLowerSet_faces hs).1
    obtain ⟨n₂, K₂, P₂, e, w, hc, h, rfl⟩ := hloc x
    obtain ⟨t, ht, rfl⟩ := h.exists_mem s hs hx
    exact Finset.card_image_le.trans (hc.card_le_three t ht)
  dart_at x := by
    obtain ⟨n₂, K₂, P₂, e, w, hc, h, rfl⟩ := hloc x
    obtain ⟨d, hd⟩ := hc.dart_at w
    exact ⟨⟨(e d.1.1, e d.1.2), h.injective.ne d.2.1,
      by simpa using h.mem _ d.2.2 (by simp [hd])⟩, congrArg e hd⟩
  joined x F hF s t hs ht hs3 ht3 hxs hxt := by
    obtain ⟨n₂, K₂, P₂, e, w, hc, h, rfl⟩ := hloc x
    obtain ⟨s₂, hs₂, hws, rfl⟩ := h.exists_preimage hs hxs
    obtain ⟨t₂, ht₂, hwt, rfl⟩ := h.exists_preimage ht hxt
    rw [Finset.card_image_of_injective _ h.injective] at hs3 ht3
    refine hc.joined w (fun r => F (r.image e)) (fun u a b hu hau haw hbu hbw ha hb => ?_)
      s₂ t₂ hs₂ ht₂ hs3 ht3 hws hwt
    have := hF (e u) (e a) (e b) (h.injective.ne hu) (h.injective.ne hau) (h.injective.ne haw)
      (h.injective.ne hbu) (h.injective.ne hbw) (by simpa using h.mem _ ha (by simp))
      (by simpa using h.mem _ hb (by simp))
    simpa using this

/-- **The sides of a disc** are the free darts met from its marked vertex: those of a sequence of
vertices which comes back to the first one after `p` steps and not before. -/
theorem walk_disc_eq {ι : Type} {v : ι → Fin n} (hc : IsCoherent K P) (S : DiscClosure K P v)
    (j : ι) {z : ℕ → Fin n} {p : ℕ} (hp : 0 < p) (h₀ : z 0 = v j) (hper : z p = z 0)
    (hmin : ∀ l, 0 < l → l < p → z l ≠ z 0)
    (hz : ∀ l, l ≤ p → ∃ d : K.Dart, IsFree P d ∧ d.1 = (z l, z (l + 1))) :
    (StringNet.walk S.toMap (S.base.1 (Sum.inr j))).map (·.1) =
      (List.range p).map fun l => (z l, z (l + 1)) := by
  have hT : IsTriangleOrder K P := ⟨hc.rotate, hc.triangle, hc.positive, hc.asymm⟩
  let f : K.Dart → K.Dart := ⇑(S.rot⁻¹ * Dart.flip K)
  have key : ∀ l, l ≤ p → (f^[l] (S.discBase j)).1 = (z l, z (l + 1)) ∧
      S.face (f^[l] (S.discBase j)) = Sum.inr j := fun l hl => by
    have hat : ∀ l, l ≤ p → ∀ d : K.Dart, d.1.1 = z l → S.face d = Sum.inr j →
        d.1 = (z l, z (l + 1)) := fun l hl d hd hf => by
      obtain ⟨d', hd', hdd'⟩ := hz l hl
      rw [hc.freeUnique d d' ((isFree_iff hT S d).2 ⟨j, hf⟩) hd' (by rw [hd, hdd']), hdd']
    induction l with
    | zero => exact ⟨hat 0 hl _ ((S.vert_discBase j).trans h₀.symm) (S.face_discBase j),
        S.face_discBase j⟩
    | succ l ih =>
      obtain ⟨ih₁, ih₂⟩ := ih (by omega)
      rw [Function.iterate_succ_apply']
      have hface := (face_next S (f^[l] (S.discBase j))).trans ih₂
      exact ⟨hat _ hl _ ((fst_next S _).trans (congrArg Prod.snd ih₁)) hface, hface⟩
  have hback : f^[p] (S.discBase j) = S.discBase j := by
    refine S.disc_vertex_inj _ _ j j (key p le_rfl).2 (S.face_discBase j) ?_
    rw [(key p le_rfl).1, hper, h₀]
    exact (S.vert_discBase j).symm
  show (StringNet.walk S.toMap (S.discBase j)).map (·.1) = _
  rw [StringNet.walk_eq_iterate S.toMap (n := p) hp hback fun l hl hl0 hcon => hmin l hl0 hl <| by
    rw [h₀, ← S.vert_discBase j, ← hcon]
    exact (congrArg Prod.fst (key l hl.le).1).symm]
  refine List.ext_getElem (by simp) fun l hl _ => ?_
  simp only [List.getElem_map, List.getElem_iterate, List.getElem_range]
  exact (key l (by simpa using hl.le)).1

end TuraevViro.Surfaces
