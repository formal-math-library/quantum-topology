/-
Free sides of a part of a disjoint union.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.Closure
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Fans

/-!
# The free sides of a disjoint union

A part of a coherently oriented surface has all its positive orderings positive in the whole, and
a free side of a part of a disjoint union is free in it.

## Main results

* `TuraevViro.Surfaces.positive_map_of_isPart`: the positive orderings of a part.
* `TuraevViro.Surfaces.exists_free_left`, `exists_free_right`: **free sides of the parts.**
-/

open PreAbstractSimplicialComplex
open ShortProofs.TuraevViro (IsPart IsDisjointUnion)

namespace TuraevViro.Surfaces

variable {n n₁ n₂ : ℕ} {ι ι₁ ι₂ : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K₁ : PreAbstractSimplicialComplex (Fin n₁)}
  {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι₁ → Fin n₁} {K₂ : PreAbstractSimplicialComplex (Fin n₂)}
  {P₂ : Set (Fin 3 → Fin n₂)} {v₂ : ι₂ → Fin n₂} {S : DiscClosure K P v}
  {S₁ : DiscClosure K₁ P₁ v₁} {S₂ : DiscClosure K₂ P₂ v₂} {i : Fin n₁ → Fin n}
  {i' : Fin n₂ → Fin n} {j : ι₁ → ι} {j' : ι₂ → ι}

/-- **The positive orderings of a part are positive in the whole.** -/
theorem positive_map_of_isPart (h : IsPart S S₁ i j) (hc : IsCoherent K P)
    (hc₁ : IsCoherent K₁ P₁) {a b c : Fin n₁} (hp : ![a, b, c] ∈ P₁) :
    ![i a, i b, i c] ∈ P := by
  have first : ∀ x y z, x < y → x < z → ![x, y, z] ∈ P₁ → ![i x, i y, i z] ∈ P :=
    fun x y z hxy hxz hp => by
      obtain ⟨-, -, hyz, hf⟩ := hc₁.triangle _ _ _ hp
      rcases hyz.lt_or_gt with hyz | hzy
      · exact (h.orientation ⟨(x, y, z), hxy, hyz, hf⟩).2 hp
      · have hf' : ({x, z, y} : Finset (Fin n₁)) ∈ K₁.faces := by rwa [Finset.pair_comm z y]
        refine (hc.positive _ _ _ (h.strictMono hxy).ne (h.strictMono hxz).ne
          (h.strictMono hzy).ne' (by simpa using h.image_mem _ hf)).resolve_right fun hq => ?_
        exact hc₁.asymm _ _ _ hp ((h.orientation ⟨(x, z, y), hxz, hzy, hf'⟩).1 hq)
  obtain ⟨hab, hac, hbc, -⟩ := hc₁.triangle _ _ _ hp
  rcases hab.lt_or_gt with hab | hba <;> rcases hac.lt_or_gt with hac | hca
  · exact first a b c hab hac hp
  · exact hc.rotate _ _ _ (first c a b hca (hca.trans hab) (hc₁.rotate _ _ _ (hc₁.rotate _ _ _ hp)))
  · exact hc.rotate _ _ _ (hc.rotate _ _ _ (first b c a (hba.trans hac) hba
      (hc₁.rotate _ _ _ hp)))
  · rcases hbc.lt_or_gt with hbc | hcb
    · exact hc.rotate _ _ _ (hc.rotate _ _ _ (first b c a hbc hba (hc₁.rotate _ _ _ hp)))
    · exact hc.rotate _ _ _ (first c a b hca hcb (hc₁.rotate _ _ _ (hc₁.rotate _ _ _ hp)))

/-- A free side of a part is free in the whole when no other triangle contains it. -/
theorem exists_free_of_isPart (h : IsPart S S₁ i j) (hc : IsCoherent K P)
    (hc₁ : IsCoherent K₁ P₁)
    (hcov : ∀ s ∈ K.faces, ∀ x, i x ∈ s → ∃ a ∈ K₁.faces, a.image i = s)
    {d : K₁.Dart} (hd : IsFree P₁ d) :
    ∃ e : K.Dart, IsFree P e ∧ e.1 = (i d.1.1, i d.1.2) := by
  refine ⟨h.mapDart d, fun c hp => ?_, rfl⟩
  change ![i d.1.1, i d.1.2, c] ∈ P at hp
  obtain ⟨hxy, hxc, hyc, hf⟩ := hc.triangle _ _ _ hp
  obtain ⟨a, ha, he⟩ := hcov _ hf d.1.1 (by simp)
  obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 (he.symm.subset (by simp : c ∈ _))
  have hf' : ({d.1.1, d.1.2, c'} : Finset (Fin n₁)) ∈ K₁.faces := by
    rwa [← Finset.image_injective h.strictMono.injective
      (he.trans (show _ = ({d.1.1, d.1.2, c'} : Finset (Fin n₁)).image i by simp))]
  rcases hc₁.positive _ _ _ (ne_of_apply_ne i hxy) (ne_of_apply_ne i hxc) (ne_of_apply_ne i hyc)
    hf' with hq | hq
  · exact hd c' hq
  · exact hc.asymm _ _ _ hp (positive_map_of_isPart h hc hc₁ hq)

/-- **A free side of the first part** is free in the union. -/
theorem exists_free_left (h : IsDisjointUnion S S₁ S₂ i i' j j') (hc : IsCoherent K P)
    (hc₁ : IsCoherent K₁ P₁) {d : K₁.Dart} (hd : IsFree P₁ d) :
    ∃ e : K.Dart, IsFree P e ∧ e.1 = (i d.1.1, i d.1.2) :=
  exists_free_of_isPart h.left hc hc₁ (fun s hs x hx => (h.cover s hs).resolve_right
    fun ⟨b, _, hb⟩ => by
      obtain ⟨y, -, hy⟩ := Finset.mem_image.1 (hb.symm.subset hx)
      exact h.disjoint x y hy.symm) hd

/-- **A free side of the second part** is free in the union. -/
theorem exists_free_right (h : IsDisjointUnion S S₁ S₂ i i' j j') (hc : IsCoherent K P)
    (hc₂ : IsCoherent K₂ P₂) {d : K₂.Dart} (hd : IsFree P₂ d) :
    ∃ e : K.Dart, IsFree P e ∧ e.1 = (i' d.1.1, i' d.1.2) :=
  exists_free_of_isPart h.right hc hc₂ (fun s hs y hy => (h.cover s hs).resolve_left
    fun ⟨a, _, ha⟩ => by
      obtain ⟨x, -, hx⟩ := Finset.mem_image.1 (ha.symm.subset hy)
      exact h.disjoint x y hx) hd

end TuraevViro.Surfaces
