/-
The bands of a disjoint union of banded surfaces.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Bridge.ClosureUnique
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.SumComplex
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Bands

/-!
# Intermediate surfaces of a disjoint union

When a banded surface is the disjoint union of two banded ones, rims and circles included, the
surface with the bands of some circles is the disjoint union of the two with theirs.

## Main results

* `TuraevViro.Surfaces.mem_bandComplex_image_iff`: its simplices in one part.
* `TuraevViro.Surfaces.isDisjointUnion_bandComplex`: **the intermediate surfaces.**
-/

open PreAbstractSimplicialComplex Function
open ShortProofs.TuraevViro (IsDisjointUnion)

noncomputable section

namespace TuraevViro.Surfaces

variable {n n₁ n₂ N N₁ N₂ : ℕ} {J J₁ J₂ : Type} {gA gR : Fin N → Fin n}
  {gA₁ gR₁ : Fin N₁ → Fin n₁} {gA₂ gR₂ : Fin N₂ → Fin n₂} {col : Fin N → J}
  {col₁ : Fin N₁ → J₁} {col₂ : Fin N₂ → J₂} {F : Fin n₁ → Fin n} {F' : Fin n₂ → Fin n}
  {φ : Fin N₁ → Fin N} {φ' : Fin N₂ → Fin N} {f : J₁ → J} {f' : J₂ → J}
  {K K₀ : PreAbstractSimplicialComplex (Fin n)} {K₁ L₁ : PreAbstractSimplicialComplex (Fin n₁)}
  {K₂ L₂ : PreAbstractSimplicialComplex (Fin n₂)}

/-- A vertex of one part is on a rim of the union exactly when it is on one of the part. -/
theorem isOnRim_map_iff (hF : Injective F) (hdis : ∀ x y, F x ≠ F' y)
    (hcov : ∀ w, (∃ u, φ u = w) ∨ ∃ u, φ' u = w) (hA : ∀ u, gA (φ u) = F (gA₁ u))
    (hR : ∀ u, gR (φ u) = F (gR₁ u)) (hA' : ∀ u, gA (φ' u) = F' (gA₂ u))
    (hR' : ∀ u, gR (φ' u) = F' (gR₂ u)) (hcol : ∀ u, col (φ u) = f (col₁ u)) {j : J}
    {x : Fin n₁} :
    IsOnRim gA gR col j (F x) ↔ ∃ j₁, f j₁ = j ∧ IsOnRim gA₁ gR₁ col₁ j₁ x := by
  refine ⟨?_, ?_⟩
  · rintro ⟨w, rfl, hw⟩
    rcases hcov w with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · refine ⟨col₁ u, (hcol u).symm, u, rfl, ?_⟩
      rw [hA, hR] at hw
      exact hw.imp (fun e => hF e) fun e => hF e
    · rw [hA', hR'] at hw
      exact hw.elim (fun e => absurd e (hdis _ _)) fun e => absurd e (hdis _ _)
  · rintro ⟨_, rfl, u, rfl, hu⟩
    exact ⟨φ u, hcol u, hu.imp (fun e => by rw [hA, e]) fun e => by rw [hR, e]⟩

/-- **The simplices of an intermediate surface in one part.** -/
theorem mem_bandComplex_image_iff (hF : Injective F) (hdis : ∀ x y, F x ≠ F' y)
    (hcov : ∀ w, (∃ u, φ u = w) ∨ ∃ u, φ' u = w) (hA : ∀ u, gA (φ u) = F (gA₁ u))
    (hR : ∀ u, gR (φ u) = F (gR₁ u)) (hA' : ∀ u, gA (φ' u) = F' (gA₂ u))
    (hR' : ∀ u, gR (φ' u) = F' (gR₂ u)) (hcol : ∀ u, col (φ u) = f (col₁ u)) (hf : Injective f)
    {a : Finset (Fin n₁)} (hK : a.image F ∈ K.faces ↔ a ∈ K₁.faces)
    (hK₀ : a.image F ∈ K₀.faces ↔ a ∈ L₁.faces) {S : Set J} {S₁ : Set J₁}
    (hS : ∀ j, f j ∈ S ↔ j ∈ S₁) (ha : a.Nonempty) :
    a.image F ∈ (bandComplex K K₀ gA gR col S).faces ↔
      a ∈ (bandComplex K₁ L₁ gA₁ gR₁ col₁ S₁).faces := by
  obtain ⟨x₀, hx₀⟩ := ha
  refine and_congr hK (or_congr hK₀ ⟨fun ⟨j, hj, hall⟩ => ?_, fun ⟨j, hj, hall⟩ =>
    ⟨f j, (hS j).2 hj, fun y hy => ?_⟩⟩)
  · obtain ⟨j₁, rfl, -⟩ := (isOnRim_map_iff hF hdis hcov hA hR hA' hR' hcol).1
      (hall _ (Finset.mem_image_of_mem F hx₀))
    refine ⟨j₁, (hS j₁).1 hj, fun x hx => ?_⟩
    obtain ⟨j₂, e, hr⟩ := (isOnRim_map_iff hF hdis hcov hA hR hA' hR' hcol).1
      (hall _ (Finset.mem_image_of_mem F hx))
    exact hf e ▸ hr
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    exact (isOnRim_map_iff hF hdis hcov hA hR hA' hR' hcol).2 ⟨j, rfl, hall x hx⟩

/-- The simplices of a part that go to those of a union of two complexes. -/
theorem image_mem_iff_of_union (hF : Injective F) (hdis : ∀ x y, F x ≠ F' y)
    (hK : ∀ s, s ∈ K.faces ↔
      (∃ a ∈ K₁.faces, a.image F = s) ∨ ∃ b ∈ K₂.faces, b.image F' = s)
    {a : Finset (Fin n₁)} (ha : a.Nonempty) : a.image F ∈ K.faces ↔ a ∈ K₁.faces := by
  refine (hK _).trans ⟨fun h => ?_, fun h => Or.inl ⟨a, h, rfl⟩⟩
  rcases h with ⟨t, ht, e⟩ | ⟨t, -, e⟩
  · exact Finset.image_injective hF e ▸ ht
  · obtain ⟨x, hx⟩ := ha
    obtain ⟨y, -, hy⟩ := Finset.mem_image.1 (e.symm ▸ Finset.mem_image_of_mem F hx)
    exact absurd hy.symm (hdis x y)

/-- The discs of the intermediate surface of a part among those of the union. -/
def stageDiscMap {ι ι₁ : Type} (j : ι₁ → ι) (f : J₁ → J) {S : Set J} {S₁ : Set J₁}
    (hS : ∀ j, f j ∈ S ↔ j ∈ S₁) : ι₁ ⊕ {j : J₁ // j ∉ S₁} × Bool → ι ⊕ {j : J // j ∉ S} × Bool :=
  Sum.map j (Prod.map (Subtype.map f fun j hj h => hj ((hS j).1 h)) id)

variable {P : Set (Fin 3 → Fin n)} {P₁ : Set (Fin 3 → Fin n₁)} {P₂ : Set (Fin 3 → Fin n₂)}
  {ι ι₁ ι₂ : Type} {v : ι → Fin n} {v₁ : ι₁ → Fin n₁} {v₂ : ι₂ → Fin n₂} {jd : ι₁ → ι}
  {jd' : ι₂ → ι} {mk : J → Fin N} {mk₁ : J₁ → Fin N₁} {mk₂ : J₂ → Fin N₂}
  {T : DiscClosure K P v} {T₁ : DiscClosure K₁ P₁ v₁} {T₂ : DiscClosure K₂ P₂ v₂}
  {S : Set J} {S₁ : Set J₁} {S₂ : Set J₂}
  {U : DiscClosure (bandComplex K K₀ gA gR col S) (bandOrientation K P K₀ gA gR col S)
    (bandMarked v gA gR mk S)}
  {U₁ : DiscClosure (bandComplex K₁ L₁ gA₁ gR₁ col₁ S₁)
    (bandOrientation K₁ P₁ L₁ gA₁ gR₁ col₁ S₁) (bandMarked v₁ gA₁ gR₁ mk₁ S₁)}
  {U₂ : DiscClosure (bandComplex K₂ L₂ gA₂ gR₂ col₂ S₂)
    (bandOrientation K₂ P₂ L₂ gA₂ gR₂ col₂ S₂) (bandMarked v₂ gA₂ gR₂ mk₂ S₂)}

/-- **The intermediate surfaces of a disjoint union** of banded surfaces. -/
theorem isDisjointUnion_bandComplex (hT : IsDisjointUnion T T₁ T₂ F F' jd jd')
    (hK₀ : ∀ s, s ∈ K₀.faces ↔
      (∃ a ∈ L₁.faces, a.image F = s) ∨ ∃ b ∈ L₂.faces, b.image F' = s)
    (hv : ∀ a, v (jd a) = F (v₁ a)) (hv' : ∀ a, v (jd' a) = F' (v₂ a))
    (hcov : ∀ w, (∃ u, φ u = w) ∨ ∃ u, φ' u = w) (hA : ∀ u, gA (φ u) = F (gA₁ u))
    (hR : ∀ u, gR (φ u) = F (gR₁ u)) (hA' : ∀ u, gA (φ' u) = F' (gA₂ u))
    (hR' : ∀ u, gR (φ' u) = F' (gR₂ u)) (hcol : ∀ u, col (φ u) = f (col₁ u))
    (hcol' : ∀ u, col (φ' u) = f' (col₂ u)) (hmk : ∀ j, mk (f j) = φ (mk₁ j))
    (hmk' : ∀ j, mk (f' j) = φ' (mk₂ j)) (hf : Bijective (Sum.elim f f'))
    (hS : ∀ j, f j ∈ S ↔ j ∈ S₁) (hS' : ∀ j, f' j ∈ S ↔ j ∈ S₂) :
    IsDisjointUnion U U₁ U₂ F F' (stageDiscMap jd f hS) (stageDiscMap jd' f' hS') := by
  classical
  have hdis := hT.disjoint
  have hdis' : ∀ x y, F' x ≠ F y := fun x y => (hdis y x).symm
  have hcov' : ∀ w, (∃ u, φ' u = w) ∨ ∃ u, φ u = w := fun w => (hcov w).symm
  have hFi := hT.left.strictMono.injective
  have hFi' := hT.right.strictMono.injective
  have hfi : Injective f := fun x y e =>
    Sum.inl_injective (hf.1 (a₁ := Sum.inl x) (a₂ := Sum.inl y) e)
  have hfi' : Injective f' := fun x y e =>
    Sum.inr_injective (hf.1 (a₁ := Sum.inr x) (a₂ := Sum.inr y) e)
  have hK : ∀ s, s ∈ K.faces ↔
      (∃ a ∈ K₁.faces, a.image F = s) ∨ ∃ b ∈ K₂.faces, b.image F' = s := fun s =>
    ⟨hT.cover s, fun h => h.elim (fun ⟨a, ha, e⟩ => e ▸ hT.left.image_mem a ha)
      fun ⟨b, hb, e⟩ => e ▸ hT.right.image_mem b hb⟩
  have h₁ : ∀ a : Finset (Fin n₁), a.Nonempty →
      (a.image F ∈ (bandComplex K K₀ gA gR col S).faces ↔
        a ∈ (bandComplex K₁ L₁ gA₁ gR₁ col₁ S₁).faces) := fun a ha =>
    mem_bandComplex_image_iff hFi hdis hcov hA hR hA' hR' hcol hfi
      (image_mem_iff_of_union hFi hdis hK ha) (image_mem_iff_of_union hFi hdis hK₀ ha) hS ha
  have h₂ : ∀ b : Finset (Fin n₂), b.Nonempty →
      (b.image F' ∈ (bandComplex K K₀ gA gR col S).faces ↔
        b ∈ (bandComplex K₂ L₂ gA₂ gR₂ col₂ S₂).faces) := fun b hb =>
    mem_bandComplex_image_iff hFi' hdis' hcov' hA' hR' hA hR hcol' hfi'
      (image_mem_iff_of_union hFi' hdis' (fun s => (hK s).trans or_comm) hb)
      (image_mem_iff_of_union hFi' hdis' (fun s => (hK₀ s).trans or_comm) hb) hS' hb
  refine (ShortProofs.TuraevViro.exists_unionClosure
    (K := bandComplex K K₀ gA gR col S) (P := bandOrientation K P K₀ gA gR col S)
    (v := bandMarked v gA gR mk S) U₁ U₂ hT.left.strictMono hT.right.strictMono hdis
    (fun x => (hT.bijective_vert.2 x).elim fun y hy => by
      rcases y with y | y <;> [exact Or.inl ⟨y, hy⟩; exact Or.inr ⟨y, hy⟩])
    (fun s => ⟨fun hs => ?_, fun h => ?_⟩) (fun t => ?_) (fun t => ?_)
    (j₁ := stageDiscMap jd f hS) (j₂ := stageDiscMap jd' f' hS') ?_ ?_ ?_).elim
      fun U' hU' => ?_
  · rcases hT.cover s hs.1 with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · exact Or.inl ⟨a, (h₁ a (K₁.isRelLowerSet_faces ha).1).1 hs, rfl⟩
    · exact Or.inr ⟨b, (h₂ b (K₂.isRelLowerSet_faces hb).1).1 hs, rfl⟩
  · rcases h with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · exact (h₁ a (K₁.isRelLowerSet_faces ha.1).1).2 ha
    · exact (h₂ b (K₂.isRelLowerSet_faces hb.1).1).2 hb
  · rw [mem_bandOrientation, mem_bandOrientation,
      hT.left.orientation ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1⟩]
    refine and_congr_right fun _ => ?_
    rw [show ({F t.1.1, F t.1.2.1, F t.1.2.2} : Finset (Fin n)) =
      ({t.1.1, t.1.2.1, t.1.2.2} : Finset (Fin n₁)).image F by simp]
    exact h₁ _ (Finset.insert_nonempty _ _)
  · rw [mem_bandOrientation, mem_bandOrientation,
      hT.right.orientation ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1⟩]
    refine and_congr_right fun _ => ?_
    rw [show ({F' t.1.1, F' t.1.2.1, F' t.1.2.2} : Finset (Fin n)) =
      ({t.1.1, t.1.2.1, t.1.2.2} : Finset (Fin n₂)).image F' by simp]
    exact h₂ _ (Finset.insert_nonempty _ _)
  · refine ⟨Injective.sumElim ?_ ?_ ?_, ?_⟩
    · exact Sum.map_injective.2 ⟨fun x y e => Sum.inl_injective
        (hT.discs.1 (a₁ := Sum.inl x) (a₂ := Sum.inl y) e),
        Injective.prodMap (Subtype.map_injective _ hfi) injective_id⟩
    · exact Sum.map_injective.2 ⟨fun x y e => Sum.inr_injective
        (hT.discs.1 (a₁ := Sum.inr x) (a₂ := Sum.inr y) e),
        Injective.prodMap (Subtype.map_injective _ hfi') injective_id⟩
    · intro x y e
      rcases x with x | ⟨⟨j, _⟩, b⟩ <;> rcases y with y | ⟨⟨j', _⟩, b'⟩
      · exact Sum.inl_ne_inr (hT.discs.1 (a₁ := Sum.inl x) (a₂ := Sum.inr y) (Sum.inl_injective e))
      · exact Sum.inl_ne_inr e
      · exact Sum.inr_ne_inl e
      · exact Sum.inl_ne_inr (hf.1 (a₁ := Sum.inl j) (a₂ := Sum.inr j')
          (congrArg Subtype.val (Prod.ext_iff.1 (Sum.inr_injective e)).1))
    · rintro (x | ⟨⟨j, hj⟩, b⟩)
      · obtain ⟨y | y, rfl⟩ := hT.discs.2 x
        exacts [⟨Sum.inl (Sum.inl y), rfl⟩, ⟨Sum.inr (Sum.inl y), rfl⟩]
      · obtain ⟨y | y, rfl⟩ := hf.2 j
        exacts [⟨Sum.inl (Sum.inr (⟨y, fun h => hj ((hS y).2 h)⟩, b)), rfl⟩,
          ⟨Sum.inr (Sum.inr (⟨y, fun h => hj ((hS' y).2 h)⟩, b)), rfl⟩]
  · rintro (x | ⟨⟨j, -⟩, b⟩)
    · exact hv x
    · cases b
      exacts [(congrArg gR (hmk j)).trans (hR _), (congrArg gA (hmk j)).trans (hA _)]
  · rintro (x | ⟨⟨j, -⟩, b⟩)
    · exact hv' x
    · cases b
      exacts [(congrArg gR (hmk' j)).trans (hR' _), (congrArg gA (hmk' j)).trans (hA' _)]
  · exact ShortProofs.TuraevViro.subsingleton_discClosure.elim U' U ▸ hU'

end TuraevViro.Surfaces

end
