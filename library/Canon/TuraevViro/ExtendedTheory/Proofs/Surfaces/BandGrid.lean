/-
Two families of bands on one surface.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Bands

/-!
# A surface banded along two families of circles

When one surface is banded along two families of circles without a common vertex on their rims,
the surface with the bands of some circles of the second family only is banded along the first,
its part being the part of the first family with those bands of the second.

## Main results

* `TuraevViro.Surfaces.IsBanded.isCoherent_part`: the part of both families.
* `TuraevViro.Surfaces.IsBanded.bandComplex_isBanded`: **one family beside some of the other.**
* `TuraevViro.Surfaces.IsBanded.bandComplex_grid`: the two orders give one surface.
-/

open PreAbstractSimplicialComplex TuraevViro.Excision

noncomputable section

namespace TuraevViro.Surfaces

variable {n N N' : ℕ} {J J' : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {K₁ K₂ : PreAbstractSimplicialComplex (Fin n)}
  {P₁ P₂ : Set (Fin 3 → Fin n)} {gA gR : Fin N → Fin n} {gA' gR' : Fin N' → Fin n}
  {col : Fin N → J} {col' : Fin N' → J'} {nxt : Equiv.Perm (Fin N)} {nxt' : Equiv.Perm (Fin N')}
  (h₁ : IsBanded K P K₁ P₁ gA gR col nxt) (h₂ : IsBanded K P K₂ P₂ gA' gR' col' nxt')
  (hdisj : ∀ u w, gA u ≠ gA' w ∧ gA u ≠ gR' w ∧ gR u ≠ gA' w ∧ gR u ≠ gR' w)

namespace IsBanded

include hdisj in
/-- No vertex is on rims of both families. -/
theorem not_isOnRim_both {x : Fin n} {i : J} {j : J'} (hi : IsOnRim gA gR col i x) :
    ¬ IsOnRim gA' gR' col' j x := by
  rintro ⟨w, -, hw⟩
  obtain ⟨u, -, hu⟩ := hi
  obtain ⟨d₁, d₂, d₃, d₄⟩ := hdisj u w
  rcases hu with hu | hu <;> rcases hw with hw | hw
  exacts [d₁ (hu.symm.trans hw), d₂ (hu.symm.trans hw), d₃ (hu.symm.trans hw),
    d₄ (hu.symm.trans hw)]

include h₁ in
/-- Off the rims of a family every simplex is in its part. -/
theorem mem_part_of_off {x : Fin n} (hx : ∀ i, ¬ IsOnRim gA gR col i x) {s : Finset (Fin n)}
    (hs : s ∈ K.faces) (hxs : x ∈ s) : s ∈ K₁.faces :=
  (h₁.split s hs).resolve_right fun ⟨i, hi⟩ => hx i (hi x hxs)

include h₁ h₂ hdisj in
/-- **The part of both families**, with some bands of the second, is coherent. -/
theorem isCoherent_part (S : Set J') :
    IsCoherent (bandComplex K₁ K₂ gA' gR' col' S)
      (bandOrientation K₁ P₁ K₂ gA' gR' col' S) := by
  refine IsCoherent.of_starMaps (fun _ _ _ hp => hp.2) fun x => ?_
  by_cases hopen : ∃ j ∉ S, IsOnRim gA' gR' col' j x
  · obtain ⟨j, hj, hx⟩ := hopen
    have hoff : ∀ i, ¬ IsOnRim gA gR col i x := fun i hi => not_isOnRim_both hdisj hi hx
    refine ⟨n, K₂, P₂, id, x, h₂.coherent₀, ?_, rfl⟩
    have hmem : ∀ s ∈ (bandComplex K₁ K₂ gA' gR' col' S).faces, x ∈ s → s ∈ K₂.faces :=
      fun s hs hxs => hs.2.resolve_right fun ⟨i, hi, hall⟩ =>
        hj (h₂.isOnRim_unique (hall x hxs) hx ▸ hi)
    refine ⟨Function.injective_id, fun s hs hxs => ?_, fun s hs hxs =>
      ⟨s, hmem s hs hxs, Finset.image_id⟩, fun a b c habc => ⟨fun hp => ?_, fun hp => ?_⟩⟩
    · rw [Finset.image_id]
      exact ⟨h₁.mem_part_of_off hoff (h₂.le s hs) hxs, Or.inl hs⟩
    · exact (h₂.orientation_iff _ _ _).2 ⟨h₁.orientation _ _ _ hp.1,
        hmem _ hp.2 (by rcases habc with rfl | rfl | rfl <;> simp)⟩
    · obtain ⟨hP, hf⟩ := (h₂.orientation_iff _ _ _).1 hp
      have hf₁ := h₁.mem_part_of_off hoff (h₂.le _ hf)
        (show x ∈ _ by rcases habc with rfl | rfl | rfl <;> simp)
      exact ⟨(h₁.orientation_iff _ _ _).2 ⟨hP, hf₁⟩, hf₁, Or.inl hf⟩
  · refine ⟨n, K₁, P₁, id, x, h₁.coherent₀, ?_, rfl⟩
    have hmem : ∀ s ∈ K₁.faces, x ∈ s → s ∈ (bandComplex K₁ K₂ gA' gR' col' S).faces := by
      intro s hs hxs
      by_cases hj : ∃ j, IsOnRim gA' gR' col' j x
      · obtain ⟨j, hj⟩ := hj
        have hjS : j ∈ S := not_not.1 fun h => hopen ⟨j, h, hj⟩
        exact ⟨hs, (h₂.mem_of_isOnRim hjS hj (h₁.le s hs) hxs).2⟩
      · exact ⟨hs, Or.inl (h₂.mem_part_of_off (fun i hi => hj ⟨i, hi⟩) (h₁.le s hs) hxs)⟩
    exact ⟨Function.injective_id, fun s hs hxs => by rw [Finset.image_id]; exact hmem s hs hxs,
      fun s hs _ => ⟨s, hs.1, Finset.image_id⟩, fun a b c habc => ⟨fun hp => hp.1, fun hp =>
        ⟨hp, hmem _ (h₁.coherent₀.triangle _ _ _ hp).2.2.2
          (by rcases habc with rfl | rfl | rfl <;> simp)⟩⟩⟩

include h₁ h₂ hdisj in
/-- **One family beside some of the other.** -/
theorem bandComplex_isBanded (S : Set J') :
    IsBanded (bandComplex K K₂ gA' gR' col' S) (bandOrientation K P K₂ gA' gR' col' S)
      (bandComplex K₁ K₂ gA' gR' col' S) (bandOrientation K₁ P₁ K₂ gA' gR' col' S)
      gA gR col nxt := by
  have hrim : ∀ {x : Fin n} {u : Fin N}, x = gA u ∨ x = gR u → ∀ {s : Finset (Fin n)},
      s ∈ K.faces → x ∈ s → s ∈ K₂.faces := fun {x u} hx {s} hs hxs =>
    h₂.mem_part_of_off (fun j => not_isOnRim_both hdisj (i := col u) ⟨u, rfl, hx⟩) hs hxs
  exact {
    coherent := h₂.isCoherent S
    coherent₀ := isCoherent_part h₁ h₂ hdisj S
    le := fun s hs => ⟨h₁.le s hs.1, hs.2⟩
    orientation := fun a b c hp => ⟨h₁.orientation _ _ _ hp.1, h₁.le _ hp.2.1, hp.2.2⟩
    strictMono := h₁.strictMono
    apart := fun s hs => h₁.apart s hs.1
    split := fun s hs => (h₁.split s hs.1).imp_left fun h => ⟨h, hs.2⟩
    col_nxt := h₁.col_nxt
    connected := h₁.connected
    free_next := fun u => by
      obtain ⟨d, hd, hd₁⟩ := h₁.free_next u
      have hf := hrim (Or.inr (congrArg Prod.fst hd₁)) (h₁.le _ d.2.2)
        (Finset.mem_insert_self _ _)
      exact ⟨⟨d.1, d.2.1, d.2.2, Or.inl hf⟩, fun c hc => hd c hc.1, hd₁⟩
    edge := fun u => ⟨h₁.edge u, Or.inl (hrim (Or.inl rfl) (h₁.le _ (h₁.edge u))
      (Finset.mem_insert_self _ _))⟩
    square := fun u => ⟨⟨(h₁.square u).1,
        Or.inl (hrim (Or.inr rfl) (h₁.square u).1 (Finset.mem_insert_self _ _))⟩,
      (h₁.square u).2, Or.inl (hrim (Or.inl rfl) (h₁.square u).2 (Finset.mem_insert_self _ _))⟩
    square_cases := fun a b c hab hac hbc hf hno =>
      h₁.square_cases a b c hab hac hbc hf.1 fun hf₁ => hno ⟨hf₁, hf.2⟩
    free_off := fun d hd u => by
      refine not_or.1 fun hu => ?_
      have hfree := h₂.isFree_whole hd fun w => not_or.1 fun hw =>
        not_isOnRim_both hdisj (i := col u) ⟨u, rfl, hu⟩ (j := col' w) ⟨w, rfl, hw⟩
      exact hu.elim (h₁.free_off _ hfree u).1 (h₁.free_off _ hfree u).2 }

/-- **The two orders give one surface.** -/
theorem bandComplex_grid (S : Set J) (S' : Set J') :
    bandComplex (bandComplex K K₂ gA' gR' col' S') (bandComplex K₁ K₂ gA' gR' col' S') gA gR col
        S = bandComplex (bandComplex K K₁ gA gR col S) (bandComplex K₂ K₁ gA gR col S) gA' gR'
          col' S' ∧
      bandOrientation (bandComplex K K₂ gA' gR' col' S') (bandOrientation K P K₂ gA' gR' col' S')
          (bandComplex K₁ K₂ gA' gR' col' S') gA gR col S =
        bandOrientation (bandComplex K K₁ gA gR col S) (bandOrientation K P K₁ gA gR col S)
          (bandComplex K₂ K₁ gA gR col S) gA' gR' col' S' := by
  have key : ∀ s, s ∈ (bandComplex (bandComplex K K₂ gA' gR' col' S')
      (bandComplex K₁ K₂ gA' gR' col' S') gA gR col S).faces ↔
      s ∈ (bandComplex (bandComplex K K₁ gA gR col S) (bandComplex K₂ K₁ gA gR col S) gA' gR'
        col' S').faces := fun s => by
    show (s ∈ K.faces ∧ _) ∧ ((s ∈ K₁.faces ∧ _) ∨ _) ↔
      (s ∈ K.faces ∧ _) ∧ ((s ∈ K₂.faces ∧ _) ∨ _)
    constructor <;> rintro ⟨⟨hs, h⟩, h'⟩
    · rcases h' with ⟨h', -⟩ | h'
      · exact ⟨⟨hs, Or.inl h'⟩, h.imp (fun h => ⟨h, Or.inl h'⟩) id⟩
      · exact ⟨⟨hs, Or.inr h'⟩, h.imp (fun h => ⟨h, Or.inr h'⟩) id⟩
    · rcases h' with ⟨h', -⟩ | h'
      · exact ⟨⟨hs, Or.inl h'⟩, h.imp (fun h => ⟨h, Or.inl h'⟩) id⟩
      · exact ⟨⟨hs, Or.inr h'⟩, h.imp (fun h => ⟨h, Or.inr h'⟩) id⟩
  refine ⟨PreAbstractSimplicialComplex.ext (Set.ext key), Set.ext fun t => ?_⟩
  exact ⟨fun ⟨⟨hP, _⟩, hf⟩ => ⟨⟨hP, ((key _).1 hf).1⟩, (key _).1 hf⟩,
    fun ⟨⟨hP, _⟩, hf⟩ => ⟨⟨hP, ((key _).2 hf).1⟩, (key _).2 hf⟩⟩

end IsBanded

end TuraevViro.Surfaces
