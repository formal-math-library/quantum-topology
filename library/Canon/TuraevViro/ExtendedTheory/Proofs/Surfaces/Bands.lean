/-
The surfaces between two pieces and their union along bands.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.LadderBand
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.StarModels

/-!
# Bands between two pieces of a surface, put in one circle at a time

A coherent complex is made of a part and of ladder bands between the rims `gR` and `gA` of that
part.  With the bands of some of the circles only it is again coherent, so it is a surface closed
by discs, two for each open circle; and one more band is a band closure, with a plan which only
depends on the circle and the order of its vertices.

## Main definitions

* `TuraevViro.Surfaces.IsBanded`: the data.
* `TuraevViro.Surfaces.bandComplex`, `bandOrientation`: the part and the bands of some circles.
* `TuraevViro.Surfaces.bandMarked`: the marked vertices of its discs.

## Main results

* `TuraevViro.Surfaces.IsBanded.isCoherent`: the intermediate complexes are coherent.
* `TuraevViro.Surfaces.IsBanded.nonempty_discClosure`: the intermediate surfaces.
-/

open PreAbstractSimplicialComplex

noncomputable section

namespace TuraevViro.Surfaces

variable {n N : ℕ} {J ι : Type}

/-- A vertex is on one of the two rims of the circle `j`. -/
def IsOnRim (gA gR : Fin N → Fin n) (col : Fin N → J) (j : J) (x : Fin n) : Prop :=
  ∃ u, col u = j ∧ (x = gA u ∨ x = gR u)

/-- The complex `K` is the part `K₀` with ladder bands between the rims `gR` and `gA`: the
successor `nxt` follows the free darts on the rim `gR`, every square has the diagonal from the
lower vertex of the rim `gA` to the upper one of `gR`, and there is nothing else. -/
structure IsBanded (K : PreAbstractSimplicialComplex (Fin n)) (P : Set (Fin 3 → Fin n))
    (K₀ : PreAbstractSimplicialComplex (Fin n)) (P₀ : Set (Fin 3 → Fin n))
    (gA gR : Fin N → Fin n) (col : Fin N → J) (nxt : Equiv.Perm (Fin N)) : Prop where
  coherent : IsCoherent K P
  coherent₀ : IsCoherent K₀ P₀
  le : ∀ s ∈ K₀.faces, s ∈ K.faces
  orientation : ∀ a b c, ![a, b, c] ∈ P₀ → ![a, b, c] ∈ P
  strictMono : StrictMono (Fin.addCases gR gA : Fin (N + N) → Fin n)
  apart : ∀ s ∈ K₀.faces, ∀ u w, gA u ∈ s → gR w ∈ s → False
  split : ∀ s ∈ K.faces, s ∈ K₀.faces ∨ ∃ j, ∀ x ∈ s, IsOnRim gA gR col j x
  col_nxt : ∀ u, col (nxt u) = col u
  connected : ∀ u w, col u = col w → ∃ l, (⇑nxt)^[l] u = w
  free_next : ∀ u, ∃ d : K₀.Dart, IsFree P₀ d ∧ d.1 = (gR u, gR (nxt u))
  edge : ∀ u, {gA (nxt u), gA u} ∈ K₀.faces
  square : ∀ u, {gR u, gR (nxt u), gA (min u (nxt u))} ∈ K.faces ∧
    {gA (nxt u), gA u, gR (max u (nxt u))} ∈ K.faces
  square_cases : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → {a, b, c} ∈ K.faces → {a, b, c} ∉ K₀.faces →
    ∃ u, ({a, b, c} : Finset (Fin n)) = {gR u, gR (nxt u), gA (min u (nxt u))} ∨
      ({a, b, c} : Finset (Fin n)) = {gA (nxt u), gA u, gR (max u (nxt u))}
  free_off : ∀ d : K.Dart, IsFree P d → ∀ u, d.1.1 ≠ gA u ∧ d.1.1 ≠ gR u

/-- The part and the bands of the circles in `S`. -/
def bandComplex (K K₀ : PreAbstractSimplicialComplex (Fin n)) (gA gR : Fin N → Fin n)
    (col : Fin N → J) (S : Set J) : PreAbstractSimplicialComplex (Fin n) where
  faces := {s | s ∈ K.faces ∧ (s ∈ K₀.faces ∨ ∃ j ∈ S, ∀ x ∈ s, IsOnRim gA gR col j x)}
  isRelLowerSet_faces := fun _ hs => ⟨(K.isRelLowerSet_faces hs.1).1, fun _ hts ht =>
    ⟨(K.isRelLowerSet_faces hs.1).2 hts ht, hs.2.imp (fun h => (K₀.isRelLowerSet_faces h).2 hts ht)
      fun ⟨j, hj, h⟩ => ⟨j, hj, fun x hx => h x (hts hx)⟩⟩⟩

/-- The orientations of the triangles of the part and the bands of the circles in `S`. -/
def bandOrientation (K : PreAbstractSimplicialComplex (Fin n)) (P : Set (Fin 3 → Fin n))
    (K₀ : PreAbstractSimplicialComplex (Fin n)) (gA gR : Fin N → Fin n) (col : Fin N → J)
    (S : Set J) : Set (Fin 3 → Fin n) :=
  {s | s ∈ P ∧ {s 0, s 1, s 2} ∈ (bandComplex K K₀ gA gR col S).faces}

/-- The marked vertices: the outer ones, and on both sides of every open circle. -/
def bandMarked (v : ι → Fin n) (gA gR : Fin N → Fin n) (mk : J → Fin N) (S : Set J) :
    ι ⊕ {j : J // j ∉ S} × Bool → Fin n :=
  Sum.elim v fun x => cond x.2 (gA (mk x.1)) (gR (mk x.1))

/-- A triple of the intermediate surface. -/
theorem mem_bandOrientation {K K₀ : PreAbstractSimplicialComplex (Fin n)}
    {P : Set (Fin 3 → Fin n)} {gA gR : Fin N → Fin n} {col : Fin N → J} {S : Set J}
    {a b c : Fin n} : ![a, b, c] ∈ bandOrientation K P K₀ gA gR col S ↔
      ![a, b, c] ∈ P ∧ {a, b, c} ∈ (bandComplex K K₀ gA gR col S).faces :=
  Iff.rfl

namespace IsBanded

variable {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
  {K₀ : PreAbstractSimplicialComplex (Fin n)} {P₀ : Set (Fin 3 → Fin n)} {gA gR : Fin N → Fin n}
  {col : Fin N → J} {nxt : Equiv.Perm (Fin N)} (h : IsBanded K P K₀ P₀ gA gR col nxt)
include h

/-- The rim `gR` comes before the rim `gA`. -/
theorem lt (u w : Fin N) : gR u < gA w := by
  have := h.strictMono (show Fin.castAdd N u < Fin.natAdd N w from
    Fin.lt_def.2 (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega))
  simpa only [Fin.addCases_left, Fin.addCases_right] using this

/-- The rim `gA` is embedded. -/
theorem injective_gA : Function.Injective gA := fun u w e => by
  have := h.strictMono.injective (a₁ := Fin.natAdd N u) (a₂ := Fin.natAdd N w)
    (by simpa only [Fin.addCases_right] using e)
  exact Fin.natAdd_injective _ _ this

/-- The rim `gR` is embedded. -/
theorem injective_gR : Function.Injective gR := fun u w e => by
  have := h.strictMono.injective (a₁ := Fin.castAdd N u) (a₂ := Fin.castAdd N w)
    (by simpa only [Fin.addCases_left] using e)
  exact Fin.castAdd_injective _ _ this

/-- A vertex is on the rims of one circle only. -/
theorem isOnRim_unique {i j : J} {x : Fin n} (hi : IsOnRim gA gR col i x)
    (hj : IsOnRim gA gR col j x) : i = j := by
  obtain ⟨u, rfl, hu | hu⟩ := hi <;> obtain ⟨w, rfl, hw | hw⟩ := hj <;> subst hu
  · rw [h.injective_gA hw]
  · exact absurd hw.symm (h.lt _ _).ne
  · exact absurd hw (h.lt _ _).ne
  · rw [h.injective_gR hw]

/-- The orientations of the part are those of the whole on its triangles. -/
theorem orientation_iff (a b c : Fin n) :
    ![a, b, c] ∈ P₀ ↔ ![a, b, c] ∈ P ∧ {a, b, c} ∈ K₀.faces := by
  refine ⟨fun hp => ⟨h.orientation _ _ _ hp, (h.coherent₀.triangle _ _ _ hp).2.2.2⟩,
    fun ⟨hp, hf⟩ => ?_⟩
  obtain ⟨hab, hac, hbc, -⟩ := h.coherent.triangle _ _ _ hp
  exact (h.coherent₀.positive _ _ _ hab hac hbc hf).resolve_right
    fun hq => h.coherent.asymm _ _ _ hp (h.orientation _ _ _ hq)

/-- The rim edges are edges. -/
theorem nxt_ne (u : Fin N) : nxt u ≠ u := fun e => by
  obtain ⟨d, -, hd⟩ := h.free_next u
  exact d.2.1 (by rw [hd, e])

/-- A circle has three sides at least. -/
theorem nxt_nxt_ne (u : Fin N) : nxt (nxt u) ≠ u := fun e => by
  obtain ⟨d, hd, hd₁⟩ := h.free_next u
  obtain ⟨d', hd', hd₁'⟩ := h.free_next (nxt u)
  rw [e] at hd₁'
  exact h.coherent₀.oneSided d hd
    ((Subtype.ext (hd₁'.trans (by simp [Dart.swap, hd₁])) : d' = d.swap) ▸ hd')

/-- **The two triangles of a square are positive** in the order of the rim `gR`. -/
theorem square_positive (u : Fin N) :
    ![gR u, gR (nxt u), gA (min u (nxt u))] ∈ P ∧
      ![gA (nxt u), gA u, gR (max u (nxt u))] ∈ P := by
  obtain ⟨hR, hA⟩ := h.square u
  obtain ⟨d, hd, hd₁⟩ := h.free_next u
  have hne := h.nxt_ne u
  have hRR : gR u ≠ gR (nxt u) := fun e => hne (h.injective_gR e).symm
  have hAA : gA (nxt u) ≠ gA u := fun e => hne (h.injective_gA e)
  obtain ⟨c, hc⟩ := Classical.not_forall_not.1 (h.coherent₀.oneSided d hd)
  simp only [Dart.swap, hd₁] at hc
  have hcP := h.orientation _ _ _ hc
  have hcA : ∀ w, gA w ≠ c := fun w e => h.apart _ (h.coherent₀.triangle _ _ _ hc).2.2.2 w u
    (by simp [e]) (by simp)
  have h₁ : ![gR u, gR (nxt u), gA (min u (nxt u))] ∈ P :=
    (h.coherent.positive _ _ _ hRR (h.lt _ _).ne (h.lt _ _).ne hR).resolve_right fun hq =>
      hcA _ (h.coherent.unique _ _ _ _ (h.coherent.rotate _ _ _
        (h.coherent.rotate _ _ _ hq)) hcP)
  refine ⟨h₁, ?_⟩
  rcases lt_or_gt_of_ne hne.symm with hlt | hlt
  · rw [min_eq_left hlt.le] at h₁
    rw [max_eq_right hlt.le] at hA ⊢
    refine (h.coherent.positive _ _ _ hAA (h.lt _ _).ne' (h.lt _ _).ne' hA).resolve_right
      fun hq => ?_
    have := h.coherent.unique _ _ _ _ (h.coherent.rotate _ _ _ h₁) (h.coherent.rotate _ _ _ hq)
    exact (h.lt u (nxt u)).ne this
  · rw [min_eq_right hlt.le] at h₁
    rw [max_eq_left hlt.le] at hA ⊢
    refine (h.coherent.positive _ _ _ hAA (h.lt _ _).ne' (h.lt _ _).ne' hA).resolve_right
      fun hq => ?_
    exact (h.lt (nxt u) u).ne (h.coherent.unique _ _ _ _
      (h.coherent.rotate _ _ _ (h.coherent.rotate _ _ _ h₁)) hq)

/-- The free dart of the part on the rim `gA`. -/
theorem free_prev (u : Fin N) :
    ∃ d : K₀.Dart, IsFree P₀ d ∧ d.1 = (gA (nxt u), gA u) := by
  refine ⟨⟨(gA (nxt u), gA u), fun e => h.nxt_ne u (h.injective_gA e), h.edge u⟩, ?_, rfl⟩
  intro c hc
  have he := h.coherent.unique _ _ _ _ (h.orientation _ _ _ hc) (h.square_positive u).2
  exact h.apart _ (h.coherent₀.triangle _ _ _ hc).2.2.2 u (max u (nxt u)) (by simp) (by simp [he])

variable {S : Set J}

/-- Where all simplices are kept the intermediate surface looks like the whole one. -/
theorem isStarMap_whole {x : Fin n}
    (hx : ∀ s ∈ K.faces, x ∈ s → s ∈ (bandComplex K K₀ gA gR col S).faces) :
    IsStarMap (bandComplex K K₀ gA gR col S) (bandOrientation K P K₀ gA gR col S) K P id x where
  injective := Function.injective_id
  mem s hs hxs := by rw [Finset.image_id]; exact hx s hs hxs
  exists_mem s hs _ := ⟨s, hs.1, Finset.image_id⟩
  orientation a b c habc := ⟨fun hp => hp.1, fun hp => ⟨hp, hx _ (h.coherent.triangle _ _ _ hp).2.2.2
    (by rcases habc with rfl | rfl | rfl <;> simp)⟩⟩

/-- Off the circles put in, the intermediate surface looks like the part. -/
theorem isStarMap_part {x : Fin n} (hx : ∀ j ∈ S, ¬ IsOnRim gA gR col j x) :
    IsStarMap (bandComplex K K₀ gA gR col S) (bandOrientation K P K₀ gA gR col S) K₀ P₀ id x where
  injective := Function.injective_id
  mem s hs _ := by rw [Finset.image_id]; exact ⟨h.le s hs, Or.inl hs⟩
  exists_mem s hs hxs := ⟨s, hs.2.resolve_right fun ⟨j, hj, hall⟩ => hx j hj (hall x hxs),
    Finset.image_id⟩
  orientation a b c habc := by
    refine ⟨fun hp => (h.orientation_iff _ _ _).2 ⟨hp.1, hp.2.2.resolve_right
      fun ⟨j, hj, hall⟩ => hx j hj (hall x ?_)⟩,
      fun hp => ⟨h.orientation _ _ _ hp, h.le _ ?_, Or.inl ?_⟩⟩
    · rcases habc with rfl | rfl | rfl <;> simp
    all_goals exact (h.coherent₀.triangle _ _ _ hp).2.2.2

/-- At a rim of a circle put in, every simplex is kept. -/
theorem mem_of_isOnRim {j : J} (hj : j ∈ S) {x : Fin n} (hx : IsOnRim gA gR col j x)
    {s : Finset (Fin n)} (hs : s ∈ K.faces) (hxs : x ∈ s) :
    s ∈ (bandComplex K K₀ gA gR col S).faces := by
  refine ⟨hs, (h.split s hs).imp_right fun ⟨i, hi⟩ => ?_⟩
  obtain rfl := h.isOnRim_unique hx (hi x hxs)
  exact ⟨j, hj, hi⟩

/-- **The intermediate complexes are coherent.** -/
theorem isCoherent (S : Set J) :
    IsCoherent (bandComplex K K₀ gA gR col S) (bandOrientation K P K₀ gA gR col S) := by
  refine IsCoherent.of_starMaps (fun _ _ _ hp => hp.2) fun x => ?_
  by_cases hx : ∃ j ∈ S, IsOnRim gA gR col j x
  · obtain ⟨j, hj, hx⟩ := hx
    exact ⟨n, K, P, id, x, h.coherent,
      h.isStarMap_whole fun s hs hxs => h.mem_of_isOnRim hj hx hs hxs, rfl⟩
  · exact ⟨n, K₀, P₀, id, x, h.coherent₀, h.isStarMap_part fun j hj hr => hx ⟨j, hj, hr⟩, rfl⟩

/-- A free dart of an intermediate surface starts on no rim of a circle put in. -/
theorem notMem_of_free {d : (bandComplex K K₀ gA gR col S).Dart}
    (hd : IsFree (bandOrientation K P K₀ gA gR col S) d) {u : Fin N}
    (hu : d.1.1 = gA u ∨ d.1.1 = gR u) : col u ∉ S := fun hS => by
  have hstar := h.isStarMap_whole (S := S) (x := d.1.1)
    fun s hs hxs => h.mem_of_isOnRim hS ⟨u, rfl, hu⟩ hs hxs
  have hK : IsFree P (⟨d.1, d.2.1, d.2.2.1⟩ : K.Dart) :=
    (hstar.isFree_iff (fun _ _ _ hp => hp.2) (d := d) (d₂ := ⟨d.1, d.2.1, d.2.2.1⟩) rfl
      (Or.inl rfl)).1 hd
  exact hu.elim (h.free_off _ hK u).1 (h.free_off _ hK u).2

/-- A free dart of the part at a rim of an open circle is free in the intermediate surface. -/
theorem exists_free_of_part {d : K₀.Dart} (hd : IsFree P₀ d) {u : Fin N}
    (hu : d.1.1 = gA u ∨ d.1.1 = gR u) (hS : col u ∉ S) :
    ∃ e : (bandComplex K K₀ gA gR col S).Dart,
      IsFree (bandOrientation K P K₀ gA gR col S) e ∧ e.1 = d.1 := by
  have hstar := h.isStarMap_part (S := S) (x := d.1.1) fun j hj hr =>
    hS (h.isOnRim_unique ⟨u, rfl, hu⟩ hr ▸ hj)
  refine ⟨⟨d.1, d.2.1, h.le _ d.2.2, Or.inl d.2.2⟩, ?_, rfl⟩
  exact (hstar.isFree_iff (fun _ _ _ hp => hp.2) rfl (Or.inl rfl)).2 hd

/-- **The free darts on the rim `gR` of an open circle.** -/
theorem exists_free_next {u : Fin N} (hu : col u ∉ S) :
    ∃ d : (bandComplex K K₀ gA gR col S).Dart,
      IsFree (bandOrientation K P K₀ gA gR col S) d ∧ d.1 = (gR u, gR (nxt u)) := by
  obtain ⟨d, hd, hd₁⟩ := h.free_next u
  obtain ⟨e, he, he₁⟩ := h.exists_free_of_part hd (u := u) (Or.inr (congrArg Prod.fst hd₁)) hu
  exact ⟨e, he, he₁.trans hd₁⟩

/-- **The free darts on the rim `gA` of an open circle.** -/
theorem exists_free_prev {u : Fin N} (hu : col u ∉ S) :
    ∃ d : (bandComplex K K₀ gA gR col S).Dart,
      IsFree (bandOrientation K P K₀ gA gR col S) d ∧ d.1 = (gA (nxt u), gA u) := by
  obtain ⟨d, hd, hd₁⟩ := h.free_prev u
  obtain ⟨e, he, he₁⟩ := h.exists_free_of_part hd (u := nxt u) (Or.inl (congrArg Prod.fst hd₁))
    (by rwa [h.col_nxt])
  exact ⟨e, he, he₁.trans hd₁⟩

/-- The free dart from a vertex on a rim. -/
theorem eq_of_free {d : (bandComplex K K₀ gA gR col S).Dart}
    (hd : IsFree (bandOrientation K P K₀ gA gR col S) d) (u : Fin N) :
    (d.1.1 = gR u → d.1 = (gR u, gR (nxt u))) ∧
      (d.1.1 = gA (nxt u) → d.1 = (gA (nxt u), gA u)) := by
  refine ⟨fun e => ?_, fun e => ?_⟩
  · obtain ⟨f, hf, hf₁⟩ := h.exists_free_next (h.notMem_of_free hd (Or.inr e))
    rw [(h.isCoherent S).freeUnique d f hd hf (by rw [e, hf₁]), hf₁]
  · obtain ⟨f, hf, hf₁⟩ := h.exists_free_prev (S := S) (u := u)
      (h.col_nxt u ▸ h.notMem_of_free hd (Or.inl e))
    rw [(h.isCoherent S).freeUnique d f hd hf (by rw [e, hf₁]), hf₁]

/-- A free dart of the whole surface is free in every intermediate one. -/
theorem exists_free_outer (d : K.Dart) (hd : IsFree P d) :
    ∃ e : (bandComplex K K₀ gA gR col S).Dart,
      IsFree (bandOrientation K P K₀ gA gR col S) e ∧ e.1 = d.1 := by
  have hx : ∀ s ∈ K.faces, d.1.1 ∈ s → s ∈ (bandComplex K K₀ gA gR col S).faces :=
    fun s hs hds => ⟨hs, (h.split s hs).imp_right fun ⟨j, hj⟩ => by
      obtain ⟨u, -, hu⟩ := hj _ hds
      exact absurd hu (not_or.2 (h.free_off d hd u))⟩
  refine ⟨⟨d.1, d.2.1, hx _ d.2.2 (by simp)⟩, ?_, rfl⟩
  exact ((h.isStarMap_whole hx).isFree_iff (fun _ _ _ hp => hp.2) rfl (Or.inl rfl)).2 hd

/-- A free dart from a vertex on no rim is free in the whole surface. -/
theorem isFree_whole {d : (bandComplex K K₀ gA gR col S).Dart}
    (hd : IsFree (bandOrientation K P K₀ gA gR col S) d)
    (hoff : ∀ u, d.1.1 ≠ gA u ∧ d.1.1 ≠ gR u) :
    IsFree P (⟨d.1, d.2.1, d.2.2.1⟩ : K.Dart) := by
  refine ((h.isStarMap_whole fun s hs hds => ⟨hs, (h.split s hs).imp_right fun ⟨j, hj⟩ => ?_⟩
    ).isFree_iff (fun _ _ _ hp => hp.2) rfl (Or.inl rfl)).1 hd
  obtain ⟨u, -, hu⟩ := hj _ hds
  exact absurd hu (not_or.2 (hoff u))

omit h in
open Classical in
/-- An iteration in a class that stays in the class of its start. -/
theorem col_iterate (hc : ∀ u, col (nxt u) = col u) (u : Fin N) (l : ℕ) :
    col ((⇑nxt)^[l] u) = col u := by
  induction l with
  | zero => rfl
  | succ l ih => rw [Function.iterate_succ_apply', hc, ih]

/-- **The intermediate surfaces are closed by discs**: those of the whole one, and two for every
open circle. -/
theorem nonempty_discClosure {v : ι → Fin n} (T : DiscClosure K P v) (mk : J → Fin N)
    (hmk : ∀ j, col (mk j) = j) (S : Set J) :
    Nonempty (DiscClosure (bandComplex K K₀ gA gR col S) (bandOrientation K P K₀ gA gR col S)
      (bandMarked v gA gR mk S)) := by
  classical
  have hT : IsTriangleOrder K P :=
    ⟨h.coherent.rotate, h.coherent.triangle, h.coherent.positive, h.coherent.asymm⟩
  let Free := {d : (bandComplex K K₀ gA gR col S).Dart //
    IsFree (bandOrientation K P K₀ gA gR col S) d}
  let Rel : Free → ι ⊕ {j : J // j ∉ S} × Bool → Prop := fun d => Sum.elim
    (fun k => ∃ e : K.Dart, IsFree P e ∧ e.1 = d.1.1 ∧ T.face e = Sum.inr k)
    fun x => ∃ u, col u = x.1 ∧ d.1.1.1 = cond x.2 (gA u) (gR u)
  have hex : ∀ d, ∃ i, Rel d i := fun d => by
    by_cases hu : ∃ u, d.1.1.1 = gA u ∨ d.1.1.1 = gR u
    · obtain ⟨u, hu⟩ := hu
      have hS := h.notMem_of_free d.2 hu
      rcases hu with hu | hu
      exacts [⟨Sum.inr (⟨_, hS⟩, true), u, rfl, hu⟩, ⟨Sum.inr (⟨_, hS⟩, false), u, rfl, hu⟩]
    · have hfree := h.isFree_whole d.2 fun u => not_or.1 fun e => hu ⟨u, e⟩
      obtain ⟨k, hk⟩ := (isFree_iff hT T _).1 hfree
      exact ⟨Sum.inl k, _, hfree, rfl, hk⟩
  have huniq : ∀ d i i', Rel d i → Rel d i' → i = i' := by
    have hmix : ∀ d k x, Rel d (Sum.inl k) → Rel d (Sum.inr x) → False := by
      rintro d k x ⟨e, he, he₁, -⟩ ⟨u, -, hu⟩
      have := h.free_off e he u
      rw [he₁] at this
      rcases x with ⟨x, _ | _⟩
      exacts [this.2 hu, this.1 hu]
    intro d i i' hi hi'
    rcases i with k | x <;> rcases i' with k' | x'
    · obtain ⟨e, -, he, hk⟩ := hi
      obtain ⟨e', -, he', hk'⟩ := hi'
      rw [(Subtype.ext (he.trans he'.symm) : e = e')] at hk
      exact congrArg Sum.inl (Sum.inr_injective (hk.symm.trans hk'))
    · exact (hmix d k x' hi hi').elim
    · exact (hmix d k' x hi' hi).elim
    · obtain ⟨u, hu, hu₁⟩ := hi
      obtain ⟨w, hw, hw₁⟩ := hi'
      have e := hu₁.symm.trans hw₁
      rcases x with ⟨x, _ | _⟩ <;> rcases x' with ⟨x', _ | _⟩ <;> simp only [cond] at e hu hw
      · exact congrArg Sum.inr (Prod.ext (Subtype.ext (by rw [← hu, ← hw, h.injective_gR e])) rfl)
      · exact absurd e (h.lt _ _).ne
      · exact absurd e (h.lt _ _).ne'
      · exact congrArg Sum.inr (Prod.ext (Subtype.ext (by rw [← hu, ← hw, h.injective_gA e])) rfl)
  choose L hL using hex
  have hLeq : ∀ d i, Rel d i → L d = i := fun d i hi => huniq d _ _ (hL d) hi
  have hfst := fun d : Free => h.eq_of_free d.2
  have hprev : ∀ u, ∃ w, nxt w = u := nxt.surjective
  have hcoh := h.isCoherent S
  refine hcoh.nonempty_discClosure L (fun d e hde => ?_) (fun d e hde => ?_) fun i => ?_
  · refine (hLeq e (L d) ?_).symm
    have hi := hL d
    rcases hLd : L d with k | ⟨x, _ | _⟩ <;> rw [hLd] at hi
    · obtain ⟨a, ha, ha₁, hk⟩ := hi
      obtain ⟨b, hb, hb₁⟩ := h.exists_free_outer (S := S) _
        ((isFree_iff hT T _).2 ⟨k, (face_next T a).trans hk⟩)
      refine ⟨_, (isFree_iff hT T _).2 ⟨k, (face_next T a).trans hk⟩, ?_,
        (face_next T a).trans hk⟩
      rw [← hb₁, hcoh.freeUnique b e.1 hb e.2 ?_]
      rw [hb₁, fst_next T a, ha₁, hde]
    · obtain ⟨u, hu, hu₁⟩ := hi
      refine ⟨nxt u, (h.col_nxt u).trans hu, ?_⟩
      rw [← hde, (hfst d u).1 hu₁]
      rfl
    · obtain ⟨u, hu, hu₁⟩ := hi
      obtain ⟨w, rfl⟩ := hprev u
      refine ⟨w, (h.col_nxt w).symm.trans hu, ?_⟩
      rw [← hde, (hfst d w).2 hu₁]
      rfl
  · have hd := hL d
    have he := hL e
    rw [← hde] at he
    have hout : ∀ d e : Free, d.1.1.1 = e.1.1.1 → d = e := fun d e he =>
      Subtype.ext (hcoh.freeUnique _ _ d.2 e.2 he)
    rcases hLd : L d with k | ⟨x, _ | _⟩ <;> rw [hLd] at hd he
    · obtain ⟨a, ha, ha₁, hk⟩ := hd
      obtain ⟨b, hb, hb₁, hk'⟩ := he
      obtain ⟨l, hl⟩ := ((T.face_eq_iff a b).1 (hk.trans hk'.symm)).exists_nat_pow_eq
      clear hLd hde hb hk'
      induction l generalizing e b with
      | zero =>
        simp only [pow_zero, Equiv.Perm.one_apply] at hl
        subst hl
        exact hout d e (by rw [← ha₁, hb₁]) ▸ .refl _
      | succ l ih =>
        rw [pow_succ', Equiv.Perm.mul_apply] at hl
        set c := ((T.rot⁻¹ * Dart.flip K) ^ l) a with hc
        have hcf : T.face c = T.face a := ((T.face_eq_iff a c).2 ⟨l, by rw [zpow_natCast]⟩).symm
        obtain ⟨f, hf, hf₁⟩ := h.exists_free_outer (S := S) c
          ((isFree_iff hT T c).2 ⟨k, hcf.trans hk⟩)
        refine (ih ⟨f, hf⟩ c hf₁.symm hc.symm).trans _ _ _ (.rel _ _ ?_)
        rw [show f.1.2 = c.1.2 from congrArg Prod.snd hf₁, ← fst_next T c, hl, ← hb₁]
    · obtain ⟨u, hu, hu₁⟩ := hd
      obtain ⟨w, hw, hw₁⟩ := he
      obtain ⟨l, rfl⟩ := h.connected u w (hu.trans hw.symm)
      clear hde hLd hw
      induction l generalizing e with
      | zero => exact hout d e (hu₁.trans hw₁.symm) ▸ .refl _
      | succ l ih =>
        obtain ⟨f, hf, hf₁⟩ := h.exists_free_next (S := S) (u := (⇑nxt)^[l] u)
          (by rw [col_iterate h.col_nxt, hu]; exact x.2)
        refine (ih ⟨f, hf⟩ (congrArg Prod.fst hf₁)).trans _ _ _ (.rel _ _ ?_)
        rw [hw₁, Function.iterate_succ_apply', congrArg Prod.snd hf₁]
        rfl
    · obtain ⟨u, hu, hu₁⟩ := hd
      obtain ⟨w, hw, hw₁⟩ := he
      obtain ⟨l, hl⟩ := h.connected w u (hw.trans hu.symm)
      clear hde hLd
      induction l generalizing e w with
      | zero => exact hout d e (hu₁.trans ((congrArg gA hl).symm.trans hw₁.symm)) ▸ .refl _
      | succ l ih =>
        rw [Function.iterate_succ_apply] at hl
        obtain ⟨f, hf, hf₁⟩ := h.exists_free_prev (S := S) (u := w) (by rw [hw]; exact x.2)
        refine (ih ⟨f, hf⟩ (nxt w) ((h.col_nxt w).trans hw) (congrArg Prod.fst hf₁) hl).trans _ _ _
          (.rel _ _ ?_)
        rw [congrArg Prod.snd hf₁, hw₁]
        rfl
  · rcases i with k | ⟨x, _ | _⟩
    · have hk := (isFree_iff hT T _).2 ⟨k, T.face_discBase k⟩
      obtain ⟨f, hf, hf₁⟩ := h.exists_free_outer (S := S) _ hk
      exact ⟨⟨f, hf⟩, hLeq _ _ ⟨_, hk, hf₁.symm, T.face_discBase k⟩,
        (congrArg Prod.fst hf₁).trans (T.vert_discBase k)⟩
    · obtain ⟨f, hf, hf₁⟩ := h.exists_free_next (S := S) (u := mk x) (by rw [hmk]; exact x.2)
      exact ⟨⟨f, hf⟩, hLeq _ _ ⟨_, hmk _, congrArg Prod.fst hf₁⟩, congrArg Prod.fst hf₁⟩
    · obtain ⟨w, hw⟩ := hprev (mk x)
      obtain ⟨f, hf, hf₁⟩ := h.exists_free_prev (S := S) (u := w)
        (by rw [← h.col_nxt, hw, hmk]; exact x.2)
      have hf₂ : f.1.1 = gA (mk x) := hw ▸ congrArg Prod.fst hf₁
      exact ⟨⟨f, hf⟩, hLeq _ _ ⟨_, hmk _, hf₂⟩, hf₂⟩

end IsBanded

end TuraevViro.Surfaces
