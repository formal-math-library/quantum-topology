/-
A triangulated extended surface subdivided at the centre of a simplex.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Coherence

/-!
# Coherent orderings after a subdivision at the centre of a simplex

In a coherently oriented surface complex let the centre of a triangle, or of an edge between two
triangles, be a new vertex, the last one.  The pieces of the positively ordered triangles then
orient the subdivided complex coherently, the free darts are those of the old complex, and so
every extended surface on the old complex gives one on the new, whose rotation is the old one
with the darts at the centre put between.

## Main results

* `TuraevViro.Surfaces.IsCentredOrder`: the conditions on the two complexes.
* `TuraevViro.Surfaces.IsCentredOrder.isCoherent`: the new orderings are coherent.
* `TuraevViro.Surfaces.IsCentredOrder.nonempty_discClosure`: the new extended surface.
* `TuraevViro.Surfaces.IsCentredOrder.rot_lift`, `rot_centre`: its rotation.
* `TuraevViro.Surfaces.IsCentredOrder.face_lift_inr_iff`: its discs.
-/

open PreAbstractSimplicialComplex

namespace TuraevViro.Surfaces

section Triples

variable {α : Type*} [DecidableEq α] {Q : Set (Fin 3 → α)}

/-- A listing of the three members of a set is a rotation of a given one or of the reversed
one. -/
theorem listing_cases {a b c x y z : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : ({a, b, c} : Finset α) = {x, y, z}) :
    ((a = x ∧ b = y ∧ c = z) ∨ (a = y ∧ b = z ∧ c = x) ∨ (a = z ∧ b = x ∧ c = y)) ∨
      ((a = x ∧ b = z ∧ c = y) ∨ (a = z ∧ b = y ∧ c = x) ∨ (a = y ∧ b = x ∧ c = z)) := by
  have ha : a ∈ ({x, y, z} : Finset α) := h ▸ by simp
  have hb : b ∈ ({x, y, z} : Finset α) := h ▸ by simp
  have hc : c ∈ ({x, y, z} : Finset α) := h ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;> first
      | exact absurd rfl hab
      | exact absurd rfl hac
      | exact absurd rfl hbc
      | exact Or.inl (Or.inl ⟨rfl, rfl, rfl⟩)
      | exact Or.inl (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
      | exact Or.inl (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
      | exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
      | exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))

end Triples

variable {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
  {K₁ : PreAbstractSimplicialComplex (Fin (n + 1))} {P₁ : Set (Fin 3 → Fin (n + 1))}
  {σ : Finset (Fin n)}

/-- The next dart about a vertex after a side of a triangle is its other side there. -/
theorem rot_of_mem (hP : IsTriangleOrder K P) {ι : Type} {v : ι → Fin n} (S : DiscClosure K P v)
    {d : K.Dart} {c : Fin n} (hc : ![d.1.1, d.1.2, c] ∈ P) : (S.rot d).1 = (d.1.1, c) := by
  have h2 := (side_of_mem hP S hc).2
  let d₁ := (S.rot⁻¹ * Dart.flip K) d
  have hd₁ : ![d₁.1.1, d₁.1.2, d.1.1] ∈ P := by
    rw [show d₁.1 = (d.1.2, c) from h2]
    exact hP.rotate _ _ _ hc
  have h3 := (side_of_mem hP S hd₁).2
  rw [show d₁.1 = (d.1.2, c) from h2] at h3
  let d₂ := (S.rot⁻¹ * Dart.flip K) d₁
  have hd₂ : ![d₂.1.1, d₂.1.2, d.1.2] ∈ P := by
    rw [show d₂.1 = (c, d.1.1) from h3]
    exact hP.rotate _ _ _ (hP.rotate _ _ _ hc)
  have h4 := (side_of_mem hP S hd₂).2
  rw [show d₂.1 = (c, d.1.1) from h3] at h4
  have he : (S.rot⁻¹ * Dart.flip K) d₂ = d := Subtype.ext h4
  rw [← he, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply, Dart.flip_apply]
  refine Prod.ext ?_ ?_
  · show d₂.1.2 = _
    rw [show d₂.1 = (c, d.1.1) from h3]
    exact (congrArg (fun x : K.Dart => x.1.1) he).symm
  · exact congrArg Prod.fst (show d₂.1 = (c, d.1.1) from h3)

/-- The next dart about a vertex after a side of a disc is the last side of that disc there,
backwards. -/
theorem rot_of_isFree (hP : IsTriangleOrder K P) {ι : Type} {v : ι → Fin n}
    (S : DiscClosure K P v) {d : K.Dart} (hd : IsFree P d) :
    ∃ z : K.Dart, IsFree P z ∧ z.1.2 = d.1.1 ∧ S.rot d = z.swap := by
  obtain ⟨z, hz⟩ := (S.rot⁻¹ * Dart.flip K).surjective d
  obtain ⟨j, hj⟩ := (isFree_iff hP S d).1 hd
  refine ⟨z, (isFree_iff hP S z).2 ⟨j, ?_⟩, ?_, ?_⟩
  · rw [← face_next S z, hz, hj]
  · rw [← fst_next S z, hz]
  · rw [← hz, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply, Dart.flip_apply]

/-- A pair of old vertices as a pair of new ones: the edge `σ` is halved at its first end. -/
def liftPair (σ : Finset (Fin n)) (p : Fin n × Fin n) : Fin (n + 1) × Fin (n + 1) :=
  (p.1.castSucc, if σ ⊆ {p.1, p.2} then Fin.last n else p.2.castSucc)

/-- The orderings `P₁` of the complex `K₁` are the pieces of the coherent orderings `P` of `K`
after the centre of `σ`, an edge between two triangles or a triangle, became the last vertex. -/
structure IsCentredOrder (K : PreAbstractSimplicialComplex (Fin n)) (P : Set (Fin 3 → Fin n))
    (K₁ : PreAbstractSimplicialComplex (Fin (n + 1))) (P₁ : Set (Fin 3 → Fin (n + 1)))
    (σ : Finset (Fin n)) : Prop where
  coherent : IsCoherent K P
  rotate : ∀ a b c, ![a, b, c] ∈ P₁ → ![b, c, a] ∈ P₁
  triangle : ∀ a b c, ![a, b, c] ∈ P₁ → a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ {a, b, c} ∈ K₁.faces
  asymm : ∀ a b c, ![a, b, c] ∈ P₁ → ![a, c, b] ∉ P₁
  two_le : 1 < σ.card
  mem_faces : σ ∈ K.faces
  card_le_three : ∀ s ∈ K₁.faces, s.card ≤ 3
  old : ∀ a b c, ![a, b, c] ∈ P → ¬ σ ⊆ {a, b, c} →
    ![a.castSucc, b.castSucc, c.castSucc] ∈ P₁
  new : ∀ a b c, ![a, b, c] ∈ P → σ ⊆ {a, b, c} → c ∈ σ →
    ![a.castSucc, b.castSucc, Fin.last n] ∈ P₁
  cover : ∀ s ∈ K₁.faces, s.card = 3 → ∃ a b c, ![a, b, c] ∈ P ∧
    ((¬ σ ⊆ {a, b, c} ∧ s = {a.castSucc, b.castSucc, c.castSucc}) ∨
      (σ ⊆ {a, b, c} ∧ c ∈ σ ∧ s = {a.castSucc, b.castSucc, Fin.last n}))
  edge_old : ∀ a b : Fin n, {a.castSucc, b.castSucc} ∈ K₁.faces →
    {a, b} ∈ K.faces ∧ ¬ σ ⊆ {a, b}
  edge_new : ∀ a : Fin n, {a.castSucc, Fin.last n} ∈ K₁.faces → insert a σ ∈ K.faces
  inner : ∀ d : K.Dart, σ = {d.1.1, d.1.2} → ¬ IsFree P d

namespace IsCentredOrder

variable (h : IsCentredOrder K P K₁ P₁ σ)

include h in
/-- Every triangle has one of its two cyclic orders. -/
theorem positive (a b c : Fin (n + 1)) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hf : {a, b, c} ∈ K₁.faces) : ![a, b, c] ∈ P₁ ∨ ![a, c, b] ∈ P₁ := by
  obtain ⟨x, y, z, hs, hxyz⟩ : ∃ x y z, ({a, b, c} : Finset (Fin (n + 1))) = {x, y, z} ∧
      ![x, y, z] ∈ P₁ := by
    obtain ⟨x, y, z, hp, ⟨hns, e⟩ | ⟨hs, hz, e⟩⟩ :=
      h.cover _ hf (Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩)
    · exact ⟨_, _, _, e, h.old x y z hp hns⟩
    · exact ⟨_, _, _, e, h.new x y z hp hs hz⟩
  have h1 := h.rotate _ _ _ hxyz
  have h2 := h.rotate _ _ _ h1
  rcases listing_cases hab hac hbc hs with
    (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) |
    (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
  exacts [Or.inl hxyz, Or.inl h1, Or.inl h2, Or.inr hxyz, Or.inr h2, Or.inr h1]

include h in
/-- The orderings are a triangle order. -/
theorem isTriangleOrder : IsTriangleOrder K₁ P₁ :=
  ⟨h.rotate, h.triangle, h.positive, h.asymm⟩

include h in
/-- Every ordering is a piece of an old one, read from one of its three places. -/
theorem exists_of_mem {x y z : Fin (n + 1)} (hp : ![x, y, z] ∈ P₁) :
    ∃ a b c, ![a, b, c] ∈ P ∧
      ((¬ σ ⊆ {a, b, c} ∧ x = a.castSucc ∧ y = b.castSucc ∧ z = c.castSucc) ∨
        (σ ⊆ {a, b, c} ∧ c ∈ σ ∧ ((x = a.castSucc ∧ y = b.castSucc ∧ z = Fin.last n) ∨
          (x = b.castSucc ∧ y = Fin.last n ∧ z = a.castSucc) ∨
          (x = Fin.last n ∧ y = a.castSucc ∧ z = b.castSucc)))) := by
  obtain ⟨hxy, hxz, hyz, hf⟩ := h.triangle x y z hp
  have hrot : ∀ a b c : Fin n, ({a, b, c} : Finset (Fin n)) = {b, c, a} := fun a b c => by
    ext
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  obtain ⟨a, b, c, hP, hc⟩ :=
    h.cover _ hf (Finset.card_eq_three.2 ⟨x, y, z, hxy, hxz, hyz, rfl⟩)
  have hP1 := h.coherent.rotate _ _ _ hP
  have hP2 := h.coherent.rotate _ _ _ hP1
  have h1 := h.rotate _ _ _ hp
  have h2 := h.rotate _ _ _ h1
  rcases hc with ⟨hns, hs⟩ | ⟨hs', hcσ, hs⟩
  · have hold := h.old a b c hP hns
    rcases listing_cases hxy hxz hyz hs with
      (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) |
      (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact ⟨a, b, c, hP, Or.inl ⟨hns, rfl, rfl, rfl⟩⟩
    · exact ⟨b, c, a, hP1, Or.inl ⟨hrot a b c ▸ hns, rfl, rfl, rfl⟩⟩
    · exact ⟨c, a, b, hP2, Or.inl ⟨(hrot c a b).symm ▸ hns, rfl, rfl, rfl⟩⟩
    · exact absurd hp (h.asymm _ _ _ hold)
    · exact absurd h1 (h.asymm _ _ _ (h.rotate _ _ _ hold) <| ·)
    · exact absurd h1 (h.asymm _ _ _ hold <| ·)
  · have hnew := h.new a b c hP hs' hcσ
    rcases listing_cases hxy hxz hyz hs with
      (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) |
      (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact ⟨a, b, c, hP, Or.inr ⟨hs', hcσ, Or.inl ⟨rfl, rfl, rfl⟩⟩⟩
    · exact ⟨a, b, c, hP, Or.inr ⟨hs', hcσ, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩⟩
    · exact ⟨a, b, c, hP, Or.inr ⟨hs', hcσ, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩⟩
    · exact absurd hp (h.asymm _ _ _ hnew)
    · exact absurd h1 (h.asymm _ _ _ (h.rotate _ _ _ hnew) <| ·)
    · exact absurd h1 (h.asymm _ _ _ hnew <| ·)

include h in
/-- The third vertex of a piece on two old vertices. -/
theorem third_old {a b : Fin n} {z : Fin (n + 1)} (hp : ![a.castSucc, b.castSucc, z] ∈ P₁) :
    ∃ c, ![a, b, c] ∈ P ∧ ((¬ σ ⊆ {a, b, c} ∧ z = c.castSucc) ∨
      (σ ⊆ {a, b, c} ∧ c ∈ σ ∧ z = Fin.last n)) := by
  obtain ⟨a', b', c, hP, ⟨hns, hx, hy, hz⟩ | ⟨hs, hc, ⟨hx, hy, hz⟩ | ⟨-, hy, -⟩ | ⟨hx, -, -⟩⟩⟩ :=
    h.exists_of_mem hp
  · obtain rfl := Fin.castSucc_injective _ hx
    obtain rfl := Fin.castSucc_injective _ hy
    exact ⟨c, hP, Or.inl ⟨hns, hz⟩⟩
  · obtain rfl := Fin.castSucc_injective _ hx
    obtain rfl := Fin.castSucc_injective _ hy
    exact ⟨c, hP, Or.inr ⟨hs, hc, hz⟩⟩
  · exact absurd hy (Fin.castSucc_ne_last _)
  · exact absurd hx (Fin.castSucc_ne_last _)

include h in
/-- The third vertex of a piece on an old vertex followed by the centre. -/
theorem third_centre {a : Fin n} {z : Fin (n + 1)} (hp : ![a.castSucc, Fin.last n, z] ∈ P₁) :
    ∃ b c, ![b, a, c] ∈ P ∧ σ ⊆ {b, a, c} ∧ c ∈ σ ∧ z = b.castSucc := by
  obtain ⟨b, a', c, hP, ⟨-, -, hy, -⟩ | ⟨hs, hc, ⟨-, hy, -⟩ | ⟨hx, -, hz⟩ | ⟨hx, -, -⟩⟩⟩ :=
    h.exists_of_mem hp
  · exact absurd hy.symm (Fin.castSucc_ne_last _)
  · exact absurd hy.symm (Fin.castSucc_ne_last _)
  · obtain rfl := Fin.castSucc_injective _ hx
    exact ⟨b, c, hP, hs, hc, hz⟩
  · exact absurd hx (Fin.castSucc_ne_last _)

include h in
/-- The third vertex of a piece on the centre followed by an old vertex. -/
theorem third_from_centre {a : Fin n} {z : Fin (n + 1)}
    (hp : ![Fin.last n, a.castSucc, z] ∈ P₁) :
    ∃ b c, ![a, b, c] ∈ P ∧ σ ⊆ {a, b, c} ∧ c ∈ σ ∧ z = b.castSucc := by
  obtain ⟨a', b, c, hP, ⟨-, hx, -, -⟩ | ⟨hs, hc, ⟨hx, -, -⟩ | ⟨hx, -, -⟩ | ⟨-, hy, hz⟩⟩⟩ :=
    h.exists_of_mem hp
  · exact absurd hx.symm (Fin.castSucc_ne_last _)
  · exact absurd hx.symm (Fin.castSucc_ne_last _)
  · exact absurd hx.symm (Fin.castSucc_ne_last _)
  · obtain rfl := Fin.castSucc_injective _ hy
    exact ⟨b, c, hP, hs, hc, hz⟩

include h in
/-- At a vertex joined to the centre there are old triangles on `σ` to both sides. -/
theorem exists_around {a : Fin n} (ha : insert a σ ∈ K.faces) :
    (∃ b c, ![b, a, c] ∈ P ∧ σ ⊆ {b, a, c} ∧ c ∈ σ) ∧
      ∃ b c, ![a, b, c] ∈ P ∧ σ ⊆ {a, b, c} ∧ c ∈ σ := by
  have h3 := h.coherent.card_le_three _ ha
  by_cases hcard : (insert a σ).card = 3
  · obtain ⟨x, y, hxy, he⟩ := Finset.card_eq_two.1
      (show ((insert a σ).erase a).card = 2 by
        rw [Finset.card_erase_of_mem (Finset.mem_insert_self a σ), hcard])
    have hσ : ∀ z ∈ ({x, y} : Finset (Fin n)), z ∈ σ ∧ a ≠ z := fun z hz => by
      rw [← he] at hz
      exact ⟨Finset.mem_of_mem_insert_of_ne (Finset.mem_of_mem_erase hz) (Finset.ne_of_mem_erase hz),
        (Finset.ne_of_mem_erase hz).symm⟩
    obtain ⟨hxσ, hax⟩ := hσ x (by simp)
    obtain ⟨hyσ, hay⟩ := hσ y (by simp)
    have hset : insert a σ = {a, x, y} := by
      rw [← Finset.insert_erase (Finset.mem_insert_self a σ), he]
    have hsub : ∀ {u v w : Fin n}, ({u, v, w} : Finset (Fin n)) = {a, x, y} → σ ⊆ {u, v, w} :=
      fun e => by rw [e, ← hset]; exact Finset.subset_insert a σ
    rcases h.coherent.positive a x y hax hay hxy (hset ▸ ha) with hp | hp
    · refine ⟨⟨y, x, h.coherent.rotate _ _ _ (h.coherent.rotate _ _ _ hp), hsub ?_, hxσ⟩,
        ⟨x, y, hp, hsub rfl, hyσ⟩⟩
      ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    · refine ⟨⟨x, y, h.coherent.rotate _ _ _ (h.coherent.rotate _ _ _ hp), hsub ?_, hyσ⟩,
        ⟨y, x, hp, hsub ?_, hxσ⟩⟩ <;>
      (ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
  · have h2 := h.two_le
    have hle := Finset.card_le_card (Finset.subset_insert a σ)
    have haσ : a ∈ σ := by
      by_contra haσ
      rw [Finset.card_insert_of_notMem haσ] at hcard h3
      omega
    rw [Finset.insert_eq_of_mem haσ] at hcard h3
    obtain ⟨b, hb⟩ := Finset.card_eq_one.1
      (show (σ.erase a).card = 1 by rw [Finset.card_erase_of_mem haσ]; omega)
    have hbσ : b ∈ σ.erase a := hb ▸ Finset.mem_singleton_self b
    have hab : a ≠ b := (Finset.ne_of_mem_erase hbσ).symm
    have hσ : σ = {a, b} := by rw [← Finset.insert_erase haσ, hb]
    let d : K.Dart := ⟨(a, b), hab, hσ ▸ h.mem_faces⟩
    obtain ⟨z, hz⟩ := Classical.not_forall_not.1 (h.inner d hσ)
    obtain ⟨w, hw⟩ := Classical.not_forall_not.1
      (h.inner d.swap (hσ.trans (Finset.pair_comm a b)))
    refine ⟨⟨z, b, h.coherent.rotate _ _ _ (h.coherent.rotate _ _ _ hz), ?_,
      Finset.mem_of_mem_erase hbσ⟩, ⟨w, b, h.coherent.rotate _ _ _ hw, ?_,
      Finset.mem_of_mem_erase hbσ⟩⟩ <;>
    · rw [hσ]
      simp [Finset.insert_subset_iff]

include h in
/-- The centre is joined to an old vertex only by darts with pieces on both sides. -/
theorem not_isFree_centre {d : K₁.Dart} (hd : d.1.1 = Fin.last n ∨ d.1.2 = Fin.last n) :
    ¬ IsFree P₁ d := by
  rcases hd with hd | hd
  · obtain ⟨a, ha⟩ := Fin.exists_castSucc_eq.2 fun e : d.1.2 = Fin.last n =>
      d.2.1 (hd.trans e.symm)
    obtain ⟨b, c, hp, hs, hc⟩ := (h.exists_around (h.edge_new a (by
      rw [ha, ← hd, Finset.pair_comm]
      exact d.2.2))).2
    intro hfree
    refine hfree b.castSucc ?_
    rw [hd, ← ha]
    exact h.rotate _ _ _ (h.rotate _ _ _ (h.new a b c hp hs hc))
  · obtain ⟨a, ha⟩ := Fin.exists_castSucc_eq.2 fun e : d.1.1 = Fin.last n =>
      d.2.1 (e.trans hd.symm)
    obtain ⟨b, c, hp, hs, hc⟩ := (h.exists_around (h.edge_new a (by
      rw [ha, ← hd]
      exact d.2.2))).1
    intro hfree
    refine hfree b.castSucc ?_
    rw [hd, ← ha]
    exact h.rotate _ _ _ (h.new b a c hp hs hc)

include h in
/-- A free dart keeps the ends of `σ` apart. -/
theorem not_subset_of_isFree {d : K.Dart} (hd : IsFree P d) :
    ¬ σ ⊆ {d.1.1, d.1.2} := fun hs =>
  h.inner d (Finset.eq_of_subset_of_card_le hs
    (Finset.card_le_two.trans (Nat.succ_le_of_lt h.two_le))) hd

include h in
/-- An old edge off `σ` is a new edge. -/
theorem exists_old_dart (d : K.Dart) (hd : ¬ σ ⊆ {d.1.1, d.1.2}) :
    ∃ d₁ : K₁.Dart, d₁.1 = (d.1.1.castSucc, d.1.2.castSucc) := by
  have key : ∀ a b c : Fin n, ![a, b, c] ∈ P → ¬ σ ⊆ {a, b} →
      ({a.castSucc, b.castSucc} : Finset (Fin (n + 1))) ∈ K₁.faces := fun a b c hp hns => by
    obtain ⟨z, hz⟩ : ∃ z, ![a.castSucc, b.castSucc, z] ∈ P₁ := by
      by_cases hs : σ ⊆ {a, b, c}
      · obtain ⟨x, hx, hxn⟩ := Finset.not_subset.1 hns
        have := hs hx
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this hxn
        exact ⟨_, h.new a b c hp hs ((this.resolve_left hxn.1).resolve_left hxn.2 ▸ hx)⟩
      · exact ⟨_, h.old a b c hp hs⟩
    obtain ⟨-, -, -, hf⟩ := h.triangle _ _ _ hz
    exact (K₁.isRelLowerSet_faces hf).2 (by simp [Finset.insert_subset_iff])
      (Finset.insert_nonempty _ _)
  refine ⟨⟨_, (Fin.castSucc_injective _).ne d.2.1, ?_⟩, rfl⟩
  by_cases hfree : IsFree P d
  · obtain ⟨c, hc⟩ := Classical.not_forall_not.1 (h.coherent.oneSided d hfree)
    have := key _ _ c hc (by rwa [Finset.pair_comm] at hd)
    rwa [Finset.pair_comm] at this
  · obtain ⟨c, hc⟩ := Classical.not_forall_not.1 hfree
    exact key _ _ c hc hd

include h in
/-- **The free darts are the old ones.** -/
theorem isFree_iff (d₁ : K₁.Dart) :
    IsFree P₁ d₁ ↔ ∃ d : K.Dart, IsFree P d ∧ d₁.1 = (d.1.1.castSucc, d.1.2.castSucc) := by
  refine ⟨fun hd => ?_, fun ⟨d, hd, he⟩ z hz => ?_⟩
  · obtain ⟨a, ha⟩ := Fin.exists_castSucc_eq.2 fun e => h.not_isFree_centre (Or.inl e) hd
    obtain ⟨b, hb⟩ := Fin.exists_castSucc_eq.2 fun e => h.not_isFree_centre (Or.inr e) hd
    obtain ⟨hf, hns⟩ := h.edge_old a b (by rw [ha, hb]; exact d₁.2.2)
    refine ⟨⟨(a, b), fun e => d₁.2.1 (by rw [← ha, ← hb, show a = b from e]), hf⟩, fun c hc => ?_,
      Prod.ext ha.symm hb.symm⟩
    by_cases hs : σ ⊆ {a, b, c}
    · obtain ⟨x, hx, hxn⟩ := Finset.not_subset.1 hns
      have := hs hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this hxn
      refine hd (Fin.last n) ?_
      rw [← ha, ← hb]
      exact h.new a b c hc hs ((this.resolve_left hxn.1).resolve_left hxn.2 ▸ hx)
    · refine hd c.castSucc ?_
      rw [← ha, ← hb]
      exact h.old a b c hc hs
  · rw [he] at hz
    obtain ⟨c, hc, -⟩ := h.third_old hz
    exact hd c hc

include h in
/-- A positive triangle on `σ` is told by the vertex it loses. -/
theorem eq_of_around {a b b' c c' : Fin n} (hp : ![b, a, c] ∈ P) (hp' : ![b', a, c'] ∈ P)
    (hs : σ ⊆ {b, a, c}) (hs' : σ ⊆ {b', a, c'}) (hc : c ∈ σ) (hc' : c' ∈ σ) : b = b' := by
  have hr := h.coherent.rotate _ _ _ hp
  have hr' := h.coherent.rotate _ _ _ hp'
  by_cases hcc : c = c'
  · exact h.coherent.unique _ _ _ _ hr (hcc ▸ hr')
  · obtain ⟨-, -, hac', -⟩ := h.coherent.triangle _ _ _ hp'
    obtain ⟨-, -, hac, -⟩ := h.coherent.triangle _ _ _ hp
    have h1 := hs hc'
    have h2 := hs' hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    have e1 : c' = b := h1.resolve_right (by rintro (e | e); exacts [hac'.symm e, hcc e.symm])
    have e2 : c = b' := h2.resolve_right (by rintro (e | e); exacts [hac.symm e, hcc e])
    rw [e1, ← e2] at hp'
    exact absurd (h.coherent.rotate _ _ _ hp') (h.coherent.asymm _ _ _ hr)

include h in
/-- A side carries one piece at most. -/
theorem unique {x y z z' : Fin (n + 1)} (hp : ![x, y, z] ∈ P₁) (hp' : ![x, y, z'] ∈ P₁) :
    z = z' := by
  obtain ⟨hxy, -, -, -⟩ := h.triangle _ _ _ hp
  by_cases hx : x = Fin.last n
  · obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.2 fun e : y = Fin.last n => hxy (hx.trans e.symm)
    subst hx
    obtain ⟨b, c, hP, hs, hc, rfl⟩ := h.third_from_centre hp
    obtain ⟨b', c', hP', hs', hc', rfl⟩ := h.third_from_centre hp'
    by_cases hcc : c = c'
    · exact congrArg _ (h.coherent.unique _ _ _ _
        (h.coherent.rotate _ _ _ (h.coherent.rotate _ _ _ hP))
        (hcc ▸ h.coherent.rotate _ _ _ (h.coherent.rotate _ _ _ hP')))
    · obtain ⟨-, hac', -, -⟩ := h.coherent.triangle _ _ _ hP'
      obtain ⟨-, hac, -, -⟩ := h.coherent.triangle _ _ _ hP
      have h1 := hs hc'
      have h2 := hs' hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      have e1 : c' = b := (h1.resolve_left hac'.symm).resolve_right fun e => hcc e.symm
      have e2 : c = b' := (h2.resolve_left hac.symm).resolve_right hcc
      rw [e1, ← e2] at hP'
      exact absurd hP' (h.coherent.asymm _ _ _ hP)
  obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.2 hx
  by_cases hy : y = Fin.last n
  · subst hy
    obtain ⟨b, c, hP, hs, hc, rfl⟩ := h.third_centre hp
    obtain ⟨b', c', hP', hs', hc', rfl⟩ := h.third_centre hp'
    rw [h.eq_of_around hP hP' hs hs' hc hc']
  obtain ⟨b, rfl⟩ := Fin.exists_castSucc_eq.2 hy
  obtain ⟨c, hP, hc⟩ := h.third_old hp
  obtain ⟨c', hP', hc'⟩ := h.third_old hp'
  obtain rfl := h.coherent.unique _ _ _ _ hP hP'
  rcases hc with ⟨hns, rfl⟩ | ⟨hs, -, rfl⟩ <;> rcases hc' with ⟨hns', rfl⟩ | ⟨hs', -, rfl⟩
  exacts [rfl, absurd hs' hns, absurd hs hns', rfl]

/-- The piece of the triangle `t` that loses its vertex `i`, or `t` itself off `σ`. -/
def piece (σ : Finset (Fin n)) (t : Finset (Fin n)) (i : Fin n) : Finset (Fin (n + 1)) :=
  if σ ⊆ t then insert (Fin.last n) ((t.erase i).image Fin.castSucc) else t.image Fin.castSucc

include h in
/-- The pieces are triangles. -/
theorem piece_mem {t : Finset (Fin n)} (ht : t ∈ K.faces) (h3 : t.card = 3) {i : Fin n}
    (hi : σ ⊆ t → i ∈ σ) : piece σ t i ∈ K₁.faces ∧ (piece σ t i).card = 3 := by
  by_cases hs : σ ⊆ t
  · have hit := hs (hi hs)
    obtain ⟨x, y, hxy, he⟩ := Finset.card_eq_two.1
      (show (t.erase i).card = 2 by rw [Finset.card_erase_of_mem hit, h3])
    have hxi : x ≠ i := Finset.ne_of_mem_erase (he.symm ▸ by simp : x ∈ t.erase i)
    have hyi : y ≠ i := Finset.ne_of_mem_erase (he.symm ▸ by simp : y ∈ t.erase i)
    have hset : t = {x, y, i} := by
      rw [← Finset.insert_erase hit, he]
      ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have hp : piece σ t i = {x.castSucc, y.castSucc, Fin.last n} := by
      rw [piece, if_pos hs, he]
      ext; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, exists_eq_or_imp,
        exists_eq_left]
      tauto
    refine ⟨?_, ?_⟩
    · rcases h.coherent.positive x y i hxy hxi hyi (hset ▸ ht) with hP | hP
      · exact hp ▸ (h.triangle _ _ _ (h.new x y i hP (hset ▸ hs) (hi hs))).2.2.2
      · have hP' := h.coherent.rotate _ _ _ (h.coherent.rotate _ _ _ hP)
        have := (h.triangle _ _ _ (h.new y x i hP' (by
          rw [Finset.insert_comm]; exact hset ▸ hs) (hi hs))).2.2.2
        rwa [Finset.insert_comm, ← hp] at this
    · rw [hp]
      exact Finset.card_eq_three.2 ⟨_, _, _, (Fin.castSucc_injective _).ne hxy,
        Fin.castSucc_ne_last _, Fin.castSucc_ne_last _, rfl⟩
  · obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.1 h3
    rw [piece, if_neg hs]
    refine ⟨?_, (Finset.card_image_of_injective _ (Fin.castSucc_injective _)).trans
      (Finset.card_eq_three.2 ⟨x, y, z, hxy, hxz, hyz, rfl⟩)⟩
    simp only [Finset.image_insert, Finset.image_singleton]
    rcases h.coherent.positive x y z hxy hxz hyz ht with hP | hP
    · exact (h.triangle _ _ _ (h.old x y z hP hs)).2.2.2
    · have := (h.triangle _ _ _ (h.old x z y hP (by rwa [Finset.pair_comm]))).2.2.2
      rwa [Finset.pair_comm] at this

include h in
/-- Every new triangle is a piece. -/
theorem eq_piece {s : Finset (Fin (n + 1))} (hs : s ∈ K₁.faces) (h3 : s.card = 3) :
    ∃ t i, t ∈ K.faces ∧ t.card = 3 ∧ (σ ⊆ t → i ∈ σ) ∧ s = piece σ t i := by
  obtain ⟨a, b, c, hP, hc⟩ := h.cover s hs h3
  obtain ⟨hab, hac, hbc, hf⟩ := h.coherent.triangle a b c hP
  refine ⟨{a, b, c}, c, hf, Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩, ?_⟩
  rcases hc with ⟨hns, rfl⟩ | ⟨hσ, hcσ, rfl⟩
  · exact ⟨fun e => absurd e hns, by simp [piece, hns]⟩
  · refine ⟨fun _ => hcσ, ?_⟩
    rw [piece, if_pos hσ]
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro (rfl | rfl | rfl)
      exacts [Or.inr ⟨a, ⟨hac, Or.inl rfl⟩, rfl⟩, Or.inr ⟨b, ⟨hbc, Or.inr (Or.inl rfl)⟩, rfl⟩,
        Or.inl rfl]
    · rintro (rfl | ⟨x, ⟨hxc, rfl | rfl | rfl⟩, rfl⟩)
      exacts [Or.inr (Or.inr rfl), Or.inl rfl, Or.inr (Or.inl rfl), absurd rfl hxc]

/-- Two pieces that share an edge at a vertex are exchanged by a function that does not change
across edges. -/
theorem piece_step {w v : Fin (n + 1)} {F : Finset (Fin (n + 1)) → Prop}
    (hF : ∀ u a b, u ≠ w → a ≠ u → a ≠ w → b ≠ u → b ≠ w → {a, u, w} ∈ K₁.faces →
      {b, u, w} ∈ K₁.faces → (F {a, u, w} ↔ F {b, u, w}))
    {s t : Finset (Fin (n + 1))} (hs : s ∈ K₁.faces ∧ s.card = 3) (ht : t ∈ K₁.faces ∧ t.card = 3)
    (hvw : v ≠ w) (hws : w ∈ s) (hvs : v ∈ s) (hwt : w ∈ t) (hvt : v ∈ t) : F s ↔ F t := by
  have key : ∀ r : Finset (Fin (n + 1)), r.card = 3 → w ∈ r → v ∈ r →
      ∃ a, a ≠ v ∧ a ≠ w ∧ r = {a, v, w} := fun r hr hwr hvr => by
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (show ((r.erase v).erase w).card = 1 by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hvw.symm, hwr⟩),
        Finset.card_erase_of_mem hvr, hr])
    have ha' : a ∈ (r.erase v).erase w := ha ▸ Finset.mem_singleton_self a
    simp only [Finset.mem_erase] at ha'
    refine ⟨a, ha'.2.1, ha'.1, ?_⟩
    rw [← Finset.insert_erase hvr, ← Finset.insert_erase (Finset.mem_erase.2 ⟨hvw.symm, hwr⟩), ha]
    ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  obtain ⟨a, hav, haw, rfl⟩ := key s hs.2 hws hvs
  obtain ⟨b, hbv, hbw, rfl⟩ := key t ht.2 hwt hvt
  exact hF v a b hvw hav haw hbv hbw hs.1 ht.1

include h in
/-- The pieces at a vertex are joined across edges. -/
theorem joined (w : Fin (n + 1)) (F : Finset (Fin (n + 1)) → Prop)
    (hF : ∀ u a b, u ≠ w → a ≠ u → a ≠ w → b ≠ u → b ≠ w → {a, u, w} ∈ K₁.faces →
      {b, u, w} ∈ K₁.faces → (F {a, u, w} ↔ F {b, u, w}))
    (s t : Finset (Fin (n + 1))) (hs : s ∈ K₁.faces) (ht : t ∈ K₁.faces) (hs3 : s.card = 3)
    (ht3 : t.card = 3) (hws : w ∈ s) (hwt : w ∈ t) (hFs : F s) : F t := by
  classical
  obtain ⟨s₀, i, hs₀, hs₀3, hi, rfl⟩ := h.eq_piece hs hs3
  obtain ⟨t₀, j, ht₀, ht₀3, hj, rfl⟩ := h.eq_piece ht ht3
  have hmemC : ∀ (r : Finset (Fin n)) (l x : Fin n), x ∈ r → (σ ⊆ r → x ≠ l) →
      x.castSucc ∈ piece σ r l := fun r l x hx hxl => by
    unfold piece
    split_ifs with hr
    · exact Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hxl hr, hx⟩))
    · exact Finset.mem_image_of_mem _ hx
  -- two pieces of one triangle share an edge at each of their common vertices
  have same : ∀ {r : Finset (Fin n)} {l l' : Fin n}, r ∈ K.faces → r.card = 3 →
      (σ ⊆ r → l ∈ σ) → (σ ⊆ r → l' ∈ σ) → w ∈ piece σ r l → w ∈ piece σ r l' →
      (F (piece σ r l) ↔ F (piece σ r l')) := fun {r l l'} hr hr3 hl hl' hw hw' => by
    by_cases hσr : σ ⊆ r
    · obtain ⟨u, hu, hul, hul'⟩ : ∃ u ∈ r, u ≠ l ∧ u ≠ l' := by
        by_contra! hcon
        have := Finset.card_le_card (show r ⊆ {l, l'} from fun x hx => by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact or_iff_not_imp_left.2 (hcon x hx))
        have := Finset.card_le_two (a := l) (b := l')
        omega
      by_cases hwm : w = Fin.last n
      · exact piece_step hF (v := u.castSucc) (h.piece_mem hr hr3 hl) (h.piece_mem hr hr3 hl')
          (hwm ▸ Fin.castSucc_ne_last u) hw (hmemC r l u hu fun _ => hul) hw'
          (hmemC r l' u hu fun _ => hul')
      · refine piece_step hF (v := Fin.last n) (h.piece_mem hr hr3 hl) (h.piece_mem hr hr3 hl')
          (Ne.symm hwm) hw ?_ hw' ?_ <;> simp [piece, hσr]
    · simp [piece, hσr]
  by_cases hwm : w = Fin.last n
  · -- about the centre
    have hmem : ∀ {r : Finset (Fin n)} {l : Fin n}, Fin.last n ∈ piece σ r l → σ ⊆ r :=
      fun {r l} hr => by
        by_contra hc
        simp [piece, hc, Fin.castSucc_ne_last] at hr
    have hσs := hmem (hwm ▸ hws)
    have hσt := hmem (hwm ▸ hwt)
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h.two_le
    have hm : ∀ r l, σ ⊆ r → w ∈ piece σ r l := fun r l hr => by simp [piece, hr, hwm]
    have h1 := (same hs₀ hs₀3 hi (fun _ => hb) hws (hm _ _ hσs)).1 hFs
    refine (same ht₀ ht₀3 hj (fun _ => hb) hwt (hm _ _ hσt)).2 ?_
    exact (piece_step hF (v := a.castSucc) (h.piece_mem hs₀ hs₀3 fun _ => hb)
      (h.piece_mem ht₀ ht₀3 fun _ => hb) (hwm ▸ Fin.castSucc_ne_last a) (hm _ _ hσs)
      (hmemC _ _ a (hσs ha) fun _ => hab) (hm _ _ hσt) (hmemC _ _ a (hσt ha) fun _ => hab)).1 h1
  obtain ⟨w₀, rfl⟩ := Fin.exists_castSucc_eq.2 hwm
  have hold : ∀ {r : Finset (Fin n)} {l : Fin n}, w₀.castSucc ∈ piece σ r l →
      w₀ ∈ r ∧ (σ ⊆ r → w₀ ≠ l) := fun {r l} hr => by
    by_cases hc : σ ⊆ r
    · simp only [piece, if_pos hc, Finset.mem_insert, Finset.mem_image, Finset.mem_erase] at hr
      obtain ⟨x, ⟨hxl, hxr⟩, e⟩ := hr.resolve_left (Fin.castSucc_ne_last _)
      obtain rfl := Fin.castSucc_injective _ e
      exact ⟨hxr, fun _ => hxl⟩
    · simp only [piece, if_neg hc, Finset.mem_image] at hr
      obtain ⟨x, hxr, e⟩ := hr
      obtain rfl := Fin.castSucc_injective _ e
      exact ⟨hxr, fun h => absurd h hc⟩
  let G : Finset (Fin n) → Prop := fun r =>
    ∃ l, (σ ⊆ r → l ∈ σ) ∧ w₀.castSucc ∈ piece σ r l ∧ F (piece σ r l)
  have hG : ∀ {r : Finset (Fin n)}, r ∈ K.faces → r.card = 3 → ∀ {l : Fin n}, (σ ⊆ r → l ∈ σ) →
      w₀.castSucc ∈ piece σ r l → (G r ↔ F (piece σ r l)) := fun {r} hr hr3 {l} hl hwl =>
    ⟨fun ⟨l', hl', hwl', hFl'⟩ => (same hr hr3 hl' hl hwl' hwl).1 hFl',
      fun hFl => ⟨l, hl, hwl, hFl⟩⟩
  refine (hG ht₀ ht₀3 hj hwt).1 (h.coherent.joined w₀ G (fun u a b hu hau haw hbu hbw ha hb => ?_)
    s₀ t₀ hs₀ ht₀ hs₀3 ht₀3 (hold hws).1 (hold hwt).1 ((hG hs₀ hs₀3 hi hws).2 hFs))
  have hcard : ∀ x, x ≠ u → x ≠ w₀ → ({x, u, w₀} : Finset (Fin n)).card = 3 := fun x hxu hxw =>
    Finset.card_eq_three.2 ⟨x, u, w₀, hxu, hxw, hu, rfl⟩
  by_cases hσe : σ ⊆ {u, w₀}
  · -- the edge is the one subdivided: both pieces lose its other end
    have huσ : u ∈ σ := (Finset.eq_of_subset_of_card_le hσe
      (Finset.card_le_two.trans (Nat.succ_le_of_lt h.two_le))).symm ▸ Finset.mem_insert_self u _
    have hsub : ∀ x, σ ⊆ ({x, u, w₀} : Finset (Fin n)) := fun x =>
      hσe.trans (Finset.subset_insert x _)
    have hwp : ∀ x, w₀.castSucc ∈ piece σ {x, u, w₀} u := fun x =>
      hmemC _ _ _ (by simp) fun _ => hu.symm
    rw [hG ha (hcard a hau haw) (fun _ => huσ) (hwp a),
      hG hb (hcard b hbu hbw) (fun _ => huσ) (hwp b)]
    refine piece_step hF (v := Fin.last n) (h.piece_mem ha (hcard a hau haw) fun _ => huσ)
      (h.piece_mem hb (hcard b hbu hbw) fun _ => huσ) (Fin.castSucc_ne_last _).symm (hwp a) ?_
      (hwp b) ?_ <;> simp [piece, hsub]
  · -- both pieces keep the edge
    obtain ⟨x, hxσ, hxe⟩ := Finset.not_subset.1 hσe
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxe
    have hl : ∀ y, σ ⊆ ({y, u, w₀} : Finset (Fin n)) → y ∈ σ := fun y hy => by
      have := hy hxσ
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact (this.resolve_right (by rintro (e | e); exacts [hxe.1 e, hxe.2 e])) ▸ hxσ
    have hwp : ∀ y, y ≠ w₀ → w₀.castSucc ∈ piece σ {y, u, w₀} y := fun y hy =>
      hmemC _ _ _ (by simp) fun _ => hy.symm
    have hup : ∀ y, y ≠ u → u.castSucc ∈ piece σ {y, u, w₀} y := fun y hy =>
      hmemC _ _ _ (by simp) fun _ => hy.symm
    rw [hG ha (hcard a hau haw) (hl a) (hwp a haw), hG hb (hcard b hbu hbw) (hl b) (hwp b hbw)]
    exact piece_step hF (v := u.castSucc) (h.piece_mem ha (hcard a hau haw) (hl a))
      (h.piece_mem hb (hcard b hbu hbw) (hl b)) ((Fin.castSucc_injective _).ne hu) (hwp a haw)
      (hup a hau) (hwp b hbw) (hup b hbu)

include h in
/-- **The orderings of the subdivided complex are coherent.** -/
theorem isCoherent : IsCoherent K₁ P₁ where
  rotate := h.rotate
  triangle := h.triangle
  positive := h.positive
  asymm := h.asymm
  unique _ _ _ _ := h.unique
  card_le_three := h.card_le_three
  joined := h.joined
  oneSided d hd hd' := by
    obtain ⟨e, he, he'⟩ := (h.isFree_iff d).1 hd
    obtain ⟨e₂, he₂, he₂'⟩ := (h.isFree_iff d.swap).1 hd'
    refine h.coherent.oneSided e he ?_
    have : e.swap = e₂ := by
      have h1 : (d.1.2, d.1.1) = (e₂.1.1.castSucc, e₂.1.2.castSucc) := he₂'
      rw [he'] at h1
      obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h1
      exact Subtype.ext (Prod.ext (Fin.castSucc_injective _ h2) (Fin.castSucc_injective _ h3))
    exact this ▸ he₂
  twoFree d d' x hd hd' hx hdd hxd := by
    obtain ⟨e, he, he'⟩ := (h.isFree_iff d).1 hd
    obtain ⟨e₂, he₂, he₂'⟩ := (h.isFree_iff d').1 hd'
    obtain ⟨e₃, he₃, he₃'⟩ := (h.isFree_iff x).1 hx
    have h1 := h.coherent.twoFree e e₂ e₃ he he₂ he₃
      (Fin.castSucc_injective _ (by rw [he', he₂'] at hdd; exact hdd))
      (Fin.castSucc_injective _ (by rw [he', he₃'] at hxd; exact hxd))
    exact Subtype.ext (by rw [he', he₂', h1])
  dart_at x := by
    obtain ⟨t, ht, ht3, l, hl, hx⟩ : ∃ t ∈ K.faces, t.card = 3 ∧ ∃ l, (σ ⊆ t → l ∈ σ) ∧
        x ∈ piece σ t l := by
      have key : ∀ a, ∃ t ∈ K.faces, t.card = 3 ∧ a ∈ t ∧
          (a ∈ σ → insert a σ ∈ K.faces → σ ⊆ t) := fun a => by
        by_cases haσ : a ∈ σ
        · obtain ⟨b, c, hp, hs, -⟩ := (h.exists_around (a := a) (by
            rw [Finset.insert_eq_of_mem haσ]; exact h.mem_faces)).1
          obtain ⟨h1, h2, h3, hf⟩ := h.coherent.triangle _ _ _ hp
          exact ⟨_, hf, Finset.card_eq_three.2 ⟨b, a, c, h1, h2, h3, rfl⟩, by simp, fun _ _ => hs⟩
        · obtain ⟨d, hd⟩ := h.coherent.dart_at a
          by_cases hf : IsFree P d
          · obtain ⟨c, hc⟩ := Classical.not_forall_not.1 (h.coherent.oneSided d hf)
            obtain ⟨h1, h2, h3, hf'⟩ := h.coherent.triangle _ _ _ hc
            exact ⟨_, hf', Finset.card_eq_three.2 ⟨_, _, c, h1, h2, h3, rfl⟩,
              hd ▸ by simp [Dart.swap], fun e => absurd e haσ⟩
          · obtain ⟨c, hc⟩ := Classical.not_forall_not.1 hf
            obtain ⟨h1, h2, h3, hf'⟩ := h.coherent.triangle _ _ _ hc
            exact ⟨_, hf', Finset.card_eq_three.2 ⟨_, _, c, h1, h2, h3, rfl⟩,
              hd ▸ by simp, fun e => absurd e haσ⟩
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h.two_le
      refine Fin.lastCases ?_ (fun y => ?_) x
      · obtain ⟨t, ht, ht3, hat, hat'⟩ := key a
        have hs := hat' ha (by rw [Finset.insert_eq_of_mem ha]; exact h.mem_faces)
        exact ⟨t, ht, ht3, a, fun _ => ha, by simp [piece, hs]⟩
      · obtain ⟨t, ht, ht3, hyt, -⟩ := key y
        obtain ⟨l, hl, hly⟩ := Finset.exists_mem_ne h.two_le y
        refine ⟨t, ht, ht3, l, fun _ => hl, ?_⟩
        unfold piece
        split_ifs <;> simp [hyt, hly.symm]
    obtain ⟨hp, hp3⟩ := h.piece_mem ht ht3 hl
    obtain ⟨y, hy, hyx⟩ := Finset.exists_mem_ne (s := piece σ t l) (by omega) x
    exact ⟨⟨(x, y), hyx.symm, (K₁.isRelLowerSet_faces hp).2
      (Finset.insert_subset hx (Finset.singleton_subset_iff.2 hy)) (Finset.insert_nonempty _ _)⟩,
      rfl⟩

variable {ι : Type} {v : ι → Fin n} (S : DiscClosure K P v)

include h S in
/-- **The extended surface on the subdivided complex**, with the same marked vertices. -/
theorem nonempty_discClosure :
    Nonempty (DiscClosure K₁ P₁ fun j => (v j).castSucc) := by
  classical
  have hT : IsTriangleOrder K P :=
    ⟨h.coherent.rotate, h.coherent.triangle, h.coherent.positive, h.coherent.asymm⟩
  choose pre hpre hpre' using fun d : {d : K₁.Dart // IsFree P₁ d} => (h.isFree_iff d.1).1 d.2
  choose L hL using fun d => (Surfaces.isFree_iff hT S (pre d)).1 (hpre d)
  have hnext : ∀ d e : K.Dart, IsFree P d → IsFree P e → d.1.2 = e.1.1 →
      (S.rot⁻¹ * Dart.flip K) d = e := fun d e hd he hde => by
    obtain ⟨j, hj⟩ := (Surfaces.isFree_iff hT S d).1 hd
    exact h.coherent.freeUnique _ _ ((Surfaces.isFree_iff hT S _).2 ⟨j, (face_next S d).trans hj⟩) he
      ((fst_next S d).trans hde)
  have hinj : ∀ {d e : {d : K₁.Dart // IsFree P₁ d}}, pre d = pre e → d = e := fun {d e} he =>
    Subtype.ext (Subtype.ext (by rw [hpre', hpre', he]))
  have hlift : ∀ d : K.Dart, IsFree P d → ∃ d₁, pre d₁ = d := fun d hd => by
    obtain ⟨d₁, hd₁⟩ := h.exists_old_dart d (h.not_subset_of_isFree hd)
    refine ⟨⟨d₁, (h.isFree_iff d₁).2 ⟨d, hd, hd₁⟩⟩, ?_⟩
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1
      ((hpre' ⟨d₁, (h.isFree_iff d₁).2 ⟨d, hd, hd₁⟩⟩).symm.trans hd₁)
    exact Subtype.ext (Prod.ext (Fin.castSucc_injective _ h1) (Fin.castSucc_injective _ h2))
  refine h.isCoherent.nonempty_discClosure L (fun d e hde => ?_) (fun d e hde => ?_) fun j => ?_
  · rw [hpre', hpre'] at hde
    have := hnext _ _ (hpre d) (hpre e) (Fin.castSucc_injective _ hde)
    refine Sum.inr.inj ((hL d).symm.trans ?_)
    rw [← hL e, ← this, face_next]
  · obtain ⟨k, hk⟩ := ((S.face_eq_iff _ _).1
      ((hL d).trans ((congrArg Sum.inr hde).trans (hL e).symm))).exists_nat_pow_eq
    induction k generalizing d with
    | zero => exact hinj hk ▸ .refl _
    | succ k ih =>
      obtain ⟨d', hd'⟩ := hlift ((S.rot⁻¹ * Dart.flip K) (pre d))
        ((Surfaces.isFree_iff hT S _).2 ⟨L d, (face_next S _).trans (hL d)⟩)
      have hL' : L d' = L d :=
        Sum.inr.inj ((hL d').symm.trans (by rw [hd', face_next, hL]))
      refine .trans _ d' _ (.rel _ _ ?_) (ih d' (hL'.trans hde) ?_)
      · rw [hpre', hpre', hd', fst_next]
      · rw [pow_succ, Equiv.Perm.mul_apply] at hk
        rw [hd']
        exact hk
  · obtain ⟨d, hd⟩ := hlift (S.discBase j)
      ((Surfaces.isFree_iff hT S _).2 ⟨j, S.face_discBase j⟩)
    refine ⟨d, Sum.inr.inj ((hL d).symm.trans ?_), ?_⟩
    · rw [hd, S.face_discBase]
    · rw [hpre', hd, S.vert_discBase]

include h in
/-- Every old dart is a new one. -/
theorem exists_lift (d : K.Dart) : ∃ d₁ : K₁.Dart, d₁.1 = liftPair σ d.1 := by
  by_cases hs : σ ⊆ {d.1.1, d.1.2}
  · have hσ := Finset.eq_of_subset_of_card_le hs
      (Finset.card_le_two.trans (Nat.succ_le_of_lt h.two_le))
    obtain ⟨c, hc⟩ := Classical.not_forall_not.1 (h.inner d hσ)
    obtain ⟨-, -, -, hf⟩ := h.triangle _ _ _ (h.new c d.1.1 d.1.2
      (h.coherent.rotate _ _ _ (h.coherent.rotate _ _ _ hc))
      (hs.trans (Finset.subset_insert c _)) (by rw [hσ]; simp))
    refine ⟨⟨(d.1.1.castSucc, Fin.last n), Fin.castSucc_ne_last d.1.1,
      (K₁.isRelLowerSet_faces hf).2 (Finset.subset_insert _ _) (Finset.insert_nonempty _ _)⟩, ?_⟩
    show (d.1.1.castSucc, Fin.last n) = _
    rw [liftPair, if_pos hs]
  · obtain ⟨d₁, hd₁⟩ := h.exists_old_dart d hs
    exact ⟨d₁, by rw [liftPair, if_neg hs, hd₁]⟩

include h in
/-- A lifted dart is free exactly when the old one is. -/
theorem isFree_lift_iff {d : K.Dart} {d₁ : K₁.Dart} (hd₁ : d₁.1 = liftPair σ d.1) :
    IsFree P₁ d₁ ↔ IsFree P d := by
  refine ⟨fun hf => ?_, fun hf => (h.isFree_iff d₁).2
    ⟨d, hf, by rw [hd₁, liftPair, if_neg (h.not_subset_of_isFree hf)]⟩⟩
  obtain ⟨e, he, he'⟩ := (h.isFree_iff d₁).1 hf
  rw [hd₁, liftPair] at he'
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he'
  obtain rfl : d = e := Subtype.ext (Prod.ext (Fin.castSucc_injective _ h1) (by
    simp only at h2
    split_ifs at h2
    · exact absurd h2.symm (Fin.castSucc_ne_last _)
    · exact Fin.castSucc_injective _ h2))
  exact he

variable (S₁ : DiscClosure K₁ P₁ fun j => (v j).castSucc)

include h S in
/-- **The rotation about an old vertex**: the old one, with a dart to the centre between at
most, and at a vertex of `σ` only when `σ` is a triangle. -/
theorem rot_lift {d : K.Dart} {d₁ : K₁.Dart} (hd₁ : d₁.1 = liftPair σ d.1) :
    (S₁.rot d₁).1 = liftPair σ (S.rot d).1 ∨
      ((S₁.rot d₁).1 = (d.1.1.castSucc, Fin.last n) ∧
        (S₁.rot (S₁.rot d₁)).1 = liftPair σ (S.rot d).1 ∧
        (σ.card = 3 ∨ d.1.1 ∉ σ)) := by
  have hT : IsTriangleOrder K P :=
    ⟨h.coherent.rotate, h.coherent.triangle, h.coherent.positive, h.coherent.asymm⟩
  have hT₁ := h.isTriangleOrder
  by_cases hf : IsFree P d
  · left
    obtain ⟨z, hz, hzd, hr⟩ := rot_of_isFree hT S hf
    obtain ⟨z₁, hz₁, hzd₁, hr₁⟩ := rot_of_isFree hT₁ S₁ ((h.isFree_lift_iff hd₁).2 hf)
    obtain ⟨y, hy, hy'⟩ := (h.isFree_iff z₁).1 hz₁
    rw [hy', hd₁, liftPair] at hzd₁
    have hyz : y = z :=
      (h.coherent.existsUnique_free_out hz).2 y hy
        ((Fin.castSucc_injective _ hzd₁).trans hzd.symm)
    have hns : ¬ σ ⊆ {z.1.2, z.1.1} := by
      rw [Finset.pair_comm]
      exact h.not_subset_of_isFree hz
    rw [hr, hr₁]
    show (z₁.1.2, z₁.1.1) = liftPair σ (z.1.2, z.1.1)
    rw [liftPair, if_neg hns, hy', hyz]
  obtain ⟨c, hc⟩ := Classical.not_forall_not.1 hf
  have hr := rot_of_mem hT S hc
  have hnew : σ ⊆ {d.1.1, d.1.2, c} → d.1.2 ∈ σ → ∀ e : K₁.Dart,
      e.1 = (d.1.1.castSucc, Fin.last n) → (S₁.rot e).1 = (d.1.1.castSucc, c.castSucc) :=
    fun hs hb e he => by
      have := h.rotate _ _ _ (h.new c d.1.1 d.1.2
        (h.coherent.rotate _ _ _ (h.coherent.rotate _ _ _ hc))
        (fun x hx => by
          have := hs hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          tauto) hb)
      rw [show (d.1.1.castSucc : Fin (n + 1)) = e.1.1 by rw [he]] at this ⊢
      rw [show Fin.last n = e.1.2 by rw [he]] at this
      exact rot_of_mem hT₁ S₁ this
  rw [hr]
  by_cases hs : σ ⊆ {d.1.1, d.1.2}
  · left
    have hσ := Finset.eq_of_subset_of_card_le hs
      (Finset.card_le_two.trans (Nat.succ_le_of_lt h.two_le))
    obtain ⟨-, -, hbc, -⟩ := h.coherent.triangle _ _ _ hc
    have hns : ¬ σ ⊆ {d.1.1, c} := fun e => by
      have := e (hσ ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d.1.2))
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with e' | e'
      exacts [d.2.1 e'.symm, hbc e']
    refine Eq.trans (hnew (fun x hx => ?_) (by rw [hσ]; simp) d₁ ?_) ?_
    · have := hs hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      tauto
    · rw [hd₁, liftPair, if_pos hs]
    · rw [liftPair, if_neg hns]
  have hd₁' : d₁.1 = (d.1.1.castSucc, d.1.2.castSucc) := by rw [hd₁, liftPair, if_neg hs]
  by_cases hs3 : σ ⊆ {d.1.1, d.1.2, c}
  · obtain ⟨x, hx, hxn⟩ := Finset.not_subset.1 hs
    have hxc := hs3 hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxc hxn
    obtain rfl : x = c := (hxc.resolve_left hxn.1).resolve_left hxn.2
    have h1 : (S₁.rot d₁).1 = (d.1.1.castSucc, Fin.last n) := by
      have := h.new _ _ _ hc hs3 hx
      rw [show (d.1.1.castSucc : Fin (n + 1)) = d₁.1.1 by rw [hd₁'],
        show (d.1.2.castSucc : Fin (n + 1)) = d₁.1.2 by rw [hd₁']] at this
      rw [rot_of_mem hT₁ S₁ this, hd₁']
    by_cases hac : σ ⊆ {d.1.1, x}
    · exact Or.inl (h1.trans (by rw [liftPair, if_pos hac]))
    · obtain ⟨y, hy, hyn⟩ := Finset.not_subset.1 hac
      have hyc := hs3 hy
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hyc hyn
      have hb : d.1.2 ∈ σ := ((hyc.resolve_left hyn.1).resolve_right hyn.2) ▸ hy
      refine Or.inr ⟨h1, (hnew hs3 hb _ h1).trans (by rw [liftPair, if_neg hac]), ?_⟩
      obtain ⟨hab', hax, hbx, -⟩ := h.coherent.triangle _ _ _ hc
      refine or_iff_not_imp_right.2 fun ha => le_antisymm
        (h.coherent.card_le_three σ h.mem_faces) ?_
      rw [← Finset.card_eq_three.2 ⟨d.1.1, d.1.2, x, hab', hax, hbx, rfl⟩]
      exact Finset.card_le_card (Finset.insert_subset (not_not.1 ha)
        (Finset.insert_subset hb (Finset.singleton_subset_iff.2 hx)))
  · left
    have hns : ¬ σ ⊆ {d.1.1, c} := fun e => hs3 (fun x hx => by
      have := e hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      tauto)
    have := h.old _ _ _ hc hs3
    rw [show (d.1.1.castSucc : Fin (n + 1)) = d₁.1.1 by rw [hd₁'],
      show (d.1.2.castSucc : Fin (n + 1)) = d₁.1.2 by rw [hd₁']] at this
    rw [rot_of_mem hT₁ S₁ this, liftPair, if_neg hns, hd₁']

include h in
/-- **The rotation about the centre.** -/
theorem rot_centre {a b c : Fin n} (hp : ![a, b, c] ∈ P) (hs : σ ⊆ {a, b, c}) (hc : c ∈ σ)
    {e : K₁.Dart} (he : e.1 = (Fin.last n, a.castSucc)) :
    (S₁.rot e).1 = (Fin.last n, b.castSucc) := by
  have := h.rotate _ _ _ (h.rotate _ _ _ (h.new a b c hp hs hc))
  rw [show Fin.last n = e.1.1 by rw [he], show a.castSucc = e.1.2 by rw [he]] at this
  rw [rot_of_mem h.isTriangleOrder S₁ this, he]

include h S in
/-- **The discs keep their sides and their first sides.** -/
theorem face_lift_inr_iff {d : K.Dart} {d₁ : K₁.Dart} (hd₁ : d₁.1 = liftPair σ d.1) (j : ι) :
    (S₁.face d₁ = Sum.inr j ↔ S.face d = Sum.inr j) ∧
      (d = S.discBase j → S₁.discBase j = d₁) := by
  have hT : IsTriangleOrder K P :=
    ⟨h.coherent.rotate, h.coherent.triangle, h.coherent.positive, h.coherent.asymm⟩
  have hT₁ := h.isTriangleOrder
  have hbase : ∀ (d : K.Dart) (d₁ : K₁.Dart), d₁.1 = liftPair σ d.1 → ∀ j,
      d = S.discBase j → S₁.discBase j = d₁ := fun d d₁ hd₁ j hd => by
    refine h.isCoherent.freeUnique _ _
      ((Surfaces.isFree_iff hT₁ S₁ _).2 ⟨j, S₁.face_discBase j⟩)
      ((h.isFree_lift_iff hd₁).2 ((Surfaces.isFree_iff hT S d).2 ⟨j, hd ▸ S.face_discBase j⟩)) ?_
    rw [S₁.vert_discBase, hd₁, liftPair, hd, S.vert_discBase]
  have key : ∀ (d : K.Dart) (d₁ : K₁.Dart), d₁.1 = liftPair σ d.1 → ∀ j,
      S.face d = Sum.inr j → S₁.face d₁ = Sum.inr j := by
    intro d d₁ hd₁ j hj
    obtain ⟨k, hk⟩ :=
      ((S.face_eq_iff _ _).1 ((S.face_discBase j).trans hj.symm)).exists_nat_pow_eq
    induction k generalizing d d₁ with
    | zero =>
      rw [pow_zero, Equiv.Perm.one_apply] at hk
      rw [← hbase d d₁ hd₁ j hk.symm, S₁.face_discBase]
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply] at hk
      set e := ((S.rot⁻¹ * Dart.flip K) ^ k) (S.discBase j)
      have he : S.face e = Sum.inr j := by rw [← face_next S e, hk, hj]
      obtain ⟨e₁, he₁⟩ := h.exists_lift e
      have hf₁ := ih e e₁ he₁ he rfl
      have hfd := (h.isFree_lift_iff hd₁).2 ((Surfaces.isFree_iff hT S d).2 ⟨j, hj⟩)
      have hfe : IsFree P e := (Surfaces.isFree_iff hT S e).2 ⟨j, he⟩
      have : (S₁.rot⁻¹ * Dart.flip K₁) e₁ = d₁ := h.isCoherent.freeUnique _ _
        ((Surfaces.isFree_iff hT₁ S₁ _).2 ⟨j, (face_next S₁ _).trans hf₁⟩) hfd (by
          rw [fst_next, he₁, hd₁, liftPair, if_neg (h.not_subset_of_isFree hfe), ← hk, liftPair,
            fst_next])
      rw [← this, face_next]
      exact hf₁
  refine ⟨⟨fun hj => ?_, key d d₁ hd₁ j⟩, hbase d d₁ hd₁ j⟩
  obtain ⟨j', hj'⟩ := (Surfaces.isFree_iff hT S d).1
    ((h.isFree_lift_iff hd₁).1 ((Surfaces.isFree_iff hT₁ S₁ d₁).2 ⟨j, hj⟩))
  rw [hj', Sum.inr.inj (hj.symm.trans (key d d₁ hd₁ j' hj'))]

end IsCentredOrder

end TuraevViro.Surfaces
