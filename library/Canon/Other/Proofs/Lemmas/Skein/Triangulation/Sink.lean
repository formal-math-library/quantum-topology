import Canon.Other.Proofs.Lemmas.Skein.Triangulation.Flip
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# A sink beside a boundary segment of a triangulation

In a triangulation with all vertices on the boundary, whose edges outside `M` are treated as
walls, exchanges inside `M` reach an edge whose two sides are each followed by a wall. This is the
configuration from which Muller finds a pair of relatively prime cluster variables. His choice of
the neighbour is refined, so that cutting along it leaves two boundary segments in each part: where
the neighbour cuts off a part with one segment it is exchanged, and that part loses a face.

## Main results

* `Canon.TriangleGluing.exists_clear_next`: exchanges clear the fan at the head of a side on a wall
  that joins two vertices.
* `Canon.TriangleGluing.exists_sink`: the configuration, reached from a side with one wall beside
  it whose ends differ.
-/

namespace Canon.TriangleGluing

variable {E F : Type*} [DecidableEq F]

/-- A sequence of exchanges of edges of `M` between sides of different faces. -/
def Exchanges (M : Set E) : TriangleGluing E F → TriangleGluing E F → Prop :=
  Relation.ReflTransGen fun G G' =>
    ∃ a b, G.Glued M a b ∧ a.1 ≠ b.1 ∧ G' = G.flipAt a b

variable {M : Set E} {G G' : TriangleGluing E F}

/-- Exchanges are flips. -/
theorem Exchanges.flipPath (h : Exchanges M G G') : FlipPath M G G' :=
  Relation.ReflTransGen.mono (fun _ _ ⟨_, _, hab, hne, e⟩ => e ▸ flipStep_flipAt hab hne) _ _ h

/-- Exchanges inside a smaller set are exchanges inside a larger one. -/
theorem Exchanges.mono {M' : Set E} (hM : M ⊆ M') (h : Exchanges M G G') : Exchanges M' G G' :=
  Relation.ReflTransGen.mono (fun _ _ ⟨a, b, hab, r⟩ => ⟨a, b, hab.mono hM, r⟩) _ _ h

/-- A first exchange followed by others. -/
theorem Exchanges.head {a b : F × Fin 3} (hab : G.Glued M a b) (hne : a.1 ≠ b.1)
    (h : Exchanges M (G.flipAt a b) G') : Exchanges M G G' :=
  Relation.ReflTransGen.head ⟨a, b, hab, hne, rfl⟩ h

/-- Interior edges stay interior along exchanges. -/
theorem Exchanges.subset_interior (h : Exchanges M G G') {N : Set E}
    (hN : N ⊆ {e | G.IsInteriorEdge e}) : N ⊆ {e | G'.IsInteriorEdge e} := by
  induction h with
  | refl => exact hN
  | tail _ h ih => obtain ⟨a, b, -, -, rfl⟩ := h; exact subset_interior_flipAt ih

/-- A height persists along exchanges. -/
theorem Exchanges.exists_height (h : Exchanges M G G') {r : F × Fin 3 → ℤ} (hr : G.IsHeight r) :
    ∃ r', G'.IsHeight r' := by
  induction h with
  | refl => exact ⟨r, hr⟩
  | tail _ h ih =>
    obtain ⟨a, b, hab, hne, rfl⟩ := h
    obtain ⟨r', hr'⟩ := ih
    exact ⟨_, hr'.flipAt hab hne⟩

/-- Parts of a larger set are unchanged by exchanges. -/
theorem Exchanges.linked_iff (h : Exchanges M G G') {N : Set E} (hN : M ⊆ N) {f g : F} :
    G'.Linked N f g ↔ G.Linked N f g := by
  induction h with
  | refl => rfl
  | tail _ h ih =>
    obtain ⟨a, b, hab, hne, rfl⟩ := h
    rw [linked_flipAt_iff (hab.mono hN) hne, ih]

/-- Two walls in each part persist along exchanges. -/
theorem Exchanges.hasTwoWalls (h : Exchanges M G G') {N : Set E} (hN : M ⊆ N)
    (h₂ : G.HasTwoWalls N) : G'.HasTwoWalls N := by
  induction h with
  | refl => exact h₂
  | tail _ h ih =>
    obtain ⟨a, b, hab, hne, rfl⟩ := h
    exact ih.flipAt (hab.mono hN) hne

/-- How a sum over the sides changes when the tails change by an exchange. -/
theorem sum_flipTail [Fintype F] {a b : F × Fin 3} (h : a.1 ≠ b.1) (φ : F × Fin 3 → ℕ) :
    (∑ d, φ (flipTail a b d)) + φ a + φ b =
      (∑ d, φ d) + φ (nextSide (nextSide a)) + φ (nextSide (nextSide b)) := by
  obtain ⟨va, vb, -⟩ := flipPerm_values h
  have hab : a ≠ b := fun e => h (by rw [e])
  have key : ∀ d, φ (flipTail a b d) + ((if d = a then φ a else 0) + if d = b then φ b else 0) =
      φ (flipPerm a b d) + ((if d = a then φ (nextSide (nextSide a)) else 0) +
        if d = b then φ (nextSide (nextSide b)) else 0) := by
    intro d
    rcases eq_or_ne d a with rfl | ha
    · simp [flipTail, va, hab, Nat.add_comm]
    rcases eq_or_ne d b with rfl | hb
    · simp [flipTail, vb, ha, Nat.add_comm]
    · simp [flipTail, ha, hb]
  have := Finset.sum_congr (s₁ := Finset.univ) rfl fun d _ => key d
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Equiv.sum_comp (flipPerm a b) φ] at this
  omega

variable [Fintype F]

/-- If the ends of a side `b` on a wall have different labels, exchanges inside `M` make the side
that follows it a wall. Faces made of walls alone are untouched. -/
theorem exists_clear_next {V : Type*} (G : TriangleGluing E F) {r : F × Fin 3 → ℤ}
    (hr : G.IsHeight r) (hM : M ⊆ {e | G.IsInteriorEdge e}) {N : Set E} (hN : M ⊆ N)
    {v : F × Fin 3 → V} (hv : G.IsLabelling N v) {b : F × Fin 3} (hb : G.side b.1 b.2 ∉ M)
    (hne : v b ≠ v (nextSide b)) :
    ∃ G' b' v', Exchanges M G G' ∧ G'.side b'.1 b'.2 = G.side b.1 b.2 ∧
      G'.side (nextSide b').1 (nextSide b').2 ∉ M ∧ G'.IsLabelling N v' ∧
      G.Linked M b.1 b'.1 ∧ v' b' = v b ∧ v' (nextSide b') = v (nextSide b) ∧
      ∀ f, (∀ n, G.side f n ∉ M) → (∀ n, G'.side f n = G.side f n) ∧ (f ≠ b.1 → b'.1 ≠ f) := by
  classical
  generalize hμ : (2 * ∑ d, if v d = v (nextSide b) then 1 else 0) +
    (if v (nextSide (nextSide b)) = v (nextSide b) then 0 else 1) = μ
  induction μ using Nat.strong_induction_on generalizing G r v b with
  | _ μ ih => ?_
  by_cases hw : G.side (nextSide b).1 (nextSide b).2 ∈ M
  swap
  · exact ⟨G, b, v, .refl, rfl, hw, hv, .refl _, rfl, rfl, fun f _ =>
        ⟨fun _ => rfl, fun h => h.symm⟩⟩
  set a := nextSide b with ha
  obtain ⟨c, hac⟩ := exists_glued hM (a := a) hw
  have hfc : a.1 ≠ c.1 := hr.fst_ne hac
  obtain ⟨va, vc, v1, v2, w1, w2⟩ := flipPerm_values hfc
  have hbv : nextSide (nextSide a) = b := by rw [ha, nextSide_nextSide_nextSide]
  have hca := hv c a (hac.symm.mono hN)
  have hac' := hv a c (hac.mono hN)
  have n1 : nextSide c ≠ a := fun e => hfc (congrArg Prod.fst e).symm
  have n2 : nextSide (nextSide c) ≠ a := fun e => hfc (congrArg Prod.fst e).symm
  have nn : nextSide (nextSide c) ≠ c := fun e =>
    nextSide_ne c (by simpa using (congrArg nextSide e).symm)
  have e₁ : flipTail a c (nextSide c) = b := by
    rw [flipTail, if_neg n1, if_neg (nextSide_ne c), w1, hbv]
  have e₂ : flipTail a c (nextSide (nextSide c)) = nextSide c := by
    rw [flipTail, if_neg n2, if_neg nn, w2]
  have e₃ : flipTail a c c = nextSide (nextSide c) := by
    rw [flipTail, if_neg (fun e => hfc (congrArg Prod.fst e).symm), if_pos rfl]
  set v₁ := v ∘ flipTail a c with hv₁
  have hb₁ : v₁ (nextSide c) = v b := congrArg v e₁
  have ha₁ : v₁ (nextSide (nextSide c)) = v a := by
    simp only [hv₁, Function.comp_apply, e₂, hca]
  have hlt : (2 * ∑ d, if v₁ d = v₁ (nextSide (nextSide c)) then 1 else 0) +
      (if v₁ (nextSide (nextSide (nextSide c))) = v₁ (nextSide (nextSide c)) then 0 else 1) <
        μ := by
    have hs := sum_flipTail hfc fun d => if v d = v a then 1 else 0
    rw [ha₁, nextSide_nextSide_nextSide]
    simp only [hv₁, Function.comp_apply, e₃]
    simp only [hbv, if_true, if_neg hne] at hs
    rw [← hac', ← hμ] at *
    split_ifs at hs ⊢ <;> simp_all <;> omega
  obtain ⟨G', b', v', hex, hside, hwall, hv', hlink, hvb, hva, hfix⟩ := ih _ hlt (G.flipAt a c)
    (hr.flipAt hac hfc) (subset_interior_flipAt hM) (hv.flipAt (hac.mono hN) hfc) (b := nextSide c)
    (by rw [flipAt_side, w1, hbv]; exact hb)
    (show v₁ (nextSide c) ≠ v₁ (nextSide (nextSide c)) by rw [hb₁, ha₁]; exact hne) rfl
  refine ⟨G', b', v', hex.head hac hfc, by rw [hside, flipAt_side, w1, hbv], hwall, hv',
    hac.linked.trans ((linked_flipAt_iff hac hfc).1 hlink), hvb.trans hb₁, hva.trans ha₁, fun f hf
        => ?_⟩
  have hfa : f ≠ a.1 := fun e => hf a.2 (e ▸ hw)
  have hfc' : f ≠ c.1 := fun e => hf c.2 (e ▸ hac.symm.2.2)
  have hfix' : ∀ n, (G.flipAt a c).side f n = G.side f n := fun n => by
    change G.side (flipPerm a c (f, n)).1 (flipPerm a c (f, n)).2 = _
    rw [flipPerm_of_ne (d := (f, n)) hfa hfc']
  obtain ⟨h₁, h₂⟩ := hfix f fun n => by rw [hfix']; exact hf n
  exact ⟨fun n => (h₁ n).trans (hfix' n), fun _ => h₂ hfc'⟩

omit [DecidableEq F] [Fintype F] in
/-- Faces linked across `M` are linked without an edge `e`, or each is so linked to a face of the
sides of `e`. -/
theorem Linked.remove {c c' : F × Fin 3} (hc : G.Glued M c c') {f g : F} (h : G.Linked M f g) :
    G.Linked (M \ {G.side c.1 c.2}) f g ∨
      (G.Linked (M \ {G.side c.1 c.2}) f c.1 ∨ G.Linked (M \ {G.side c.1 c.2}) f c'.1) ∧
      (G.Linked (M \ {G.side c.1 c.2}) g c.1 ∨ G.Linked (M \ {G.side c.1 c.2}) g c'.1) := by
  induction h with
  | rel f g h =>
    obtain ⟨a, b, hab, rfl, rfl⟩ := h
    by_cases e : G.side a.1 a.2 = G.side c.1 c.2
    · have hd : ∀ d : F × Fin 3, G.side d.1 d.2 = G.side c.1 c.2 → d = c ∨ d = c' := fun d hd =>
        or_iff_not_imp_left.2 fun hdc => (hc.unique ⟨Ne.symm hdc, hd.symm, hc.2.2⟩).symm
      refine .inr ⟨?_, ?_⟩
      · rcases hd a e with rfl | rfl
        exacts [.inl (.refl _), .inr (.refl _)]
      · rcases hd b (hab.2.1 ▸ e) with rfl | rfl
        exacts [.inl (.refl _), .inr (.refl _)]
    · exact .inl (Glued.linked ⟨hab.1, hab.2.1, hab.2.2, e⟩)
  | refl f => exact .inl (.refl _)
  | symm f g _ ih => exact ih.imp Linked.symm And.symm
  | trans f g k _ _ ih ih' =>
    rcases ih with h | ⟨hf, hg⟩
    · rcases ih' with h' | ⟨hg, hk⟩
      · exact .inl (h.trans h')
      · exact .inr ⟨hg.imp h.trans h.trans, hk⟩
    · rcases ih' with h' | ⟨-, hk⟩
      · exact .inr ⟨hf, hg.imp h'.symm.trans h'.symm.trans⟩
      · exact .inr ⟨hf, hk⟩

omit [DecidableEq F] [Fintype F] in
/-- Cutting along an edge keeps two walls in each part once each of its sides has a second wall in
its part. -/
theorem hasTwoWalls_remove {c c' : F × Fin 3} (hc : G.Glued M c c') (h : G.HasTwoWalls M)
    (h₁ : ∃ d, d ≠ c ∧ G.Linked (M \ {G.side c.1 c.2}) c.1 d.1 ∧
      G.side d.1 d.2 ∉ M \ {G.side c.1 c.2})
    (h₂ : ∃ d, d ≠ c' ∧ G.Linked (M \ {G.side c.1 c.2}) c'.1 d.1 ∧
      G.side d.1 d.2 ∉ M \ {G.side c.1 c.2}) :
    G.HasTwoWalls (M \ {G.side c.1 c.2}) := by
  intro f
  by_cases hf : G.Linked (M \ {G.side c.1 c.2}) f c.1
  · obtain ⟨d, hd, hl, hs⟩ := h₁
    exact ⟨c, d, hd.symm, hf, hf.trans hl, fun h => h.2 rfl, hs⟩
  by_cases hf' : G.Linked (M \ {G.side c.1 c.2}) f c'.1
  · obtain ⟨d, hd, hl, hs⟩ := h₂
    exact ⟨c', d, hd.symm, hf', hf'.trans hl, fun h => h.2 hc.2.1.symm, hs⟩
  obtain ⟨a, b, hab, ha, hb, wa, wb⟩ := h f
  have key : ∀ d, G.Linked M f d → G.Linked (M \ {G.side c.1 c.2}) f d := fun d hd =>
    (hd.remove hc).resolve_right fun e => e.1.elim hf hf'
  exact ⟨a, b, hab, key _ ha, key _ hb, fun e => wa e.1, fun e => wb e.1⟩

/-- Exchanges reach a side `a` followed by a wall, with ends of different labels, such that
cutting along the third side of its face leaves two walls in each part. -/
theorem exists_safe {V : Type*} (G : TriangleGluing E F) {r : F × Fin 3 → ℤ} (hr : G.IsHeight r)
    (hM : M ⊆ {e | G.IsInteriorEdge e}) (h₂ : G.HasTwoWalls M) {v : F × Fin 3 → V}
    (hv : G.IsLabelling M v) {a : F × Fin 3} (ha : G.side a.1 a.2 ∈ M)
    (hw : G.side (nextSide a).1 (nextSide a).2 ∉ M)
    (hx : G.side (nextSide (nextSide a)).1 (nextSide (nextSide a)).2 ∈ M)
    (hne : v a ≠ v (nextSide a)) :
    ∃ G' a', ∃ v' : F × Fin 3 → V, Exchanges M G G' ∧ G'.IsLabelling M v' ∧
      G'.side a'.1 a'.2 ∈ M ∧ G'.side (nextSide a').1 (nextSide a').2 ∉ M ∧
      G'.side (nextSide (nextSide a')).1 (nextSide (nextSide a')).2 ∈ M ∧
      v' a' ≠ v' (nextSide a') ∧
      G'.HasTwoWalls (M \ {G'.side (nextSide (nextSide a')).1 (nextSide (nextSide a')).2}) := by
  classical
  obtain ⟨c', hc'⟩ := exists_glued hM (a := nextSide (nextSide a)) hx
  generalize hN : (Finset.univ.filter fun f => G.Linked
    (M \ {G.side (nextSide (nextSide a)).1 (nextSide (nextSide a)).2}) c'.1 f).card = N
  induction N using Nat.strong_induction_on generalizing G r v a c' with
  | _ N ih => ?_
  set c := nextSide (nextSide a) with hc
  set M₀ := M \ {G.side c.1 c.2} with hM₀
  by_cases hgood : G.HasTwoWalls M₀
  · exact ⟨G, a, v, .refl, hv, ha, hw, hx, hne, hgood⟩
  have nn : ∀ d : F × Fin 3, nextSide (nextSide d) ≠ d := fun d e =>
    nextSide_ne d (by simpa using (congrArg nextSide e).symm)
  have honly : ∀ d, G.Linked M₀ c'.1 d.1 → G.side d.1 d.2 ∉ M₀ → d = c' := fun d hl hs => by
    by_contra hd
    exact hgood (hasTwoWalls_remove hc' h₂
      ⟨nextSide a, fun e => nextSide_ne (nextSide a) e.symm, .refl _, fun e => hw e.1⟩
      ⟨d, hd, hl, hs⟩)
  have hconst : ∀ d : F × Fin 3, G.Linked M₀ c'.1 d.1 → v d = v c := fun d hd => by
    obtain ⟨w, hww, hl, hval⟩ := hr.exists_wall (M := M₀) (fun e he => hM he.1) d
    rw [hval _ v (hv.mono Set.sdiff_subset), honly w (hd.trans hl) hww, hv c' c hc'.symm]
  have hfar : ¬G.Linked M₀ c'.1 c.1 := fun h =>
    hc'.1 (honly c h fun e => e.2 rfl)
  have hR : v a = v c := by
    rw [← hconst c' (.refl _), ← hv c c' hc', hc, nextSide_nextSide_nextSide]
  have hfc : c.1 ≠ c'.1 := hr.fst_ne hc'
  obtain ⟨vc, vc', v1, v2, w1, w2⟩ := flipPerm_values hfc
  have hs1 : ∀ d : F × Fin 3, d.1 = c'.1 → d ≠ c' → G.side d.1 d.2 ∈ M₀ := fun d h hd =>
    not_not.1 fun hs => hd (honly d (h ▸ Linked.refl _) hs)
  have hB₁ := hs1 (nextSide c') rfl (nextSide_ne c')
  have hcc : nextSide (nextSide c) = nextSide a := by rw [hc, nextSide_nextSide_nextSide]
  set G₁ := G.flipAt c c' with hG₁
  have hx₁ : G₁.side (nextSide (nextSide c')).1 (nextSide (nextSide c')).2 =
      G.side (nextSide c').1 (nextSide c').2 := by rw [hG₁, flipAt_side, w2]
  obtain ⟨q, hq⟩ := exists_glued hM (a := nextSide c') hB₁.1
  have hq₁ : G₁.Glued M (nextSide (nextSide c')) ((flipPerm c c').symm q) := by
    rw [hG₁, glued_flipAt_iff, w2, Equiv.apply_symm_apply]
    exact hq
  have hne₁ : (v ∘ flipTail c c') c' ≠ (v ∘ flipTail c c') (nextSide c') := by
    have n0 : c' ≠ c := hc'.1.symm
    simp only [Function.comp_apply, flipTail, n0, if_false, if_true, nextSide_ne c',
      show nextSide c' ≠ c from fun e => hfc (congrArg Prod.fst e).symm, w1, hcc]
    rw [hconst (nextSide (nextSide c')) (.refl _), ← hR]
    exact hne
  by_cases hgood₁ : G₁.HasTwoWalls (M \ {G.side (nextSide c').1 (nextSide c').2})
  · refine ⟨G₁, c', _, .single ⟨c, c', hc', hfc, rfl⟩, hv.flipAt hc' hfc, ?_, ?_, ?_, hne₁,
      by rwa [hx₁]⟩
    · rw [hG₁, flipAt_side, vc', ← hc'.2.1]; exact hx
    · rw [hG₁, flipAt_side, w1, hcc]; exact hw
    · rw [hx₁]; exact hB₁.1
  set M₁ := M \ {G.side (nextSide c').1 (nextSide c').2} with hM₁
  set q₁ := (flipPerm c c').symm q with hq₁'
  have hfar₁ : ¬G₁.Linked M₁ q₁.1 c'.1 := fun h => hgood₁ <| by
    have hd₁ : G₁.side (nextSide c').1 (nextSide c').2 ∉ M₁ := by
      rw [hG₁, flipAt_side, w1, hcc]; exact fun e => hw e.1
    have hd₂ : q₁ ≠ nextSide c' := fun e => by
      have := hq₁.2.1
      rw [e, hx₁, hG₁, flipAt_side, w1, hcc] at this
      exact hw (this ▸ hB₁.1)
    have := hasTwoWalls_remove hq₁ (h₂.flipAt hc' hfc)
      ⟨nextSide c', fun e => nextSide_ne (nextSide c') e.symm, .refl _, by rw [hx₁]; exact hd₁⟩
      ⟨nextSide c', hd₂.symm, by rw [hx₁]; exact h, by rw [hx₁]; exact hd₁⟩
    rwa [hx₁] at this
  have hlink₁ : G₁.Linked M₁ c.1 c'.1 := Glued.linked
    ⟨hc'.1, by rw [hG₁, flipAt_side, flipAt_side, vc, vc']; exact hc'.2.1, by
      rw [hG₁, flipAt_side, vc]
      exact ⟨hx, fun e => hB₁.2 e.symm⟩⟩
  have hout : ∀ f, G₁.Linked M₁ q₁.1 f → f ≠ c.1 ∧ f ≠ c'.1 := fun f h =>
    ⟨fun e => hfar₁ ((e ▸ h).trans hlink₁), fun e => hfar₁ (e ▸ h)⟩
  have hqC : G.Linked M₀ c'.1 q₁.1 := by
    have hl : G.Linked M₀ c'.1 q.1 := Glued.linked (a := nextSide c') ⟨hq.1, hq.2.1, hB₁⟩
    have hne' := hout q₁.1 (.refl _)
    have : flipPerm c c' q₁ = q₁ := flipPerm_of_ne hne'.1 hne'.2
    rw [hq₁', Equiv.apply_symm_apply] at this
    rwa [hq₁', ← this]
  have hsub : ∀ f, G₁.Linked M₁ q₁.1 f → G.Linked M₀ c'.1 f := by
    suffices ∀ f g, G₁.Linked M₁ f g → (G₁.Linked M₁ q₁.1 f → G.Linked M₀ f g) from
      fun f hf => hqC.trans (this _ _ hf (.refl _))
    intro f g h
    induction h with
    | rel f g h =>
      obtain ⟨x, y, hxy, rfl, rfl⟩ := h
      intro hf
      obtain ⟨hx', hx''⟩ := hout _ hf
      obtain ⟨hy', hy''⟩ := hout _ (hf.trans hxy.linked)
      have hg := glued_flipAt_iff.1 (hG₁ ▸ hxy)
      rw [flipPerm_of_ne hx' hx'', flipPerm_of_ne hy' hy''] at hg
      refine Glued.linked ⟨hg.1, hg.2.1, hg.2.2.1, fun e => ?_⟩
      exact hx'' (congrArg Prod.fst (hc'.unique
        ⟨fun h => hx' (congrArg Prod.fst h).symm, e.symm, hc'.2.2⟩)).symm
    | refl f => exact fun _ => .refl _
    | symm f g h ih => exact fun hg => (ih (hg.trans (Linked.symm h))).symm
    | trans f g k h _ ih ih' => exact fun hf => (ih hf).trans (ih' (hf.trans h))
  have hlt : (Finset.univ.filter fun f => G₁.Linked
      (M \ {G₁.side (nextSide (nextSide c')).1 (nextSide (nextSide c')).2}) q₁.1 f).card < N := by
    rw [hx₁, ← hN]
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).2 ⟨c'.1, ?_, ?_⟩)
    · intro f hf
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hsub f (Finset.mem_filter.1 hf).2⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, .refl _⟩
    · exact fun h => hfar₁ (Finset.mem_filter.1 h).2
  obtain ⟨G', a', v', hex, hrest⟩ := ih _ hlt G₁ (hr.flipAt hc' hfc) (subset_interior_flipAt hM)
    (h₂.flipAt hc' hfc) (hv.flipAt hc' hfc) (a := c') (c' := q₁)
    (by rw [hG₁, flipAt_side, vc', ← hc'.2.1]; exact hx)
    (by rw [hG₁, flipAt_side, w1, hcc]; exact hw)
    (by rw [hx₁]; exact hB₁.1) hne₁ hq₁ rfl
  exact ⟨G', a', v', hex.head hc' hfc, hrest⟩

/-- The configuration of Muller: exchanges inside `M` reach two glued sides, each followed by a
wall, such that the third side of the first face is on an edge of `M`, and cutting along it or
along the glued edge leaves two walls in each part. -/
theorem exists_sink {V : Type*} {r : F × Fin 3 → ℤ} (hr : G.IsHeight r)
    (hM : M ⊆ {e | G.IsInteriorEdge e}) (h₂ : G.HasTwoWalls M) {v : F × Fin 3 → V}
    (hv : G.IsLabelling M v) {a : F × Fin 3} (ha : G.side a.1 a.2 ∈ M)
    (hw : G.side (nextSide a).1 (nextSide a).2 ∉ M)
    (hx : G.side (nextSide (nextSide a)).1 (nextSide (nextSide a)).2 ∈ M)
    (hne : v a ≠ v (nextSide a)) :
    ∃ G' a' b', Exchanges M G G' ∧ G'.Glued M a' b' ∧
      G'.side (nextSide a').1 (nextSide a').2 ∉ M ∧
      G'.side (nextSide b').1 (nextSide b').2 ∉ M ∧
      G'.side (nextSide (nextSide a')).1 (nextSide (nextSide a')).2 ∈ M ∧
      G'.HasTwoWalls (M \ {G'.side a'.1 a'.2}) ∧
      G'.HasTwoWalls (M \ {G'.side (nextSide (nextSide a')).1 (nextSide (nextSide a')).2}) := by
  obtain ⟨G₁, a, v₁, hex₁, hv₁, ha, hw, hx, hne, hsafe⟩ := exists_safe G hr hM h₂ hv ha hw hx hne
  obtain ⟨r₁, hr₁⟩ := hex₁.exists_height hr
  have hM₁ := hex₁.subset_interior hM
  obtain ⟨b, hab⟩ := exists_glued hM₁ (a := a) ha
  set c := nextSide (nextSide a) with hc
  set M' := M \ {G₁.side a.1 a.2, G₁.side c.1 c.2} with hM'
  have hsub : M' ⊆ M := Set.sdiff_subset
  have hsub' : M' ⊆ M \ {G₁.side c.1 c.2} := fun e he => ⟨he.1, fun h => he.2 (Or.inr h)⟩
  obtain ⟨G', b', v', hex, hside, hwall, -, -, -, -, hfix⟩ := exists_clear_next G₁ hr₁
    (hsub.trans hM₁) hsub hv₁ (b := b) (fun e => e.2 (Or.inl hab.2.1.symm))
    (by rw [hv₁ b a hab.symm, ← hv₁ a b hab]; exact hne.symm)
  have hface : ∀ n, G₁.side a.1 n ∉ M' := by
    have key : ∀ m n : Fin 3, n = m ∨ n = m + 1 ∨ n = m + 1 + 1 := by decide
    intro n hn
    rcases key a.2 n with rfl | rfl | rfl
    · exact hn.2 (Or.inl rfl)
    · exact hw hn.1
    · exact hn.2 (Or.inr rfl)
  obtain ⟨hfa, hfb⟩ := hfix a.1 hface
  have hab' : G'.Glued M a b' := by
    refine ⟨fun e => hfb (hr₁.fst_ne hab) (congrArg Prod.fst e).symm, ?_, ?_⟩
    · rw [hside, ← hab.2.1]; exact hfa a.2
    · rw [hfa]; exact ha
  have hM'' := hex₁.subset_interior hM
  obtain ⟨r', hr'⟩ := hex.exists_height hr₁
  have hsc : G'.side c.1 c.2 = G₁.side c.1 c.2 := hfa c.2
  have hwa : G'.side (nextSide a).1 (nextSide a).2 ∉ M := by
    rw [show G'.side (nextSide a).1 (nextSide a).2 = _ from hfa (nextSide a).2]; exact hw
  have hwb : G'.side (nextSide b').1 (nextSide b').2 ∉ M := by
    intro hmem
    by_contra hcon
    refine hwall ⟨hmem, ?_⟩
    rintro (e | e)
    · exact hr'.side_nextSide_ne (M := M) hab'.symm.2.2 (by rw [e, hside, ← hab.2.1])
    · have hcb : G'.Glued M c (nextSide b') := by
        refine ⟨fun e' => hfb (hr₁.fst_ne hab) (congrArg Prod.fst e').symm, ?_, ?_⟩
        · rw [hsc]; exact e.symm
        · rw [hsc]; exact hx
      have l₁ := hr' _ _ (hab'.symm.mono (Set.subset_univ M))
      have l₂ := hr' _ _ (hcb.mono (Set.subset_univ M))
      rw [hc, nextSide_nextSide_nextSide] at l₂
      omega
  refine ⟨G', a, b', hex₁.trans (hex.mono hsub), hab', hwa, hwb, by rw [hsc]; exact hx,
    hasTwoWalls_remove hab' (Exchanges.hasTwoWalls (hex₁.trans (hex.mono hsub)) subset_rfl h₂) ?_
        ?_,
    by rw [hsc]; exact hex.hasTwoWalls hsub' hsafe⟩
  · exact ⟨nextSide a, nextSide_ne a, .refl _, fun e => hwa e.1⟩
  · exact ⟨nextSide b', nextSide_ne b', .refl _, fun e => hwb e.1⟩

end Canon.TriangleGluing
