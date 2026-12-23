/-
Replacing a patch in a sum over colourings.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.PatchCells
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.StellarSymbols
import Mathlib.GroupTheory.Perm.Fin

/-!
# Replacing a patch in a sum over colourings

With weights of a move system, the weight of a colouring does not depend on how the triangles are
read.  Two patches with named corners, the second with all pairs of names, give the same sum in
every surrounding when, for every colouring of the pairs of names of the first, the sum over the
colours of the other pairs is a multiple of the value of the first by the vertex factor.

## Main results

* `TetrahedralGluing.MarkedGluing.colouringSum_relabel`
* `TetrahedralGluing.Patch.Names.colouringSum_replace`
-/

noncomputable section

open Equiv Function Finset

namespace TetrahedralGluing

/-- A product over the classes of an involution without fixed points is one over any selection of
one point from every class. -/
theorem finprod_quot_eq_prod_of_selection {X M : Type} [CommMonoid M] [Fintype X] {p : X → X}
    (hp : ∀ x, p (p x) = x) (F : X → M) (hF : ∀ x, F (p x) = F x) (S : Finset X)
    (hS : ∀ x, x ∈ S ↔ p x ∉ S) :
    ∏ᶠ q : Quot (fun x y => p x = y), F q.out = ∏ x ∈ S, F x := by
  classical
  let sel : X → {x // x ∈ S} := fun x =>
    if h : x ∈ S then ⟨x, h⟩ else ⟨p x, (hS (p x)).2 (by rwa [hp])⟩
  have hsel : ∀ x, sel (p x) = sel x := fun x => by
    by_cases h : x ∈ S
    · have h' := (hS x).1 h
      refine Subtype.ext ?_
      simp [sel, h, h', hp]
    · have h' : p x ∈ S := (hS (p x)).2 (by rwa [hp])
      refine Subtype.ext ?_
      simp [sel, h, h']
  have hmk : ∀ x, Quot.mk (fun x y => p x = y) (sel x).1 = Quot.mk _ x := fun x => by
    simp only [sel]
    split
    · rfl
    · exact (Quot.sound (r := fun x y => p x = y) (a := x) (b := p x) rfl).symm
  let e : {x // x ∈ S} ≃ Quot (fun x y => p x = y) :=
    { toFun := fun x => Quot.mk _ x.1
      invFun := Quot.lift sel fun x y (h : p x = y) => h ▸ (hsel x).symm
      left_inv := fun x => Subtype.ext (by simp [sel, x.2])
      right_inv := fun q => by
        induction q using Quot.ind with
        | mk x => exact hmk x }
  have hconst : ∀ q : Quot (fun x y => p x = y), ∀ x, Quot.mk _ x = q → F x = F q.out := by
    intro q x hx
    have := congrArg (Quot.lift F fun a b (h : p a = b) => h ▸ (hF a).symm) (hx.trans q.out_eq.symm)
    exact this
  rw [← finprod_comp_equiv e, finprod_eq_prod_of_fintype]
  refine Eq.trans ?_ (prod_coe_sort S F)
  exact prod_congr rfl fun (x : {x // x ∈ S}) _ => (hconst _ x.1 rfl).symm

/-- An involution without fixed points has a selection of one point from every class. -/
theorem exists_selection {X : Type} [Fintype X] {p : X → X} (hp : ∀ x, p (p x) = x)
    (hne : ∀ x, p x ≠ x) : ∃ S : Finset X, ∀ x, x ∈ S ↔ p x ∉ S := by
  classical
  refine ⟨univ.filter fun x => (Quot.mk (fun x y => p x = y) x).out = x, fun x => ?_⟩
  simp only [mem_filter, Finset.mem_univ, true_and]
  let orbit : X → Finset X := fun a => {a, p a}
  have horb : ∀ a, orbit (p a) = orbit a := fun a => by simp [orbit, hp, Finset.pair_comm]
  have key : (Quot.mk (fun x y => p x = y) x).out ∈ orbit x := by
    have h := congrArg (Quot.lift orbit fun a b (h : p a = b) => h ▸ (horb a).symm)
      (Quot.mk (fun x y => p x = y) x).out_eq
    have h' : orbit (Quot.mk (fun x y => p x = y) x).out = orbit x := h
    rw [← h']
    simp [orbit]
  have hq : Quot.mk (fun x y => p x = y) (p x) = Quot.mk _ x :=
    (Quot.sound (r := fun x y => p x = y) (a := x) (b := p x) rfl).symm
  rw [hq]
  simp only [orbit, Finset.mem_insert, Finset.mem_singleton] at key
  rcases key with h | h <;> rw [h]
  · exact ⟨fun _ e => hne x e.symm, fun _ => rfl⟩
  · simp [hne x]

variable {σ ι R : Type} [CommRing R] {w : ι → R} {h : ι → ι → ι → R}
  {t : ι → ι → ι → ι → ι → ι → R} {κ : R}

omit [CommRing R] in
/-- The weight of a tetrahedron sees the colours of its edges alone. -/
theorem tetTerm_congr (t : ι → ι → ι → ι → ι → ι → R) {e e' : Fin 4 → Fin 4 → ι}
    (he : ∀ i j, i ≠ j → e i j = e' i j) : tetTerm t e = tetTerm t e' := by
  simp [tetTerm, he]

omit [CommRing R] in
/-- The weight of a triangle sees the colours of its edges alone. -/
theorem faceTerm_congr (h : ι → ι → ι → R) {e e' : Fin 4 → Fin 4 → ι} {a : Fin 4}
    (he : ∀ i j, i ≠ j → i ≠ a → j ≠ a → e i j = e' i j) : faceTerm h e a = faceTerm h e' a := by
  have h1 : ∀ n, a.succAbove n ≠ a := Fin.succAbove_ne a
  simp only [faceTerm, he _ _ (Fin.succAbove_right_injective.ne (by decide : (0 : Fin 3) ≠ 1))
    (h1 _) (h1 _), he _ _ (Fin.succAbove_right_injective.ne (by decide : (0 : Fin 3) ≠ 2))
    (h1 _) (h1 _), he _ _ (Fin.succAbove_right_injective.ne (by decide : (1 : Fin 3) ≠ 2))
    (h1 _) (h1 _)]

/-- The colour of the edge between two different labels. -/
theorem colourAt_of_ne {K : TetrahedralGluing σ} (c : K.EdgeCell → ι) (s : σ) {i j : Fin 4}
    (hij : i ≠ j) : K.colourAt c s i j = c ⟨K.cell (s, s(i, j)), by simpa using hij⟩ := by
  simp [colourAt, hij]

/-- The colour table of a tetrahedron is symmetric. -/
theorem colourAt_comm {K : TetrahedralGluing σ} (c : K.EdgeCell → ι) (s : σ) (i j : Fin 4) :
    K.colourAt c s i j = K.colourAt c s j i := by
  by_cases hij : i = j
  · rw [hij]
  · rw [colourAt_of_ne c s hij, colourAt_of_ne c s (Ne.symm hij)]
    exact congrArg c (Subtype.ext (congrArg K.cell (Prod.ext rfl Sym2.eq_swap)))

variable [Fintype ι] (H : Canon.RobertsDouble.IsMoveSystem w h t κ)

include H

/-- The weight of a tetrahedron is symmetric in its labels. -/
theorem tetTerm_perm (π : Perm (Fin 4)) : ∀ e : Fin 4 → Fin 4 → ι, (∀ i j, e i j = e j i) →
    tetTerm t (fun i j => e (π i) (π j)) = tetTerm t e := by
  have hmem : π ∈ Submonoid.closure (Set.range fun i : Fin 3 => swap i.castSucc i.succ) := by
    simp [Equiv.Perm.mclosure_swap_castSucc_succ]
  induction hmem using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    intro e he
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.reduceSucc,
        tetTerm, Equiv.swap_apply_def, Fin.reduceEq, if_true, if_false]
    · rw [he 1 0]
      exact (H.t_swap01 _ _ _ _ _ _).symm
    · rw [he 2 1]
      exact (H.t_swap12 _ _ _ _ _ _).symm
    · rw [he 3 2]
      exact (H.t_swap23 _ _ _ _ _ _).symm
  | one => intro e _; rfl
  | mul x y _ _ hx hy =>
    intro e he
    exact (hy (fun i j => e (x i) (x j)) fun i j => he _ _).trans (hx e he)

/-- The weight of a triangle is symmetric in the labels. -/
theorem faceTerm_perm (π : Perm (Fin 4)) : ∀ (e : Fin 4 → Fin 4 → ι) (a : Fin 4),
    (∀ i j, e i j = e j i) → faceTerm h (fun i j => e (π i) (π j)) a = faceTerm h e (π a) := by
  have hmem : π ∈ Submonoid.closure (Set.range fun i : Fin 3 => swap i.castSucc i.succ) := by
    simp [Equiv.Perm.mclosure_swap_castSucc_succ]
  induction hmem using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    intro e a he
    fin_cases i <;> fin_cases a <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.reduceSucc,
        faceTerm, Fin.succAbove, Fin.reduceLT, Equiv.swap_apply_def, Fin.reduceEq, if_true,
        if_false, he 1 0, he 2 1, he 3 2] <;>
      first
        | rfl
        | exact (H.h_swap _ _ _).symm
        | exact (H.h_swap12 _ _ _).symm
  | one => intro e a _; rfl
  | mul x y _ _ hx hy =>
    intro e a he
    exact (hy (fun i j => e (x i) (x j)) a fun i j => he _ _).trans (hx e (y a) he)

/-- Triangles with the same colours under a relabelling have the same weight. -/
theorem faceTerm_eq_of_map (π : Perm (Fin 4)) {e e' : Fin 4 → Fin 4 → ι}
    (hs : ∀ i j, e' i j = e' j i) {a b : Fin 4} (hb : π a = b)
    (he : ∀ i j, i ≠ j → i ≠ a → j ≠ a → e' (π i) (π j) = e i j) :
    faceTerm h e' b = faceTerm h e a := by
  rw [← hb, ← faceTerm_perm H π e' a hs]
  exact faceTerm_congr h he

/-- Two glued triangles have one weight. -/
theorem faceTerm_partner {K : TetrahedralGluing σ} (c : K.EdgeCell → ι) (f : σ × Fin 4) :
    faceTerm h (K.colourAt c (K.partner f).1) (K.partner f).2 =
      faceTerm h (K.colourAt c f.1) f.2 := by
  refine faceTerm_eq_of_map H (K.vertexMap f) (colourAt_comm c _) (K.vertexMap_self f)
    fun i j hij hi hj => ?_
  rw [colourAt_of_ne c _ hij, colourAt_of_ne c _ ((K.vertexMap f).injective.ne hij)]
  refine congrArg c (Subtype.ext (Quot.sound ?_).symm)
  exact ⟨f.2, by simp [Sym2.mem_iff, hi.symm, hj.symm], by simp⟩

/-- The weight of a colouring with the triangles read at a selection of sides. -/
theorem colouringWeight_eq {K : TetrahedralGluing σ} [Fintype σ] (S : Finset (σ × Fin 4))
    (hS : ∀ f, f ∈ S ↔ K.partner f ∉ S) (c : K.EdgeCell → ι) :
    K.colouringWeight w h t c = (∏ᶠ e, w (c e)) * (∏ s, tetTerm t (K.colourAt c s)) *
      ∏ f ∈ S, faceTerm h (K.colourAt c f.1) f.2 := by
  rw [colouringWeight, finprod_eq_prod_of_fintype (fun s => tetTerm t (K.colourAt c s)),
    finprod_quot_eq_prod_of_selection (p := K.partner) K.partner_partner
      (fun f => faceTerm h (K.colourAt c f.1) f.2) (fun f => faceTerm_partner H c f) S hS]

/-- **Renaming tetrahedra and their labels keeps the sum.** -/
theorem MarkedGluing.colouringSum_relabel {σ' : Type} [Finite σ] (K : TetrahedralGluing σ)
    (m : σ × Fin 4 → Prop) (e : σ ≃ σ') (π : σ → Perm (Fin 4)) (m' : σ' × Fin 4 → Prop)
    (hm : ∀ c : σ × Fin 4, m' (e c.1, π c.1 c.2) ↔ m c) (η : R) :
    MarkedGluing.colouringSum w h t η ⟨K.relabel e π, m'⟩ =
      MarkedGluing.colouringSum w h t η ⟨K, m⟩ := by
  classical
  have : Finite σ' := Finite.of_equiv σ e
  cases nonempty_fintype σ
  cases nonempty_fintype σ'
  set L := K.relabel e π
  let X : σ × Sym2 (Fin 4) ≃ σ' × Sym2 (Fin 4) :=
    { toFun := fun x => (e x.1, x.2.map (π x.1))
      invFun := fun y => (e.symm y.1, y.2.map ((π (e.symm y.1))⁻¹ : Perm (Fin 4)))
      left_inv := fun x => by simp [Sym2.map_map]
      right_inv := fun y => by simp [Sym2.map_map] }
  have hpart : ∀ f : σ × Fin 4, L.partner (e f.1, π f.1 f.2) =
      (e (K.partner f).1, π (K.partner f).1 (K.partner f).2) ∧
      L.vertexMap (e f.1, π f.1 f.2) = π (K.partner f).1 * K.vertexMap f * (π f.1)⁻¹ := fun f => by
    simp [L, relabel]
  have himg : ∀ (x : σ × Sym2 (Fin 4)) (a : Fin 4),
      ((L.partner (e x.1, π x.1 a)).1,
          (x.2.map (π x.1)).map (L.vertexMap (e x.1, π x.1 a))) =
        X ((K.partner (x.1, a)).1, x.2.map (K.vertexMap (x.1, a))) := fun x a => by
    simp [(hpart (x.1, a)).1, (hpart (x.1, a)).2, X, Sym2.map_map, Function.comp_def]
  let E : K.Cell ≃ L.Cell := Quot.congr X fun x y => by
    constructor
    · rintro ⟨a, ha, rfl⟩
      refine ⟨π x.1 a, ?_, himg x a⟩
      simpa [X, Sym2.mem_map] using ha
    · rintro ⟨a, ha, hy⟩
      obtain ⟨a, rfl⟩ := (π x.1).surjective a
      refine ⟨a, by simpa [X, Sym2.mem_map] using ha, X.injective ?_⟩
      rw [← himg]
      exact hy
  have hv : ∀ q, L.IsVertexCell (E q) ↔ K.IsVertexCell q := fun q => by
    induction q using Quot.ind with
    | mk x => exact Sym2.isDiag_map (π x.1).injective
  let EE : K.EdgeCell ≃ L.EdgeCell := E.subtypeEquiv fun q => not_congr (hv q).symm
  let EU : K.UnmarkedVertex m ≃ L.UnmarkedVertex m' := E.subtypeEquiv fun q => by
    refine and_congr (hv q).symm ⟨fun H' c hc e' => ?_, fun H' c hc e' => ?_⟩
    · obtain ⟨⟨s, a⟩, rfl⟩ : ∃ d : σ × Fin 4, (e d.1, π d.1 d.2) = c :=
        ⟨(e.symm c.1, (π (e.symm c.1))⁻¹ c.2), by simp⟩
      exact H' (s, a) ((hm (s, a)).1 hc) (E.injective e')
    · exact H' (e c.1, π c.1 c.2) ((hm c).2 hc) ((congrArg E e').symm.symm)
  simp only [MarkedGluing.colouringSum]
  rw [Nat.card_congr EU.symm, ← finsum_comp_equiv (EE.arrowCongr (Equiv.refl ι))]
  refine congrArg _ (finsum_congr fun c => ?_)
  set c' := EE.arrowCongr (Equiv.refl ι) c
  have hcol : ∀ s i j, i ≠ j → L.colourAt c' (e s) (π s i) (π s j) = K.colourAt c s i j := by
    intro s i j hij
    rw [colourAt_of_ne c' _ ((π s).injective.ne hij), colourAt_of_ne c s hij]
    refine congrArg c (EE.injective ?_)
    rw [Equiv.apply_symm_apply]
    exact Subtype.ext (congrArg L.cell (Prod.ext rfl (Sym2.map_mk (f := π s) i j).symm))
  obtain ⟨S, hS⟩ := exists_selection K.partner_partner K.partner_ne
  let F : σ × Fin 4 ≃ σ' × Fin 4 :=
    { toFun := fun f => (e f.1, π f.1 f.2)
      invFun := fun f => (e.symm f.1, (π (e.symm f.1))⁻¹ f.2)
      left_inv := fun f => by simp
      right_inv := fun f => by simp }
  have hS' : ∀ f, f ∈ S.map F.toEmbedding ↔ L.partner f ∉ S.map F.toEmbedding := fun f => by
    obtain ⟨g, rfl⟩ := F.surjective f
    rw [show L.partner (F g) = F (K.partner g) from (hpart g).1, mem_map_equiv, mem_map_equiv,
      F.symm_apply_apply, F.symm_apply_apply]
    exact hS g
  rw [colouringWeight_eq H _ hS', colouringWeight_eq H _ hS, ← finprod_comp_equiv EE,
    ← Equiv.prod_comp e, prod_map]
  refine congrArg₂ _ (congrArg₂ _ (finprod_congr fun q => ?_) (prod_congr rfl fun s _ => ?_))
    (prod_congr rfl fun f _ => ?_)
  · simp [c']
  · rw [← tetTerm_perm H (π s) _ (colourAt_comm c' (e s))]
    exact tetTerm_congr t (hcol s)
  · exact faceTerm_eq_of_map H (π f.1) (colourAt_comm c' (e f.1)) rfl
      fun i j hij _ _ => hcol f.1 i j hij

omit H

namespace Patch

variable {α B V τ : Type}

namespace Names

variable {P : Patch α B} {pn : B → Fin 4 ↪ V} (N : P.Names pn)

/-- The value of a patch with named corners on a colouring of the pairs of names, its inner
triangles read at the sides in `sel`. -/
def patchWeight (h : ι → ι → ι → R) (t : ι → ι → ι → ι → ι → ι → R) [Fintype α]
    (sel : Finset (α × Fin 4)) (e : Sym2 V → ι) : R :=
  (∏ i, tetTerm t fun a b => e s(N.name (i, a), N.name (i, b))) *
    ∏ f ∈ sel, faceTerm h (fun a b => e s(N.name (f.1, a), N.name (f.1, b))) f.2

end Names

/-- The colour of a pair of outer corners or names in a colouring of the classes, arbitrary at
the diagonal pairs. -/
def slotColour [Nonempty ι] {pn : B → Fin 4 ↪ V} {C : Context τ B}
    (c : {q : SlotCell pn C // ¬IsVertexSlotCell q} → ι) (s : Slot τ V) : ι :=
  open Classical in
  if hs : IsDiagSlot s then Classical.arbitrary ι else c ⟨Quot.mk _ s, hs⟩

/-- The part of a weight that belongs to the surroundings, triangles read at the sides in `SC`. -/
def outerWeight [Nonempty ι] [Fintype τ] (h : ι → ι → ι → R)
    (t : ι → ι → ι → ι → ι → ι → R) {pn : B → Fin 4 ↪ V} {C : Context τ B}
    (SC : Finset (τ × Fin 4 ⊕ B)) (c : {q : SlotCell pn C // ¬IsVertexSlotCell q} → ι) : R :=
  (∏ s, tetTerm t fun i j => slotColour c (.inl (s, s(i, j)))) *
    ∏ x ∈ SC, faceTerm h (fun i j => slotColour c (portSlot pn x s(i, j))) (portLabel x)

namespace Names

variable {P : Patch α B} {pn : B → Fin 4 ↪ V} (N : P.Names pn) (C : Context τ B)

include H in
/-- The weight of an assembled colouring is that of the surroundings times that of the patch. -/
theorem colouringWeight_assemble [Nonempty ι] [Fintype τ] [Fintype α]
    (SC : Finset (τ × Fin 4 ⊕ B)) (hSC : ∀ x, x ∈ SC ↔ C.partner x ∉ SC)
    (sel : Finset (α × Fin 4))
    (hsel : ∀ f g, P.partner (.inl f) = .inl g → (f ∈ sel ↔ g ∉ sel))
    (hsel' : ∀ f ∈ sel, (P.partner (.inl f)).isLeft)
    (c : {q : SlotCell pn C // ¬IsVertexSlotCell q} → ι) :
    (P.assemble C).colouringWeight w h t (fun q => c (N.edgeEquiv C (.inl q))) =
      (∏ᶠ q, w (c (N.edgeEquiv C (.inl q)))) * outerWeight h t SC c *
        N.patchWeight h t sel fun z => slotColour c (.inr z) := by
  classical
  set d := fun q : (P.assemble C).EdgeCell => c (N.edgeEquiv C (.inl q))
  have hcol : ∀ s i j, i ≠ j →
      (P.assemble C).colourAt d s i j = slotColour c (N.slot (s, s(i, j))) := fun s i j hij => by
    have hnd : ¬IsDiagSlot (N.slot (s, s(i, j))) := by rw [N.isDiagSlot_slot]; simpa using hij
    rw [colourAt_of_ne d s hij, slotColour, dif_neg hnd]
    exact congrArg c (Subtype.ext rfl)
  let emb : τ × Fin 4 ⊕ B → (τ ⊕ α) × Fin 4 := fun x => (P.embed x).1
  let inr' : α × Fin 4 → (τ ⊕ α) × Fin 4 := fun g => (.inr g.1, g.2)
  have hclass : ∀ {x}, ∀ g ∈ sel, emb x ≠ inr' g := fun {x} g hg e => by
    obtain ⟨k, hk⟩ := Sum.isLeft_iff.1 (hsel' g hg)
    have h1 := P.classify_embed x
    rw [show (P.embed x).1 = inr' g from e] at h1
    simp [inr', classify, hk] at h1
  have hemb : Injective emb := fun x y e => by
    have h1 := P.classify_embed x
    rw [show (P.embed x).1 = (P.embed y).1 from e, P.classify_embed y] at h1
    simp only [Sum.inl.injEq, Prod.mk.injEq] at h1
    exact h1.1.symm
  have hinr : Injective inr' := fun a b e => by
    simp only [inr', Prod.mk.injEq, Sum.inr.injEq] at e
    exact Prod.ext e.1 e.2
  let S : Finset ((τ ⊕ α) × Fin 4) := SC.image emb ∪ sel.image inr'
  have hdis : Disjoint (SC.image emb) (sel.image inr') := by
    simp only [disjoint_left, mem_image]
    rintro _ ⟨x, -, rfl⟩ ⟨g, hg, e⟩
    exact hclass g hg e.symm
  have hS : ∀ f, f ∈ S ↔ (P.assemble C).partner f ∉ S := fun f => by
    rcases hc : P.classify f with ⟨x, p⟩ | ⟨g, p⟩
    · obtain rfl : emb x = f := congrArg Prod.fst (P.embed_of_classify hc)
      have h1 : ∀ y, emb y ∈ S ↔ y ∈ SC := fun y => by
        simp only [S, mem_union, hemb.mem_finset_image, or_iff_left_iff_imp, mem_image]
        rintro ⟨g, hg, e⟩
        exact absurd e.symm (hclass g hg)
      rw [show (P.assemble C).partner (emb x) = emb (C.partner x) from (P.assemble_embed C x).1,
        h1, h1, hSC]
    · obtain ⟨s | i, a⟩ := f
      · simp [classify] at hc
      cases hp : P.partner (.inl (i, a)) with
      | inr b => simp [classify, hp] at hc
      | inl k =>
        have h1 : ∀ j l, P.partner (.inl j) = .inl l → (inr' j ∈ S ↔ j ∈ sel) := fun j l hjl => by
          simp only [S, mem_union, hinr.mem_finset_image, or_iff_right_iff_imp, mem_image]
          rintro ⟨x, -, e⟩
          have h1 := P.classify_embed x
          rw [show (P.embed x).1 = inr' j from e] at h1
          simp [inr', classify, hjl] at h1
        have hk : P.partner (.inl k) = .inl (i, a) := by rw [← hp, P.partner_partner]
        rw [show (P.assemble C).partner (.inr i, a) = inr' k from (P.assemble_inner C hp).1,
          show ((Sum.inr i, a) : (τ ⊕ α) × Fin 4) = inr' (i, a) from rfl, h1 _ _ hp, h1 _ _ hk]
        exact hsel _ _ hp
  have hface : ∀ x, faceTerm h ((P.assemble C).colourAt d (emb x).1) (emb x).2 =
      faceTerm h (fun i j => slotColour c (portSlot pn x s(i, j))) (portLabel x) := fun x => by
    refine faceTerm_eq_of_map H (P.embed x).2 (colourAt_comm d _) (P.embed_label x)
      fun i j hij hi hj => ?_
    rw [hcol _ _ _ ((P.embed x).2.injective.ne hij),
      ← N.slot_embed x (z := s(i, j)) (by simp [Sym2.mem_iff, hi.symm, hj.symm])]
    rfl
  rw [colouringWeight_eq H S hS d, prod_union hdis, prod_image hemb.injOn,
    prod_image hinr.injOn, Fintype.prod_sum_type, prod_congr rfl fun x _ => hface x,
    prod_congr (s₂ := univ) rfl fun s _ =>
      tetTerm_congr t (e' := fun i j => slotColour c (.inl (s, s(i, j)))) (hcol (.inl s)),
    prod_congr (s₂ := univ) rfl fun i _ =>
      tetTerm_congr t (e' := fun a b => slotColour c (.inr s(N.name (i, a), N.name (i, b))))
        (hcol (.inr i)),
    prod_congr (s₂ := sel) rfl fun f _ =>
      faceTerm_congr h (e' := fun a b => slotColour c (.inr s(N.name (f.1, a), N.name (f.1, b))))
        fun i j hij _ _ => hcol (.inr f.1) i j hij,
    outerWeight, patchWeight]
  ring

include H in
/-- **Replacing a patch.**  If the pairs of names all occur in `P'` and, for each colouring, the
sum over the colours of those that are absent from `P` is a power of `κ` times the value of `P`,
the exponent being the number of absent names, then the two patches give one sum. -/
theorem colouringSum_replace [Nonempty ι] [Finite τ] [Finite B] [Fintype α] [Finite V]
    {α' : Type} [Fintype α'] {P' : Patch α' B} (N' : P'.Names pn)
    (hall : IsEmpty N'.Absent) (sel : Finset (α × Fin 4))
    (hsel : ∀ f g, P.partner (.inl f) = .inl g → (f ∈ sel ↔ g ∉ sel))
    (hsel₂ : ∀ f ∈ sel, (P.partner (.inl f)).isLeft) (sel' : Finset (α' × Fin 4))
    (hsel' : ∀ f g, P'.partner (.inl f) = .inl g → (f ∈ sel' ↔ g ∉ sel'))
    (hsel'₂ : ∀ f ∈ sel', (P'.partner (.inl f)).isLeft)
    (key : ∀ e : Sym2 V → ι,
      ∑ᶠ x : {z : N.Absent // ¬z.1.IsDiag} → ι, (∏ᶠ z, w (x z)) *
          N'.patchWeight h t sel' (Function.extend (fun z => z.1.1) x e) =
        κ ^ Nat.card {z : N.Absent // z.1.IsDiag} * N.patchWeight h t sel e)
    {η : R} (hη : η * κ = 1) (m : τ × Fin 4 → Prop) (μ : V → Prop)
    (hμ : ∀ u, (∀ i a, N.name (i, a) ≠ u) → ¬μ u) :
    MarkedGluing.colouringSum w h t η (P'.withMarks C m (μ ∘ N'.name)) =
      MarkedGluing.colouringSum w h t η (P.withMarks C m (μ ∘ N.name)) := by
  classical
  cases nonempty_fintype τ
  cases nonempty_fintype V
  cases nonempty_fintype B
  have hμ' : ∀ u, (∀ i a, N'.name (i, a) ≠ u) → ¬μ u := fun u hu => by
    refine (hall.false ⟨s(u, u), fun i y e => ?_⟩).elim
    induction y with
    | h a b =>
      simp only [Sym2.map_mk, Sym2.eq_iff] at e
      exact hu i a (e.elim (·.1) (·.1))
  have h1 := N.natCard_unmarkedSlotVertex C m μ hμ
  have h2 := N'.natCard_unmarkedSlotVertex C m μ hμ'
  rw [show Nat.card {z : N'.Absent // z.1.IsDiag} = 0 from Nat.card_eq_zero.2 (.inl inferInstance),
    add_zero, h1] at h2
  simp only [MarkedGluing.colouringSum, ← h2]
  obtain ⟨SC, hSC⟩ := exists_selection C.partner_partner C.partner_ne
  let Qe := {q : SlotCell pn C // ¬IsVertexSlotCell q}
  let E := (P.assemble C).EdgeCell
  let A := {z : N.Absent // ¬z.1.IsDiag}
  have : IsEmpty {z : N'.Absent // ¬z.1.IsDiag} := inferInstance
  let G : (P'.assemble C).EdgeCell ≃ Qe :=
    (Equiv.sumEmpty _ _).symm.trans (N'.edgeEquiv C)
  have : Fintype E := Fintype.ofFinite _
  have : Fintype A := Fintype.ofFinite _
  have : Fintype Qe := Fintype.ofEquiv (E ⊕ A) (N.edgeEquiv C)
  have hP' : ∑ᶠ c, (P'.assemble C).colouringWeight w h t c =
      ∑ c : Qe → ι, (∏ q, w (c q)) * outerWeight h t SC c *
        N'.patchWeight h t sel' fun z => slotColour c (.inr z) := by
    rw [← finsum_comp_equiv (G.symm.arrowCongr (Equiv.refl ι)), finsum_eq_sum_of_fintype]
    refine sum_congr rfl fun c _ => ?_
    refine Eq.trans (colouringWeight_assemble H N' C SC hSC sel' hsel' hsel'₂ c) ?_
    rw [← finprod_eq_prod_of_fintype, ← finprod_comp_equiv G]
    rfl
  let join : (E → ι) × (A → ι) ≃ (Qe → ι) :=
    (Equiv.sumArrowEquivProdArrow E A ι).symm.trans
      ((N.edgeEquiv C).arrowCongr (Equiv.refl ι))
  have hjl : ∀ p q, join p (N.edgeEquiv C (.inl q)) = p.1 q := fun p q => by simp [join]; rfl
  have hjr : ∀ p z, join p (N.edgeEquiv C (.inr z)) = p.2 z := fun p z => by simp [join]; rfl
  let x₀ : A → ι := fun _ => Classical.arbitrary ι
  have hin : ∀ (d : E → ι) (x : A → ι) (s : Slot τ V), s ∈ Set.range N.slot →
      slotColour (join (d, x)) s = slotColour (join (d, x₀)) s := by
    rintro d x _ ⟨u, rfl⟩
    by_cases hu : IsDiagSlot (N.slot u)
    · simp [slotColour, hu]
    · simp only [slotColour, dif_neg hu]
      have he : (⟨Quot.mk _ (N.slot u), hu⟩ : Qe) = N.edgeEquiv C (.inl
          ⟨(P.assemble C).cell u, by simpa [N.isDiagSlot_slot] using hu⟩) := Subtype.ext rfl
      rw [he, hjl, hjl]
  have hext : ∀ (d : E → ι) (x : A → ι), (fun z => slotColour (join (d, x)) (.inr z)) =
      Function.extend (fun z : A => z.1.1) x fun z => slotColour (join (d, x₀)) (.inr z) := by
    intro d x
    funext z
    by_cases hz : ∃ a : A, a.1.1 = z
    · obtain ⟨a, rfl⟩ := hz
      rw [Function.Injective.extend_apply (fun a b e => Subtype.ext (Subtype.ext e))]
      have hnd : ¬IsDiagSlot (Sum.inr a.1.1 : Slot τ V) := a.2
      simp only [slotColour, dif_neg hnd]
      exact (congrArg (join (d, x)) (Subtype.ext rfl)).trans (hjr _ a)
    · rw [Function.extend_apply' _ _ _ hz]
      by_cases hd : z.IsDiag
      · simp [slotColour, IsDiagSlot, hd]
      · refine hin d x _ ?_
        by_contra hr
        exact hz ⟨⟨⟨z, fun i y e => hr ⟨(.inr i, y), congrArg Sum.inr e⟩⟩, hd⟩, rfl⟩
  let K0 : (E → ι) → R := fun d => (∏ e, w (d e)) * outerWeight h t SC (join (d, x₀))
  have hports : ∀ (y : τ × Fin 4 ⊕ B) (i j : Fin 4), i ≠ portLabel y → j ≠ portLabel y →
      portSlot pn y s(i, j) ∈ Set.range N.slot := fun y i j hi hj =>
    ⟨_, N.slot_embed y (by simp [Sym2.mem_iff, hi.symm, hj.symm])⟩
  have houter : ∀ d x, (∏ q, w (join (d, x) q)) * outerWeight h t SC (join (d, x)) =
      K0 d * ∏ z, w (x z) := by
    intro d x
    have hsplit : (∏ q, w (join (d, x) q)) = (∏ e, w (d e)) * ∏ z, w (x z) := by
      rw [← Equiv.prod_comp (N.edgeEquiv C), Fintype.prod_sum_type]
      simp only [hjl, hjr]
      rfl
    have hsame : outerWeight h t SC (join (d, x)) = outerWeight h t SC (join (d, x₀)) :=
      congrArg₂ (· * ·)
        (prod_congr rfl fun s _ => tetTerm_congr t fun i j _ =>
          hin d x (.inl (s, s(i, j))) ⟨(.inl s, s(i, j)), rfl⟩)
        (prod_congr rfl fun y _ => faceTerm_congr h fun i j _ hi hj =>
          hin d x _ (hports y i j hi hj))
    rw [hsplit, hsame]
    ring
  have hP : ∀ d, (P.assemble C).colouringWeight w h t d =
      K0 d * N.patchWeight h t sel fun z => slotColour (join (d, x₀)) (.inr z) := by
    intro d
    have h' : (fun q => join (d, x₀) (N.edgeEquiv C (.inl q))) = d := funext fun q => hjl _ q
    have h'' := colouringWeight_assemble (w := w) H N C SC hSC sel hsel hsel₂ (join (d, x₀))
    rw [h'] at h''
    simp only [hjl, finprod_eq_prod_of_fintype] at h''
    exact h''
  show _ = η ^ _ * ∑ᶠ c, (P.assemble C).colouringWeight w h t c
  calc η ^ (Nat.card ((P.withMarks C m (μ ∘ N.name)).gluing.UnmarkedVertex _) +
        Nat.card {z : N.Absent // z.1.IsDiag}) * ∑ᶠ c, (P'.assemble C).colouringWeight w h t c
      = η ^ (Nat.card ((P.withMarks C m (μ ∘ N.name)).gluing.UnmarkedVertex _) +
          Nat.card {z : N.Absent // z.1.IsDiag}) *
          ∑ d : E → ι, K0 d * (κ ^ Nat.card {z : N.Absent // z.1.IsDiag} *
            N.patchWeight h t sel fun z => slotColour (join (d, x₀)) (.inr z)) := by
        rw [hP', ← Equiv.sum_comp join, Fintype.sum_prod_type]
        refine congrArg _ (sum_congr rfl fun d _ => ?_)
        rw [← key, finsum_eq_sum_of_fintype, mul_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [houter, hext, finprod_eq_prod_of_fintype]
        ring
    _ = _ := by
        rw [finsum_eq_sum_of_fintype, pow_add, mul_assoc, mul_sum, mul_sum, mul_sum]
        refine sum_congr rfl fun d _ => ?_
        rw [hP]
        linear_combination (η ^ Nat.card ((P.withMarks C m (μ ∘ N.name)).gluing.UnmarkedVertex _) *
          K0 d * N.patchWeight h t sel fun z => slotColour (join (d, x₀)) (.inr z)) *
          (by rw [← mul_pow, hη, one_pow] :
            η ^ Nat.card {z : N.Absent // z.1.IsDiag} * κ ^ Nat.card {z : N.Absent // z.1.IsDiag} =
              1)

end Names

end Patch

end TetrahedralGluing

end
