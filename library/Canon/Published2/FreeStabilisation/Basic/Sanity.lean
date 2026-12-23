/-
Tests for free stabilisations of pointed Heegaard diagrams.
-/
import Canon.FloerAnalysis.Moves.Sanity
import Canon.HeegaardFloer.Holomorphic.SymmetricProduct.Sanity
import Canon.Lemmas.Links2.FreeStabilisation.Pair
import Canon.Published2.FreeStabilisation.Basic

/-!
# Tests for free stabilisations

* Every point off the circles and the basepoints of a diagram is the basepoint of a free pair.
* A free stabilisation has one basepoint and one circle of each kind more, and the same genus; no
  diagram is a free stabilisation of itself.
* The circles of a free pair are disjoint from all the other circles, so the enlarged diagram has
  twice as many generators.
-/

namespace Published2.FreeStabilisation.Sanity

open Set Matrix FloerAnalysis HeegaardFloer HeegaardFloer.SymmetricProductSanity

variable {D D' : PointedDiagram}

/-- Example. Every point off the circles and the basepoints is the basepoint of a free pair, whose
circles meet in two points. -/
theorem exists_isFree {p : D.Surface}
    (hp : p ∉ (⋃ i, range (D.lower i)) ∪ (⋃ j, range (D.upper j)) ∪ range D.w) :
    ∃ P : NewPair D, P.w = p ∧ (range P.lower ∩ range P.upper).ncard = 2 ∧ P.IsFree := by
  obtain ⟨a, b, ha, hb, hab, h2, hφ⟩ := Published2.Links.exists_freePair D hp
  exact ⟨⟨a, b, p, ha, hb, hab⟩, rfl, h2, h2, hφ⟩

/-- Property. The lower circles of the diagram are lower circles of the enlarged one, and the upper
circles upper circles. -/
theorem lower_mem_diagram (P : NewPair D) (i : Fin D.d) :
    D.lower i ∈ range P.diagram.lower ∧ D.upper i ∈ range P.diagram.upper :=
  ⟨⟨i.succ, rfl⟩, ⟨i.succ, rfl⟩⟩

/-- Property. The diagram enlarged by a free pair is a free stabilisation. -/
theorem isFreeStabilisation_diagram {P : NewPair D} (h : P.IsFree) :
    IsFreeStabilisation D P.diagram :=
  ⟨P, h, PointedDiagram.areDiffeomorphic_self _ _⟩

/-- Property. A free stabilisation has one basepoint more, one circle of each kind more and the same
genus. -/
theorem IsFreeStabilisation.card_eq (h : IsFreeStabilisation D D') :
    D'.k = D.k + 1 ∧ D'.d = D.d + 1 ∧ D'.genus = D.genus := by
  obtain ⟨P, -, h⟩ := h
  exact PointedDiagram.AreDiffeomorphic.card_eq _ _ _ _ h

/-- Property. No diagram is a free stabilisation of itself. -/
theorem not_isFreeStabilisation_self : ¬ IsFreeStabilisation D D := fun h =>
  D.k.succ_ne_self (IsFreeStabilisation.card_eq h).1.symm

/-- Let the set `a` be disjoint from all the sets `A i` and `B i`, and the set `b` from all the sets
`A i`. Then the common points of the tori of the families with `a` and `b` added are those of the
old tori with a common point of `a` and `b` added. -/
theorem card_torus_vecCons {S : Type*} [TopologicalSpace S] {d : ℕ} {a b : Set S}
    {A B : Fin d → Set S} (haA : ∀ i, Disjoint a (A i)) (haB : ∀ i, Disjoint a (B i)) :
    Nat.card ↥(torus (vecCons a A) ∩ torus (vecCons b B)) =
      (a ∩ b).ncard * Nat.card ↥(torus A ∩ torus B) := by
  have hcons : ∀ (x : S) (s : SymmetricProductSpace S d), ∃ t : SymmetricProductSpace S (d + 1),
      SymmetricProductSpace.points t = x ::ₘ SymmetricProductSpace.points s := fun x s => by
    obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective s
    refine ⟨SymmetricProductSpace.mk (vecCons x p), ?_⟩
    rw [SymmetricProductSpace.points_mk, SymmetricProductSpace.points_mk, List.ofFn_succ]
    rfl
  choose c hc using hcons
  have hmem : ∀ {C : Set S} {E : Fin d → Set S} {x s}, x ∈ C → s ∈ torus E →
      c x s ∈ torus (vecCons C E) := fun {C E x s} hx hs => by
    obtain ⟨p, hp, hps⟩ := (mem_torus_iff_points E s).1 hs
    refine (mem_torus_iff_points _ _).2 ⟨vecCons x p, Fin.cases hx hp, ?_⟩
    rw [hc, hps, List.ofFn_succ]
    rfl
  let f : ↥(a ∩ b) × ↥(torus A ∩ torus B) → ↥(torus (vecCons a A) ∩ torus (vecCons b B)) := fun x =>
    ⟨c x.1 x.2, hmem x.1.2.1 x.2.2.1, hmem x.1.2.2 x.2.2.2⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨⟨x, hx⟩, s, hs⟩ ⟨⟨y, hy⟩, t, ht⟩ h
      have h1 : x ::ₘ SymmetricProductSpace.points s = y ::ₘ SymmetricProductSpace.points t := by
        rw [← hc, ← hc]
        exact congrArg SymmetricProductSpace.points (congrArg Subtype.val h)
      obtain ⟨p, hp, hpt⟩ := (mem_torus_iff_points A t).1 ht.1
      have hxy : x = y := by
        have h2 : x ∈ y ::ₘ SymmetricProductSpace.points t := h1 ▸ Multiset.mem_cons_self x _
        refine (Multiset.mem_cons.1 h2).resolve_right fun h3 => ?_
        rw [hpt, Multiset.mem_coe, List.mem_ofFn] at h3
        obtain ⟨k, rfl⟩ := h3
        exact disjoint_left.1 (haA k) hx.1 (hp k)
      subst hxy
      obtain rfl := SymmetricProductSpace.ext ((Multiset.cons_inj_right x).1 h1)
      rfl
    · rintro ⟨t, htA, htB⟩
      obtain ⟨p, hp, hpt⟩ := (mem_torus_iff_points _ t).1 htA
      obtain ⟨q, hq, hqt⟩ := (mem_torus_iff_points _ t).1 htB
      have hb : p 0 ∈ b ∧ p 0 = q 0 := by
        have h1 : p 0 ∈ (List.ofFn q : Multiset S) := by
          rw [← hqt, hpt, Multiset.mem_coe, List.mem_ofFn]
          exact ⟨0, rfl⟩
        rw [Multiset.mem_coe, List.mem_ofFn] at h1
        obtain ⟨k, hk⟩ := h1
        cases k using Fin.cases with
        | zero => exact ⟨hk ▸ hq 0, hk.symm⟩
        | succ k => exact absurd (hk ▸ hq k.succ) (disjoint_left.1 (haB k) (hp 0))
      have hs : ∀ r : Fin (d + 1) → S, SymmetricProductSpace.points t = (List.ofFn r : Multiset S) →
          SymmetricProductSpace.points t =
            r 0 ::ₘ SymmetricProductSpace.points (SymmetricProductSpace.mk (Fin.tail r)) :=
        fun r hr => by
          rw [hr, SymmetricProductSpace.points_mk, List.ofFn_succ]
          rfl
      have hpq : SymmetricProductSpace.mk (Fin.tail p) = SymmetricProductSpace.mk (Fin.tail q) :=
        SymmetricProductSpace.ext ((Multiset.cons_inj_right (p 0)).1
          ((hs p hpt).symm.trans ((hs q hqt).trans (by rw [hb.2]))))
      refine ⟨⟨⟨p 0, hp 0, hb.1⟩, SymmetricProductSpace.mk (Fin.tail p),
        ⟨Fin.tail p, fun k => hp k.succ, rfl⟩, ⟨Fin.tail q, fun k => hq k.succ, hpq.symm⟩⟩, ?_⟩
      exact Subtype.ext (SymmetricProductSpace.ext ((hc _ _).trans (hs p hpt).symm))
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_prod, Nat.card_coe_set_eq]

/-- Property. The circles of a free pair meet no other circle, and they have two common points: the
enlarged diagram has twice as many generators. -/
theorem card_generator {P : NewPair D} (h : P.IsFree) :
    Nat.card P.diagram.Generator = 2 * Nat.card D.Generator := by
  obtain ⟨h2, φ, -, hφ, hdis⟩ := h
  have hP : range P.lower ⊆ range φ := fun x hx => hφ (Or.inr (Or.inl hx))
  have key := card_torus_vecCons (b := range P.upper) (A := range ∘ D.lower) (B := range ∘ D.upper)
    (fun i => hdis.mono hP fun x hx => Or.inl (Or.inl (mem_iUnion.2 ⟨i, hx⟩)))
    fun i => hdis.mono hP fun x hx => Or.inl (Or.inr (mem_iUnion.2 ⟨i, hx⟩))
  rw [h2] at key
  rw [← key, PointedDiagram.Generator,
    show range ∘ vecCons P.lower D.lower = vecCons (range P.lower) (range ∘ D.lower) from
      funext (Fin.cases rfl fun _ => rfl),
    show range ∘ vecCons P.upper D.upper = vecCons (range P.upper) (range ∘ D.upper) from
      funext (Fin.cases rfl fun _ => rfl)]

end Published2.FreeStabilisation.Sanity
