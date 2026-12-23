import Canon.Topology.Knot.FiniteType.ChordDiagram.Coproduct
import Mathlib.Algebra.FreeMonoid.Basic

noncomputable section

open JacobiDiagram (HalfEdge)
open scoped TensorProduct
open QuantumGroup Nat

local notation "𝕎" => TangleSkeleton.withCircles (TangleSkeleton.twist 0) 1

namespace CoproductSanity

/-- The empty diagram. -/
def emptyDiagram (X : TangleSkeleton) (Y : Type*) : JacobiDiagram X Y where
  ends := ∅
  pair e := e
  pair_pair _ := rfl
  pair_eq_self _ := by simp
  inner_mem _ _ _ h := by simp at h

variable {X : TangleSkeleton} {Y : Type*}

/-- The diagram with one edge, joining the univalent half-edges `a ≠ b`. -/
def edgeDiagram [DecidableEq Y] (a b : HalfEdge X Y) (hab : a ≠ b) (ha : a.isInner = false)
    (hb : b.isInner = false) : JacobiDiagram X Y where
  ends := {a, b}
  pair e := if e = a then b else if e = b then a else e
  pair_pair e := by
    by_cases h1 : e = a
    · subst h1; simp [hab.symm]
    · by_cases h2 : e = b
      · subst h2; simp [h1]
      · simp [h1, h2]
  pair_eq_self e := by
    by_cases h1 : e = a
    · subst h1; simp [hab.symm]
    · by_cases h2 : e = b
      · subst h2; simp [h1, hab]
      · simp [h1, h2]
  inner_mem v k k' h := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h <;> subst h <;> simp [JacobiDiagram.HalfEdge.isInner] at ha hb

theorem restrict_empty (D : JacobiDiagram X Y) (h) : D.restrict ∅ h = emptyDiagram X Y := by
  ext1
  · rfl
  · funext e; simp [JacobiDiagram.restrict, emptyDiagram]

theorem restrict_self (D : JacobiDiagram X Y) (h) : D.restrict D.ends h = D := by
  ext1
  · rfl
  · funext e; simp only [JacobiDiagram.restrict]; split_ifs with he
    · rfl
    · exact ((D.pair_eq_self e).2 he).symm

theorem map_edge [DecidableEq Y] {X' : TangleSkeleton} {Y' : Type*} [DecidableEq Y']
    (a b : HalfEdge X Y) (hab : a ≠ b) (ha : a.isInner = false) (hb : b.isInner = false)
    (f : HalfEdge X Y → HalfEdge X' Y') (g : HalfEdge X' Y' → HalfEdge X Y) (hgf hf hg)
    (hab' : f a ≠ f b) (ha' : (f a).isInner = false) (hb' : (f b).isInner = false) :
    (edgeDiagram a b hab ha hb).mapHalfEdge f g hgf hf hg =
      edgeDiagram (f a) (f b) hab' ha' hb' := by
  have ga : g (f a) = a := hgf a (by simp [edgeDiagram])
  have gb : g (f b) = b := hgf b (by simp [edgeDiagram])
  ext1
  · ext x
    simp only [JacobiDiagram.mapHalfEdge, edgeDiagram, Finset.image_insert, Finset.image_singleton,
      Finset.mem_insert, Finset.mem_singleton]
  · funext y
    simp only [JacobiDiagram.mapHalfEdge, edgeDiagram, Finset.mem_insert, Finset.mem_singleton]
    by_cases h1 : y = f a
    · subst h1; simp [ga]
    · by_cases h2 : y = f b
      · subst h2; simp [gb, h1, hab.symm]
      · have : ¬((g y = a ∨ g y = b) ∧ f (g y) = y) := by
          rintro ⟨ha | hb, h⟩
          · exact h1 (h ▸ ha ▸ rfl)
          · exact h2 (h ▸ hb ▸ rfl)
        simp [h1, h2, this]

/-- A foot at position `t` on the Wilson loop. -/
abbrev ωfoot (t : ℕ) : HalfEdge 𝕎 Empty := .foot (.inl ⟨0, Nat.one_pos⟩) t

/-- The chord diagram of degree one on the circle. -/
abbrev chordW : JacobiDiagram 𝕎 Empty := edgeDiagram (ωfoot 0) (ωfoot 1) (by simp) rfl rfl

/-- `Δ(∅) = ∅ ⊗ ∅`: the empty closed diagram (the unit) is group-like.
Catalogue: qt-def-coproduct-on-the-hopf-algebra-of-chord-jacobi-diagrams-sanity-1. -/
theorem closedCoproduct_empty : JacobiDiagram.closedCoproduct ℤ (.single (emptyDiagram 𝕎 Empty) 1)
    = .single (emptyDiagram 𝕎 Empty) 1 ⊗ₜ .single (emptyDiagram 𝕎 Empty) 1 := by
  rw [JacobiDiagram.closedCoproduct, JacobiDiagram.linearCoproduct,
    Finsupp.linearCombination_single, one_smul, JacobiDiagram.coproduct,
    Finset.sum_eq_single_of_mem (s := (emptyDiagram 𝕎 Empty).ends.powerset) ∅ (by simp)
      fun s hs hne => absurd (Finset.subset_empty.1 (Finset.mem_powerset.1 hs)) hne,
    dif_pos (by simp [JacobiDiagram.IsUnionOfComponents])]
  simp only [restrict_self, Finset.sdiff_empty]
  exact congrArg (fun x => Finsupp.single x (1 : ℤ) ⊗ₜ[ℤ]
    Finsupp.single (emptyDiagram 𝕎 Empty) (1 : ℤ)) (restrict_empty _ _)

/-- `Δ(chord) = ∅ ⊗ chord + chord ⊗ ∅`: for one chord (the two
splittings of its single component; `{foot 0}` alone is not a union of components).
Catalogue: qt-def-coproduct-on-the-hopf-algebra-of-chord-jacobi-diagrams-sanity-2. -/
theorem closedCoproduct_chord : JacobiDiagram.closedCoproduct ℤ (.single chordW 1) =
    .single (emptyDiagram 𝕎 Empty) 1 ⊗ₜ .single chordW 1 +
      .single chordW 1 ⊗ₜ .single (emptyDiagram 𝕎 Empty) 1 := by
  have hne : (∅ : Finset (HalfEdge 𝕎 Empty)) ≠ chordW.ends :=
    (Finset.ne_empty_of_mem (by simp [chordW, edgeDiagram] : ωfoot 0 ∈ chordW.ends)).symm
  have hpa : chordW.pair (ωfoot 0) = ωfoot 1 := by simp [chordW, edgeDiagram]
  have hpb : chordW.pair (ωfoot 1) = ωfoot 0 := by simp [chordW, edgeDiagram]
  rw [JacobiDiagram.closedCoproduct, JacobiDiagram.linearCoproduct,
    Finsupp.linearCombination_single, one_smul, JacobiDiagram.coproduct,
    ← Finset.sum_subset (s₁ := {∅, chordW.ends}) ?sub ?zero, Finset.sum_pair hne,
    dif_pos (by simp [JacobiDiagram.IsUnionOfComponents]),
    dif_pos (by simp [JacobiDiagram.IsUnionOfComponents, chordW, edgeDiagram])]
  · simp only [restrict_empty, restrict_self, Finset.sdiff_empty, Finset.sdiff_self]
    exact congrArg₂ (· + ·)
      (congrArg (fun x => Finsupp.single x (1 : ℤ) ⊗ₜ[ℤ] Finsupp.single chordW (1 : ℤ))
        (restrict_empty _ _))
      (congrArg (fun x => Finsupp.single x (1 : ℤ) ⊗ₜ[ℤ]
        Finsupp.single (emptyDiagram 𝕎 Empty) (1 : ℤ)) (restrict_self _ _))
  case sub =>
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp
  case zero =>
    intro x hx hx'
    rw [dif_neg]
    rintro ⟨-, hp, -⟩
    apply hx'
    rw [Finset.mem_powerset] at hx
    have hx2 : ∀ e ∈ x, e = ωfoot 0 ∨ e = ωfoot 1 := fun e he => by
      simpa [chordW, edgeDiagram] using hx he
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases ha : ωfoot 0 ∈ x
    · have hb := hpa ▸ hp _ ha
      right
      apply Finset.Subset.antisymm hx
      intro e he
      simp only [chordW, edgeDiagram, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> assumption
    · have hb : ωfoot 1 ∉ x := fun hb => ha (hpb ▸ hp _ hb)
      left
      exact Finset.subset_empty.mp fun e he => by rcases hx2 e he with rfl | rfl <;> contradiction

/-- `D_S = E` when `E` has the half-edges `S` and agrees with `D` on them. -/
theorem restrict_eq {X : TangleSkeleton} {Y : Type*} (D E : JacobiDiagram X Y) (S) (h)
    (hS : E.ends = S) (hp : ∀ e ∈ S, E.pair e = D.pair e) : D.restrict S h = E := by
  ext1
  · exact hS.symm
  · funext e; simp only [JacobiDiagram.restrict]; split_ifs with he
    · exact (hp e he).symm
    · exact ((E.pair_eq_self e).2 (hS ▸ he)).symm

/-- The chord with feet at `2` and `3` on the Wilson loop. -/
abbrev chordW' : JacobiDiagram 𝕎 Empty := edgeDiagram (ωfoot 2) (ωfoot 3) (by simp) rfl rfl

/-- Two disjoint chords `c₁ = {0, 1}`, `c₂ = {2, 3}` on the Wilson loop. -/
def twoChordsW : JacobiDiagram 𝕎 Empty where
  ends := {ωfoot 0, ωfoot 1, ωfoot 2, ωfoot 3}
  pair e := if e = ωfoot 0 then ωfoot 1 else if e = ωfoot 1 then ωfoot 0 else
    if e = ωfoot 2 then ωfoot 3 else if e = ωfoot 3 then ωfoot 2 else e
  pair_pair e := by split_ifs <;> simp_all
  pair_eq_self e := by simp only [Finset.mem_insert, Finset.mem_singleton]; split_ifs <;> simp_all
  inner_mem _ _ _ h := by simp at h

theorem twoChordsW_pair :
    twoChordsW.pair (ωfoot 0) = ωfoot 1 ∧ twoChordsW.pair (ωfoot 1) = ωfoot 0 ∧
      twoChordsW.pair (ωfoot 2) = ωfoot 3 ∧ twoChordsW.pair (ωfoot 3) = ωfoot 2 := by
  simp [twoChordsW]

/-- `Δ(c₁ ⊔ c₂) = ∅ ⊗ D + c₁ ⊗ c₂ + c₂ ⊗ c₁ + D ⊗ ∅`.
Catalogue: qt-def-coproduct-on-the-hopf-algebra-of-chord-jacobi-diagrams-sanity-3. -/
theorem closedCoproduct_twoChords : JacobiDiagram.closedCoproduct ℤ (.single twoChordsW 1) =
    .single (emptyDiagram 𝕎 Empty) 1 ⊗ₜ .single twoChordsW 1 + .single chordW 1 ⊗ₜ
      .single chordW' 1 + .single chordW' 1 ⊗ₜ .single chordW 1 +
        .single twoChordsW 1 ⊗ₜ .single (emptyDiagram 𝕎 Empty) 1 := by
  obtain ⟨p0, p1, p2, p3⟩ := twoChordsW_pair
  have hE : twoChordsW.ends = {ωfoot 0, ωfoot 1, ωfoot 2, ωfoot 3} := rfl
  have u12 : twoChordsW.IsUnionOfComponents {ωfoot 0, ωfoot 1} :=
    ⟨by rw [hE]; decide, by simp [p0, p1], by simp⟩
  have u34 : twoChordsW.IsUnionOfComponents {ωfoot 2, ωfoot 3} :=
    ⟨by rw [hE]; decide, by simp [p2, p3], by simp⟩
  have u0 : twoChordsW.IsUnionOfComponents ∅ := by simp [JacobiDiagram.IsUnionOfComponents]
  have uA : twoChordsW.IsUnionOfComponents twoChordsW.ends := by
    simp [JacobiDiagram.IsUnionOfComponents, p0, p1, p2, p3, hE]
  rw [JacobiDiagram.closedCoproduct, JacobiDiagram.linearCoproduct,
    Finsupp.linearCombination_single, one_smul, JacobiDiagram.coproduct,
    ← Finset.sum_subset (s₁ := {∅, {ωfoot 0, ωfoot 1}, {ωfoot 2, ωfoot 3}, twoChordsW.ends})
      ?sub ?zero, Finset.sum_insert (by rw [hE]; decide), Finset.sum_insert (by rw [hE]; decide),
    Finset.sum_pair (by rw [hE]; decide),
    dif_pos u0, dif_pos u12, dif_pos u34, dif_pos uA]
  · simp only [restrict_empty, restrict_self, Finset.sdiff_empty, Finset.sdiff_self]
    rw [restrict_eq twoChordsW chordW {ωfoot 0, ωfoot 1} u12 rfl
        (by simp [p0, p1, chordW, edgeDiagram]),
      restrict_eq twoChordsW chordW' {ωfoot 2, ωfoot 3} u34 rfl
        (by simp [p2, p3, chordW', edgeDiagram]),
      ]
    have k1 : ∀ h, twoChordsW.restrict (twoChordsW.ends \ {ωfoot 0, ωfoot 1}) h = chordW' :=
      fun h => restrict_eq _ _ _ h (by rw [hE]; decide)
        (by rw [hE]; simp [p2, p3, chordW', edgeDiagram])
    have k2 : ∀ h, twoChordsW.restrict (twoChordsW.ends \ {ωfoot 2, ωfoot 3}) h = chordW :=
      fun h => restrict_eq _ _ _ h (by rw [hE]; decide)
        (by rw [hE]; simp [p0, p1, chordW, edgeDiagram])
    erw [k1, k2]
    abel
  case sub =>
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [hE, Finset.insert_subset_iff]
  case zero =>
    intro x hx hx'
    rw [dif_neg]
    rintro ⟨-, hp, -⟩
    apply hx'
    rw [Finset.mem_powerset, hE] at hx
    have h01 : ωfoot 0 ∈ x ↔ ωfoot 1 ∈ x := ⟨fun h => p0 ▸ hp _ h, fun h => p1 ▸ hp _ h⟩
    have h23 : ωfoot 2 ∈ x ↔ ωfoot 3 ∈ x := ⟨fun h => p2 ▸ hp _ h, fun h => p3 ▸ hp _ h⟩
    have hx4 : ∀ e ∈ x, e = ωfoot 0 ∨ e = ωfoot 1 ∨ e = ωfoot 2 ∨ e = ωfoot 3 := fun e he => by
      simpa using hx he
    simp only [Finset.mem_insert, Finset.mem_singleton, hE]
    have key : ∀ e, e ∈ x ↔ (e = ωfoot 0 ∨ e = ωfoot 1) ∧ ωfoot 0 ∈ x ∨
        (e = ωfoot 2 ∨ e = ωfoot 3) ∧ ωfoot 2 ∈ x := fun e => by
      constructor
      · intro he
        rcases hx4 e he with rfl | rfl | rfl | rfl
        · exact .inl ⟨.inl rfl, he⟩
        · exact .inl ⟨.inr rfl, h01.2 he⟩
        · exact .inr ⟨.inl rfl, he⟩
        · exact .inr ⟨.inr rfl, h23.2 he⟩
      · rintro (⟨rfl | rfl, h⟩ | ⟨rfl | rfl, h⟩)
        · exact h
        · exact h01.1 h
        · exact h
        · exact h23.1 h
    by_cases h0 : ωfoot 0 ∈ x <;> by_cases h2 : ωfoot 2 ∈ x
    · right; right; right; ext e; rw [key e]; simp [h0, h2]; tauto
    · right; left; ext e; rw [key e]; simp [h0, h2]
    · right; right; left; ext e; rw [key e]; simp [h0, h2]
    · left; ext e; rw [key e]; simp [h0, h2]

/-- A foot at position `0` on a strand of `X_3`. -/
abbrev foot3 (a : Fin 3) : HalfEdge (TangleSkeleton.strands 3) Empty := .foot (.inr a) 0

/-- A foot at position `0` on a strand of `X_2`. -/
abbrev foot2 (a : Fin 2) : HalfEdge (TangleSkeleton.strands 2) Empty := .foot (.inr a) 0

/-- The chord between strands `0` and `2` of `X_3`. -/
abbrev chord3 : JacobiDiagram (TangleSkeleton.strands 3) Empty :=
  edgeDiagram (foot3 0) (foot3 2) (by decide) rfl rfl

/-- The chord between strands `0` and `1` of `X_2`. -/
abbrev chord2 : JacobiDiagram (TangleSkeleton.strands 2) Empty :=
  edgeDiagram (foot2 0) (foot2 1) (by decide) rfl rfl

/-- `ε₁` of the chord `{0, 2}` on three strands is the chord `{0, 1}` on two: strand `1` is
removed and strand `2` moves down.
Catalogue: qt-def-strand-deletion-operation-i-on-tangle-chord-diagrams-sanity-1. -/
theorem deleteStrand_middle :
    JacobiDiagram.deleteStrand ℤ (1 : Fin 3) (.single chord3 1) = .single chord2 1 := by
  rw [JacobiDiagram.deleteStrand, Finsupp.linearCombination_single, one_smul]
  dsimp only
  rw [dif_pos]
  · exact congrArg (fun D => Finsupp.single D (1 : ℤ))
      (map_edge _ _ _ _ _ _ _ _ _ _ (by decide) rfl rfl)
  · decide

/-- `ε₀` and `ε₂` of the chord `{0, 2}` are `0`: a chord ends on the deleted strand (first clause).
Catalogue: qt-def-strand-deletion-operation-i-on-tangle-chord-diagrams-sanity-2. -/
theorem deleteStrand_touching :
    JacobiDiagram.deleteStrand ℤ (0 : Fin 3) (.single chord3 1) = 0 ∧
      JacobiDiagram.deleteStrand ℤ (2 : Fin 3) (.single chord3 1) = 0 := by
  constructor <;>
  · rw [JacobiDiagram.deleteStrand, Finsupp.linearCombination_single, one_smul]
    dsimp only
    rw [dif_neg]
    decide

/-- `ε_i(∅) = ∅`: the empty diagram (the unit of `A(n + 1)`) goes to the empty diagram on `n`
strands, for every `n` and `i` (degenerate case).
Catalogue: qt-def-strand-deletion-operation-i-on-tangle-chord-diagrams-sanity-3. -/
theorem deleteStrand_empty (n : ℕ) (i : Fin (n + 1)) :
    JacobiDiagram.deleteStrand ℤ i
        (.single (emptyDiagram (TangleSkeleton.strands (n + 1)) Empty) 1) =
      .single (emptyDiagram (TangleSkeleton.strands n) Empty) 1 := by
  rw [JacobiDiagram.deleteStrand, Finsupp.linearCombination_single, one_smul]
  dsimp only
  rw [dif_pos (by simp [emptyDiagram])]
  congr 1

/-- The strut `s` of `B`: one edge between the legs `0` and `1`. -/
abbrev strutB : JacobiDiagram (.twist 0) Unit :=
  edgeDiagram (.leg () 0) (.leg () 1) (by simp) rfl rfl

/-- `ψ^{2·1}(∅) = ∅`: the empty diagram has one relabelling.
Catalogue: qt-con-twofold-disconnected-cabling-as-a-coproduct-on-b-sanity-1. -/
theorem cabling_empty : JacobiDiagram.twofoldDisconnectedCabling ℤ
    (.single (emptyDiagram (.twist 0) Unit) 1) = .single (emptyDiagram (.twist 0) Bool) 1 := by
  rw [JacobiDiagram.twofoldDisconnectedCabling, Finsupp.linearCombination_single, one_smul,
    Finset.sum_eq_single_of_mem (s := (emptyDiagram (.twist 0) Unit).legs.powerset) ∅ (by simp)
      fun s hs hne => absurd (Finset.subset_empty.1 (Finset.mem_powerset.1 hs)) hne]
  congr 1

/-- The number of legs labelled `y²` (`true`). -/
def yTwoLegs : (JacobiDiagram (.twist 0) Bool →₀ ℤ) →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ fun D =>
    ((D.ends.filter fun e => (match e with | .leg b _ => b | _ => false) = true).card : ℤ)

/-- `ψ^{2·1}(s)` carries `0 + 1 + 1 + 2 = 4` legs labelled `y²` in all: each of the two legs
is relabelled independently.
Catalogue: qt-con-twofold-disconnected-cabling-as-a-coproduct-on-b-sanity-2. -/
theorem cabling_strut :
    yTwoLegs (JacobiDiagram.twofoldDisconnectedCabling ℤ (.single strutB 1)) = 4 := by
  rw [JacobiDiagram.twofoldDisconnectedCabling, Finsupp.linearCombination_single,
    one_smul, map_sum]
  refine (Finset.sum_congr rfl fun S _ => ?_).trans (?_ : ∑ S ∈ strutB.legs.powerset,
    (((({.leg (decide (.leg () 0 ∈ S)) 0, .leg (decide (.leg () 1 ∈ S)) 1} :
      Finset (HalfEdge (.twist 0) Bool)).filter
        fun e => (match e with | .leg b _ => b | _ => false) = true).card : ℤ)) = 4)
  · refine (congrArg (fun D => yTwoLegs (Finsupp.single D 1))
      (map_edge _ _ _ _ _ _ _ _ _ _ ?_ rfl rfl)).trans ?_
    all_goals first
      | (simp; done)
      | (simp only [yTwoLegs, Finsupp.linearCombination_single, one_smul]; rfl)
  · decide

/-- The tripod of `B`: one trivalent vertex, its slots `k` joined to the legs `k`. -/
def tripodB : JacobiDiagram (.twist 0) Unit where
  ends := {.inner 0 0, .inner 0 1, .inner 0 2, .leg () 0, .leg () 1, .leg () 2}
  pair
    | .inner 0 k => .leg () k
    | .leg () n => if h : n < 3 then .inner 0 ⟨n, h⟩ else .leg () n
    | e => e
  pair_pair e := by
    rcases e with ⟨_ | v, k⟩ | ⟨⟨⟩, n⟩ | ⟨j, t⟩
    · simp
    · rfl
    · by_cases h : n < 3 <;> simp [h]
    · rfl
  pair_eq_self e := by
    rcases e with ⟨_ | v, k⟩ | ⟨⟨⟩, n⟩ | ⟨j, t⟩
    · fin_cases k <;> simp
    · simp
    · by_cases h : n < 3
      · simp only [h, dite_true]
        interval_cases n <;> simp
      · simp only [h, dite_false]; simp; omega
    · simp
  inner_mem v k k' h := by
    simp only [Finset.mem_insert, Finset.mem_singleton, JacobiDiagram.HalfEdge.inner.injEq,
      reduceCtorEq, or_false] at h ⊢
    rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> fin_cases k' <;> simp

/-- The number of terms (the sum of the coefficients). -/
def termCount : (JacobiDiagram (.twist 0) Bool →₀ ℤ) →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ fun _ => 1

/-- `ψ^{2·1}` of the tripod has `2³ = 8` terms: one per relabelling of its three legs (its three
trivalent slots are not relabelled).
Catalogue: qt-con-twofold-disconnected-cabling-as-a-coproduct-on-b-sanity-3. -/
theorem cabling_tripod :
    termCount (JacobiDiagram.twofoldDisconnectedCabling ℤ (.single tripodB 1)) = 8 := by
  rw [JacobiDiagram.twofoldDisconnectedCabling, Finsupp.linearCombination_single, one_smul,
    map_sum]
  simp only [termCount, Finsupp.linearCombination_single, smul_eq_mul, mul_one,
    Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, mul_one]
  have : tripodB.legs.card = 3 := by decide
  rw [this]; norm_num

section Clasper

open Set

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold 𝓜 ((⊤ : ℕ∞) : WithTop ℕ∞) M] {P : LinkPattern 𝓜 M} {γ : P.Link}

/-- The S-degree of a component is `⌊(A-deg - l) / 2⌋`, possibly negative.
Catalogue: qt-def-a-degree-and-s-degree-of-a-graph-clasper-and-of-a-graph-sche-sanity-2. -/
theorem component_sDegree_bounds {G : Clasper γ} (K : G.Component) :
    2 * K.sDegree ≤ K.aDegree - Nat.card {c // c ∈ K.constituents ∧ G.kind c = .leaf} ∧
      (K.aDegree : ℤ) - Nat.card {c // c ∈ K.constituents ∧ G.kind c = .leaf} <
        2 * K.sDegree + 2 := by
  unfold Clasper.Component.sDegree; omega

/-- Without leaves (a strict graph clasper) the S-degree is half the A-degree, Habiro's degree.
Catalogue: qt-def-a-degree-and-s-degree-of-a-graph-clasper-and-of-a-graph-sche-sanity-3. -/
theorem component_sDegree_eq_half_aDegree {G : Clasper γ} (K : G.Component)
    (h : ∀ c ∈ K.constituents, G.kind c ≠ .leaf) : K.sDegree = (K.aDegree / 2 : ℕ) := by
  have : Nat.card {c // c ∈ K.constituents ∧ G.kind c = .leaf} = 0 :=
    Nat.card_eq_zero.2 (.inl ⟨fun ⟨c, hc, hk⟩ => h c hc hk⟩)
  rw [Clasper.Component.sDegree, this]; omega

/-- The empty clasper has A-degree and S-degree `⊤`.
Catalogue: qt-def-a-degree-and-s-degree-of-a-graph-clasper-and-of-a-graph-sche-sanity-4. -/
theorem degree_of_isEmpty (G : Clasper γ) [IsEmpty G.Component] :
    G.aDegree = ⊤ ∧ G.minSDegree = ⊤ := by
  refine ⟨by simp [Clasper.aDegree], ?_⟩
  rw [Clasper.minSDegree, iInf, Set.range_eq_empty, WithTop.sInf_empty]

/-- A-degree is a minimum: at most that of each component.
Catalogue: qt-def-a-degree-and-s-degree-of-a-graph-clasper-and-of-a-graph-sche-sanity-5. -/
theorem aDegree_le (G : Clasper γ) (K : G.Component) : G.aDegree ≤ K.aDegree := iInf_le _ K

/-- A connected graph clasper has the S-degree of its one component.
Catalogue: qt-def-a-degree-and-s-degree-of-a-graph-clasper-and-of-a-graph-sche-sanity-6. -/
theorem sDegree_of_unique (G : Clasper γ) [Unique G.Component] :
    G.minSDegree = (default : G.Component).sDegree := by
  rw [Clasper.minSDegree, iInf, Set.range_unique, WithTop.sInf_eq
    (s := {((default : G.Component).sDegree : WithTop ℤ)}) (by simp) bddBelow_singleton]
  congr 1
  rw [show ((↑) ⁻¹' {((default : G.Component).sDegree : WithTop ℤ)} : Set ℤ) =
    {(default : G.Component).sDegree} from Set.ext fun y => by simp]
  exact csInf_singleton _

/-- The model of a constituent is preconnected. -/
theorem model_isPreconnected (k : Clasper.ConstituentKind) : IsPreconnected k.model := by
  cases k
  case leaf =>
    have : Clasper.ConstituentKind.leaf.model = (fun p : ℝ × ℝ => (p.1 : ℂ) *
        Complex.exp (p.2 * Complex.I)) '' (Set.Icc (1 / 2) 1 ×ˢ Set.univ) := by
      ext z
      simp only [Clasper.ConstituentKind.model, mem_ofPred_eq, mem_image, mem_prod, mem_Icc,
        mem_univ, and_true, Prod.exists]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨‖z‖, Complex.arg z, ⟨h1, h2⟩, Complex.norm_mul_exp_arg_mul_I z⟩
      · rintro ⟨r, θ, ⟨h1, h2⟩, rfl⟩
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]
        exact ⟨h1, h2⟩
    rw [this]
    exact (isPreconnected_Icc.prod isPreconnected_univ).image _ (by fun_prop)
  all_goals exact (convex_closedBall (0 : ℂ) 1).isPreconnected

/-- `1` lies in every model. -/
theorem one_mem_model (k : Clasper.ConstituentKind) : (1 : ℂ) ∈ k.model := by
  cases k <;> norm_num [Clasper.ConstituentKind.model]

/-- In a clasper with one component, every constituent lies in it. -/
theorem mem_constituents_default (G : Clasper γ) [Unique G.Component] (c : G.Constituent) :
    c ∈ (default : G.Component).constituents := by
  let z : (G.kind c).model := ⟨1, one_mem_model _⟩
  have hsub : range (G.piece c) ⊆ G.surface := by
    rintro _ ⟨w, rfl⟩; exact .inl (mem_iUnion.2 ⟨c, w, rfl⟩)
  have hy : G.piece c z ∈ G.surface := hsub ⟨z, rfl⟩
  have := Subtype.preconnectedSpace (model_isPreconnected (G.kind c))
  have hK := Subsingleton.elim (⟨_, _, hy, rfl⟩ : G.Component) default
  show range (G.piece c) ⊆ (default : G.Component).carrier
  rw [← hK]
  exact (isPreconnected_range (G.piece c).continuous).subset_connectedComponentIn ⟨z, rfl⟩ hsub

/-- With one component, the A-degree is the number of disk-leaves and nodes, and the S-degree is
half of it less the number of leaves.
Catalogue: qt-def-a-degree-and-s-degree-of-a-graph-clasper-and-of-a-graph-sche-sanity-9. -/
theorem minDegree_eq_of_unique (G : Clasper γ) [Unique G.Component] :
    G.aDegree = (Nat.card {c // G.kind c = .diskLeaf} + Nat.card {c // G.kind c = .node} : ℕ) ∧
    G.minSDegree = ((((Nat.card {c // G.kind c = .diskLeaf} + Nat.card {c // G.kind c = .node} : ℕ)
      : ℤ) - Nat.card {c // G.kind c = .leaf}) / 2 : ℤ) := by
  have hc : ∀ p : G.Constituent → Prop,
      Nat.card {c // c ∈ (default : G.Component).constituents ∧ p c} = Nat.card {c // p c} :=
    fun p => Nat.card_congr (Equiv.subtypeEquivRight fun c =>
      and_iff_right (mem_constituents_default G c))
  refine ⟨by rw [Clasper.aDegree, iInf_unique, Clasper.Component.aDegree, hc, hc], ?_⟩
  rw [sDegree_of_unique, Clasper.Component.sDegree, Clasper.Component.aDegree, hc, hc, hc]

variable [FiniteDimensional ℝ E]
  [SecondCountableTopology M] [Fact (Module.finrank ℝ E = 3)] {o : ManifoldOrientation 𝓜 M}

/-- The empty scheme has A-degree `0` (an empty sum; `Clasper.Scheme.aDegree` of `AFiltration`).
Catalogue: qt-def-a-degree-and-s-degree-of-a-graph-clasper-and-of-a-graph-sche-sanity-7. -/
theorem scheme_degree_zero (S : Clasper.Scheme o γ 0) : S.aDegree = 0 := by
  simp [Clasper.Scheme.aDegree]

/-- A one-element scheme has the A-degree of its element.
Catalogue: qt-def-a-degree-and-s-degree-of-a-graph-clasper-and-of-a-graph-sche-sanity-8. -/
theorem scheme_degree_one (S : Clasper.Scheme o γ 1) : S.aDegree = (S.clasper 0).aDegree := by
  simp [Clasper.Scheme.aDegree]

end Clasper

/-- `{0 ½ ½; 0 ½ ½} = -1/2`, the instance of `{a b c; 0 c b} = (-1)^{a+b+c}/√((2b+1)(2c+1))`.
Catalogue: qt-con-ponzano-regge-model-sanity-1. -/
theorem classicalSixJ_half : classicalSixJSymbol 0 1 1 0 1 1 = -1 / 2 := by
  have hΔ : classicalTriangleCoefficient 0 1 1 = Real.sqrt (1 / 2) := by
    norm_num [classicalTriangleCoefficient, Nat.factorial_two]
  have hΔ' : classicalTriangleCoefficient 1 0 1 = Real.sqrt (1 / 2) := by
    norm_num [classicalTriangleCoefficient, Nat.factorial_two]
  have hs : Real.sqrt (1 / 2) * Real.sqrt (1 / 2) = 1 / 2 := Real.mul_self_sqrt (by norm_num)
  have hR : racahSum (fun z => (z ! : ℂ)) 0 1 1 0 1 1 = -2 := by
    norm_num [racahSum, racahFaceSum, racahQuadSum, Fin.prod_univ_four, Fin.prod_univ_three,
      Matrix.cons_val_two, Matrix.cons_val_three, Nat.factorial_two]
  rw [classicalSixJSymbol, hΔ, hΔ', hR, hs, mul_assoc, hs]
  push_cast; norm_num

/-- `{0 0 0; 0 0 0} = 1`: trivial spins on every edge.
Catalogue: qt-con-ponzano-regge-model-sanity-2. -/
theorem classicalSixJ_zero : classicalSixJSymbol 0 0 0 0 0 0 = 1 := by
  norm_num [classicalSixJSymbol, classicalTriangleCoefficient, racahSum, racahFaceSum,
    racahQuadSum, Fin.prod_univ_four, Fin.prod_univ_three, Matrix.cons_val_two,
    Matrix.cons_val_three]

section TwoTetrahedra

open TuraevViro

/-- Two tetrahedra glued along all four faces by the identity (the two-tetrahedron `S³`). -/
def twoTetSphere : TetrahedralGluing Bool :=
  TetrahedralGluing.mk (fun f => (!f.1, f.2)) (fun _ => 1) (by simp) (by simp) (by simp)
    (by simp)

/-- In `twoTetSphere` a local edge is glued to the same edge of the other tetrahedron. -/
theorem twoTet_mk (t : Bool) (e : TetrahedronEdge) :
    Quot.mk twoTetSphere.EdgeGlued (t, e) = Quot.mk _ (false, e) := by
  cases t
  · rfl
  · obtain ⟨a, ha⟩ : ∃ a : Fin 4, a ∉ (e : Sym2 (Fin 4)) := by revert e; decide
    exact Quot.sound ⟨a, ha, rfl, by simp [twoTetSphere]⟩

/-- The edges of `twoTetSphere` are the six edges of one tetrahedron. -/
def twoTetEdge : twoTetSphere.Edge ≃ TetrahedronEdge where
  toFun := Quot.lift Prod.snd (by
    rintro ⟨t, e⟩ ⟨t', e'⟩ ⟨a, -, -, h⟩
    exact Subtype.ext (by simpa [twoTetSphere] using h.symm))
  invFun e := Quot.mk _ (false, e)
  left_inv := by
    intro x; induction x using Quot.ind with
    | mk x => exact (twoTet_mk x.1 x.2).symm
  right_inv _ := rfl

/-- The faces of `twoTetSphere` are the four faces of one tetrahedron. -/
def twoTetFace : twoTetSphere.Face ≃ Fin 4 where
  toFun := Quot.lift Prod.snd (by rintro x y rfl; rfl)
  invFun a := Quot.mk _ (false, a)
  left_inv := by
    intro x; induction x using Quot.ind with
    | mk x =>
      obtain ⟨t, a⟩ := x
      cases t
      · rfl
      · exact Quot.sound rfl
  right_inv _ := rfl

/-- The local face of a representative of a face of `twoTetSphere`. -/
theorem twoTetFace_out (f : twoTetSphere.Face) : f.out.2 = twoTetFace f := by
  conv_rhs => rw [← Quot.out_eq f]
  rfl

/-- Admissibility of halved colours as a decidable condition on the colours. -/
theorem admTriple_iff (a b c : ℕ) :
    IsAdmissibleSpinTriple ((a : ℚ) / 2) ((b : ℚ) / 2) ((c : ℚ) / 2) ↔
      c ≤ a + b ∧ b ≤ a + c ∧ a ≤ b + c ∧ (a + b + c) % 2 = 0 := by
  unfold IsAdmissibleSpinTriple
  constructor
  · rintro ⟨-, h1, h2, h3, n, hn⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · have : (c : ℚ) ≤ a + b := by linarith
      exact_mod_cast this
    · have : (b : ℚ) ≤ a + c := by linarith
      exact_mod_cast this
    · have : (a : ℚ) ≤ b + c := by linarith
      exact_mod_cast this
    · have : ((a + b + c : ℕ) : ℚ) = ((2 * n : ℕ) : ℚ) := by push_cast; linarith
      have := Nat.cast_injective this
      omega
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨a, b, c, by ring, by ring, by ring⟩, ?_, ?_, ?_, (a + b + c) / 2, ?_⟩
    · have : (c : ℚ) ≤ a + b := by exact_mod_cast h1
      linarith
    · have : (b : ℚ) ≤ a + c := by exact_mod_cast h2
      linarith
    · have : (a : ℚ) ≤ b + c := by exact_mod_cast h3
      linarith
    · have : a + b + c = 2 * ((a + b + c) / 2) := by omega
      have h : ((a + b + c : ℕ) : ℚ) = ((2 * ((a + b + c) / 2) : ℕ) : ℚ) := congrArg _ this
      push_cast at h; linarith

/-- The six edges of a tetrahedron, in the order `01, 02, 12, 23, 13, 03` of the `6j`-symbol. -/
def edge6 : Fin 6 → TetrahedronEdge :=
  ![tetrahedronEdge 0 1, tetrahedronEdge 0 2, tetrahedronEdge 1 2, tetrahedronEdge 2 3,
    tetrahedronEdge 1 3, tetrahedronEdge 0 3]

/-- `edge6` lists each edge once. -/
theorem edge6_bijective : Function.Bijective edge6 := by decide

/-- A product over the six edges of a tetrahedron. -/
theorem prod_tetrahedronEdge {M : Type*} [CommMonoid M] (f : TetrahedronEdge → M) :
    ∏ e, f e = f (tetrahedronEdge 0 1) * f (tetrahedronEdge 0 2) * f (tetrahedronEdge 1 2) *
      f (tetrahedronEdge 2 3) * f (tetrahedronEdge 1 3) * f (tetrahedronEdge 0 3) := by
  rw [← Fintype.prod_equiv (Equiv.ofBijective _ edge6_bijective) (fun i => f (edge6 i)) f
    (fun _ => rfl), Fin.prod_univ_six]
  rfl

/-- The colours of the six edges. -/
def bitsEquiv : (TetrahedronEdge → Fin 2) ≃ Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2 :=
  ((Equiv.ofBijective _ edge6_bijective).arrowCongr (Equiv.refl _)).symm.trans
    { toFun := fun b => (b 0, b 1, b 2, b 3, b 4, b 5)
      invFun := fun x => ![x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2]
      left_inv := fun b => funext fun i => by fin_cases i <;> rfl
      right_inv := fun _ => rfl }

/-- `bitsEquiv` reads off the six colours. -/
theorem bitsEquiv_apply (d : TetrahedronEdge → Fin 2) :
    bitsEquiv d = (d (tetrahedronEdge 0 1), d (tetrahedronEdge 0 2), d (tetrahedronEdge 1 2),
      d (tetrahedronEdge 2 3), d (tetrahedronEdge 1 3), d (tetrahedronEdge 0 3)) := rfl

/-- The twoTetSummand of the two-tetrahedron sum at colours `(c₀₁, c₀₂, c₁₂, c₂₃, c₁₃, c₀₃)`. -/
def twoTetSummand (a b c d e f : ℕ) : ℂ :=
  if (c ≤ a + b ∧ b ≤ a + c ∧ a ≤ b + c ∧ (a + b + c) % 2 = 0) ∧
      (f ≤ a + e ∧ e ≤ a + f ∧ a ≤ e + f ∧ (a + e + f) % 2 = 0) ∧
      (f ≤ d + b ∧ b ≤ d + f ∧ d ≤ b + f ∧ (d + b + f) % 2 = 0) ∧
      (c ≤ d + e ∧ e ≤ d + c ∧ d ≤ e + c ∧ (d + e + c) % 2 = 0) then
    (-1) ^ (a + b + c + d + e + f) * ((a + 1) * (b + 1) * (c + 1) * (d + 1) * (e + 1) * (f + 1)) *
      ((-1) ^ ((c + d + e) / 2) * (-1) ^ ((b + d + f) / 2) * (-1) ^ ((a + e + f) / 2) *
        (-1) ^ ((a + c + b) / 2)) * classicalSixJSymbol a b c d e f ^ 2
  else 0

/-- The square of a classical triangle coefficient. -/
def triangleSq (i j k : ℕ) : ℝ :=
  ((((i + j - k) / 2)! * ((i + k - j) / 2)! * ((j + k - i) / 2)! : ℕ) : ℝ) /
    (((i + j + k) / 2 + 1)! : ℝ)

/-- The square of the classical `6j`-symbol has no square roots. -/
theorem classicalSixJ_sq (i j k l m n : ℕ) : classicalSixJSymbol i j k l m n ^ 2 =
    ((triangleSq i j k * triangleSq i m n * triangleSq j l n * triangleSq k l m : ℝ) : ℂ) *
      racahSum (fun z => (z ! : ℂ)) i j k l m n ^ 2 := by
  have h : ∀ a b c, classicalTriangleCoefficient a b c ^ 2 = triangleSq a b c := fun a b c =>
    Real.sq_sqrt (by positivity)
  rw [classicalSixJSymbol, mul_pow, ← Complex.ofReal_pow, mul_pow, mul_pow, mul_pow, h, h, h, h]

/-- `{6j}² = 1/2` when the colour `1` sits on the three edges at a vertex. -/
theorem sixJ_sq_star :
    classicalSixJSymbol 1 1 0 0 0 1 ^ 2 = 1 / 2 ∧ classicalSixJSymbol 1 0 1 0 1 0 ^ 2 = 1 / 2 ∧
      classicalSixJSymbol 0 1 1 1 0 0 ^ 2 = 1 / 2 ∧
        classicalSixJSymbol 0 0 0 1 1 1 ^ 2 = 1 / 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [classicalSixJ_sq]
    norm_num [triangleSq, racahSum, racahFaceSum, racahQuadSum, Fin.prod_univ_four,
      Fin.prod_univ_three, Matrix.cons_val_two, Matrix.cons_val_three, Nat.factorial]

/-- `{6j}² = 1/4` when the colour `1` sits on a 4-cycle of edges. -/
theorem sixJ_sq_cycle :
    classicalSixJSymbol 0 1 1 0 1 1 ^ 2 = 1 / 4 ∧ classicalSixJSymbol 1 0 1 1 0 1 ^ 2 = 1 / 4 ∧
      classicalSixJSymbol 1 1 0 1 1 0 ^ 2 = 1 / 4 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [classicalSixJ_sq]
    norm_num [triangleSq, racahSum, racahFaceSum, racahQuadSum, Fin.prod_univ_four,
      Fin.prod_univ_three, Matrix.cons_val_two, Matrix.cons_val_three, Nat.factorial]

/-- `{6j}² = 1` for the trivial colouring. -/
theorem sixJ_sq_zero : classicalSixJSymbol 0 0 0 0 0 0 ^ 2 = 1 := by
  rw [classicalSixJ_sq]
  norm_num [triangleSq, racahSum, racahFaceSum, racahQuadSum, Fin.prod_univ_four,
    Fin.prod_univ_three, Matrix.cons_val_two, Matrix.cons_val_three, Nat.factorial]

end TwoTetrahedra

end CoproductSanity
