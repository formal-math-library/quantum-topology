import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationSum
import Canon.Other.Proofs.Skein.RibbonDrawing

/-!
# Choices on a drawn component are constant

In a drawing of a diagram, a choice of one of two values at every end of a colour, carried along
crossings and extrema, cuts the points of that colour into two closed sets that do not meet. So
when these points are connected, as those of one component are, the choice is constant.

## Main results

* `Canon.Skein.IsDrawing.exists_eq_constChain`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein

open SlicedTangle
open scoped Classical

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The points of the ribbons of a picture whose colour is in `K`. -/
def colourSet (P : SpacePicture κ Coupon) (K : Set κ) : Set E3 :=
  (fun d => d.framed.proj) '' {d ∈ P.ribbons | d.colour ∈ K}

/-- In a picture of arcs the points of a set of colours are closed. -/
lemma isClosed_colourSet {P : SpacePicture κ Coupon} (h : P.IsOfArcs) (K : Set κ) :
    IsClosed (colourSet P K) := by
  obtain ⟨n, b, x, hb, -, hP⟩ := h
  have e : colourSet P K = ⋃ i ∈ {i | x i ∈ K}, (fun t => (b i t).proj) '' Icc 0 1 := by
    ext z
    simp only [colourSet, mem_image, mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨d, ⟨hd, hK⟩, rfl⟩
      rw [hP] at hd
      obtain ⟨i, t, ht, r, -, rfl⟩ := mem_iUnion.1 hd
      exact ⟨i, hK, t, ht, rfl⟩
    · rintro ⟨i, hK, t, ht, rfl⟩
      refine ⟨(b i t, ⟨(b i t).proj, (1 : ℝ) • ((mfderivWithin 𝓘(ℝ) (𝓡 3) (fun u => (b i u).proj)
        (Icc 0 1) t) (1 : ℝ) : E3)⟩, x i), ⟨?_, hK⟩, rfl⟩
      rw [hP]
      exact mem_iUnion.2 ⟨i, t, ht, 1, one_pos, rfl⟩
  rw [e]
  exact (Set.toFinite _).isClosed_biUnion fun i _ => (isCompact_Icc.image_of_continuousOn
    (FiberBundle.continuous_proj _ _ |>.comp_continuousOn (hb i).continuousOn)).isClosed

variable (δ : κ)

/-- The points `β` of a line lie in the parts that the choices `S` at the ends `s` name. -/
def IsMarked (A : Bool → Set E3) (s : List (TangleEnd κ)) (S : List Bool) (β : List E3) : Prop :=
  S.length = s.length ∧ List.Forall₂
    (fun (p : TangleEnd κ × Bool) z => ∀ q, z ∈ A q ↔ p.1.1 = δ ∧ p.2 = q) (s.zip S) β

/-- The list `β` lists the points of `Q` at the height `y` from left to right. -/
def IsLineOf (Q : Set E3) (y : ℝ) (β : List E3) : Prop :=
  β.Pairwise (fun z z' => z 0 < z' 0) ∧ ∀ z, z ∈ β ↔ z ∈ Q ∧ z 1 = y

/-- A part `Q` of a picture between two heights, the points of `Z` in it cut into two closed sets
as the choices `S` below and `T` above say. -/
structure IsSplit (Z Q : Set E3) (a b : ℝ) (s t : List (TangleEnd κ)) (S T : List Bool)
    (A : Bool → Set E3) (β τ : List E3) : Prop where
  slab : ∀ z ∈ Q, z 1 ∈ Icc a b
  closed : ∀ q, IsClosed (A q)
  disjoint : Disjoint (A true) (A false)
  union : A true ∪ A false = Z ∩ Q
  bottom : IsLineOf Q a β
  marked_bottom : IsMarked δ A s S β
  top : IsLineOf Q b τ
  marked_top : IsMarked δ A t T τ

variable {δ}

lemma IsSplit.subset {Z Q : Set E3} {a b : ℝ} {s t : List (TangleEnd κ)} {S T : List Bool}
    {A : Bool → Set E3} {β τ : List E3} (h : IsSplit δ Z Q a b s t S T A β τ) (q : Bool) :
    A q ⊆ Z ∩ Q := by
  rw [← h.union]
  cases q
  exacts [subset_union_right, subset_union_left]

lemma IsLineOf.eq {Q Q' : Set E3} {y : ℝ} {β β' : List E3} (h : IsLineOf Q y β)
    (h' : IsLineOf Q' y β') (e : ∀ z : E3, z 1 = y → (z ∈ Q ↔ z ∈ Q')) : β = β' := by
  have nd : ∀ {l : List E3}, l.Pairwise (fun z z' => z 0 < z' 0) → l.Nodup := fun hl =>
    hl.imp fun hlt heq => absurd (congrArg (fun z : E3 => z 0) heq) (ne_of_lt hlt)
  have hperm : β.Perm β' := (List.perm_ext_iff_of_nodup (nd h.1) (nd h'.1)).2 fun z => by
    rw [h.2, h'.2]
    exact ⟨fun hz => ⟨(e z hz.2).1 hz.1, hz.2⟩, fun hz => ⟨(e z hz.2).2 hz.1, hz.2⟩⟩
  exact hperm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ => absurd h₂ (not_lt.2 h₁.le)) h.1 h'.1

lemma IsMarked.congr {A A' : Bool → Set E3} {s : List (TangleEnd κ)} {S : List Bool}
    {β : List E3} (h : IsMarked δ A s S β) (e : ∀ z ∈ β, ∀ q, z ∈ A' q ↔ z ∈ A q) :
    IsMarked δ A' s S β := by
  refine ⟨h.1, List.forall₂_iff_get.2 ⟨(List.forall₂_iff_get.1 h.2).1, fun i h₁ h₂ q => ?_⟩⟩
  rw [e _ (List.get_mem _ _) q]
  exact (List.forall₂_iff_get.1 h.2).2 i h₁ h₂ q

lemma IsMarked.append {A : Bool → Set E3} {s s' : List (TangleEnd κ)} {S S' : List Bool}
    {β β' : List E3} (h : IsMarked δ A s S β) (h' : IsMarked δ A s' S' β') :
    IsMarked δ A (s ++ s') (S ++ S') (β ++ β') :=
  ⟨by simp [h.1, h'.1], by rw [List.zip_append h.1.symm]; exact List.rel_append h.2 h'.2⟩

/-- A point of a marked line in both parts gets the same choice from both. -/
lemma IsMarked.bit_eq {A A' : Bool → Set E3} {s : List (TangleEnd κ)} {S : List Bool}
    {β : List E3} (h : IsMarked δ A s S β) (h' : IsMarked δ A' s S β) {z : E3} (hz : z ∈ β)
    {q q' : Bool} (hq : z ∈ A q) (hq' : z ∈ A' q') : q = q' := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
  obtain ⟨hl, hf⟩ := List.forall₂_iff_get.1 h.2
  obtain ⟨-, hf'⟩ := List.forall₂_iff_get.1 h'.2
  exact ((hf i (hl ▸ hi) hi q).1 hq).2.symm.trans ((hf' i (hl ▸ hi) hi q').1 hq').2

section Combine

variable {Z Q₁ Q₂ : Set E3} {s₁ t₁ s₂ t₂ : List (TangleEnd κ)} {S₁ T₁ S₂ T₂ : List Bool}
  {A₁ A₂ : Bool → Set E3} {β₁ τ₁ β₂ τ₂ : List E3}

/-- Two parts side by side. -/
lemma IsSplit.beside {a b : ℝ} (h₁ : IsSplit δ Z Q₁ a b s₁ t₁ S₁ T₁ A₁ β₁ τ₁)
    (h₂ : IsSplit δ Z Q₂ a b s₂ t₂ S₂ T₂ A₂ β₂ τ₂)
    (hlt : ∀ z ∈ Q₁, ∀ z' ∈ Q₂, z 1 = z' 1 → z 0 < z' 0) :
    IsSplit δ Z (Q₁ ∪ Q₂) a b (s₁ ++ s₂) (t₁ ++ t₂) (S₁ ++ S₂) (T₁ ++ T₂)
      (fun q => A₁ q ∪ A₂ q) (β₁ ++ β₂) (τ₁ ++ τ₂) := by
  have hne : ∀ z ∈ Q₁, z ∉ Q₂ := fun z hz hz' => lt_irrefl _ (hlt z hz z hz' rfl)
  have hline : ∀ {y : ℝ} {l₁ l₂ : List E3}, IsLineOf Q₁ y l₁ → IsLineOf Q₂ y l₂ →
      IsLineOf (Q₁ ∪ Q₂) y (l₁ ++ l₂) := fun {y l₁ l₂} g₁ g₂ => by
    refine ⟨List.pairwise_append.2 ⟨g₁.1, g₂.1, fun z hz z' hz' => ?_⟩, fun z => ?_⟩
    · obtain ⟨hzQ, hzy⟩ := (g₁.2 z).1 hz
      obtain ⟨hzQ', hzy'⟩ := (g₂.2 z').1 hz'
      exact hlt z hzQ z' hzQ' (hzy.trans hzy'.symm)
    · rw [List.mem_append, g₁.2, g₂.2, mem_union]
      tauto
  have hmark : ∀ {y : ℝ} {u₁ u₂ : List (TangleEnd κ)} {U₁ U₂ : List Bool} {l₁ l₂ : List E3},
      IsLineOf Q₁ y l₁ → IsLineOf Q₂ y l₂ → IsMarked δ A₁ u₁ U₁ l₁ → IsMarked δ A₂ u₂ U₂ l₂ →
      IsMarked δ (fun q => A₁ q ∪ A₂ q) (u₁ ++ u₂) (U₁ ++ U₂) (l₁ ++ l₂) :=
    fun g₁ g₂ m₁ m₂ => (m₁.congr fun z hz q => or_iff_left fun hz' =>
        hne z ((g₁.2 z).1 hz).1 (h₂.subset q hz').2).append
      (m₂.congr fun z hz q => or_iff_right fun hz' =>
        hne z (h₁.subset q hz').2 ((g₂.2 z).1 hz).1)
  refine ⟨?_, fun q => (h₁.closed q).union (h₂.closed q), ?_, ?_, hline h₁.bottom h₂.bottom,
    hmark h₁.bottom h₂.bottom h₁.marked_bottom h₂.marked_bottom, hline h₁.top h₂.top,
    hmark h₁.top h₂.top h₁.marked_top h₂.marked_top⟩
  · rintro z (hz | hz)
    exacts [h₁.slab z hz, h₂.slab z hz]
  · rw [Set.disjoint_left]
    rintro z (hz | hz) (hz' | hz')
    exacts [Set.disjoint_left.1 h₁.disjoint hz hz', hne z (h₁.subset _ hz).2 (h₂.subset _ hz').2,
      hne z (h₁.subset _ hz').2 (h₂.subset _ hz).2, Set.disjoint_left.1 h₂.disjoint hz hz']
  · rw [inter_union_distrib_left, ← h₁.union, ← h₂.union, union_union_union_comm]

/-- A part above another. -/
lemma IsSplit.stack {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (h₁ : IsSplit δ Z Q₁ a c s₁ t₁ S₁ T₁ A₁ β₁ τ₁)
    (h₂ : IsSplit δ Z Q₂ c b t₁ t₂ T₁ T₂ A₂ β₂ τ₂)
    (hlevel : ∀ z : E3, z 1 = c → (z ∈ Q₁ ↔ z ∈ Q₂)) :
    IsSplit δ Z (Q₁ ∪ Q₂) a b s₁ t₂ S₁ T₂ (fun q => A₁ q ∪ A₂ q) β₁ τ₂ := by
  have hτ : τ₁ = β₂ := h₁.top.eq h₂.bottom hlevel
  have meet : ∀ {z q q'}, z ∈ A₁ q → z ∈ A₂ q' → q = q' := fun {z q q'} hz hz' => by
    have e : z 1 = c := le_antisymm (h₁.slab z (h₁.subset q hz).2).2
      (h₂.slab z (h₂.subset q' hz').2).1
    exact h₁.marked_top.bit_eq (hτ ▸ h₂.marked_bottom)
      ((h₁.top.2 z).2 ⟨(h₁.subset q hz).2, e⟩) hz hz'
  refine ⟨?_, fun q => (h₁.closed q).union (h₂.closed q), ?_, ?_, ⟨h₁.bottom.1, fun z => ?_⟩,
    h₁.marked_bottom.congr fun z hz q => or_iff_left fun hz' => ?_, ⟨h₂.top.1, fun z => ?_⟩,
    h₂.marked_top.congr fun z hz q => or_iff_right fun hz' => ?_⟩
  · rintro z (hz | hz)
    exacts [⟨(h₁.slab z hz).1, (h₁.slab z hz).2.trans hcb.le⟩,
      ⟨hac.le.trans (h₂.slab z hz).1, (h₂.slab z hz).2⟩]
  · rw [Set.disjoint_left]
    rintro z (hz | hz) (hz' | hz')
    exacts [Set.disjoint_left.1 h₁.disjoint hz hz', Bool.noConfusion (meet hz hz'),
      Bool.noConfusion (meet hz' hz), Set.disjoint_left.1 h₂.disjoint hz hz']
  · rw [inter_union_distrib_left, ← h₁.union, ← h₂.union, union_union_union_comm]
  · rw [h₁.bottom.2]
    refine ⟨fun hz => ⟨.inl hz.1, hz.2⟩, fun hz => ⟨hz.1.resolve_right fun hz' => ?_, hz.2⟩⟩
    linarith [(h₂.slab z hz').1, hz.2]
  · linarith [(h₂.slab z (h₂.subset q hz').2).1, ((h₁.bottom.2 z).1 hz).2]
  · rw [h₂.top.2]
    refine ⟨fun hz => ⟨.inr hz.1, hz.2⟩, fun hz => ⟨hz.1.resolve_left fun hz' => ?_, hz.2⟩⟩
    linarith [(h₁.slab z hz').2, hz.2]
  · linarith [(h₁.slab z (h₁.subset q hz').2).2, ((h₂.top.2 z).1 hz).2]

end Combine

/-- In `P` the colour `δ` covers points of `Z` only, and the other colours points of `W` only. -/
structure Separates (P : SpacePicture κ Coupon) (δ : κ) (Z W : Set E3) : Prop where
  isClosed_left : IsClosed Z
  isClosed_right : IsClosed W
  disjoint : Disjoint Z W
  left : ∀ d ∈ P.ribbons, d.colour = δ → d.framed.proj ∈ Z
  right : ∀ d ∈ P.ribbons, d.colour ≠ δ → d.framed.proj ∈ W

variable {P : SpacePicture κ Coupon} {Z W : Set E3}

lemma Separates.restrict (h : Separates P δ Z W) (U : Set E3) :
    Separates (P.restrict U) δ Z W :=
  ⟨h.isClosed_left, h.isClosed_right, h.disjoint, fun d hd => h.left d hd.1,
    fun d hd => h.right d hd.1⟩

section Strands

variable {n : ℕ} {e : Fin n → TangleEnd κ} {lo hi : Fin n → ℝ}
  {γ : Fin n → ℝ → E3} (hγ : IsStrands P e lo hi γ) (hlt : ∀ i, lo i < hi i)
  (hsep : Separates P δ Z W)

include hγ hlt hsep in
/-- A strand covers points of the side of its colour. -/
lemma strand_mem (i : Fin n) : ∀ y ∈ Icc (lo i) (hi i),
    ((e i).1 = δ → γ i y ∈ Z) ∧ ((e i).1 ≠ δ → γ i y ∈ W) := by
  have hopen : ∀ y ∈ Ioo (lo i) (hi i),
      ((e i).1 = δ → γ i y ∈ Z) ∧ ((e i).1 ≠ δ → γ i y ∈ W) := fun y hy => by
    have hmem : γ i y ∈ P.ribbonSet := by
      rw [hγ.2.2.1]
      exact mem_iUnion.2 ⟨i, y, Ioo_subset_Icc_self hy, rfl⟩
    obtain ⟨d, hd, hp⟩ := hmem
    obtain ⟨hc, -⟩ := (hγ.2.2.2 d hd).2 i y hy hp
    rw [← hp, ← hc]
    exact ⟨fun h => hsep.left d hd h, fun h => hsep.right d hd h⟩
  have hcl : γ i '' Icc (lo i) (hi i) ⊆ closure (γ i '' Ioo (lo i) (hi i)) := by
    rw [← closure_Ioo (hlt i).ne]
    exact ContinuousOn.image_closure (by rw [closure_Ioo (hlt i).ne]; exact hγ.1 i)
  intro y hy
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · exact closure_minimal (image_subset_iff.2 fun y hy => (hopen y hy).1 hc) hsep.isClosed_left
      (hcl (mem_image_of_mem _ hy))
  · exact closure_minimal (image_subset_iff.2 fun y hy => (hopen y hy).2 hc) hsep.isClosed_right
      (hcl (mem_image_of_mem _ hy))

include hγ hlt hsep in
/-- Strands with choices that agree where strands meet cut the points of `Z` into two parts. -/
lemma exists_parts (bit : Fin n → Bool)
    (hmeet : ∀ i j, (e i).1 = δ → (e j).1 = δ → ∀ y ∈ Icc (lo i) (hi i),
      y ∈ Icc (lo j) (hi j) → γ i y = γ j y → bit i = bit j) :
    ∃ A : Bool → Set E3, (∀ q, IsClosed (A q)) ∧ Disjoint (A true) (A false) ∧
      A true ∪ A false = Z ∩ P.ribbonSet ∧
      ∀ i, ∀ y ∈ Icc (lo i) (hi i), ∀ q, γ i y ∈ A q ↔ (e i).1 = δ ∧ bit i = q := by
  have same : ∀ {i j y y'}, y ∈ Icc (lo i) (hi i) → y' ∈ Icc (lo j) (hi j) →
      γ i y = γ j y' → y = y' := fun {i j y y'} hy hy' h => by
    rw [← hγ.2.1 i y hy, ← hγ.2.1 j y' hy', h]
  let A : Bool → Set E3 := fun q =>
    ⋃ i ∈ {i | (e i).1 = δ ∧ bit i = q}, γ i '' Icc (lo i) (hi i)
  have hmem : ∀ i, ∀ y ∈ Icc (lo i) (hi i), ∀ q, γ i y ∈ A q ↔ (e i).1 = δ ∧ bit i = q := by
    refine fun i y hy q => ⟨fun h => ?_, fun h => mem_biUnion h ⟨y, hy, rfl⟩⟩
    obtain ⟨j, ⟨hj, hjq⟩, y', hy', e'⟩ := mem_iUnion₂.1 h
    obtain rfl := same hy hy' e'.symm
    have hi' : (e i).1 = δ := by
      by_contra hne
      refine Set.disjoint_left.1 hsep.disjoint ((strand_mem hγ hlt hsep j y hy').1 hj) ?_
      rw [e']
      exact (strand_mem hγ hlt hsep i y hy).2 hne
    exact ⟨hi', (hmeet i j hi' hj y hy hy' e'.symm).trans hjq⟩
  refine ⟨A, fun q => (Set.toFinite _).isClosed_biUnion fun i _ =>
    (isCompact_Icc.image_of_continuousOn (hγ.1 i)).isClosed, ?_, ?_, hmem⟩
  · rw [Set.disjoint_left]
    intro z hz hz'
    obtain ⟨i, ⟨-, hi'⟩, y, hy, rfl⟩ := mem_iUnion₂.1 hz
    exact Bool.noConfusion (hi'.symm.trans ((hmem i y hy false).1 hz').2)
  · rw [hγ.2.2.1]
    refine Set.ext fun z => ⟨?_, fun ⟨hzZ, hz⟩ => ?_⟩
    · rintro (hz | hz) <;> obtain ⟨i, ⟨hi', -⟩, y, hy, rfl⟩ := mem_iUnion₂.1 hz <;>
        exact ⟨(strand_mem hγ hlt hsep i y hy).1 hi', mem_iUnion.2 ⟨i, y, hy, rfl⟩⟩
    · obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 hz
      have hi' : (e i).1 = δ := by
        by_contra hne
        exact Set.disjoint_left.1 hsep.disjoint hzZ ((strand_mem hγ hlt hsep i y hy).2 hne)
      cases hb : bit i
      · exact .inr ((hmem i y hy false).2 ⟨hi', hb⟩)
      · exact .inl ((hmem i y hy true).2 ⟨hi', hb⟩)

end Strands

/-- A list of the strands at a height, from left to right, is the line at that height. -/
lemma isLineOf_ofFn {n m : ℕ} {e : Fin n → TangleEnd κ} {lo hi : Fin n → ℝ}
    {γ : Fin n → ℝ → E3} (hγ : IsStrands P e lo hi γ) (σ : Fin m → Fin n) (y : ℝ)
    (hy : ∀ k, y ∈ Icc (lo (σ k)) (hi (σ k)))
    (hall : ∀ i, y ∈ Icc (lo i) (hi i) → ∃ k, γ (σ k) y = γ i y)
    (hord : ∀ k k', k < k' → γ (σ k) y 0 < γ (σ k') y 0) :
    IsLineOf P.ribbonSet y (List.ofFn fun k => γ (σ k) y) := by
  refine ⟨List.pairwise_ofFn.2 fun k k' h => hord k k' h, fun z => ?_⟩
  rw [List.mem_ofFn, hγ.2.2.1, mem_iUnion]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨⟨σ k, y, hy k, rfl⟩, hγ.2.1 _ y (hy k)⟩
  · rintro ⟨⟨i, y', hy', rfl⟩, h⟩
    obtain rfl : y' = y := (hγ.2.1 i y' hy').symm.trans h
    exact hall i hy'

/-- A line of strands is marked by their choices. -/
lemma isMarked_ofFn {A : Bool → Set E3} {s : List (TangleEnd κ)} {S : List Bool}
    (hS : S.length = s.length) {z : Fin s.length → E3}
    (h : ∀ i q, z i ∈ A q ↔ s[i].1 = δ ∧ S[(i : ℕ)]'(by have := i.2; omega) = q) :
    IsMarked δ A s S (List.ofFn z) := by
  refine ⟨hS, List.forall₂_iff_get.2 ⟨by simp [hS], fun i h₁ h₂ q => ?_⟩⟩
  simp only [List.length_ofFn] at h₂
  simpa using h ⟨i, h₂⟩ q

/-- Vertical strands keep their choices. -/
lemma exists_isSplit_vertical {s : List (TangleEnd κ)} {a b : ℝ} (hab : a < b)
    (hP : IsVertical P s a b) (hsep : Separates P δ Z W) (hslab : ∀ z ∈ P.ribbonSet, z 1 ∈ Icc a b)
    {S : List Bool} (hS : S.length = s.length) :
    ∃ A β τ, IsSplit δ Z P.ribbonSet a b s s S S A β τ := by
  obtain ⟨-, γ, hγ, hord⟩ := hP
  obtain ⟨A, h₁, h₂, h₃, h₄⟩ := exists_parts hγ (fun _ => hab) hsep
    (fun i => S[(i : ℕ)]'(by have := i.2; omega)) fun i j _ _ y hy _ h => by
      obtain rfl : i = j := by
        rcases lt_trichotomy i j with hij | hij | hij
        · exact absurd (congrArg (fun z : E3 => z 0) h) (hord i j hij y hy).ne
        · exact hij
        · exact absurd (congrArg (fun z : E3 => z 0) h) (hord j i hij y hy).ne'
      rfl
  refine ⟨A, _, _, hslab, h₁, h₂, h₃,
    isLineOf_ofFn hγ id a (fun _ => left_mem_Icc.2 hab.le) (fun i _ => ⟨i, rfl⟩)
      fun k k' h => hord k k' h a (left_mem_Icc.2 hab.le),
    isMarked_ofFn hS fun i q => h₄ i a (left_mem_Icc.2 hab.le) q,
    isLineOf_ofFn hγ id b (fun _ => right_mem_Icc.2 hab.le) (fun i _ => ⟨i, rfl⟩)
      fun k k' h => hord k k' h b (right_mem_Icc.2 hab.le),
    isMarked_ofFn hS fun i q => h₄ i b (right_mem_Icc.2 hab.le) q⟩

/-- An elementary tangle carries its choices. -/
lemma exists_isSplit_elementary {g : Generator κ Coupon} {a b : ℝ} (hab : a < b)
    (hP : IsElementary P a b g) (hsep : Separates P δ Z W)
    (hslab : ∀ z ∈ P.ribbonSet, z 1 ∈ Icc a b)
    (hg : ∀ ⦃s t : List (TangleEnd κ)⦄ (box : Coupon s t), g = .coupon box →
      ∀ e ∈ s ++ t, e.1 ≠ δ)
    {M N : List Bool} (hM : M.length = g.src.length) (hN : N.length = g.tgt.length)
    (hMN : ColourSplit.IsCarried g M N) :
    ∃ A β τ, IsSplit δ Z P.ribbonSet a b g.src g.tgt M N A β τ := by
  have hfirst : ∀ {γ : Fin 2 → ℝ → E3} {y : ℝ}, γ 0 y 0 < γ 1 y 0 →
      ∀ k k' : Fin 2, k < k' → γ (id k) y 0 < γ (id k') y 0 := fun h k k' hk => by
    fin_cases k <;> fin_cases k' <;> first | exact h | simp at hk
  cases g with
  | crossing x x' o =>
    obtain ⟨-, γ, m, hm, hγ, h01, h10, hm0, hz⟩ := hP
    obtain ⟨p, q, rfl, rfl⟩ := hMN
    have hmeet : ∀ i j (y : ℝ), y ∈ Icc a b → γ i y = γ j y → i = j := by
      intro i j y hy h
      by_contra hij
      have h' : γ 0 y = γ 1 y := by fin_cases i <;> fin_cases j <;> simp_all
      rcases lt_trichotomy y m with hlt | rfl | hlt
      · exact (h01 y ⟨hy.1, hlt⟩).ne (congrArg (fun z : E3 => z 0) h')
      · cases o <;> simp only [cond_true, cond_false] at hz <;>
          first | exact hz.ne (congrArg (fun z : E3 => z 2) h') |
            exact hz.ne' (congrArg (fun z : E3 => z 2) h')
      · exact (h10 y ⟨hlt, hy.2⟩).ne' (congrArg (fun z : E3 => z 0) h')
    obtain ⟨A, h₁, h₂, h₃, h₄⟩ := exists_parts hγ (fun _ => hab) hsep ![p, q]
      fun i j _ _ y hy _ h => congrArg _ (hmeet i j y hy h)
    have la : a ∈ Icc a b := left_mem_Icc.2 hab.le
    have lb : b ∈ Icc a b := right_mem_Icc.2 hab.le
    refine ⟨A, _, _, hslab, h₁, h₂, h₃,
      isLineOf_ofFn hγ id a (fun _ => la) (fun i _ => ⟨i, rfl⟩)
        (hfirst (h01 a ⟨le_rfl, hm.1⟩)),
      isMarked_ofFn (s := [x, x']) (S := [p, q]) rfl fun i q' => ?_,
      isLineOf_ofFn hγ ![1, 0] b (fun _ => lb)
        (fun i _ => ⟨![1, 0] i, by fin_cases i <;> rfl⟩) (fun k k' hk => ?_),
      isMarked_ofFn (s := [x', x]) (S := [q, p]) rfl fun i q' => ?_⟩
    · fin_cases i <;> exact h₄ _ a la q'
    · fin_cases k <;> fin_cases k' <;> first | exact h10 b ⟨hm.2, le_rfl⟩ | simp at hk
    · fin_cases i <;> exact h₄ _ b lb q'
  | cup x =>
    obtain ⟨-, γ, m, hm, hγ, -, hord⟩ := hP
    obtain ⟨p, rfl⟩ := hMN
    obtain rfl : M = [] := List.length_eq_zero_iff.1 hM
    obtain ⟨A, h₁, h₂, h₃, h₄⟩ := exists_parts hγ (fun _ => hm.2) hsep (fun _ => p)
      fun _ _ _ _ _ _ _ _ => rfl
    have lb : b ∈ Icc m b := right_mem_Icc.2 hm.2.le
    refine ⟨A, [], _, hslab, h₁, h₂, h₃, ⟨List.Pairwise.nil, fun z => ?_⟩,
      ⟨rfl, List.Forall₂.nil⟩, isLineOf_ofFn hγ id b (fun _ => lb) (fun i _ => ⟨i, rfl⟩)
        (hfirst (hord b ⟨hm.2, le_rfl⟩)),
      isMarked_ofFn (s := [x, x.flip]) (S := [p, p]) rfl fun i q' => ?_⟩
    · simp only [List.not_mem_nil, false_iff, not_and]
      intro hz h
      rw [hγ.2.2.1] at hz
      obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 hz
      rw [hγ.2.1 i y hy] at h
      linarith [hy.1, hm.1]
    · fin_cases i <;> exact h₄ _ b lb q'
  | cap x =>
    obtain ⟨-, γ, m, hm, hγ, -, hord⟩ := hP
    obtain ⟨p, rfl⟩ := hMN
    obtain rfl : N = [] := List.length_eq_zero_iff.1 hN
    obtain ⟨A, h₁, h₂, h₃, h₄⟩ := exists_parts hγ (fun _ => hm.1) hsep (fun _ => p)
      fun _ _ _ _ _ _ _ _ => rfl
    have la : a ∈ Icc a m := left_mem_Icc.2 hm.1.le
    refine ⟨A, _, [], hslab, h₁, h₂, h₃, isLineOf_ofFn hγ id a (fun _ => la)
      (fun i _ => ⟨i, rfl⟩) (hfirst (hord a ⟨le_rfl, hm.1⟩)),
      isMarked_ofFn (s := [x, x.flip]) (S := [p, p]) rfl fun i q' => ?_,
      ⟨List.Pairwise.nil, fun z => ?_⟩, ⟨rfl, List.Forall₂.nil⟩⟩
    · fin_cases i <;> exact h₄ _ a la q'
    · simp only [List.not_mem_nil, false_iff, not_and]
      intro hz h
      rw [hγ.2.2.1] at hz
      obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 hz
      rw [hγ.2.1 i y hy] at h
      linarith [hy.2, hm.2]
  | @coupon s t box =>
    obtain ⟨c, w, h, γ, -, hh, hca, hcb, -, hγ, -, -, hob, hot⟩ := hP
    have havoid : ∀ e ∈ s ++ t, e.1 ≠ δ := hg box rfl
    have hbody : ∀ i, (Fin.append s.get t.get i).1 ≠ δ := by
      refine Fin.addCases (fun i => ?_) fun j => ?_
      · rw [Fin.append_left]
        exact havoid _ (List.mem_append_left _ (List.get_mem _ _))
      · rw [Fin.append_right]
        exact havoid _ (List.mem_append_right _ (List.get_mem _ _))
    have hlt : ∀ i : Fin (s.length + t.length), (Fin.append (fun _ => a) (fun _ => c 1 + h) i : ℝ) <
        Fin.append (fun _ => c 1) (fun _ => b) i := by
      refine Fin.addCases (fun i => ?_) fun j => ?_ <;> simp <;> assumption
    obtain ⟨A, h₁, h₂, h₃, h₄⟩ := exists_parts hγ hlt hsep (fun _ => true)
      fun _ _ _ _ _ _ _ _ => rfl
    have ls : ∀ i : Fin s.length, a ∈ Icc (Fin.append (fun _ => a) (fun _ => c 1 + h)
        (Fin.castAdd t.length i) : ℝ) (Fin.append (fun _ => c 1) (fun _ => b)
        (Fin.castAdd t.length i)) := fun i => by simp [hca.le]
    have lt : ∀ j : Fin t.length, b ∈ Icc (Fin.append (fun _ => a) (fun _ => c 1 + h)
        (Fin.natAdd s.length j) : ℝ) (Fin.append (fun _ => c 1) (fun _ => b)
        (Fin.natAdd s.length j)) := fun j => by simp [hcb.le]
    have lowAll : ∀ i, a ∈ Icc (Fin.append (fun _ : Fin s.length => a) (fun _ : Fin t.length => c 1 + h) i)
        (Fin.append (fun _ : Fin s.length => c 1) (fun _ : Fin t.length => b) i) →
        ∃ k, γ (Fin.castAdd t.length k) a = γ i a := by
      refine Fin.addCases (fun i _ => ⟨i, rfl⟩) fun j hj => ?_
      simp at hj
      linarith [hj.1]
    have highAll : ∀ i, b ∈ Icc (Fin.append (fun _ : Fin s.length => a) (fun _ : Fin t.length => c 1 + h) i)
        (Fin.append (fun _ : Fin s.length => c 1) (fun _ : Fin t.length => b) i) →
        ∃ k, γ (Fin.natAdd s.length k) b = γ i b := by
      refine Fin.addCases (fun j hj => ?_) fun i _ => ⟨i, rfl⟩
      simp at hj
      linarith [hj.2]
    refine ⟨A, _, _, hslab, h₁, h₂, h₃,
      isLineOf_ofFn hγ (Fin.castAdd t.length) a ls lowAll
        (fun k k' hk => hob k k' hk a ⟨le_rfl, hca.le⟩),
      isMarked_ofFn hM fun i q => ?_,
      isLineOf_ofFn hγ (Fin.natAdd s.length) b lt highAll
        (fun k k' hk => hot k k' hk b ⟨hcb.le, le_rfl⟩),
      isMarked_ofFn hN fun i q => ?_⟩
    · refine (h₄ _ a (ls i) q).trans ⟨fun hq => absurd hq.1 (hbody _), fun hq => ?_⟩
      exact absurd hq.1 (havoid _ (List.mem_append_left _ (List.getElem_mem _)))
    · refine (h₄ _ b (lt i) q).trans ⟨fun hq => absurd hq.1 (hbody _), fun hq => ?_⟩
      exact absurd hq.1 (havoid _ (List.mem_append_right _ (List.getElem_mem _)))

/-- A slice carries its choices. -/
lemma exists_isSplit_slice {x : Slice κ Coupon} {a b : ℝ} (hab : a < b) (hP : IsSlice P x a b)
    (hsep : Separates P δ Z W)
    (hx : ∀ ⦃s t : List (TangleEnd κ)⦄ (box : Coupon s t), x.gen = .coupon box →
      ∀ e ∈ s ++ t, e.1 ≠ δ)
    {S T : List Bool} (hS : S.length = x.src.length) (hST : ColourSplit.IsStep x S T) :
    ∃ A β τ, IsSplit δ Z (P.restrict {z | z 1 ∈ Icc a b}).ribbonSet a b x.src x.tgt S T A β τ := by
  obtain ⟨p, q, -, -, hpq, hwall, hl, hg, hr⟩ := hP
  obtain ⟨L, M, N, R, rfl, rfl, hL, hM, hN, hMN⟩ := hST
  have hR : R.length = x.right.length := by
    simp [Slice.src] at hS
    omega
  have slab : ∀ {U : Set E3}, (∀ z ∈ U, z 1 ∈ Icc a b) →
      ∀ z ∈ (P.restrict U).ribbonSet, z 1 ∈ Icc a b := fun hU z ⟨d, hd, e⟩ => e ▸ hU _ hd.2
  obtain ⟨A₁, β₁, τ₁, g₁⟩ := exists_isSplit_vertical hab hl (hsep.restrict _)
    (slab fun z hz => hz.1) hL
  obtain ⟨A₂, β₂, τ₂, g₂⟩ := exists_isSplit_elementary hab hg (hsep.restrict _)
    (slab fun z hz => hz.1) hx hM hN hMN
  obtain ⟨A₃, β₃, τ₃, g₃⟩ := exists_isSplit_vertical hab hr (hsep.restrict _)
    (slab fun z hz => hz.1) hR
  have mem : ∀ {U : Set E3} {z : E3}, z ∈ (P.restrict U).ribbonSet → z ∈ P.ribbonSet ∧ z ∈ U :=
    fun ⟨d, hd, e⟩ => ⟨⟨d, hd.1, e⟩, e ▸ hd.2⟩
  have g₂₃ := g₂.beside g₃ fun z hz z' hz' e => by
    have h₁ := (mem hz).2
    have h₂ := (mem hz').2
    simp only [mem_ofPred_eq, e] at h₁ h₂
    exact h₁.2.2.trans h₂.2
  have h := g₁.beside g₂₃ fun z hz z' hz' e => by
    have h₁ := (mem hz).2
    simp only [mem_ofPred_eq, e] at h₁
    rcases hz' with hz' | hz' <;> have h₂ := (mem hz').2 <;> simp only [mem_ofPred_eq] at h₂
    · exact h₁.2.trans h₂.2.1
    · exact h₁.2.trans ((hpq _ h₁.1).trans h₂.2)
  suffices e : (P.restrict {z | z 1 ∈ Icc a b}).ribbonSet =
      (P.restrict {z | z 1 ∈ Icc a b ∧ z 0 < p (z 1)}).ribbonSet ∪
      ((P.restrict {z | z 1 ∈ Icc a b ∧ p (z 1) < z 0 ∧ z 0 < q (z 1)}).ribbonSet ∪
        (P.restrict {z | z 1 ∈ Icc a b ∧ q (z 1) < z 0}).ribbonSet) by
    rw [e]
    exact ⟨_, _, _, h⟩
  ext z
  constructor
  · rintro ⟨d, ⟨hd, hy⟩, rfl⟩
    obtain ⟨hp, hq⟩ := hwall _ (.inl ⟨d, hd, rfl⟩) hy
    rcases lt_or_gt_of_ne hp with hp | hp
    · exact .inl ⟨d, ⟨hd, hy, hp⟩, rfl⟩
    rcases lt_or_gt_of_ne hq with hq | hq
    · exact .inr (.inl ⟨d, ⟨hd, hy, hp, hq⟩, rfl⟩)
    · exact .inr (.inr ⟨d, ⟨hd, hy, hq⟩, rfl⟩)
  · rintro (⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩) <;> exact ⟨d, ⟨hd.1, hd.2.1⟩, rfl⟩

/-- Choices carried along a word cut the points of `Z` in its slabs. -/
lemma exists_parts_word (hsep : Separates P δ Z W) :
    ∀ {w : List (Slice κ Coupon)} {s t : List (TangleEnd κ)} {S : List Bool}
      {Us : List (List Bool)} {a b : ℝ}, a < b → IsWordPicture P w s a b → IsPath s w t →
      (∀ x ∈ w, ∀ ⦃s' t' : List (TangleEnd κ)⦄ (box : Coupon s' t'), x.gen = .coupon box →
        ∀ e ∈ s' ++ t', e.1 ≠ δ) →
      S.length = s.length → Us ∈ ColourSplit.chains δ w → ColourSplit.IsChain S w Us →
      ∃ A β T τ, IsSplit δ Z (P.restrict {z | z 1 ∈ Icc a b}).ribbonSet a b s t S T A β τ ∧
        ∀ p ∈ w.zip Us, ∀ m ∈ p.1.tgt.zip p.2, m.1.1 = δ → (A m.2).Nonempty
  | [], s, t, S, Us, a, b, hab, hw, h, _, hS, hU, _ => by
    obtain rfl : s = t := h
    obtain rfl : Us = [] := Finset.mem_singleton.1 hU
    obtain ⟨A, β, τ, g⟩ := exists_isSplit_vertical hab hw (hsep.restrict _)
      (fun z ⟨d, hd, e⟩ => e ▸ hd.2) hS
    exact ⟨A, β, S, τ, g, by simp⟩
  | x :: w, _, t, S, Us, a, b, hab, ⟨c, hc, hx, hw⟩, ⟨rfl, h⟩, hbox, hS, hU, hchain => by
    obtain ⟨⟨U, Us⟩, hp, rfl⟩ := Finset.mem_image.1 hU
    obtain ⟨hU, hUs⟩ := Finset.mem_product.1 hp
    obtain ⟨hstep, hchain⟩ := hchain
    obtain ⟨A₁, β₁, τ₁, g₁⟩ := exists_isSplit_slice hc.1 hx hsep
      (hbox x List.mem_cons_self) hS hstep
    obtain ⟨A₂, β₂, T, τ₂, g₂, hall⟩ := exists_parts_word hsep hc.2 hw h
      (fun y hy => hbox y (List.mem_cons_of_mem _ hy))
      (ColourSplit.length_of_mem_patterns hU) hUs hchain
    have g := g₁.stack hc.1 hc.2 g₂ fun z hz => by
      constructor <;> rintro ⟨d, hd, rfl⟩ <;> refine ⟨d, ⟨hd.1, ?_⟩, rfl⟩
      exacts [⟨hz.ge, hz.le.trans hc.2.le⟩, ⟨hc.1.le.trans hz.ge, hz.le⟩]
    have e : (P.restrict {z | z 1 ∈ Icc a b}).ribbonSet =
        (P.restrict {z | z 1 ∈ Icc a c}).ribbonSet ∪ (P.restrict {z | z 1 ∈ Icc c b}).ribbonSet := by
      ext z
      constructor
      · rintro ⟨d, ⟨hd, hy⟩, rfl⟩
        rcases le_total (d.framed.proj 1) c with hle | hle
        exacts [.inl ⟨d, ⟨hd, hy.1, hle⟩, rfl⟩, .inr ⟨d, ⟨hd, hle, hy.2⟩, rfl⟩]
      · rintro (⟨d, ⟨hd, hy⟩, rfl⟩ | ⟨d, ⟨hd, hy⟩, rfl⟩)
        exacts [⟨d, ⟨hd, hy.1, hy.2.trans hc.2.le⟩, rfl⟩,
          ⟨d, ⟨hd, hc.1.le.trans hy.1, hy.2⟩, rfl⟩]
    rw [e]
    refine ⟨_, _, T, _, g, ?_⟩
    simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp]
    refine ⟨fun m hm hδ => ?_, fun p hp m hm hδ => (hall p hp m hm hδ).mono subset_union_right⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    obtain ⟨hlen, hf⟩ := List.forall₂_iff_get.1 g₁.marked_top.2
    exact ⟨_, .inl ((hf i hi (hlen ▸ hi) _).2 ⟨hδ, rfl⟩)⟩

/-- Choices that name one value at every end of the colour are constant. -/
lemma eq_constPattern {b : Bool} : ∀ {t : List (TangleEnd κ)} {U : List Bool},
    U ∈ ColourSplit.patterns δ t → (∀ m ∈ t.zip U, m.1.1 = δ → m.2 = b) →
      U = ColourSplit.constPattern δ b t
  | [], U, hU, _ => Finset.mem_singleton.1 hU
  | e :: t, U, hU, h => by
    obtain ⟨⟨q, U⟩, hp, rfl⟩ := Finset.mem_image.1 hU
    obtain ⟨hq, hU⟩ := Finset.mem_product.1 hp
    show q :: U = (if e.1 = δ then b else true) :: ColourSplit.constPattern δ b t
    rw [← eq_constPattern hU fun m hm => h m (List.mem_cons_of_mem _ hm)]
    congr
    split_ifs with he
    · exact h (e, q) List.mem_cons_self he
    · simpa [ColourSplit.bits, he] using hq

/-- **The choices carried along a drawing are constant on a connected colour.** -/
theorem IsDrawing.exists_eq_constChain {d : SlicedTangle κ Coupon [] []} (hd : IsDrawing P d)
    (hbox : ∀ x ∈ d.slices, ∀ ⦃s t : List (TangleEnd κ)⦄ (box : Coupon s t),
      x.gen = .coupon box → ∀ e ∈ s ++ t, e.1 ≠ δ)
    (huniq : ∀ p ∈ P.ribbons, ∀ p' ∈ P.ribbons, p.framed.proj = p'.framed.proj →
      p.colour = δ → p'.colour = δ)
    (hconn : IsPreconnected (colourSet P {δ})) {Us : List (List Bool)}
    (hU : Us ∈ ColourSplit.chains δ d.slices) (hU' : ColourSplit.IsChain [] d.slices Us) :
    ∃ b, Us = ColourSplit.constChain δ b d.slices := by
  obtain ⟨hcube, hword, harcs⟩ := hd
  have hsep : Separates P δ (colourSet P {δ}) (colourSet P {δ}ᶜ) := by
    refine ⟨isClosed_colourSet harcs _, isClosed_colourSet harcs _, ?_,
      fun p hp h => ⟨p, ⟨hp, h⟩, rfl⟩, fun p hp h => ⟨p, ⟨hp, h⟩, rfl⟩⟩
    rw [Set.disjoint_left]
    rintro _ ⟨p, ⟨hp, hc⟩, rfl⟩ ⟨p', ⟨hp', hc'⟩, e⟩
    exact hc' (huniq p hp p' hp' e.symm hc)
  obtain ⟨A, β, T, τ, g, hall⟩ :=
    exists_parts_word hsep (by norm_num) hword d.isPath hbox rfl hU hU'
  obtain ⟨b, hb⟩ : ∃ b, A (!b) = ∅ := by
    by_contra hne
    push Not at hne
    obtain ⟨z, hz⟩ : (A true).Nonempty := hne false
    obtain ⟨z', hz'⟩ : (A false).Nonempty := hne true
    have hsub : colourSet P {δ} ⊆ A true ∪ A false := by
      rw [g.union]
      rintro _ ⟨p, ⟨hp, hc⟩, rfl⟩
      exact ⟨⟨p, ⟨hp, hc⟩, rfl⟩,
        p, ⟨hp, abs_le.1 (hcube _ (.inl ⟨p, hp, rfl⟩)).2.1⟩, rfl⟩
    obtain ⟨y, -, hy₁, hy₂⟩ := isPreconnected_closed_iff.1 hconn (A true) (A false) (g.closed _)
      (g.closed _) hsub ⟨z, (g.subset _ hz).1, hz⟩ ⟨z', (g.subset _ hz').1, hz'⟩
    exact Set.disjoint_left.1 g.disjoint hy₁ hy₂
  refine ⟨b, ?_⟩
  clear hword hU' g
  suffices h : ∀ w, ∀ Us ∈ ColourSplit.chains δ w,
      (∀ p ∈ w.zip Us, ∀ m ∈ p.1.tgt.zip p.2, m.1.1 = δ → (A m.2).Nonempty) →
      Us = ColourSplit.constChain δ b w from h _ _ hU hall
  intro w
  induction w with
  | nil => exact fun Us hU _ => Finset.mem_singleton.1 hU
  | cons x w ih =>
    intro Us hU hall
    obtain ⟨⟨U, Us⟩, hp, rfl⟩ := Finset.mem_image.1 hU
    obtain ⟨hU, hUs⟩ := Finset.mem_product.1 hp
    simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp] at hall
    show U :: Us = ColourSplit.constPattern δ b x.tgt :: ColourSplit.constChain δ b w
    rw [← ih Us hUs hall.2, ← eq_constPattern hU fun m hm hδ => ?_]
    rcases hm' : m.2 <;> rcases b <;> first | rfl |
      exact absurd (hall.1 m hm hδ) (by rw [hm']; exact fun h => h.ne_empty hb)

end Canon.Skein

end
