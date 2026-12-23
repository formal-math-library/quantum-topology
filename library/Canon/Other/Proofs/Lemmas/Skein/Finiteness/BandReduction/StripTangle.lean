import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CapCup
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.PlanarTangle

/-!
# Elementary tangles in a strip

Disjoint graphs over a strip realise the identity matching, and with one further arc that stops
short of the upper side they realise a cap. Turning a strip upside down reflects the matching.
-/

noncomputable section

open Set Function Sum
open scoped Topology

namespace Canon.Skein

open PlanarMatching

variable {m n : ℕ}

/-- The part of the graph of a function over the interval, in the plane. -/
def graphPiece (f : ℝ → ℝ) (a b : ℝ) : Set (ℝ × ℝ) := (fun y => (f y, y)) '' Icc a b

lemma mem_graphPiece {f : ℝ → ℝ} {a b : ℝ} {p : ℝ × ℝ} :
    p ∈ graphPiece f a b ↔ p.2 ∈ Icc a b ∧ p.1 = f p.2 :=
  ⟨by rintro ⟨y, hy, rfl⟩; exact ⟨hy, rfl⟩, fun h => ⟨p.2, h.1, Prod.ext h.2.symm rfl⟩⟩

lemma isCompact_graphPiece {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b)) :
    IsCompact (graphPiece f a b) :=
  isCompact_Icc.image_of_continuousOn (hf.prodMk continuousOn_id)

lemma isConnected_graphPiece {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) : IsConnected (graphPiece f a b) :=
  (isConnected_Icc hab).image _ (hf.prodMk continuousOn_id)

lemma disjoint_graphPiece {f g : ℝ → ℝ} {a b : ℝ} (h : ∀ y ∈ Icc a b, f y ≠ g y) :
    Disjoint (graphPiece f a b) (graphPiece g a b) :=
  Set.disjoint_left.2 fun p hp hp' =>
    h p.2 (mem_graphPiece.1 hp).1 ((mem_graphPiece.1 hp).2.symm.trans (mem_graphPiece.1 hp').2)

/-- Disjoint graphs realise the identity. -/
theorem isPlanarTangle_graphs {f : Fin n → ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ∀ i, ContinuousOn (f i) (Icc a b)) (hinj : ∀ y ∈ Icc a b, Injective fun i => f i y) :
    IsPlanarTangle (fun i => f i a) (fun i => f i b) a b (⋃ i, graphPiece (f i) a b)
      (PlanarMatching.id n) 0 := by
  refine ⟨⟨fun z => graphPiece (f (z.elim id id)) a b, fun i => i.elim0, ?_, fun z => ?_,
    fun i => i.elim0, fun z w h₁ h₂ => disjoint_graphPiece fun y hy e => ?_,
    fun _ i => i.elim0, fun i => i.elim0⟩⟩
  · ext p
    simp only [mem_union, mem_iUnion]
    exact ⟨fun ⟨i, hi⟩ => .inl ⟨inl i, hi⟩,
      fun h => h.elim (fun ⟨z, hz⟩ => ⟨_, hz⟩) fun ⟨i, _⟩ => i.elim0⟩
  · refine ⟨isCompact_graphPiece (hf _), isConnected_graphPiece hab.le (hf _), ?_,
      by rcases z with i | i <;> rfl, fun p hp => ⟨(mem_graphPiece.1 hp).1, fun hs => ?_⟩⟩
    · rcases z with i | i
      exacts [mem_graphPiece.2 ⟨left_mem_Icc.2 hab.le, rfl⟩,
        mem_graphPiece.2 ⟨right_mem_Icc.2 hab.le, rfl⟩]
    · have he := (mem_graphPiece.1 hp).2
      rcases z with i | i <;> rcases hs with hs | hs <;> rw [hs] at he
      exacts [.inl (Prod.ext he hs), .inr (Prod.ext he hs), .inr (Prod.ext he hs),
        .inl (Prod.ext he hs)]
  · have := hinj y hy e
    rcases z with i | i <;> rcases w with j | j <;> simp_all [PlanarMatching.id]

/-- Disjoint graphs beside an arc that joins two neighbouring lower ends below the upper side
realise a cap. -/
theorem isPlanarTangle_cap (i : Fin (n + 1)) {f : Fin n → ℝ → ℝ} {x : Fin (n + 2) → ℝ} {a b : ℝ}
    {K : Set (ℝ × ℝ)} (hab : a < b) (hf : ∀ j, ContinuousOn (f j) (Icc a b))
    (hinj : ∀ y ∈ Icc a b, Injective fun j => f j y) (hK : IsCompact K) (hKconn : IsConnected K)
    (hends : ∀ s, (x (skipEquiv i (inl s)), a) ∈ K)
    (hKstrip : ∀ p ∈ K, p.2 ∈ Ico a b ∧ (p.2 = a → ∃ s, p.1 = x (skipEquiv i (inl s))))
    (hKf : ∀ p ∈ K, ∀ j, p.1 ≠ f j p.2) (hx : ∀ j, x (skipEquiv i (inr j)) = f j a) :
    IsPlanarTangle x (fun j => f j b) a b (K ∪ ⋃ j, graphPiece (f j) a b) (capAt i) 0 := by
  let P : Fin 2 ⊕ (Fin n ⊕ Fin n) → Set (ℝ × ℝ) :=
    Sum.elim (fun _ => K) fun z => graphPiece (f (z.elim id id)) a b
  have hend : ∀ z, stripEnd x (fun j => f j b) a b (insertCapEquiv i z) =
      Sum.elim (fun s => (x (skipEquiv i (inl s)), a))
        (Sum.elim (fun j => (f j a, a)) fun j => (f j b, b)) z := by
    rintro (s | j | j)
    · rfl
    · exact Prod.ext (hx j) rfl
    · rfl
  refine ⟨⟨fun z => P ((insertCapEquiv i).symm z), fun j => j.elim0, ?_, fun z => ?_,
    fun j => j.elim0, fun z w h₁ h₂ => ?_, fun _ j => j.elim0, fun j => j.elim0⟩⟩
  · ext p
    simp only [mem_union, mem_iUnion]
    constructor
    · rintro (hp | ⟨j, hp⟩)
      · exact .inl ⟨insertCapEquiv i (inl 0), by simpa [P] using hp⟩
      · exact .inl ⟨insertCapEquiv i (inr (inl j)), by simpa [P] using hp⟩
    · rintro (⟨z, hz⟩ | ⟨j, -⟩)
      · rcases h : (insertCapEquiv i).symm z with s | z'
        · exact .inl (by simpa [P, h] using hz)
        · exact .inr ⟨_, by simpa [P, h] using hz⟩
      · exact j.elim0
  · obtain ⟨z, rfl⟩ := (insertCapEquiv (m := n) i).surjective z
    simp only [Equiv.symm_apply_apply, capAt, insertCap_partner, hend]
    rcases z with s | z
    · refine ⟨hK, hKconn, hends s, rfl, fun p hp => ⟨Ico_subset_Icc_self (hKstrip p hp).1, ?_⟩⟩
      rintro (hs | hs)
      · obtain ⟨t, ht⟩ := (hKstrip p hp).2 hs
        simp only [Sum.elim_inl, Sum.map_inl]
        fin_cases s <;> fin_cases t
        exacts [.inl (Prod.ext ht hs), .inr (Prod.ext ht hs), .inr (Prod.ext ht hs),
          .inl (Prod.ext ht hs)]
      · exact absurd hs (hKstrip p hp).1.2.ne
    · refine ⟨isCompact_graphPiece (hf _), isConnected_graphPiece hab.le (hf _), ?_,
        by rcases z with j | j <;> rfl, fun p hp => ⟨(mem_graphPiece.1 hp).1, fun hs => ?_⟩⟩
      · rcases z with j | j
        exacts [mem_graphPiece.2 ⟨left_mem_Icc.2 hab.le, rfl⟩,
          mem_graphPiece.2 ⟨right_mem_Icc.2 hab.le, rfl⟩]
      · have he := (mem_graphPiece.1 hp).2
        rcases z with j | j <;> rcases hs with hs | hs <;> rw [hs] at he
        exacts [.inl (Prod.ext he hs), .inr (Prod.ext he hs), .inr (Prod.ext he hs),
          .inl (Prod.ext he hs)]
  · obtain ⟨z, rfl⟩ := (insertCapEquiv (m := n) i).surjective z
    obtain ⟨w, rfl⟩ := (insertCapEquiv (m := n) i).surjective w
    simp only [Equiv.symm_apply_apply, capAt, insertCap_partner, ne_eq,
      Equiv.apply_eq_iff_eq] at h₁ h₂ ⊢
    rcases z with s | z <;> rcases w with t | w
    · exact absurd (by fin_cases s <;> fin_cases t <;> simp_all) h₂
    · exact Set.disjoint_left.2 fun p hp hp' => hKf p hp _ (mem_graphPiece.1 hp').2
    · exact Set.disjoint_left.2 fun p hp hp' => hKf p hp' _ (mem_graphPiece.1 hp).2
    · refine disjoint_graphPiece fun y hy e => ?_
      have := hinj y hy e
      rcases z with j | j <;> rcases w with l | l <;> simp_all [PlanarMatching.id]

/-- A strip turned upside down realises the reflected matching. -/
theorem IsPlanarTangle.flip {x : Fin m → ℝ} {y : Fin n → ℝ} {a b : ℝ} {T : Set (ℝ × ℝ)}
    {D : PlanarMatching m n} {c : ℕ} (h : IsPlanarTangle x y a b T D c) :
    IsPlanarTangle y x a b ((fun p : ℝ × ℝ => (p.1, a + b - p.2)) '' T) D.reflect c := by
  obtain ⟨K, O, hT, hK, hO, hKK, hKO, hOO⟩ := h.exists_pieces
  set F := fun p : ℝ × ℝ => (p.1, a + b - p.2)
  have hinj : Injective F := fun p q e => Prod.ext (congrArg Prod.fst e :) (by
    have := congrArg Prod.snd e
    simpa [F] using this)
  have hF : Continuous F := by fun_prop
  have hend : ∀ z, F (stripEnd x y a b z) = stripEnd y x a b z.swap := by
    rintro (i | j) <;> simp [F, stripEnd]
  refine ⟨⟨fun z => F '' K z.swap, fun i => F '' O i, ?_, fun z => ?_, fun i => ?_,
    fun z w h₁ h₂ => (disjoint_image_iff hinj).2 (hKK _ _ ?_ ?_),
    fun z i => (disjoint_image_iff hinj).2 (hKO _ i),
    fun i j hij => (disjoint_image_iff hinj).2 (hOO hij)⟩⟩
  · rw [hT, image_union, image_iUnion, image_iUnion]
    congr 1
    exact ((Equiv.sumComm (Fin n) (Fin m)).surjective.iUnion_comp fun z => F '' K z).symm
  · obtain ⟨hc, hcon, he, hp, hside⟩ := hK z.swap
    refine ⟨hc.image hF, hcon.image F hF.continuousOn,
      ⟨_, he, by rw [hend, Sum.swap_swap]⟩,
      by simp only [PlanarMatching.reflect, Sum.swap_swap, hp], ?_⟩
    rintro _ ⟨p, hpK, rfl⟩
    obtain ⟨⟨h₁, h₂⟩, hs⟩ := hside p hpK
    refine ⟨⟨by simp [F]; linarith, by simp [F]; linarith⟩, fun h => ?_⟩
    rcases hs (h.symm.imp (fun e => by simp [F] at e; linarith) fun e => by
        simp [F] at e; linarith) with e | e <;> rw [e, hend]
    · exact .inl (by rw [Sum.swap_swap])
    · exact .inr rfl
  · refine ⟨(hO i).1.image hF, (hO i).2.1.image F hF.continuousOn, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨h₁, h₂⟩ := (hO i).2.2 p hp
    constructor <;> simp [F] <;> linarith
  · exact fun e => h₁ (by simpa using congrArg Sum.swap e)
  · exact fun e => h₂ (by
      have := congrArg Sum.swap e
      simpa [PlanarMatching.reflect] using this)

end Canon.Skein

end
