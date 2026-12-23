import Canon.Topology.Knot.FiniteType.ChordDiagram.Long
import Canon.Topology.Knot.FiniteType.ChordDiagram.Bialgebra.Widening.Agreement


noncomputable section

namespace LongChordCoproduct

open scoped TensorProduct
open ChordDiagramBialgebraAgreement

theorem count_transport {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q] {f : ℕ → ℕ}
    (hm : ∀ x y, P x → P y → x < y → f x < f y) (hPQ : ∀ x, P x → Q (f x))
    (hQP : ∀ y, Q y → ∃ x, P x ∧ f x = y) {x : ℕ} (hx : P x) :
    Nat.count Q (f x) = Nat.count P x := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  symm
  refine Finset.card_bij (fun a _ => f a) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_range] at ha ⊢
    exact ⟨hm a x ha.2 hx ha.1, hPQ a ha.2⟩
  · intro a ha b hb e
    simp only [Finset.mem_filter, Finset.mem_range] at ha hb
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact absurd e (hm a b ha.2 hb.2 h).ne
    · exact absurd e (hm b a hb.2 ha.2 h).ne'
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_range] at hy
    obtain ⟨a, ha, rfl⟩ := hQP y hy.2
    refine ⟨a, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, ha⟩
    rcases lt_trichotomy a x with h | h | h
    · exact h
    · subst h; exact absurd hy.1 (lt_irrefl _)
    · exact absurd hy.1 (not_lt.2 (hm x a hx ha h).le)

theorem count_transport_total {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    {f : ℕ → ℕ} {N M : ℕ} (hm : ∀ x y, P x → P y → x < y → f x < f y)
    (hPQ : ∀ x, P x → Q (f x)) (hQP : ∀ y, Q y → ∃ x, P x ∧ f x = y)
    (hN : ∀ x, P x → x < N) (hM : ∀ y, Q y → y < M) :
    Nat.count Q M = Nat.count P N := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  symm
  refine Finset.card_bij (fun a _ => f a) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_range] at ha ⊢
    exact ⟨hM _ (hPQ a ha.2), hPQ a ha.2⟩
  · intro a ha b hb e
    simp only [Finset.mem_filter, Finset.mem_range] at ha hb
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact absurd e (hm a b ha.2 hb.2 h).ne
    · exact absurd e (hm b a hb.2 ha.2 h).ne'
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_range] at hy
    obtain ⟨a, ha, rfl⟩ := hQP y hy.2
    exact ⟨a, by simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨hN a ha, ha⟩, rfl⟩

theorem restrict_eq_of_transport (D D' : LinearChordDiagram) (J J' : Finset ℕ) (f : ℕ → ℕ)
    (hm : ∀ x y, D.IsKept J x → D.IsKept J y → x < y → f x < f y)
    (hPQ : ∀ x, D.IsKept J x → D'.IsKept J' (f x))
    (hQP : ∀ y, D'.IsKept J' y → ∃ x, D.IsKept J x ∧ f x = y)
    (hpair : ∀ x, D.IsKept J x → D'.pair (f x) = f (D.pair x)) :
    D'.restrict J' = D.restrict J := by
  have hN : Nat.count (D'.IsKept J') (2 * D'.degree) = Nat.count (D.IsKept J) (2 * D.degree) :=
    count_transport_total hm hPQ hQP (fun x hx => hx.1) (fun y hy => hy.1)
  refine ext_of_pair fun k => ?_
  show (if k < Nat.count (D'.IsKept J') (2 * D'.degree) then
      Nat.count (D'.IsKept J') (D'.pair (Nat.nth (D'.IsKept J') k)) else k) =
    (if k < Nat.count (D.IsKept J) (2 * D.degree) then
      Nat.count (D.IsKept J) (D.pair (Nat.nth (D.IsKept J) k)) else k)
  rw [hN]
  split_ifs with hk
  · have hx : D.IsKept J (Nat.nth (D.IsKept J) k) :=
      Nat.nth_mem _ fun hf => hk.trans_le (Nat.count_le_card hf _)
    have hxc : Nat.count (D.IsKept J) (Nat.nth (D.IsKept J) k) = k :=
      Nat.count_nth fun hf => hk.trans_le (Nat.count_le_card hf _)
    have hq : Nat.nth (D'.IsKept J') k = f (Nat.nth (D.IsKept J) k) := by
      have := Nat.nth_count (hPQ _ hx)
      rwa [count_transport hm hPQ hQP hx, hxc] at this
    rw [hq, hpair _ hx, count_transport hm hPQ hQP (isKept_pair D hx)]
  · rfl


def relabelName (D : LinearChordDiagram) (π : ℕ ≃ ℕ) (c : ℕ) : ℕ := min (π c) (π (D.pair c))

section Relabel

variable {D D' : LinearChordDiagram} {π : ℕ ≃ ℕ}

theorem mem_chords_iff' (D : LinearChordDiagram) (c : ℕ) :
    c ∈ D.chords ↔ c < 2 * D.degree ∧ c < D.pair c := by
  rw [LinearChordDiagram.chords, Finset.mem_filter, Finset.mem_range]

theorem relabel_lt (hdeg : D'.degree = D.degree) (hfix : ∀ x, 2 * D.degree ≤ x → π x = x)
    {x : ℕ} (hx : x < 2 * D.degree) : π x < 2 * D'.degree := by
  rw [hdeg]
  by_contra h
  have e := π.injective (hfix (π x) (not_lt.1 h))
  omega

theorem relabelName_min (D : LinearChordDiagram) (π : ℕ ≃ ℕ) (x : ℕ) :
    relabelName D π (min x (D.pair x)) = min (π x) (π (D.pair x)) := by
  rcases le_total x (D.pair x) with h | h
  · rw [min_eq_left h]; rfl
  · rw [min_eq_right h, relabelName, D.pair_pair, min_comm]

theorem min_pair_eq_of_mem_chords (D : LinearChordDiagram) {c e : ℕ} (hc : c ∈ D.chords)
    (he : e = c ∨ e = D.pair c) : min e (D.pair e) = c := by
  have h := ((mem_chords_iff' D c).1 hc).2
  rcases he with rfl | rfl
  · exact min_eq_left h.le
  · rw [D.pair_pair]; exact min_eq_right h.le

theorem relabelName_injOn (D : LinearChordDiagram) (π : ℕ ≃ ℕ) :
    Set.InjOn (relabelName D π) D.chords := by
  intro c hc c' hc' h
  have key : ∀ c, ∃ e, (e = c ∨ e = D.pair c) ∧ relabelName D π c = π e := fun c => by
    rcases min_choice (π c) (π (D.pair c)) with h | h
    · exact ⟨c, Or.inl rfl, h⟩
    · exact ⟨D.pair c, Or.inr rfl, h⟩
  obtain ⟨e, he, hce⟩ := key c
  obtain ⟨e', he', hce'⟩ := key c'
  have hee : e = e' := π.injective (hce.symm.trans (h.trans hce'))
  rw [← min_pair_eq_of_mem_chords D hc he, ← min_pair_eq_of_mem_chords D hc' he', hee]

theorem chords_relabel (hdeg : D'.degree = D.degree) (hπ : ∀ x, D'.pair (π x) = π (D.pair x))
    (hfix : ∀ x, 2 * D.degree ≤ x → π x = x) :
    D'.chords = D.chords.image (relabelName D π) := by
  ext d
  rw [Finset.mem_image]
  constructor
  · intro hd
    have hd' := (mem_chords_iff' D' d).1 hd
    have hx : π.symm d < 2 * D.degree := by
      by_contra h
      have e := hfix _ (not_lt.1 h)
      rw [π.apply_symm_apply] at e
      rw [hdeg] at hd'
      omega
    refine ⟨min (π.symm d) (D.pair (π.symm d)), min_mem_chords D hx, ?_⟩
    rw [relabelName_min, ← hπ, π.apply_symm_apply]
    exact min_eq_left hd'.2.le
  · rintro ⟨c, hc, rfl⟩
    have hc' := ((mem_chords_iff' D c).1 hc).1
    rw [relabelName, ← hπ]
    exact min_mem_chords D' (relabel_lt hdeg hfix hc')

theorem isKept_relabel (hdeg : D'.degree = D.degree) (hπ : ∀ x, D'.pair (π x) = π (D.pair x))
    (hfix : ∀ x, 2 * D.degree ≤ x → π x = x) {J : Finset ℕ} (hJ : J ⊆ D.chords) (x : ℕ) :
    D'.IsKept (J.image (relabelName D π)) (π x) ↔ D.IsKept J x := by
  by_cases hx : x < 2 * D.degree
  · have hm := min_mem_chords D hx
    show (π x < 2 * D'.degree ∧ min (π x) (D'.pair (π x)) ∈ J.image (relabelName D π)) ↔
      (x < 2 * D.degree ∧ min x (D.pair x) ∈ J)
    rw [hπ, ← relabelName_min D π x, Finset.mem_image]
    constructor
    · rintro ⟨-, c, hc, e⟩
      refine ⟨hx, ?_⟩
      rw [← relabelName_injOn D π (hJ hc) hm e]
      exact hc
    · rintro ⟨-, h⟩
      exact ⟨relabel_lt hdeg hfix hx, _, h, rfl⟩
  · have e := hfix x (not_lt.1 hx)
    show (π x < 2 * D'.degree ∧ _) ↔ (x < 2 * D.degree ∧ _)
    rw [e, hdeg]
    exact ⟨fun h => absurd h.1 hx, fun h => absurd h.1 hx⟩

theorem restrict_relabel (hdeg : D'.degree = D.degree) (hπ : ∀ x, D'.pair (π x) = π (D.pair x))
    (hfix : ∀ x, 2 * D.degree ≤ x → π x = x) {J : Finset ℕ} (hJ : J ⊆ D.chords)
    (hmono : ∀ x y, D.IsKept J x → D.IsKept J y → x < y → π x < π y) :
    D'.restrict (J.image (relabelName D π)) = D.restrict J :=
  restrict_eq_of_transport D D' J _ π hmono
    (fun x hx => (isKept_relabel hdeg hπ hfix hJ x).2 hx)
    (fun y hy => ⟨π.symm y, (isKept_relabel hdeg hπ hfix hJ _).1 (by rwa [π.apply_symm_apply]),
      π.apply_symm_apply y⟩)
    (fun x _ => hπ x)

theorem diagramComul_relabel (R : Type*) [CommRing R] (hdeg : D'.degree = D.degree)
    (hπ : ∀ x, D'.pair (π x) = π (D.pair x)) (hfix : ∀ x, 2 * D.degree ≤ x → π x = x) :
    LinearChordDiagramAlgebra.diagramComul R D' = ∑ J ∈ D.chords.powerset,
      LinearChordDiagramAlgebra.mk R (D'.restrict (J.image (relabelName D π))) ⊗ₜ
        LinearChordDiagramAlgebra.mk R
          (D'.restrict ((D.chords \ J).image (relabelName D π))) := by
  rw [LinearChordDiagramAlgebra.diagramComul, chords_relabel hdeg hπ hfix]
  symm
  refine Finset.sum_bij (fun J _ => J.image (relabelName D π)) ?_ ?_ ?_ ?_
  · intro J hJ
    exact Finset.mem_powerset.2 (Finset.image_subset_image (Finset.mem_powerset.1 hJ))
  · intro J hJ K hK e
    have hJ' := Finset.mem_powerset.1 hJ
    have hK' := Finset.mem_powerset.1 hK
    ext c
    constructor
    · intro hc
      have h1 : relabelName D π c ∈ K.image (relabelName D π) := by
        rw [← e]; exact Finset.mem_image_of_mem _ hc
      obtain ⟨c', hc', e'⟩ := Finset.mem_image.1 h1
      rwa [← relabelName_injOn D π (hK' hc') (hJ' hc) e']
    · intro hc
      have h1 : relabelName D π c ∈ J.image (relabelName D π) := by
        rw [e]; exact Finset.mem_image_of_mem _ hc
      obtain ⟨c', hc', e'⟩ := Finset.mem_image.1 h1
      rwa [← relabelName_injOn D π (hJ' hc') (hK' hc) e']
  · intro J' hJ'
    refine ⟨D.chords.filter fun c => relabelName D π c ∈ J', Finset.mem_powerset.2
      (Finset.filter_subset _ _), ?_⟩
    ext d
    rw [Finset.mem_image]
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact (Finset.mem_filter.1 hc).2
    · intro hd
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 (Finset.mem_powerset.1 hJ' hd)
      exact ⟨c, Finset.mem_filter.2 ⟨hc, hd⟩, rfl⟩
  · intro J hJ
    rw [Finset.image_sdiff_of_injOn (relabelName_injOn D π) (Finset.mem_powerset.1 hJ)]

end Relabel


def fourTermMove (a b : ℕ) (ha : 0 < a) (hab : a < b) : ℕ ≃ ℕ where
  toFun j := if j = a - 1 then b - 1 else if a ≤ j ∧ j < b then j - 1 else j
  invFun i := if i = b - 1 then a - 1 else if a - 1 ≤ i ∧ i < b - 1 then i + 1 else i
  left_inv j := by dsimp only; split_ifs <;> omega
  right_inv i := by dsimp only; split_ifs <;> omega

theorem fourTerm_relabel {D₁ D₂ D₃ D₄ : LinearChordDiagram}
    (h : LinearChordDiagram.IsFourTerm D₁ D₂ D₃ D₄) :
    ∃ (a b : ℕ) (ha : 0 < a) (hab : a < b), D₁.pair a = b ∧
      (∀ x, D₂.pair (Equiv.swap (a - 1) a x) = Equiv.swap (a - 1) a (D₁.pair x)) ∧
      (∀ x, D₃.pair (fourTermMove a b ha hab x) = fourTermMove a b ha hab (D₁.pair x)) ∧
      ∀ x, D₄.pair (Equiv.swap (b - 1) b x) = Equiv.swap (b - 1) b (D₃.pair x) := by
  obtain ⟨-, -, -, a, b, ha, hab, hp, hD2, hD3, hD4⟩ := h
  refine ⟨a, b, ha, hab, hp, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · rw [hD2, Equiv.swap_apply_self]
  · rw [hD3]
    exact congrArg (fourTermMove a b ha hab)
      (congrArg D₁.pair ((fourTermMove a b ha hab).left_inv x))
  · rw [hD4, Equiv.swap_apply_self]

theorem fourTerm_lt {D₁ : LinearChordDiagram} {a b : ℕ} (hab : a < b) (hp : D₁.pair a = b) :
    b < 2 * D₁.degree := by
  have ha : a < 2 * D₁.degree := by
    by_contra h
    have := (D₁.pair_eq_self a).2 (not_lt.1 h)
    omega
  rw [← hp]
  exact pair_lt D₁ ha

theorem fourTermMove_fix {a b n : ℕ} (ha : 0 < a) (hab : a < b) (hb : b < n) {x : ℕ}
    (hx : n ≤ x) : fourTermMove a b ha hab x = x := by
  show (if x = a - 1 then b - 1 else if a ≤ x ∧ x < b then x - 1 else x) = x
  split_ifs <;> omega

theorem swap_fix {m n : ℕ} (hm : m + 1 < n) {x : ℕ} (hx : n ≤ x) :
    Equiv.swap m (m + 1) x = x :=
  Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)

theorem swap_lt_swap {m x y : ℕ} (hxy : x < y) (hne : ¬ (x = m ∧ y = m + 1)) :
    Equiv.swap m (m + 1) x < Equiv.swap m (m + 1) y := by
  rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
  split_ifs <;> omega

theorem fourTermMove_lt {a b : ℕ} (ha : 0 < a) (hab : a < b) {x y : ℕ} (hx : x ≠ a - 1)
    (hy : y ≠ a - 1) (hxy : x < y) : fourTermMove a b ha hab x < fourTermMove a b ha hab y := by
  show (if x = a - 1 then b - 1 else if a ≤ x ∧ x < b then x - 1 else x) <
    (if y = a - 1 then b - 1 else if a ≤ y ∧ y < b then y - 1 else y)
  split_ifs <;> omega


def RestrictedFourTerm (R : Type*) [CommRing R] : Prop :=
  ∀ (D₁ D₂ D₃ D₄ : LinearChordDiagram) (a b : ℕ) (ha : 0 < a) (hab : a < b),
    D₂.degree = D₁.degree → D₃.degree = D₁.degree → D₄.degree = D₁.degree → D₁.pair a = b →
    (∀ x, D₂.pair (Equiv.swap (a - 1) a x) = Equiv.swap (a - 1) a (D₁.pair x)) →
    (∀ x, D₃.pair (fourTermMove a b ha hab x) = fourTermMove a b ha hab (D₁.pair x)) →
    (∀ x, D₄.pair (Equiv.swap (b - 1) b x) = Equiv.swap (b - 1) b (D₃.pair x)) →
    ∀ S ⊆ D₁.chords, min (a - 1) (D₁.pair (a - 1)) ∈ S → a ∈ S →
      LinearChordDiagramAlgebra.mk R
          (D₂.restrict (S.image (relabelName D₁ (Equiv.swap (a - 1) a)))) +
        LinearChordDiagramAlgebra.mk R (D₄.restrict (S.image
          (relabelName D₁ ((fourTermMove a b ha hab).trans (Equiv.swap (b - 1) b))))) =
      LinearChordDiagramAlgebra.mk R (D₁.restrict S) +
        LinearChordDiagramAlgebra.mk R
          (D₃.restrict (S.image (relabelName D₁ (fourTermMove a b ha hab))))

theorem diagramComul_fourTerm_of (R : Type*) [CommRing R] (h5 : RestrictedFourTerm R)
    {D₁ D₂ D₃ D₄ : LinearChordDiagram} (h : LinearChordDiagram.IsFourTerm D₁ D₂ D₃ D₄) :
    LinearChordDiagramAlgebra.diagramComul R D₂ + LinearChordDiagramAlgebra.diagramComul R D₄ =
      LinearChordDiagramAlgebra.diagramComul R D₁ +
        LinearChordDiagramAlgebra.diagramComul R D₃ := by
  have hd2 := h.1
  have hd3 := h.2.1
  have hd4 := h.2.2.1
  obtain ⟨a, b, ha, hab, hp, h2, h3, h4⟩ := fourTerm_relabel h
  have hb := fourTerm_lt hab hp
  have hσfix : ∀ x, 2 * D₁.degree ≤ x → Equiv.swap (a - 1) a x = x := fun x hx =>
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have hτfix : ∀ x, 2 * D₁.degree ≤ x → fourTermMove a b ha hab x = x := fun x hx =>
    fourTermMove_fix ha hab hb hx
  have hσ'fix : ∀ x, 2 * D₃.degree ≤ x → Equiv.swap (b - 1) b x = x := fun x hx =>
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have h4' : ∀ x, D₄.pair (((fourTermMove a b ha hab).trans (Equiv.swap (b - 1) b)) x) =
      ((fourTermMove a b ha hab).trans (Equiv.swap (b - 1) b)) (D₁.pair x) := fun x => by
    rw [Equiv.trans_apply, Equiv.trans_apply, h4, h3]
  have hπfix : ∀ x, 2 * D₁.degree ≤ x →
      ((fourTermMove a b ha hab).trans (Equiv.swap (b - 1) b)) x = x := fun x hx => by
    rw [Equiv.trans_apply, hτfix x hx, hσ'fix x (by omega)]
  have ha1 : a - 1 < 2 * D₁.degree := by omega
  have ha2 : a < 2 * D₁.degree := by omega
  have hcmem : min (a - 1) (D₁.pair (a - 1)) ∈ D₁.chords := min_mem_chords D₁ ha1
  have hamem : a ∈ D₁.chords := (mem_chords_iff' D₁ a).2 ⟨ha2, by rw [hp]; exact hab⟩
  have kA1 : ∀ S : Finset ℕ, D₁.IsKept S (a - 1) ↔ min (a - 1) (D₁.pair (a - 1)) ∈ S :=
    fun S => ⟨fun h => h.2, fun h => ⟨ha1, h⟩⟩
  have kA : ∀ S : Finset ℕ, D₁.IsKept S a ↔ a ∈ S := fun S => by
    show (a < 2 * D₁.degree ∧ min a (D₁.pair a) ∈ S) ↔ _
    rw [hp, min_eq_left hab.le]
    exact ⟨fun h => h.2, fun h => ⟨ha2, h⟩⟩
  have kB : ∀ S : Finset ℕ, D₁.IsKept S b ↔ a ∈ S := fun S => by
    have hpb : D₁.pair b = a := by rw [← hp, D₁.pair_pair]
    show (b < 2 * D₁.degree ∧ min b (D₁.pair b) ∈ S) ↔ _
    rw [hpb, min_eq_right hab.le]
    exact ⟨fun h => h.2, fun h => ⟨hb, h⟩⟩
  have E2 : ∀ S ⊆ D₁.chords, ¬ (min (a - 1) (D₁.pair (a - 1)) ∈ S ∧ a ∈ S) →
      D₂.restrict (S.image (relabelName D₁ (Equiv.swap (a - 1) a))) = D₁.restrict S :=
    fun S hS hn => restrict_relabel hd2 h2 hσfix hS fun x y hx hy hxy => by
      have hne : ¬ (x = a - 1 ∧ y = a - 1 + 1) := by
        rintro ⟨rfl, e2⟩
        rw [show y = a by omega] at hy
        exact hn ⟨(kA1 S).1 hx, (kA S).1 hy⟩
      have := swap_lt_swap hxy hne
      rwa [show a - 1 + 1 = a by omega] at this
  have E3 : ∀ S ⊆ D₁.chords, min (a - 1) (D₁.pair (a - 1)) ∉ S →
      D₃.restrict (S.image (relabelName D₁ (fourTermMove a b ha hab))) = D₁.restrict S :=
    fun S hS hn => restrict_relabel hd3 h3 hτfix hS fun x y hx hy hxy =>
      fourTermMove_lt ha hab (fun e => hn ((kA1 S).1 (e ▸ hx)))
        (fun e => hn ((kA1 S).1 (e ▸ hy))) hxy
  have hcomp : ∀ d, relabelName D₃ (Equiv.swap (b - 1) b)
      (relabelName D₁ (fourTermMove a b ha hab) d) =
      relabelName D₁ ((fourTermMove a b ha hab).trans (Equiv.swap (b - 1) b)) d := fun d => by
    have e0 : relabelName D₁ (fourTermMove a b ha hab) d =
        min (fourTermMove a b ha hab d) (fourTermMove a b ha hab (D₁.pair d)) := rfl
    rcases min_choice (fourTermMove a b ha hab d) (fourTermMove a b ha hab (D₁.pair d))
      with e | e
    · rw [e0, e, relabelName, h3]
      rfl
    · rw [e0, e, relabelName, h3, D₁.pair_pair, min_comm]
      rfl
  have himg : ∀ S : Finset ℕ, (S.image (relabelName D₁ (fourTermMove a b ha hab))).image
      (relabelName D₃ (Equiv.swap (b - 1) b)) =
      S.image (relabelName D₁ ((fourTermMove a b ha hab).trans (Equiv.swap (b - 1) b))) :=
    fun S => by
      rw [Finset.image_image]
      congr 1
      funext d
      exact hcomp d
  have t1 : fourTermMove a b ha hab (a - 1) = b - 1 := by
    show (if a - 1 = a - 1 then b - 1 else _) = _
    rw [if_pos rfl]
  have t2 : fourTermMove a b ha hab b = b := by
    show (if b = a - 1 then b - 1 else if a ≤ b ∧ b < b then b - 1 else b) = b
    split_ifs <;> omega
  have E43 : ∀ S ⊆ D₁.chords, ¬ (min (a - 1) (D₁.pair (a - 1)) ∈ S ∧ a ∈ S) →
      D₄.restrict (S.image
        (relabelName D₁ ((fourTermMove a b ha hab).trans (Equiv.swap (b - 1) b)))) =
      D₃.restrict (S.image (relabelName D₁ (fourTermMove a b ha hab))) := fun S hS hn => by
    have hS3 : S.image (relabelName D₁ (fourTermMove a b ha hab)) ⊆ D₃.chords := by
      rw [chords_relabel hd3 h3 hτfix]
      exact Finset.image_subset_image hS
    rw [← himg S]
    refine restrict_relabel (hd4.trans hd3.symm) h4 hσ'fix hS3 fun x y hx hy hxy => ?_
    have hne : ¬ (x = b - 1 ∧ y = b - 1 + 1) := by
      rintro ⟨rfl, e2⟩
      rw [show y = b by omega] at hy
      have k1 := (isKept_relabel hd3 h3 hτfix hS (a - 1)).1 (by rw [t1]; exact hx)
      have k2 := (isKept_relabel hd3 h3 hτfix hS b).1 (by rw [t2]; exact hy)
      exact hn ⟨(kA1 S).1 k1, (kB S).1 k2⟩
    have := swap_lt_swap hxy hne
    rwa [show b - 1 + 1 = b by omega] at this
  rw [diagramComul_relabel R hd2 h2 hσfix, diagramComul_relabel R hd4 h4' hπfix,
    diagramComul_relabel R hd3 h3 hτfix, LinearChordDiagramAlgebra.diagramComul,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun J hJ => ?_
  have hS := Finset.mem_powerset.1 hJ
  have hSc : D₁.chords \ J ⊆ D₁.chords := Finset.sdiff_subset
  by_cases hcJ : min (a - 1) (D₁.pair (a - 1)) ∈ J <;> by_cases haJ : a ∈ J
  · have hc' : min (a - 1) (D₁.pair (a - 1)) ∉ D₁.chords \ J :=
      fun h => (Finset.mem_sdiff.1 h).2 hcJ
    rw [E2 _ hSc (fun h => hc' h.1), E43 _ hSc (fun h => hc' h.1), E3 _ hSc hc',
      ← TensorProduct.add_tmul, ← TensorProduct.add_tmul,
      h5 D₁ D₂ D₃ D₄ a b ha hab hd2 hd3 hd4 hp h2 h3 h4 J hS hcJ haJ]
  · have hc' : min (a - 1) (D₁.pair (a - 1)) ∉ D₁.chords \ J :=
      fun h => (Finset.mem_sdiff.1 h).2 hcJ
    rw [E2 _ hS (fun h => haJ h.2), E43 _ hS (fun h => haJ h.2), E2 _ hSc (fun h => hc' h.1),
      E43 _ hSc (fun h => hc' h.1), E3 _ hSc hc']
  · have ha' : a ∉ D₁.chords \ J := fun h => (Finset.mem_sdiff.1 h).2 haJ
    rw [E2 _ hS (fun h => hcJ h.1), E43 _ hS (fun h => hcJ h.1), E3 _ hS hcJ,
      E2 _ hSc (fun h => ha' h.2), E43 _ hSc (fun h => ha' h.2)]
  · have hc' : min (a - 1) (D₁.pair (a - 1)) ∈ D₁.chords \ J :=
      Finset.mem_sdiff.2 ⟨hcmem, hcJ⟩
    have ha' : a ∈ D₁.chords \ J := Finset.mem_sdiff.2 ⟨hamem, haJ⟩
    rw [E2 _ hS (fun h => hcJ h.1), E43 _ hS (fun h => hcJ h.1), E3 _ hS hcJ,
      ← TensorProduct.tmul_add, ← TensorProduct.tmul_add,
      h5 D₁ D₂ D₃ D₄ a b ha hab hd2 hd3 hd4 hp h2 h3 h4 _ hSc hc' ha']


def relabelDiagram (X : LinearChordDiagram) (π : ℕ ≃ ℕ)
    (hfix : ∀ x, 2 * X.degree ≤ x → π x = x) : LinearChordDiagram where
  degree := X.degree
  pair i := π (X.pair (π.symm i))
  pair_pair i := by simp only [Equiv.symm_apply_apply, X.pair_pair, Equiv.apply_symm_apply]
  pair_eq_self i := by
    constructor
    · intro h
      have h1 := (X.pair_eq_self _).1 ((Equiv.eq_symm_apply π).2 h)
      have h2 := hfix _ h1
      rw [Equiv.apply_symm_apply] at h2
      omega
    · intro h
      have hs : π.symm i = i := by rw [Equiv.symm_apply_eq]; exact (hfix i h).symm
      rw [hs, (X.pair_eq_self i).2 h, hfix i h]

theorem isKept_chords (X : LinearChordDiagram) (i : ℕ) :
    X.IsKept X.chords i ↔ i < 2 * X.degree :=
  ⟨fun h => h.1, fun h => ⟨h, min_mem_chords X h⟩⟩

theorem equiv_lt {π : ℕ ≃ ℕ} {N : ℕ} (hfix : ∀ x, N ≤ x → π x = x) {r : ℕ} (hr : r < N) :
    π r < N := by
  by_contra h
  have e := π.injective (hfix (π r) (not_lt.1 h))
  omega

theorem equiv_symm_lt {π : ℕ ≃ ℕ} {N : ℕ} (hfix : ∀ x, N ≤ x → π x = x) {r : ℕ} (hr : r < N) :
    π.symm r < N := by
  by_contra h
  have e := hfix (π.symm r) (not_lt.1 h)
  rw [Equiv.apply_symm_apply] at e
  omega

theorem restrict_relabel_eq_relabelDiagram {D D' : LinearChordDiagram} {π : ℕ ≃ ℕ}
    (hdeg : D'.degree = D.degree) (hπ : ∀ x, D'.pair (π x) = π (D.pair x))
    (hfix : ∀ x, 2 * D.degree ≤ x → π x = x) {S : Finset ℕ} (hS : S ⊆ D.chords) (π' : ℕ ≃ ℕ)
    (hfix' : ∀ r, 2 * (D.restrict S).degree ≤ r → π' r = r)
    (hmono : ∀ z w, D.IsKept S z → D.IsKept S w → π z < π w →
      π' (Nat.count (D.IsKept S) z) < π' (Nat.count (D.IsKept S) w)) :
    D'.restrict (S.image (relabelName D π)) = relabelDiagram (D.restrict S) π' hfix' := by
  have hN := two_mul_degree_restrict D S
  have hk : ∀ z, D.IsKept S z → Nat.count (D.IsKept S) z < 2 * (D.restrict S).degree :=
    fun z hz => by rw [hN]; exact Nat.count_strict_mono hz hz.1
  have hX : ∀ z, D.IsKept S z → (D.restrict S).pair (Nat.count (D.IsKept S) z) =
      Nat.count (D.IsKept S) (D.pair z) := fun z hz => by
    show (if Nat.count (D.IsKept S) z < Nat.count (D.IsKept S) (2 * D.degree) then
      Nat.count (D.IsKept S) (D.pair (Nat.nth (D.IsKept S) (Nat.count (D.IsKept S) z)))
      else _) = _
    rw [if_pos (Nat.count_strict_mono hz hz.1), Nat.nth_count hz]
  have hback : ∀ x, D'.IsKept (S.image (relabelName D π)) x → D.IsKept S (π.symm x) :=
    fun x hx => (isKept_relabel hdeg hπ hfix hS (π.symm x)).1 (by rwa [Equiv.apply_symm_apply])
  rw [← restrict_chords (relabelDiagram (D.restrict S) π' hfix')]
  symm
  refine restrict_eq_of_transport D' _ _ _ (fun x => π' (Nat.count (D.IsKept S) (π.symm x)))
    ?_ ?_ ?_ ?_
  · intro x y hx hy hxy
    exact hmono _ _ (hback x hx) (hback y hy)
      (by rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply])
  · intro x hx
    exact (isKept_chords _ _).2 (equiv_lt hfix' (hk _ (hback x hx)))
  · intro i hi
    have hi' : i < 2 * (D.restrict S).degree :=
      (isKept_chords (relabelDiagram (D.restrict S) π' hfix') i).1 hi
    have hr' : π'.symm i < Nat.count (D.IsKept S) (2 * D.degree) := by
      rw [← hN]; exact equiv_symm_lt hfix' hi'
    have hz : D.IsKept S (Nat.nth (D.IsKept S) (π'.symm i)) :=
      Nat.nth_mem _ fun hf => hr'.trans_le (Nat.count_le_card hf _)
    have hzc : Nat.count (D.IsKept S) (Nat.nth (D.IsKept S) (π'.symm i)) = π'.symm i :=
      Nat.count_nth fun hf => hr'.trans_le (Nat.count_le_card hf _)
    refine ⟨π (Nat.nth (D.IsKept S) (π'.symm i)), (isKept_relabel hdeg hπ hfix hS _).2 hz, ?_⟩
    show π' (Nat.count (D.IsKept S) (π.symm (π _))) = i
    rw [Equiv.symm_apply_apply, hzc, Equiv.apply_symm_apply]
  · intro x hx
    have e : π.symm (D'.pair x) = D.pair (π.symm x) := by
      have := hπ (π.symm x)
      rw [Equiv.apply_symm_apply] at this
      rw [this, Equiv.symm_apply_apply]
    show π' ((D.restrict S).pair (π'.symm (π' (Nat.count (D.IsKept S) (π.symm x))))) =
      π' (Nat.count (D.IsKept S) (π.symm (D'.pair x)))
    rw [Equiv.symm_apply_apply, hX _ (hback x hx), e]


theorem fourTermMove_lt_iff {a b : ℕ} (ha : 0 < a) (hab : a < b) (x y : ℕ) :
    fourTermMove a b ha hab x < fourTermMove a b ha hab y ↔
      (x = a - 1 ∧ b ≤ y) ∨ (¬ x = a - 1 ∧ y = a - 1 ∧ x < b) ∨
        (¬ x = a - 1 ∧ ¬ y = a - 1 ∧ x < y) := by
  show (if x = a - 1 then b - 1 else if a ≤ x ∧ x < b then x - 1 else x) <
    (if y = a - 1 then b - 1 else if a ≤ y ∧ y < b then y - 1 else y) ↔ _
  split_ifs <;> omega

theorem fourTermMove_eq_pred_iff {a b : ℕ} (ha : 0 < a) (hab : a < b) (x : ℕ) :
    fourTermMove a b ha hab x = b - 1 ↔ x = a - 1 := by
  show (if x = a - 1 then b - 1 else if a ≤ x ∧ x < b then x - 1 else x) = b - 1 ↔ _
  split_ifs <;> omega

theorem fourTermMove_eq_iff {a b : ℕ} (ha : 0 < a) (hab : a < b) (x : ℕ) :
    fourTermMove a b ha hab x = b ↔ x = b := by
  show (if x = a - 1 then b - 1 else if a ≤ x ∧ x < b then x - 1 else x) = b ↔ _
  split_ifs <;> omega

theorem swap_lt_iff {m m' : ℕ} (hm : m + 1 = m') (x y : ℕ) :
    Equiv.swap m m' x < Equiv.swap m m' y ↔
      (x < y ∧ ¬ (x = m ∧ y = m')) ∨ (x = m' ∧ y = m) := by
  subst hm
  rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
  split_ifs <;> omega

theorem transfer_swap {K : ℕ → Prop} {g : ℕ → ℕ} {m m' : ℕ} (hm : m + 1 = m')
    (hgm : g m + 1 = g m') (hg : ∀ u v, K u → K v → (u < v ↔ g u < g v))
    (hge : ∀ u v, K u → K v → (u = v ↔ g u = g v)) (hKm : K m) (hKm' : K m') {z w : ℕ}
    (hz : K z) (hw : K w) :
    Equiv.swap m m' z < Equiv.swap m m' w ↔
      Equiv.swap (g m) (g m') (g z) < Equiv.swap (g m) (g m') (g w) := by
  rw [swap_lt_iff hm, swap_lt_iff hgm, hg z w hz hw, hge z m hz hKm, hge w m' hw hKm',
    hge z m' hz hKm', hge w m hw hKm]

theorem transfer_move {K : ℕ → Prop} {g : ℕ → ℕ} {a b : ℕ} (ha : 0 < a) (hab : a < b)
    (ha' : 0 < g a) (hab' : g a < g b) (hg : ∀ u v, K u → K v → (u < v ↔ g u < g v))
    (hge : ∀ u v, K u → K v → (u = v ↔ g u = g v))
    (hle : ∀ u v, K u → K v → (u ≤ v ↔ g u ≤ g v)) (hK1 : K (a - 1)) (hKb : K b)
    (hra : g (a - 1) = g a - 1) {z w : ℕ} (hz : K z) (hw : K w) :
    fourTermMove a b ha hab z < fourTermMove a b ha hab w ↔
      fourTermMove (g a) (g b) ha' hab' (g z) < fourTermMove (g a) (g b) ha' hab' (g w) := by
  rw [fourTermMove_lt_iff, fourTermMove_lt_iff, hge z (a - 1) hz hK1, hge w (a - 1) hw hK1,
    hle b w hKb hw, hg z b hz hKb, hg z w hz hw, hra]

theorem transfer_moveSwap {K : ℕ → Prop} {g : ℕ → ℕ} {a b : ℕ} (ha : 0 < a) (hab : a < b)
    (ha' : 0 < g a) (hab' : g a < g b) (hg : ∀ u v, K u → K v → (u < v ↔ g u < g v))
    (hge : ∀ u v, K u → K v → (u = v ↔ g u = g v))
    (hle : ∀ u v, K u → K v → (u ≤ v ↔ g u ≤ g v)) (hK1 : K (a - 1)) (hKb : K b)
    (hra : g (a - 1) = g a - 1) {z w : ℕ} (hz : K z) (hw : K w) :
    Equiv.swap (b - 1) b (fourTermMove a b ha hab z) <
        Equiv.swap (b - 1) b (fourTermMove a b ha hab w) ↔
      Equiv.swap (g b - 1) (g b) (fourTermMove (g a) (g b) ha' hab' (g z)) <
        Equiv.swap (g b - 1) (g b) (fourTermMove (g a) (g b) ha' hab' (g w)) := by
  rw [swap_lt_iff (show b - 1 + 1 = b by omega), swap_lt_iff (show g b - 1 + 1 = g b by omega)]
  simp only [fourTermMove_eq_pred_iff, fourTermMove_eq_iff, fourTermMove_lt_iff]
  rw [hge z (a - 1) hz hK1, hge w (a - 1) hw hK1, hge z b hz hKb, hge w b hw hKb,
    hle b w hKb hw, hg z b hz hKb, hg z w hz hw, hra]

theorem restrictedFourTerm (R : Type*) [CommRing R] : RestrictedFourTerm R := by
  intro D₁ D₂ D₃ D₄ a b ha hab hd2 hd3 hd4 hp h2 h3 h4 S hS hcS haS
  have hb := fourTerm_lt hab hp
  have ha1 : a - 1 < 2 * D₁.degree := by omega
  have ha2 : a < 2 * D₁.degree := by omega
  have hK1 : D₁.IsKept S (a - 1) := ⟨ha1, hcS⟩
  have hKa : D₁.IsKept S a := ⟨ha2, by rw [hp, min_eq_left hab.le]; exact haS⟩
  have hpb : D₁.pair b = a := by rw [← hp, D₁.pair_pair]
  have hKb : D₁.IsKept S b := ⟨hb, by rw [hpb, min_eq_right hab.le]; exact haS⟩
  have hg : ∀ u v, D₁.IsKept S u → D₁.IsKept S v →
      (u < v ↔ Nat.count (D₁.IsKept S) u < Nat.count (D₁.IsKept S) v) := fun u v hu hv =>
    ⟨fun h => Nat.count_strict_mono hu h, fun h => by
      by_contra h'
      rcases (not_lt.1 h').lt_or_eq with h'' | h''
      · exact absurd h (not_lt.2 (Nat.count_strict_mono hv h'').le)
      · rw [h''] at h; exact lt_irrefl _ h⟩
  have hge : ∀ u v, D₁.IsKept S u → D₁.IsKept S v →
      (u = v ↔ Nat.count (D₁.IsKept S) u = Nat.count (D₁.IsKept S) v) := fun u v hu hv => by
    constructor
    · intro h; rw [h]
    · intro h
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h' | h'
      · exact absurd ((hg u v hu hv).1 h') (by omega)
      · exact absurd ((hg v u hv hu).1 h') (by omega)
  have hle : ∀ u v, D₁.IsKept S u → D₁.IsKept S v →
      (u ≤ v ↔ Nat.count (D₁.IsKept S) u ≤ Nat.count (D₁.IsKept S) v) := fun u v hu hv => by
    constructor
    · intro h
      rcases h.lt_or_eq with h' | h'
      · exact ((hg u v hu hv).1 h').le
      · rw [h']
    · intro h
      by_contra h'
      exact absurd ((hg v u hv hu).1 (not_le.1 h')) (by omega)
  have hra : Nat.count (D₁.IsKept S) a = Nat.count (D₁.IsKept S) (a - 1) + 1 := by
    have := Nat.count_succ (p := D₁.IsKept S) (n := a - 1)
    rw [if_pos hK1, show a - 1 + 1 = a by omega] at this
    exact this
  have hra' : Nat.count (D₁.IsKept S) (a - 1) = Nat.count (D₁.IsKept S) a - 1 := by omega
  have ha' : 0 < Nat.count (D₁.IsKept S) a := by omega
  have hab' : Nat.count (D₁.IsKept S) a < Nat.count (D₁.IsKept S) b := (hg a b hKa hKb).1 hab
  have hN := two_mul_degree_restrict D₁ S
  have hbN : Nat.count (D₁.IsKept S) b < 2 * (D₁.restrict S).degree := by
    rw [hN]; exact Nat.count_strict_mono hKb hb
  have hσfix : ∀ x, 2 * D₁.degree ≤ x → Equiv.swap (a - 1) a x = x := fun x hx =>
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have hτfix : ∀ x, 2 * D₁.degree ≤ x → fourTermMove a b ha hab x = x := fun x hx =>
    fourTermMove_fix ha hab hb hx
  have hσ'fix : ∀ x, 2 * D₃.degree ≤ x → Equiv.swap (b - 1) b x = x := fun x hx =>
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have h4' : ∀ x, D₄.pair (((fourTermMove a b ha hab).trans (Equiv.swap (b - 1) b)) x) =
      ((fourTermMove a b ha hab).trans (Equiv.swap (b - 1) b)) (D₁.pair x) := fun x => by
    rw [Equiv.trans_apply, Equiv.trans_apply, h4, h3]
  have hπfix : ∀ x, 2 * D₁.degree ≤ x →
      ((fourTermMove a b ha hab).trans (Equiv.swap (b - 1) b)) x = x := fun x hx => by
    rw [Equiv.trans_apply, hτfix x hx, hσ'fix x (by omega)]
  have hf2 : ∀ r, 2 * (D₁.restrict S).degree ≤ r → Equiv.swap
      (Nat.count (D₁.IsKept S) a - 1) (Nat.count (D₁.IsKept S) a) r = r := fun r hr =>
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have hf3 : ∀ r, 2 * (D₁.restrict S).degree ≤ r →
      fourTermMove (Nat.count (D₁.IsKept S) a) (Nat.count (D₁.IsKept S) b) ha' hab' r = r :=
    fun r hr => fourTermMove_fix ha' hab' hbN hr
  have hf4 : ∀ r, 2 * (D₁.restrict S).degree ≤ r →
      ((fourTermMove (Nat.count (D₁.IsKept S) a) (Nat.count (D₁.IsKept S) b) ha' hab').trans
        (Equiv.swap (Nat.count (D₁.IsKept S) b - 1) (Nat.count (D₁.IsKept S) b))) r = r :=
    fun r hr => by
      rw [Equiv.trans_apply, hf3 r hr]
      exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have e2 := restrict_relabel_eq_relabelDiagram hd2 h2 hσfix hS _ hf2 fun z w hz hw hzw => by
    have := (transfer_swap (m := a - 1) (m' := a) (by omega) (by omega) hg hge hK1 hKa hz
      hw).1 hzw
    rwa [hra'] at this
  have e3 := restrict_relabel_eq_relabelDiagram hd3 h3 hτfix hS _ hf3 fun z w hz hw hzw =>
    (transfer_move ha hab ha' hab' hg hge hle hK1 hKb hra' hz hw).1 hzw
  have e4 := restrict_relabel_eq_relabelDiagram hd4 h4' hπfix hS _ hf4 fun z w hz hw hzw =>
    (transfer_moveSwap ha hab ha' hab' hg hge hle hK1 hKb hra' hz hw).1 hzw
  have hXa : (D₁.restrict S).pair (Nat.count (D₁.IsKept S) a) = Nat.count (D₁.IsKept S) b := by
    show (if Nat.count (D₁.IsKept S) a < Nat.count (D₁.IsKept S) (2 * D₁.degree) then
      Nat.count (D₁.IsKept S) (D₁.pair (Nat.nth (D₁.IsKept S) (Nat.count (D₁.IsKept S) a)))
      else _) = _
    rw [if_pos (Nat.count_strict_mono hKa ha2), Nat.nth_count hKa, hp]
  have hq : LinearChordDiagram.IsFourTerm (D₁.restrict S)
      (relabelDiagram (D₁.restrict S) _ hf2) (relabelDiagram (D₁.restrict S) _ hf3)
      (relabelDiagram (D₁.restrict S) _ hf4) := by
    refine ⟨rfl, rfl, rfl, _, _, ha', hab', hXa, fun i => ?_, fun i => rfl, fun i => ?_⟩
    · show Equiv.swap _ _ ((D₁.restrict S).pair ((Equiv.swap _ _).symm i)) = _
      rw [Equiv.symm_swap]
    · show Equiv.swap _ _ (fourTermMove _ _ ha' hab' ((D₁.restrict S).pair
          ((fourTermMove _ _ ha' hab').symm ((Equiv.swap _ _).symm i)))) = _
      rw [Equiv.symm_swap]
      rfl
  rw [e2, e4, e3]
  have e := RingQuot.mkAlgHom_rel R
    (LinearChordDiagram.Rel.fourTerm (R := R) hq)
  rw [map_add, map_add] at e
  exact e

theorem diagramComul_fourTerm (R : Type*) [CommRing R] {D₁ D₂ D₃ D₄ : LinearChordDiagram}
    (h : LinearChordDiagram.IsFourTerm D₁ D₂ D₃ D₄) :
    LinearChordDiagramAlgebra.diagramComul R D₂ + LinearChordDiagramAlgebra.diagramComul R D₄ =
      LinearChordDiagramAlgebra.diagramComul R D₁ +
        LinearChordDiagramAlgebra.diagramComul R D₃ :=
  diagramComul_fourTerm_of R (restrictedFourTerm R) h


theorem concat_pair_lt (D E : LinearChordDiagram) {i : ℕ} (hi : i < 2 * D.degree) :
    (D.concat E).pair i = D.pair i := by
  show (if i < 2 * D.degree then D.pair i else _) = _
  exact if_pos hi

theorem concat_pair_add (D E : LinearChordDiagram) (j : ℕ) :
    (D.concat E).pair (j + 2 * D.degree) = E.pair j + 2 * D.degree := by
  show (if j + 2 * D.degree < 2 * D.degree then D.pair (j + 2 * D.degree) else
    E.pair (j + 2 * D.degree - 2 * D.degree) + 2 * D.degree) = _
  rw [if_neg (Nat.not_lt.2 (Nat.le_add_left _ _)), Nat.add_sub_cancel]

theorem lt_of_mem_chords (D : LinearChordDiagram) {a : ℕ} (ha : a ∈ D.chords) :
    a < 2 * D.degree := by
  rw [LinearChordDiagram.chords, Finset.mem_filter, Finset.mem_range] at ha
  exact ha.1

theorem mem_shift {J : Finset ℕ} {m a : ℕ} :
    a ∈ (J.filter (m ≤ ·)).image (· - m) ↔ a + m ∈ J := by
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨b, ⟨hb, hmb⟩, rfl⟩
    rwa [Nat.sub_add_cancel hmb]
  · intro h
    exact ⟨a + m, ⟨h, Nat.le_add_left m a⟩, Nat.add_sub_cancel a m⟩

theorem add_mem_image_add {B : Finset ℕ} {m a : ℕ} :
    a + m ∈ B.image (· + m) ↔ a ∈ B := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨b, hb, e⟩
    rwa [Nat.add_right_cancel e] at hb
  · intro h
    exact ⟨a, h, rfl⟩

theorem not_mem_image_add {B : Finset ℕ} {m a : ℕ} (ha : a < m) :
    a ∉ B.image (· + m) := by
  rw [Finset.mem_image]
  rintro ⟨b, -, e⟩
  omega

theorem chords_concat (D E : LinearChordDiagram) :
    (D.concat E).chords = D.chords ∪ E.chords.image (· + 2 * D.degree) := by
  ext i
  rw [Finset.mem_union]
  by_cases hi : i < 2 * D.degree
  · rw [iff_false_intro (not_mem_image_add hi), or_false]
    simp only [LinearChordDiagram.chords, Finset.mem_filter, Finset.mem_range,
      show (D.concat E).degree = D.degree + E.degree from rfl, concat_pair_lt D E hi]
    constructor
    · rintro ⟨-, h⟩
      exact ⟨hi, h⟩
    · rintro ⟨-, h⟩
      exact ⟨by omega, h⟩
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 * D.degree := ⟨i - 2 * D.degree, by omega⟩
    rw [add_mem_image_add, iff_false_intro (fun h => hi (lt_of_mem_chords D h)), false_or]
    simp only [LinearChordDiagram.chords, Finset.mem_filter, Finset.mem_range,
      show (D.concat E).degree = D.degree + E.degree from rfl, concat_pair_add]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, by omega⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, by omega⟩

theorem restrict_concat_of (D E : LinearChordDiagram) {J J₁ J₂ : Finset ℕ}
    (h₁ : ∀ a < 2 * D.degree, a ∈ J ↔ a ∈ J₁) (h₂ : ∀ a, a + 2 * D.degree ∈ J ↔ a ∈ J₂) :
    (D.concat E).restrict J = (D.restrict J₁).concat (E.restrict J₂) := by
  have hdeg : 2 * (D.concat E).degree = 2 * D.degree + 2 * E.degree := by
    show 2 * (D.degree + E.degree) = _; omega
  have hP₁ : ∀ i < 2 * D.degree, (D.concat E).IsKept J i ↔ D.IsKept J₁ i := by
    intro i hi
    show (i < 2 * (D.concat E).degree ∧ min i ((D.concat E).pair i) ∈ J) ↔
      (i < 2 * D.degree ∧ min i (D.pair i) ∈ J₁)
    rw [concat_pair_lt D E hi, h₁ _ (lt_of_le_of_lt (min_le_left _ _) hi), hdeg]
    constructor
    · rintro ⟨-, h⟩
      exact ⟨hi, h⟩
    · rintro ⟨-, h⟩
      exact ⟨by omega, h⟩
  have hP₂ : ∀ j, (D.concat E).IsKept J (2 * D.degree + j) ↔ E.IsKept J₂ j := by
    intro j
    show (2 * D.degree + j < 2 * (D.concat E).degree ∧
      min (2 * D.degree + j) ((D.concat E).pair (2 * D.degree + j)) ∈ J) ↔
      (j < 2 * E.degree ∧ min j (E.pair j) ∈ J₂)
    rw [Nat.add_comm (2 * D.degree) j, concat_pair_add, min_add_add_right, h₂, hdeg]
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨by omega, h'⟩
    · rintro ⟨h, h'⟩
      exact ⟨by omega, h'⟩
  have hc₁ : ∀ m, m ≤ 2 * D.degree →
      Nat.count ((D.concat E).IsKept J) m = Nat.count (D.IsKept J₁) m := by
    intro m
    induction m with
    | zero => intro _; rw [Nat.count_zero, Nat.count_zero]
    | succ m ih =>
      intro hm
      rw [Nat.count_succ, Nat.count_succ, ih (by omega), if_congr (hP₁ m (by omega)) rfl rfl]
  have hc₂ : ∀ m, Nat.count ((D.concat E).IsKept J) (2 * D.degree + m) =
      Nat.count (D.IsKept J₁) (2 * D.degree) + Nat.count (E.IsKept J₂) m := by
    intro m
    induction m with
    | zero => rw [Nat.add_zero, Nat.count_zero, Nat.add_zero, hc₁ _ le_rfl]
    | succ m ih =>
      rw [← Nat.add_assoc, Nat.count_succ, ih, Nat.count_succ, Nat.add_assoc,
        if_congr (hP₂ m) rfl rfl]
  have dX := two_mul_degree_restrict D J₁
  have hN : Nat.count ((D.concat E).IsKept J) (2 * (D.concat E).degree) =
      Nat.count (D.IsKept J₁) (2 * D.degree) + Nat.count (E.IsKept J₂) (2 * E.degree) :=
    (congrArg (Nat.count ((D.concat E).IsKept J)) hdeg).trans (hc₂ _)
  have rX : ∀ k, (D.restrict J₁).pair k = if k < Nat.count (D.IsKept J₁) (2 * D.degree) then
      Nat.count (D.IsKept J₁) (D.pair (Nat.nth (D.IsKept J₁) k)) else k := fun _ => rfl
  have rY : ∀ k, (E.restrict J₂).pair k = if k < Nat.count (E.IsKept J₂) (2 * E.degree) then
      Nat.count (E.IsKept J₂) (E.pair (Nat.nth (E.IsKept J₂) k)) else k := fun _ => rfl
  refine ext_of_pair fun k => ?_
  show (if k < Nat.count ((D.concat E).IsKept J) (2 * (D.concat E).degree) then
      Nat.count ((D.concat E).IsKept J)
        ((D.concat E).pair (Nat.nth ((D.concat E).IsKept J) k)) else k) =
    (if k < 2 * (D.restrict J₁).degree then (D.restrict J₁).pair k
      else (E.restrict J₂).pair (k - 2 * (D.restrict J₁).degree) + 2 * (D.restrict J₁).degree)
  rw [dX, hN]
  by_cases hk :
      k < Nat.count (D.IsKept J₁) (2 * D.degree) + Nat.count (E.IsKept J₂) (2 * E.degree)
  · rw [if_pos hk]
    rw [← hN] at hk
    have hx : (D.concat E).IsKept J (Nat.nth ((D.concat E).IsKept J) k) :=
      Nat.nth_mem _ fun hf => hk.trans_le (Nat.count_le_card hf _)
    have hxc : Nat.count ((D.concat E).IsKept J) (Nat.nth ((D.concat E).IsKept J) k) = k :=
      Nat.count_nth fun hf => hk.trans_le (Nat.count_le_card hf _)
    by_cases hxd : Nat.nth ((D.concat E).IsKept J) k < 2 * D.degree
    · have hx₁ := (hP₁ _ hxd).1 hx
      have hkc : Nat.count (D.IsKept J₁) (Nat.nth ((D.concat E).IsKept J) k) = k :=
        (hc₁ _ hxd.le).symm.trans hxc
      have hk₁ : k < Nat.count (D.IsKept J₁) (2 * D.degree) :=
        hkc ▸ Nat.count_strict_mono hx₁ hxd
      have hnth : Nat.nth (D.IsKept J₁) k = Nat.nth ((D.concat E).IsKept J) k := by
        have := Nat.nth_count hx₁
        rwa [hkc] at this
      rw [if_pos hk₁, rX, if_pos hk₁, hnth, concat_pair_lt D E hxd, hc₁ _ (pair_lt D hxd).le]
    · obtain ⟨j, hj⟩ : ∃ j, Nat.nth ((D.concat E).IsKept J) k = 2 * D.degree + j :=
        ⟨Nat.nth ((D.concat E).IsKept J) k - 2 * D.degree, by omega⟩
      rw [hj] at hx hxc
      have hx₂ := (hP₂ j).1 hx
      rw [hc₂] at hxc
      have hk₂ : Nat.count (E.IsKept J₂) j < Nat.count (E.IsKept J₂) (2 * E.degree) :=
        Nat.count_strict_mono hx₂ hx₂.1
      have hkk : k - Nat.count (D.IsKept J₁) (2 * D.degree) = Nat.count (E.IsKept J₂) j := by
        omega
      rw [if_neg (show ¬ k < Nat.count (D.IsKept J₁) (2 * D.degree) by omega), rY, hkk,
        if_pos hk₂, Nat.nth_count hx₂, hj, Nat.add_comm (2 * D.degree) j, concat_pair_add,
        Nat.add_comm (E.pair j) (2 * D.degree), hc₂]
      omega
  · rw [if_neg hk, if_neg (show ¬ k < Nat.count (D.IsKept J₁) (2 * D.degree) by omega), rY,
      if_neg (show ¬ k - Nat.count (D.IsKept J₁) (2 * D.degree) <
        Nat.count (E.IsKept J₂) (2 * E.degree) by omega)]
    omega

section Inhabitant

open LinearChordDiagramAlgebra

theorem linMk_empty (R : Type*) [CommRing R] : mk R LinearChordDiagram.empty = 1 := by
  rw [mk, LinearChordDiagram.of_empty, map_one]

theorem linMk_concat (R : Type*) [CommRing R] (D E : LinearChordDiagram) :
    mk R (D.concat E) = mk R D * mk R E := by
  rw [mk, mk, mk, ← map_mul, ← LinearChordDiagram.of_concat]

theorem eq_empty_of_degree_zero {D : LinearChordDiagram} (hD : D.degree = 0) :
    D = LinearChordDiagram.empty :=
  ext_of_pair fun k => (D.pair_eq_self k).2 (by omega)

theorem linDiagramComul_concat (R : Type*) [CommRing R] (D E : LinearChordDiagram) :
    diagramComul R (D.concat E) = diagramComul R D * diagramComul R E := by
  rw [diagramComul, diagramComul, diagramComul, Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun p => p.1 ∪ p.2.image (· + 2 * D.degree))
    (fun J => (J.filter (· < 2 * D.degree), (J.filter (2 * D.degree ≤ ·)).image
      (· - 2 * D.degree))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨A, B⟩ hp
    rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp
    rw [Finset.mem_powerset, chords_concat]
    exact Finset.union_subset_union hp.1 (Finset.image_subset_image hp.2)
  · intro J hJ
    rw [Finset.mem_powerset, chords_concat] at hJ
    rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset]
    constructor
    · intro a ha
      rw [Finset.mem_filter] at ha
      rcases Finset.mem_union.1 (hJ ha.1) with h | h
      · exact h
      · exact absurd h (not_mem_image_add ha.2)
    · intro a ha
      rw [mem_shift] at ha
      rcases Finset.mem_union.1 (hJ ha) with h | h
      · exact absurd (lt_of_mem_chords D h) (by omega)
      · exact add_mem_image_add.1 h
  · rintro ⟨A, B⟩ hp
    rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp
    refine Prod.ext ?_ ?_
    · ext a
      rw [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨h | h, ha⟩
        · exact h
        · exact absurd h (not_mem_image_add ha)
      · intro h
        exact ⟨Or.inl h, lt_of_mem_chords D (hp.1 h)⟩
    · ext a
      rw [mem_shift, Finset.mem_union, add_mem_image_add]
      constructor
      · rintro (h | h)
        · exact absurd (lt_of_mem_chords D (hp.1 h)) (by omega)
        · exact h
      · exact Or.inr
  · intro J _
    ext a
    rw [Finset.mem_union, Finset.mem_filter]
    by_cases ha : a < 2 * D.degree
    · rw [iff_false_intro (not_mem_image_add ha), or_false]
      exact ⟨fun h => h.1, fun h => ⟨h, ha⟩⟩
    · obtain ⟨b, rfl⟩ : ∃ b, a = b + 2 * D.degree := ⟨a - 2 * D.degree, by omega⟩
      rw [add_mem_image_add, mem_shift]
      exact ⟨fun h => h.elim (fun h => h.1) id, fun h => Or.inr h⟩
  · rintro ⟨A, B⟩ hp
    rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp
    have hA : ∀ a ∈ A, a < 2 * D.degree := fun a ha => lt_of_mem_chords D (hp.1 ha)
    dsimp only
    rw [restrict_concat_of D E (J₁ := A) (J₂ := B), restrict_concat_of D E
      (J₁ := D.chords \ A) (J₂ := E.chords \ B), Algebra.TensorProduct.tmul_mul_tmul,
      linMk_concat, linMk_concat]
    · intro a ha
      rw [Finset.mem_sdiff, Finset.mem_sdiff, chords_concat, Finset.mem_union, Finset.mem_union,
        iff_false_intro (not_mem_image_add ha), iff_false_intro (not_mem_image_add ha),
        or_false, or_false]
    · intro a
      rw [Finset.mem_sdiff, Finset.mem_sdiff, chords_concat, Finset.mem_union, Finset.mem_union,
        add_mem_image_add, add_mem_image_add]
      constructor
      · rintro ⟨h | h, h'⟩
        · exact absurd (lt_of_mem_chords D h) (by omega)
        · exact ⟨h, fun hb => h' (Or.inr hb)⟩
      · rintro ⟨h, h'⟩
        refine ⟨Or.inr h, fun h'' => h''.elim (fun hb => ?_) h'⟩
        exact absurd (hA _ hb) (by omega)
    · intro a ha
      rw [Finset.mem_union, iff_false_intro (not_mem_image_add ha), or_false]
    · intro a
      rw [Finset.mem_union, add_mem_image_add]
      constructor
      · rintro (h | h)
        · exact absurd (hA _ h) (by omega)
        · exact h
      · exact Or.inr

theorem linDiagramComul_empty (R : Type*) [CommRing R] :
    diagramComul R LinearChordDiagram.empty = 1 ⊗ₜ 1 := by
  have he : LinearChordDiagram.empty.restrict ∅ = LinearChordDiagram.empty :=
    eq_empty_of_degree_zero (by
      rw [ChordDiagramBialgebraAgreement.degree_restrict _ (Finset.empty_subset _),
        Finset.card_empty])
  rw [diagramComul, show LinearChordDiagram.empty.chords = ∅ by decide, Finset.powerset_empty,
    Finset.sum_singleton, Finset.sdiff_empty, he, linMk_empty]

theorem lift_diagramComul_rel (R : Type*) [CommRing R] :
    ∀ ⦃x y⦄, LinearChordDiagram.Rel R x y →
      LinearChordDiagram.liftMul R (diagramComul R)
          (show diagramComul R LinearChordDiagram.empty = 1 by
            rw [linDiagramComul_empty, Algebra.TensorProduct.one_def])
          (linDiagramComul_concat R) x =
        LinearChordDiagram.liftMul R (diagramComul R)
          (show diagramComul R LinearChordDiagram.empty = 1 by
            rw [linDiagramComul_empty, Algebra.TensorProduct.one_def])
          (linDiagramComul_concat R) y := by
  intro x y h
  refine h.map_eq _ fun D₁ D₂ D₃ D₄ h => ?_
  simp only [LinearChordDiagram.liftMul_of]
  exact diagramComul_fourTerm R h

theorem linDiagramComul_theta (R : Type*) [CommRing R] :
    diagramComul R (LinearChordDiagram.isolatedChords 1) =
      mk R (LinearChordDiagram.isolatedChords 1) ⊗ₜ 1 +
        1 ⊗ₜ mk R (LinearChordDiagram.isolatedChords 1) := by
  have hc : (LinearChordDiagram.isolatedChords 1).chords = {0} := by decide
  have h0 : (LinearChordDiagram.isolatedChords 1).restrict ∅ = LinearChordDiagram.empty :=
    eq_empty_of_degree_zero (by
      rw [ChordDiagramBialgebraAgreement.degree_restrict _ (Finset.empty_subset _),
        Finset.card_empty])
  have h1 : (LinearChordDiagram.isolatedChords 1).restrict {0} =
      LinearChordDiagram.isolatedChords 1 := by
    rw [← hc]
    exact ChordDiagramBialgebraAgreement.restrict_chords _
  have hp : ({0} : Finset ℕ).powerset = {∅, {0}} := by decide
  have hs : ({0} : Finset ℕ) \ ∅ = {0} := by decide
  have hs' : ({0} : Finset ℕ) \ {0} = ∅ := by decide
  rw [diagramComul, hc, hp, Finset.sum_pair (by decide), hs, hs', h0, h1, linMk_empty, add_comm]

end Inhabitant

end LongChordCoproduct
