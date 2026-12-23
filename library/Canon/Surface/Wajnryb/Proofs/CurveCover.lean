/-
Injectivity through lifts of curves in a complex of systems of curves.
-/
import Canon.Combinatorics.WalkHomotopy
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.Group

/-!
# Lifts of curves over a complex of systems

Let `φ : G →* M`, let `M` act on curves and on the vertices of a complex, each vertex a system of
curves, and let `W ≤ G` map injectively onto the stabiliser of a curve `c₀`.  The cosets of `W`
are lifts of curves; two are neighbours when they are a translate of `W, q W`, where `q` moves
`c₀` to another member of a system.  If a neighbour over a given curve is unique, the triangles of
neighbours close, neighbouring vertices share a curve and every cell has a curve common to all
its vertices, then a lift of a system is determined by any one of its members and is transported
along walks, depending only on their homotopy class.  On a simply connected complex this gives an
equivariant choice of lifts, so `φ` is injective.

## Main definitions

* `CurveCover.Data`: the hypotheses.
* `CurveCover.IsKept`: the translation carries the base lift to the transported one.

## Main results

* `CurveCover.Data.injective`
-/

namespace CurveCover

variable {G M C V : Type*} [Group G] [Group M] [MulAction M C] [MulAction M V]

/-- The hypotheses on the vertex group, the swap `q` and the element `w` moving the second curve
to the third. -/
structure Data (φ : G →* M) (Gr : SimpleGraph V) (members : V → Set C) (c₀ : C) (v₀ : V)
    (W : Subgroup G) (q w : G) : Prop where
  /-- The action preserves adjacency. -/
  adj_smul : ∀ (a : M) s t, Gr.Adj s t → Gr.Adj (a • s) (a • t)
  /-- The action on systems is that on their members. -/
  mem_smul : ∀ (a : M) s c, c ∈ members s → a • c ∈ members (a • s)
  /-- The base curve lies in the base system. -/
  base_mem : c₀ ∈ members v₀
  /-- The vertex group fixes the curve. -/
  fixes : ∀ u ∈ W, φ u • c₀ = c₀
  /-- It maps injectively. -/
  eq_one : ∀ u ∈ W, φ u = 1 → u = 1
  /-- It maps onto the stabiliser. -/
  surj : ∀ a : M, a • c₀ = c₀ → ∃ u ∈ W, φ u = a
  /-- The swap can be reversed. -/
  sq_mem : q * q ∈ W
  /-- The element fixing the curve. -/
  w_mem : w ∈ W
  /-- The triangle of neighbours closes. -/
  triangle : (w * q)⁻¹ * (q * w * q) ∈ W
  /-- The elements fixing two neighbours agree with the swap. -/
  pair : ∀ u ∈ W, φ u • φ q • c₀ = φ q • c₀ → q⁻¹ * u * q ∈ W
  /-- Two members of a system are a translate of the two standard curves. -/
  exists_pair : ∀ s a b, a ∈ members s → b ∈ members s → a ≠ b →
    ∃ g, φ g • c₀ = a ∧ φ (g * q) • c₀ = b
  /-- Three members of a system are a translate of the three standard curves. -/
  exists_triple : ∀ s a b c, a ∈ members s → b ∈ members s → c ∈ members s → a ≠ b → a ≠ c →
    b ≠ c → ∃ g, φ g • c₀ = a ∧ φ (g * q) • c₀ = b ∧ φ (g * w * q) • c₀ = c
  /-- The swap moves the curve. -/
  swap_ne : φ q • c₀ ≠ c₀
  /-- Adjacent systems share a member. -/
  shared : ∀ s t, Gr.Adj s t → ∃ a ∈ members s, a ∈ members t

variable {φ : G →* M} {Gr : SimpleGraph V} {members : V → Set C} {c₀ : C} {v₀ : V}
  {W : Subgroup G} {q w : G}

/-- Two lifts are neighbours when they are a translate of `W, q W`. -/
def Near (q : G) (x y : G ⧸ W) : Prop := ∃ g : G, x = g ∧ y = (g * q : G)

/-- A lift of a system: a lift of each member, any two of them neighbours. -/
def IsLift (φ : G →* M) (members : V → Set C) (c₀ : C) (q : G) (s : V) (f : C → G ⧸ W) : Prop :=
  ∀ a ∈ members s, (∃ g : G, f a = g ∧ φ g • c₀ = a) ∧
    ∀ b ∈ members s, a ≠ b → Near q (f a) (f b)

/-- Transport of a lift along a walk: consecutive lifts agree at a shared member. -/
def Transports (φ : G →* M) (members : V → Set C) (c₀ : C) (q : G) :
    ∀ {s t : V}, Gr.Walk s t → (C → G ⧸ W) → (C → G ⧸ W) → Prop
  | s, _, .nil, f, f' => Set.EqOn f f' (members s)
  | s, _, .cons (v := r) _ p, f, f' => ∃ f₁, IsLift φ members c₀ q r f₁ ∧
      (∃ a ∈ members s, a ∈ members r ∧ f a = f₁ a) ∧ Transports φ members c₀ q p f₁ f'

/-- The translate of a lift by an element. -/
def translate (φ : G →* M) (g : G) (f : C → G ⧸ W) (a : C) : G ⧸ W := g • f ((φ g)⁻¹ • a)

namespace Data

variable (D : Data φ Gr members c₀ v₀ W q w)
include D

/-- Lifts in one coset stand over one curve. -/
theorem smul_eq_of_mk_eq {g g' : G} (h : (g : G ⧸ W) = g') : φ g' • c₀ = φ g • c₀ := by
  rw [show g' = g * (g⁻¹ * g') by group, map_mul, mul_smul, D.fixes _ (QuotientGroup.eq.1 h)]

/-- A neighbour over a given curve is unique. -/
theorem near_unique {x y y' : G ⧸ W} (h : Near q x y) (h' : Near q x y') {g g' : G}
    (hy : y = g) (hy' : y' = g') (he : φ g • c₀ = φ g' • c₀) : y = y' := by
  obtain ⟨k, rfl, hk⟩ := h
  obtain ⟨k', hkk, hk'⟩ := h'
  have hu : k⁻¹ * k' ∈ W := QuotientGroup.eq.1 hkk
  have h1 := D.smul_eq_of_mk_eq (hy.symm.trans hk)
  have h2 := D.smul_eq_of_mk_eq (hy'.symm.trans hk')
  have hfix : φ (k⁻¹ * k') • φ q • c₀ = φ q • c₀ := by
    rw [← h1, ← h2, map_mul, map_mul, mul_smul, mul_smul] at he
    rw [map_mul, mul_smul, map_inv, inv_smul_eq_iff, he]
  rw [hk, hk', QuotientGroup.eq, show (k * q)⁻¹ * (k' * q) = q⁻¹ * (k⁻¹ * k') * q by group]
  exact D.pair _ hu hfix

/-- Neighbours are symmetric. -/
theorem near_symm {x y : G ⧸ W} (h : Near q x y) : Near q y x := by
  obtain ⟨g, rfl, rfl⟩ := h
  refine ⟨g * q, rfl, QuotientGroup.eq.2 ?_⟩
  rw [show g⁻¹ * (g * q * q) = q * q by group]
  exact D.sq_mem

/-- A lift over the first curve is carried by an element that carries the standard pair. -/
theorem exists_rep {g g₁ : G} (he : φ g • c₀ = φ g₁ • c₀) :
    ∃ g' : G, (g' : G ⧸ W) = g ∧ φ g' = φ g₁ := by
  obtain ⟨u, hu, hφ⟩ := D.surj ((φ g)⁻¹ * φ g₁) (by rw [mul_smul, ← he, inv_smul_smul])
  exact ⟨g * u, QuotientGroup.eq.2 (by simpa using W.inv_mem hu),
    by rw [map_mul, hφ, mul_inv_cancel_left]⟩

/-- Every member of a system has a neighbour over every other. -/
theorem exists_near {s : V} {a b : C} (ha : a ∈ members s) (hb : b ∈ members s) (hab : a ≠ b)
    {g : G} (hg : φ g • c₀ = a) : ∃ k : G, Near q (g : G ⧸ W) k ∧ φ k • c₀ = b := by
  obtain ⟨g₁, h1, h2⟩ := D.exists_pair s a b ha hb hab
  obtain ⟨g', hg', hφ⟩ := D.exists_rep (hg.trans h1.symm)
  refine ⟨g' * q, ⟨g', hg'.symm, rfl⟩, ?_⟩
  rw [map_mul, hφ, ← map_mul, h2]

/-- The neighbours over two members of one over a third are neighbours. -/
theorem near_triangle {s : V} {a b c : C} (ha : a ∈ members s) (hb : b ∈ members s)
    (hc : c ∈ members s) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {g k m : G}
    (hg : φ g • c₀ = a) (hk : φ k • c₀ = b) (hm : φ m • c₀ = c)
    (h1 : Near q (g : G ⧸ W) k) (h2 : Near q (g : G ⧸ W) m) : Near q (k : G ⧸ W) m := by
  obtain ⟨g₁, e1, e2, e3⟩ := D.exists_triple s a b c ha hb hc hab hac hbc
  obtain ⟨g', hg', hφ⟩ := D.exists_rep (hg.trans e1.symm)
  have hy : (k : G ⧸ W) = (g' * q : G) := D.near_unique h1 ⟨g', hg'.symm, rfl⟩ rfl rfl
    (by rw [hk, map_mul, hφ, ← map_mul, e2])
  have hgw : (g : G ⧸ W) = (g' * w : G) :=
    hg'.symm.trans (QuotientGroup.eq.2 (by simpa using D.w_mem))
  have hz : (m : G ⧸ W) = (g' * w * q : G) := D.near_unique h2 ⟨g' * w, hgw, rfl⟩ rfl rfl
    (by rw [hm, map_mul, map_mul, hφ, ← map_mul, ← map_mul, e3])
  refine ⟨g' * q * w, ?_, ?_⟩
  · rw [hy, QuotientGroup.eq, show (g' * q)⁻¹ * (g' * q * w) = w by group]
    exact D.w_mem
  · rw [hz, QuotientGroup.eq,
      show (g' * w * q)⁻¹ * (g' * q * w * q) = (w * q)⁻¹ * (q * w * q) by group]
    exact D.triangle

/-- Every lift of a member extends to a lift of the system. -/
theorem exists_lift {s : V} {a : C} (ha : a ∈ members s) {g : G} (hg : φ g • c₀ = a) :
    ∃ f, IsLift φ members c₀ q s f ∧ f a = (g : G ⧸ W) := by
  classical
  have h : ∀ b, ∃ k : G, (b = a → k = g) ∧
      (b ∈ members s → φ k • c₀ = b ∧ (b ≠ a → Near q (g : G ⧸ W) k)) := by
    intro b
    by_cases hb : b ∈ members s ∧ b ≠ a
    · obtain ⟨k, hk, hkb⟩ := D.exists_near ha hb.1 (Ne.symm hb.2) hg
      exact ⟨k, fun h => absurd h hb.2, fun _ => ⟨hkb, fun _ => hk⟩⟩
    · refine ⟨g, fun _ => rfl, fun hbs => ?_⟩
      obtain rfl : b = a := by_contra fun h => hb ⟨hbs, h⟩
      exact ⟨hg, fun h => absurd rfl h⟩
  choose k hka hk using h
  refine ⟨fun b => (k b : G ⧸ W), fun b hb => ⟨⟨k b, rfl, (hk b hb).1⟩, fun c hc hbc => ?_⟩,
    congrArg _ (hka a rfl)⟩
  rcases eq_or_ne b a with rfl | hba
  · simpa [hka b rfl] using (hk c hc).2 (Ne.symm hbc)
  rcases eq_or_ne c a with rfl | hca
  · simpa [hka c rfl] using D.near_symm ((hk b hb).2 hba)
  exact D.near_triangle ha hb hc (Ne.symm hba) (Ne.symm hca) hbc hg (hk b hb).1 (hk c hc).1
    ((hk b hb).2 hba) ((hk c hc).2 hca)

/-- A lift is determined by one member. -/
theorem lift_unique {s : V} {a : C} (ha : a ∈ members s) {f f' : C → G ⧸ W}
    (hf : IsLift φ members c₀ q s f) (hf' : IsLift φ members c₀ q s f') (he : f a = f' a) :
    Set.EqOn f f' (members s) := by
  intro b hb
  rcases eq_or_ne a b with rfl | hab
  · exact he
  obtain ⟨g, hg, hgb⟩ := (hf b hb).1
  obtain ⟨g', hg', hgb'⟩ := (hf' b hb).1
  exact D.near_unique ((hf a ha).2 b hb hab) (he ▸ (hf' a ha).2 b hb hab) hg hg'
    (hgb.trans hgb'.symm)

/-- A lift is transported along every walk. -/
theorem exists_transports : ∀ {s t : V} (p : Gr.Walk s t) {f : C → G ⧸ W},
    IsLift φ members c₀ q s f →
      ∃ f', IsLift φ members c₀ q t f' ∧ Transports φ members c₀ q p f f'
  | _, _, .nil, f, hf => ⟨f, hf, fun _ _ => rfl⟩
  | _, _, .cons hadj p, f, hf => by
    obtain ⟨a, ha, ha'⟩ := D.shared _ _ hadj
    obtain ⟨g, hg, hga⟩ := (hf a ha).1
    obtain ⟨f₁, hf₁, hfa⟩ := D.exists_lift ha' hga
    obtain ⟨f', hf', hp⟩ := exists_transports p hf₁
    exact ⟨f', hf', f₁, hf₁, ⟨a, ha, ha', hg.trans hfa.symm⟩, hp⟩

omit D [MulAction M V] in
/-- Transport depends only on the values at the members of the start. -/
theorem transports_congr {s t : V} (p : Gr.Walk s t) {f f₂ f' : C → G ⧸ W}
    (he : Set.EqOn f f₂ (members s)) (h : Transports φ members c₀ q p f f') :
    Transports φ members c₀ q p f₂ f' := by
  cases p with
  | nil => exact fun a ha => (he ha).symm.trans (h ha)
  | cons hadj p =>
    obtain ⟨f₁, hf₁, ⟨a, ha, ha', hfa⟩, h⟩ := h
    exact ⟨f₁, hf₁, ⟨a, ha, ha', (he ha).symm.trans hfa⟩, h⟩

omit D [MulAction M V] in
/-- Transport depends only on the values at the members of the end. -/
theorem transports_congr_right : ∀ {s t : V} (p : Gr.Walk s t) {f f' f₂ : C → G ⧸ W},
    Transports φ members c₀ q p f f' → Set.EqOn f' f₂ (members t) →
      Transports φ members c₀ q p f f₂
  | _, _, .nil, _, _, _, h, he => fun a ha => (h ha).trans (he ha)
  | _, _, .cons _ p, _, _, _, h, he => by
    obtain ⟨f₁, hf₁, ha, h⟩ := h
    exact ⟨f₁, hf₁, ha, transports_congr_right p h he⟩

/-- Transport is single valued. -/
theorem transports_unique : ∀ {s t : V} (p : Gr.Walk s t) {f f' f'' : C → G ⧸ W},
    IsLift φ members c₀ q s f → Transports φ members c₀ q p f f' →
      Transports φ members c₀ q p f f'' → Set.EqOn f' f'' (members t)
  | _, _, .nil, _, _, _, _, h, h' => fun a ha => (h ha).symm.trans (h' ha)
  | s, _, .cons (v := r) _ p, f, f', f'', hf, h, h' => by
    obtain ⟨f₁, hf₁, ⟨a, ha, har, hfa⟩, h⟩ := h
    obtain ⟨f₂, hf₂, ⟨b, hb, hbr, hfb⟩, h'⟩ := h'
    have key : f b = f₁ b := by
      rcases eq_or_ne a b with rfl | hab
      · exact hfa
      obtain ⟨g, hg, hgb⟩ := (hf b hb).1
      obtain ⟨g', hg', hgb'⟩ := (hf₁ b hbr).1
      exact D.near_unique ((hf a ha).2 b hb hab) (hfa ▸ (hf₁ a har).2 b hbr hab) hg hg'
        (hgb.trans hgb'.symm)
    exact transports_unique p hf₁ h
      (transports_congr p (D.lift_unique hbr hf₂ hf₁ (hfb.symm.trans key)) h')

omit D [MulAction M V] in
/-- Transport along a composite walk. -/
theorem transports_append : ∀ {s t u : V} (p : Gr.Walk s t) (p' : Gr.Walk t u)
    {f f' f'' : C → G ⧸ W},
    Transports φ members c₀ q p f f' → Transports φ members c₀ q p' f' f'' →
      Transports φ members c₀ q (p.append p') f f''
  | _, _, _, .nil, p', _, _, _, h, h' => transports_congr p' (fun a ha => (h ha).symm) h'
  | _, _, _, .cons _ p, p', _, _, _, h, h' => by
    obtain ⟨f₁, hf₁, ha, h⟩ := h
    exact ⟨f₁, hf₁, ha, transports_append p p' h h'⟩

/-- Transport back along a walk returns the lift. -/
theorem transports_reverse : ∀ {s t : V} (p : Gr.Walk s t) {f f' : C → G ⧸ W},
    IsLift φ members c₀ q s f → Transports φ members c₀ q p f f' →
      Transports φ members c₀ q p.reverse f' f
  | _, _, .nil, _, _, _, h => fun a ha => (h ha).symm
  | _, _, .cons hadj p, f, f', hf, h => by
    obtain ⟨f₁, hf₁, ⟨a, ha, har, hfa⟩, h⟩ := h
    rw [SimpleGraph.Walk.reverse_cons]
    exact transports_append _ _ (transports_reverse p hf₁ h)
      ⟨f, hf, ⟨a, har, ha, hfa.symm⟩, fun _ _ => rfl⟩

omit D [MulAction M V] in
/-- Transport does not see a renaming of the end. -/
theorem transports_copy {s t t' : V} (p : Gr.Walk s t) (h : t = t') {f f' : C → G ⧸ W} :
    Transports φ members c₀ q (p.copy rfl h) f f' ↔ Transports φ members c₀ q p f f' := by
  subst h
  rfl

omit D [MulAction M V] in
/-- Transport does not see a renaming of the start. -/
theorem transports_copy_left {s s' t : V} (p : Gr.Walk s t) (h : s = s') {f f' : C → G ⧸ W} :
    Transports φ members c₀ q (p.copy h rfl) f f' ↔ Transports φ members c₀ q p f f' := by
  subst h
  rfl

/-- Along a walk whose vertices share a member the lift keeps its value there. -/
theorem transports_eq_of_mem : ∀ {s t : V} (p : Gr.Walk s t) {f f' : C → G ⧸ W},
    IsLift φ members c₀ q s f → Transports φ members c₀ q p f f' →
      ∀ {a : C}, (∀ x ∈ p.support, a ∈ members x) → f' a = f a
  | _, _, .nil, _, _, _, h, a, ha => (h (ha _ (by simp))).symm
  | s, _, .cons (v := r) _ p, f, f', hf, h, a, ha => by
    obtain ⟨f₁, hf₁, ⟨b, hb, hbr, hfb⟩, h⟩ := h
    rw [transports_eq_of_mem p hf₁ h fun x hx => ha x (by simp [hx])]
    rcases eq_or_ne b a with rfl | hba
    · exact hfb.symm
    obtain ⟨g, hg, hga⟩ := (hf a (ha s (by simp))).1
    obtain ⟨g', hg', hga'⟩ := (hf₁ a (ha r (by simp))).1
    exact (D.near_unique ((hf b hb).2 a (ha s (by simp)) hba)
      (hfb ▸ (hf₁ b hbr).2 a (ha r (by simp)) hba) hg hg' (hga.trans hga'.symm)).symm

/-- A cell with a common member transports every lift to itself. -/
theorem transports_self {s : V} (c : Gr.Walk s s) {a : C} (ha : ∀ x ∈ c.support, a ∈ members x)
    {f : C → G ⧸ W} (hf : IsLift φ members c₀ q s f) : Transports φ members c₀ q c f f := by
  obtain ⟨f', hf', h⟩ := D.exists_transports c hf
  have he := D.lift_unique (ha _ c.start_mem_support) hf' hf (D.transports_eq_of_mem c hf h ha)
  obtain ⟨f'', hf'', h'⟩ := D.exists_transports (.nil : Gr.Walk s s) hf'
  have := transports_append c (.nil : Gr.Walk s s) h (fun x hx => he hx)
  simpa using this

/-- Homotopic walks transport alike. -/
theorem transports_iff {F : ∀ u, Set (Gr.Walk u u)}
    (hF : ∀ u, ∀ c ∈ F u, ∃ a, ∀ x ∈ c.support, a ∈ members x) {s t : V} {p p' : Gr.Walk s t}
    (h : SimpleGraph.WalkHomotopic F p p') :
    ∀ {f f' : C → G ⧸ W}, IsLift φ members c₀ q s f →
      (Transports φ members c₀ q p f f' ↔ Transports φ members c₀ q p' f f') := by
  have remove : ∀ {s a t : V} (p : Gr.Walk s a) (c : Gr.Walk a a) (p' : Gr.Walk a t)
      {f f' : C → G ⧸ W}, IsLift φ members c₀ q s f →
      (∀ {e : C → G ⧸ W}, IsLift φ members c₀ q a e → Transports φ members c₀ q c e e) →
      (Transports φ members c₀ q (p.append (c.append p')) f f' ↔
        Transports φ members c₀ q (p.append p') f f') := by
    intro s a t p c p' f f' hf hc
    obtain ⟨e, he, hp⟩ := D.exists_transports p hf
    obtain ⟨e', he', hp'⟩ := D.exists_transports p' he
    have h1 := transports_append p _ hp (transports_append c p' (hc he) hp')
    have h2 := transports_append p p' hp hp'
    constructor
    · intro h
      exact transports_congr_right _ h2 (D.transports_unique _ hf h1 h)
    · intro h
      exact transports_congr_right _ h1 (D.transports_unique _ hf h2 h)
  induction h with
  | refl => exact fun _ => Iff.rfl
  | symm _ ih => exact fun hf => (ih hf).symm
  | trans _ _ ih ih' => exact fun hf => (ih hf).trans (ih' hf)
  | @backtrack a b t p h p' =>
    intro f f' hf
    refine remove p (.cons h (.cons h.symm .nil)) p' hf fun {e} he => ?_
    obtain ⟨c, hc, hc'⟩ := D.shared _ _ h
    exact D.transports_self _ (a := c) (by simp [hc, hc']) he
  | cell p hc p' =>
    intro f f' hf
    obtain ⟨a, ha⟩ := hF _ _ hc
    exact remove p _ p' hf fun {e} he => D.transports_self _ ha he

/-- The translate of a lift is a lift of the translated system. -/
theorem isLift_translate (g : G) {s : V} {f : C → G ⧸ W} (hf : IsLift φ members c₀ q s f) :
    IsLift φ members c₀ q (φ g • s) (translate φ g f) := by
  intro a ha
  have hback : ∀ b ∈ members (φ g • s), (φ g)⁻¹ • b ∈ members s := fun b hb => by
    have := D.mem_smul (φ g)⁻¹ _ b hb
    rwa [inv_smul_smul] at this
  obtain ⟨k, hk, hka⟩ := (hf _ (hback a ha)).1
  refine ⟨⟨g * k, ?_, by rw [map_mul, mul_smul, hka, smul_inv_smul]⟩, fun b hb hab => ?_⟩
  · rw [translate, hk, MulAction.Quotient.smul_mk, smul_eq_mul]
  · obtain ⟨m, h1, h2⟩ := (hf _ (hback a ha)).2 _ (hback b hb)
      fun h => hab (MulAction.injective (φ g)⁻¹ h)
    exact ⟨g * m, by rw [translate, h1, MulAction.Quotient.smul_mk, smul_eq_mul],
      by rw [translate, h2, MulAction.Quotient.smul_mk, smul_eq_mul, mul_assoc]⟩

/-- Transport commutes with translation. -/
theorem transports_translate (g : G) : ∀ {s t : V} (p : Gr.Walk s t) {f f' : C → G ⧸ W},
    Transports φ members c₀ q p f f' → ∃ p' : Gr.Walk (φ g • s) (φ g • t),
      Transports φ members c₀ q p' (translate φ g f) (translate φ g f')
  | s, _, .nil, f, f', h => ⟨.nil, fun a ha => by
      have := D.mem_smul (φ g)⁻¹ _ a ha
      rw [inv_smul_smul] at this
      rw [translate, translate, h this]⟩
  | s, _, .cons (v := r) hadj p, f, f', h => by
    obtain ⟨f₁, hf₁, ⟨a, ha, har, hfa⟩, h⟩ := h
    obtain ⟨p', hp'⟩ := transports_translate g p h
    refine ⟨.cons (D.adj_smul _ _ _ hadj) p', translate φ g f₁, D.isLift_translate g hf₁,
      ⟨φ g • a, D.mem_smul _ _ _ ha, D.mem_smul _ _ _ har, ?_⟩, hp'⟩
    rw [translate, translate, inv_smul_smul, hfa]

end Data

/-- An element is *kept* when its translate of each base lift is a transport of that lift. -/
def IsKept (φ : G →* M) (Gr : SimpleGraph V) (members : V → Set C) (c₀ : C) (v₀ : V) (q : G)
    (f₀ : C → G ⧸ W) (g : G) : Prop :=
  ∃ p : Gr.Walk v₀ (φ g • v₀), Transports φ members c₀ q p f₀ (translate φ g f₀)

namespace Data

variable (D : Data φ Gr members c₀ v₀ W q w) {f₀ : C → G ⧸ W}
include D

/-- An element of the vertex group is kept if a walk through systems with the base curve joins
the base system to its translate. -/
theorem isKept_of_walk (hf₀ : IsLift φ members c₀ q v₀ f₀) (h₀ : f₀ c₀ = ((1 : G) : G ⧸ W))
    {u : G} (hu : u ∈ W) (p : Gr.Walk v₀ (φ u • v₀)) (hp : ∀ x ∈ p.support, c₀ ∈ members x) :
    IsKept φ Gr members c₀ v₀ q f₀ u := by
  obtain ⟨f', hf', h⟩ := D.exists_transports p hf₀
  have h1 : translate φ u f₀ c₀ = f' c₀ := by
    rw [D.transports_eq_of_mem p hf₀ h hp, translate,
      show (φ u)⁻¹ • c₀ = c₀ from inv_smul_eq_iff.2 (D.fixes u hu).symm, h₀,
      MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, QuotientGroup.eq]
    simpa using W.inv_mem hu
  exact ⟨p, transports_congr_right p h
    (D.lift_unique (hp _ p.end_mem_support) hf' (D.isLift_translate u hf₀) h1.symm)⟩

/-- The swap is kept if it fixes the base system. -/
theorem isKept_swap (hf₀ : IsLift φ members c₀ q v₀ f₀) (h₀ : f₀ c₀ = ((1 : G) : G ⧸ W))
    (hq : φ q • v₀ = v₀) : IsKept φ Gr members c₀ v₀ q f₀ q := by
  have hmem : φ q • c₀ ∈ members v₀ := hq ▸ D.mem_smul _ _ _ D.base_mem
  refine ⟨SimpleGraph.Walk.nil.copy rfl hq.symm, (transports_copy _ _).2 ?_⟩
  have key : Set.EqOn f₀ (translate φ q f₀) (members v₀) := by
    refine D.lift_unique hmem hf₀ (fun a ha => hq ▸ ?_) ?_
    · exact D.isLift_translate q hf₀ a (by rw [hq]; exact ha)
    · obtain ⟨k, hk, hka⟩ := (hf₀ _ hmem).1
      have hn : Near q (f₀ c₀) (f₀ (φ q • c₀)) :=
        (hf₀ _ D.base_mem).2 _ hmem D.swap_ne.symm
      have ht : translate φ q f₀ (φ q • c₀) = ((q : G) : G ⧸ W) := by
        rw [translate, inv_smul_smul, h₀, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
      rw [ht]
      exact D.near_unique hn ⟨1, h₀, by rw [one_mul]⟩ hk rfl hka
  exact key

/-- Kept elements form a subgroup containing what generates. -/
theorem forall_isKept (hf₀ : IsLift φ members c₀ q v₀ f₀) {S : Set G}
    (hS : Subgroup.closure S = ⊤) (hk : ∀ g ∈ S, IsKept φ Gr members c₀ v₀ q f₀ g) (g : G) :
    IsKept φ Gr members c₀ v₀ q f₀ g := by
  have htr : ∀ a b : G, translate (W := W) φ (a * b) f₀ = translate φ a (translate φ b f₀) :=
    fun a b => by funext c; simp [translate, mul_smul]
  have h1 : translate (W := W) φ 1 f₀ = f₀ := by funext c; simp [translate]
  have hmem : g ∈ Subgroup.closure S := hS ▸ Subgroup.mem_top g
  induction hmem using Subgroup.closure_induction with
  | mem x hx => exact hk x hx
  | one =>
    refine ⟨SimpleGraph.Walk.nil.copy rfl (by simp), (transports_copy _ _).2 ?_⟩
    rw [h1]
    exact fun _ _ => rfl
  | mul a b _ _ ha hb =>
    obtain ⟨p, hp⟩ := ha
    obtain ⟨p', hp'⟩ := hb
    obtain ⟨p'', hp''⟩ := D.transports_translate a p' hp'
    refine ⟨(p.append p'').copy rfl (by rw [map_mul, mul_smul]), (transports_copy _ _).2 ?_⟩
    rw [htr]
    exact transports_append p p'' hp hp''
  | inv a _ ha =>
    obtain ⟨p, hp⟩ := ha
    obtain ⟨p', hp'⟩ := D.transports_translate a⁻¹ p.reverse (D.transports_reverse p hf₀ hp)
    rw [← htr, inv_mul_cancel, h1] at hp'
    exact ⟨p'.copy (by rw [map_inv, inv_smul_smul]) rfl, (transports_copy_left _ _).2 hp'⟩

/-- **Injectivity.** If the kept elements generate, each cell has a common member and the complex
is simply connected, the homomorphism is injective. -/
theorem injective {F : ∀ u, Set (Gr.Walk u u)} (hsc : Gr.IsSimplyConnectedWith F)
    (hF : ∀ u, ∀ c ∈ F u, ∃ a, ∀ x ∈ c.support, a ∈ members x)
    (hgen : ∀ f₀ : C → G ⧸ W, IsLift φ members c₀ q v₀ f₀ → f₀ c₀ = ((1 : G) : G ⧸ W) →
      ∃ S : Set G, Subgroup.closure S = ⊤ ∧ ∀ g ∈ S, IsKept φ Gr members c₀ v₀ q f₀ g) :
    Function.Injective φ := by
  refine (injective_iff_map_eq_one φ).2 fun g hg => ?_
  obtain ⟨f₀, hf₀, h₀⟩ := D.exists_lift D.base_mem (g := 1) (by simp)
  obtain ⟨S, hS, hk⟩ := hgen f₀ hf₀ h₀
  obtain ⟨p, hp⟩ := D.forall_isKept hf₀ hS hk g
  have hv : φ g • v₀ = v₀ := by rw [hg, one_smul]
  have hnull : Set.EqOn f₀ (translate φ g f₀) (members v₀) :=
    (D.transports_iff hF (hsc.2 _ (p.copy rfl hv)) hf₀).1 ((transports_copy p hv).2 hp)
  have h1 := hnull D.base_mem
  rw [h₀, translate, hg, inv_one, one_smul, h₀, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one,
    QuotientGroup.eq, inv_one, one_mul] at h1
  exact D.eq_one g h1 hg

end Data

end CurveCover
