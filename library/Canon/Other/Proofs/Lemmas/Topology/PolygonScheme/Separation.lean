import Canon.Other.Proofs.Lemmas.Topology.PolygonScheme.Separated
import Canon.Other.Proofs.Lemmas.Topology.PolygonScheme.Split
import Canon.Other.Proofs.Lemmas.Topology.PolygonScheme.Words

/-!
# Sliding the ends of glued sides apart

When a glued side follows another at a corner reached from a side glued to none, the end of the
arc can be slid into that side: in the words this puts a new free side between the two. Done at
all such corners, in the order in which they are reached, it gives a scheme of the same space in
which no two glued sides follow one another, and the ends of glued sides can be kept off any
finitely many points.

## Main definitions

* `Canon.PolygonScheme.IsPresentation`: a space with a boundary as the realisation of a scheme;
* `Canon.PolygonScheme.IsBad`, `Canon.PolygonScheme.Chain`: the corners to be slid and their order.

## Main results

* `Canon.PolygonScheme.exists_separated_presentation`
-/

noncomputable section

open Set Metric

namespace Canon.PolygonScheme

variable {ι ι' α α' X : Type*} [TopologicalSpace X]

/-- The space `X` with boundary `B` is the realisation of the scheme, the free sides making up
the boundary, and the ends of glued sides are off `Y`. -/
structure IsPresentation (P : PolygonScheme ι α PUnit.{1}) (Φ : P.Realisation ≃ₜ X) (B Y : Set X) :
    Prop where
  simple : P.IsSimple
  boundary : ∀ p, Φ p ∈ B ↔ P.IsFreePoint p
  avoid : ∀ a s p, P.IsGlued a → s = 0 ∨ s = 1 → P.IsSidePoint a s p → Φ p ∉ Y

/-- A glued side followed by a glued side. -/
def IsBad (P : PolygonScheme ι α PUnit.{1}) (a : α × Bool) : Prop :=
  P.IsGlued a ∧ ∃ b, P.Follows a b ∧ P.IsGlued b

/-- The corner after `y` has to be slid before the one after `x`. -/
def Chain (P : PolygonScheme ι α PUnit.{1}) (y x : α × Bool) : Prop :=
  P.IsBad y ∧ P.IsBad x ∧ P.Follows y (flipSide x)

/-- Two schemes with the same polygons read from other corners, the sides renamed. -/
theorem exists_iso_of_isRotated {P : PolygonScheme ι α PUnit.{1}}
    {Q : PolygonScheme ι' α' PUnit.{1}} (e : ι ≃ ι') (τ : α × Bool → α' × Bool)
    (hτ : ∀ a, τ (flipSide a) = flipSide (τ a)) (hτi : Function.Injective τ)
    (hne : ∀ i, P.word i ≠ []) (hword : ∀ i, (P.word i).map τ ~r Q.word (e i)) :
    ∃ E : Iso P Q, ∀ a, Keeps E a (τ a) id := by
  choose r hr using hword
  obtain ⟨E, hE⟩ := exists_iso_of_sides e τ hτ hτi (fun _ => 1) r (fun _ => id) hne
    (fun i => by rw [List.map_rotate]; exact (hr i).symm)
    (fun _ => ⟨continuousOn_id, strictMonoOn_id, rfl, rfl⟩) (fun _ _ _ _ _ _ _ _ _ => rfl)
    fun _ _ _ _ _ _ _ => Subsingleton.elim _ _
  exact ⟨E, fun a => keeps_of_carries fun i k hk =>
    let ⟨k', h, h'⟩ := hE i k a hk
    ⟨_, k', _, h, h'⟩⟩

/-- The inner points of a free side are different points of the realisation. -/
theorem IsSimple.injOn_freeSide {P : PolygonScheme ι α PUnit.{1}} (hP : P.IsSimple) {i : ι} {k : ℕ}
    {r : α × Bool} (hk : P.IsSide i k r) (hr : ¬P.IsGlued r) :
    InjOn (fun s : ℝ => P.pt 1 i (polygonPoint (P.word i).length (k + s))) (Ioo 0 1) := by
  intro s hs t ht h
  have hn : (P.word i).length ≠ 0 := by have := hP.two_le i; omega
  have key : ∀ {l : ℕ} {u v : ℝ}, l < (P.word i).length → u ∈ Ioo (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 →
      polygonPoint (P.word i).length (k + u) = polygonPoint (P.word i).length (l + v) → k = l ∧
        u = v := by
    intro l u v hl hu hv he
    have hkl := (List.getElem?_eq_some_iff.1 hk).1
    obtain ⟨m, hm⟩ := (polygonPoint_eq_polygonPoint_iff hn).1 he
    obtain ⟨c, hc⟩ : ∃ c : ℤ, c = (l : ℤ) - k + m * (P.word i).length := ⟨_, rfl⟩
    have hcu : (c : ℝ) = u - v := by rw [hc]; push_cast; linarith
    obtain rfl : c = 0 := by
      have h1 : (c : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hu.2, hv.1]
      have h2 : ((-1 : ℤ) : ℝ) < (c : ℝ) := by push_cast; linarith [hu.1, hv.2]
      have h1' := Int.cast_lt.1 h1
      have h2' := Int.cast_lt.1 h2
      omega
    have hm0 : m = 0 := by
      rcases lt_trichotomy m 0 with hm' | hm' | hm'
      · nlinarith
      · exact hm'
      · nlinarith
    subst hm0
    exact ⟨by omega, by simp at hcu; linarith⟩
  have hclass : ∀ x y, Relation.EqvGen P.Glue x y →
      (x.1.2 = i ∧ HEq x.2 (polygonPoint (P.word i).length (k + s)) ↔
        y.1.2 = i ∧ HEq y.2 (polygonPoint (P.word i).length (k + s))) := fun x y hxy => by
    induction hxy with
    | rel x y hxy =>
      obtain ⟨g, i', j', k', l', a, u, hk', hl', hu, rfl, rfl⟩ := hxy
      refine iff_of_false ?_ ?_ <;> rintro ⟨rfl, he⟩
      · obtain ⟨rfl, -⟩ := key (List.getElem?_eq_some_iff.1 hk').1 hs hu (eq_of_heq he).symm
        obtain rfl : r = a := Option.some.inj (hk.symm.trans hk')
        exact hr ⟨hk'.hasSide, hl'.hasSide⟩
      · obtain ⟨rfl, -⟩ := key (List.getElem?_eq_some_iff.1 hl').1 hs
          ⟨by linarith [hu.2], by linarith [hu.1]⟩ (eq_of_heq he).symm
        obtain rfl : r = flipSide a := Option.some.inj (hk.symm.trans hl')
        exact hr ⟨hl'.hasSide, by rw [flipSide_flipSide]; exact hk'.hasSide⟩
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ i₁ i₂ => exact i₁.trans i₂
  obtain ⟨-, he⟩ := (hclass _ _ (Quot.eqvGen_exact h)).1 ⟨rfl, HEq.rfl⟩
  exact (key (List.getElem?_eq_some_iff.1 hk).1 hs (Ioo_subset_Icc_self ht) (eq_of_heq he).symm).2

/-- A side among the sides with one label more. -/
def liftSide (a : α × Bool) : Option α × Bool :=
  (some a.1, a.2)

@[simp]
theorem liftSide_flipSide (a : α × Bool) : liftSide (flipSide a) = flipSide (liftSide a) :=
  rfl

theorem injective_liftSide : Function.Injective (liftSide (α := α)) := fun a b h => by
  simpa [liftSide, Prod.ext_iff] using h

@[simp]
theorem liftSide_ne (a : α × Bool) (b : Bool) : liftSide a ≠ (none, b) := by
  simp [liftSide]

theorem exists_liftSide_eq (y : Option α × Bool) : (∃ a, y = liftSide a) ∨ ∃ b, y = (none, b) := by
  obtain ⟨_ | l, b⟩ := y
  exacts [.inr ⟨b, rfl⟩, .inl ⟨(l, b), rfl⟩]

/-- The scheme with the glued side `a` slid: a new free side after `flipSide a`. -/
def slide [DecidableEq ι] (P : PolygonScheme ι α PUnit.{1}) (a : α × Bool) (j : ι)
    (Bj : List (α × Bool)) : PolygonScheme ι (Option α) PUnit.{1} :=
  ⟨Function.update (fun x => (P.word x).map liftSide) j
    ([liftSide (flipSide a), (none, true)] ++ Bj.map liftSide), 1⟩

variable {P : PolygonScheme ι α PUnit.{1}} {Φ : P.Realisation ≃ₜ X} {B Y : Set X}

section Slide

variable [DecidableEq ι] {a r : α × Bool} {i j : ι} {Bj : List (α × Bool)}

omit [TopologicalSpace X] in
theorem slide_word_self : (slide P a j Bj).word j =
    [liftSide (flipSide a), (none, true)] ++ Bj.map liftSide :=
  by simp [slide]

omit [TopologicalSpace X] in
theorem slide_word_of_ne {x : ι} (h : x ≠ j) : (slide P a j Bj).word x = (P.word x).map liftSide :=
  by simp [slide, Function.update_of_ne h]

variable (hj : P.word j ~r flipSide a :: Bj)
include hj

theorem liftSide_mem_slide {x : ι} {y : α × Bool} :
    liftSide y ∈ (slide P a j Bj).word x ↔ y ∈ P.word x := by
  rcases eq_or_ne x j with rfl | h
  · rw [slide_word_self, hj.mem_iff]
    simp [-liftSide_flipSide, injective_liftSide.eq_iff]
  · rw [slide_word_of_ne h, List.mem_map_of_injective injective_liftSide]

theorem none_mem_slide {x : ι} {b : Bool} :
    (none, b) ∈ (slide P a j Bj).word x ↔ x = j ∧ b = true := by
  rcases eq_or_ne x j with rfl | h
  · rw [slide_word_self]
    simp [liftSide]
  · simp [slide_word_of_ne h, liftSide, h]

theorem IsSimple.slide (hP : P.IsSimple) : (slide P a j Bj).IsSimple where
  nodup x := by
    rcases eq_or_ne x j with rfl | h
    · rw [slide_word_self]
      have := (hj.perm.nodup_iff.1 (hP.nodup x)).map injective_liftSide
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at this
      simpa [← liftSide_flipSide, injective_liftSide.eq_iff, liftSide] using this
    · rw [slide_word_of_ne h]
      exact (hP.nodup x).map injective_liftSide
  eq_of_mem x x' y hx hx' := by
    rcases exists_liftSide_eq y with ⟨y, rfl⟩ | ⟨b, rfl⟩
    · exact hP.eq_of_mem ((liftSide_mem_slide hj).1 hx) ((liftSide_mem_slide hj).1 hx')
    · rw [none_mem_slide hj] at hx hx'
      rw [hx.1, hx'.1]
  two_le x := by
    rcases eq_or_ne x j with rfl | h
    · simp [slide_word_self]
    · simpa [slide_word_of_ne h] using hP.two_le x

theorem hasSide_slide_iff {y : α × Bool} :
    (slide P a j Bj).HasSide (liftSide y) ↔ P.HasSide y :=
  exists_congr fun _ => liftSide_mem_slide hj

theorem isGlued_slide_iff {y : α × Bool} :
    (slide P a j Bj).IsGlued (liftSide y) ↔ P.IsGlued y := by
  rw [IsGlued, IsGlued, ← liftSide_flipSide, hasSide_slide_iff hj, hasSide_slide_iff hj]

theorem not_isGlued_slide_none (b : Bool) : ¬(slide P a j Bj).IsGlued (none, b) := by
  rintro ⟨⟨x, hx⟩, ⟨x', hx'⟩⟩
  rw [flipSide, none_mem_slide hj] at hx'
  rw [none_mem_slide hj] at hx
  simp [hx.2] at hx'

omit hj in
theorem follows_slide_self :
    (slide P a j Bj).Follows (liftSide (flipSide a)) (none, true) :=
  ⟨j, Bj.map liftSide, by rw [slide_word_self]; exact List.IsRotated.refl _⟩

theorem follows_of_slide {y z : α × Bool} (hP : P.IsSimple)
    (h : (slide P a j Bj).Follows (liftSide y) (liftSide z)) :
    P.Follows y z ∧ y ≠ flipSide a := by
  refine ⟨?_, fun e => liftSide_ne z true ((IsSimple.slide hj hP).follows_unique
    (e ▸ h) (follows_slide_self))⟩
  obtain ⟨x, v, hv⟩ := h
  obtain ⟨n, hn⟩ := hv
  let g : Option α × Bool → Option (α × Bool) := fun y => y.1.map fun l => (l, y.2)
  have hg : ∀ l : List (α × Bool), (l.map liftSide).filterMap g = l := fun l => by
    induction l with
    | nil => rfl
    | cons y l ih => simp [g, liftSide] at ih ⊢; exact ih
  have hW : P.word x ~r ((slide P a j Bj).word x).filterMap g := by
    rcases eq_or_ne x j with rfl | h
    · rw [slide_word_self]
      simpa [g, liftSide, hg] using hj
    · rw [slide_word_of_ne h, hg]
  refine ⟨x, v.filterMap g, hW.trans ?_⟩
  have hr : ((slide P a j Bj).word x).filterMap g ~r
      (((slide P a j Bj).word x).rotate n).filterMap g := by
    rw [List.rotate_eq_drop_append_take_mod, List.filterMap_append]
    conv_lhs => rw [← List.take_append_drop (n % ((slide P a j Bj).word x).length)
      ((slide P a j Bj).word x), List.filterMap_append]
    exact List.isRotated_append
  rw [hn] at hr
  simpa [g, liftSide] using hr

end Slide

/-- One slide. -/
theorem IsPresentation.exists_slide [Finite ι] (h : IsPresentation P Φ B Y) (hY : Y.Finite)
    {a r : α × Bool} (ha : P.IsBad (flipSide a)) (hra : P.Follows r a) (hr : ¬P.IsGlued r)
    (hloop : ¬P.Follows a (flipSide a)) :
    ∃ (Q : PolygonScheme ι (Option α) PUnit.{1}) (Ψ : Q.Realisation ≃ₜ X),
      IsPresentation Q Ψ B Y ∧
      (∀ y, Q.IsBad y → ∃ x, y = liftSide x ∧ x ≠ flipSide a ∧ P.IsBad x) ∧
      ∀ y z, Q.Chain (liftSide y) (liftSide z) → P.Chain y z := by
  classical
  have hP := h.simple
  have hga : P.IsGlued a := flipSide_flipSide a ▸ ha.1.flip
  have hflip : flipSide a ≠ a := fun e => by simp [flipSide, Prod.ext_iff] at e
  have hra' : r ≠ a := hP.follows_ne hra
  have hrfa : r ≠ flipSide a := fun e => hr (e ▸ ha.1)
  have hnr : ¬P.HasSide (flipSide r) := fun e => hr ⟨hra.hasSide.1, e⟩
  obtain ⟨i, B₂, hi⟩ := hra
  obtain ⟨j, hjm⟩ := ha.1.1
  obtain ⟨Bj, hj⟩ := exists_isRotated_cons hjm
  obtain ⟨ki, hki⟩ := List.mem_iff_getElem?.1 (hi.mem_iff.2 List.mem_cons_self : r ∈ P.word i)
  -- the place to slide to
  obtain ⟨θ, hθ, hθY⟩ : ∃ θ ∈ Ioo (0 : ℝ) 1,
      Φ (P.pt 1 i (polygonPoint (P.word i).length (ki + θ))) ∉ Y := by
    by_contra hc
    push Not at hc
    exact (Ioo_infinite zero_lt_one) <| Set.Finite.of_finite_image (hY.subset
      (image_subset_iff.2 fun θ hθ => hc θ hθ))
      (Φ.injective.comp_injOn (hP.injOn_freeSide hki hr))
  obtain ⟨hθ0, hθ1⟩ := hθ
  set u : α × Bool → ℝ → ℝ := fun y s =>
    if y = r then min s θ / (2 * θ) + max (s - θ) 0 / (2 * (1 - θ)) else s with hu
  have hu₁ : ∀ t ∈ Icc (0 : ℝ) 1, u r (θ * t) = t / 2 := fun t ht => by
    have : θ * t ≤ θ := mul_le_of_le_one_right hθ0.le ht.2
    simp only [hu, if_true, min_eq_left this, max_eq_right (sub_nonpos.2 this), zero_div, add_zero]
    field_simp
  have hu₂ : ∀ t ∈ Icc (0 : ℝ) 1, u r (θ + (1 - θ) * t) = (1 + t) / 2 := fun t ht => by
    have h1 : (0 : ℝ) < 1 - θ := by linarith
    have h2 : (0 : ℝ) ≤ (1 - θ) * t := mul_nonneg h1.le ht.1
    simp only [hu, if_true, min_eq_right (le_add_of_nonneg_right h2 : θ ≤ θ + (1 - θ) * t),
      add_sub_cancel_left, max_eq_left h2]
    field_simp
  obtain ⟨E₀, hE₀⟩ := exists_iso_of_sides (P := P) (Q := P) (Equiv.refl ι) id (fun _ => rfl)
    Function.injective_id (fun _ => 1) (fun _ => 0) u hP.word_ne_nil (fun x => by simp)
    (fun y => by
      rcases eq_or_ne y r with rfl | hy
      · refine ⟨?_, fun s _ t _ hst => ?_, ?_, ?_⟩
        · simp only [hu, if_true]; fun_prop
        · have h1 : (0 : ℝ) < 1 - θ := by linarith
          simp only [hu, if_true]
          rcases lt_or_ge s θ with e | e
          · exact add_lt_add_of_lt_of_le
              (div_lt_div_of_pos_right (by rw [min_eq_left e.le]; exact lt_min hst e)
                (by positivity))
              (div_le_div_of_nonneg_right (max_le_max_right 0 (by linarith)) (by positivity))
          · exact add_lt_add_of_le_of_lt
              (div_le_div_of_nonneg_right (min_le_min_right θ hst.le) (by positivity))
              (div_lt_div_of_pos_right (by
                rw [max_eq_left (sub_nonneg.2 e), max_eq_left (by linarith)]; linarith)
                (by positivity))
        · simp [hu, hθ0.le]
        · have h1 : (0 : ℝ) < 1 - θ := by linarith
          simp only [hu, if_true, min_eq_right hθ1.le, max_eq_left h1.le]
          field_simp
          norm_num
      · simp only [hu, hy, if_false]
        refine ⟨continuousOn_id, strictMonoOn_id, ?_, ?_⟩ <;> trivial)
    (fun x x' k k' y hy hy' s _ => by
      have h1 : y ≠ r := fun e => hr (e ▸ ⟨hy.hasSide, hy'.hasSide⟩)
      have h2 : flipSide y ≠ r := fun e => hr (e ▸
        (IsGlued.flip (P := P) ⟨hy.hasSide, hy'.hasSide⟩))
      simp [hu, h1, h2])
    fun _ _ _ _ _ _ _ => Subsingleton.elim _ _
  -- the side `r` in two
  let F : α × Bool → List (Option α × Bool) := fun y =>
    if y = r then [liftSide r, (none, true)]
    else if y = flipSide r then [(none, false), flipSide (liftSide r)] else [liftSide y]
  have hFr : F r = [liftSide r, (none, true)] := if_pos rfl
  have hF : ∀ y, y ≠ r → y ≠ flipSide r → F y = [liftSide y] := fun y h₁ h₂ => by simp [F, h₁, h₂]
  have hflipr : flipSide r ≠ r := fun e => by simp [flipSide, Prod.ext_iff] at e
  have hFmem : ∀ y b, b ∈ F y → b = liftSide y ∨ (b.1 = none ∧ (y = r ∧ b.2 = true ∨
      y = flipSide r ∧ b.2 = false)) := fun y b hb => by
    rcases eq_or_ne y r with rfl | h₁
    · rcases (show b = liftSide y ∨ b = (none, true) by simpa [hFr] using hb) with rfl | rfl <;>
        simp
    rcases eq_or_ne y (flipSide r) with rfl | h₂
    · rcases (show b = (none, false) ∨ b = flipSide (liftSide r) by
        simpa [F, hflipr] using hb) with rfl | rfl <;> simp
    · exact .inl (by simpa [hF y h₁ h₂] using hb)
  let P₁ : PolygonScheme ι (Option α) PUnit.{1} := ⟨fun x => (P.word x).flatMap F, 1⟩
  obtain ⟨E₁, hE₁⟩ := exists_iso_subdivide (P := P) (Q := P₁) F
    (fun y => by simp only [F]; split_ifs <;> simp)
    (fun y => by
      have hc : flipSide ((none, true) : Option α × Bool) = (none, false) := rfl
      have hc' : flipSide ((none, false) : Option α × Bool) = (none, true) := rfl
      rcases eq_or_ne y r with rfl | h₁
      · simp [F, hflipr, hc]
      rcases eq_or_ne y (flipSide r) with rfl | h₂
      · simp [F, hflipr, hc', flipSide_flipSide]
      · have e₁ : flipSide y ≠ r := fun e => h₂ (by rw [← e, flipSide_flipSide])
        have e₂ : flipSide y ≠ flipSide r := fun e => h₁ (by
          rw [← flipSide_flipSide y, e, flipSide_flipSide])
        simp [hF y h₁ h₂, hF _ e₁ e₂])
    (fun y => by simp only [F]; split_ifs <;> simp [flipSide, liftSide])
    (fun y y' b hb hb' => by
      rcases hFmem y b hb with h' | ⟨h1, h1'⟩ <;> rcases hFmem y' b hb' with h | ⟨h2, h2'⟩
      · exact injective_liftSide (h'.symm.trans h)
      · rw [h'] at h2
        exact absurd h2 (by simp [liftSide])
      · rw [h] at h1
        exact absurd h1 (by simp [liftSide])
      · rcases h1' with ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> rcases h2' with ⟨rfl, e'⟩ | ⟨rfl, e'⟩ <;>
          first | rfl | simp [e] at e')
    hP.word_ne_nil (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _
  -- turned to the chord
  have hnotF : ∀ l : List (α × Bool), (∀ y ∈ l, y ≠ r ∧ y ≠ flipSide r) →
      l.flatMap F = l.map liftSide := fun l hl => by
    induction l with
    | nil => rfl
    | cons y l ih =>
      rw [List.flatMap_cons, List.map_cons, hF y (hl y List.mem_cons_self).1
        (hl y List.mem_cons_self).2, ih fun z hz => hl z (List.mem_cons_of_mem _ hz)]
      rfl
  have hBi : ∀ y ∈ B₂, y ≠ r ∧ y ≠ flipSide r ∧ y ≠ a := fun y hy => by
    have hd := hi.perm.nodup_iff.1 (hP.nodup i)
    simp only [List.nodup_cons, List.mem_cons, not_or] at hd
    exact ⟨fun e => hd.1.2 (e ▸ hy), fun e => hnr ⟨i, hi.mem_iff.2 (by simp [← e, hy])⟩,
      fun e => hd.2.1 (e ▸ hy)⟩
  let Bi : List (Option α × Bool) := B₂.map liftSide ++ [liftSide r]
  let P₂ : PolygonScheme ι (Option α) PUnit.{1} :=
    ⟨Function.update P₁.word i ([(none, true), liftSide a] ++ Bi), 1⟩
  have hP₁i : (P₁.word i) ~r [(none, true), liftSide a] ++ Bi := by
    obtain ⟨n, hn⟩ := hi
    have h1 : (P.word i).flatMap F ~r (r :: a :: B₂).flatMap F := by
      rw [← hn, List.rotate_eq_drop_append_take_mod, List.flatMap_append]
      conv_lhs => rw [← List.take_append_drop (n % (P.word i).length) (P.word i),
        List.flatMap_append]
      exact List.isRotated_append
    refine h1.trans ?_
    rw [List.flatMap_cons, hFr, List.flatMap_cons, hF a hra'.symm (fun e => hnr (e ▸ hga.1)),
      hnotF _ fun y hy => ⟨(hBi y hy).1, (hBi y hy).2.1⟩]
    exact List.isRotated_append (l := [liftSide r]) (l' := (none,
      true) :: liftSide a :: B₂.map liftSide)
  have hne₁ : ∀ x, P₁.word x ≠ [] := fun x e => by
    obtain ⟨y, l, hy⟩ := List.exists_cons_of_ne_nil (hP.word_ne_nil x)
    have : P₁.word x = F y ++ l.flatMap F := by simp [P₁, hy]
    rw [this, List.append_eq_nil_iff] at e
    revert e
    simp only [F]
    split_ifs <;> simp
  obtain ⟨E₂, hE₂⟩ := exists_iso_of_isRotated (P := P₁) (Q := P₂) (Equiv.refl ι) id
    (fun _ => rfl) Function.injective_id hne₁ fun x => by
      rcases eq_or_ne x i with rfl | hx
      · simpa [P₂] using hP₁i
      · simp [P₂, Function.update_of_ne hx, List.IsRotated.refl]
  -- cut along the chord
  set A : Option (Option α) × Bool := liftSide (liftSide a) with hA
  set β : Option (Option α) × Bool := (none, true) with hβ
  let M : PolygonScheme (Option ι) (Option (Option α)) PUnit.{1} :=
    ⟨fun o => o.elim ([(none, true), liftSide a].map liftSide ++ [β]) fun x =>
      if x = i then flipSide β :: Bi.map liftSide else (P₂.word x).map liftSide, 1⟩
  obtain ⟨E₃, hE₃⟩ := exists_iso_split (P := P₂) (Q := M) (Equiv.refl _) liftSide
    liftSide_flipSide injective_liftSide β (fun y => ⟨liftSide_ne y _, liftSide_ne y _⟩) i
    [(none, true), liftSide a] Bi (by simp) (by simp [Bi]) (by simp [P₂]) rfl
    (by simp [M]) (fun x hx => by simp [M, hx]) (fun _ => Subsingleton.elim _ _)
    (Subsingleton.elim _ _)
  -- and the slid scheme cut along the other chord
  set Q := slide P a j Bj with hQd
  let M' : PolygonScheme (Option ι) (Option (Option α)) PUnit.{1} :=
    ⟨fun o => o.elim ([liftSide (flipSide a), (none, true)].map liftSide ++ [flipSide β]) fun x =>
      if x = j then β :: (Bj.map liftSide).map liftSide else (Q.word x).map liftSide, 1⟩
  obtain ⟨E₅, hE₅⟩ := exists_iso_split (P := Q) (Q := M') (Equiv.refl _) liftSide
    liftSide_flipSide injective_liftSide (flipSide β)
    (fun y => ⟨liftSide_ne y _, liftSide_ne y _⟩) j
    [liftSide (flipSide a), (none, true)] (Bj.map liftSide) (by simp)
    (by
      intro e
      have := hj.perm.length_eq
      have h2 := hP.two_le j
      simp only [List.map_eq_nil_iff] at e
      rw [this, e] at h2
      simp at h2)
    slide_word_self rfl (by simp [M', flipSide_flipSide]) (fun x hx => by simp [M', hx])
    (fun _ => Subsingleton.elim _ _) (Subsingleton.elim _ _)
  -- renaming matches the two
  let τ : Option (Option α) × Bool → Option (Option α) × Bool := fun y =>
    if y = A then flipSide β else if y = flipSide A then β
    else if y = β then flipSide A else if y = flipSide β then A else y
  have hne : A ≠ flipSide A ∧ A ≠ β ∧ A ≠ flipSide β ∧ flipSide A ≠ β ∧ flipSide A ≠ flipSide β ∧
      β ≠ flipSide β := by
    simp [hA, hβ, liftSide, flipSide]
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hne
  have hτ1 : τ A = flipSide β := if_pos rfl
  have hτ2 : τ (flipSide A) = β := by simp [τ, n1.symm]
  have hτ3 : τ β = flipSide A := by simp [τ, n2.symm, n4.symm]
  have hτ4 : τ (flipSide β) = A := by simp [τ, n3.symm, n5.symm, n6.symm]
  have hτo : ∀ y, y ≠ A → y ≠ flipSide A → y ≠ β → y ≠ flipSide β → τ y = y :=
    fun y a b c d => by simp [τ, a, b, c, d]
  have hττ : Function.Involutive τ := fun y => by
    by_cases a1 : y = A
    · rw [a1, hτ1, hτ4]
    by_cases a2 : y = flipSide A
    · rw [a2, hτ2, hτ3]
    by_cases a3 : y = β
    · rw [a3, hτ3, hτ2]
    by_cases a4 : y = flipSide β
    · rw [a4, hτ4, hτ1]
    rw [hτo y a1 a2 a3 a4, hτo y a1 a2 a3 a4]
  have hflipinj : ∀ {y z : Option (Option α) × Bool}, flipSide y = z → y = flipSide z :=
    fun h => by rw [← h, flipSide_flipSide]
  have hτflip : ∀ y, τ (flipSide y) = flipSide (τ y) := fun y => by
    by_cases a1 : y = A
    · rw [a1, hτ1, hτ2, flipSide_flipSide]
    by_cases a2 : y = flipSide A
    · rw [a2, flipSide_flipSide, hτ1, hτ2]
    by_cases a3 : y = β
    · rw [a3, hτ3, hτ4, flipSide_flipSide]
    by_cases a4 : y = flipSide β
    · rw [a4, flipSide_flipSide, hτ3, hτ4]
    rw [hτo y a1 a2 a3 a4, hτo]
    · exact fun e => a2 (hflipinj e)
    · exact fun e => a1 ((hflipinj e).trans (flipSide_flipSide _))
    · exact fun e => a4 (hflipinj e)
    · exact fun e => a3 ((hflipinj e).trans (flipSide_flipSide _))
  let rep : α × Bool → Option (Option α) × Bool := fun y =>
    if y = flipSide a then β else liftSide (liftSide y)
  have hrep : ∀ y, y ≠ flipSide a → rep y = liftSide (liftSide y) := fun y hy => if_neg hy
  have hrepa : rep (flipSide a) = β := if_pos rfl
  have hLL : ∀ {y : α × Bool}, liftSide (liftSide y) = A → y = a := fun h =>
    injective_liftSide (injective_liftSide h)
  have hτLL : ∀ y, y ≠ a → τ (liftSide (liftSide y)) = rep y := fun y hy => by
    rcases eq_or_ne y (flipSide a) with rfl | hy'
    · rw [hrepa, show liftSide (liftSide (flipSide a)) = flipSide A from rfl, hτ2]
    · rw [hrep y hy', hτo]
      · exact fun e => hy (hLL e)
      · exact fun e => hy' (injective_liftSide (injective_liftSide e))
      · exact liftSide_ne _ _
      · exact liftSide_ne _ _
  have hτC : τ (liftSide (none, true)) = liftSide (none, true) :=
    hτo _ (by simp [hA, liftSide]) (by simp [hA, liftSide, flipSide]) (liftSide_ne _ _)
      (liftSide_ne _ _)
  have hM' : ∀ x, M'.word (some x) ~r (P.word x).map rep := fun x => by
    rcases eq_or_ne x j with rfl | hx
    · refine List.IsRotated.symm ((hj.map rep).trans ?_)
      have : ∀ y ∈ Bj, rep y = liftSide (liftSide y) := fun y hy => hrep y fun e => by
        have := hj.perm.nodup_iff.1 (hP.nodup x)
        exact (List.nodup_cons.1 this).1 (e ▸ hy)
      simp [M', hrepa, List.map_map, Function.comp_def, List.map_congr_left this,
        List.IsRotated.refl]
    · have : ∀ y ∈ P.word x, rep y = liftSide (liftSide y) := fun y hy => hrep y fun e =>
        hx (hP.eq_of_mem hy (e ▸ hjm))
      simp [M', hQd, slide_word_of_ne hx, hx, List.map_map, Function.comp_def,
        List.map_congr_left this, List.IsRotated.refl]
  have hM : ∀ o, (M.word o).map τ ~r M'.word o := by
    rintro (_ | x)
    · have h1 : τ β = flipSide A := hτ3
      simp only [M, M', Option.elim_none, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, hτC, ← hA, hτ1, h1]
      exact (List.isRotated_append (l := [liftSide (none, true), flipSide β]) (l' := [flipSide A]))
    · refine List.IsRotated.trans ?_ (hM' x).symm
      rcases eq_or_ne x i with rfl | hx
      · have hrot : P.word x ~r a :: (B₂ ++ [r]) :=
          hi.trans (List.isRotated_append (l := [r]) (l' := a :: B₂))
        refine List.IsRotated.trans ?_ (hrot.map rep).symm
        simp [M, Bi, hτ4, hrep a hflip.symm, ← hA, hτLL r hra', List.map_map, Function.comp_def,
          List.map_congr_left fun y hy => hτLL y (hBi y hy).2.2, List.IsRotated.refl]
      · have hne' : ∀ y ∈ P.word x, y ≠ r ∧ y ≠ flipSide r ∧ y ≠ a := fun y hy =>
          ⟨fun e => hx (hP.eq_of_mem (e ▸ hy) (hi.mem_iff.2 List.mem_cons_self)),
            fun e => hnr ⟨x, e ▸ hy⟩,
            fun e => hx (hP.eq_of_mem (e ▸ hy) (hi.mem_iff.2 (by simp)))⟩
        simp [M, P₂, P₁, hx, hnotF _ fun y hy =>
          ⟨(hne' y hy).1, (hne' y hy).2.1⟩, List.map_map, Function.comp_def,
          List.map_congr_left fun y hy => hτLL y (hne' y hy).2.2, List.IsRotated.refl]
  have hne₃ : ∀ o, M.word o ≠ [] := by
    rintro (_ | x)
    · simp [M]
    · rcases eq_or_ne x i with rfl | hx
      · simp [M]
      · simpa [M, hx, P₂, Function.update_of_ne hx] using hne₁ x
  obtain ⟨E₄, hE₄⟩ := exists_iso_of_isRotated (P := M) (Q := M') (Equiv.refl _) τ hτflip
    hττ.injective hne₃ hM
  -- no side of the common refinement is twice
  have hM's : M'.IsSimple := by
    have hrepi : Function.Injective rep := fun y z e => by
      simp only [rep] at e
      split_ifs at e with h₁ h₂ h₂
      · exact h₁.trans h₂.symm
      · exact absurd e.symm (liftSide_ne _ _)
      · exact absurd e (liftSide_ne _ _)
      · exact injective_liftSide (injective_liftSide e)
    have hnotrep : ∀ x, ∀ z ∈ M'.word none, z ∉ M'.word (some x) := fun x z hz hz' => by
      rw [(hM' x).mem_iff, List.mem_map] at hz'
      obtain ⟨y, -, rfl⟩ := hz'
      simp only [M', Option.elim_none, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false, rep] at hz
      split_ifs at hz with h₁
      · rcases hz with e | e | e
        · exact liftSide_ne _ _ e.symm
        · exact liftSide_ne _ _ e.symm
        · exact n6 e
      · rcases hz with e | e | e
        · exact h₁ (injective_liftSide (injective_liftSide e))
        · exact liftSide_ne _ _ (injective_liftSide e)
        · exact liftSide_ne _ _ e
    refine ⟨?_, ?_, ?_⟩
    · rintro (_ | x)
      · simp [M', liftSide, flipSide, hβ]
      · exact (hM' x).perm.nodup_iff.2 ((hP.nodup x).map hrepi)
    · rintro (_ | x) (_ | x') z hz hz'
      · rfl
      · exact absurd hz' (hnotrep x' z hz)
      · exact absurd hz (hnotrep x z hz')
      · rw [(hM' x).mem_iff, List.mem_map] at hz
        rw [(hM' x').mem_iff, List.mem_map] at hz'
        obtain ⟨y, hy, rfl⟩ := hz
        obtain ⟨y', hy', e⟩ := hz'
        rw [hP.eq_of_mem hy (hrepi e ▸ hy')]
    · rintro (_ | x)
      · simp [M']
      · rw [(hM' x).perm.length_eq, List.length_map]
        exact hP.two_le x
  have hQs : Q.IsSimple := hP.slide hj
  set E : Iso P Q := ((((E₀.trans E₁).trans E₂).trans E₃).trans E₄).trans E₅.symm with hEd
  -- what the isomorphism does to the sides
  have hchain : ∀ {s t : ℝ} {p : P.Realisation} {y : Option α × Bool},
      t ∈ Icc (0 : ℝ) 1 → Q.HasSide y → y ≠ liftSide a → y ≠ flipSide (liftSide a) →
      P₁.IsSidePoint y t (E₁.toHomeomorph (E₀.toHomeomorph p)) →
      Q.IsSidePoint y t (E.toHomeomorph p) := by
    intro s t p y ht hy hya hyfa hp
    have k2 : P₂.IsSidePoint y t _ := hE₂ y t ht _ hp
    have k3 : Keeps E₃ y (liftSide y) id := keeps_of_carries fun x k hk =>
      let ⟨x', k', h1, h2⟩ := hE₃ x k y hk
      ⟨x', k', _, h1, h2⟩
    have k4 := hE₄ (liftSide y) t ht _ (k3 t ht _ k2)
    have hτy : τ (liftSide y) = liftSide y := hτo _ (fun e => hya (injective_liftSide e))
      (fun e => hyfa (injective_liftSide e)) (liftSide_ne _ _) (liftSide_ne _ _)
    rw [hτy] at k4
    have k5 : Keeps E₅ y (liftSide y) id := keeps_of_carries fun x k hk =>
      let ⟨x', k', h1, h2⟩ := hE₅ x k y hk
      ⟨x', k', _, h1, h2⟩
    exact k5.symm_apply hM's hy ht k4
  have hk₀ : ∀ y, Keeps E₀ y y (u y) := fun y => keeps_of_carries fun x k hk =>
    let ⟨k', h1, h2⟩ := hE₀ x k y hk
    ⟨_, k', _, h1, h2⟩
  have hk₁ : ∀ {y : α × Bool} {m : ℕ} {b : Option α × Bool}, (F y)[m]? = some b →
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, P.IsSidePoint y ((m + t) / (F y).length) p →
        P₁.IsSidePoint b t (E₁.toHomeomorph p) := by
    rintro y m b hb t ht _ ⟨x, k, hk, rfl⟩
    obtain ⟨k', h1, h2⟩ := hE₁ x k y hk m b hb
    exact ⟨x, k', h1, (h2 t ht).symm⟩
  have hkeep : ∀ y, y ≠ r → y ≠ a → y ≠ flipSide a → Keeps E y (liftSide y) id := by
    intro y h₁ h₂ h₃ s hs p hp
    have hyr : y ≠ flipSide r := fun e => hnr (e ▸ hp.hasSide)
    refine hchain (s := s) hs ((hasSide_slide_iff hj).2 hp.hasSide)
      (fun e => h₂ (injective_liftSide e))
      (fun e => h₃ (injective_liftSide e)) (hk₁ (m := 0) (y := y) (b := liftSide y)
        (by simp [hF y h₁ hyr]) s hs _ ?_)
    have := hk₀ y s hs p hp
    simpa [hu, h₁, hF y h₁ hyr] using this
  have hkr : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, P.IsSidePoint r (θ * t) p →
      Q.IsSidePoint (liftSide r) t (E.toHomeomorph p) := fun t ht p hp => by
    refine hchain (s := t) ht ((hasSide_slide_iff hj).2 hp.hasSide)
      (fun e => hra' (injective_liftSide e)) (fun e => hrfa (injective_liftSide e))
      (hk₁ (m := 0) (y := r) (b := liftSide r) (by simp [hFr]) t ht _ ?_)
    have := hk₀ r (θ * t) ⟨mul_nonneg hθ0.le ht.1, by nlinarith [ht.2]⟩ p hp
    rw [hu₁ t ht] at this
    simpa [hFr] using this
  have hkc : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, P.IsSidePoint r (θ + (1 - θ) * t) p →
      Q.IsSidePoint (none, true) t (E.toHomeomorph p) := fun t ht p hp => by
    refine hchain (s := t) ht ⟨j, (none_mem_slide hj).2 ⟨rfl, rfl⟩⟩ (liftSide_ne _ _).symm
      (liftSide_ne (flipSide a) _).symm (hk₁ (m := 1) (y := r) (b := (none, true))
        (by simp [hFr]) t ht _ ?_)
    have := hk₀ r (θ + (1 - θ) * t) ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩ p hp
    rw [hu₂ t ht] at this
    simpa [hFr] using this
  -- points of sides of the slid scheme come from the old ones
  have hback : ∀ {y : Option α × Bool} {t : ℝ} {q : Q.Realisation} {x : α × Bool} {s : ℝ},
      Q.IsSidePoint y t q → P.HasSide x →
      (∀ p, P.IsSidePoint x s p → Q.IsSidePoint y t (E.toHomeomorph p)) →
      P.IsSidePoint x s (E.toHomeomorph.symm q) := by
    intro y t q x s hq hx hk
    obtain ⟨p, hp⟩ := hx.exists_isSidePoint s
    rwa [hQs.sidePoint_unique hq (hk p hp), Homeomorph.symm_apply_apply]
  refine ⟨Q, E.toHomeomorph.symm.trans Φ, ⟨hQs, fun q => ?_, ?_⟩, ?_, ?_⟩
  · rw [Homeomorph.trans_apply, h.boundary]
    constructor
    · rintro ⟨x, s, hx, hs, hp⟩
      obtain ⟨p, rfl⟩ : ∃ p, E.toHomeomorph p = q := ⟨_, E.toHomeomorph.apply_symm_apply q⟩
      rw [Homeomorph.symm_apply_apply] at hp
      have hxa : x ≠ a ∧ x ≠ flipSide a := ⟨fun e => hx (e ▸ hga), fun e => hx (e ▸ ha.1)⟩
      rcases eq_or_ne x r with rfl | hxr
      · rcases le_total s θ with e | e
        · refine ⟨liftSide x, s / θ, fun g => hr ((isGlued_slide_iff hj).1 g),
            ⟨div_nonneg hs.1 hθ0.le, (div_le_one hθ0).2 e⟩, hkr _
              ⟨div_nonneg hs.1 hθ0.le, (div_le_one hθ0).2 e⟩ p ?_⟩
          rwa [mul_div_cancel₀ _ hθ0.ne']
        · have h1 : (0 : ℝ) < 1 - θ := by linarith
          have hI : (s - θ) / (1 - θ) ∈ Icc (0 : ℝ) 1 :=
            ⟨div_nonneg (by linarith) h1.le, (div_le_one h1).2 (by linarith [hs.2])⟩
          refine ⟨(none, true), _, not_isGlued_slide_none hj true, hI, hkc _ hI p ?_⟩
          rwa [mul_div_cancel₀ _ h1.ne', add_sub_cancel]
      · exact ⟨liftSide x, s, fun g => hx ((isGlued_slide_iff hj).1 g), hs,
          hkeep x hxr hxa.1 hxa.2 s hs p hp⟩
    · rintro ⟨y, t, hy, ht, hq⟩
      rcases exists_liftSide_eq y with ⟨x, rfl⟩ | ⟨b, rfl⟩
      · have hx : P.HasSide x := (hasSide_slide_iff hj).1 hq.hasSide
        have hxg : ¬P.IsGlued x := fun g => hy ((isGlued_slide_iff hj).2 g)
        rcases eq_or_ne x r with rfl | hxr
        · exact ⟨x, θ * t, hxg, ⟨mul_nonneg hθ0.le ht.1, by nlinarith [ht.2]⟩,
            hback hq hx (hkr t ht)⟩
        · exact ⟨x, t, hxg, ht, hback hq hx (hkeep x hxr (fun e => hxg (e ▸ hga))
            (fun e => hxg (e ▸ ha.1)) t ht)⟩
      · obtain ⟨x, hx⟩ := hq.hasSide
        obtain ⟨-, rfl⟩ := (none_mem_slide hj).1 hx
        exact ⟨r, θ + (1 - θ) * t, hr, ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩,
          hback hq ⟨i, hi.mem_iff.2 List.mem_cons_self⟩ (hkc t ht)⟩
  · intro y t q hy ht hq
    have htI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
    rw [Homeomorph.trans_apply]
    rcases exists_liftSide_eq y with ⟨x, rfl⟩ | ⟨b, rfl⟩
    swap
    · exact absurd hy (not_isGlued_slide_none hj b)
    have hxg := (isGlued_slide_iff hj).1 hy
    have hxr : x ≠ r := fun e => hr (e ▸ hxg)
    by_cases hxa : x = a ∨ x = flipSide a
    swap
    · exact h.avoid x t _ hxg ht (hback hq hxg.1
        (hkeep x hxr (fun e => hxa (.inl e)) (fun e => hxa (.inr e)) t htI))
    -- the two ends of the slid side
    have hends : ∀ {t : ℝ} {q : Q.Realisation}, t = 0 ∨ t = 1 →
        Q.IsSidePoint (liftSide a) t q → Φ (E.toHomeomorph.symm q) ∉ Y := by
      intro t q ht hq
      rcases ht with rfl | rfl
      · have h1 := hq.flip (left_mem_Icc.2 zero_le_one) ((hasSide_slide_iff hj).2 hga.2)
        rw [sub_zero] at h1
        obtain ⟨q', hq'⟩ := HasSide.exists_isSidePoint (P := Q) (a := (none, true))
          ⟨j, (none_mem_slide hj).2 ⟨rfl, rfl⟩⟩ 0
        obtain rfl := hQs.sidePoint_follows (follows_slide_self) h1 hq'
        have hp := hback hq' ⟨i, hi.mem_iff.2 List.mem_cons_self⟩
          (hkc 0 (left_mem_Icc.2 zero_le_one))
        rw [mul_zero, add_zero] at hp
        rw [hP.sidePoint_unique hp ⟨i, ki, hki, rfl⟩]
        exact hθY
      · obtain ⟨z, hz⟩ := hQs.exists_follows_right ((hasSide_slide_iff hj).2 hga.1)
        rcases exists_liftSide_eq z with ⟨b', rfl⟩ | ⟨c, rfl⟩
        swap
        · obtain ⟨x, hx⟩ := hz.hasSide.2
          obtain ⟨-, rfl⟩ := (none_mem_slide hj).1 hx
          exact absurd (injective_liftSide (hQs.follows_unique_left hz (follows_slide_self)))
            hflip.symm
        obtain ⟨hab, -⟩ := follows_of_slide hj hP hz
        have hb : b' ≠ a := (hP.follows_ne hab).symm
        have hb' : b' ≠ flipSide a := fun e => hloop (e ▸ hab)
        obtain ⟨q', hq'⟩ := HasSide.exists_isSidePoint (P := Q) hz.hasSide.2 0
        obtain rfl := hQs.sidePoint_follows hz hq hq'
        obtain ⟨p, hp⟩ := hga.1.exists_isSidePoint 1
        have hq'' : P.IsSidePoint b' 0 (E.toHomeomorph.symm q) := by
          rcases eq_or_ne b' r with rfl | hbr
          · have := hback hq' hab.hasSide.2 (hkr 0 (left_mem_Icc.2 zero_le_one))
            rwa [mul_zero] at this
          · exact hback hq' hab.hasSide.2 (hkeep b' hbr hb hb' 0 (left_mem_Icc.2 zero_le_one))
        rw [← hP.sidePoint_follows hab hp hq'']
        exact h.avoid a 1 p hga (.inr rfl) hp
    rcases hxa with rfl | rfl
    · exact hends ht hq
    · have h1 :=
        hq.flip htI
        (by rw [liftSide_flipSide, flipSide_flipSide]; exact (hasSide_slide_iff hj).2 hga.1)
      rw [liftSide_flipSide, flipSide_flipSide] at h1
      exact hends (by rcases ht with rfl | rfl <;> simp) h1
  · rintro y ⟨hy, z, hyz, hz⟩
    rcases exists_liftSide_eq y with ⟨x, rfl⟩ | ⟨b, rfl⟩
    swap
    · exact absurd hy (not_isGlued_slide_none hj b)
    rcases exists_liftSide_eq z with ⟨z, rfl⟩ | ⟨b, rfl⟩
    swap
    · exact absurd hz (not_isGlued_slide_none hj b)
    obtain ⟨hf, hne⟩ := follows_of_slide hj hP hyz
    exact ⟨x, rfl, hne, (isGlued_slide_iff hj).1 hy, z, hf, (isGlued_slide_iff hj).1 hz⟩
  · rintro y z ⟨hy, hz, hyz⟩
    have hbad : ∀ {y}, Q.IsBad (liftSide y) → P.IsBad y := fun {y} hy => by
      obtain ⟨hy, z, hyz, hz⟩ := hy
      rcases exists_liftSide_eq z with ⟨z, rfl⟩ | ⟨b, rfl⟩
      · exact ⟨(isGlued_slide_iff hj).1 hy, z, (follows_of_slide hj hP hyz).1,
          (isGlued_slide_iff hj).1 hz⟩
      · exact absurd hz (not_isGlued_slide_none hj b)
    exact ⟨hbad hy, hbad hz, (follows_of_slide hj hP hyz).1⟩

/-- **Separation.** A presentation without cycles of glued sides round a corner gives one in
which no glued side follows a glued side. -/
theorem exists_separated_presentation [Finite ι] (hY : Y.Finite) :
    ∀ {α : Type} [Finite α] {P : PolygonScheme ι α PUnit.{1}} {Φ : P.Realisation ≃ₜ X},
      IsPresentation P Φ B Y → WellFounded P.Chain →
      ∃ (α' : Type) (_ : Finite α') (Q : PolygonScheme ι α' PUnit.{1}) (Ψ : Q.Realisation ≃ₜ X),
        IsPresentation Q Ψ B Y ∧ ∀ a b, Q.Follows a b → Q.IsGlued a → ¬Q.IsGlued b := by
  intro α _ P Φ h hwf
  induction hn : {x | P.IsBad x}.ncard using Nat.strong_induction_on generalizing α with
  | _ n ih =>
    rcases eq_empty_or_nonempty {x | P.IsBad x} with he | hne
    · exact ⟨α, ‹_›, P, Φ, h, fun a b hab ha hb =>
        eq_empty_iff_forall_notMem.1 he a ⟨ha, b, hab, hb⟩⟩
    obtain ⟨x, hx, hmin⟩ := hwf.has_min _ hne
    obtain ⟨a, rfl⟩ : ∃ a, flipSide a = x := ⟨flipSide x, flipSide_flipSide x⟩
    have hga : P.IsGlued a := flipSide_flipSide a ▸ hx.1.flip
    obtain ⟨r, hra⟩ := h.simple.exists_follows hga.1
    have hr : ¬P.IsGlued r := fun hr => by
      have hbr : P.IsBad r := ⟨hr, a, hra, hga⟩
      exact hmin r hbr ⟨hbr, hx, by rwa [flipSide_flipSide]⟩
    have hloop : ¬P.Follows a (flipSide a) := fun e => by
      have hb : P.IsBad a := ⟨hga, _, e, hga.flip⟩
      exact hwf.irrefl.irrefl a ⟨hb, hb, e⟩
    obtain ⟨Q, Ψ, hQ, hbad, hch⟩ := h.exists_slide hY hx hra hr hloop
    refine ih _ ?_ hQ ?_ rfl
    · subst hn
      have hsub : {y | Q.IsBad y} ⊆ liftSide '' ({x | P.IsBad x} \ {flipSide a}) := fun y hy =>
        let ⟨z, e, hz, hz'⟩ := hbad y hy
        ⟨z, ⟨hz', hz⟩, e.symm⟩
      refine (ncard_le_ncard hsub (toFinite _)).trans_lt ((ncard_image_le (toFinite _)).trans_lt ?_)
      exact ncard_sdiff_singleton_lt_of_mem hx
    · refine Subrelation.wf (r := fun y z => ∃ y' z', y = liftSide y' ∧ z = liftSide z' ∧
        P.Chain y' z') ?_ ?_
      · intro y z hyz
        obtain ⟨y', rfl, -⟩ := hbad y hyz.1
        obtain ⟨z', rfl, -⟩ := hbad z hyz.2.1
        exact ⟨y', z', rfl, rfl, hch y' z' hyz⟩
      · refine ⟨fun y => ?_⟩
        rcases exists_liftSide_eq y with ⟨y, rfl⟩ | ⟨b, rfl⟩
        · induction y using hwf.induction with
          | _ y ihy =>
            refine ⟨_, ?_⟩
            rintro _ ⟨y', z', rfl, e, hc⟩
            obtain rfl := injective_liftSide e
            exact ihy y' hc
        · exact ⟨_, fun z ⟨y', z', _, e, _⟩ => absurd e.symm (liftSide_ne _ _)⟩

end Canon.PolygonScheme
