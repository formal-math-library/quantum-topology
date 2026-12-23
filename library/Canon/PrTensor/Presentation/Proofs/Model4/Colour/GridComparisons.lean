import Canon.PrTensor.Presentation.Proofs.Model4.Colour.GridComparison

/-!
# Morphisms of grids from morphisms at the single colours: comparisons

Given Morita grids and a morphism of planes for each single colour, morphisms at all subsets are
chosen as products, splitting off the top colour, and coherent comparisons for all splittings are
built from those for the top one by pentagons and hexagons, as for level diagrams.

## Main results

* `BraidedDualizability.BrTensModel.exists_planeHom_products`: the morphisms.
* `BraidedDualizability.BrTensModel.exists_gridComparisons`: the comparisons.
-/

noncomputable section

open CategoryTheory Limits

namespace BraidedDualizability.BrTensModel

open Canon TensModel
open TensModel.LevelHom (BelowBound)

universe u

variable {k : Type u} [Field k] {m : ℕ} {P Q : Type} [Preorder P] [Preorder Q]
  {L L' : GridData k m P Q}

/-- The products of a Morita grid have their pairs as bases on every box. -/
theorem GridData.IsMorita.isBase_prod (hL : L.IsMorita) {T U W : Fin m → Bool}
    (s : IsColourSum T U W) (p q : Q) (g : p ≤ q) (i j : P) (h : i ≤ j) :
    IsBase k (((L.prod s).row p q g).pairs i j h) :=
  (hL.level p q g).isBase_pairs s i j h

variable {single : Fin m → Fin m → Bool} (hs : IsSingleColour single)

include hs in
/-- Plane morphisms at singletons are part of a family over all subsets. -/
theorem exists_planeHom_family (hL : L.IsMorita) (hL' : L'.IsMorita)
    {E : Fin m → Bool} (hE : IsColourEmpty E)
    (H : ∀ a, PlaneHom (L.plane (single a)) (L'.plane (single a)))
    (H₀ : PlaneHom (L.plane E) (L'.plane E)) :
    ∃ hom : ∀ S, PlaneHom (L.plane S) (L'.plane S),
      (∀ a, hom (single a) = H a) ∧ hom E = H₀ := by
  classical
  have key : ∀ (n : ℕ) (S : Fin m → Bool), (∀ x : Fin m, S x = true → x.1 < n) →
      Nonempty (PlaneHom (L.plane S) (L'.plane S)) := by
    intro n
    induction n with
    | zero =>
      intro S hS
      obtain rfl : S = E := funext fun x ↦ by
        rw [hE x]
        cases e : S x
        · rfl
        · exact absurd (hS x e) (Nat.not_lt_zero _)
      exact ⟨H₀⟩
    | succ n ih =>
      intro S hS
      by_cases hn : ∃ x : Fin m, S x = true ∧ x.1 = n
      · obtain ⟨x, hx, rfl⟩ := hn
        obtain ⟨S', s, hS'⟩ := hs.exists_rest hx
        obtain ⟨G⟩ := ih S' fun y hy ↦ by
          refine lt_of_le_of_ne (Nat.lt_succ_iff.1 (hS y (s.apply_right hy))) fun e ↦ ?_
          rw [Fin.ext e, hS'] at hy
          exact Bool.noConfusion hy
        obtain ⟨G', -⟩ := exists_planeHom (Φ := L.prod s) (Φ' := L'.prod s)
          (hL.isDeligneProduct s) (hL.isBase_prod s) (hL'.isDeligneProduct s)
          (hL'.isBase_prod s) (H x) G
        exact ⟨G'⟩
      · exact ih S fun y hy ↦ lt_of_le_of_ne (Nat.lt_succ_iff.1 (hS y hy))
          fun e ↦ hn ⟨y, hy, e⟩
  have hex : ∀ S, ∃ G : PlaneHom (L.plane S) (L'.plane S),
      (∀ a, S = single a → HEq G (H a)) ∧ (S = E → HEq G H₀) := fun S ↦ by
    by_cases h : ∃ a, S = single a
    · obtain ⟨a, rfl⟩ := h
      refine ⟨H a, fun b e ↦ ?_, fun e ↦ absurd (e ▸ hE) (hs.not_isColourEmpty a)⟩
      obtain rfl := hs.injective e
      exact HEq.rfl
    · by_cases h' : S = E
      · subst h'
        exact ⟨H₀, fun a e ↦ absurd ⟨a, e⟩ h, fun _ ↦ HEq.rfl⟩
      · obtain ⟨G⟩ := key m S fun x _ ↦ x.2
        exact ⟨G, fun a e ↦ absurd ⟨a, e⟩ h, fun e ↦ absurd e h'⟩
  choose hom h₁ h₂ using hex
  exact ⟨hom, fun a ↦ eq_of_heq (h₁ _ a rfl), eq_of_heq (h₂ _ rfl)⟩

include hs in
/-- The morphisms at all subsets can be chosen to be products of those at their largest point and
at the other points. -/
theorem exists_planeHom_products (hL : L.IsMorita) (hL' : L'.IsMorita)
    {E : Fin m → Bool} (hE : IsColourEmpty E)
    (H : ∀ a, PlaneHom (L.plane (single a)) (L'.plane (single a)))
    (H₀ : PlaneHom (L.plane E) (L'.plane E)) :
    ∃ hom : ∀ S, PlaneHom (L.plane S) (L'.plane S),
      (∀ a, hom (single a) = H a) ∧ hom E = H₀ ∧
      ∀ (b : Fin m) (S' S : Fin m → Bool) (s : IsColourSum (single b) S' S),
        BelowBound b.1 S' → ¬ IsColourEmpty S' → Nonempty (GridComparison hom s) := by
  classical
  suffices h : ∀ n : ℕ, ∃ hom : ∀ S, PlaneHom (L.plane S) (L'.plane S),
      (∀ a, hom (single a) = H a) ∧ hom E = H₀ ∧
      ∀ (b : Fin m) (S' S : Fin m → Bool) (s : IsColourSum (single b) S' S), b.1 < n →
        BelowBound b.1 S' → ¬ IsColourEmpty S' → Nonempty (GridComparison hom s) by
    obtain ⟨hom, h₁, h₂, h₃⟩ := h m
    exact ⟨hom, h₁, h₂, fun b S' S s ↦ h₃ b S' S s b.2⟩
  intro n
  induction n with
  | zero =>
    obtain ⟨hom, h₁, h₂⟩ := exists_planeHom_family hs hL hL' hE H H₀
    exact ⟨hom, h₁, h₂, fun b _ _ _ hb ↦ absurd hb (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨hom, h₁, h₂, h₃⟩ := ih
    by_cases hn : n < m
    swap
    · exact ⟨hom, h₁, h₂, fun b S' S s hb ↦ h₃ b S' S s (lt_of_lt_of_le b.2 (not_lt.1 hn))⟩
    let a : Fin m := ⟨n, hn⟩
    have hex : ∀ S, ∃ G : PlaneHom (L.plane S) (L'.plane S),
        (∀ S' (s : IsColourSum (single a) S' S), BelowBound n S' → ¬ IsColourEmpty S' →
          Nonempty (PlaneProductHom (L.prod s) (L'.prod s) (hom (single a)) (hom S') G)) ∧
        ((∀ S', IsColourSum (single a) S' S → BelowBound n S' → IsColourEmpty S') →
          G = hom S) := fun S ↦ by
      by_cases h : ∃ S', IsColourSum (single a) S' S ∧ BelowBound n S' ∧ ¬ IsColourEmpty S'
      · obtain ⟨S', s, hS', hne⟩ := h
        obtain ⟨G, hG⟩ := exists_planeHom (Φ := L.prod s) (Φ' := L'.prod s)
          (hL.isDeligneProduct s) (hL.isBase_prod s) (hL'.isDeligneProduct s)
          (hL'.isBase_prod s) (hom (single a)) (hom S')
        refine ⟨G, fun S'' s' _ _ ↦ ?_, fun h ↦ absurd (h S' s hS') hne⟩
        obtain rfl := s.right_unique s'
        exact hG
      · exact ⟨hom S, fun S' s hS' hne ↦ absurd ⟨S', s, hS', hne⟩ h, fun _ ↦ rfl⟩
    choose hom' hnew hkeep using hex
    have keep : ∀ S, S a = false → hom' S = hom S := fun S hS ↦ hkeep S fun S' s _ ↦ by
      rw [s.apply_left (hs.apply_self a)] at hS
      exact Bool.noConfusion hS
    have keep₁ : ∀ b, hom' (single b) = hom (single b) := fun b ↦ hkeep _ fun S' s _ ↦ by
      obtain rfl : a = b := (hs b a).1 (s.apply_left (hs.apply_self a))
      intro x
      cases e : S' x
      · rfl
      · rw [← s.apply_disjoint (T := single a) (x := x)
          (by rw [(hs a x).2 ((hs a x).1 (s.apply_right e))])]
        exact e.symm
    refine ⟨hom', fun b ↦ (keep₁ b).trans (h₁ b),
      (hkeep E fun S' s _ x ↦ (s.apply_eq_false (hE x)).2).trans h₂,
      fun b S' S s hb hS' hne ↦ ?_⟩
    have hS'a : S' a = false := by
      cases e : S' a
      · rfl
      · exact absurd (lt_of_lt_of_le (hS' a e) (Nat.lt_succ_iff.1 hb)) (lt_irrefl n)
    change Nonempty (PlaneProductHom (L.prod s) (L'.prod s) (hom' (single b)) (hom' S') (hom' S))
    rw [keep₁, keep S' hS'a]
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 hb) with e | e
    · obtain rfl : b = a := Fin.ext e
      exact hnew S S' s hS' hne
    · rw [keep S ?_]
      · exact h₃ b S' S s e hS' hne
      · cases e' : S a
        · rfl
        · rcases s.apply_or e' with h | h
          · exact absurd (congrArg Fin.val ((hs b a).1 h)) (ne_of_gt e)
          · rw [hS'a] at h
            exact Bool.noConfusion h

variable {hom : ∀ S : Fin m → Bool, PlaneHom (L.plane S) (L'.plane S)}
  {E : Fin m → Bool} {hE : IsColourEmpty E}
  {o : ∀ {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j),
    (L'.one hE).cell i j h p q g ≅ ((hom E).box g h).obj ((L.one hE).cell i j h p q g)}

open GridComparison in
include hs in
/-- From comparisons for splitting off the top point, coherent comparisons for every splitting. -/
theorem exists_gridComparisons (hL : L.IsMorita)
    (u : ∀ {S : Fin m → Bool} (s : IsColourSum E S S), GridComparison hom s)
    (hu : ∀ {S : Fin m → Bool} (s : IsColourSum E S S), RespectsUnit (o := o) (u s))
    (e₀ : GridComparison hom (hE.sum E)) (hu₀ : RespectsUnit (o := o) e₀)
    (hσ₀ : RespectsSymm e₀ e₀) (hα₀ : RespectsAssoc e₀ e₀ e₀ e₀)
    (top : ∀ (b : Fin m) {S' S : Fin m → Bool} (s : IsColourSum (single b) S' S),
      BelowBound b.1 S' → GridComparison hom s) (n : ℕ) :
    ∃ ν : ∀ {T U W : Fin m → Bool} (s : IsColourSum T U W), BelowBound n W → GridComparison hom s,
      (∀ {T U W} (s₁ : IsColourSum T U W) (s₂ : IsColourSum U T W) (h : BelowBound n W),
        RespectsSymm (ν s₁ h) (ν s₂ h)) ∧
      (∀ {T U V TU UV W} (h₁ : IsColourSum T U TU) (h₂ : IsColourSum TU V W)
        (h₃ : IsColourSum U V UV) (h₄ : IsColourSum T UV W) (hTU : BelowBound n TU)
        (hUV : BelowBound n UV) (hW : BelowBound n W),
        RespectsAssoc (ν h₁ hTU) (ν h₂ hW) (ν h₃ hUV) (ν h₄ hW)) ∧
      ∀ {S} (s : IsColourSum E S S) (h : BelowBound n S), RespectsUnit (o := o) (ν s h) := by
  classical
  induction n with
  | zero =>
    have eq₀ : ∀ {S : Fin m → Bool}, BelowBound 0 S → S = E := fun {S} h ↦ funext fun x ↦ by
      rw [hE x]
      cases e : S x
      · rfl
      · exact absurd (h x e) (Nat.not_lt_zero _)
    let ν : ∀ {T U W : Fin m → Bool} (s : IsColourSum T U W),
        BelowBound 0 W → GridComparison hom s := fun {T U W} s h ↦ by
      obtain rfl := eq₀ h
      obtain rfl := eq₀ (S := T) fun x e ↦ h x (s.apply_left e)
      obtain rfl := eq₀ (S := U) fun x e ↦ h x (s.apply_right e)
      exact e₀
    refine ⟨ν, fun {T U W} s₁ s₂ h ↦ ?_, fun {T U V TU UV W} h₁ h₂ h₃ h₄ hTU hUV hW ↦ ?_,
      fun {S} s h ↦ ?_⟩
    · obtain rfl := eq₀ h
      obtain rfl := eq₀ (S := T) fun x e ↦ h x (s₁.apply_left e)
      obtain rfl := eq₀ (S := U) fun x e ↦ h x (s₁.apply_right e)
      exact hσ₀
    · obtain rfl := eq₀ hW
      obtain rfl := eq₀ hTU
      obtain rfl := eq₀ hUV
      obtain rfl := eq₀ (S := T) fun x e ↦ hTU x (h₁.apply_left e)
      obtain rfl := eq₀ (S := U) fun x e ↦ hTU x (h₁.apply_right e)
      obtain rfl := eq₀ (S := V) fun x e ↦ hW x (h₂.apply_right e)
      exact hα₀
    · obtain rfl := eq₀ h
      exact hu₀
  | succ n ih =>
    obtain ⟨ν, hσ, hα, hυ⟩ := ih
    by_cases hn : n < m
    swap
    · have down : ∀ {S : Fin m → Bool}, BelowBound n S := fun {S} x _ ↦
        lt_of_lt_of_le x.2 (not_lt.1 hn)
      exact ⟨fun s _ ↦ ν s down, fun s₁ s₂ _ ↦ hσ s₁ s₂ down,
        fun h₁ h₂ h₃ h₄ _ _ _ ↦ hα h₁ h₂ h₃ h₄ down down down, fun s _ ↦ hυ s down⟩
    let a : Fin m := ⟨n, hn⟩
    have below : ∀ {S}, BelowBound (n + 1) S → S a = false → BelowBound n S :=
      fun {S} hS h x hx ↦ lt_of_le_of_ne (Nat.lt_succ_iff.1 (hS x hx)) fun e ↦ by
        rw [show x = a from Fin.ext e, h] at hx
        exact Bool.noConfusion hx
    have le : ∀ {T W : Fin m → Bool}, (∀ x, T x = true → W x = true) →
        BelowBound (n + 1) W → BelowBound (n + 1) T := fun hle hW x hx ↦ hW x (hle x hx)
    -- the comparison when the new point is in the first part
    have hmain : ∀ {T U W} (s : IsColourSum T U W), BelowBound (n + 1) W → T a = true →
        ∃ e : GridComparison hom s, ∀ {T' W'} (ta : IsColourSum (single a) T' T)
          (tw : IsColourSum T' U W') (wa : IsColourSum (single a) W' W)
          (hT' : BelowBound n T') (hW' : BelowBound n W'),
          RespectsAssoc (top a ta hT') e (ν tw hW') (top a wa hW') := by
      intro T U W s hW hT
      obtain ⟨T', ta, hT'a⟩ := hs.exists_rest hT
      obtain ⟨W', tw, wa⟩ := ta.exists_left s
      have hW' : BelowBound n W' := below (le (fun x h ↦ wa.apply_right h) hW)
        (wa.apply_disjoint (hs.apply_self a))
      have hT' : BelowBound n T' := fun x h ↦ hW' x (tw.apply_left h)
      obtain ⟨e, he⟩ := exists_respectsAssoc (h₂ := s) hL (top a ta hT') (ν tw hW') (top a wa hW')
      refine ⟨e, fun {T'' W''} ta' tw' wa' _ _ ↦ ?_⟩
      obtain rfl := ta.right_unique ta'
      obtain rfl := tw.total_unique tw'
      exact he
    choose main hmain using @hmain
    let ν' : ∀ {T U W : Fin m → Bool} (s : IsColourSum T U W),
        BelowBound (n + 1) W → GridComparison hom s := fun {T U W} s hW ↦
      if hA : W a = false then ν s (below hW hA)
      else if hT : T a = true then main s hW hT
      else (main s.symm hW ((s.apply_or (eq_true_of_ne_false hA)).resolve_left hT)).symm s
    have νold : ∀ {T U W} (s : IsColourSum T U W) (hW : BelowBound (n + 1) W)
        (hA : W a = false), ν' s hW = ν s (below hW hA) := fun s hW hA ↦ dif_pos hA
    have νleft : ∀ {T U W} (s : IsColourSum T U W) (hW : BelowBound (n + 1) W)
        (hT : T a = true), ν' s hW = main s hW hT := fun {T U W} s hW hT ↦ by
      have hA : ¬ W a = false := by rw [s.apply_left hT]; exact Bool.noConfusion
      exact (dif_neg hA).trans (dif_pos hT)
    have νright : ∀ {T U W} (s : IsColourSum T U W) (hW : BelowBound (n + 1) W)
        (hU : U a = true), ν' s hW = (main s.symm hW hU).symm s := fun {T U W} s hW hU ↦ by
      have hA : ¬ W a = false := by rw [s.apply_right hU]; exact Bool.noConfusion
      have hT : ¬ T a = true := by rw [s.symm.apply_disjoint hU]; exact Bool.noConfusion
      exact (dif_neg hA).trans (dif_neg hT)
    have hσ' : ∀ {T U W} (s₁ : IsColourSum T U W) (s₂ : IsColourSum U T W)
        (h : BelowBound (n + 1) W), RespectsSymm (ν' s₁ h) (ν' s₂ h) := by
      intro T U W s₁ s₂ h
      cases hA : W a
      · rw [νold s₁ h hA, νold s₂ h hA]
        exact hσ s₁ s₂ _
      · rcases s₁.apply_or hA with hT | hU
        · rw [νleft s₁ h hT, νright s₂ h hT]
          exact respectsSymm_symm _ _
        · rw [νright s₁ h hU, νleft s₂ h hU]
          exact RespectsSymm.swap (respectsSymm_symm _ _)
    have hfirst : ∀ {T U V TU UV W} (h₁ : IsColourSum T U TU) (h₂ : IsColourSum TU V W)
        (h₃ : IsColourSum U V UV) (h₄ : IsColourSum T UV W) (hTU : BelowBound (n + 1) TU)
        (hUV : BelowBound (n + 1) UV) (hW : BelowBound (n + 1) W), T a = true →
        RespectsAssoc (ν' h₁ hTU) (ν' h₂ hW) (ν' h₃ hUV) (ν' h₄ hW) := by
      intro T U V TU UV W h₁ h₂ h₃ h₄ hTU hUV hW hT
      obtain ⟨T', ta, hT'a⟩ := hs.exists_rest hT
      obtain ⟨TU', tu, tua⟩ := ta.exists_left h₁
      obtain ⟨W', tw, twa⟩ := tua.exists_left h₂
      obtain ⟨W'', tuv, tuva⟩ := ta.exists_left h₄
      obtain rfl := twa.right_unique tuva
      have hW' : BelowBound n W' := below (le (fun x h ↦ twa.apply_right h) hW)
        (twa.apply_disjoint (hs.apply_self a))
      have hTU' : BelowBound n TU' := fun x h ↦ hW' x (tw.apply_left h)
      have hT' : BelowBound n T' := fun x h ↦ hTU' x (tu.apply_left h)
      have hUV' : BelowBound n UV := fun x h ↦ hW' x (tuv.apply_right h)
      have hUa : UV a = false := h₄.apply_disjoint hT
      rw [νleft h₁ hTU hT, νleft h₂ hW (h₁.apply_left hT), νold h₃ hUV hUa, νleft h₄ hW hT]
      exact respectsAssoc_of_pentagon hL
        (hmain h₁ hTU hT ta tu tua hT' hTU') (hmain h₂ hW _ tua tw twa hTU' hW')
        (hα tu tw h₃ tuv hTU' hUV' hW') (hmain h₄ hW hT ta tuv tuva hT' hW')
    have hmid : ∀ {T U V TU UV W} (h₁ : IsColourSum T U TU) (h₂ : IsColourSum TU V W)
        (h₃ : IsColourSum U V UV) (h₄ : IsColourSum T UV W) (hTU : BelowBound (n + 1) TU)
        (hUV : BelowBound (n + 1) UV) (hW : BelowBound (n + 1) W), U a = true →
        RespectsAssoc (ν' h₁ hTU) (ν' h₂ hW) (ν' h₃ hUV) (ν' h₄ hW) := by
      intro T U V TU UV W h₁ h₂ h₃ h₄ hTU hUV hW hU
      obtain ⟨TV, tv, utv⟩ := h₁.exists_middle h₂
      have hTV : BelowBound (n + 1) TV := le (fun x h ↦ utv.apply_right h) hW
      exact respectsAssoc_of_hexagon (hσ' h₁ h₁.symm hTU) (hσ' h₄ h₄.symm hW)
        (hσ' tv tv.symm hTV) (hfirst h₃ h₄.symm tv.symm utv hUV hTV hW hU)
        (hfirst h₁.symm h₂ tv utv hTU hTV hW hU)
    refine ⟨ν', hσ', fun {T U V TU UV W} h₁ h₂ h₃ h₄ hTU hUV hW ↦ ?_, fun {S} s hS ↦ ?_⟩
    · beta_reduce
      cases hA : W a
      · rw [νold h₁ hTU (h₂.apply_eq_false hA).1, νold h₂ hW hA,
          νold h₃ hUV (h₄.apply_eq_false hA).2, νold h₄ hW hA]
        exact hα h₁ h₂ h₃ h₄ _ _ _
      · rcases h₂.apply_or hA with h | hV
        · rcases h₁.apply_or h with hT | hU
          · exact hfirst h₁ h₂ h₃ h₄ hTU hUV hW hT
          · exact hmid h₁ h₂ h₃ h₄ hTU hUV hW hU
        · obtain ⟨VT, vt, vtu⟩ := h₂.symm.exists_left' h₁
          have hVT : BelowBound (n + 1) VT := le (fun x h ↦ vtu.apply_left h) hW
          exact respectsAssoc_of_hexagon' (hσ' vt vt.symm hVT) (hσ' h₂.symm h₂ hW)
            (hσ' h₃.symm h₃ hUV) (hfirst vt vtu h₁ h₂.symm hVT hTU hW hV)
            (hmid vt.symm vtu h₃.symm h₄ hVT hUV hW hV)
    · beta_reduce
      cases hA : S a
      · rw [νold s hS hA]
        exact hυ s _
      · obtain ⟨S', sa, hS'a⟩ := hs.exists_rest hA
        have hS'' : BelowBound n S' := below (le (fun x h ↦ sa.apply_right h) hS) hS'a
        have hEa := hE.sum S'
        have key : ∀ {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j) X Z,
            (((main s.symm hS hA).row p q g).iso h X Z).hom =
              ((((u s).symm s.symm).row p q g).iso h X Z).hom := fun {p q} g {i j} h X Z ↦
          iso_eq_of_respectsAssoc hL
            (hmain s.symm hS hA sa hEa.symm sa hS'' hS'')
            (respectsAssoc_of_unit_right hL (top a sa hS'')
              (hu (hE.sum (single a))) (hu hEa) (hu s))
            (fun {p q} g {i j} h Y Z ↦ by
              refine (cancel_epi ((L'.level p q g).σ hEa hEa.symm h _ _).hom).1 ?_
              refine (hσ hEa hEa.symm hS'' p q g h Z Y).symm.trans
                (Eq.trans ?_ (respectsSymm_symm (u hEa) hEa.symm p q g h Z Y))
              exact congrArg (· ≫ _) ((hυ hEa hS'').iso_eq hL (hu hEa) g h Z Y))
            g h X Z
        rw [νright s hS hA]
        intro p q g i j h X
        have e : ((((main s.symm hS hA).symm s).rowView p q g).iso h
              ((L.one hE).cell i j h p q g) X).hom =
            (((u s).rowView p q g).iso h ((L.one hE).cell i j h p q g) X).hom := by
          refine Eq.trans ?_ (LevelHom.Comparison.symm_symm ((u s).rowView p q g) s.symm h _ X)
          exact congrArg (fun f ↦ _ ≫ f ≫ _) (key g h X _)
        have hs' := hu s p q g h X
        erw [← e] at hs'
        exact hs'

end BraidedDualizability.BrTensModel

end
