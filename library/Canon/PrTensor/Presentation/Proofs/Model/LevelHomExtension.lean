import Canon.PrTensor.Presentation.Proofs.Model.ColourInduction
import Canon.PrTensor.Presentation.Proofs.Model.LevelBases
import Canon.PrTensor.Presentation.Proofs.Model.UnitComparison

/-!
# Morphisms of level diagrams from morphisms at the points

Given Morita level diagrams and a collage morphism for each colour, a level morphism restricting to
them is built by splitting off the top colour; pentagon and hexagons carry coherence along.

Original citation: Segal, Categories and cohomology theories.
See more: Douglas, Schommer-Pries, Snyder, Dualizable tensor categories, Section 2.2; Mandell, An
inverse K-theory functor, arXiv:1002.3622, Construction 3.1 with Variant 3.4 (after Segal, 1974).
-/

noncomputable section

open CategoryTheory Limits

namespace BraidedDualizability.TensModel

open Canon

universe u

variable {k : Type u} [Field k] {m : ℕ} {P : Type} [Preorder P] {L L' : LevelData k m P}

namespace LevelHom

namespace Comparison

variable {hom : ∀ S : Fin m → Bool, CollageHom (L.collage S) (L'.collage S)}
  {E T U V TU UV W : Fin m → Bool}

/-- In an associativity square the outer comparison is unique given the other three. -/
theorem iso_eq_of_respectsAssoc {h₁ : IsColourSum T U TU} {h₂ : IsColourSum TU V W}
    {h₃ : IsColourSum U V UV} {h₄ : IsColourSum T UV W}
    (hb : ∀ i j h, IsBase k ((L.prod h₁).pairs i j h)) {e₁ : Comparison hom h₁}
    {e e' : Comparison hom h₂} {e₃ e₃' : Comparison hom h₃} {e₄ : Comparison hom h₄}
    (h : RespectsAssoc e₁ e e₃ e₄) (h' : RespectsAssoc e₁ e' e₃' e₄)
    (w₃ : ∀ {i j : P} (h : i ≤ j) (Y : (L.collage U).Cell i j h) (Z : (L.collage V).Cell i j h),
      (e₃.iso h Y Z).hom = (e₃'.iso h Y Z).hom)
    {i j : P} (hij : i ≤ j) (X : (L.collage TU).Cell i j hij) (Z : (L.collage V).Cell i j hij) :
    (e.iso hij X Z).hom = (e'.iso hij X Z).hom := by
  refine (hb i j hij).app_eq
    (((hom TU).cocontinuous i j hij).comp
      ((L'.prod h₂).cocontinuous_right i j hij (((hom V).app i j hij).obj Z)))
    (((L.prod h₂).cocontinuous_right i j hij Z).comp ((hom W).cocontinuous i j hij))
    (fun X => (e.iso hij X Z).hom) (fun X => (e'.iso hij X Z).hom)
    (fun {X X'} f => ?_) (fun {X X'} f => ?_) (fun x => ?_) X
  · change (((L'.prod h₂).functor i j hij).map _).app _ ≫ _ =
      _ ≫ ((hom W).app i j hij).map ((((L.prod h₂).functor i j hij).map f).app Z)
    simp only [CollageProduct.map_app]
    exact e.iso_naturality_left hij f Z
  · change (((L'.prod h₂).functor i j hij).map _).app _ ≫ _ =
      _ ≫ ((hom W).app i j hij).map ((((L.prod h₂).functor i j hij).map f).app Z)
    simp only [CollageProduct.map_app]
    exact e'.iso_naturality_left hij f Z
  · obtain ⟨X, Y⟩ := x
    have : IsIso ((L'.prod h₂).map hij (e₁.iso hij X Y).hom
        (𝟙 (((hom V).app i j hij).obj Z))) :=
      inferInstanceAs (IsIso (((L'.prod h₂).pairs i j hij).map
        ((Iso.prod (e₁.iso hij X Y) (Iso.refl _)).hom)))
    change (e.iso hij (L.times h₁ hij X Y) Z).hom = (e'.iso hij (L.times h₁ hij X Y) Z).hom
    rw [← cancel_mono (((hom W).app i j hij).map (L.α h₁ h₂ h₃ h₄ hij X Y Z).hom),
      ← cancel_epi ((L'.prod h₂).map hij (e₁.iso hij X Y).hom
        (𝟙 (((hom V).app i j hij).obj Z))), h hij X Y Z, h' hij X Y Z, w₃ hij Y Z]

variable {hE : IsColourEmpty E} {o : ∀ {i j : P} (h : i ≤ j),
  (L'.one hE).cell i j h ≅ ((hom E).app i j h).obj ((L.one hE).cell i j h)}

/-- Comparisons which respect the unit isomorphisms respect associativity with the empty colour
last. -/
theorem respectsAssoc_of_unit_right (hL : L.IsUnitCollage) {s : IsColourSum T U W}
    (e : Comparison hom s) {tE : IsColourSum E T T} {uE : IsColourSum E U U}
    {wE : IsColourSum E W W} {uT : Comparison hom tE} {uU : Comparison hom uE}
    {uW : Comparison hom wE} (hT : RespectsUnit (o := o) uT) (hU : RespectsUnit (o := o) uU)
    (hW : RespectsUnit (o := o) uW) :
    RespectsAssoc e (uW.symm wE.symm) (uU.symm uE.symm) e := by
  have first : RespectsAssoc (uT.symm tE.symm) e uU e :=
    respectsAssoc_of_hexagon (ef' := uT) (eg' := e) (eq' := e.symm s.symm) (e₂ := e)
      (e₃ := e.symm s.symm) (e₅ := uW)
      (RespectsSymm.swap (respectsSymm_symm uT tE.symm)) (respectsSymm_symm e s.symm)
      (respectsSymm_symm e s.symm) (respectsAssoc_of_unit hL hU (e.symm s.symm) hW)
      (respectsAssoc_of_unit hL hT e hW)
  exact respectsAssoc_of_hexagon' (ea := uT) (et := e) (ef' := uT.symm tE.symm) (eg' := uU)
    (eq' := uU.symm uE.symm) (e₂ := uW) (e₃ := uW.symm wE.symm) (e₅ := e)
    (respectsSymm_symm uT tE.symm) (respectsSymm_symm uW wE.symm)
    (respectsSymm_symm uU uE.symm) (respectsAssoc_of_unit hL hT e hW) first

end Comparison

variable {single : Fin m → Fin m → Bool} (hs : IsSingleColour single)

include hs in
/-- Collage morphisms at singletons are part of a family over all subsets. -/
theorem exists_collageHom_family (hL : L.IsMoritaLevel) (hL' : L'.IsMoritaLevel)
    {E : Fin m → Bool} (hE : IsColourEmpty E)
    (H : ∀ a, CollageHom (L.collage (single a)) (L'.collage (single a)))
    (H₀ : CollageHom (L.collage E) (L'.collage E)) :
    ∃ hom : ∀ S, CollageHom (L.collage S) (L'.collage S),
      (∀ a, hom (single a) = H a) ∧ hom E = H₀ := by
  classical
  have key : ∀ (n : ℕ) (S : Fin m → Bool), (∀ x : Fin m, S x = true → x.1 < n) →
      Nonempty (CollageHom (L.collage S) (L'.collage S)) := by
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
        obtain ⟨G', -⟩ := CollageProductHom.exists_hom (Φ := L.prod s) (Φ' := L'.prod s)
          (hL.isDeligneProduct s) (hL.isBase_pairs s) (hL'.isDeligneProduct s)
          (hL'.isBase_pairs s) (H x) G
        exact ⟨G'⟩
      · exact ih S fun y hy ↦ lt_of_le_of_ne (Nat.lt_succ_iff.1 (hS y hy))
          fun e ↦ hn ⟨y, hy, e⟩
  have hex : ∀ S, ∃ G : CollageHom (L.collage S) (L'.collage S),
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

/-- Every member of the subset is less than `n`. -/
abbrev BelowBound (n : ℕ) (S : Fin m → Bool) : Prop := ∀ x : Fin m, S x = true → x.1 < n

include hs in
/-- The morphisms at all subsets can be chosen to be products of those at their largest point and
at the other points. -/
theorem exists_collageHom_products (hL : L.IsMoritaLevel) (hL' : L'.IsMoritaLevel)
    {E : Fin m → Bool} (hE : IsColourEmpty E)
    (H : ∀ a, CollageHom (L.collage (single a)) (L'.collage (single a)))
    (H₀ : CollageHom (L.collage E) (L'.collage E)) :
    ∃ hom : ∀ S, CollageHom (L.collage S) (L'.collage S),
      (∀ a, hom (single a) = H a) ∧ hom E = H₀ ∧
      ∀ (b : Fin m) (S' S : Fin m → Bool) (s : IsColourSum (single b) S' S),
        BelowBound b.1 S' → ¬ IsColourEmpty S' → Nonempty (Comparison hom s) := by
  classical
  suffices h : ∀ n : ℕ, ∃ hom : ∀ S, CollageHom (L.collage S) (L'.collage S),
      (∀ a, hom (single a) = H a) ∧ hom E = H₀ ∧
      ∀ (b : Fin m) (S' S : Fin m → Bool) (s : IsColourSum (single b) S' S), b.1 < n →
        BelowBound b.1 S' → ¬ IsColourEmpty S' → Nonempty (Comparison hom s) by
    obtain ⟨hom, h₁, h₂, h₃⟩ := h m
    exact ⟨hom, h₁, h₂, fun b S' S s ↦ h₃ b S' S s b.2⟩
  intro n
  induction n with
  | zero =>
    obtain ⟨hom, h₁, h₂⟩ := exists_collageHom_family hs hL hL' hE H H₀
    exact ⟨hom, h₁, h₂, fun b _ _ _ hb ↦ absurd hb (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨hom, h₁, h₂, h₃⟩ := ih
    by_cases hn : n < m
    swap
    · exact ⟨hom, h₁, h₂, fun b S' S s hb ↦ h₃ b S' S s (lt_of_lt_of_le b.2 (not_lt.1 hn))⟩
    let a : Fin m := ⟨n, hn⟩
    have hex : ∀ S, ∃ G : CollageHom (L.collage S) (L'.collage S),
        (∀ S' (s : IsColourSum (single a) S' S), BelowBound n S' → ¬ IsColourEmpty S' →
          Nonempty (CollageProductHom (L.prod s) (L'.prod s) (hom (single a)) (hom S') G)) ∧
        ((∀ S', IsColourSum (single a) S' S → BelowBound n S' → IsColourEmpty S') →
          G = hom S) := fun S ↦ by
      by_cases h : ∃ S', IsColourSum (single a) S' S ∧ BelowBound n S' ∧ ¬ IsColourEmpty S'
      · obtain ⟨S', s, hS', hne⟩ := h
        obtain ⟨G, hG⟩ := CollageProductHom.exists_hom (Φ := L.prod s) (Φ' := L'.prod s)
          (hL.isDeligneProduct s) (hL.isBase_pairs s) (hL'.isDeligneProduct s)
          (hL'.isBase_pairs s) (hom (single a)) (hom S')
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
    change Nonempty (CollageProductHom (L.prod s) (L'.prod s) (hom' (single b)) (hom' S') (hom' S))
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

variable {hom : ∀ S : Fin m → Bool, CollageHom (L.collage S) (L'.collage S)}
  {E : Fin m → Bool} {hE : IsColourEmpty E}
  {o : ∀ {i j : P} (h : i ≤ j),
    (L'.one hE).cell i j h ≅ ((hom E).app i j h).obj ((L.one hE).cell i j h)}

open Comparison in
include hs in
/-- From comparisons for splitting off the top point, coherent comparisons for every splitting. -/
theorem exists_comparisons (hL : L.IsMoritaLevel)
    (u : ∀ {S : Fin m → Bool} (s : IsColourSum E S S), Comparison hom s)
    (hu : ∀ {S : Fin m → Bool} (s : IsColourSum E S S), RespectsUnit (o := o) (u s))
    (e₀ : Comparison hom (hE.sum E)) (hu₀ : RespectsUnit (o := o) e₀)
    (hσ₀ : RespectsSymm e₀ e₀) (hα₀ : RespectsAssoc e₀ e₀ e₀ e₀)
    (top : ∀ (b : Fin m) {S' S : Fin m → Bool} (s : IsColourSum (single b) S' S),
      BelowBound b.1 S' → Comparison hom s) (n : ℕ) :
    ∃ ν : ∀ {T U W : Fin m → Bool} (s : IsColourSum T U W), BelowBound n W → Comparison hom s,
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
        BelowBound 0 W → Comparison hom s := fun {T U W} s h ↦ by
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
        ∃ e : Comparison hom s, ∀ {T' W'} (ta : IsColourSum (single a) T' T)
          (tw : IsColourSum T' U W') (wa : IsColourSum (single a) W' W)
          (hT' : BelowBound n T') (hW' : BelowBound n W'),
          RespectsAssoc (top a ta hT') e (ν tw hW') (top a wa hW') := by
      intro T U W s hW hT
      obtain ⟨T', ta, hT'a⟩ := hs.exists_rest hT
      obtain ⟨W', tw, wa⟩ := ta.exists_left s
      have hW' : BelowBound n W' := below (le (fun x h ↦ wa.apply_right h) hW)
        (wa.apply_disjoint (hs.apply_self a))
      have hT' : BelowBound n T' := fun x h ↦ hW' x (tw.apply_left h)
      obtain ⟨e, he⟩ := exists_respectsAssoc (h₂ := s) (hL.isBase_pairs ta)
        (top a ta hT') (ν tw hW') (top a wa hW')
      refine ⟨e, fun {T'' W''} ta' tw' wa' _ _ ↦ ?_⟩
      obtain rfl := ta.right_unique ta'
      obtain rfl := tw.total_unique tw'
      exact he
    choose main hmain using @hmain
    let ν' : ∀ {T U W : Fin m → Bool} (s : IsColourSum T U W),
        BelowBound (n + 1) W → Comparison hom s := fun {T U W} s hW ↦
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
      exact respectsAssoc_of_pentagon (hL.isBase_pairs ta)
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
        have key : ∀ {i j : P} (h : i ≤ j) X Z, ((main s.symm hS hA).iso h X Z).hom =
            (((u s).symm s.symm).iso h X Z).hom := fun {i j} h X Z ↦
          iso_eq_of_respectsAssoc (hL.isBase_pairs sa)
            (hmain s.symm hS hA sa hEa.symm sa hS'' hS'')
            (respectsAssoc_of_unit_right hL.isUnitCollage (top a sa hS'')
              (hu (hE.sum (single a))) (hu hEa) (hu s))
            (fun {i j} h Y Z ↦ by
              rw [← cancel_epi (L'.σ hEa hEa.symm h _ _).hom, ← hσ hEa hEa.symm hS'' h Z Y,
                ← respectsSymm_symm (u hEa) hEa.symm h Z Y,
                (hυ hEa hS'').iso_eq hL.isUnitCollage (hu hEa)])
            h X Z
        rw [νright s hS hA]
        intro i j h X
        rw [← hu s h X, ← symm_symm (u s) s.symm h _ X]
        simp only [Comparison.symm, Iso.trans_hom, Functor.mapIso_hom, key]

open Comparison in
/-- A morphism on one colour yields the unit and product comparisons at the empty subset. -/
theorem exists_empty_comparisons {φ : ColourMap 1 m}
    (F : LevelHom (L.pullback φ OrderHom.id) (L'.pullback φ OrderHom.id))
    (hE : IsColourEmpty (φ.toFun fun _ ↦ false))
    (hom : ∀ S, CollageHom (L.collage S) (L'.collage S))
    (h : hom (φ.toFun fun _ ↦ false) = F.hom fun _ ↦ false) :
    ∃ o : ∀ {i j : P} (h : i ≤ j),
        (L'.one hE).cell i j h ≅ ((hom _).app i j h).obj ((L.one hE).cell i j h),
      (∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l),
        ((L'.one hE).compIso h h').hom ≫ (o (h.trans h')).hom =
          (L'.collage _).mulHom h h' (o h).hom (o h').hom ≫ ((hom _).μ h h' _ _).hom ≫
            ((hom _).app i l (h.trans h')).map ((L.one hE).compIso h h').hom) ∧
      (∀ i, ((L'.one hE).unitIso i).hom ≫ (o le_rfl).hom =
        ((hom _).ε i).hom ≫ ((hom _).app i i le_rfl).map ((L.one hE).unitIso i).hom) ∧
      ∃ e : Comparison hom (hE.sum _),
        RespectsUnit (o := o) e ∧ RespectsSymm e e ∧ RespectsAssoc e e e e := by
  unfold RespectsUnit RespectsSymm RespectsAssoc Comparison
  generalize hom (φ.toFun fun _ ↦ false) = H at h ⊢
  subst h
  have e₀ : IsColourEmpty fun _ : Fin 1 ↦ false := fun _ ↦ rfl
  let s := e₀.sum fun _ ↦ false
  exact ⟨fun h ↦ F.oneIso e₀ h, fun h h' ↦ F.oneIso_comp e₀ h h',
    fun i ↦ F.oneIso_unit e₀ i,
    { iso := fun h X Y ↦ F.ν s h X Y
      iso_naturality := fun {_ _} h {_ _} f {_ _} g ↦ F.ν_naturality s h f g
      iso_comp := fun h h' ↦ F.ν_comp s h h'
      iso_unit := fun i ↦ F.ν_unit s i },
    fun _ _ h X ↦ F.ν_υ e₀ s h X, fun _ _ h X Y ↦ F.ν_σ s s h X Y,
    fun _ _ h X Y Z ↦ F.ν_α s s s s h X Y Z⟩

open Comparison in
/-- Level morphisms on the single colours come from one on all colours. -/
theorem exists_levelHom (hL : L.IsMoritaLevel) (hL' : L'.IsMoritaLevel)
    (φ : Fin m → ColourMap 1 m) (hφ : IsSingleColour fun a ↦ (φ a).toFun fun _ ↦ true)
    (F : ∀ a, LevelHom (L.pullback (φ a) OrderHom.id) (L'.pullback (φ a) OrderHom.id))
    (a₀ : Fin m) :
    ∃ G : LevelHom L L', ∀ a, G.hom ((φ a).toFun fun _ ↦ true) = (F a).hom fun _ ↦ true := by
  classical
  let E : Fin m → Bool := (φ a₀).toFun fun _ ↦ false
  have hE : IsColourEmpty E := (φ a₀).map_empty fun _ ↦ rfl
  obtain ⟨hom, hsingle, hhom, hprod⟩ := exists_collageHom_products hφ hL hL' hE
    (fun a ↦ (F a).hom fun _ ↦ true) ((F a₀).hom fun _ ↦ false)
  obtain ⟨o, o_comp, o_unit, e₀, hu₀, hσ₀, hα₀⟩ := exists_empty_comparisons (F a₀) hE hom hhom
  choose u hu using fun S (s : IsColourSum E S S) ↦
    exists_respectsUnit (o := o) s hL.isUnitCollage o_comp o_unit
  have htop : ∀ (b : Fin m) {S' S : Fin m → Bool}
      (s : IsColourSum ((φ b).toFun fun _ ↦ true) S' S), BelowBound b.1 S' →
      Nonempty (Comparison hom s) := fun b {S' S} s hS' ↦ by
    by_cases h : IsColourEmpty S'
    · obtain rfl : S' = E := funext fun x ↦ (h x).trans (hE x).symm
      obtain rfl := ((hE.sum _).symm).total_unique s
      exact ⟨(u _ (hE.sum _)).symm _⟩
    · exact hprod b S' S s hS' h
  obtain ⟨ν, hσ, hα, hυ⟩ := exists_comparisons hφ hL (fun {S} s ↦ u S s) (fun {S} s ↦ hu S s)
    e₀ hu₀ hσ₀ hα₀ (fun b {S' S} s h ↦ (htop b s h).some) m
  have hm : ∀ S : Fin m → Bool, BelowBound m S := fun S x _ ↦ x.2
  have eqE : ∀ {S}, IsColourEmpty S → S = E := fun h ↦ funext fun x ↦ (h x).trans (hE x).symm
  let oneIso : ∀ {S : Fin m → Bool} (hS : IsColourEmpty S) {i j : P} (h : i ≤ j),
      (L'.one hS).cell i j h ≅ ((hom S).app i j h).obj ((L.one hS).cell i j h) :=
    fun {S} hS {i j} h ↦ by
      obtain rfl := eqE hS
      exact o h
  refine ⟨{
    hom := hom
    ν := fun {_ _ _} s {_ _} h X Y ↦ (ν s (hm _)).iso h X Y
    oneIso := oneIso
    ν_naturality := fun {_ _ _} s {_ _} h {_ _} f {_ _} g ↦ (ν s (hm _)).iso_naturality h f g
    ν_comp := fun {_ _ _} s {_ _ _} h h' ↦ (ν s (hm _)).iso_comp h h'
    ν_unit := fun s i ↦ (ν s (hm _)).iso_unit i
    oneIso_comp := fun {S} hS {i j l} h h' ↦ by obtain rfl := eqE hS; exact o_comp h h'
    oneIso_unit := fun {S} hS i ↦ by obtain rfl := eqE hS; exact o_unit i
    ν_α := fun {_ _ _ _ _ _} h₁ h₂ h₃ h₄ {_ _} h ↦ hα h₁ h₂ h₃ h₄ (hm _) (hm _) (hm _) h
    ν_σ := fun {_ _ _} h₁ h₂ {_ _} h ↦ hσ h₁ h₂ (hm _) h
    ν_υ := fun {E' S} hE' s {i j} h ↦ by obtain rfl := eqE hE'; exact hυ s (hm _) h }, hsingle⟩

end LevelHom

end BraidedDualizability.TensModel

end
