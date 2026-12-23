/-
Sequences of stabilisations with as many steps of each type give moves of diagrams.
-/
import Canon.Trisection.Proofs.Move.TripleSum

/-!
# Sequences of typed stabilisations

Two successive stabilisations can be exchanged up to a diffeomorphism, so a sequence with equally
many steps of the three types is carried to one in groups of three, and each group is one
stabilisation of diagrams.

## Main definitions and results

* `HandleCalculus.TypedStabilisations`: sequences with the numbers of steps of each type.
* `HandleCalculus.exists_typedStabilisations`: every sequence has such numbers.
* `HandleCalculus.exists_isSumMaps_of_type`: one stabilisation is a connected sum with a block.
* `HandleCalculus.eqvGen_of_typedStabilisations`: equally many steps of each type give moves.
-/

open Set Function Metric Filter Topology Canon Relation Manifold Module
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

section Sequences

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]
  {o : Manifold.Orientation (𝓡 4) M} {P A B P' : Fin 3 → Set M} {i l : Fin 3} {n : Fin 3 → ℕ}

/-- A sequence of stabilisations from `P`, with `n c` steps of type `c`. -/
inductive TypedStabilisations (o : Manifold.Orientation (𝓡 4) M) (P : Fin 3 → Set M) :
    (Fin 3 → ℕ) → (Fin 3 → Set M) → Prop
  | refl : TypedStabilisations o P 0 P
  | tail {n : Fin 3 → ℕ} {i : Fin 3} {A B : Fin 3 → Set M} :
      TypedStabilisations o P n A → IsStabilisationOfType o i A B →
        TypedStabilisations o P (n + Pi.single i 1) B

omit [T2Space M] in
/-- Every sequence of stabilisations has numbers of steps of each type. -/
theorem exists_typedStabilisations (h : ReflTransGen (IsStabilisation o) P P') :
    ∃ n, TypedStabilisations o P n P' := by
  induction h with
  | refl => exact ⟨0, .refl⟩
  | tail _ hs ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨i, hi⟩ := isStabilisation_iff_exists_type.1 hs
    exact ⟨_, hn.tail hi⟩

/-- A sequence of stabilisations of a trisection ends in a trisection. -/
theorem TypedStabilisations.isTrisection {g : ℕ} {k : Fin 3 → ℕ}
    (h : TypedStabilisations o P n P') (hP : IsTrisection g k P) :
    IsTrisection (g + ∑ c, n c) (k + n) P' := by
  induction h with
  | refl => simpa using hP
  | @tail n i A B _ hs ih =>
    have h1 := hs.isTrisection ih
    have e : g + ∑ c, n c + 1 = g + ∑ c, (n + Pi.single i 1 : Fin 3 → ℕ) c := by
      simp [Finset.sum_add_distrib, Finset.sum_pi_single', add_assoc]
    rw [e, add_assoc] at h1
    exact h1

/-- Two successive stabilisations are exchanged up to a diffeomorphism. -/
theorem IsStabilisationOfType.exists_swap (hP : IsLocallyTrisected P)
    (h₁ : IsStabilisationOfType o l P A) (h₂ : IsStabilisationOfType o i A B) :
    ∃ C B', IsStabilisationOfType o i P C ∧ IsStabilisationOfType o l C B' ∧ IsCarried o B B' := by
  obtain ⟨φA, φB, hA, hB, hd, hoA, hoB⟩ := hP.exists_disjoint_charts o
  obtain ⟨Q₁, hQ₁, hc₁⟩ := h₁.exists_carried hP
  have hR := hQ₁.isStabilisationOfType hA hoA
  obtain ⟨Q₂, hQ₂, hc₂⟩ := exists_isCarried_localReplace h₂ (hc₁ φA hA hoA)
    ((isStabilisation_iff_exists_type.2 ⟨_, hR⟩).isLocallyTrisected hP)
  have hc := hc₂ φB (hB.localReplace hd) hoB
  rw [localReplace_comm Q₁ Q₂ hd] at hc
  exact ⟨_, _, hQ₂.isStabilisationOfType hB hoB,
    hQ₁.isStabilisationOfType (hA.localReplace hd.symm) hoA, hc⟩

/-- A last step is carried to a first one. -/
theorem TypedStabilisations.exists_push (h : TypedStabilisations o P n A)
    (hP : IsLocallyTrisected P) (hB : IsStabilisationOfType o i A B) :
    ∃ P₁ B', IsStabilisationOfType o i P P₁ ∧ TypedStabilisations o P₁ n B' ∧
      IsCarried o B B' := by
  induction h generalizing B i with
  | refl => exact ⟨B, B, hB, .refl, IsCarried.refl o B⟩
  | @tail n l A₀ A hseq hs ih =>
    have hA₀ : IsLocallyTrisected A₀ := by
      clear ih hs
      induction hseq with
      | refl => exact hP
      | tail _ hs' ih' => exact (isStabilisation_iff_exists_type.2 ⟨_, hs'⟩).isLocallyTrisected ih'
    obtain ⟨C, B₁, hC, hB₁, hc⟩ := hs.exists_swap hA₀ hB
    obtain ⟨P₁, C', hP₁, hseq', F, hF, hFe⟩ := ih hC
    have h' := hB₁.image hF
    rw [show (fun c => F '' C c) = C' from funext hFe] at h'
    exact ⟨P₁, _, hP₁, hseq'.tail h', hc.trans ⟨F, hF, fun _ => rfl⟩⟩

/-- A sequence with a step of type `i` is carried to one that starts with such a step. -/
theorem TypedStabilisations.exists_first (h : TypedStabilisations o P n P')
    (hP : IsLocallyTrisected P) (hi : 0 < n i) :
    ∃ m P₁ P'', m + Pi.single i 1 = n ∧ IsStabilisationOfType o i P P₁ ∧
      TypedStabilisations o P₁ m P'' ∧ IsCarried o P' P'' := by
  induction h with
  | refl => simp at hi
  | @tail n l A B hseq hs ih =>
    by_cases hn : 0 < n i
    · obtain ⟨m, P₁, A', hm, h₁, hseq', F, hF, hFe⟩ := ih hn
      have h' := hs.image hF
      rw [show (fun c => F '' A c) = A' from funext hFe] at h'
      exact ⟨m + Pi.single l 1, P₁, _, by rw [← hm, add_right_comm], h₁, hseq'.tail h',
        F, hF, fun _ => rfl⟩
    · obtain rfl : l = i := by
        by_contra hne
        simp [Pi.single_eq_of_ne (Ne.symm hne)] at hi
        exact hn hi
      obtain ⟨P₁, B', h₁, hseq', hc⟩ := hseq.exists_push hP hs
      exact ⟨n, P₁, B', rfl, h₁, hseq', hc⟩

end Sequences

variable {T T' : Trisection.Diagram} {X : Manifold.OrientedManifold.{0} (𝓡 4)}
  {Φ : T.surface.carrier × E2 → X.carrier} {Φ' : T'.surface.carrier × E2 → X.carrier}
  {P P' : Fin 3 → Set X.carrier}

/-- **The diagram of one stabilisation of type `i`** is, up to diffeomorphisms, isotopies and
slides, a connected sum with one block of the colour `i + 2`. -/
theorem exists_isSumMaps_of_type {i : Fin 3} (h : IsDiagramTube T X Φ P)
    (h₁ : IsStabilisationOfType X.orientation i P P') (h' : IsDiagramTube T' X Φ' P') :
    ∃ (T₀ D : Trisection.Diagram) (A : Circle × ℝ → T₀.surface.carrier)
      (e : ℂ → T.surface.carrier) (e₀ : ℂ → T₀.surface.carrier)
      (f : T.surface.carrier → D.surface.carrier) (f₀ : T₀.surface.carrier → D.surface.carrier),
      T₀.genus = 1 ∧ T₀.k = Pi.single i 1 ∧ IsBlock (i + 2) T₀.system A ∧
      IsSumMaps T T₀ D e e₀ f f₀ ∧ EqvGen IsSameGenusMove D T' := by
  have := h.compactSpace
  have hP := h.isTrisection
  obtain ⟨Q, hQ, hc⟩ := h₁.exists_carried hP.isLocallyTrisected
  obtain ⟨φ, hφ, hφo, hφZ⟩ := exists_chart_off_systems h
  obtain ⟨T₀, D, ΦD, A, e, e₀, f, f₀, hD, -, -, hg, hk, hblk, hm, -⟩ :=
    exists_sumBlock h hQ hφ hφo ((hQ.isStabilisationOfType hφ hφo).isTrisection hP)
      (Z := ⋃ c, T.system c) (fun c => subset_iUnion T.system c) hφZ
  obtain ⟨F, hF, hFe⟩ := IsCarried.symm (hc φ hφ hφo)
  exact ⟨T₀, D, A, e, e₀, f, f₀, hg, hk, hblk, hm, eqvGen_of_pieces hD h' hF hFe⟩

/-- Moves which keep the genus are moves. -/
theorem eqvGen_move_of_isSameGenusMove {S S' : Trisection.Diagram}
    (h : EqvGen IsSameGenusMove S S') :
    EqvGen (fun R R' => Trisection.IsDiffeomorphic R R' ∨ Trisection.IsIsotopic R R' ∨
      Trisection.IsMove R R') S S' := by
  induction h with
  | rel a b hab => exact .rel _ _ (hab.imp_right fun h1 => h1.imp_right Or.inl)
  | refl a => exact .refl a
  | symm a b _ ih => exact .symm _ _ ih
  | trans a b c _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- **Equally many stabilisations of each type** relate the diagrams by diffeomorphisms,
isotopies and moves. -/
theorem eqvGen_of_typedStabilisations {n : Fin 3 → ℕ} (h : IsDiagramTube T X Φ P)
    (hs : TypedStabilisations X.orientation P n P') (hn : n 0 = n 1 ∧ n 1 = n 2)
    (h' : IsDiagramTube T' X Φ' P') :
    EqvGen (fun S S' => Trisection.IsDiffeomorphic S S' ∨ Trisection.IsIsotopic S S' ∨
      Trisection.IsMove S S') T T' := by
  induction hm : n 0 generalizing n T T' P P' with
  | zero =>
    obtain rfl : n = 0 := by
      funext c
      fin_cases c <;> simp <;> omega
    have hPP : P' = P := by
      generalize h0 : (0 : Fin 3 → ℕ) = z at hs
      cases hs with
      | refl => rfl
      | @tail m i A B _ _ => simpa using congrFun h0 i
    subst hPP
    refine eqvGen_move_of_isSameGenusMove
      (eqvGen_of_pieces h h' (Manifold.Orientation.preserves_diffeomorph_refl X.orientation)
        fun c => ?_)
    simp
  | succ m ih =>
    have := h.compactSpace
    have hP := h.isTrisection
    obtain ⟨m₁, P₁, A₁, e₁, h₁, hs₁, hc₁⟩ := hs.exists_first (i := 0) hP.isLocallyTrisected
      (by omega)
    have hP₁ := h₁.isTrisection hP
    have e₁' := fun c => congrFun e₁ c
    simp only [Pi.add_apply] at e₁'
    obtain ⟨m₂, P₂, A₂, e₂, h₂, hs₂, hc₂⟩ := hs₁.exists_first (i := 1) hP₁.isLocallyTrisected (by
      have := e₁' 1
      simp at this
      omega)
    have hP₂ := h₂.isTrisection hP₁
    have e₂' := fun c => congrFun e₂ c
    simp only [Pi.add_apply] at e₂'
    obtain ⟨m₃, P₃, A₃, e₃, h₃, hs₃, hc₃⟩ := hs₂.exists_first (i := 2) hP₂.isLocallyTrisected (by
      have := e₁' 2
      have := e₂' 2
      simp at *
      omega)
    have e₃' := fun c => congrFun e₃ c
    simp only [Pi.add_apply] at e₃'
    obtain ⟨T₃, Φ₃, -, -, hT₃⟩ := IsTrisection.exists_diagramTube (h₃.isTrisection hP₂)
    obtain ⟨D, hD, hDT⟩ := exists_isStabilisation_of_types h h₁ h₂ h₃ (by decide) (by decide)
      (by decide) hT₃
    obtain ⟨F, hF, hFe⟩ := hc₁.trans (hc₂.trans hc₃)
    have h'' := h'.map hF
    rw [show (fun c => F '' P' c) = A₃ from funext hFe] at h''
    refine EqvGen.trans _ _ _ (EqvGen.rel _ _ (Or.inr (Or.inr (Or.inr (Or.inl hD)))))
      (EqvGen.trans _ _ _ (eqvGen_move_of_isSameGenusMove hDT) (ih hT₃ hs₃ ?_ h'' ?_))
    all_goals
      have := e₁' 0
      have := e₁' 1
      have := e₁' 2
      have := e₂' 0
      have := e₂' 1
      have := e₂' 2
      have := e₃' 0
      have := e₃' 1
      have := e₃' 2
      simp at *
      omega

end HandleCalculus

end
