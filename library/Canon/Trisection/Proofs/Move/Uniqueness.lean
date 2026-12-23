/-
Diagrams of diffeomorphic manifolds, from the stable uniqueness of trisections.
-/
import Canon.Lemmas.Bordism.CollarReparam
import Canon.Trisection.Proofs.Move.Balanced
import Canon.Trisection.Proofs.Move.Normalisation
import Canon.Trisection.Proofs.Move.TypedSequence

/-!
# Diagrams of diffeomorphic manifolds

The differences of the parameters of a diagram are an invariant of the moves.  If trisections of a
manifold are stably unique, then diagrams of diffeomorphic manifolds with one set of differences
are related by moves, and all diagrams of diffeomorphic manifolds have one normalised contraction:
each stabilisation multiplies the contraction by the number of its block.

## Main definitions and results

* `HandleCalculus.StablyUnique`: the stable uniqueness of the trisections of a manifold.
* `HandleCalculus.k_sub_eq_of_eqvGen`, `HandleCalculus.eqvGen_of_isDiagramOf`.
* `HandleCalculus.normalisation_mul_eq_of_isDiagramOf`.
-/

open Set Function Relation Manifold Canon
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Two trisections have stabilisations which an orientation preserving diffeomorphism relates. -/
def StablyUnique (X : Manifold.OrientedManifold.{0} (𝓡 4)) : Prop :=
  ∀ (g g' : ℕ) (k k' : Fin 3 → ℕ) (T T' : Fin 3 → Set X.carrier),
    IsTrisection g k T → IsTrisection g' k' T' →
      ∃ U U' : Fin 3 → Set X.carrier,
        ReflTransGen (IsStabilisation X.orientation) T U ∧
        ReflTransGen (IsStabilisation X.orientation) T' U' ∧
        ∃ φ : X.carrier ≃ₘ⟮𝓡 4, 𝓡 4⟯ X.carrier,
          X.orientation.Preserves X.orientation φ ∧ ∀ c, φ '' U c = U' c

/-- Typed sequences extend by any numbers of steps of each type. -/
theorem IsTrisection.exists_typedStabilisations_add {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]
    {o : Manifold.Orientation (𝓡 4) M} {P A : Fin 3 → Set M} {g : ℕ} {k n : Fin 3 → ℕ}
    (hP : IsTrisection g k P) (hA : TypedStabilisations o P n A) (m : Fin 3 → ℕ) :
    ∃ A', TypedStabilisations o A m A' ∧ TypedStabilisations o P (n + m) A' := by
  induction hs : ∑ c, m c generalizing m with
  | zero =>
    obtain rfl : m = 0 := funext fun c => by simpa using (Finset.sum_eq_zero_iff.1 hs) c (by simp)
    exact ⟨A, .refl, by simpa using hA⟩
  | succ t ih =>
    obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
      by_contra h
      push Not at h
      simp [h] at hs
    obtain ⟨m', rfl⟩ : ∃ m' : Fin 3 → ℕ, m = m' + Pi.single i 1 :=
      ⟨update m i (m i - 1), funext fun c => by
        rcases eq_or_ne c i with rfl | hc
        · simp; omega
        · simp [hc]⟩
    simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
      if_true, add_left_inj] at hs
    obtain ⟨B, hAB, hPB⟩ := ih m' hs
    obtain ⟨B', hB', -⟩ := (hPB.isTrisection hP).exists_isStabilisationOfType o i
    exact ⟨B', hAB.tail hB', by rw [← add_assoc]; exact hPB.tail hB'⟩

/-- Typed sequences are carried by diffeomorphisms. -/
theorem TypedStabilisations.image {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]
    {o : Manifold.Orientation (𝓡 4) M} {P A : Fin 3 → Set M} {n : Fin 3 → ℕ}
    (h : TypedStabilisations o P n A) {F : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M} (hF : o.Preserves o F) :
    TypedStabilisations o (fun c => F '' P c) n fun c => F '' A c := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (hs.image hF)

/-- Composing sequences adds the numbers. -/
theorem TypedStabilisations.append {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]
    {o : Manifold.Orientation (𝓡 4) M} {P A B : Fin 3 → Set M} {n m : Fin 3 → ℕ}
    (h : TypedStabilisations o P n A) (h' : TypedStabilisations o A m B) :
    TypedStabilisations o P (n + m) B := by
  induction h' with
  | refl => simpa using h
  | tail _ hs ih =>
    rw [← add_assoc]
    exact ih.tail hs

/-- Moves which keep the genus keep the parameters. -/
theorem k_eq_of_eqvGen_isSameGenusMove {S S' : Trisection.Diagram}
    (h : EqvGen IsSameGenusMove S S') : S'.k = S.k := by
  induction h with
  | rel a b hab =>
    rcases hab with h | h | h
    exacts [k_eq_of_isDiffeomorphic h, k_eq_of_isIsotopic h, k_eq_of_isHandleSlide h]
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih ih' => exact ih'.trans ih

variable {T T' : Trisection.Diagram} {X X' : Manifold.OrientedManifold.{0} (𝓡 4)}

/-- A diagram of a manifold is one of every manifold diffeomorphic to it. -/
theorem exists_isDiagramTube_of_diffeomorph (ψ : X.carrier ≃ₘ⟮𝓡 4, 𝓡 4⟯ X'.carrier)
    (hψ : X.orientation.Preserves X'.orientation ψ) (h : Trisection.IsDiagramOf T' X') :
    ∃ (Φ : T'.surface.carrier × E2 → X.carrier) (P : Fin 3 → Set X.carrier),
      IsDiagramTube T' X Φ P := by
  obtain ⟨Φ, P, h⟩ := exists_isDiagramTube h
  exact ⟨_, _, h.map (F := ψ.symm)
    (hψ.of_inverse ψ.apply_symm_apply (ψ.mdifferentiable (by simp))
      (ψ.symm.mdifferentiable (by simp)))⟩

/-- **The differences of the parameters are an invariant of the moves**: a stabilisation adds one
to each parameter. -/
theorem k_sub_eq_of_eqvGen
    (h : EqvGen (fun S S' => Trisection.IsDiffeomorphic S S' ∨ Trisection.IsIsotopic S S' ∨
      Trisection.IsMove S S') T T') (i j : Fin 3) : (T.k i - T.k j : ℤ) = T'.k i - T'.k j := by
  have hst : ∀ S S', Trisection.IsStabilisation S S' → (S.k i - S.k j : ℤ) = S'.k i - S'.k j :=
    fun S S' h => by
      rw [(k_eq_add_one_of_isStabilisation h i).1, (k_eq_add_one_of_isStabilisation h j).1]
      push_cast
      ring
  refine congrArg (Quot.lift (fun S : Trisection.Diagram => (S.k i - S.k j : ℤ)) ?_)
    (Quot.eqvGen_sound h)
  rintro S S' (h | h | h | h | h)
  exacts [by rw [k_eq_of_isDiffeomorphic h], by rw [k_eq_of_isIsotopic h],
    by rw [k_eq_of_isHandleSlide h], hst S S' h, (hst S' S h).symm]

/-- **Stable uniqueness relates diagrams of diffeomorphic manifolds by moves** when their
parameters have the same differences. -/
theorem eqvGen_of_isDiagramOf (hU : StablyUnique X)
    (ψ : X.carrier ≃ₘ⟮𝓡 4, 𝓡 4⟯ X'.carrier) (hψ : X.orientation.Preserves X'.orientation ψ)
    (hT : Trisection.IsDiagramOf T X) (hT' : Trisection.IsDiagramOf T' X')
    (hd : ∀ i j, T.k i + T'.k j = T.k j + T'.k i) :
    EqvGen (fun S S' => Trisection.IsDiffeomorphic S S' ∨ Trisection.IsIsotopic S S' ∨
      Trisection.IsMove S S') T T' := by
  obtain ⟨Φ, P, h⟩ := exists_isDiagramTube hT
  obtain ⟨Φ', P', h'⟩ := exists_isDiagramTube_of_diffeomorph ψ hψ hT'
  obtain ⟨U, U', hs, hs', F, hF, hFe⟩ := hU _ _ _ _ _ _ h.isTrisection h'.isTrisection
  obtain ⟨n, hn⟩ := exists_typedStabilisations hs
  obtain ⟨n', hn'⟩ := exists_typedStabilisations hs'
  -- more steps of the rarer types on both sides
  obtain ⟨m, hm⟩ : ∃ m : Fin 3 → ℕ, m = fun c => n 0 + n 1 + n 2 - n c := ⟨_, rfl⟩
  obtain ⟨V, hUV, hPV⟩ := h.isTrisection.exists_typedStabilisations_add hn m
  have hUV' := hUV.image hF
  rw [show (fun c => F '' U c) = U' from funext hFe] at hUV'
  have hPV' := hn'.append hUV'
  obtain ⟨S, ΨS, hSg, hSk, hS⟩ := IsTrisection.exists_diagramTube (hPV.isTrisection h.isTrisection)
  obtain ⟨S', ΨS', hSg', hSk', hS'⟩ :=
    IsTrisection.exists_diagramTube (hPV'.isTrisection h'.isTrisection)
  have e := eqvGen_move_of_isSameGenusMove (eqvGen_of_pieces hS hS' hF fun c => rfl)
  refine ((eqvGen_of_typedStabilisations h hPV ?_ hS).trans _ _ _ e).trans _ _ _
    (.symm _ _ (eqvGen_of_typedStabilisations h' hPV' ?_ hS'))
  · constructor <;> simp [hm] <;> omega
  · -- equal parameters of the two ends
    have hk := k_eq_of_eqvGen_isSameGenusMove (eqvGen_of_pieces hS hS' hF fun c => rfl)
    rw [hSk, hSk'] at hk
    have h0 := congrFun hk 0
    have h1 := congrFun hk 1
    have h2 := congrFun hk 2
    subst hm
    simp only [Pi.add_apply] at h0 h1 h2 ⊢
    exact ⟨by have := hd 0 1; omega, by have := hd 1 2; omega⟩

universe u

variable {k : Type u} [Field k] {A B C : Type u} [Ring A] [HopfAlgebra k A]
  [FiniteDimensional k A] [Ring B] [HopfAlgebra k B] [FiniteDimensional k B]
  [Ring C] [HopfAlgebra k C] [FiniteDimensional k C]
  {P : A →ₗ[k] B →ₗ[k] k} {Q : B →ₗ[k] C →ₗ[k] k} {R : C →ₗ[k] A →ₗ[k] k}
  {ΛA : A} {ΛB : B} {ΛC : C}

/-- Moves which keep the genus keep the normalised contraction. -/
theorem contraction_eq_of_eqvGen_isSameGenusMove (hb : IsBracketInput P Q R ΛA ΛB ΛC)
    (hf : ∀ c, colourFactor (k := k) ΛA ΛB ΛC c ≠ 0) {S S' : Trisection.Diagram}
    (h : EqvGen IsSameGenusMove S S') {D : Trisection.Code S.genus}
    {D' : Trisection.Code S'.genus} (hD : Trisection.IsCode S D) (hD' : Trisection.IsCode S' D') :
    D.stateSum P Q R ΛA ΛB ΛC = D'.stateSum P Q R ΛA ΛB ΛC := by
  induction h with
  | rel a b hab =>
    rcases hab with h | h | h
    · exact contraction_eq_of_isDiffeomorphic hb h hD hD'
    · exact contraction_eq_of_isIsotopic hb h hD hD'
    · exact contraction_eq_of_isHandleSlide hb hf h hD hD'
  | refl a => exact contraction_eq_of_isIsotopic hb (DiagramMoves.isIsotopic_refl a) hD hD'
  | symm a b _ ih => exact (ih hD' hD).symm
  | trans a b c _ _ ih ih' =>
    obtain ⟨E, hE⟩ := exists_isCode b
    exact (ih hD hE).trans (ih' hE hD')

/-- A sequence of stabilisations keeps the normalised contraction. -/
theorem normalisation_mul_eq_of_typedStabilisations (hb : IsBracketInput P Q R ΛA ΛB ΛC)
    (hf : ∀ c, colourFactor (k := k) ΛA ΛB ΛC c ≠ 0)
    (hs : Trisection.Code.stabilising.stateSum P Q R ΛA ΛB ΛC ≠ 0) {n : Fin 3 → ℕ}
    {Y Y' : Fin 3 → Set X.carrier} {Φ : T.surface.carrier × E2 → X.carrier}
    {Φ' : T'.surface.carrier × E2 → X.carrier} (h : IsDiagramTube T X Φ Y)
    (hY : TypedStabilisations X.orientation Y n Y') (h' : IsDiagramTube T' X Φ' Y')
    (hk : T'.k = T.k + n)
    {D : Trisection.Code T.genus} {D' : Trisection.Code T'.genus} (hD : Trisection.IsCode T D)
    (hD' : Trisection.IsCode T' D') :
    normalisation P Q R ΛA ΛB ΛC T.k * D.stateSum P Q R ΛA ΛB ΛC =
      normalisation P Q R ΛA ΛB ΛC T'.k * D'.stateSum P Q R ΛA ΛB ΛC := by
  induction hY generalizing T' with
  | refl =>
    rw [hk, add_zero, contraction_eq_of_eqvGen_isSameGenusMove hb hf (eqvGen_of_pieces h h'
      (Manifold.Orientation.preserves_diffeomorph_refl X.orientation) fun c => by simp) hD hD']
  | @tail n i W W' hseq hst ih =>
    obtain ⟨S, Ψ, -, hSk, hS⟩ := IsTrisection.exists_diagramTube (hseq.isTrisection h.isTrisection)
    obtain ⟨E, hE⟩ := exists_isCode S
    obtain ⟨T₀, D₁, A, e, e₀, f, f₀, hg, -, hblk, hm, hmv⟩ := exists_isSumMaps_of_type hS hst h'
    obtain ⟨E₀, hE₀⟩ := exists_isCode T₀
    obtain ⟨E₁, hE₁⟩ := exists_isCode D₁
    rw [ih hS hSk hE, hk, ← add_assoc, normalisation_add_single, hSk,
      ← contraction_eq_of_eqvGen_isSameGenusMove hb hf hmv hE₁ hD',
      contraction_eq_mul_of_isSumMaps hb hm hE hE₀ hE₁,
      contraction_eq_blockFactor hb hg hblk hE₀]
    field_simp [blockFactor_ne_zero hs (i + 2)]

/-- **Stable uniqueness gives all diagrams of diffeomorphic manifolds one normalised
contraction.** -/
theorem normalisation_mul_eq_of_isDiagramOf (hU : StablyUnique X)
    (hb : IsBracketInput P Q R ΛA ΛB ΛC) (hf : ∀ c, colourFactor (k := k) ΛA ΛB ΛC c ≠ 0)
    (hs : Trisection.Code.stabilising.stateSum P Q R ΛA ΛB ΛC ≠ 0)
    (ψ : X.carrier ≃ₘ⟮𝓡 4, 𝓡 4⟯ X'.carrier) (hψ : X.orientation.Preserves X'.orientation ψ)
    (hT : Trisection.IsDiagramOf T X) (hT' : Trisection.IsDiagramOf T' X')
    {D : Trisection.Code T.genus} {D' : Trisection.Code T'.genus} (hD : Trisection.IsCode T D)
    (hD' : Trisection.IsCode T' D') :
    normalisation P Q R ΛA ΛB ΛC T.k * D.stateSum P Q R ΛA ΛB ΛC =
      normalisation P Q R ΛA ΛB ΛC T'.k * D'.stateSum P Q R ΛA ΛB ΛC := by
  obtain ⟨Φ, Y, h⟩ := exists_isDiagramTube hT
  obtain ⟨Φ', Y', h'⟩ := exists_isDiagramTube_of_diffeomorph ψ hψ hT'
  obtain ⟨U, U', hu, hu', F, hF, hFe⟩ := hU _ _ _ _ _ _ h.isTrisection h'.isTrisection
  obtain ⟨n, hn⟩ := exists_typedStabilisations hu
  obtain ⟨n', hn'⟩ := exists_typedStabilisations hu'
  obtain ⟨S, ΨS, -, hSk, hS⟩ := IsTrisection.exists_diagramTube (hn.isTrisection h.isTrisection)
  obtain ⟨S', ΨS', -, hSk', hS'⟩ :=
    IsTrisection.exists_diagramTube (hn'.isTrisection h'.isTrisection)
  obtain ⟨E, hE⟩ := exists_isCode S
  obtain ⟨E', hE'⟩ := exists_isCode S'
  rw [normalisation_mul_eq_of_typedStabilisations hb hf hs h hn hS hSk hD hE,
    normalisation_mul_eq_of_typedStabilisations hb hf hs h' hn' hS' hSk' hD' hE']
  exact normalisation_mul_eq_of_eqvGen hb hf hs
    (eqvGen_move_of_isSameGenusMove (eqvGen_of_pieces hS hS' hF hFe)) hE hE'

end HandleCalculus

end
