import Canon.Other.Proofs.Lemmas.Skein.BandModel.ConnectedLoop
import Canon.Other.Proofs.Lemmas.Skein.LinkComponents

/-!
# The number of components of the link of a chord diagram

A link through pieces that follow one another has a component for each cycle of the successor. So
the link of a laid out chord diagram has a component for each orbit of its starts under a chord
followed by a strand.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

/-- A framed link through the framed points of pieces has a component for each cycle of the
successor. -/
theorem IsPieceFamily.numComponents_eq_card_cycles {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {ι : Type*} [Finite ι]
    {succ : Equiv.Perm ι} {P : ι → ℝ × ℝ → TangentBundle I M} (h : IsPieceFamily succ P) (s : ℝ)
    {L : FramedLink I M} (hL : L.support = ⋃ p, (fun τ => P p (s, τ)) '' Icc 0 1) :
    L.numComponents = Nat.card (Quotient (Equiv.Perm.SameCycle.setoid succ)) := by
  obtain ⟨n, r, hr, hb, hs⟩ := h.exists_representatives
  set L₀ : FramedLink I M := ⟨n, _, hb s⟩
  obtain ⟨e, -⟩ := FramedLink.exists_equiv_of_image_eq (L := L) (L' := L₀)
    (congrArg (Bundle.TotalSpace.proj '' ·) (hL.trans (hs s).symm))
  have hbij : Bijective fun i => (Quotient.mk _ (r i) :
      Quotient (Equiv.Perm.SameCycle.setoid succ)) := by
    refine ⟨fun i j hij => hr i j (Quotient.exact hij), fun q => ?_⟩
    induction q using Quotient.inductionOn with | _ p
    have hp : P p (s, 0) ∈ ⋃ i, range fun t => IsPieceFamily.loop succ P (r i) (s, t) := by
      rw [hs s]
      exact mem_iUnion.2 ⟨p, 0, by simp, rfl⟩
    obtain ⟨i, t, he⟩ := mem_iUnion.1 hp
    obtain ⟨e, -⟩ := h.injective s _ p _ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ 0 (by simp)
      (congrArg Bundle.TotalSpace.proj he)
    exact ⟨i, Quotient.sound ⟨_, e⟩⟩
  rw [← Nat.card_eq_of_bijective _ hbij, Nat.card_fin]
  exact Fin.equiv_iff_eq.1 ⟨e⟩

namespace Skein.BandModel

open BandData ChordCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {o : ManifoldOrientation I F} {G : BandData F} {Λ : Layout (Fin G.numEdges)}
  {l : List (Port (Fin G.numEdges) × Port (Fin G.numEdges))}
  {L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)}

/-- The link of a layout has a component for each orbit of the starts. -/
theorem numComponents_eq_card_starts (hG : IsBandGraph o G) (hΛ : G.IsAdmissible Λ l)
    (hl : IsState G.sideDisc l) (hL : L.support = G.supportSet I Λ l)
    {A : Set (Port (Fin G.numEdges))} (hA : ∀ p ∈ A, p ∈ ends l)
    (hAm : ∀ p ∈ ends l, p ∈ A ↔ mate l p ∉ A) (f : Equiv.Perm A)
    (hf : ∀ p, (f p : Port (Fin G.numEdges)) = partner (mate l p)) :
    L.numComponents = Nat.card (Quotient (Equiv.Perm.SameCycle.setoid f)) := by
  have hAp : ∀ p ∈ A, partner (mate l p) ∈ A := fun p hp => by
    have := hf ⟨p, hp⟩
    exact this ▸ (f ⟨p, hp⟩).2
  have : Finite A := ((List.finite_toSet (ends l)).subset hA).to_subtype
  set succ : Equiv.Perm (A × Bool) :=
    Equiv.ofBijective (G.pieceSucc l A hAp) (bijective_pieceSucc hl hA hAp)
  have h1 : ∀ p : A, succ (p, false) = (p, true) := fun p => rfl
  have h2 : ∀ p : A, succ (p, true) = (f p, false) := fun p =>
    Prod.ext (Subtype.ext (hf p).symm) rfl
  have hdown : ∀ x y, succ.SameCycle x y → f.SameCycle x.1 y.1 := by
    intro x y hxy
    obtain ⟨k, rfl⟩ := hxy.exists_nat_pow_eq
    clear hxy
    induction k with
    | zero => exact .refl _ _
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      refine ih.trans ?_
      obtain ⟨p, _ | _⟩ := (succ ^ k) x
      · rw [h1]
      · rw [h2]; exact Equiv.Perm.sameCycle_apply_right.2 (.refl _ _)
  have hup : ∀ p q, f.SameCycle p q → succ.SameCycle (p, false) (q, false) := by
    intro p q hpq
    obtain ⟨k, rfl⟩ := hpq.exists_nat_pow_eq
    clear hpq
    induction k with
    | zero => exact .refl _ _
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      refine ih.trans ((Equiv.Perm.sameCycle_apply_right.2 (.refl succ _)).trans ?_)
      rw [h1, ← h2 ((f ^ k) p)]
      exact Equiv.Perm.sameCycle_apply_right.2 (.refl succ _)
  rw [(isPieceFamily (Λs := fun _ => Λ) ⟨fun _ => contDiff_const, fun _ => contDiff_const,
    fun _ => contDiff_const, fun _ => contDiff_const, contDiff_const⟩ (fun _ => hΛ) hl hG hA hAm
    hAp succ fun _ => rfl).numComponents_eq_card_cycles 0
      (hL.trans (hΛ.iUnion_piece hl hA hAm hAp).symm)]
  refine Nat.card_congr
    ⟨Quotient.map Prod.fst hdown, Quotient.map (fun p => (p, false)) hup, fun q => ?_, fun q => ?_⟩
  · induction q using Quotient.inductionOn with | _ x
    obtain ⟨p, _ | _⟩ := x
    · rfl
    · exact Quotient.sound ⟨1, by rw [zpow_one, h1]⟩
  · induction q using Quotient.inductionOn with | _ x
    rfl

end Skein.BandModel

end Canon
