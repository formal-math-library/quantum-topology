import Canon.Other.Proofs.Lemmas.Manifold.CutComplement
import Canon.Other.Proofs.Lemmas.Skein.Stated.ClassHom
import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.AdmissibleStep
import Canon.Other.Proofs.Lemmas.Skein.StatedCharacter.GluedSigns

/-!
# State sums along families of inverse images

Along a continuous family of tangles with a smooth family of inverse images, an end of a piece
stays over the same end of the tangle or keeps its partner over the cut, since partners exist, are
unique and form closed conditions on the parameter. So the compatible states do not change, and
with them the state sum of classes does not.

## Main results

* `Canon.SurfaceGluing.classValue_eq_of_family`
* `Canon.SurfaceGluing.classValue_eq_of_support_eq`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff TensorProduct

namespace Canon.SurfaceGluing

open Skein

variable {S : MarkedSurface} {G : SurfaceGluing S}

/-- A boundary point of a piece always lies over the boundary or over the cut. -/
lemma boundaryOverCutOrBoundary (G : SurfaceGluing S) : G.BoundaryOverCutOrBoundary :=
  fun k z hz => (em (G.proj k z ∈ G.offCut)).imp (isBoundaryPoint_proj hz) fun h => by
    simpa [offCut] using h

/-- The compatible states depend on a stated tangle only through its stated ends. -/
lemma compatibleStates_eq_of_statedEnds_eq {α α' : StatedTangle S.punctured}
    (h : α.statedEnds = α'.statedEnds) (β : ∀ k, Tangle (G.piece k).punctured) :
    G.compatibleStates α β = G.compatibleStates α' β := by
  have key : ∀ {α α' : StatedTangle S.punctured}, α.statedEnds = α'.statedEnds →
      ∀ s, G.IsCompatibleState α β s → G.IsCompatibleState α' β s :=
    fun {α α'} h s hs => ⟨hs.1, fun k p q hpq => by
      obtain ⟨q', hq'⟩ := h.symm.subset ⟨q, rfl⟩
      rw [hs.2 k p q' (hpq.trans (congrArg Prod.fst hq').symm)]
      exact congrArg Prod.snd hq'⟩
  classical
  exact Finset.filter_congr fun s _ => ⟨key h s, key h.symm s⟩

variable {R : Type*} [CommRing R] {u : Rˣ}

/-- Stated tangles with the same framed points and stated ends have the same value. -/
theorem classValue_eq_of_support_eq {α α' : StatedTangle S.punctured}
    (hs : α.toTangle.support = α'.toTangle.support) (he : α.statedEnds = α'.statedEnds) :
    G.classValue u α = G.classValue u α' := by
  have hiff : ∀ β, G.IsPreimage α.toTangle β ↔ G.IsPreimage α'.toTangle β := fun β => by
    simp only [IsPreimage, hs]
  by_cases h : ∃ β, G.IsPreimage α.toTangle β
  · obtain ⟨β, hβ⟩ := h
    rw [classValue_eq hβ, classValue_eq ((hiff β).1 hβ), classSum, classSum, stateValue, stateValue,
      compatibleStates_eq_of_statedEnds_eq he]
  · rw [classValue, dif_neg h, classValue, dif_neg fun ⟨β, hβ⟩ => h ⟨β, (hiff β).2 hβ⟩]

/-- **Invariance along a family of inverse images**: the state sum of classes is the same at the
two sides of a continuous family of tangles that has a smooth family of inverse images. -/
theorem classValue_eq_of_family {n m : ℕ} {γ : Fin n ⊕ Fin m → ℝ × ℝ → FramedPoint S.punctured}
    (hγ : ∀ x, IsTangle fun c u => γ c (x, u))
    (hγc : ∀ i e, ContinuousOn (fun x => (γ (.inr i) (x, endTime e)).proj) (Icc 0 1))
    (σ : Fin m × Bool → ℤˣ) {N M : Fin G.numPieces → ℕ}
    {D : ∀ k, Fin (N k) ⊕ Fin (M k) → ℝ × ℝ → FramedPoint (G.piece k).punctured}
    (hD : ∀ k c, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (D k c) (univ ×ˢ times c))
    (hDT : ∀ k x, IsTangle fun c u => D k c (x, u))
    (hpre : ∀ x ∈ Icc (0 : ℝ) 1,
      G.IsPreimage (StatedTangle.ofStrands (fun c u => γ c (x, u)) (hγ x) σ).toTangle fun k =>
        ⟨N k, M k, fun i t => D k (.inl i) (x, t), fun i t => D k (.inr i) (x, t), hDT k x⟩) :
    G.classValue u (StatedTangle.ofStrands (fun c u => γ c (0, u)) (hγ 0) σ) =
      G.classValue u (StatedTangle.ofStrands (fun c u => γ c (1, u)) (hγ 1) σ) := by
  classical
  set A := fun x => StatedTangle.ofStrands (fun c u => γ c (x, u)) (hγ x) σ
  set B : ℝ → ∀ k, Tangle (G.piece k).punctured := fun x k =>
    ⟨N k, M k, fun i t => D k (.inl i) (x, t), fun i t => D k (.inr i) (x, t), hDT k x⟩
  -- the positions in the glued surface of the ends of the pieces and of the tangle
  set P : (Σ k, Fin (M k) × Bool) → ℝ → S.punctured × ℝ := fun e x =>
    G.thickProj e.1 (D e.1 (.inr e.2.1) (x, endTime e.2.2)).proj
  set Q : Fin m × Bool → ℝ → S.punctured × ℝ := fun q x => (γ (.inr q.1) (x, endTime q.2)).proj
  have hPc : ∀ e, Continuous (P e) := fun e => by
    have hv : Continuous fun x => D e.1 (.inr e.2.1) (x, endTime e.2.2) :=
      (hD e.1 (.inr e.2.1)).continuousOn.comp_continuous (by fun_prop)
        fun x => ⟨mem_univ _, endTime_mem e.2.2⟩
    exact ((G.proj_contMDiff e.1).continuous.prodMap continuous_id).comp
      ((FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 2) × ℝ) _).comp hv)
  let tgt : ∀ e : Σ k, Fin (M k) × Bool,
      (Fin m × Bool) ⊕ {e' // e' ≠ e} → ℝ → S.punctured × ℝ :=
    fun e => Sum.elim Q fun e' => P e'.1
  -- at each parameter an end of a piece has exactly one partner
  have hex : ∀ e, ∀ x ∈ Icc (0 : ℝ) 1, ∃! l, P e x = tgt e l x := fun e x hx => by
    have h : G.IsPreimage (A x).toTangle (B x) := hpre x hx
    by_cases hq : ∃ q, P e x = Q q x
    · obtain ⟨q, hq⟩ := hq
      refine ⟨.inl q, hq, ?_⟩
      rintro (q' | ⟨e', he'⟩) hl
      · exact congrArg Sum.inl ((A x).endPoint_injective (hl.symm.trans hq))
      · obtain ⟨e₀, -, hu⟩ := existsUnique_end_over h q
        exact absurd ((hu e' (hl.symm.trans hq)).trans (hu e hq).symm) he'
    · obtain ⟨e₀, e₁, hne, h₀, h₁, hall⟩ :=
        exists_two_ends_over (α := A x) (β := B x) h G.boundaryOverCutOrBoundary (y := P e x)
          (Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨e, Finset.mem_univ _, rfl⟩,
            fun ⟨q, hq'⟩ => hq ⟨q, hq'.symm⟩⟩)
      obtain ⟨e', he', hpe, honly⟩ :
          ∃ e', e' ≠ e ∧ P e' x = P e x ∧ ∀ e'', P e'' x = P e x → e'' ≠ e → e'' = e' := by
        rcases hall e rfl with rfl | rfl
        · exact ⟨e₁, hne.symm, h₁, fun e'' h'' hn => (hall e'' h'').resolve_left hn⟩
        · exact ⟨e₀, hne, h₀, fun e'' h'' hn => (hall e'' h'').resolve_right hn⟩
      refine ⟨.inr ⟨e', he'⟩, hpe.symm, ?_⟩
      rintro (q | ⟨e'', he''⟩) hl
      · exact absurd ⟨q, hl⟩ hq
      · exact congrArg Sum.inr (Subtype.ext (honly e'' hl.symm he''))
  -- so the partner stays
  have hconst : ∀ e l, ∀ x ∈ Icc (0 : ℝ) 1, P e x = tgt e l x →
      ∀ y ∈ Icc (0 : ℝ) 1, P e y = tgt e l y := fun e l x hx hxl y hy => by
    set C : _ → Set ℝ := fun l => {z ∈ Icc (0 : ℝ) 1 | P e z = tgt e l z}
    have hclosed : ∀ l, IsClosed (C l) := fun l => by
      have hl : ContinuousOn (tgt e l) (Icc 0 1) := by
        rcases l with q | e'
        exacts [hγc q.1 q.2, (hPc e'.1).continuousOn]
      exact isClosed_Icc.isClosed_eq (hPc e).continuousOn hl
    by_contra hyl
    obtain ⟨l', hl', -⟩ := hex e y hy
    obtain ⟨z, hz, hz₁, hz₂⟩ := isPreconnected_closed_iff.1 isPreconnected_Icc (C l)
      (⋃ l' : {l' // l' ≠ l}, C l'.1) (hclosed l) (isClosed_iUnion_of_finite fun l' => hclosed l'.1)
      (fun z hz => by
        obtain ⟨l'', h'', -⟩ := hex e z hz
        by_cases hll : l'' = l
        · exact .inl ⟨hz, hll ▸ h''⟩
        · exact .inr (mem_iUnion.2 ⟨⟨l'', hll⟩, hz, h''⟩))
      ⟨x, hx, hx, hxl⟩
      ⟨y, hy, mem_iUnion.2 ⟨⟨l', fun h => hyl (h ▸ hl')⟩, hy, hl'⟩⟩
    obtain ⟨⟨l'', hne⟩, -, h''⟩ := mem_iUnion.1 hz₂
    exact hne ((hex e z hz).unique h'' hz₁.2)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hmatch : ∀ e e', P e 0 = P e' 0 ↔ P e 1 = P e' 1 := fun e e' => by
    by_cases he : e' = e
    · simp [he]
    · exact ⟨fun h => hconst e (.inr ⟨e', he⟩) 0 h0 h 1 h1,
        fun h => hconst e (.inr ⟨e', he⟩) 1 h1 h 0 h0⟩
  have hends : ∀ e q, P e 0 = Q q 0 ↔ P e 1 = Q q 1 := fun e q =>
    ⟨fun h => hconst e (.inl q) 0 h0 h 1 h1, fun h => hconst e (.inl q) 1 h1 h 0 h0⟩
  rw [classValue_eq (hpre 0 h0), classValue_eq (hpre 1 h1)]
  refine Finset.sum_congr (Finset.filter_congr fun s _ => ?_) fun s _ => ?_
  · exact and_congr
      (forall_congr' fun k => forall_congr' fun p => forall_congr' fun k' => forall_congr' fun p' =>
        imp_congr_left (hmatch ⟨k, p⟩ ⟨k', p'⟩))
      (forall_congr' fun k => forall_congr' fun p => forall_congr' fun q =>
        imp_congr_left (hends ⟨k, p⟩ q))
  -- in each piece the family is an isotopy
  refine congrArg (PiTensorProduct.tprod R) (funext fun k =>
    StatedSkeinAlgebra.mk_eq_of_isIsotopic (.rel _ _ ⟨Equiv.refl _, fun _ => false,
      ⟨Equiv.refl _, fun _ => false, fun i => D k (.inl i), fun i => D k (.inr i),
        fun i => contMDiffOn_univ.1 ((hD k (.inl i)).mono (by simp [times])),
        fun i => hD k (.inr i), fun x => hDT k x, fun _ _ => rfl, fun _ _ _ => rfl,
        fun _ _ => rfl, fun _ _ _ => rfl⟩,
      fun i b => congrArg (fun b => s k (i, b)) (Bool.false_xor b)⟩))

end Canon.SurfaceGluing

end
