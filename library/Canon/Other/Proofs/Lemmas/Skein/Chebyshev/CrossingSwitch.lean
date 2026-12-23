import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.CentralCurve
import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.CrossingSwitchTorus
import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.Plumbing.Crossing
import Canon.Other.Proofs.Lemmas.Skein.Threading.ColouredSupport

/-!
# Switching a crossing with a threaded knot

At `A ^ (4 N) = 1` the skein of a link beside a knot threaded by `T_N` is multiplied by
`A ^ (2 N) = ±1` when one of its components crosses the knot: near the crossing the two strands
lie in a thickened punctured torus as longitude and meridian, where the threaded meridian commutes
with the longitude up to this factor.
-/

noncomputable section

open Set Function Polynomial Bundle
open scoped Manifold ContDiff

namespace Canon.Skein

open Torus Plumbing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {o : ManifoldOrientation I M} {A : ℂˣ} {N : ℕ}

namespace Plumbing

/-- A colouring of two one-component pieces. -/
lemma append_fin_one {α : Type*} (a b : α) :
    Fin.append (fun _ : Fin 1 => a) (fun _ : Fin 1 => b) = ![a, b] := by
  funext i
  fin_cases i <;> rfl

/-- The crossing diagram with `X` on the longitude has the skein of the stack. -/
lemma threadEach_crossingLink (T : ℂ[X]) :
    SkeinModule.threadEach (thickeningOrientation puncturedOrientation) A
        (x₁.flatLift.stack x₂.flatLift) (Fin.append (fun _ => X) fun _ => T) =
      SkeinModule.threadEach (thickeningOrientation puncturedOrientation) A crossingLink
        ![X, T] := by
  obtain ⟨Ψ, hΨ, h0, h1⟩ := exists_family_crossingLink
  refine Eq.trans ?_ ((hΨ.threadEach_eq ![X, T] 0 1).trans
    (SkeinModule.threadEach_of_band_eq (K := hΨ.member 1) (K' := crossingLink)
      (Equiv.refl (Fin 2)) (fun _ => false) (fun i t => (h1 i t).symm) ![X, T]).symm)
  exact (congrArg (SkeinModule.threadEach _ A _) (append_fin_one X T)).trans
    (SkeinModule.threadEach_of_band_eq (K := hΨ.member 0) (K' := x₁.flatLift.stack x₂.flatLift)
      (Equiv.refl (Fin 2)) (fun _ => false) (fun i t => (h0 i t).symm) ![X, T])

/-- The lowered diagram with `X` on the longitude has the skein of the stack in the other order. -/
lemma threadEach_loweredLink (T : ℂ[X]) :
    SkeinModule.threadEach (thickeningOrientation puncturedOrientation) A
        (x₂.flatLift.stack x₁.flatLift) (Fin.append (fun _ => T) fun _ => X) =
      SkeinModule.threadEach (thickeningOrientation puncturedOrientation) A loweredLink
        ![X, T] := by
  obtain ⟨Ψ, hΨ, h0, h1⟩ := exists_family_loweredLink
  refine Eq.trans ?_ ((hΨ.threadEach_eq ![X, T] 0 1).trans
    (SkeinModule.threadEach_of_band_eq (K := hΨ.member 1) (K' := loweredLink)
      (Equiv.refl (Fin 2)) (fun _ => false) (fun i t => (h1 i t).symm) ![X, T]).symm)
  have hrev : ![T, X] = ![X, T] ∘ Fin.revPerm.symm := by
    funext i
    fin_cases i <;> rfl
  exact (congrArg (SkeinModule.threadEach _ A _) ((append_fin_one T X).trans hrev)).trans
    (SkeinModule.threadEach_of_band_eq (K := hΨ.member 0) (K' := x₂.flatLift.stack x₁.flatLift)
      Fin.revPerm (fun _ => false) (fun i t => (h0 i t).symm) ![X, T])

end Plumbing

/-- At `A ^ (4 N) = 1` links may pass through knots threaded by `T_N` at the cost of
`A ^ (2 N)`. -/
theorem canPassThrough_chebyshev (o : ManifoldOrientation I M) (hA : (A : ℂ) ^ (4 * N) = 1) :
    SkeinModule.CanPassThrough o A (Chebyshev.C ℂ (N : ℤ)) ((A : ℂ) ^ (2 * N)) := by
  intro φ C L L' K hd hd' hK hφ hL hL' htop hcentre _
  have : Subsingleton (Fin K.numComponents) := by rw [hK]; infer_instance
  set T := Chebyshev.C ℂ (N : ℤ)
  set W := L.union K hd
  have hsplit : ∀ {L₀ : FramedLink I M} (hd₀ : Disjoint L₀.image K.image)
      (i : Fin (L₀.numComponents + K.numComponents)) (t : ℝ),
      (L₀.union K hd₀).curve i t ∈ K.image → ∃ j, i = Fin.natAdd _ j := by
    intro L₀ hd₀ i t h
    induction i using Fin.addCases with
    | left i =>
      refine absurd ?_ (hd₀.notMem_of_mem_right h)
      refine FramedLink.mem_image.2 ⟨i, t, ?_⟩
      show _ = ((Fin.append L₀.band K.band (Fin.castAdd _ i)) t).proj
      rw [Fin.append_left]
    | right j => exact ⟨j, rfl⟩
  have hne : ∀ i, φ (overLine 0) ∈ range (W.curve i) → φ 0 ∉ range (W.curve i) := by
    rintro i ⟨s, hs⟩ ⟨u, hu⟩
    obtain ⟨j, rfl⟩ := hsplit hd i u (hu ▸ hcentre)
    refine hd.notMem_of_mem_left ?_ (show φ (overLine 0) ∈ K.image from ?_)
    · simpa [overLine] using htop
    · refine FramedLink.mem_image.2 ⟨j, s, ?_⟩
      rw [← hs]
      show _ = ((Fin.append L.band K.band (Fin.natAdd _ j)) s).proj
      rw [Fin.append_right]
  obtain ⟨D⟩ := nonempty_crossingEmbedding hφ hL hne
  -- the component below is the knot
  obtain ⟨u, hu⟩ := D.centre_mem_under
  obtain ⟨j₀, hj₀⟩ := hsplit hd _ u (hu ▸ hcentre)
  have hunder : range (fun t => tangentMap torusModel I D.coreMap
      (crossingLink.band (1 : Fin 2) t)) = range (K.band j₀) := by
    rw [D.range_under, hj₀]
    show range (Fin.append L.band K.band (Fin.natAdd _ j₀)) = _
    rw [Fin.append_right]
  obtain ⟨Λ, hΛ⟩ := SkeinModule.exists_linearMap_threadEach_union (A := A) (X : ℂ[X])
    D.contMDiff D.injective D.isOrientationPreserving D.spectators D.disjoint_closure
  have key : ∀ (B : Fin 2 → ℝ → TangentBundle torusModel (punctured × openUnitInterval))
      (hB : IsFramedLinkBand B), (∀ t, B 1 t = crossingLink.band (1 : Fin 2) t) →
      ∀ {S : Set (EuclideanSpace ℝ (Fin 3))}, IsStandardModel S →
      AgreesWith puncturedChart outsideWindow S ⟨2, B, hB⟩ →
      ∀ (L₀ : FramedLink I M) (hd₀ : Disjoint L₀.image K.image),
      AgreesWith φ C S (L₀.union K hd₀) →
      SkeinModule.threadBeside o A T L₀ K hd₀ = Λ (SkeinModule.threadEach
        (thickeningOrientation puncturedOrientation) A ⟨2, B, hB⟩ ![X, T]) := by
    intro B hB hB1 S hS hP L₀ hd₀ hQ
    obtain ⟨Ψ, hΨ, h0, h1⟩ := D.exists_family _ (image_subset_core hP)
    have hside : SkeinModule.threadBeside o A T L₀ K hd₀ =
        SkeinModule.threadEach o A (hΨ.member 0) (Fin.append ![X, T] fun _ => X) := by
      refine (SkeinModule.threadEach_eq_of_support_eq ?_ _ _ fun i j t e => ?_).symm
      · rw [D.support_eq hS hP hQ]
        simp only [FramedLink.support, FramedLink.IsSmoothFamily.member, image_iUnion,
          ← range_comp]
        ext q
        simp only [mem_iUnion, mem_union, mem_range, comp_apply]
        constructor
        · rintro ⟨k, t, rfl⟩
          induction k using Fin.addCases with
          | left k => exact .inl ⟨k, t, by simp [h0]⟩
          | right k => exact .inr ⟨k, t, by simp⟩
        · rintro (⟨k, t, rfl⟩ | ⟨k, t, rfl⟩)
          · exact ⟨Fin.castAdd _ k, t, by simp [h0]⟩
          · exact ⟨Fin.natAdd _ k, t, by simp⟩
      · -- the knot is exactly the component from the meridian
        set i₁ : Fin (2 + D.spectators.numComponents) := Fin.castAdd _ 1
        have h₁ : ∀ t, (hΨ.member 0).band i₁ t =
            tangentMap torusModel I D.coreMap (crossingLink.band (1 : Fin 2) t) := fun t =>
          ((congrFun (Fin.append_left Ψ (fun k (p : ℝ × ℝ) => D.spectators.band k p.2) 1)
            (0, t)).trans (h0 1 t)).trans (congrArg _ (hB1 t))
        have hon : ∀ x, x ∈ K.image ↔ ∃ t, (hΨ.member 0).curve i₁ t = x := fun x => by
          constructor
          · intro hx
            obtain ⟨k, t, rfl⟩ := FramedLink.mem_image.1 hx
            obtain rfl := Subsingleton.elim k j₀
            obtain ⟨s, hs⟩ := hunder.symm.subset (mem_range_self t)
            exact ⟨s, congrArg TotalSpace.proj ((h₁ s).trans hs)⟩
          · rintro ⟨t, rfl⟩
            obtain ⟨s, hs⟩ := hunder.subset (mem_range_self t)
            exact FramedLink.mem_image.2 ⟨j₀, s, congrArg TotalSpace.proj (hs.trans (h₁ t).symm)⟩
        replace e : (hΨ.member 0).curve i 0 = (L₀.union K hd₀).curve j t := e
        by_cases hi : i = i₁
        · subst hi
          obtain ⟨k, rfl⟩ := hsplit hd₀ j t (e ▸ (hon _).2 ⟨0, rfl⟩)
          simp [i₁, Fin.append_left, Fin.append_right]
        · induction j using Fin.addCases with
          | left j =>
            induction i using Fin.addCases with
            | left i =>
              have : i = 0 := by fin_cases i; · rfl
                                 · exact absurd rfl hi
              simp [this, Fin.append_left]
            | right i => simp [Fin.append_left, Fin.append_right]
          | right j =>
            refine absurd ((hon _).1 (e.symm ▸ ?_ : (hΨ.member 0).curve i 0 ∈ K.image))
              fun ⟨u, hu⟩ =>
              hi ((hΨ.member 0).isFramedLinkBand.injective _ _ u 0 hu).1.symm
            refine FramedLink.mem_image.2 ⟨j, t, ?_⟩
            show _ = ((Fin.append L₀.band K.band (Fin.natAdd _ j)) t).proj
            rw [Fin.append_right]
    rw [hside, hΨ.threadEach_eq _ 0 1, ← hΛ ⟨2, B, hB⟩ (D.disjoint_image _) ![X, T]]
    refine (SkeinModule.threadEach_of_band_eq (K := hΨ.member 1)
      (K' := (FramedLink.map ⟨2, B, hB⟩ D.contMDiff D.injective
        D.isOrientationPreserving.injective_mfderiv).union D.spectators (D.disjoint_image _))
      (Equiv.refl (Fin (2 + D.spectators.numComponents))) (fun _ => false)
      (fun k t => ?_) (Fin.append ![X, T] fun _ => X)).symm
    show Fin.append (fun k t => tangentMap torusModel I D.toFun (B k t)) D.spectators.band k t =
      Fin.append Ψ (fun k (p : ℝ × ℝ) => D.spectators.band k p.2) k (1, t)
    induction k using Fin.addCases with
    | left k => simp [h1]
    | right k => simp
  rw [key crossingLink.band crossingLink.isFramedLinkBand (fun _ => rfl)
      isStandardModel_crossingModel agreesWith_crossingLink L hd hL,
    key loweredLink.band loweredLink.isFramedLinkBand (fun _ => rfl)
      isStandardModel_loweredModel agreesWith_loweredLink L' hd' hL']
  rw [← map_smul]
  exact congrArg Λ (((threadEach_crossingLink T).symm.trans (threadEach_stack_switch A hA)).trans
    (congrArg ((A : ℂ) ^ (2 * N) • ·) (threadEach_loweredLink T)))

/-- At `A ^ (2 N) = 1` the Chebyshev polynomial `T_N` of a simple curve of a surface without
boundary is central in the skein algebra. -/
theorem aeval_chebyshev_flatLift_mem_center {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
    [T2Space F] (o : ManifoldOrientation I F) (hE : Module.finrank ℝ E = 2)
    (hA : (A : ℂ) ^ (2 * N) = 1) (γ : SimpleClosedCurve I F) :
    aeval (SkeinAlgebra.mk o ℂ A γ.flatLift) (Chebyshev.C ℂ (N : ℤ)) ∈
      Subalgebra.center ℂ (SkeinAlgebra o ℂ A) :=
  SkeinAlgebra.aeval_flatLift_mem_center hE (hA ▸ canPassThrough_chebyshev _
    (by rw [show 4 * N = 2 * N * 2 by omega, pow_mul, hA, one_pow])) γ

end Canon.Skein

end
