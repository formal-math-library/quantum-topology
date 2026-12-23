/-
The invariant of the surgery on a star of chains and its absolute value.
-/
import Canon.Bridge.Proofs.BHMV.EmptyLinkClass
import Canon.Bridge.Proofs.BHMV.PairExistence
import Canon.Other.Proofs.Lemmas.Braid.SeifertModel.Realisation
import Canon.Other.Proofs.Lemmas.Skein.Slide.KirbyValue
import Canon.Other.Proofs.Lemmas.Skein.Slide.ThreadValue
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PairUnique
import Canon.WRT.LarsenWang.Proofs.AnyRoot

/-!
# The invariant of the surgery on a star of chains

For a list of chains `cs` there is a closed connected oriented 3-manifold, surgery on the model
link of the star, on which the invariant of level `r` with the empty link has the absolute value
`(|s 1| / √r) ^ (1 + n) |S|`, with `n` the number of components and `S` the sum over colours.

## Main results

* `WRT.SO3Star.exists_manifold_norm_value`
-/

noncomputable section

open Canon Set Function
open scoped Manifold ContDiff

namespace WRT.SO3Star

variable {r : ℕ} [Fact r.Prime] {A : ℂˣ}

omit [Fact r.Prime] in
/-- Beside the empty link a threaded link keeps its skein. -/
theorem threadEach_union_emptyLink {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : ManifoldOrientation (𝓡 3) M} (F : Canon.FramedLink (𝓡 3) M)
    (hd : Disjoint (Canon.FramedLink.emptyLink (𝓡 3) M).image F.image)
    (P : Fin (Canon.FramedLink.emptyLink (𝓡 3) M).numComponents → Polynomial ℂ)
    (Q : Fin F.numComponents → Polynomial ℂ) :
    SkeinModule.threadEach o A ((Canon.FramedLink.emptyLink (𝓡 3) M).union F hd) (Fin.append P Q) =
      SkeinModule.threadEach o A F Q := by
  let K := (Canon.FramedLink.emptyLink (𝓡 3) M).union F hd
  let e : Fin F.numComponents ≃ Fin K.numComponents := finCongr (Nat.zero_add _).symm
  have he : ∀ c, e c = Fin.natAdd (Canon.FramedLink.emptyLink (𝓡 3) M).numComponents c :=
    fun c => Fin.ext (Nat.zero_add _).symm
  refine Eq.trans ?_ (SkeinModule.threadEach_of_band_eq (K := F) (K' := K) e (fun _ => false)
    (fun c t => ?_) Q)
  · refine congrArg (SkeinModule.threadEach o A K) (funext fun c => ?_)
    obtain ⟨c, rfl⟩ := e.surjective c
    rw [Function.comp_apply, Equiv.symm_apply_apply, he]
    exact Fin.append_right _ _ c
  · rw [he]
    show Fin.append (Canon.FramedLink.emptyLink (𝓡 3) M).band F.band _ _ = F.band c t
    rw [Fin.append_right]
    rfl

/-- The value of a presentation functional on the empty link is the normalised even Kirby bracket
of a diagram of the surgery link. -/
theorem apply_mk_emptyLink (hr : Odd r) {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : ManifoldOrientation (𝓡 3) M} {G : SpatialFramedLink}
    {τ : Fin G.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
    {σ : Fin G.numComponents → ℝ × ℂ → M} {Φ : SkeinModule o ℂ A →ₗ[ℂ] ℂ}
    (hΦ : G.IsPresentationFunctional ψ r Φ) (g : G.toLink.IsSurgeryGluing o τ ψ σ)
    {D : LinkDiagram} (hD : D.RepresentsFramed G) :
    Φ (SkeinModule.mk o ℂ A (Canon.FramedLink.emptyLink (𝓡 3) M)) =
      LinkDiagram.so3Eta r A ^ (1 + G.numComponents) *
        LinkDiagram.bhmvKappa r A ^ (-(IntegralForm.signature G.linkingMatrix)) *
      bracketEval A (D.evenKirbyBracket r) := by
  obtain ⟨m, rfl⟩ := hr
  let R := Canon.FramedLink.emptyLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))
  have hd : Disjoint R.image G.toFramedLink.image :=
    disjoint_left.2 fun y hy _ => by
      obtain ⟨i, -⟩ := Canon.FramedLink.mem_image.1 hy
      exact i.elim0
  have h := hΦ.apply_threadEach_of_band_eq g R hd (Canon.FramedLink.emptyLink (𝓡 3) M)
    (Equiv.refl _) (fun j => j.elim0) fun _ => Polynomial.X
  replace h : Φ (SkeinModule.threadEach o A (Canon.FramedLink.emptyLink (𝓡 3) M)
      fun _ => Polynomial.X) = _ := h
  rw [SkeinModule.threadEach_X] at h
  rw [h]
  refine congrArg (HMul.hMul _) ?_
  rw [hD.bracketEval_evenKirbyBracket_eq, ← Skein.SpaceBracket.spaceBracket_threadEach,
    show (2 * m + 1 - 1) / 2 = m by omega, ← Skein.levelKirbyColour_odd]
  exact congrArg (Skein.SpaceBracket.spaceBracket A)
    (threadEach_union_emptyLink G.toFramedLink hd _ _)

variable (h5 : 5 ≤ r) (hA : IsPrimitiveRoot (A : ℂ) (2 * r))
include h5

/-- **The value of a star.** -/
theorem exists_manifold_norm_value (cs : List (List ℤ)) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : CompactSpace M)
      (_ : ConnectedSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (oM : Manifold.Orientation (𝓡 3) M) (z : ℂ),
      IsPairValue r A M oM ∅ z ∧
        ‖z‖ = (‖charSine (rootChar (isPrimitiveRoot_sq hA)) 1‖ / Real.sqrt r) ^
            (2 + cs.flatten.length) * ‖starSum (rootChar (isPrimitiveRoot_sq hA)) cs‖ := by
  have h3 : 3 ≤ r := by omega
  have hodd : Odd r := (Fact.out : r.Prime).odd_of_ne_two (by omega)
  obtain ⟨y, ρ, -, L, e, he, -⟩ := exists_isSeifertModel_pieces cs 0
  obtain ⟨τ, hτ⟩ := L.exists_hasTubeFramings
  obtain ⟨M, ψ, σ, g⟩ := hτ.1.exists_isSurgeryGluing
  have := g.connectedSpace
  obtain ⟨Φ, hΦ⟩ := g.exists_presentationFunctional h3 hA hτ
  obtain ⟨z, hz⟩ := exists_isPairValue M r A (∅ : _root_.Skein.FramedLink (𝓡 3) M.carrier)
  refine ⟨M.carrier, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, Manifold.Orientation.ofOther M.orientation, z, hz, ?_⟩
  obtain ⟨D, hD⟩ := L.exists_representsFramed
  rw [Canon.ClosedOrientedManifold.IsPairValue.eq_apply h3 hA hτ g hΦ
      (isPairValue_toOther h3 hA (_root_.Skein.OtherBridge.linkClass_eq_empty
        (Canon.FramedLink.emptyLink (𝓡 3) M.carrier) rfl) hz),
    apply_mk_emptyLink hodd hΦ g hD, bracketEval_evenKirbyBracket h5 hA he hD, norm_mul, norm_mul,
    norm_pow, norm_zpow, norm_bhmvKappa h5 hA, one_zpow, mul_one, norm_so3Eta hA]
  congr 2
  have := Fintype.card_congr e
  rw [Fintype.card_fin, Fintype.card_fin, seifertStrands] at this
  omega

end WRT.SO3Star
