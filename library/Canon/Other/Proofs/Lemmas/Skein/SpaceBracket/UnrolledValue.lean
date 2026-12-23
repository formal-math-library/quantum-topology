import Canon.Other.Proofs.Lemmas.Knot.ProjectionPlanar
import Canon.Other.Proofs.Lemmas.Knot.SmoothingPlanar
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Abelian.Circle
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Abelian.Link
import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket.BracketValue

/-!
# The renormalised value as a value read from codes

The renormalised value of links in space coloured by typical modules and by the two-dimensional
module of the unrolled quantum group is read from their codes, the second colour being that of
the unoriented components. At `A = ω q^(1/2)` the curl factor is `-A³` and the skein coefficients
are `A`, `A⁻¹` and `-(A² + A⁻²)`.

## Main result

* `Canon.Skein.SpaceBracket.isDiagrammaticValue_abelian`
-/

noncomputable section

open Function
open scoped Manifold

namespace Canon

/-- Framed links with the same curves and vectors are isotopic, component by component. -/
theorem SpatialFramedLink.isIsotopicVia_of_eq {F G : SpatialFramedLink}
    (e : Fin F.numComponents ≃ Fin G.numComponents) (hc : ∀ i, F.curve i = G.curve (e i))
    (hw : ∀ i, F.framing i = G.framing (e i)) : F.IsIsotopicVia G e :=
  isIsotopicVia_of_family e (H := fun i _ => F.curve i) (W := fun i _ => F.framing i)
    (fun i => (F.smooth i).comp contDiff_snd) (fun i => (F.isFraming i).1.comp contDiff_snd)
    (fun i _ => F.periodic i) (fun i _ => F.deriv_ne_zero i) (fun _ => F.eq_imp)
    (fun i _ => F.isFraming i) (fun _ => rfl) (fun _ => rfl) hc hw

namespace Skein.SpaceBracket

open FrameParity WritheForm
open UnrolledWeightModule (halfQ codeValue codeValue_skein codeValue_addCircle)

variable {r : ℕ} [r.AtLeastTwo] {ι : Type} [DecidableEq ι] {α : ι → ℂ} {ω : ℂˣ}

/-- A coloured step keeps the value. -/
private lemma linkValue_of_isColouredStep (hω : (ω : ℂ) ^ 2 = -1) {L L' : FramedLink (𝓡 3) E3}
    {f : Fin L.numComponents → ι ⊕ Unit} {f' : Fin L'.numComponents → ι ⊕ Unit}
    (h : L.IsColouredStep (Sum.inr ()) f L' f') :
    UnrolledWeightModule.linkValue r α ω (toSpatial L) f =
      UnrolledWeightModule.linkValue r α ω (toSpatial L') f' := by
  obtain ⟨e, s, Φ, ⟨hs, hb⟩, h0, h1, hf, hs'⟩ := h
  obtain ⟨n, b, hLb⟩ := L
  change Fin n → ℝ × ℝ → TangentBundle (𝓡 3) E3 at Φ
  obtain rfl : b = fun i t => Φ i (0, t) := funext fun i => funext fun t => (h0 i t).symm
  have h₁ := UnrolledWeightModule.linkValue_of_isIsotopicVia (r := r) (α := α) (ω := ω)
    (toSpatial_isIsotopicVia_of_family hs hb) f
  set G := toSpatial ⟨n, fun i t => Φ i (1, t), hb 1⟩
  have h1' : ∀ (i : Fin n) (t : ℝ),
      Φ i (1, t) = L'.band (e i) (if s i = true then -t else t) := h1
  have hrev : (G.reverseComponents s).IsIsotopicVia (toSpatial L') e := by
    refine SpatialFramedLink.isIsotopicVia_of_eq (F := G.reverseComponents s) (G := toSpatial L') e
      (fun (i : Fin n) => funext fun t => ?_) fun (i : Fin n) => funext fun t => ?_
    · show (if s i then (Φ i (1, -t)).proj else (Φ i (1, t)).proj) = (L'.band (e i) t).proj
      rw [h1', h1']
      cases s i <;> simp
    · show (if s i then (Φ i (1, -t)).snd else (Φ i (1, t)).snd) = (L'.band (e i) t).snd
      rw [h1', h1']
      cases s i
      · rfl
      · exact congrArg (fun u => ((L'.band (e i) u).2 : E3)) (neg_neg t)
  refine h₁.trans ((UnrolledWeightModule.linkValue_reverseComponents hω G f hs').symm.trans ?_)
  rw [← UnrolledWeightModule.linkValue_of_isIsotopicVia hrev f']
  exact congrArg (UnrolledWeightModule.linkValue r α ω _) (funext fun i => (hf i).symm)

/-- Another framing changes the value by the curl factor. -/
private lemma linkValue_of_proj_eq {n : ℕ} {b b' : Fin n → ℝ → TangentBundle (𝓡 3) E3}
    (hb : IsFramedLinkBand b) (hb' : IsFramedLinkBand b')
    (h : ∀ i u, (b' i u).proj = (b i u).proj) (f : Fin n → ι ⊕ Unit) :
    UnrolledWeightModule.linkValue r α ω (toSpatial ⟨n, b, hb⟩) f =
      UnrolledWeightModule.linkValue r α ω (toSpatial ⟨n, b', hb'⟩) f *
        (((-(ω * halfQ r) ^ 3) ^ colourShift (Sum.inr ()) hb hb' f : ℂˣ) : ℂ) := by
  classical
  set F := toSpatial ⟨n, b, hb⟩
  set F' := toSpatial ⟨n, b', hb'⟩
  have hcur : ∀ i : Fin n, F'.curve i = F.curve i := fun i => funext fun u => h i u
  have hφ : ∀ i : Fin n, IsFraming (F'.curve i) (F.framing i) := fun i =>
    (hcur i).symm ▸ F.isFraming i
  have hX : (⟨F'.toLink, F.framing, hφ⟩ : SpatialFramedLink).IsIsotopicVia F (Equiv.refl _) :=
    SpatialFramedLink.isIsotopicVia_of_eq _ hcur fun _ => rfl
  rw [← UnrolledWeightModule.linkValue_of_isIsotopicVia hX f]
  refine (UnrolledWeightModule.linkValue_of_framing (M := F'.toLink) (φ := F'.framing)
    (φ' := F.framing) (hφ := F'.isFraming) (hφ' := hφ) f).trans ?_
  refine congrArg (fun z : ℤ => _ * (((-(ω * halfQ r) ^ 3) ^ z : ℂˣ) : ℂ)) ?_
  refine Finset.sum_congr (@Finset.filter_congr_decidable _ _ _ _ _) fun i _ =>
    congrArg₂ (· - ·) ?_ ?_
  · exact (dif_pos rfl).symm.trans (hX.linkingMatrix_eq i i).symm
  · exact (dif_pos rfl : F'.linkingMatrix i i = F'.framingNumber i).symm

/-- The renormalised value with two-dimensional components is read from codes, with curl factor
`-A³` at `A = ω q^(1/2)`. -/
theorem isDiagrammaticValue_abelian (hr : 3 ≤ r) (hω : (ω : ℂ) ^ 2 = -1) :
    IsDiagrammaticValue (Sum.inr () : ι ⊕ Unit)
      (fun L f => UnrolledWeightModule.linkValue r α ω (toSpatial L) f)
      (fun D _ => codeValue r α ω D) (-(ω * halfQ r) ^ 3) ((ω * halfQ r : ℂˣ) : ℂ)
      (((ω * halfQ r)⁻¹ : ℂˣ) : ℂ)
      (-(((ω * halfQ r : ℂˣ) : ℂ) ^ 2 + (((ω * halfQ r)⁻¹ : ℂˣ) : ℂ) ^ 2)) where
  step h := linkValue_of_isColouredStep hω h
  frame hb hb' h f := (linkValue_of_proj_eq hb hb' h f).trans (mul_comm _ _)
  code := by
    intro D inst M h c hc f hD
    exact UnrolledWeightModule.linkValue_eq_codeValue hD
      (isIsotopicVia_verticalLink (L := M)) f fun _ => rfl
  skein := by
    intro D inst c hP hc EA instA EB instB eA rA eB rB hA hB
    have hplanar : ∀ b, (D.toUnorientedDiagram.smooth c b).IsPlanar := fun b =>
      UnorientedDiagram.IsPlanar.smooth hP c b
    refine (codeValue_skein hω hP (hA.isIso_smooth.isPlanar_iff.1 (hplanar false))
      (hB.isIso_smooth.isPlanar_iff.1 (hplanar true)) hc hA hB).trans ?_
    simp [halfQ, smul_eq_mul, mul_comm]
  circle := by
    intro D inst inst' hP hcol hcirc
    refine (codeValue_addCircle hr hω hP hcol hcirc).trans ?_
    simp [halfQ, smul_eq_mul, mul_comm]
    ring_nf
    simp

end Skein.SpaceBracket

end Canon
