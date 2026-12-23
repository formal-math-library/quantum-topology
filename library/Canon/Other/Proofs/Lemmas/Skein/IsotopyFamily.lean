import Canon.Other.Proofs.Skein.FramedLink
import Canon.Other.Proofs.Lemmas.Manifold.TangentMapFamily
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# Isotopies from smooth families

A smooth family of injective immersions moves a framed link by isotopy, and two families of framed
links that stay disjoint give a family of disjoint unions.
-/

open scoped Manifold ContDiff

namespace Canon.FramedLink

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A smooth family of framed links with a fixed number of components. -/
def IsSmoothFamily {n : ℕ} (Φ : Fin n → ℝ × ℝ → TangentBundle I M) : Prop :=
  (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (Φ i)) ∧ ∀ s, IsFramedLinkBand fun i t => Φ i (s, t)

/-- The member at `s` of a smooth family of framed links. -/
def IsSmoothFamily.member {n : ℕ} {Φ : Fin n → ℝ × ℝ → TangentBundle I M} (h : IsSmoothFamily Φ)
    (s : ℝ) : FramedLink I M := ⟨n, fun i t => Φ i (s, t), h.2 s⟩

theorem IsSmoothFamily.isIsotopic {n : ℕ} {Φ : Fin n → ℝ × ℝ → TangentBundle I M}
    (h : IsSmoothFamily Φ) : (h.member 0).IsIsotopic (h.member 1) :=
  .rel _ _ ⟨Equiv.refl _, fun _ => false, Φ, h.1, h.2, fun _ _ => rfl, fun _ _ => rfl⟩

/-- Renumbering the components gives an isotopic link. -/
theorem isIsotopic_of_band_eq {L L' : FramedLink I M}
    (e : Fin L.numComponents ≃ Fin L'.numComponents) (h : ∀ i, L'.band (e i) = L.band i) :
    L.IsIsotopic L' :=
  .rel _ _ (.of_band_eq e (fun _ => false) fun i t => congrFun (h i) t)

theorem isSmoothFamily_const (L : FramedLink I M) :
    IsSmoothFamily fun i (p : ℝ × ℝ) => L.band i p.2 :=
  ⟨fun i => (L.isFramedLinkBand.smooth i).comp contDiff_snd.contMDiff, fun _ => L.isFramedLinkBand⟩

theorem IsSmoothFamily.append {n m : ℕ} {Φ : Fin n → ℝ × ℝ → TangentBundle I M}
    {Ψ : Fin m → ℝ × ℝ → TangentBundle I M} (hΦ : IsSmoothFamily Φ) (hΨ : IsSmoothFamily Ψ)
    (hd : ∀ s, Disjoint (hΦ.member s).image (hΨ.member s).image) :
      IsSmoothFamily (Fin.append Φ Ψ) := by
  refine ⟨fun i => ?_, fun s => ?_⟩
  · induction i using Fin.addCases with
    | left i => simpa using hΦ.1 i
    | right i => simpa using hΨ.1 i
  · have e : (fun i t => Fin.append Φ Ψ i (s, t)) =
        Fin.append (fun i t => Φ i (s, t)) (fun i t => Ψ i (s, t)) := by
      funext i
      induction i using Fin.addCases with
      | left i => simp
      | right i => simp
    rw [e]
    exact ((hΦ.member s).union (hΨ.member s) (hd s)).isFramedLinkBand

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

theorem isSmoothFamily_map (L : FramedLink I M) {g : ℝ → M → N}
    (hg : ContMDiff (𝓘(ℝ).prod I) J ∞ fun p : ℝ × M => g p.1 p.2)
    (hinj : ∀ s, Function.Injective (g s))
    (himm : ∀ s x, Function.Injective (mfderiv I J (g s) x)) :
    IsSmoothFamily fun i (p : ℝ × ℝ) => tangentMap I J (g p.1) (L.band i p.2) := by
  refine ⟨fun i => ?_, fun s => L.isFramedLinkBand.map
    (hg.comp (contMDiff_const.prodMk contMDiff_id)) (hinj s) (himm s)⟩
  exact (contMDiff_tangentMap_family hg).comp (f := fun p : ℝ × ℝ => (p.1, L.band i p.2))
    (contDiff_fst.contMDiff.prodMk ((L.isFramedLinkBand.smooth i).comp contDiff_snd.contMDiff))

end Canon.FramedLink
