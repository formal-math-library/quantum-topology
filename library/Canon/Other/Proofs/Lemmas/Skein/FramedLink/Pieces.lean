import Canon.Other.Proofs.Lemmas.Skein.SkeinModule.OpenPieceLift
import Canon.Other.Proofs.Lemmas.Skein.Threading.Union
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local

/-!
# Framed links from pieces and partial maps

A framed link inside an open set is carried by a map that is there a local diffeomorphism and
injective, and one inside the range of such a map comes from one of its source. Components taken
from finitely many framed links with disjoint images form a framed link.

## Main results

* `Canon.FramedLink.exists_push`
* `Canon.FramedLink.exists_pull`
* `Canon.FramedLink.exists_of_components`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.FramedLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [FiniteDimensional ℝ E'] [J.Boundaryless] in
/-- A link inside an open set is carried by a map that is there an injective local
diffeomorphism. -/
theorem exists_push (L : FramedLink I M) (U : TopologicalSpace.Opens M) (hL : L.image ⊆ U)
    (f : M → N) (hf : ∀ x ∈ U, IsLocalDiffeomorphAt I J ∞ f x) (hinj : InjOn f U) :
    ∃ (L' : FramedLink J N) (e : Fin L.numComponents ≃ Fin L'.numComponents),
      ∀ i t, L'.band (e i) t = tangentMap I J f (L.band i t) := by
  obtain ⟨L₀, hL₀⟩ := L.exists_map_subtypeVal_eq U hL
  have hval : ∀ x : U, Injective (mfderiv I I (Subtype.val : U → M) x) := fun x =>
    (ManifoldOrientation.bijective_differential_val (I := I) U x).1
  have hg : ContMDiff I J ∞ fun x : U => f x := fun x =>
    (hf x x.2).contMDiffAt.comp x (contMDiff_subtype_val x)
  have hgd : ∀ x : U, Injective (mfderiv I J (fun x : U => f x) x) := fun x => by
    rw [show (fun x : U => f x) = f ∘ (Subtype.val : U → M) from rfl,
      mfderiv_comp x ((hf x x.2).mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))]
    exact fun a b e => hval x ((bijective_differential (hf x x.2) (by simp)).1 e)
  have h := hL₀ Subtype.val_injective hval
  subst h
  refine ⟨L₀.map hg (fun a b e => Subtype.ext (hinj a.2 b.2 e)) hgd, Equiv.refl _, fun i t => ?_⟩
  exact tangentMap_comp_at (L₀.band i t) ((hf _ (L₀.band i t).proj.2).mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))

omit [FiniteDimensional ℝ E] in
/-- A link inside the range of an injective map with bijective differentials comes from a link. -/
theorem exists_pull [Nonempty N] (L : FramedLink I M) {j : N → M} (hj : ContMDiff J I ∞ j)
    (hji : Injective j) (hd : ∀ p, Bijective (mfderiv J I j p)) (hL : L.image ⊆ range j) :
    ∃ (L' : FramedLink J N) (e : Fin L.numComponents ≃ Fin L'.numComponents),
      ∀ i t, tangentMap J I j (L'.band (e i) t) = L.band i t := by
  obtain ⟨L', h⟩ := exists_map_eq_of_image_subset hj hji hd L hL
  subst h
  exact ⟨L', Equiv.refl _, fun _ _ => rfl⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- Components taken from links with disjoint images form a link. -/
theorem exists_of_components {n : ℕ} (K : Fin n → FramedLink I M)
    (c : ∀ j, Fin (K j).numComponents)
    (hd : Pairwise fun i j => Disjoint (K i).image (K j).image) :
    ∃ (L : FramedLink I M) (e : Fin n ≃ Fin L.numComponents),
      ∀ j, L.band (e j) = (K j).band (c j) :=
  ⟨⟨n, fun j => (K j).band (c j),
    { smooth := fun j => (K j).isFramedLinkBand.smooth _
      periodic := fun j => (K j).isFramedLinkBand.periodic _
      injective := fun i j s t h => by
        rcases eq_or_ne i j with rfl | hij
        · exact ⟨rfl, ((K i).isFramedLinkBand.injective _ _ s t h).2⟩
        · exact absurd (h ▸ (K i).proj_band_mem_image (c i) s :
            ((K j).band (c j) t).proj ∈ (K i).image)
            ((hd hij).notMem_of_mem_right ((K j).proj_band_mem_image (c j) t))
      independent := fun j => (K j).isFramedLinkBand.independent _ }⟩, Equiv.refl _, fun _ => rfl⟩

end Canon.FramedLink

end
