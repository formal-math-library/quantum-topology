/-
Framed links of the unpunctured part of a surface as generalized framed links.
-/
import Canon.Lemmas.Skein.BandFamilyMap
import Canon.Skein.RogerYang.Link

/-!
# Framed links as generalized framed links

Let `Sbar` be a surface with a set `V` of punctures, and let `f : F → Sbar` be an embedding of a
surface that misses the punctures. The thickened map `(x, t) ↦ (f x, t)` carries each framed link of
`F × ℝ` to a generalized framed link of the punctured surface, and this link has no arcs.

## Main definitions

* `Published2.RogerYang.ofFramedLink`: the generalized framed link that `f` makes of a framed link.
-/

open scoped Manifold ContDiff
open Function

namespace Published2.RogerYang

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {V : Set Sbar} {f : F → Sbar}

/-- Disjoint annuli that keep off the lines over the punctures parametrise a generalized framed link
without arcs. -/
theorem isLinkParam_of_isBandFamily {n : ℕ} {c : Fin n → ℝ × ℝ → Sbar × ℝ}
    (hc : Skein.IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) c) (hV : ∀ p ∈ Skein.bandSet c, p.1 ∉ V)
    (a : Fin 0 → ℝ × ℝ → Sbar × ℝ) : Skein.RogerYang.IsLinkParam V c a :=
  ⟨hc, hV, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0, Set.disjoint_iUnion_right.2 fun i => i.elim0⟩

/-- A smooth injective map with injective differential carries the annuli of a framed link of
`F × ℝ` to disjoint annuli. -/
theorem isBandFamily_prodMap (hf : ContMDiff J (𝓡 2) ∞ f) (hinj : Injective f)
    (hd : ∀ x, Injective (mfderiv J (𝓡 2) f x)) {n : ℕ} {b : Fin n → ℝ × ℝ → F × ℝ}
    (hb : Skein.IsBandFamily (J.prod 𝓘(ℝ, ℝ)) b) :
    Skein.IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) fun i p => Prod.map f id (b i p) :=
  hb.comp_of_injOn (hf.prodMap contMDiff_id) (hinj.prodMap injective_id).injOn
    (fun x _ => by
      rw [mfderiv_prodMap (hf.mdifferentiableAt (by simp)) mdifferentiableAt_id, mfderiv_id]
      exact (hd x.1).prodMap injective_id) fun _ _ => BoundarylessManifold.isInteriorPoint

variable [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar]

/-- The generalized framed link of the surface `Sbar` punctured at `V` that an embedding
`f : F → Sbar` of a surface into the complement of the punctures makes of a framed link `L` of
`F × ℝ`: the image of `L` under the map `(x, t) ↦ (f x, t)`. It consists of framed knots.

See more: roger-yang-skein-algebra-arcs p.5
See more: przytycki-fundamentals-kbsm p.5
Convention: an embedding is a smooth injective map with injective differential; links are recorded by the points of their bands. -/
def ofFramedLink (hf : ContMDiff J (𝓡 2) ∞ f) (hinj : Injective f)
    (hd : ∀ x, Injective (mfderiv J (𝓡 2) f x)) (hV : ∀ x, f x ∉ V)
    (L : Skein.FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)) : Skein.RogerYang.Link V :=
  ⟨Prod.map f id '' L, by
    obtain ⟨n, b, hb, hL⟩ := L.exists_bands
    have hS : Prod.map f id '' (L : Set (F × ℝ)) =
        Skein.bandSet fun i p => Prod.map f id (b i p) := by
      rw [Skein.bandSet_comp]
      exact congrArg _ hL
    refine ⟨n, 0, _, fun i => i.elim0,
      isLinkParam_of_isBandFamily (isBandFamily_prodMap hf hinj hd hb) ?_ _, ?_⟩
    · rw [← hS]
      rintro _ ⟨x, -, rfl⟩
      exact hV x.1
    · rw [Skein.bandSystemSet, Skein.arcBandSet, Set.iUnion_of_empty, Set.union_empty, hS]⟩

end Published2.RogerYang
