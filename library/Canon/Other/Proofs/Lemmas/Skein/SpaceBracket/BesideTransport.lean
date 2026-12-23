import Canon.Other.Proofs.Knot.Framed.Sphere
import Canon.Other.Proofs.Lemmas.Skein.SurfaceAlgebra.Components
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.Pullback
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.BesideFunctional
import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket.Ambient

/-!
# Moving a coloured link beside a given one

A framed link in space, some of whose components an ambient isotopy carries onto the components
of a link `P`, is isotopic to the union of `P`, with some framings, and a link in the complement
of `P`.

## Main result

* `Canon.Skein.SpaceBracket.exists_besideLink_isIsotopicVia`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein.SpaceBracket

open FrameParity WritheForm

/-- An ambient isotopy that carries the components of `F` numbered by `ι` onto those of `P`
carries `F` onto the union of `P`, with some framings, and a link in an open set that is the
complement of `P`; the colours go along when the other components have the colour `k₀`. -/
theorem exists_besideLink_isIsotopicVia {κ : Type} {k₀ : κ} {P : FramedLink (𝓡 3) E3}
    {f : Fin P.numComponents → κ} {U : TopologicalSpace.Opens E3}
    (hU : Disjoint P.image (U : Set E3)) (hsub : P.imageᶜ ⊆ (U : Set E3))
    {F : SpatialFramedLink} {χ : Fin F.numComponents → κ}
    {ι : Fin P.numComponents → Fin F.numComponents} (hι : Injective ι)
    (hχ : ∀ i, χ (ι i) = f i) (hχ₀ : ∀ j, j ∉ range ι → χ j = k₀) (ψ : AmbientIsotopy)
    (h : Fin P.numComponents → CircleReparam)
    (hψ : ∀ i t, ψ.toFun 1 (F.curve (ι i) t) = P.curve i ((h i).toFun t)) :
    ∃ (L : FramedLink (𝓡 3) U) (e : Fin F.numComponents ≃ Fin (besideLink P hU L).numComponents)
      (φ : Fin (besideLink P hU L).numComponents → ℝ → E3)
      (hφ : ∀ j, IsFraming ((toSpatial (besideLink P hU L)).curve j) (φ j)),
      F.IsIsotopicVia ⟨(toSpatial (besideLink P hU L)).toLink, φ, hφ⟩ e ∧
        (∀ j, besideColouring k₀ P f hU L (e j) = χ j) ∧
        ∀ j : Fin L.numComponents, φ (Fin.natAdd P.numComponents j) =
          (toSpatial (besideLink P hU L)).framing (Fin.natAdd P.numComponents j) := by
  classical
  have hinv : ContDiff ℝ ∞ (ψ.invFun 1) := ψ.smooth_inv.comp (contDiff_const.prodMk contDiff_id)
  have hframe : ∀ j, IsFraming (fun t => ψ.toFun 1 (F.curve j t))
      fun t => fderiv ℝ (ψ.toFun 1) (F.curve j t) (F.framing j t) := fun j =>
    (F.isFraming j).map (ψ.contDiff_toFun 1) hinv (ψ.left_inv 1) (F.smooth j) (F.periodic j)
  -- the components outside `P`
  let Q : Finset (Fin F.numComponents) := Finset.univ.filter fun j => j ∉ range ι
  let σ : Fin Q.card ↪ Fin F.numComponents := (Q.orderEmbOfFin rfl).toEmbedding
  have hσ : ∀ k, σ k ∉ range ι := fun k =>
    (Finset.mem_filter.1 (Q.orderEmbOfFin_mem rfl k)).2
  have hσ' : ∀ j, j ∉ range ι → ∃ k, σ k = j := fun j hj => by
    have hmem : j ∈ Q := Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩
    rw [← Finset.map_orderEmbOfFin_univ Q rfl] at hmem
    obtain ⟨k, -, hk⟩ := Finset.mem_map.1 hmem
    exact ⟨k, hk⟩
  have hbij : Bijective (Fin.append ι σ) := by
    refine ⟨fun x y e => ?_, fun j => ?_⟩
    · induction x using Fin.addCases <;> induction y using Fin.addCases <;>
        simp only [Fin.append_left, Fin.append_right] at e
      · exact congrArg _ (hι e)
      · exact absurd ⟨_, e⟩ (hσ _)
      · exact absurd ⟨_, e.symm⟩ (hσ _)
      · exact congrArg _ (σ.injective e)
    · by_cases hj : j ∈ range ι
      · obtain ⟨i, rfl⟩ := hj
        exact ⟨Fin.castAdd _ i, Fin.append_left ..⟩
      · obtain ⟨k, hk⟩ := hσ' j hj
        exact ⟨Fin.natAdd _ k, (Fin.append_right ..).trans hk⟩
  -- they are carried into `U`
  obtain ⟨⟨m, b, hb⟩, hL⟩ := FramedLink.exists_map_eq (f := (Subtype.val : U → E3))
    contMDiff_subtype_val Subtype.val_injective
    (fun x => ((standardOrientation 3).isOrientationPreserving_restrict U x).bijective)
    ((moved ψ F.toFramedLink).sublink σ) (fun x hx => by
      obtain ⟨k, t, rfl⟩ := FramedLink.mem_image.1 hx
      refine ⟨⟨_, hsub fun hP => ?_⟩, rfl⟩
      obtain ⟨i, s, hs⟩ := FramedLink.mem_image.1 hP
      obtain ⟨u, rfl⟩ := (h i).surjective s
      exact hσ k ⟨i, (F.eq_imp _ _ u t (ψ.injective_toFun 1 ((hψ i u).trans hs))).1⟩)
  simp only [FramedLink.map, FramedLink.sublink, FramedLink.mk.injEq] at hL
  obtain ⟨rfl, hb'⟩ := hL
  replace hb' := eq_of_heq hb'
  set L : FramedLink (𝓡 3) U := ⟨Q.card, b, hb⟩
  have hl : ∀ i t, (besideLink P hU L).band (Fin.castAdd Q.card i) t = P.band i t :=
    fun i t => congrFun (Fin.append_left _ _ i) t
  have hr : ∀ k t, (besideLink P hU L).band (Fin.natAdd P.numComponents k) t =
      push ψ (F.toFramedLink.band (σ k) t) := fun k t =>
    (congrFun (Fin.append_right _ _ k) t).trans (congrFun (congrFun hb' k) t)
  let e : Fin F.numComponents ≃ Fin (P.numComponents + Q.card) :=
    (Equiv.ofBijective _ hbij).symm
  -- the framings
  let φ : Fin (P.numComponents + Q.card) → ℝ → E3 := Fin.append
    (fun i s => fderiv ℝ (ψ.toFun 1) (F.curve (ι i) ((h i).symm.toFun s))
      (F.framing (ι i) ((h i).symm.toFun s)))
    fun k => (toSpatial (besideLink P hU L)).framing (Fin.natAdd P.numComponents k)
  have hsymm : ∀ i t, (h i).symm.toFun ((h i).toFun t) = t := fun i t =>
    (h i).toOrderIso.symm_apply_apply t
  have hφ : ∀ x, IsFraming ((toSpatial (besideLink P hU L)).curve x) (φ x) := by
    intro (x : Fin (P.numComponents + Q.card))
    induction x using Fin.addCases with
    | left i =>
      have hc : (toSpatial (besideLink P hU L)).curve (Fin.castAdd Q.card i) =
          fun s => ψ.toFun 1 (F.curve (ι i) ((h i).symm.toFun s)) := funext fun s => by
        rw [hψ, show (h i).toFun ((h i).symm.toFun s) = s from (h i).toFun_symm s]
        exact congrArg (·.proj) (hl i s)
      simp only [φ, Fin.append_left, hc]
      exact (hframe (ι i)).comp (h i).symm.smooth
        (fun t => ⟨1, by rw [(h i).symm.map_add_one]; simp⟩)
        ((ψ.contDiff_toFun 1).comp (F.smooth (ι i)))
    | right k =>
      simp only [φ, Fin.append_right]
      exact (toSpatial (besideLink P hU L)).isFraming _
  have hback : ∀ j, Fin.append ι σ (e j) = j := Equiv.ofBijective_apply_symm_apply _ hbij
  let g : Fin (P.numComponents + Q.card) → CircleReparam := Fin.append h fun _ => CircleReparam.id
  have hcurve : ∀ (x : Fin (P.numComponents + Q.card)) t,
      ψ.toFun 1 (F.curve (Fin.append ι σ x) t) =
        (toSpatial (besideLink P hU L)).curve x ((g x).toFun t) := fun x t => by
    induction x using Fin.addCases <;> simp only [g, Fin.append_left, Fin.append_right]
    · exact (hψ _ t).trans (congrArg (·.proj) (hl _ _)).symm
    · exact (congrArg (·.proj) (hr _ t)).symm
  have hhom : ∀ x : Fin (P.numComponents + Q.card),
      AreFramingsHomotopic (fun t => (toSpatial (besideLink P hU L)).curve x ((g x).toFun t))
        (fun t => fderiv ℝ (ψ.toFun 1) (F.curve (Fin.append ι σ x) t)
          (F.framing (Fin.append ι σ x) t))
        fun t => φ x ((g x).toFun t) := fun x => by
    rw [← funext (hcurve x)]
    induction x using Fin.addCases with
    | left i =>
      simp only [g, φ, Fin.append_left, hsymm]
      exact (hframe (ι i)).homotopic_refl
    | right k =>
      simp only [g, φ, Fin.append_right]
      have hv : (fun t => fderiv ℝ (ψ.toFun 1) (F.curve (σ k) t) (F.framing (σ k) t)) =
          fun t => (toSpatial (besideLink P hU L)).framing (Fin.natAdd P.numComponents k) t :=
        funext fun t => by
          refine Eq.symm
            ((congrArg (fun p : TangentBundle (𝓡 3) E3 => (p.2 : E3)) (hr k t)).trans ?_)
          show mfderiv (𝓡 3) (𝓡 3) (ψ.toFun 1) _ _ = _
          rw [mfderiv_eq_fderiv]
          rfl
      exact hv ▸ (hframe (σ k)).homotopic_refl
  have hcol : ∀ x : Fin (P.numComponents + Q.card),
      besideColouring k₀ P f hU L x = χ (Fin.append ι σ x) := fun x => by
    induction x using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right]
    · exact (Fin.append_left _ _ _).trans (hχ _).symm
    · exact (Fin.append_right _ _ _).trans (hχ₀ _ (hσ _)).symm
  refine ⟨L, e, φ, hφ, ⟨ψ, fun j => g (e j),
    fun j t => (congrArg (fun i => ψ.toFun 1 (F.curve i t)) (hback j)).symm.trans (hcurve (e j) t),
    fun j => Eq.subst (motive := fun i => AreFramingsHomotopic
      (fun t => (toSpatial (besideLink P hU L)).curve (e j) ((g (e j)).toFun t))
      (fun t => fderiv ℝ (ψ.toFun 1) (F.curve i t) (F.framing i t))
      fun t => φ (e j) ((g (e j)).toFun t)) (hback j) (hhom (e j))⟩,
    fun j => (hcol (e j)).trans (congrArg χ (hback j)), fun k => Fin.append_right ..⟩

end Canon.Skein.SpaceBracket
