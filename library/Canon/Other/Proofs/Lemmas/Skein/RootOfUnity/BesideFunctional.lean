import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket.ColouredCircle
import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket.ColouredTriple
import Canon.Other.Proofs.Skein.SkeinModule.Map

/-!
# Values of coloured links beside a coloured link

Let `P` be a framed link in space, coloured, and `U` an open set off it. The value of the union
of `P` with a link in `U`, whose components have the colour `k₀`, is a linear form on the skein
module of `U`, when the value is read from coloured codes with the Kauffman bracket's
coefficients at `k₀`.

## Main definition

* `Canon.Skein.SpaceBracket.IsDiagrammaticValue.besideFunctional`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein.SpaceBracket

open FrameParity WritheForm

variable {κ : Type} (k₀ : κ) (P : FramedLink (𝓡 3) E3) (f : Fin P.numComponents → κ)

/-- The colour of a point of space: that of its component of `P`, and `k₀` off `P`. -/
def besideColour : E3 → κ :=
  Function.extend (fun p : Fin P.numComponents × ℝ => P.curve p.1 p.2) (fun p => f p.1)
    fun _ => k₀

/-- The points of a component of `P` have its colour. -/
lemma besideColour_curve (i : Fin P.numComponents) (t : ℝ) :
    besideColour k₀ P f (P.curve i t) = f i :=
  Function.FactorsThrough.extend_apply
    (f := fun p : Fin P.numComponents × ℝ => P.curve p.1 p.2)
    (fun p q e => congrArg f (P.isFramedLinkBand.injective p.1 q.1 p.2 q.2 e).1)
    (fun _ => k₀) (i, t)

/-- The points off `P` have the colour `k₀`. -/
lemma besideColour_of_notMem {x : E3} (hx : x ∉ P.image) : besideColour k₀ P f x = k₀ :=
  Function.extend_apply' _ _ _ fun ⟨p, hp⟩ => hx (hp ▸ P.proj_band_mem_image p.1 p.2)

variable {U : TopologicalSpace.Opens E3} (hU : Disjoint P.image (U : Set E3))

/-- The union of `P` with a link in the open set `U` off it. -/
def besideLink (L : FramedLink (𝓡 3) U) : FramedLink (𝓡 3) E3 :=
  P.union (L.map contMDiff_subtype_val Subtype.val_injective
      ((standardOrientation 3).isOrientationPreserving_restrict U).injective_mfderiv)
    (L.disjoint_image_map contMDiff_subtype_val Subtype.val_injective
      ((standardOrientation 3).isOrientationPreserving_restrict U).injective_mfderiv
      (hU.mono_right (range_subset_iff.2 fun x => x.2))).symm

/-- The colours of the union: those of `P`, and `k₀` on the link in `U`. -/
def besideColouring (L : FramedLink (𝓡 3) U) : Fin (besideLink P hU L).numComponents → κ :=
  Fin.append f fun _ => k₀

variable {k₀ P f hU}

/-- The framed points of the union are those of the two links. -/
lemma support_besideLink (L : FramedLink (𝓡 3) U) :
    (besideLink P hU L).support =
      tangentMap (𝓡 3) (𝓡 3) (Subtype.val : U → E3) '' L.support ∪ P.support := by
  rw [besideLink, FramedLink.support_union, FramedLink.support_map, union_comm]

/-- Each point of the union has the colour of its component. -/
lemma besideColour_besideLink (L : FramedLink (𝓡 3) U)
    (i : Fin (besideLink P hU L).numComponents) (t : ℝ) :
    besideColour k₀ P f ((besideLink P hU L).curve i t) = besideColouring k₀ P f hU L i := by
  induction i using Fin.addCases with
  | left i =>
    refine Eq.trans ?_ ((besideColour_curve k₀ P f i t).trans (Fin.append_left _ _ i).symm)
    exact congrArg (fun b : ℝ → TangentBundle (𝓡 3) E3 => besideColour k₀ P f (b t).proj)
      (Fin.append_left _ _ i)
  | right i =>
    refine Eq.trans ?_ (Fin.append_right _ _ i).symm
    refine (congrArg (fun b : ℝ → TangentBundle (𝓡 3) E3 => besideColour k₀ P f (b t).proj)
      (Fin.append_right _ _ i)).trans ?_
    exact besideColour_of_notMem k₀ P f fun h => hU.notMem_of_mem_left h (L.band i t).proj.2

/-- The components of the union are coloured by points. -/
lemma isColouredBy_besideLink (L : FramedLink (𝓡 3) U) :
    (toSpatial (besideLink P hU L)).toLink.IsColouredBy (besideColour k₀ P f) := fun i t =>
  (besideColour_besideLink L i t).trans (besideColour_besideLink L i 0).symm

/-- Unions with two links in `U` have the components of other colours than `k₀` in common. -/
lemma keepsColours_besideLink (L L' : FramedLink (𝓡 3) U) :
    (toSpatial (besideLink P hU L)).toLink.KeepsColours (toSpatial (besideLink P hU L')).toLink
      (besideColour k₀ P f) k₀ := fun i hi => by
  change Fin (P.numComponents + L.numComponents) at i
  induction i using Fin.addCases with
  | left i =>
    refine ⟨Fin.castAdd _ i, CircleReparam.id, fun t => ?_⟩
    have he : ∀ M : FramedLink (𝓡 3) U,
        (besideLink P hU M).band (Fin.castAdd M.numComponents i) = P.band i :=
      fun M => Fin.append_left _ _ i
    exact congrArg (·.proj) (congrFun ((he L').trans (he L).symm) t)
  | right i =>
    exact absurd ((besideColour_besideLink L _ 0).trans (Fin.append_right _ _ i)) hi

/-- An isotopy in `U` is a coloured step of the unions, standing still on `P`. -/
lemma isColouredStep_besideLink {L L' : FramedLink (𝓡 3) U} (h : L.IsotopyStep L') :
    (besideLink P hU L).IsColouredStep k₀ (besideColouring k₀ P f hU L) (besideLink P hU L')
      (besideColouring k₀ P f hU L') := by
  obtain ⟨e, r, Φ, hs, hb, h0, h1⟩ := h
  let e' : Fin (P.numComponents + L.numComponents) ≃ Fin (P.numComponents + L'.numComponents) :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr (Equiv.refl _) e).trans finSumFinEquiv)
  let r' : Fin (P.numComponents + L.numComponents) → Bool := Fin.append (fun _ => false) r
  let Ψ : Fin (P.numComponents + L.numComponents) → ℝ × ℝ → TangentBundle (𝓡 3) E3 :=
    Fin.append (fun i p => P.band i p.2)
      fun i p => tangentMap (𝓡 3) (𝓡 3) (Subtype.val : U → E3) (Φ i p)
  refine ⟨e', r', Ψ, ⟨fun (i : Fin (P.numComponents + L.numComponents)) => ?_, fun s => ?_⟩,
    fun (i : Fin (P.numComponents + L.numComponents)) t => ?_,
    fun (i : Fin (P.numComponents + L.numComponents)) t => ?_,
    fun (i : Fin (P.numComponents + L.numComponents)) => ?_,
    fun (i : Fin (P.numComponents + L.numComponents)) => ?_⟩
  · induction i using Fin.addCases with
    | left i => simpa [Ψ] using! (P.isFramedLinkBand.smooth i).comp contDiff_snd.contMDiff
    | right i =>
      simpa [Ψ] using! ((contMDiff_subtype_val (U := U) (I := 𝓡 3) (n := ∞)).contMDiff_tangentMap
        (m := ∞) le_rfl).comp (hs i)
  · have hΨ : (fun i t => Ψ i (s, t)) = Fin.append P.band
        fun i t => tangentMap (𝓡 3) (𝓡 3) (Subtype.val : U → E3) (Φ i (s, t)) := by
      funext i t
      induction i using Fin.addCases <;> simp [Ψ]
    refine Eq.mpr (congrArg IsFramedLinkBand hΨ) ?_
    exact P.isFramedLinkBand.append
      ((hb s).map contMDiff_subtype_val Subtype.val_injective
        ((standardOrientation 3).isOrientationPreserving_restrict U).injective_mfderiv)
      fun i j u v huv => hU.notMem_of_mem_left (P.proj_band_mem_image i u)
        (huv ▸ (Φ j (s, v)).proj.2)
  · change Ψ i (0, t) = Fin.append P.band
      (fun j u => tangentMap (𝓡 3) (𝓡 3) (Subtype.val : U → E3) (L.band j u)) i t
    induction i using Fin.addCases <;> simp [Ψ, h0]
  · change Ψ i (1, t) = Fin.append P.band
      (fun j u => tangentMap (𝓡 3) (𝓡 3) (Subtype.val : U → E3) (L'.band j u)) (e' i)
      (if r' i then -t else t)
    induction i using Fin.addCases <;> simp [Ψ, e', r', h1]
  · show Fin.append f (fun _ => k₀) (e' i) = Fin.append f (fun _ => k₀) i
    induction i using Fin.addCases <;> simp [e']
  · change r' i = true → Fin.append f (fun _ => k₀) i = k₀
    induction i using Fin.addCases <;> simp [r']

variable {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [Module R W]
  {G : (L : FramedLink (𝓡 3) E3) → (Fin L.numComponents → κ) → W}
  {g : (D : LinkDiagram) → D.Colouring κ → W} {t A : Rˣ}

omit [AddCommGroup W] in
/-- The colouring of the union read from the colours of its points. -/
lemma eval_besideLink (L : FramedLink (𝓡 3) U) :
    G (besideLink P hU L) (besideColouring k₀ P f hU L) =
      G (besideLink P hU L) fun i => besideColour k₀ P f ((besideLink P hU L).curve i 0) :=
  congrArg (G _) (funext fun i => (besideColour_besideLink L i 0).symm)

variable (f hU) in
/-- The value of the coloured link `P` beside the skeins of an open set off it. -/
def IsDiagrammaticValue.besideFunctional
    (hV : IsDiagrammaticValue k₀ G g t (A : R) (↑A⁻¹ : R)
      (-((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2))) :
    SkeinModule ((standardOrientation 3).restrict U) R A →ₗ[R] W :=
  SkeinModule.lift (fun L => G (besideLink P hU L) (besideColouring k₀ P f hU L))
    (fun _ _ h => hV.step (isColouredStep_besideLink h))
    (fun L LA LB ⟨φ, K, hφ, h, hA, hB⟩ => by
      have hC : Disjoint (Bundle.TotalSpace.proj '' P.support) (range (Subtype.val : U → E3)) :=
        hU.mono_right (range_subset_iff.2 fun x => x.2)
      simp only [eval_besideLink]
      exact hV.eq_of_triple
        (hφ.comp contMDiff_subtype_val Subtype.val_injective
          ((standardOrientation 3).isOrientationPreserving_restrict U))
        (h.map_union hφ.2.1 contMDiff_subtype_val Subtype.val_injective hC (support_besideLink L))
        (hA.map_union hφ.2.1 contMDiff_subtype_val Subtype.val_injective hC
          (support_besideLink LA))
        (hB.map_union hφ.2.1 contMDiff_subtype_val Subtype.val_injective hC
          (support_besideLink LB))
        (fun q => besideColour_of_notMem k₀ P f fun hm => hU.notMem_of_mem_left hm (φ q).2)
        (isColouredBy_besideLink L) (isColouredBy_besideLink LA) (isColouredBy_besideLink LB)
        (keepsColours_besideLink L LA) (keepsColours_besideLink L LB))
    fun L L' ⟨φ, hφ, h⟩ => by
      have hC : Disjoint (Bundle.TotalSpace.proj '' P.support) (range (Subtype.val : U → E3)) :=
        hU.mono_right (range_subset_iff.2 fun x => x.2)
      simp only [eval_besideLink]
      refine hV.eq_of_trivialCircle
        (hφ.comp contMDiff_subtype_val Subtype.val_injective
          ((standardOrientation 3).isOrientationPreserving_restrict U))
        ?_ (fun q => besideColour_of_notMem k₀ P f fun hm => hU.notMem_of_mem_left hm (φ q).2)
        (isColouredBy_besideLink L) (isColouredBy_besideLink L') (keepsColours_besideLink L L')
      exact (support_besideLink L).symm ▸
        h.map_union hφ.2.1 contMDiff_subtype_val Subtype.val_injective hC (support_besideLink L')

variable (f hU) in
/-- On a link in `U` the functional is the value of its union with `P`. -/
lemma IsDiagrammaticValue.besideFunctional_mk
    (hV : IsDiagrammaticValue k₀ G g t (A : R) (↑A⁻¹ : R)
      (-((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)))
    (L : FramedLink (𝓡 3) U) :
    hV.besideFunctional f hU (SkeinModule.mk ((standardOrientation 3).restrict U) R A L) =
      G (besideLink P hU L) (besideColouring k₀ P f hU L) :=
  SkeinModule.lift_mk ..

end Canon.Skein.SpaceBracket
