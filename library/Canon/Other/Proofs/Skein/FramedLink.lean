import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Data.Real.Basic

/-!
# Framed links in a manifold

A framed link is given by finitely many closed curves, each carrying a vector field along it that
is nowhere tangent to it. A component is stored as one map from the line to the tangent bundle:
the base point runs along the curve and the vector is the framing.
-/

noncomputable section

open scoped Manifold ContDiff Topology

namespace Canon

universe u v w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type v} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type w} [TopologicalSpace M] [ChartedSpace H M]

/-- The velocity of a curve in a manifold. -/
def curveVelocity (I : ModelWithCorners ℝ E H) (γ : ℝ → M) (t : ℝ) : TangentSpace I (γ t) :=
  mfderiv 𝓘(ℝ) I γ t (1 : ℝ)

variable [IsManifold I ∞ M]

/-- The conditions on the components of a framed link: each is a smooth map of period one into
the tangent bundle; the underlying curves are jointly injective modulo the period; and at each
point the velocity and the framing vector are linearly independent.
-/
structure IsFramedLinkBand {n : ℕ} (band : Fin n → ℝ → TangentBundle I M) : Prop where
  smooth : ∀ i, ContMDiff 𝓘(ℝ) I.tangent ∞ (band i)
  periodic : ∀ i, Function.Periodic (band i) 1
  injective : ∀ i j s t, (band i s).proj = (band j t).proj → i = j ∧ ∃ k : ℤ, t = s + k
  independent : ∀ i t,
    LinearIndependent ℝ ![curveVelocity I (fun u => (band i u).proj) t, (band i t).2]

lemma IsFramedLinkBand.append {m n : ℕ} {b₁ : Fin m → ℝ → TangentBundle I M}
    {b₂ : Fin n → ℝ → TangentBundle I M} (h₁ : IsFramedLinkBand b₁) (h₂ : IsFramedLinkBand b₂)
    (h : ∀ i j s t, (b₁ i s).proj ≠ (b₂ j t).proj) : IsFramedLinkBand (Fin.append b₁ b₂) := by
  refine ⟨fun i => ?_, fun i => ?_, fun i j s t hst => ?_, fun i t => ?_⟩
  · induction i using Fin.addCases with
    | left i => simpa using h₁.smooth i
    | right i => simpa using h₂.smooth i
  · induction i using Fin.addCases with
    | left i => simpa using h₁.periodic i
    | right i => simpa using h₂.periodic i
  · induction i using Fin.addCases with
    | left i => induction j using Fin.addCases with
      | left j =>
        simp only [Fin.append_left] at hst
        exact ⟨congrArg _ (h₁.injective i j s t hst).1, (h₁.injective i j s t hst).2⟩
      | right j =>
        simp only [Fin.append_left, Fin.append_right] at hst
        exact absurd hst (h i j s t)
    | right i => induction j using Fin.addCases with
      | left j =>
        simp only [Fin.append_left, Fin.append_right] at hst
        exact absurd hst.symm (h j i t s)
      | right j =>
        simp only [Fin.append_right] at hst
        exact ⟨congrArg _ (h₂.injective i j s t hst).1, (h₂.injective i j s t hst).2⟩
  · induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      exact h₁.independent i t
    | right i =>
      rw [Fin.append_right]
      exact h₂.independent i t

variable (I M) in
/-- A framed link in a manifold: finitely many, possibly no, disjoint smoothly embedded circles,
each with a smooth vector field along it that is nowhere tangent to it.

-/
structure FramedLink where
  /-- The number of components. -/
  numComponents : ℕ
  /-- Each component, as its point together with the framing vector there. -/
  band : Fin numComponents → ℝ → TangentBundle I M
  isFramedLinkBand : IsFramedLinkBand band

namespace FramedLink

/-- The underlying curve of a component.
-/
def curve (L : FramedLink I M) (i : Fin L.numComponents) (t : ℝ) : M := (L.band i t).proj

/-- The set of framed points of a link. -/
def support (L : FramedLink I M) : Set (TangentBundle I M) := ⋃ i, Set.range (L.band i)

/-- The subset of the manifold covered by a link. -/
def image (L : FramedLink I M) : Set M := Bundle.TotalSpace.proj '' L.support

/-- A family without members satisfies the conditions on framed links. -/
lemma isFramedLinkBand_elim0 :
    IsFramedLinkBand (I := I) (M := M) fun i : Fin 0 => i.elim0 :=
  ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

variable (I M) in
/-- The empty link. -/
protected def emptyLink : FramedLink I M where
  numComponents := 0
  band i := i.elim0
  isFramedLinkBand := isFramedLinkBand_elim0

/-- A link without components is the empty link. -/
lemma eq_emptyLink {L : FramedLink I M}
    (h : L.numComponents = 0) : L = FramedLink.emptyLink I M := by
  obtain ⟨n, band, hband⟩ := L
  obtain rfl : n = 0 := h
  obtain rfl : band = fun i => i.elim0 := funext fun i => i.elim0
  rfl

/-- One step of isotopy: a smooth one-parameter family of framed links begins at the first link
and ends at the second, up to a renumbering of the components and a reversal of some of them. -/
def IsotopyStep (L L' : FramedLink I M) : Prop :=
  ∃ (e : Fin L.numComponents ≃ Fin L'.numComponents) (r : Fin L.numComponents → Bool)
    (Φ : Fin L.numComponents → ℝ × ℝ → TangentBundle I M),
    (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (Φ i)) ∧
    (∀ s, IsFramedLinkBand fun i t => Φ i (s, t)) ∧
    (∀ i t, Φ i (0, t) = L.band i t) ∧
    ∀ i t, Φ i (1, t) = L'.band (e i) (if r i then -t else t)

/-- Isotopy of unoriented framed links: the equivalence relation generated by smooth families of
framed links, renumbering of components and change of their direction.

-/
def IsIsotopic (L L' : FramedLink I M) : Prop := Relation.EqvGen IsotopyStep L L'

variable (I M) in
/-- Isotopy as a setoid on framed links. -/
def isotopySetoid : Setoid (FramedLink I M) := Relation.EqvGen.setoid IsotopyStep

end FramedLink

variable (I M) in
/-- An isotopy class of unoriented framed links: a class for `FramedLink.IsIsotopic`.

-/
abbrev LinkClass : Type (max u w) := Quotient (FramedLink.isotopySetoid I M)

/-- The isotopy class of a framed link. -/
def LinkClass.mk (L : FramedLink I M) : LinkClass I M := Quotient.mk _ L

namespace FramedLink

/-- A framed link `L` is the disjoint union of `L₁` and `L₂`: its framed points are theirs, and
the two links do not meet.

-/
def IsDisjointUnion (L₁ L₂ L : FramedLink I M) : Prop :=
  Disjoint L₁.image L₂.image ∧ L.support = L₁.support ∪ L₂.support

lemma mem_image {L : FramedLink I M} {x : M} :
    x ∈ L.image ↔ ∃ i t, (L.band i t).proj = x := by
  simp [image, support]

lemma proj_band_mem_image (L : FramedLink I M) (i : Fin L.numComponents) (t : ℝ) :
    (L.band i t).proj ∈ L.image :=
  mem_image.2 ⟨i, t, rfl⟩

lemma isFramedLinkBand_append (L₁ L₂ : FramedLink I M) (h : Disjoint L₁.image L₂.image) :
    IsFramedLinkBand (Fin.append L₁.band L₂.band) :=
  L₁.isFramedLinkBand.append L₂.isFramedLinkBand fun i j s t e =>
    h.notMem_of_mem_left (L₁.proj_band_mem_image i s) (e ▸ L₂.proj_band_mem_image j t)

/-- The union of two disjoint framed links, the components of the first numbered first.
-/
def union (L₁ L₂ : FramedLink I M) (h : Disjoint L₁.image L₂.image) : FramedLink I M where
  numComponents := L₁.numComponents + L₂.numComponents
  band := Fin.append L₁.band L₂.band
  isFramedLinkBand := isFramedLinkBand_append L₁ L₂ h

lemma isDisjointUnion_union (L₁ L₂ : FramedLink I M) (h : Disjoint L₁.image L₂.image) :
    L₁.IsDisjointUnion L₂ (L₁.union L₂ h) := by
  refine ⟨h, Set.ext fun p => ?_⟩
  simp only [support, union, Set.mem_iUnion, Set.mem_range, Set.mem_union]
  constructor
  · rintro ⟨i, t, rfl⟩
    induction i using Fin.addCases with
    | left i => exact .inl ⟨i, t, by simp⟩
    | right i => exact .inr ⟨i, t, by simp⟩
  · rintro (⟨i, t, rfl⟩ | ⟨i, t, rfl⟩)
    · exact ⟨Fin.castAdd _ i, t, by simp⟩
    · exact ⟨Fin.natAdd _ i, t, by simp⟩

lemma support_union (L₁ L₂ : FramedLink I M) (h : Disjoint L₁.image L₂.image) :
    (L₁.union L₂ h).support = L₁.support ∪ L₂.support :=
  (isDisjointUnion_union L₁ L₂ h).2

lemma image_union (L₁ L₂ : FramedLink I M) (h : Disjoint L₁.image L₂.image) :
    (L₁.union L₂ h).image = L₁.image ∪ L₂.image := by
  rw [image, support_union, Set.image_union]; rfl

/-- Links with the same bands, up to numbering and direction, are isotopic in one step. -/
lemma IsotopyStep.of_band_eq {L L' : FramedLink I M}
    (e : Fin L.numComponents ≃ Fin L'.numComponents) (r : Fin L.numComponents → Bool)
    (h : ∀ i t, L'.band (e i) (if r i then -t else t) = L.band i t) : IsotopyStep L L' :=
  ⟨e, r, fun i p => L.band i p.2,
    fun i => (L.isFramedLinkBand.smooth i).comp contDiff_snd.contMDiff,
    fun _ => L.isFramedLinkBand, fun _ _ => rfl, fun i t => (h i t).symm⟩

lemma union_comm_isotopyStep (L₁ L₂ : FramedLink I M) (h : Disjoint L₁.image L₂.image) :
    IsotopyStep (L₁.union L₂ h) (L₂.union L₁ h.symm) := by
  refine .of_band_eq finAddFlip (fun _ => false) fun i t => ?_
  change Fin.append L₂.band L₁.band (finAddFlip i) t = Fin.append L₁.band L₂.band i t
  induction i using Fin.addCases <;> simp

end FramedLink

section Map

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N]

lemma IsFramedLinkBand.contMDiff_proj {n : ℕ} {band : Fin n → ℝ → TangentBundle I M}
    (h : IsFramedLinkBand band) (i : Fin n) :
    ContMDiff 𝓘(ℝ) I ∞ (fun t => (band i t).proj) :=
  (Bundle.contMDiff_proj (IB := I) (TangentSpace I : M → Type _)).comp (h.smooth i)

lemma IsFramedLinkBand.map {n : ℕ} {band : Fin n → ℝ → TangentBundle I M}
    (h : IsFramedLinkBand band) {f : M → N} (hf : ContMDiff I J ∞ f)
    (hinj : Function.Injective f) (himm : ∀ x, Function.Injective (mfderiv I J f x)) :
    IsFramedLinkBand fun i t => tangentMap I J f (band i t) := by
  refine ⟨fun i => (hf.contMDiff_tangentMap (by simp)).comp (h.smooth i),
    fun i t => congrArg (tangentMap I J f) (h.periodic i t),
    fun i j s t hst => h.injective i j s t (hinj hst), fun i t => ?_⟩
  set γ : ℝ → M := fun u => (band i u).proj with hγ
  have hd : MDifferentiableAt 𝓘(ℝ) I γ t :=
    (h.contMDiff_proj i).mdifferentiableAt (by simp)
  have hv : curveVelocity J (f ∘ γ) t = mfderiv I J f (γ t) (curveVelocity I γ t) := by
    rw [curveVelocity, mfderiv_comp t (hf.mdifferentiableAt (by simp)) hd]
    rfl
  have hli := (h.independent i t).map' (mfderiv I J f (γ t)).toLinearMap
    (LinearMap.ker_eq_bot.2 (himm _))
  show LinearIndependent ℝ (M := TangentSpace J (f (γ t)))
    ![curveVelocity J (f ∘ γ) t, mfderiv I J f (γ t) (band i t).2]
  rw [hv]
  have e : (![mfderiv I J f (γ t) (curveVelocity I γ t), mfderiv I J f (γ t) (band i t).2] :
      Fin 2 → TangentSpace J (f (γ t))) =
      (mfderiv I J f (γ t)).toLinearMap ∘ ![curveVelocity I γ t, (band i t).2] := by
    funext j; fin_cases j <;> rfl
  rw [e]
  exact hli

lemma FramedLink.isFramedLinkBand_tangentMap (L : FramedLink I M) {f : M → N}
    (hf : ContMDiff I J ∞ f) (hinj : Function.Injective f)
    (himm : ∀ x, Function.Injective (mfderiv I J f x)) :
    IsFramedLinkBand fun i t => tangentMap I J f (L.band i t) :=
  L.isFramedLinkBand.map hf hinj himm

/-- The image of a framed link under a smooth injective immersion, framed by the derivative.
-/
def FramedLink.map (L : FramedLink I M) {f : M → N} (hf : ContMDiff I J ∞ f)
    (hinj : Function.Injective f) (himm : ∀ x, Function.Injective (mfderiv I J f x)) :
    FramedLink J N where
  numComponents := L.numComponents
  band i t := tangentMap I J f (L.band i t)
  isFramedLinkBand := L.isFramedLinkBand_tangentMap hf hinj himm

lemma FramedLink.IsIsotopic.map {L L' : FramedLink I M} (h : L.IsIsotopic L') {f : M → N}
    (hf : ContMDiff I J ∞ f) (hinj : Function.Injective f)
    (himm : ∀ x, Function.Injective (mfderiv I J f x)) :
    (L.map hf hinj himm).IsIsotopic (L'.map hf hinj himm) := by
  induction h with
  | rel x y hxy =>
    obtain ⟨e, r, Φ, hs, hb, h0, h1⟩ := hxy
    exact .rel _ _ ⟨e, r, fun i p => tangentMap I J f (Φ i p),
      fun i => (hf.contMDiff_tangentMap (by simp)).comp (hs i),
      fun s => (hb s).map hf hinj himm,
      fun i t => congrArg (tangentMap I J f) (h0 i t),
      fun i t => congrArg (tangentMap I J f) (h1 i t)⟩
  | refl x => exact .refl _
  | symm x y _ ih => exact .symm _ _ ih
  | trans x y z _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

lemma FramedLink.support_map (L : FramedLink I M) {f : M → N} (hf : ContMDiff I J ∞ f)
    (hinj : Function.Injective f) (himm : ∀ x, Function.Injective (mfderiv I J f x)) :
    (L.map hf hinj himm).support = tangentMap I J f '' L.support := by
  simp only [FramedLink.support, Set.image_iUnion, ← Set.range_comp]
  rfl

lemma FramedLink.image_map (L : FramedLink I M) {f : M → N} (hf : ContMDiff I J ∞ f)
    (hinj : Function.Injective f) (himm : ∀ x, Function.Injective (mfderiv I J f x)) :
    (L.map hf hinj himm).image = f '' L.image := by
  rw [FramedLink.image, support_map, Set.image_image, FramedLink.image, Set.image_image]
  rfl

lemma FramedLink.disjoint_image_map (L : FramedLink I M) {f : M → N} (hf : ContMDiff I J ∞ f)
    (hinj : Function.Injective f) (himm : ∀ x, Function.Injective (mfderiv I J f x))
    {K : FramedLink J N} (hK : Disjoint K.image (Set.range f)) :
    Disjoint (L.map hf hinj himm).image K.image := by
  rw [image_map]; exact (hK.mono_right (Set.image_subset_range f _)).symm

/-- An isotopy inside the range of an embedding may be carried out beside a link outside it. -/
lemma FramedLink.IsotopyStep.map_union {L L' : FramedLink I M} (h : IsotopyStep L L') {f : M → N}
    (hf : ContMDiff I J ∞ f) (hinj : Function.Injective f)
    (himm : ∀ x, Function.Injective (mfderiv I J f x)) (K : FramedLink J N)
    (hK : Disjoint K.image (Set.range f)) :
    IsotopyStep ((L.map hf hinj himm).union K (L.disjoint_image_map hf hinj himm hK))
      ((L'.map hf hinj himm).union K (L'.disjoint_image_map hf hinj himm hK)) := by
  obtain ⟨e, r, Φ, hs, hb, h0, h1⟩ := h
  let e' : Fin (L.numComponents + K.numComponents) ≃ Fin (L'.numComponents + K.numComponents) :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr e (Equiv.refl _)).trans finSumFinEquiv)
  let r' : Fin (L.numComponents + K.numComponents) → Bool := Fin.append r fun _ => false
  let Ψ : Fin (L.numComponents + K.numComponents) → ℝ × ℝ → TangentBundle J N :=
    Fin.append (fun i p => tangentMap I J f (Φ i p)) fun i p => K.band i p.2
  have hsmooth : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) J.tangent ∞ (Ψ i) := by
    intro i
    induction i using Fin.addCases with
    | left i => simpa [Ψ] using! (hf.contMDiff_tangentMap (by simp)).comp (hs i)
    | right i => simpa [Ψ] using! (K.isFramedLinkBand.smooth i).comp contDiff_snd.contMDiff
  have hΨ : ∀ s, (fun i t => Ψ i (s, t)) =
      Fin.append (fun i t => tangentMap I J f (Φ i (s, t))) K.band := fun s => by
    funext i t
    induction i using Fin.addCases <;> simp [Ψ]
  have hstart : ∀ i t,
      Ψ i (0, t) = Fin.append (fun i t => tangentMap I J f (L.band i t)) K.band i t := by
    intro i t
    induction i using Fin.addCases <;> simp [Ψ, h0]
  have hend : ∀ i t, Ψ i (1, t) =
      Fin.append (fun i t => tangentMap I J f (L'.band i t)) K.band (e' i)
        (if r' i then -t else t) := by
    intro i t
    induction i using Fin.addCases <;> simp [Ψ, e', r', h1]
  exact ⟨e', r', Ψ, hsmooth, fun s => hΨ s ▸ ((hb s).map hf hinj himm).append K.isFramedLinkBand
    fun i j u v huv => hK.notMem_of_mem_left (K.proj_band_mem_image j v) ⟨(Φ i (s, u)).proj, huv⟩,
    hstart, hend⟩

/-- The map of isotopy classes induced by a smooth injective immersion. -/
def LinkClass.map {f : M → N} (hf : ContMDiff I J ∞ f) (hinj : Function.Injective f)
    (himm : ∀ x, Function.Injective (mfderiv I J f x)) : LinkClass I M → LinkClass J N :=
  Quotient.map (fun L => L.map hf hinj himm) fun _ _ h => FramedLink.IsIsotopic.map h hf hinj himm

end Map

end Canon
