import Canon.Other.Proofs.Lemmas.Skein.IsotopyFamily

/-!
# Isotopies of unions of three framed links

Three links moved by families of injective immersions that keep every two apart have isotopic
unions.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.FramedLink

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {E₁ H₁ M₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
  {E₂ H₂ M₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]
  {E₃ H₃ M₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [TopologicalSpace H₃]
  {I₃ : ModelWithCorners ℝ E₃ H₃} [TopologicalSpace M₃] [ChartedSpace H₃ M₃] [IsManifold I₃ ∞ M₃]

lemma IsSmoothFamily.image_member_subset {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] (L : FramedLink I M) {g : ℝ → M → N}
    (h : IsSmoothFamily fun i (p : ℝ × ℝ) => tangentMap I J (g p.1) (L.band i p.2)) (s : ℝ) :
    (h.member s).image ⊆ Set.range (g s) := fun x hx => by
  obtain ⟨i, t, rfl⟩ := mem_image.1 hx
  exact Set.mem_range_self _

/-- Three links moved by families of injective immersions with disjoint ranges have isotopic
unions. -/
theorem isIsotopic_union_union_families (A : FramedLink I₁ M₁) (B : FramedLink I₂ M₂)
    (C : FramedLink I₃ M₃) {f : ℝ → M₁ → N} {g : ℝ → M₂ → N} {k : ℝ → M₃ → N}
    (hf : ContMDiff (𝓘(ℝ).prod I₁) J ∞ fun p : ℝ × M₁ => f p.1 p.2)
    (hg : ContMDiff (𝓘(ℝ).prod I₂) J ∞ fun p : ℝ × M₂ => g p.1 p.2)
    (hk : ContMDiff (𝓘(ℝ).prod I₃) J ∞ fun p : ℝ × M₃ => k p.1 p.2)
    (if' : ∀ s, Function.Injective (f s)) (ig : ∀ s, Function.Injective (g s))
    (ik : ∀ s, Function.Injective (k s))
    (df : ∀ s x, Function.Injective (mfderiv I₁ J (f s) x))
    (dg : ∀ s x, Function.Injective (mfderiv I₂ J (g s) x))
    (dk : ∀ s x, Function.Injective (mfderiv I₃ J (k s) x))
    (hfg : ∀ s, Disjoint (Set.range (f s)) (Set.range (g s)))
    (hfk : ∀ s, Disjoint (Set.range (f s)) (Set.range (k s)))
    (hgk : ∀ s, Disjoint (Set.range (g s)) (Set.range (k s)))
    {L L' : FramedLink J N}
    (e : Fin (A.numComponents + B.numComponents + C.numComponents) ≃ Fin L.numComponents)
    (he : ∀ i, L.band (e i) = Fin.append (Fin.append
      (fun i t => tangentMap I₁ J (f 0) (A.band i t))
      fun i t => tangentMap I₂ J (g 0) (B.band i t))
      (fun i t => tangentMap I₃ J (k 0) (C.band i t)) i)
    (e' : Fin (A.numComponents + B.numComponents + C.numComponents) ≃ Fin L'.numComponents)
    (he' : ∀ i, L'.band (e' i) = Fin.append (Fin.append
      (fun i t => tangentMap I₁ J (f 1) (A.band i t))
      fun i t => tangentMap I₂ J (g 1) (B.band i t))
      (fun i t => tangentMap I₃ J (k 1) (C.band i t)) i) :
    L.IsIsotopic L' := by
  have ha := isSmoothFamily_map A hf if' df
  have hb := isSmoothFamily_map B hg ig dg
  have hc := isSmoothFamily_map C hk ik dk
  have hab := ha.append hb fun s => (hfg s).mono (IsSmoothFamily.image_member_subset A ha s)
    (IsSmoothFamily.image_member_subset B hb s)
  have habc := hab.append hc fun s => by
    refine Disjoint.mono_right (IsSmoothFamily.image_member_subset C hc s) ?_
    refine Disjoint.mono_left ?_ (Disjoint.union_left (hfk s) (hgk s))
    intro x hx
    obtain ⟨i, t, rfl⟩ := mem_image.1 hx
    induction i using Fin.addCases with
    | left i => exact .inl (by simp [IsSmoothFamily.member, tangentMap])
    | right i => exact .inr (by simp [IsSmoothFamily.member, tangentMap])
  have key : ∀ (s : ℝ) i, (habc.member s).band i = Fin.append (Fin.append
      (fun i t => tangentMap I₁ J (f s) (A.band i t))
      fun i t => tangentMap I₂ J (g s) (B.band i t))
      (fun i t => tangentMap I₃ J (k s) (C.band i t)) i := by
    intro s i
    funext t
    show Fin.append (Fin.append (fun i (p : ℝ × ℝ) => tangentMap I₁ J (f p.1) (A.band i p.2))
      (fun i (p : ℝ × ℝ) => tangentMap I₂ J (g p.1) (B.band i p.2)))
      (fun i (p : ℝ × ℝ) => tangentMap I₃ J (k p.1) (C.band i p.2)) i (s, t) = _
    induction i using Fin.addCases with
    | left i => induction i using Fin.addCases <;> simp
    | right i => simp
  exact .trans _ (habc.member 0) _
    (.symm _ _ (isIsotopic_of_band_eq e fun i => (he i).trans (key 0 i).symm))
    (.trans _ (habc.member 1) _ habc.isIsotopic
      (isIsotopic_of_band_eq e' fun i => (he' i).trans (key 1 i).symm))

end Canon.FramedLink
