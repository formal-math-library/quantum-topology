import Canon.Other.Proofs.Lemmas.Skein.IsotopyFamily
import Canon.Other.Proofs.Lemmas.Skein.LinkComponents

/-!
# Isotopies of unions of framed links

Two links moved by families of embeddings that keep them apart give isotopic unions, and taking
unions is associative and commutes with maps up to isotopy.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.FramedLink

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E₂ H₂ M₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

/-- A framed link covers a compact set. -/
lemma isCompact_image (L : FramedLink I M) : IsCompact L.image := by
  rw [image_eq_iUnion]
  exact isCompact_iUnion fun i => L.isCompact_range_curve i

/-- Two links moved by families of injective immersions that keep them apart have isotopic
unions. -/
theorem isIsotopic_union_families (L : FramedLink I M) (K : FramedLink I₂ M₂)
    {g : ℝ → M → N} {g' : ℝ → M₂ → N}
    (hg : ContMDiff (𝓘(ℝ).prod I) J ∞ fun p : ℝ × M => g p.1 p.2)
    (hg' : ContMDiff (𝓘(ℝ).prod I₂) J ∞ fun p : ℝ × M₂ => g' p.1 p.2)
    (hinj : ∀ s, Function.Injective (g s)) (hinj' : ∀ s, Function.Injective (g' s))
    (himm : ∀ s x, Function.Injective (mfderiv I J (g s) x))
    (himm' : ∀ s x, Function.Injective (mfderiv I₂ J (g' s) x))
    (hd : ∀ s, Disjoint (g s '' L.image) (g' s '' K.image))
    {f₀ f₁ : M → N} {f₀' f₁' : M₂ → N} (h0 : g 0 = f₀) (h1 : g 1 = f₁) (h0' : g' 0 = f₀')
    (h1' : g' 1 = f₁')
    {hf₀ : ContMDiff I J ∞ f₀} {hi₀ : Function.Injective f₀}
    {hd₀ : ∀ x, Function.Injective (mfderiv I J f₀ x)}
    {hf₁ : ContMDiff I J ∞ f₁} {hi₁ : Function.Injective f₁}
    {hd₁ : ∀ x, Function.Injective (mfderiv I J f₁ x)}
    {hf₀' : ContMDiff I₂ J ∞ f₀'} {hi₀' : Function.Injective f₀'}
    {hd₀' : ∀ x, Function.Injective (mfderiv I₂ J f₀' x)}
    {hf₁' : ContMDiff I₂ J ∞ f₁'} {hi₁' : Function.Injective f₁'}
    {hd₁' : ∀ x, Function.Injective (mfderiv I₂ J f₁' x)}
    (e₀ : Disjoint (L.map hf₀ hi₀ hd₀).image (K.map hf₀' hi₀' hd₀').image)
    (e₁ : Disjoint (L.map hf₁ hi₁ hd₁).image (K.map hf₁' hi₁' hd₁').image) :
    ((L.map hf₀ hi₀ hd₀).union (K.map hf₀' hi₀' hd₀') e₀).IsIsotopic
      ((L.map hf₁ hi₁ hd₁).union (K.map hf₁' hi₁' hd₁') e₁) := by
  subst h0 h1 h0' h1'
  have hA := isSmoothFamily_map L hg hinj himm
  have hB := isSmoothFamily_map K hg' hinj' himm'
  have himage : ∀ s, (hA.member s).image ⊆ g s '' L.image ∧
      (hB.member s).image ⊆ g' s '' K.image := fun s => ⟨fun x hx => by
      obtain ⟨i, t, rfl⟩ := mem_image.1 hx
      exact ⟨_, L.proj_band_mem_image i t, rfl⟩, fun x hx => by
      obtain ⟨i, t, rfl⟩ := mem_image.1 hx
      exact ⟨_, K.proj_band_mem_image i t, rfl⟩⟩
  have hAB := hA.append hB fun s => (hd s).mono (himage s).1 (himage s).2
  refine Relation.EqvGen.trans _ (hAB.member 0) _ (isIsotopic_of_band_eq (Equiv.refl _) fun i => ?_)
    (Relation.EqvGen.trans _ (hAB.member 1) _ hAB.isIsotopic
      (isIsotopic_of_band_eq (Equiv.refl _) fun i => ?_))
  · funext t
    show Fin.append (fun i (p : ℝ × ℝ) => tangentMap I J (g p.1) (L.band i p.2))
        (fun i (p : ℝ × ℝ) => tangentMap I₂ J (g' p.1) (K.band i p.2)) i (0, t) =
      Fin.append (fun i t => tangentMap I J (g 0) (L.band i t))
        (fun i t => tangentMap I₂ J (g' 0) (K.band i t)) i t
    revert i
    refine Fin.addCases (m := L.numComponents) (n := K.numComponents) (fun i => ?_) fun i => ?_
    · simp only [Fin.append_left]
    · simp only [Fin.append_right]
  · funext t
    show Fin.append (fun i t => tangentMap I J (g 1) (L.band i t))
        (fun i t => tangentMap I₂ J (g' 1) (K.band i t)) i t =
      Fin.append (fun i (p : ℝ × ℝ) => tangentMap I J (g p.1) (L.band i p.2))
        (fun i (p : ℝ × ℝ) => tangentMap I₂ J (g' p.1) (K.band i p.2)) i (1, t)
    revert i
    refine Fin.addCases (m := L.numComponents) (n := K.numComponents) (fun i => ?_) fun i => ?_
    · simp only [Fin.append_left]
    · simp only [Fin.append_right]

/-- Unions are associative up to isotopy. -/
theorem union_assoc (A B C : FramedLink I M) (h : Disjoint A.image B.image)
    (h' : Disjoint (A.union B h).image C.image) (h₂ : Disjoint B.image C.image)
    (h₂' : Disjoint A.image (B.union C h₂).image) :
    ((A.union B h).union C h').IsIsotopic (A.union (B.union C h₂) h₂') := by
  refine isIsotopic_of_band_eq (finCongr (Nat.add_assoc _ _ _)) ?_
  show ∀ i : Fin (A.numComponents + B.numComponents + C.numComponents),
    Fin.append A.band (Fin.append B.band C.band) (Fin.cast (Nat.add_assoc _ _ _) i) =
      Fin.append (Fin.append A.band B.band) C.band i
  intro i
  induction i using Fin.addCases with
  | left j =>
    induction j using Fin.addCases with
    | left k =>
      rw [show Fin.cast (Nat.add_assoc _ _ _) (Fin.castAdd C.numComponents
        (Fin.castAdd B.numComponents k)) = Fin.castAdd _ k from Fin.ext rfl]
      simp
    | right k =>
      rw [show Fin.cast (Nat.add_assoc _ _ _) (Fin.castAdd C.numComponents
        (Fin.natAdd A.numComponents k)) = Fin.natAdd _ (Fin.castAdd _ k) from Fin.ext rfl]
      simp
  | right k =>
    rw [show Fin.cast (Nat.add_assoc _ _ _) (Fin.natAdd (A.numComponents + B.numComponents) k) =
      Fin.natAdd _ (Fin.natAdd _ k) from Fin.ext (Nat.add_assoc _ _ _)]
    simp

/-- The empty link is a left unit for unions up to isotopy. -/
theorem empty_union (L K : FramedLink I M) (hL : L.numComponents = 0)
    (h : Disjoint L.image K.image) : (L.union K h).IsIsotopic K := by
  refine isIsotopic_of_band_eq (finCongr ((congrArg (· + K.numComponents) hL).trans
    (Nat.zero_add _))) ?_
  refine Fin.addCases (fun i => (hL ▸ i).elim0) fun i => ?_
  show K.band _ = Fin.append L.band K.band _
  rw [Fin.append_right]
  exact congrArg K.band (Fin.ext (show L.numComponents + (i : ℕ) = i by rw [hL, Nat.zero_add]))

/-- An isotopy may be carried out by an embedding beside a link outside its range. -/
lemma IsIsotopic.map_union {L L' : FramedLink I M} (h : L.IsIsotopic L') {f : M → N}
    (hf : ContMDiff I J ∞ f) (hinj : Function.Injective f)
        (himm : ∀ x, Function.Injective (mfderiv I J f x))
    (K : FramedLink J N) (hK : Disjoint K.image (Set.range f)) :
    ((L.map hf hinj himm).union K (L.disjoint_image_map hf hinj himm hK)).IsIsotopic
      ((L'.map hf hinj himm).union K (L'.disjoint_image_map hf hinj himm hK)) := by
  induction h with
  | rel x y hxy => exact .rel _ _ (hxy.map_union hf hinj himm K hK)
  | refl x => exact .refl _
  | symm x y _ ih => exact .symm _ _ ih
  | trans x y z _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

end Canon.FramedLink
