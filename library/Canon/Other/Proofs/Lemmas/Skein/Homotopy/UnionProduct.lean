import Canon.Other.Proofs.Lemmas.Skein.Homotopy.AvoidingBox
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.UnionInvariance
import Canon.Other.Proofs.Skein.MinusOne

/-!
# The union product at a parameter equal to its inverse

When the parameter is equal to its inverse, disjoint union makes the skein module of an oriented
three-manifold a commutative algebra: the class of a union only depends on the classes of the two
links, since one of them may be moved away from the other and away from the box of any relation.
-/

noncomputable section

open Set Module
open scoped Manifold ContDiff

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {o : ManifoldOrientation I M}

omit [FiniteDimensional ℝ E] in
lemma agreesWith_union {L L' : FramedLink I M} {K : Set (TangentBundle I M)}
    {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hK : Disjoint (Bundle.TotalSpace.proj '' K) (φ '' modelBox))
    (hL : Disjoint L'.image (φ '' modelBox)) (h : Disjoint L'.image L.image) {S}
    (hs : L.support = K ∪ localPiece φ S) : AgreesWith φ (L'.support ∪ K) S (L'.union L h) :=
  ⟨by rw [image_union]; exact hL.union_left hK, by rw [FramedLink.support_union, hs, union_assoc]⟩

/-- Adding a link away from the box to a Kauffman triple gives a Kauffman triple. -/
lemma isKauffmanTriple_union {L LA LB L' : FramedLink I M} {φ : EuclideanSpace ℝ (Fin 3) → M}
    {K : Set (TangentBundle I M)} (hφ : IsPositiveEmbedding o φ)
    (h : AgreesWith φ K crossingModel L) (hA : AgreesWith φ K smoothingModelA LA)
    (hB : AgreesWith φ K smoothingModelB LB) (hbox : Disjoint L'.image (φ '' modelBox))
    (d : Disjoint L'.image L.image) (dA : Disjoint L'.image LA.image)
    (dB : Disjoint L'.image LB.image) :
    IsKauffmanTriple o (L'.union L d) (L'.union LA dA) (L'.union LB dB) :=
  ⟨φ, L'.support ∪ K, hφ, agreesWith_union h.1 hbox d h.2, agreesWith_union hA.1 hbox dA hA.2,
    agreesWith_union hB.1 hbox dB hB.2⟩

variable {R : Type*} [CommRing R] {A : Rˣ}

lemma mk_union_comm (L L' : FramedLink I M) (h : Disjoint L.image L'.image) :
    SkeinModule.mk o R A (L.union L' h) = SkeinModule.mk o R A (L'.union L h.symm) :=
  SkeinModule.mk_eq_mk_of_isIsotopic (.rel _ _ (FramedLink.union_comm_isotopyStep _ _ _))

variable [T2Space M]

variable (o) in
/-- The class of the union of a link with one moved away from it depends on the isotopy classes. -/
lemma exists_unionClass (hE : finrank ℝ E = 3) (hA : (A : R) = ↑A⁻¹) :
    ∃ f : FramedLink I M → FramedLink I M → SkeinModule o R A,
      (∀ (L₁ L₂ L₂' : FramedLink I M) (_ : L₂.IsIsotopic L₂') (h : Disjoint L₁.image L₂'.image),
        f L₁ L₂ = SkeinModule.mk o R A (L₁.union L₂' h)) ∧
      (∀ L₁ L₁' L₂ : FramedLink I M, L₁.IsIsotopic L₁' → f L₁ L₂ = f L₁' L₂) ∧ ∀ L₁ L₂, f L₁ L₂ =
        f L₂ L₁ := by
  choose g hg _ hd using fun L₁ L₂ : FramedLink I M => exists_isIsotopic_avoiding hE L₂
    (fun _ : Unit => L₁) isOpen_univ (subset_univ _)
  refine ⟨fun L₁ L₂ => SkeinModule.mk o R A (L₁.union (g L₁ L₂) (hd L₁ L₂ ()).symm), ?_⟩
  have hspec : ∀ (L₁ L₂ L₂' : FramedLink I M) (_ : L₂.IsIsotopic L₂')
      (h : Disjoint L₁.image L₂'.image),
      SkeinModule.mk o R A (L₁.union (g L₁ L₂) (hd L₁ L₂ ()).symm) =
        SkeinModule.mk o R A (L₁.union L₂' h) := fun L₁ L₂ L₂' hi h => by
    rw [mk_union_comm, mk_union_comm L₁ L₂' h]
    exact mk_union_eq_of_isIsotopic hA hE (.trans _ _ _ (.symm _ _ (hg L₁ L₂)) hi) L₁ _ _
  have hleft : ∀ L₁ L₁' L₂ : FramedLink I M, L₁.IsIsotopic L₁' →
      SkeinModule.mk o R A (L₁.union (g L₁ L₂) (hd L₁ L₂ ()).symm) =
        SkeinModule.mk o R A (L₁'.union (g L₁' L₂) (hd L₁' L₂ ()).symm) := fun L₁ L₁' L₂ hi => by
    obtain ⟨L₂', h₂, -, hd₂⟩ := exists_isIsotopic_avoiding hE L₂
      (fun b : Bool => bif b then L₁ else L₁') isOpen_univ (subset_univ _)
    rw [hspec L₁ L₂ L₂' h₂ (hd₂ true).symm, hspec L₁' L₂ L₂' h₂ (hd₂ false).symm]
    exact mk_union_eq_of_isIsotopic hA hE hi L₂' _ _
  refine ⟨hspec, hleft, fun L₁ L₂ => ?_⟩
  show SkeinModule.mk o R A _ = SkeinModule.mk o R A _
  obtain ⟨L₁', h₁, -, hd₁⟩ := exists_isIsotopic_avoiding hE L₁
    (fun _ : Unit => L₂) isOpen_univ (subset_univ _)
  rw [hleft L₁ L₁' L₂ h₁, hspec L₁' L₂ L₂ (.refl _) (hd₁ ()), mk_union_comm,
    hspec L₂ L₁ L₁' h₁ (hd₁ ()).symm]

variable (o) in
/-- At a parameter equal to its inverse there is a commutative associative union product on the
skein module, with the empty link as unit. -/
theorem exists_isUnionProduct (hE : finrank ℝ E = 3) (hA : (A : R) = ↑A⁻¹) :
    ∃ μ : SkeinModule o R A →ₗ[R] SkeinModule o R A →ₗ[R] SkeinModule o R A,
      IsUnionProduct (SkeinModule.mk o R A) μ ∧ (∀ u v, μ u v = μ v u) ∧
        (∀ u v w, μ (μ u v) w = μ u (μ v w)) ∧
          ∀ u, μ (SkeinModule.mk o R A (FramedLink.emptyLink I M)) u = u := by
  obtain ⟨f, hf, hleft, hcomm⟩ := exists_unionClass (R := R) (A := A) o hE hA
  have hright : ∀ L₁ L₂ L₂' : FramedLink I M, L₂.IsIsotopic L₂' → f L₁ L₂ = f L₁ L₂' :=
      fun L₁ L₂ L₂' h => by
    rw [hcomm L₁ L₂, hcomm L₁ L₂', hleft L₂ L₂' L₁ h]
  have htriple : ∀ L₁ L LA LB, IsKauffmanTriple o L LA LB →
      f L₁ L = (A : R) • f L₁ LA + (↑A⁻¹ : R) • f L₁ LB := by
    rintro L₁ L LA LB ⟨φ, K, hφ, h, hA', hB'⟩
    obtain ⟨L', hi, hd, hbox⟩ := exists_isIsotopic_avoiding_box hE L₁ ![L, LA, LB] hφ
    rw [hleft L₁ L' L hi, hleft L₁ L' LA hi, hleft L₁ L' LB hi, hf L' L L (.refl _) (hd 0),
      hf L' LA LA (.refl _) (hd 1), hf L' LB LB (.refl _) (hd 2)]
    exact SkeinModule.mk_kauffmanTriple (isKauffmanTriple_union hφ h hA' hB' hbox _ _ _)
  have hcircle : ∀ L₁ L LO, IsTrivialCircleExtension o L LO →
      f L₁ LO = -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) • f L₁ L := by
    rintro L₁ L LO ⟨φ, hφ, h⟩
    obtain ⟨L', hi, hd, hbox⟩ := exists_isIsotopic_avoiding_box hE L₁ ![L, LO] hφ
    rw [hleft L₁ L' L hi, hleft L₁ L' LO hi, hf L' L L (.refl _) (hd 0),
      hf L' LO LO (.refl _) (hd 1)]
    refine SkeinModule.mk_trivialCircleExtension ⟨φ, hφ, ?_⟩
    exact (FramedLink.support_union L' L _).symm ▸ agreesWith_union h.1 hbox _ h.2
  let g : FramedLink I M → SkeinModule o R A →ₗ[R] SkeinModule o R A := fun L₁ =>
    SkeinModule.lift (f L₁) (fun L L' h => hright L₁ L L' (.rel _ _ h)) (htriple L₁) (hcircle L₁)
  have hg : ∀ L₁ L, g L₁ (SkeinModule.mk o R A L) = f L₁ L := fun L₁ L =>
    SkeinModule.lift_mk _ _ _ _ L
  let μ : SkeinModule o R A →ₗ[R] SkeinModule o R A →ₗ[R] SkeinModule o R A :=
    SkeinModule.lift g
      (fun L L' h => SkeinModule.hom_ext fun X => by rw [hg, hg, hleft L L' X (.rel _ _ h)])
      (fun L LA LB h => SkeinModule.hom_ext fun X => by
        simp only [LinearMap.add_apply, LinearMap.smul_apply, hg, hcomm _ X, htriple X L LA LB h])
      fun L L' h => SkeinModule.hom_ext fun X => by
        simp only [LinearMap.smul_apply, hg, hcomm _ X, hcircle X L L' h]
  have hμ : ∀ L₁ L₂, μ (SkeinModule.mk o R A L₁) (SkeinModule.mk o R A L₂) = f L₁ L₂ :=
    fun L₁ L₂ => by simp only [μ, SkeinModule.lift_mk, hg]
  refine ⟨μ, fun L₁ L₂ L h => ?_, fun u v => ?_, fun u v w => ?_, fun u => ?_⟩
  · rw [hμ, hf L₁ L₂ L₂ (.refl _) h.1]
    exact SkeinModule.mk_eq_mk_of_isIsotopic
      ((FramedLink.isDisjointUnion_union L₁ L₂ h.1).isIsotopic h)
  · have : μ = μ.flip := SkeinModule.hom_ext fun L₁ => SkeinModule.hom_ext fun L₂ => by
      rw [LinearMap.flip_apply, hμ, hμ, hcomm]
    exact LinearMap.congr_fun (LinearMap.congr_fun this u) v
  · induction u using SkeinModule.induction_on with
    | h0 => simp
    | hadd u u' hu hu' => simp [hu, hu']
    | hmk r a =>
    induction v using SkeinModule.induction_on with
    | h0 => simp
    | hadd v v' hv hv' => simp only [map_add, LinearMap.add_apply, hv, hv']
    | hmk r' b =>
    induction w using SkeinModule.induction_on with
    | h0 => simp
    | hadd w w' hw hw' => simp only [map_add, hw, hw']
    | hmk r'' c =>
    simp only [map_smul, LinearMap.smul_apply, hμ, smul_smul]
    obtain ⟨b', hb, -, hdb⟩ := exists_isIsotopic_avoiding hE b
      (fun _ : Unit => a) isOpen_univ (subset_univ _)
    obtain ⟨c', hc, -, hdc⟩ := exists_isIsotopic_avoiding hE c
      (fun x : Bool => bif x then a else b') isOpen_univ (subset_univ _)
    have h : Disjoint (a.union b' (hdb ()).symm).image c'.image := by
      rw [FramedLink.image_union]; exact (hdc true).symm.union_left (hdc false).symm
    have h' : Disjoint a.image (b'.union c' (hdc false).symm).image := by
      rw [FramedLink.image_union]; exact (hdb ()).symm.union_right (hdc true).symm
    rw [hf a b b' hb (hdb ()).symm, hμ, hf _ c c' hc h, hleft b b' c hb,
      hf b' c c' hc (hdc false).symm, hμ, hf a _ _ (.refl _) h']
    congr 1
    · ring
    · exact SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.union_assoc _ _ _ _ _ _ _)
  · induction u using SkeinModule.induction_on with
    | h0 => simp
    | hadd u u' hu hu' => rw [map_add, hu, hu']
    | hmk r L =>
      have h : Disjoint (FramedLink.emptyLink I M).image L.image := by
        simp [FramedLink.image, FramedLink.support, FramedLink.emptyLink]
      rw [map_smul, hμ, hf _ L L (.refl _) h]
      exact congrArg (r • ·) (SkeinModule.mk_eq_mk_of_isIsotopic
        (FramedLink.empty_union _ L rfl h))


/-- A union product on a skein module is unique: the classes of any two links have disjoint
representatives. -/
theorem eq_of_isUnionProduct (hE : finrank ℝ E = 3)
    {μ ν : SkeinModule o R A →ₗ[R] SkeinModule o R A →ₗ[R] SkeinModule o R A}
    (hμ : IsUnionProduct (SkeinModule.mk o R A) μ)
    (hν : IsUnionProduct (SkeinModule.mk o R A) ν) : μ = ν :=
  SkeinModule.hom_ext fun L₁ => SkeinModule.hom_ext fun L₂ => by
    obtain ⟨L, hi, -, hd⟩ := exists_isIsotopic_avoiding hE L₁ (fun _ : Unit => L₂) isOpen_univ
      (subset_univ _)
    rw [SkeinModule.mk_eq_mk_of_isIsotopic hi,
      hμ _ _ _ (L.isDisjointUnion_union L₂ (hd ())),
      hν _ _ _ (L.isDisjointUnion_union L₂ (hd ()))]

end Canon.Skein
