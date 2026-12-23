/-
Tests for the framed skein module `S±^fr(M)`.
-/
import Canon.Skein.FramedSkeinModule
import Canon.Lemmas.Skein.FramedSkein.LinkingInvariance
import Canon.Lemmas.Skein.FramedSkein.UnlinkLinking
import Canon.Lemmas.Skein.FramedSkein.CrossingReverse
import Canon.Lemmas.Skein.Embedding
import Canon.Skein.FramingTwistAt.Sanity

/-!
# Tests for `Skein.FramedSkeinModule`

Throughout, a framed oriented link is a family of numbered bands, `q` is the variable `T 1` of
the ring `ℤ[q, q⁻¹]`, and `[b]` is the class `Skein.FramedSkeinModule.mk o b hb` of the link `b`.

* Isotopy classes: two families give the same class exactly when the links are isotopic; the
  numbering of the bands and the choice of the edge `t = 1` of each band do not matter, and the
  two ends of a smooth family of links have the same class.  Isotopic framed oriented links
  sweep out isotopic unoriented framed links (`Skein.FramedLink.IsotopicB`) and have the same
  number of components.
* The two relations of the source: `[L₊] = q² [L₋]` for a change of a positive crossing, and
  `[L⁽¹⁾] = q [L]` for a positive twist of the framing of a component.
* The classes of the links span the module, and the module has the universal property of the
  quotient: a function on isotopy classes with `f L₊ = q² f L₋` and `f L⁽¹⁾ = q f L` is induced
  by exactly one linear map.
* The two links of a crossing change are different; crossing changes exist only in dimension
  three, and in every other dimension there are no relations and the module is free on the
  isotopy classes; crossing changes are carried
  along by orientation-preserving embeddings, and such an embedding induces a linear map of the
  framed skein modules.
* In `ℝ³`: a change of a negative crossing into a positive one adds `8π` to the total linking
  integral, that is, `2` to the sum `ν` of the framings and of the linking numbers of the
  ordered pairs of different components, so the two links of a crossing change do not exchange
  their roles; `ν` is an isotopy invariant of framed oriented links; and there is a linear
  functional on the framed skein module with the value `q^ν` on the class of every link.  Hence
  no class of a link is zero or a torsion element, a relation `[L] = q^k [L']` forces
  `ν(L) = ν(L') + k`, and the two links of a crossing change, or of a twist of the framing, have
  different classes.
* Examples in `ℝ³`: the empty link and the standard unlink with flat bands, with `ν = 0`; the
  unlink with one band turned once, with `ν = 1` and class `q` times that of the unlink; the
  Hopf link and the Hopf link with a crossing changed, a real crossing change, with classes
  `q² [L₋]` and `[L₋]`; the same pair in the other order and the Hopf link with itself fail,
  and so does the pair with one of the two components of both links run backwards, whose
  crossing is negative: there the class of the first is not `q²` times the class of the second.
-/

namespace Skein

open scoped Manifold ContDiff

open LaurentPolynomial (T)

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n n' : ℕ}

/-! ### Isotopy classes -/

/-- Two families of bands have the same isotopy class exactly when the framed oriented links
which they give are isotopic. -/
theorem OrientedLinkClass.mk_eq_mk_iff {b : Fin n → ℝ × ℝ → M} {b' : Fin n' → ℝ × ℝ → M}
    (hb : IsBandFamily I b) (hb' : IsBandFamily I b') :
    OrientedLinkClass.mk b hb = OrientedLinkClass.mk b' hb' ↔
      OrientedFramedLink.Isotopic ⟨n, b, hb⟩ ⟨n', b', hb'⟩ :=
  Quotient.eq (r := OrientedFramedLink.isotopySetoid I M)

/-- Every isotopy class of framed oriented links is the class of a family of bands. -/
theorem OrientedLinkClass.exists_mk (c : OrientedLinkClass I M) :
    ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (hb : IsBandFamily I b), OrientedLinkClass.mk b hb = c := by
  induction c using Quotient.inductionOn with
  | _ L => exact ⟨L.1, L.2.1, L.2.2, rfl⟩

/-- **The numbering of the components and the choice of the edges do not matter.**  The family
of the bands of `b'` taken in another order, each with its two edges exchanged or not, gives the
same isotopy class as `b'`. -/
theorem OrientedLinkClass.mk_reindex_flip {b' : Fin n' → ℝ × ℝ → M} (hb' : IsBandFamily I b')
    (σ : Fin n ≃ Fin n') {e : Fin n → ℝ} (he : ∀ i, |e i| = 1)
    (hb : IsBandFamily I fun i (p : ℝ × ℝ) => b' (σ i) (p.1, e i * p.2)) :
    OrientedLinkClass.mk (fun i (p : ℝ × ℝ) => b' (σ i) (p.1, e i * p.2)) hb =
      OrientedLinkClass.mk b' hb' := by
  refine Quotient.sound (Relation.EqvGen.rel _ _
    ⟨fun _ => _, σ, e, fun i => ?_, fun _ _ => hb, he, rfl, fun i s t => rfl⟩)
  exact (hb.1 i).comp contDiff_snd.contMDiff

/-- **A smooth family of links stays in one class.**  The two ends of a smooth one-parameter
family of families of bands have the same isotopy class. -/
theorem OrientedLinkClass.mk_eq_of_family {F : ℝ → Fin n → ℝ × ℝ → M}
    (hF : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => F p.1 i p.2)
    (hfam : ∀ u ∈ Set.Icc (0 : ℝ) 1, IsBandFamily I (F u)) :
    OrientedLinkClass.mk (F 0) (hfam 0 ⟨le_rfl, zero_le_one⟩) =
      OrientedLinkClass.mk (F 1) (hfam 1 ⟨zero_le_one, le_rfl⟩) := by
  refine Quotient.sound (Relation.EqvGen.rel _ _
    ⟨F, Equiv.refl _, fun _ => 1, hF, hfam, fun _ => abs_one, rfl, fun i s t => ?_⟩)
  rw [one_mul]
  rfl

/-- **Forgetting the directions of the components.**  If two framed oriented links are isotopic,
the framed links which they sweep out are isotopic as unoriented framed links
(`Skein.FramedLink.IsotopicB`). -/
theorem OrientedFramedLink.Isotopic.isotopicB [T2Space M] [IsManifold I ∞ M]
    {L L' : OrientedFramedLink I M}
    (h : L.Isotopic L') {K K' : FramedLink I M} (hK : (K : Set M) = bandSet L.2.1)
    (hK' : (K' : Set M) = bandSet L'.2.1) : K.IsotopicB K' := by
  induction h generalizing K K' with
  | rel L L' h =>
    obtain ⟨F, σ, e, hF, hfam, he, h0, h1⟩ := h
    refine Relation.EqvGen.rel _ _ ⟨L.1, F, hF, hfam, by rw [hK, h0], ?_⟩
    have h2 : F 1 = fun i (p : ℝ × ℝ) => L'.2.1 (σ i) (p.1, e i * p.2) := by
      funext i p
      exact h1 i p.1 p.2
    rw [hK', h2, bandSet_reindex_flip L'.2.1 σ he]
  | refl L =>
    rw [FramedLink.ext (hK.trans hK'.symm)]
    exact Relation.EqvGen.refl _
  | symm L L' _ ih => exact Relation.EqvGen.symm _ _ (ih hK' hK)
  | trans L₁ L₂ L₃ _ _ ih₁ ih₂ =>
    exact Relation.EqvGen.trans _ ⟨bandSet L₂.2.1, L₂.1, L₂.2.1, L₂.2.2, rfl⟩ _
      (ih₁ hK rfl) (ih₂ rfl hK')

/-- **The number of components is an isotopy invariant.**  Isotopic framed oriented links have
the same number of components. -/
theorem OrientedFramedLink.Isotopic.card_eq {L L' : OrientedFramedLink I M}
    (h : L.Isotopic L') : L.1 = L'.1 := by
  induction h with
  | rel L L' h =>
    obtain ⟨-, σ, -⟩ := h
    simpa using Fintype.card_congr σ
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

variable [IsManifold I ∞ M] (o : Manifold.Orientation I M)

/-! ### The two relations of the source -/

/-- **The relation `L₊ = q² L₋`.**  If `bp` and `bm` differ by the change of a positive crossing
of `bp` into a negative crossing of `bm`, the class of `bp` is `q²` times the class of `bm`. -/
theorem FramedSkeinModule.mk_crossing {bp bm : Fin n → ℝ × ℝ → M} (hp : IsBandFamily I bp)
    (hm : IsBandFamily I bm) (h : IsCrossingChange o bp bm) :
    FramedSkeinModule.mk o bp hp = (T 2 : LaurentPolynomial ℤ) • FramedSkeinModule.mk o bm hm := by
  have hmem : Finsupp.single (OrientedLinkClass.mk bp hp) 1 -
      (T 2 : LaurentPolynomial ℤ) • Finsupp.single (OrientedLinkClass.mk bm hm) 1 ∈
      Submodule.span (LaurentPolynomial ℤ) (framedSkeinRelators o) :=
    Submodule.subset_span (Or.inl ⟨n, bp, bm, hp, hm, h, rfl⟩)
  have h0 := (Submodule.Quotient.mk_eq_zero _).2 hmem
  rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, sub_eq_zero] at h0
  exact h0

/-- **The relation `L⁽¹⁾ = q L`.**  If `a` is the annulus of the component `k` of `b` with one
more positive twist, the class of the link with the new annulus is `q` times the class of
`b`. -/
theorem FramedSkeinModule.mk_twist {b : Fin n → ℝ × ℝ → M} {k : Fin n} {a : ℝ × ℝ → M}
    (hb : IsBandFamily I b) (ha : IsBandFamily I (Function.update b k a))
    (h : IsFramingTwistAt o b k a) :
    FramedSkeinModule.mk o (Function.update b k a) ha =
      (T 1 : LaurentPolynomial ℤ) • FramedSkeinModule.mk o b hb := by
  have hmem : Finsupp.single (OrientedLinkClass.mk (Function.update b k a) ha) 1 -
      (T 1 : LaurentPolynomial ℤ) • Finsupp.single (OrientedLinkClass.mk b hb) 1 ∈
      Submodule.span (LaurentPolynomial ℤ) (framedSkeinRelators o) :=
    Submodule.subset_span (Or.inr ⟨n, b, k, a, hb, ha, h, rfl⟩)
  have h0 := (Submodule.Quotient.mk_eq_zero _).2 hmem
  rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, sub_eq_zero] at h0
  exact h0

/-- Isotopic framed oriented links have the same class in the framed skein module. -/
theorem FramedSkeinModule.mk_eq_of_isotopic {b : Fin n → ℝ × ℝ → M} {b' : Fin n' → ℝ × ℝ → M}
    (hb : IsBandFamily I b) (hb' : IsBandFamily I b')
    (h : OrientedFramedLink.Isotopic ⟨n, b, hb⟩ ⟨n', b', hb'⟩) :
    FramedSkeinModule.mk o b hb = FramedSkeinModule.mk o b' hb' := by
  rw [FramedSkeinModule.mk, FramedSkeinModule.mk,
    (OrientedLinkClass.mk_eq_mk_iff hb hb').2 h]

/-- **The numbering of the components and the choice of the edges do not matter.**  The bands
of `b'` taken in another order, each with its two edges exchanged or not, have the same class in
the framed skein module as `b'`. -/
theorem FramedSkeinModule.mk_reindex_flip {b' : Fin n' → ℝ × ℝ → M} (hb' : IsBandFamily I b')
    (σ : Fin n ≃ Fin n') {e : Fin n → ℝ} (he : ∀ i, |e i| = 1)
    (hb : IsBandFamily I fun i (p : ℝ × ℝ) => b' (σ i) (p.1, e i * p.2)) :
    FramedSkeinModule.mk o (fun i (p : ℝ × ℝ) => b' (σ i) (p.1, e i * p.2)) hb =
      FramedSkeinModule.mk o b' hb' := by
  rw [FramedSkeinModule.mk, FramedSkeinModule.mk, OrientedLinkClass.mk_reindex_flip hb' σ he hb]

/-- **A smooth family of links stays in one class.**  The two ends of a smooth one-parameter
family of families of bands have the same class in the framed skein module. -/
theorem FramedSkeinModule.mk_eq_of_family {F : ℝ → Fin n → ℝ × ℝ → M}
    (hF : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => F p.1 i p.2)
    (hfam : ∀ u ∈ Set.Icc (0 : ℝ) 1, IsBandFamily I (F u)) :
    FramedSkeinModule.mk o (F 0) (hfam 0 ⟨le_rfl, zero_le_one⟩) =
      FramedSkeinModule.mk o (F 1) (hfam 1 ⟨zero_le_one, le_rfl⟩) := by
  rw [FramedSkeinModule.mk, FramedSkeinModule.mk, OrientedLinkClass.mk_eq_of_family hF hfam]

/-! ### Generators and the universal property -/

/-- **The classes of the framed oriented links generate.**  The framed skein module is spanned
over `ℤ[q, q⁻¹]` by the classes of the families of bands. -/
theorem FramedSkeinModule.span_mk :
    Submodule.span (LaurentPolynomial ℤ)
      {x : FramedSkeinModule o | ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (hb : IsBandFamily I b),
        x = FramedSkeinModule.mk o b hb} = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective
    (Submodule.span (LaurentPolynomial ℤ) (framedSkeinRelators o)) x
  induction v using Finsupp.induction_linear with
  | zero => exact Submodule.zero_mem _
  | add v w hv hw =>
    rw [map_add]
    exact Submodule.add_mem _ hv hw
  | single c r =>
    obtain ⟨n, b, hb, rfl⟩ := c.exists_mk
    have h1 : Finsupp.single (OrientedLinkClass.mk b hb) r =
        r • Finsupp.single (OrientedLinkClass.mk b hb) (1 : LaurentPolynomial ℤ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h1, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, b, hb, rfl⟩)

/-- **Universal property of the framed skein module.**  A function `f` on the isotopy classes of
framed oriented links with values in a `ℤ[q, q⁻¹]`-module, such that `f L₊ = q² f L₋` for every
change of a positive crossing and `f L⁽¹⁾ = q f L` for every positive twist of the framing of a
component, is induced by exactly one linear map on the framed skein module. -/
theorem FramedSkeinModule.existsUnique_lift {N : Type*} [AddCommGroup N]
    [Module (LaurentPolynomial ℤ) N] (f : OrientedLinkClass I M → N)
    (hcr : ∀ (n : ℕ) (bp bm : Fin n → ℝ × ℝ → M) (hp : IsBandFamily I bp)
      (hm : IsBandFamily I bm), IsCrossingChange o bp bm →
      f (OrientedLinkClass.mk bp hp) = (T 2 : LaurentPolynomial ℤ) • f (OrientedLinkClass.mk bm hm))
    (htw : ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (k : Fin n) (a : ℝ × ℝ → M) (hb : IsBandFamily I b)
      (ha : IsBandFamily I (Function.update b k a)), IsFramingTwistAt o b k a →
      f (OrientedLinkClass.mk (Function.update b k a) ha) =
        (T 1 : LaurentPolynomial ℤ) • f (OrientedLinkClass.mk b hb)) :
    ∃! g : FramedSkeinModule o →ₗ[LaurentPolynomial ℤ] N,
      ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (hb : IsBandFamily I b),
        g (FramedSkeinModule.mk o b hb) = f (OrientedLinkClass.mk b hb) := by
  have hs : ∀ c : OrientedLinkClass I M,
      Finsupp.linearCombination (LaurentPolynomial ℤ) f (Finsupp.single c 1) = f c :=
    fun c => by rw [Finsupp.linearCombination_single, one_smul]
  have hker : Submodule.span (LaurentPolynomial ℤ) (framedSkeinRelators o) ≤
      LinearMap.ker (Finsupp.linearCombination (LaurentPolynomial ℤ) f) := by
    rw [Submodule.span_le]
    rintro x (⟨n, bp, bm, hp, hm, h, rfl⟩ | ⟨n, b, k, a, hb, ha, h, rfl⟩)
    · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, hs, hs, hcr n bp bm hp hm h,
        sub_self]
    · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, hs, hs, htw n b k a hb ha h,
        sub_self]
  refine ⟨(Submodule.span (LaurentPolynomial ℤ) (framedSkeinRelators o)).liftQ
    (Finsupp.linearCombination (LaurentPolynomial ℤ) f) hker, fun n b hb => hs _, ?_⟩
  intro g hg
  refine LinearMap.ext_on (FramedSkeinModule.span_mk o) ?_
  rintro x ⟨n, b, hb, rfl⟩
  rw [hg n b hb]
  exact (hs _).symm

/-! ### Crossing changes in a manifold -/

variable {o}

/-- **A crossing change changes the link.**  The two links of a crossing change are different
families of bands: in the ball one strand lies above the plane of the crossing in the first link
and below it in the second. -/
theorem IsCrossingChange.ne {bp bm : Fin n → ℝ × ℝ → M} (h : IsCrossingChange o bp bm) :
    bp ≠ bm := by
  obtain ⟨φ, hφ, -, -, ⟨i, t₀, c, e, -, -, hwin⟩, -⟩ := h
  intro heq
  have h0 : (0 : ℝ) ∈ Set.Icc (-3 : ℝ) 3 := ⟨by norm_num, by norm_num⟩
  have h0' : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨h1, h2⟩ := hwin 0 h0 0 h0'
  rw [heq] at h1
  have h3 := hφ.2.2 (overStrip_mem_standardBall (p := (0, 0)) ⟨h0, h0'⟩)
    (oppositeUnderStrip_mem_standardBall h0 h0') (h1.symm.trans h2)
  have h4 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h3
  have h5 : hill 0 = -hill 0 := by simpa [overStrip, oppositeUnderStrip] using h4
  have h6 := hill_pos_iff.2 (show |(0 : ℝ)| < 1 by norm_num)
  linarith

/-- **Crossing changes exist only in dimension three.**  A manifold in which two links differ by
a crossing change has dimension three. -/
theorem IsCrossingChange.finrank_eq_three {bp bm : Fin n → ℝ × ℝ → M}
    (h : IsCrossingChange o bp bm) : Module.finrank ℝ E = 3 := by
  obtain ⟨φ, hφ, -⟩ := h
  obtain ⟨A, -, -⟩ := hφ.2.1 0
  have h3 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = Module.finrank ℝ E := A.finrank_eq
  rw [← h3, finrank_euclideanSpace_fin]

/-- **Outside dimension three there are no relations.**  In an oriented manifold of another
dimension the submodule of relations has no generators, so the framed skein module is the free
module on the isotopy classes of framed oriented links. -/
theorem framedSkeinRelators_eq_empty (h3 : Module.finrank ℝ E ≠ 3) :
    framedSkeinRelators o = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro (⟨n, bp, bm, hp, hm, h, rfl⟩ | ⟨n, b, k, a, hb, ha, h, rfl⟩)
  · exact h3 h.finrank_eq_three
  · exact h3 h.finrank_eq_three

/-- **Outside dimension three the module is free.**  In an oriented manifold of another
dimension an element of the free module on the isotopy classes of framed oriented links which
vanishes in the framed skein module is zero. -/
theorem FramedSkeinModule.eq_zero_of_finrank_ne (h3 : Module.finrank ℝ E ≠ 3)
    (x : OrientedLinkClass I M →₀ LaurentPolynomial ℤ)
    (hx : (Submodule.Quotient.mk x : FramedSkeinModule o) = 0) : x = 0 := by
  have h1 := (Submodule.Quotient.mk_eq_zero _).1 hx
  rw [framedSkeinRelators_eq_empty h3, Submodule.span_empty] at h1
  exact (Submodule.mem_bot _).1 h1

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M']
  [ChartedSpace H' M'] [IsManifold I' ∞ M'] {o' : Manifold.Orientation I' M'}

/-- **Crossing changes are carried along by orientation-preserving embeddings.**  If `bp` and
`bm` differ by a crossing change and `j` is a smooth injective orientation-preserving map into
an oriented manifold, the images of the two links under `j` differ by a crossing change. -/
theorem IsCrossingChange.comp {bp bm : Fin n → ℝ × ℝ → M} (h : IsCrossingChange o bp bm)
    {j : M → M'} (hj : ContMDiff I I' ∞ j) (hinj : Function.Injective j)
    (ho : o.Preserves o' j) :
    IsCrossingChange o' (fun i p => j (bp i p)) fun i p => j (bm i p) := by
  obtain ⟨φ, hφ, hp, hm, ⟨i, t₀, c, e, hc, he, hwin⟩, ⟨i', t₀', c', e', hc', he', hwin'⟩, hinter,
    hout⟩ := h
  refine ⟨j ∘ φ, hφ.comp hj hinj ho, hp.comp_of_preserves hj hinj ho,
    hm.comp_of_preserves hj hinj ho,
    ⟨i, t₀, c, e, hc, he, fun t ht s hs =>
      ⟨congrArg j (hwin t ht s hs).1, congrArg j (hwin t ht s hs).2⟩⟩,
    ⟨i', t₀', c', e', hc', he', fun t ht s hs =>
      ⟨congrArg j (hwin' t ht s hs).1, congrArg j (hwin' t ht s hs).2⟩⟩, ?_, ?_⟩
  · rw [bandSet_comp j bp, Set.image_comp, ← Set.image_inter hinj, hinter, Set.image_comp]
  · intro k s t ht hn
    refine congrArg j (hout k s t ht fun hmem => hn ?_)
    rw [Set.image_comp]
    exact Set.mem_image_of_mem j hmem

/-- **Functoriality.**  A smooth injective orientation-preserving map `j` of oriented manifolds
induces a linear map of the framed skein modules which sends the class of every framed oriented
link to the class of its image. -/
theorem FramedSkeinModule.exists_map [T2Space M'] {j : M → M'} (hj : ContMDiff I I' ∞ j)
    (hinj : Function.Injective j) (ho : o.Preserves o' j) :
    ∃ g : FramedSkeinModule o →ₗ[LaurentPolynomial ℤ] FramedSkeinModule o',
      ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (hb : IsBandFamily I b),
        g (FramedSkeinModule.mk o b hb) =
          FramedSkeinModule.mk o' (fun i p => j (b i p)) (hb.comp_of_preserves hj hinj ho) := by
  have hiso : ∀ L L' : OrientedFramedLink I M, L.Isotopic L' →
      FramedSkeinModule.mk o' (fun i p => j (L.2.1 i p))
          (L.2.2.comp_of_preserves hj hinj ho) =
        FramedSkeinModule.mk o' (fun i p => j (L'.2.1 i p))
          (L'.2.2.comp_of_preserves hj hinj ho) := by
    intro L L' h
    induction h with
    | rel L L' h =>
      obtain ⟨F, σ, e, hF, hfam, he, h0, h1⟩ := h
      refine FramedSkeinModule.mk_eq_of_isotopic o' _ _ (Relation.EqvGen.rel _ _
        ⟨fun u i p => j (F u i p), σ, e, fun i => hj.comp (hF i),
          fun u hu => (hfam u hu).comp_of_preserves hj hinj ho, he, ?_,
          fun i s t => congrArg j (h1 i s t)⟩)
      change (fun i p => j (F 0 i p)) = fun i p => j (L.2.1 i p)
      rw [h0]
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hcongr : ∀ {n : ℕ} {b b' : Fin n → ℝ × ℝ → M'} (hb : IsBandFamily I' b)
      (hb' : IsBandFamily I' b'), b = b' →
      FramedSkeinModule.mk o' b hb = FramedSkeinModule.mk o' b' hb' := by
    intro n b b' hb hb' h
    subst h
    rfl
  obtain ⟨g, hg, -⟩ := FramedSkeinModule.existsUnique_lift o
    (Quotient.lift (fun L : OrientedFramedLink I M => FramedSkeinModule.mk o'
      (fun i p => j (L.2.1 i p)) (L.2.2.comp_of_preserves hj hinj ho)) hiso)
    (fun n bp bm hp hm h => FramedSkeinModule.mk_crossing o' _ _ (h.comp hj hinj ho))
    (fun n b k a hb ha h => by
      have h1 := FramedSkeinModule.mk_twist o' (hb.comp_of_preserves hj hinj ho)
        (h.comp hj hinj ho).2.1 (h.comp hj hinj ho)
      change FramedSkeinModule.mk o' (fun i p => j (Function.update b k a i p)) _ =
        (T 1 : LaurentPolynomial ℤ) • FramedSkeinModule.mk o' (fun i p => j (b i p)) _
      rw [← h1]
      exact hcongr _ _ (update_comp_left j b k a).symm)
  exact ⟨g, hg⟩

end General

section Euclidean

open GaussLinking KauffmanSphere Unlink HopfTriple

open Manifold.Orientation (euclidean)

variable {n : ℕ}

/-! ### The total linking number in Euclidean 3-space -/

/-- **A positive crossing counts `+1`, a negative one `-1`.**  In `ℝ³`, if `bp` and `bm` differ
by the change of a positive crossing of `bp` into a negative crossing of `bm`, then the total
linking integral of `bp` is `8π` more than that of `bm`: the sum of the framings of the
components and of the linking numbers of all ordered pairs of different components has grown by
`2`, as it does when a crossing of sign `-1` becomes a crossing of sign `+1`. -/
theorem totalLinkingIntegral_eq_of_isCrossingChange {bp bm : Fin n → ℝ × ℝ → E3}
    (h : IsCrossingChange (euclidean 3) bp bm) :
    totalLinkingIntegral bp = totalLinkingIntegral bm + 8 * Real.pi :=
  totalLinkingIntegral_eq_add_of_crossing h

/-- **The two links of a crossing change do not exchange their roles.**  In `ℝ³`, if `bp` shows a
positive crossing where `bm` shows a negative one, then `bm` does not show a positive crossing
where `bp` shows a negative one. -/
theorem IsCrossingChange.not_symm {bp bm : Fin n → ℝ × ℝ → E3}
    (h : IsCrossingChange (euclidean 3) bp bm) : ¬ IsCrossingChange (euclidean 3) bm bp := by
  intro h'
  have h1 := totalLinkingIntegral_eq_of_isCrossingChange h
  have h2 := totalLinkingIntegral_eq_of_isCrossingChange h'
  linarith [Real.pi_pos]

/-- A framed oriented link of `ℝ³` is not obtained from itself by a crossing change. -/
theorem not_isCrossingChange_self (b : Fin n → ℝ × ℝ → E3) : ¬ IsCrossingChange (euclidean 3) b b :=
  fun h => h.not_symm h

/-- **The total linking number is an isotopy invariant.**  Isotopic framed oriented links of
`ℝ³` have the same total linking integral. -/
theorem totalLinkingIntegral_eq_of_isotopic
    {L L' : OrientedFramedLink 𝓘(ℝ, E3) E3} (h : L.Isotopic L') :
    totalLinkingIntegral L.2.1 = totalLinkingIntegral L'.2.1 := by
  induction h with
  | rel L L' h =>
    obtain ⟨F, σ, e, hF, hfam, he, h0, h1⟩ := h
    exact totalLinkingIntegral_eq_of_isotopy L'.2.2 σ hF hfam he h0 h1
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **The functional `L ↦ q^ν(L)` on the framed skein module of `ℝ³`.**  There is a
`ℤ[q, q⁻¹]`-linear functional on the framed skein module of `ℝ³` whose value on the class of a
framed oriented link is `q^ν`, where `ν` is the total linking number of the link: the sum of the
framings of its components and of the linking numbers of all ordered pairs of different
components, that is, the total linking integral divided by `4π`.  The two relations hold for
these values, since a change of a negative crossing into a positive one adds `2` to `ν` and a
positive twist of the framing adds `1`. -/
theorem FramedSkeinModule.exists_linking_functional :
    ∃ Ψ : FramedSkeinModule (euclidean 3) →ₗ[LaurentPolynomial ℤ] LaurentPolynomial ℤ,
      ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → E3) (hb : IsBandFamily 𝓘(ℝ, E3) b) (z : ℤ),
        totalLinkingIntegral b = 4 * Real.pi * z →
          Ψ (FramedSkeinModule.mk (euclidean 3) b hb) = T z := by
  have hinj : ∀ z z' : ℤ, 4 * Real.pi * z = 4 * Real.pi * z' → z = z' := by
    intro z z' h
    have h4 : (4 * Real.pi) ≠ 0 := by positivity
    exact_mod_cast mul_left_cancel₀ h4 h
  choose ν hν using fun L : OrientedFramedLink 𝓘(ℝ, E3) E3 =>
    L.2.2.exists_int_totalLinkingIntegral
  have hν' : ∀ {n : ℕ} (b : Fin n → ℝ × ℝ → E3) (hb : IsBandFamily 𝓘(ℝ, E3) b),
      totalLinkingIntegral b = 4 * Real.pi * ν ⟨n, b, hb⟩ := fun b hb => hν ⟨_, b, hb⟩
  have hiso : ∀ L L' : OrientedFramedLink 𝓘(ℝ, E3) E3, L.Isotopic L' → ν L = ν L' := by
    intro L L' h
    apply hinj
    rw [← hν, ← hν]
    exact totalLinkingIntegral_eq_of_isotopic h
  obtain ⟨w, hw⟩ : ∃ w : OrientedLinkClass 𝓘(ℝ, E3) E3 → LaurentPolynomial ℤ,
      ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → E3) (hb : IsBandFamily 𝓘(ℝ, E3) b),
        w (OrientedLinkClass.mk b hb) = T (ν ⟨n, b, hb⟩) :=
    ⟨Quotient.lift (fun L => (T (ν L) : LaurentPolynomial ℤ))
      (fun L L' h => by rw [hiso L L' h]), fun n b hb => rfl⟩
  have hcr : ∀ (n : ℕ) (bp bm : Fin n → ℝ × ℝ → E3) (hp : IsBandFamily 𝓘(ℝ, E3) bp)
      (hm : IsBandFamily 𝓘(ℝ, E3) bm), IsCrossingChange (euclidean 3) bp bm →
      w (OrientedLinkClass.mk bp hp) =
        (T 2 : LaurentPolynomial ℤ) • w (OrientedLinkClass.mk bm hm) := by
    intro n bp bm hp hm h
    have h2 : ν ⟨n, bp, hp⟩ = 2 + ν ⟨n, bm, hm⟩ := by
      apply hinj
      push_cast
      linarith [totalLinkingIntegral_eq_of_isCrossingChange h, hν' bp hp, hν' bm hm]
    rw [hw, hw, h2, LaurentPolynomial.T_add, smul_eq_mul]
  have htw : ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → E3) (k : Fin n) (a : ℝ × ℝ → E3)
      (hb : IsBandFamily 𝓘(ℝ, E3) b) (ha : IsBandFamily 𝓘(ℝ, E3) (Function.update b k a)),
      IsFramingTwistAt (euclidean 3) b k a → w (OrientedLinkClass.mk (Function.update b k a) ha) =
        (T 1 : LaurentPolynomial ℤ) • w (OrientedLinkClass.mk b hb) := by
    intro n b k a hb ha h
    have h2 : ν ⟨n, Function.update b k a, ha⟩ = 1 + ν ⟨n, b, hb⟩ := by
      apply hinj
      push_cast
      linarith [totalLinkingIntegral_update_of_isFramingTwistAt h, hν' _ ha, hν' b hb]
    rw [hw, hw, h2, LaurentPolynomial.T_add, smul_eq_mul]
  obtain ⟨Ψ, hΨ, -⟩ := FramedSkeinModule.existsUnique_lift (euclidean 3) w hcr htw
  refine ⟨Ψ, fun n b hb z hz => ?_⟩
  rw [hΨ n b hb, hw, hinj _ _ ((hν' b hb).symm.trans hz)]

/-- **No class of a link is a torsion element.**  In the framed skein module of `ℝ³` a nonzero
Laurent polynomial times the class of a framed oriented link is not zero. -/
theorem FramedSkeinModule.smul_mk_ne_zero {b : Fin n → ℝ × ℝ → E3}
    (hb : IsBandFamily 𝓘(ℝ, E3) b) {p : LaurentPolynomial ℤ} (hp : p ≠ 0) :
    p • FramedSkeinModule.mk (euclidean 3) b hb ≠ 0 := by
  obtain ⟨Ψ, hΨ⟩ := FramedSkeinModule.exists_linking_functional
  obtain ⟨z, hz⟩ := hb.exists_int_totalLinkingIntegral
  intro h0
  have h1 := congrArg Ψ h0
  rw [map_smul, hΨ n b hb z hz, map_zero, smul_eq_mul] at h1
  have h2 : p = p * T z * T (-z) := by
    rw [mul_assoc, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, mul_one]
  rw [h1, zero_mul] at h2
  exact hp h2

/-- The class of a framed oriented link of `ℝ³` in the framed skein module is not zero. -/
theorem FramedSkeinModule.mk_ne_zero {b : Fin n → ℝ × ℝ → E3} (hb : IsBandFamily 𝓘(ℝ, E3) b) :
    FramedSkeinModule.mk (euclidean 3) b hb ≠ 0 := by
  have h := FramedSkeinModule.smul_mk_ne_zero hb (one_ne_zero (α := LaurentPolynomial ℤ))
  rwa [one_smul] at h

/-- **The classes of links with different total linking numbers are different.**  If two framed
oriented links of `ℝ³` have the same class in the framed skein module, they have the same total
linking integral. -/
theorem FramedSkeinModule.totalLinkingIntegral_eq_of_mk_eq {n' : ℕ} {b : Fin n → ℝ × ℝ → E3}
    {b' : Fin n' → ℝ × ℝ → E3} (hb : IsBandFamily 𝓘(ℝ, E3) b) (hb' : IsBandFamily 𝓘(ℝ, E3) b')
    (h : FramedSkeinModule.mk (euclidean 3) b hb = FramedSkeinModule.mk (euclidean 3) b' hb') :
    totalLinkingIntegral b = totalLinkingIntegral b' := by
  obtain ⟨Ψ, hΨ⟩ := FramedSkeinModule.exists_linking_functional
  obtain ⟨z, hz⟩ := hb.exists_int_totalLinkingIntegral
  obtain ⟨z', hz'⟩ := hb'.exists_int_totalLinkingIntegral
  have h1 := congrArg Ψ h
  rw [hΨ n b hb z hz, hΨ n' b' hb' z' hz'] at h1
  rw [hz, hz', laurent_T_injective h1]

/-- **A relation `[L] = q^k [L']` forces `ν(L) = ν(L') + k`.**  If the class of a framed
oriented link of `ℝ³` is `q^k` times the class of another, the total linking integral of the
first is that of the second plus `4π k`. -/
theorem FramedSkeinModule.totalLinkingIntegral_eq_of_mk_eq_smul {n' : ℕ}
    {b : Fin n → ℝ × ℝ → E3} {b' : Fin n' → ℝ × ℝ → E3} (hb : IsBandFamily 𝓘(ℝ, E3) b)
    (hb' : IsBandFamily 𝓘(ℝ, E3) b') {k : ℤ}
    (h : FramedSkeinModule.mk (euclidean 3) b hb =
      (T k : LaurentPolynomial ℤ) • FramedSkeinModule.mk (euclidean 3) b' hb') :
    totalLinkingIntegral b = totalLinkingIntegral b' + 4 * Real.pi * k := by
  obtain ⟨Ψ, hΨ⟩ := FramedSkeinModule.exists_linking_functional
  obtain ⟨z, hz⟩ := hb.exists_int_totalLinkingIntegral
  obtain ⟨z', hz'⟩ := hb'.exists_int_totalLinkingIntegral
  have h1 := congrArg Ψ h
  rw [map_smul, hΨ n b hb z hz, hΨ n' b' hb' z' hz', smul_eq_mul,
    ← LaurentPolynomial.T_add] at h1
  rw [hz, hz', laurent_T_injective h1]
  push_cast
  ring

/-- In `ℝ³` the two links of a crossing change have different classes. -/
theorem FramedSkeinModule.mk_ne_of_isCrossingChange {bp bm : Fin n → ℝ × ℝ → E3}
    (hp : IsBandFamily 𝓘(ℝ, E3) bp) (hm : IsBandFamily 𝓘(ℝ, E3) bm)
    (h : IsCrossingChange (euclidean 3) bp bm) :
    FramedSkeinModule.mk (euclidean 3) bp hp ≠ FramedSkeinModule.mk (euclidean 3) bm hm := by
  intro heq
  have h1 := FramedSkeinModule.totalLinkingIntegral_eq_of_mk_eq hp hm heq
  have h2 := totalLinkingIntegral_eq_of_isCrossingChange h
  linarith [Real.pi_pos]

/-- In `ℝ³` a link and the link with one more twist of the framing of a component have different
classes. -/
theorem FramedSkeinModule.mk_ne_of_isFramingTwistAt {b : Fin n → ℝ × ℝ → E3} {k : Fin n}
    {a : ℝ × ℝ → E3} (hb : IsBandFamily 𝓘(ℝ, E3) b)
    (ha : IsBandFamily 𝓘(ℝ, E3) (Function.update b k a))
    (h : IsFramingTwistAt (euclidean 3) b k a) :
    FramedSkeinModule.mk (euclidean 3) (Function.update b k a) ha ≠
      FramedSkeinModule.mk (euclidean 3) b hb := by
  intro heq
  have h1 := FramedSkeinModule.totalLinkingIntegral_eq_of_mk_eq ha hb heq
  have h2 := totalLinkingIntegral_update_of_isFramingTwistAt h
  linarith [Real.pi_pos]

/-! ### Examples in Euclidean 3-space -/

/-- **The empty link.**  The functional `L ↦ q^ν(L)` takes the value `1` on the class of the
empty link. -/
theorem FramedSkeinModule.linking_functional_empty
    (Ψ : FramedSkeinModule (euclidean 3) →ₗ[LaurentPolynomial ℤ] LaurentPolynomial ℤ)
    (hΨ : ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → E3) (hb : IsBandFamily 𝓘(ℝ, E3) b) (z : ℤ),
      totalLinkingIntegral b = 4 * Real.pi * z → Ψ (FramedSkeinModule.mk (euclidean 3) b hb) = T z)
    (b : Fin 0 → ℝ × ℝ → E3) :
    Ψ (FramedSkeinModule.mk (euclidean 3) b (isBandFamily_finZero _ _ b)) = 1 := by
  rw [hΨ 0 b _ 0 (by rw [totalLinkingIntegral_finZero]; simp), LaurentPolynomial.T_zero]

/-- **The standard unlink.**  The functional `L ↦ q^ν(L)` takes the value `1` on the class of the
standard unlink of `n` components with its flat bands, and the value `q` on the class of the
same link with the band of one component turned once. -/
theorem FramedSkeinModule.linking_functional_flatBands
    (Ψ : FramedSkeinModule (euclidean 3) →ₗ[LaurentPolynomial ℤ] LaurentPolynomial ℤ)
    (hΨ : ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → E3) (hb : IsBandFamily 𝓘(ℝ, E3) b) (z : ℤ),
      totalLinkingIntegral b = 4 * Real.pi * z → Ψ (FramedSkeinModule.mk (euclidean 3) b hb) = T z)
    (n : ℕ) (i : Fin n) :
    Ψ (FramedSkeinModule.mk (euclidean 3) (flatBands n) (isBandFamily_flatBands n)) = 1 ∧
      Ψ (FramedSkeinModule.mk (euclidean 3) (Function.update (flatBands n) i (turnedBand i))
        (isBandFamily_update_flatBands n i)) = T 1 := by
  constructor
  · rw [hΨ n _ _ 0 (by rw [totalLinkingIntegral_flatBands]; simp), LaurentPolynomial.T_zero]
  · exact hΨ n _ _ 1 (by rw [totalLinkingIntegral_update_flatBands]; simp)

/-- **A real instance of the framing relation.**  In the framed skein module of `ℝ³` the class of
the standard unlink with the band of one component turned once is `q` times the class of the
standard unlink with its flat bands, and the two classes are different. -/
theorem FramedSkeinModule.mk_update_flatBands (n : ℕ) (i : Fin n) :
    FramedSkeinModule.mk (euclidean 3) (Function.update (flatBands n) i (turnedBand i))
        (isBandFamily_update_flatBands n i) =
      (T 1 : LaurentPolynomial ℤ) • FramedSkeinModule.mk (euclidean 3) (flatBands n)
        (isBandFamily_flatBands n) ∧
    FramedSkeinModule.mk (euclidean 3) (Function.update (flatBands n) i (turnedBand i))
        (isBandFamily_update_flatBands n i) ≠
      FramedSkeinModule.mk (euclidean 3) (flatBands n) (isBandFamily_flatBands n) := by
  have h : IsFramingTwistAt (euclidean 3) (flatBands n) i (turnedBand i) :=
    ⟨isBandFamily_flatBands n, isBandFamily_update_flatBands n i,
      ⟨id, strictMono_id, fun s => turnedBand_zero n i s⟩,
      ⟨_, n, _, isBandFamily_flatBands n, rfl⟩,
      ⟨_, n, _, isBandFamily_update_flatBands n i, rfl⟩, rfl, rfl,
      isFramingTwist_update_flatBands n i rfl rfl⟩
  exact ⟨FramedSkeinModule.mk_twist (euclidean 3) _ _ h,
    FramedSkeinModule.mk_ne_of_isFramingTwistAt _ _ h⟩

/-- **A real crossing change: the Hopf link.**  The two bands `HopfTriple.plusBands` of the Hopf
link, which cross positively in the cube of the chart `TorusChart.torusChart`, and the two bands
of the Hopf link with this crossing changed form a crossing change. -/
theorem isCrossingChange_hopf :
    IsCrossingChange (euclidean 3) plusBands ![minusBands 1, minusBands 0] :=
  exists_orientedBall_plusBands_minusBands

/-- The Hopf link with the crossing changed and the Hopf link, in this order, do not form a
crossing change, and neither does the Hopf link with itself. -/
theorem not_isCrossingChange_hopf :
    ¬ IsCrossingChange (euclidean 3) ![minusBands 1, minusBands 0] plusBands ∧
      ¬ IsCrossingChange (euclidean 3) plusBands plusBands :=
  ⟨isCrossingChange_hopf.not_symm, not_isCrossingChange_self _⟩

/-- **The directions of the strands matter.**  With one of its two components run backwards,
the Hopf link and the Hopf link with the crossing changed do not form a crossing change in this
order: the crossing of the first link in the ball is now negative, and its total linking
integral is `8π` less than that of the second link. -/
theorem not_isCrossingChange_hopf_reverse :
    ¬ IsCrossingChange (euclidean 3) (fun i p => plusBands i (![-1, 1] i * p.1, p.2))
        (fun i p => ![minusBands 1, minusBands 0] i (![-1, 1] i * p.1, p.2)) ∧
      ¬ IsCrossingChange (euclidean 3) (fun i p => plusBands i (![1, -1] i * p.1, p.2))
        fun i p => ![minusBands 1, minusBands 0] i (![1, -1] i * p.1, p.2) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := totalLinkingIntegral_eq_of_isCrossingChange h
    have h2 := totalLinkingIntegral_hopf_reverse.1
    linarith [Real.pi_pos]
  · have h1 := totalLinkingIntegral_eq_of_isCrossingChange h
    have h2 := totalLinkingIntegral_hopf_reverse.2
    linarith [Real.pi_pos]

/-- **The directions of the strands matter, in the module.**  With one of its two components
run backwards, the class of the Hopf link is not `q²` times the class of the Hopf link with the
crossing changed: the crossing of the first link in the ball is now negative. -/
theorem FramedSkeinModule.mk_hopf_reverse_ne :
    FramedSkeinModule.mk (euclidean 3) (fun i p => plusBands i (![-1, 1] i * p.1, p.2))
        isCrossingPair_hopf_reverse_fst.crossing.bands ≠
      (T 2 : LaurentPolynomial ℤ) • FramedSkeinModule.mk (euclidean 3)
        (fun i p => ![minusBands 1, minusBands 0] i (![-1, 1] i * p.1, p.2))
        isCrossingPair_hopf_reverse_fst.bands' ∧
    FramedSkeinModule.mk (euclidean 3) (fun i p => plusBands i (![1, -1] i * p.1, p.2))
        isCrossingPair_hopf_reverse_snd.crossing.bands ≠
      (T 2 : LaurentPolynomial ℤ) • FramedSkeinModule.mk (euclidean 3)
        (fun i p => ![minusBands 1, minusBands 0] i (![1, -1] i * p.1, p.2))
        isCrossingPair_hopf_reverse_snd.bands' := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := FramedSkeinModule.totalLinkingIntegral_eq_of_mk_eq_smul _ _ h
    have h2 := totalLinkingIntegral_hopf_reverse.1
    push_cast at h1
    linarith [Real.pi_pos]
  · have h1 := FramedSkeinModule.totalLinkingIntegral_eq_of_mk_eq_smul _ _ h
    have h2 := totalLinkingIntegral_hopf_reverse.2
    push_cast at h1
    linarith [Real.pi_pos]

/-- **A real instance of the crossing relation.**  In the framed skein module of `ℝ³` the class
of the Hopf link is `q²` times the class of the Hopf link with a crossing changed, the two
classes are different, and the total linking integrals differ by `8π`. -/
theorem FramedSkeinModule.mk_hopf :
    FramedSkeinModule.mk (euclidean 3) plusBands isBandFamily_plusBands =
        (T 2 : LaurentPolynomial ℤ) • FramedSkeinModule.mk (euclidean 3)
          ![minusBands 1, minusBands 0] isBandFamily_minusBands_swap ∧
      FramedSkeinModule.mk (euclidean 3) plusBands isBandFamily_plusBands ≠
        FramedSkeinModule.mk (euclidean 3) ![minusBands 1, minusBands 0]
          isBandFamily_minusBands_swap ∧
      totalLinkingIntegral plusBands =
        totalLinkingIntegral ![minusBands 1, minusBands 0] + 8 * Real.pi :=
  ⟨FramedSkeinModule.mk_crossing (euclidean 3) _ _ isCrossingChange_hopf,
    FramedSkeinModule.mk_ne_of_isCrossingChange _ _ isCrossingChange_hopf,
    totalLinkingIntegral_eq_of_isCrossingChange isCrossingChange_hopf⟩

end Euclidean

end Skein
