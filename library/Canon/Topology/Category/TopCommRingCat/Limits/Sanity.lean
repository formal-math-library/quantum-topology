import Canon.Topology.Category.TopCommRingCat.Limits
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Sheaves.SheafCondition.EqualizerProducts

namespace TopCommRingLimits.Sanity

open CategoryTheory Limits TopologicalSpace

/-- The family `j ↦ ℝ`, `j ∈ ℕ`, of topological rings.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.

Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
abbrev realFamily : ℕ → TopCommRingCat.{0} := fun _ => TopCommRingCat.of ℝ

/-- The diagonal `ℝ ⟶ ∏_ℕ ℝ`, obtained as the lift through the product fan of the identities.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.

Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
def diagonal : TopCommRingCat.of ℝ ⟶ (piFan realFamily).pt :=
  (piFanIsLimit realFamily).lift (Fan.mk (TopCommRingCat.of ℝ) fun _ => 𝟙 _)

/-- The product `∏_ℕ ℝ` carries the product topology, not the discrete one: `{0}` is not open,
since the lift `ℝ → ∏_ℕ ℝ` of the identities is continuous and `{0}` is not open in `ℝ`.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.

Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
theorem piFan_not_isOpen_singleton :
    ¬ IsOpen ({0} : Set (piFan realFamily).pt) := by
  intro h
  have hd : ∀ r : ℝ, ∀ j : ℕ, diagonal.1 r j = r := fun r j =>
    DFunLike.congr_fun (congrArg Subtype.val
      ((piFanIsLimit realFamily).fac (Fan.mk (TopCommRingCat.of ℝ) fun _ => 𝟙 _) ⟨j⟩)) r
  have hpre : (⇑diagonal.1) ⁻¹' ({0} : Set (piFan realFamily).pt) = {0} := by
    ext r
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h0
      have := hd r 0
      rw [h0] at this
      exact this.symm
    · intro h0
      subst h0
      exact map_zero diagonal.1
  have := h.preimage diagonal.2
  rw [hpre] at this
  exact not_isOpen_singleton (0 : ℝ) this

/-- Complex conjugation, as a map of topological rings `ℂ ⟶ ℂ`.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.

Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
noncomputable def conjHom : TopCommRingCat.of ℂ ⟶ TopCommRingCat.of ℂ :=
  ⟨starRingEnd ℂ, Complex.continuous_conj⟩

/-- The equalizer of `id` and complex conjugation is exactly the real line: the image of its
inclusion into `ℂ` is the image of `ℝ`.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.

Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
theorem range_equalizerFork_conj :
    Set.range ((equalizerFork (𝟙 _) conjHom).ι : _ → ℂ) = Set.range ((↑) : ℝ → ℂ) := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.1 x.2.symm
    exact ⟨r, hr.symm⟩
  · rintro ⟨r, rfl⟩
    exact ⟨⟨(r : ℂ), (Complex.conj_ofReal r).symm⟩, rfl⟩

/-- The imaginary unit is not in the equalizer of `id` and conjugation.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.

Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
theorem I_not_mem_equalizerFork_conj :
    Complex.I ∉ Set.range ((equalizerFork (𝟙 _) conjHom).ι : _ → ℂ) := by
  rw [range_equalizerFork_conj]
  rintro ⟨r, hr⟩
  have := congrArg Complex.im hr
  simp at this

/-- The map `ℝ ⟶ ℂ`, as a fork of `id` and conjugation.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.

Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
noncomputable def realFork : Fork (𝟙 (TopCommRingCat.of ℂ)) conjHom :=
  Fork.ofι (P := TopCommRingCat.of ℝ) ⟨Complex.ofRealHom, Complex.continuous_ofReal⟩
    (Subtype.ext (RingHom.ext fun r => (Complex.conj_ofReal r).symm))

/-- The equalizer of `id` and conjugation carries the subspace topology, not the discrete one:
`{0}` is not open in it, because the lift `ℝ → Eq` of `realFork` is continuous.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.

Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
theorem equalizerFork_conj_not_isOpen_singleton :
    ¬ IsOpen ({0} : Set (equalizerFork (𝟙 _) conjHom).pt) := by
  intro h
  let l := (equalizerForkIsLimit (𝟙 _) conjHom).lift realFork
  have hl : ∀ r : ℝ, (equalizerFork (𝟙 _) conjHom).ι.1 (l.1 r) = (r : ℂ) := fun r =>
    DFunLike.congr_fun (congrArg Subtype.val
      ((equalizerForkIsLimit (𝟙 _) conjHom).fac realFork WalkingParallelPair.zero)) r
  have hpre : (⇑l.1) ⁻¹' ({0} : Set (equalizerFork (𝟙 _) conjHom).pt) = {0} := by
    ext r
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h0
      have := hl r
      rw [h0, map_zero] at this
      exact Complex.ofReal_eq_zero.1 this.symm
    · intro h0
      subst h0
      exact map_zero l.1
  have := h.preimage l.2
  rw [hpre] at this
  exact not_isOpen_singleton (0 : ℝ) this

/-- The cone, in topological spaces, of the continuous maps `r ↦ r ^ (n + 1)` (not ring maps)
from `ℝ` to the factors of `∏_ℕ ℝ`.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.

Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
def powCone : Cone (Discrete.functor realFamily ⋙ forget₂ TopCommRingCat.{0} TopCat.{0}) where
  pt := TopCat.of ℝ
  π := Discrete.natTrans fun j =>
    TopCat.ofHom ⟨fun r : ℝ => r ^ (j.as + 1), continuous_pow _⟩

/-- Through the limit property of the underlying spaces, `r ↦ (r ^ (n + 1))ₙ` is continuous into
`∏_ℕ ℝ`; this fails for the box topology (at `r = 1`), so the product carries the product
topology and no finer one. The lift at `2` has `n`-th coordinate `2 ^ (n + 1)`.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.

Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
theorem continuous_powers :
    Continuous (fun r : ℝ => (fun n : ℕ => r ^ (n + 1) : (piFan realFamily).pt)) ∧
      ((forgetPiFanIsLimit realFamily).lift powCone (2 : ℝ) : ∀ _ : ℕ, ℝ) 2 = 8 := by
  have h : ∀ r : ℝ, ∀ n : ℕ,
      ((forgetPiFanIsLimit realFamily).lift powCone r : ∀ _ : ℕ, ℝ) n = r ^ (n + 1) :=
    fun r n => ConcreteCategory.congr_hom ((forgetPiFanIsLimit realFamily).fac powCone ⟨n⟩) r
  refine ⟨?_, by rw [h]; norm_num⟩
  have hc := ((forgetPiFanIsLimit realFamily).lift powCone).hom.continuous
  exact (continuous_congr fun r => funext fun n => h r n).1 hc

/-- The cone, in topological spaces, over `id, conj : ℂ ⇉ ℂ` of the continuous map
`r ↦ r ^ 2` from `ℝ` (not a ring map).
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.

Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
noncomputable def sqCone :
    Cone (parallelPair (𝟙 (TopCommRingCat.of ℂ)) conjHom ⋙ forget₂ TopCommRingCat.{0} TopCat.{0}) :=
  (Cone.postcompose (diagramIsoParallelPair _).inv).obj
    (Fork.ofι (TopCat.ofHom ⟨fun r : ℝ => ((r ^ 2 : ℝ) : ℂ),
      Complex.continuous_ofReal.comp (continuous_pow 2)⟩)
      (by ext r; exact (Complex.conj_ofReal _).symm))

/-- Through the limit property of the underlying spaces, the continuous map `r ↦ r ^ 2` lands in
the equalizer of `id` and conjugation; at `3` its value is `9`.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.

Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
theorem equalizer_lift_sq :
    (equalizerFork (𝟙 _) conjHom).ι.1
      ((forgetEqualizerForkIsLimit (𝟙 _) conjHom).lift sqCone (3 : ℝ)) = (9 : ℂ) := by
  have := ConcreteCategory.congr_hom
    ((forgetEqualizerForkIsLimit (𝟙 _) conjHom).fac sqCone WalkingParallelPair.zero) (3 : ℝ)
  refine this.trans ?_
  change (((3 : ℝ) ^ 2 : ℝ) : ℂ) = 9
  norm_num

/-- The terminal topological ring (a limit of the empty diagram) is the zero ring.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.

Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
theorem subsingleton_terminal : Subsingleton (⊤_ TopCommRingCat.{0} : TopCommRingCat.{0}) := by
  let T : TopCommRingCat.{0} := ⊤_ TopCommRingCat.{0}
  let fst : TopCommRingCat.of (T × T) ⟶ T := ⟨RingHom.fst T T, continuous_fst⟩
  let snd : TopCommRingCat.of (T × T) ⟶ T := ⟨RingHom.snd T T, continuous_snd⟩
  refine ⟨fun x y => ?_⟩
  have h : fst = snd := terminal.hom_ext _ _
  exact DFunLike.congr_fun (congrArg Subtype.val h) (x, y)

/-- The use on the page: for a presheaf of ind-topological rings on a space and an open cover,
the equalizer `⸣lim⸣ eq (∏ᵢ 𝒪(Uᵢ) ⇉ ∏ᵢⱼ 𝒪(Uᵢ ∩ Uⱼ))` exists.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.

Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
theorem hasEqualizer_cover {X : TopCat.{0}} (F : TopCat.Presheaf (Ind TopCommRingCat.{0}) X)
    {ι : Type} (U : ι → Opens X) :
    HasLimit (TopCat.Presheaf.SheafConditionEqualizerProducts.diagram F U) := by
  have := hasLimits_ind.{0}
  infer_instance

end TopCommRingLimits.Sanity
