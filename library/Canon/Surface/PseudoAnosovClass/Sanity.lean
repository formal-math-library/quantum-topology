/-
Tests for pseudo-Anosov mapping classes.
-/
import Canon.Surface.PseudoAnosovClass
import Canon.Surface.MeasuredFoliationPair.Sanity
import Canon.Lemmas.Surface.FlatTorusExample
import Canon.Lemmas.Surface.FlatCover.TorusIdentity
import Mathlib.GroupTheory.OrderOfElement

/-!
# Tests for `Surface.IsPseudoAnosovClass`

* On the torus the class of the matrix with rows `(2, 1)` and `(1, 1)` is pseudo-Anosov, with
  every translate of that map as a representative.
* Conjugates, inverses and positive powers of pseudo-Anosov classes are pseudo-Anosov.
* The identity class of the torus is not, whatever singular points the foliations may have, so
  no periodic class of the torus is: neither the quarter turn nor any other, and the class of the
  matrix has infinite order.  Nor is the class of a Dehn twist, reducible and of infinite order.
* No class is, when a puncture is an isolated point of the completion.
-/

namespace Surface.PseudoAnosovClassSanity

open Manifold Set Filter Complex FlatTorusExample MeasuredFoliationSanity
open scoped Manifold Topology

noncomputable section

/-- The class of the matrix. -/
def catMember :
    homeoGroup (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2)) :=
  member (FlatTorus.matrixDiffeo catMatrix) (FlatTorus.preserves_matrixDiffeo catMatrix)

/-- The class of the matrix is pseudo-Anosov. -/
theorem isPseudoAnosovClass_cat :
    IsPseudoAnosovClass (id : FlatTorus 2 → FlatTorus 2)
      (QuotientGroup.mk catMember : HomeoMod (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2))) :=
  ⟨⟨1, 0, isPuncturedSurface_torus⟩, catMember, rfl, isPseudoAnosovMap_catHomeo⟩

/-- A class with an isolated puncture is not pseudo-Anosov. -/
theorem not_isPseudoAnosovClass_isolated
    (f : HomeoMod (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2))) :
    ¬ IsPseudoAnosovClass (Sum.inl : FlatTorus 2 → FlatTorus 2 ⊕ Unit) f := by
  rintro ⟨-, φ, -, -, c, F, -, -⟩
  obtain ⟨p, h, -, -, hs, -, -⟩ := F.prongs (Sum.inr ()) (Or.inr (by simp))
  have hopen : IsOpen ({Sum.inr ()} : Set (FlatTorus 2 ⊕ Unit)) := by
    simpa using isOpenMap_inr (X := FlatTorus 2) _ (isOpen_discrete ({()} : Set Unit))
  have := h.isOpen_image_of_subset_source hopen (by simpa using hs)
  rw [image_singleton] at this
  exact not_isOpen_singleton _ this

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar]

/-- Stretch maps of one pair compose, and their factors multiply. -/
theorem isStretchedBy_trans {ι : S → Sbar} {F : TransverseMeasuredFoliations ι} {φ ψ : S ≃ₜ S}
    {c d : ℝ} (hφ : F.IsStretchedBy φ c) (hψ : F.IsStretchedBy ψ d) :
    F.IsStretchedBy (φ.trans ψ) (c * d) := by
  refine ⟨?_, fun e he e'' he'' x hx hx'' => ?_⟩
  · show (ψ ∘ φ) '' F.singular = F.singular
    rw [image_comp, hφ.1, hψ.1]
  have hns : φ x ∉ F.singular := fun h => by
    obtain ⟨y, hy, hyx⟩ := hφ.1.symm.subset h
    exact disjoint_left.1 (F.disjoint_singular e he) hx (φ.injective hyx ▸ hy)
  obtain ⟨e', he', hx'⟩ := F.exists_chart _ hns
  obtain ⟨σ, τ, a, b, h1⟩ := hφ.2 e he e' he' x hx hx'
  obtain ⟨σ', τ', a', b', h2⟩ := hψ.2 e' he' e'' he'' _ hx' hx''
  refine ⟨σ' * σ, τ' * τ, (σ' : ℤ) * d * a + a', (τ' : ℤ) * d⁻¹ * b + b', ?_⟩
  filter_upwards [h1, φ.continuous.continuousAt.eventually h2] with w u v
  simp only [Homeomorph.trans_apply, v.1, v.2, u.1, u.2, Units.val_mul, Int.cast_mul, mul_inv]
  constructor <;> ring

/-- Positive powers of a pseudo-Anosov homeomorphism are pseudo-Anosov. -/
theorem isPseudoAnosovMap_pow {ι : S → Sbar} {φ : S ≃ₜ S} (h : IsPseudoAnosovMap ι φ) {n : ℕ}
    (hn : 0 < n) : IsPseudoAnosovMap ι (φ ^ n) := by
  obtain ⟨hS, c, F, hc, hφ⟩ := h
  refine ⟨hS, c ^ n, F, one_lt_pow₀ hc hn.ne', ?_⟩
  induction n, hn using Nat.le_induction with
  | base => simpa using hφ
  | succ n _ ih =>
    rw [pow_succ, pow_succ]
    have := isStretchedBy_trans hφ ih
    rwa [mul_comm] at this

/-- A homeomorphism of the surface carries a pair of measured foliations to another. -/
def pushForward (F : TransverseMeasuredFoliations (id : S → S)) (g : S ≃ₜ S) :
    TransverseMeasuredFoliations (id : S → S) where
  t2Space := F.t2Space
  isOpenEmbedding := F.isOpenEmbedding
  finite_punctures := F.finite_punctures
  singular := g '' F.singular
  charts := g.symm.toOpenPartialHomeomorph.trans '' F.charts
  finite_singular := F.finite_singular.image g
  disjoint_singular := by
    rintro _ ⟨e, he, rfl⟩
    refine disjoint_left.2 fun x hx ⟨y, hy, hyx⟩ => disjoint_left.1 (F.disjoint_singular e he) ?_ hy
    simpa [← hyx] using hx
  exists_chart x hx := by
    obtain ⟨e, he, hxe⟩ := F.exists_chart (g.symm x) fun h => hx ⟨_, h, g.apply_symm_apply x⟩
    exact ⟨_, mem_image_of_mem _ he, by simpa using hxe⟩
  compatible := by
    rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩ x hx
    obtain ⟨σ, c, h⟩ := F.compatible e he e' he' (g.symm x) (by simpa using hx)
    exact ⟨σ, c, (g.symm.continuous.continuousAt.eventually h).mono fun w hw => by simpa using hw⟩
  prongs q hq := by
    rcases hq with ⟨_, ⟨y, hy, rfl⟩, rfl⟩ | hq
    · obtain ⟨p, h, hp, hp3, hs, h0, hev⟩ := F.prongs y (Or.inl ⟨y, hy, rfl⟩)
      refine ⟨p, g.symm.toOpenPartialHomeomorph.trans h, hp, fun _ => hp3 ⟨y, hy, rfl⟩,
        by simpa using hs, by simpa using h0, ?_⟩
      rintro _ ⟨e, he, rfl⟩ x hx hxh
      obtain ⟨a, ha⟩ := hev e he (g.symm x) (by simpa using hx) (by simpa using hxh)
      exact ⟨a, (g.symm.continuous.continuousAt.eventually ha).mono fun w hw => by simpa using hw⟩
    · exact absurd (mem_range_self q) hq

/-- The conjugate of a pseudo-Anosov homeomorphism is pseudo-Anosov. -/
theorem isPseudoAnosovMap_conj {φ : S ≃ₜ S} (h : IsPseudoAnosovMap (id : S → S) φ) (g : S ≃ₜ S) :
    IsPseudoAnosovMap (id : S → S) (g * φ * g⁻¹) := by
  obtain ⟨hS, c, F, hc, h1, h2⟩ := h
  refine ⟨hS, c, pushForward F g, hc, ?_, ?_⟩
  · show (fun x => g (φ (g.symm x))) '' (g '' F.singular) = g '' F.singular
    conv_rhs => rw [← h1]
    simp only [image_image, g.symm_apply_apply]
  · rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩ x hx hx'
    obtain ⟨σ, τ, a, b, hev⟩ := h2 e he e' he' (g.symm x) (by simpa using hx)
      (by simpa using hx')
    exact ⟨σ, τ, a, b,
      (g.symm.continuous.continuousAt.eventually hev).mono fun w hw => by simpa using hw⟩

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S]
  {o : Manifold.Orientation (𝓡 2) S}

/-- Conjugates of pseudo-Anosov classes are pseudo-Anosov. -/
theorem isPseudoAnosovClass_conj {f : HomeoMod o (∅ : Set S)}
    (hf : IsPseudoAnosovClass (id : S → S) f) (g : HomeoMod o (∅ : Set S)) :
    IsPseudoAnosovClass (id : S → S) (g * f * g⁻¹) := by
  obtain ⟨hS, φ, rfl, hφ⟩ := hf
  obtain ⟨ψ, rfl⟩ := QuotientGroup.mk_surjective g
  exact ⟨hS, ψ * φ * ψ⁻¹, rfl, isPseudoAnosovMap_conj hφ ψ.1⟩

/-- Inverses of pseudo-Anosov classes are pseudo-Anosov. -/
theorem isPseudoAnosovClass_inv {ι : S → Sbar} {f : HomeoMod o (∅ : Set S)}
    (hf : IsPseudoAnosovClass ι f) : IsPseudoAnosovClass ι f⁻¹ := by
  obtain ⟨hS, φ, rfl, hφ⟩ := hf
  exact ⟨hS, φ⁻¹, rfl, isPseudoAnosovMap_symm hφ⟩

/-- Positive powers of pseudo-Anosov classes are pseudo-Anosov. -/
theorem isPseudoAnosovClass_pow {ι : S → Sbar} {f : HomeoMod o (∅ : Set S)}
    (hf : IsPseudoAnosovClass ι f) {n : ℕ} (hn : 0 < n) : IsPseudoAnosovClass ι (f ^ n) := by
  obtain ⟨hS, φ, rfl, hφ⟩ := hf
  refine ⟨hS, φ ^ n, rfl, ?_⟩
  rw [Subgroup.coe_pow]
  exact isPseudoAnosovMap_pow hφ hn

/-! ### The torus -/

/-- The identity class of the torus is not pseudo-Anosov. -/
theorem not_isPseudoAnosovClass_one :
    ¬ IsPseudoAnosovClass (id : FlatTorus 2 → FlatTorus 2)
      (1 : HomeoMod (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2))) := by
  rintro ⟨-, φ, hφ1, hφ⟩
  obtain ⟨G, h0, h1, -⟩ := Homeomorph.isotopicThrough_iff.1
    (Homeomorph.mem_isotopicToOne.1 ((QuotientGroup.eq_one_iff _).1 hφ1)).symm
  refine not_isPseudoAnosovMap_torus_of_homotopy φ.1 0 G (fun y => ?_) h1 hφ
  rw [h0, show planeShear ((0 : ℤ) : ℝ) y = y by ext i; fin_cases i <;> simp [planeShear]]
  rfl

/-- The matrix with rows `(1, 1)` and `(0, 1)`. -/
def shearMatrix : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩

/-- The Dehn twist along the meridian, as a linear map. -/
def twist : homeoGroup (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2)) :=
  member (FlatTorus.matrixDiffeo shearMatrix) (FlatTorus.preserves_matrixDiffeo shearMatrix)

/-- The class of a Dehn twist, reducible and of infinite order, is not pseudo-Anosov. -/
theorem not_isPseudoAnosovClass_twist :
    ¬ IsPseudoAnosovClass (id : FlatTorus 2 → FlatTorus 2)
      (QuotientGroup.mk twist : HomeoMod (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2))) := by
  rintro ⟨-, φ, hφ1, hφ⟩
  obtain ⟨G, h0, h1, -⟩ := Homeomorph.isotopicThrough_iff.1 (HomeoMod.mk_eq_mk_iff.1 hφ1).symm
  refine not_isPseudoAnosovMap_torus_of_homotopy φ.1 1 G (fun y => ?_) h1 hφ
  rw [h0]
  show FlatTorus.matrixMap shearMatrix.1 (FlatTorus.proj y) = _
  rw [FlatTorus.matrixMap_proj]
  refine congrArg FlatTorus.proj ?_
  ext i
  rw [FlatTorus.latticeMap_apply]
  fin_cases i <;> simp [shearMatrix, planeShear, Fin.sum_univ_two]

/-- The twist fixes the meridian: its class is reducible. -/
theorem twist_image_meridian : twist.1 '' meridian = meridian := by
  have hv : ∀ p : FlatTorus 2, twist.1 p 1 = p 1 := fun p =>
    show ∑ j, shearMatrix.1 1 j • p j = _ by simp [shearMatrix, Fin.sum_univ_two]
  ext q
  refine ⟨fun ⟨p, hp, e⟩ => mem_meridian.2 (by rw [← e, hv, mem_meridian.1 hp]), fun hq => ?_⟩
  obtain ⟨p, rfl⟩ := twist.1.surjective q
  exact ⟨p, mem_meridian.2 (by rw [← hv p, mem_meridian.1 hq]), rfl⟩

/-- No periodic class of the torus is pseudo-Anosov. -/
theorem not_isPseudoAnosovClass_of_isOfFinOrder
    {f : HomeoMod (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2))} (hf : IsOfFinOrder f) :
    ¬ IsPseudoAnosovClass (id : FlatTorus 2 → FlatTorus 2) f := fun h => by
  obtain ⟨n, hn, e⟩ := isOfFinOrder_iff_pow_eq_one.1 hf
  exact not_isPseudoAnosovClass_one (e ▸ isPseudoAnosovClass_pow h hn)

/-- The class of the quarter turn is not pseudo-Anosov. -/
theorem not_isPseudoAnosovClass_quarterTurn :
    ¬ IsPseudoAnosovClass (id : FlatTorus 2 → FlatTorus 2)
      (QuotientGroup.mk quarterTurn :
        HomeoMod (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2))) := by
  refine not_isPseudoAnosovClass_of_isOfFinOrder
    (isOfFinOrder_iff_pow_eq_one.2 ⟨4, by norm_num, ?_⟩)
  rw [← QuotientGroup.mk_pow, show quarterTurn ^ 4 = 1 from ?_, QuotientGroup.mk_one]
  have hq : ∀ p : FlatTorus 2, quarterTurn.1 p 0 = -(p 1) ∧ quarterTurn.1 p 1 = p 0 := fun p =>
    ⟨show ∑ j, quarterMatrix.1 0 j • p j = _ by simp [quarterMatrix, Fin.sum_univ_two],
      show ∑ j, quarterMatrix.1 1 j • p j = _ by simp [quarterMatrix, Fin.sum_univ_two]⟩
  refine Subtype.ext (Homeomorph.ext fun p => funext fun i => ?_)
  show quarterTurn.1 (quarterTurn.1 (quarterTurn.1 (quarterTurn.1 p))) i = p i
  fin_cases i <;> simp [hq]

/-- The class of the matrix has infinite order. -/
theorem not_isOfFinOrder_cat :
    ¬ IsOfFinOrder (QuotientGroup.mk catMember :
      HomeoMod (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2))) := fun h =>
  not_isPseudoAnosovClass_of_isOfFinOrder h isPseudoAnosovClass_cat

end

end Surface.PseudoAnosovClassSanity
