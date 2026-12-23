import Canon.Lemmas.Skein.TorusCurvesStacked
import Canon.Skein.Algebra.Kauffman
import Canon.Skein.Algebra.Kauffman.Widening.OfSkeinModuleSurjective
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.Norm
import Mathlib.LinearAlgebra.FreeAlgebra

noncomputable section

open Set LaurentPolynomial
open scoped Manifold ContDiff

namespace Kauffman

theorem crossingRibbon_nonempty : crossingRibbon.Nonempty :=
  ⟨⟨(0, 0, 1 / 2), by constructor <;> simp only [Prod.le_def] <;> norm_num⟩,
    Or.inl ⟨by norm_num, by norm_num⟩⟩

theorem aSmoothingRibbon_nonempty : aSmoothingRibbon.Nonempty :=
  ⟨⟨(1 / 2, 0, 0), by constructor <;> simp only [Prod.le_def] <;> norm_num⟩,
    rfl, by norm_num, by norm_num, by norm_num⟩

theorem bSmoothingRibbon_nonempty : bSmoothingRibbon.Nonempty :=
  ⟨⟨(0, 1 / 2, 0), by constructor <;> simp only [Prod.le_def] <;> norm_num⟩,
    rfl, Or.inl (by norm_num)⟩

theorem unknotRibbon_nonempty : unknotRibbon.Nonempty :=
  ⟨⟨(1 / 2, 0, 0), by constructor <;> simp only [Prod.le_def] <;> norm_num⟩,
    rfl, by norm_num, by norm_num⟩

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {𝓝 : ModelWithCorners ℝ E H}
  (F : Type*) [TopologicalSpace F] [ChartedSpace H F] [IsManifold 𝓝 ∞ F]
  [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)]
  (o : ManifoldOrientation (𝓝.prod 𝓘(ℝ, ℝ)) (F × Set.Ioo (-1 : ℝ) 1)) (R : Type*)
  [CommRing R] (A : Rˣ)

/-- Every Kauffman relation through `o`, specialised at `A`, is zero in `K_A(F)`.
Catalogue: qt-def-kauffman-bracket-skein-algebra. -/
theorem skeinAlgebra_relation_eq_zero {x : FramedLinkClass (F × Ioo (-1 : ℝ) 1) →₀ ℤ[T;T⁻¹]}
    (hx : x ∈ skeinRelations (F × Ioo (-1 : ℝ) 1) o) :
    RingQuot.mkAlgHom R (stackRel F o R A) (Finsupp.linearCombination R (FreeAlgebra.ι R)
      (Finsupp.mapRange (eval₂ (Int.castRingHom R) A) (map_zero _) x)) = 0 :=
  (RingQuot.mkAlgHom_rel R (s := stackRel F o R A)
    (Or.inr (Or.inr ⟨_, Submodule.subset_span ⟨x, hx, rfl⟩, rfl, rfl⟩))).trans (map_zero _)

/-- The empty link is the unit of `K_A(F)`: `[∅] = 1`.
Catalogue: qt-def-kauffman-bracket-skein-algebra. -/
theorem skeinAlgebra_of_empty :
    SkeinAlgebra.of F o R A (FramedLink.empty (F × Ioo (-1 : ℝ) 1)) = 1 :=
  (RingQuot.mkAlgHom_rel R (s := stackRel F o R A) (Or.inr (Or.inl ⟨_, eq_empty_of_forall_notMem
    fun _ ⟨k, _⟩ => Empty.elim k, rfl, rfl⟩))).trans (map_one _)

/-- A trivial circle split off `L` by a chart of `o` multiplies `[L]` by `-(A² + A⁻²)`.
Catalogue: qt-def-kauffman-bracket-skein-algebra. -/
theorem skeinAlgebra_of_union_unknot {β : C(SkeinCube, F × Ioo (-1 : ℝ) 1)}
    (hβ : β ∈ SkeinCube.orientedCharts o)
    (L L' : FramedLink (F × Ioo (-1 : ℝ) 1)) (hd : Disjoint (range β) L.ribbon)
    (hL' : L'.ribbon = L.ribbon ∪ β '' unknotRibbon) :
    SkeinAlgebra.of F o R A L' = -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) • SkeinAlgebra.of F o R A L := by
  have h := skeinAlgebra_relation_eq_zero F o R A (Or.inr ⟨β, hβ, L, L', hd, hL', rfl⟩)
  have hv : eval₂ (Int.castRingHom R) A (T 2 + T (-2)) = (A : R) ^ 2 + (↑A⁻¹ : R) ^ 2 := by
    rw [map_add, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, eval₂_T_n, eval₂_T_neg_n]
  rw [Finsupp.mapRange_add', Finsupp.mapRange_single, Finsupp.mapRange_single, hv, map_one,
    map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single, map_add,
    map_smul, map_smul, one_smul] at h
  exact (eq_neg_of_add_eq_zero_left h).trans
    (neg_smul ((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) (SkeinAlgebra.of F o R A L)).symm

/-- A trivial circle `O` alone is the scalar `-(A² + A⁻²)`: `[O] = -(A² + A⁻²)[∅]`.
Catalogue: qt-def-kauffman-bracket-skein-algebra. -/
theorem skeinAlgebra_of_unknot {β : C(SkeinCube, F × Ioo (-1 : ℝ) 1)}
    (hβ : β ∈ SkeinCube.orientedCharts o)
    (O : FramedLink (F × Ioo (-1 : ℝ) 1)) (hO : O.ribbon = β '' unknotRibbon) :
    SkeinAlgebra.of F o R A O = algebraMap R _ (-((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) := by
  have he : (FramedLink.empty (F × Ioo (-1 : ℝ) 1)).ribbon = ∅ :=
    eq_empty_of_forall_notMem fun _ ⟨k, _⟩ => Empty.elim k
  rw [skeinAlgebra_of_union_unknot F o R A hβ _ O (by rw [he]; exact disjoint_empty _)
    (by rw [he, empty_union, hO]), skeinAlgebra_of_empty, Algebra.algebraMap_eq_smul_one]

/-- A trivial circle stacked on a link multiplies it by `-(A² + A⁻²)`, on either side.
Catalogue: qt-def-kauffman-bracket-skein-algebra. -/
theorem skeinAlgebra_unknot_mul {β : C(SkeinCube, F × Ioo (-1 : ℝ) 1)}
    (hβ : β ∈ SkeinCube.orientedCharts o)
    (O L : FramedLink (F × Ioo (-1 : ℝ) 1)) (hO : O.ribbon = β '' unknotRibbon) :
    SkeinAlgebra.of F o R A O * SkeinAlgebra.of F o R A L =
        (-((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) • SkeinAlgebra.of F o R A L ∧
      Commute (SkeinAlgebra.of F o R A O) (SkeinAlgebra.of F o R A L) := by
  rw [skeinAlgebra_of_unknot F o R A hβ O hO]
  exact ⟨(Algebra.smul_def _ _).symm, Algebra.commutes _ _⟩

/-- The crossing relation is `[L] = A[L₀] + A⁻¹[L_∞]` with `L₀` the A-smoothing, not its mirror.
Catalogue: qt-def-kauffman-bracket-skein-algebra. -/
theorem skeinAlgebra_of_crossing {β : C(SkeinCube, F × Ioo (-1 : ℝ) 1)}
    (hβ : β ∈ SkeinCube.orientedCharts o)
    (L L₀ L₁ : FramedLink (F × Ioo (-1 : ℝ) 1))
    (h₀ : L₀.ribbon \ range β = L.ribbon \ range β) (h₁ : L₁.ribbon \ range β = L.ribbon \ range β)
    (hc : β ⁻¹' L.ribbon = crossingRibbon) (ha : β ⁻¹' L₀.ribbon = aSmoothingRibbon)
    (hb : β ⁻¹' L₁.ribbon = bSmoothingRibbon) (hf : IsFibredTriple β L L₀ L₁) :
    SkeinAlgebra.of F o R A L =
      (A : R) • SkeinAlgebra.of F o R A L₀ + (↑A⁻¹ : R) • SkeinAlgebra.of F o R A L₁ := by
  have h := skeinAlgebra_relation_eq_zero F o R A
    (Or.inl ⟨β, hβ, L, L₀, L₁, h₀, h₁, hc, ha, hb, hf, rfl⟩)
  simp only [Finsupp.mapRange_sub', Finsupp.mapRange_single, map_one, eval₂_T, zpow_one,
    zpow_neg_one, map_sub, Finsupp.linearCombination_single, map_smul, one_smul] at h
  rw [sub_sub, sub_eq_zero] at h
  exact h

/-- The product stacks its left factor on top: `[L₁][L₂] = [L₁ ∪ L₂]` for `L₁` in `F × (0,1)` and
`L₂` in `F × (-1,0)`.
Catalogue: qt-def-kauffman-bracket-skein-algebra. -/
theorem skeinAlgebra_of_mul_of (L₁ L₂ L : FramedLink (F × Ioo (-1 : ℝ) 1))
    (h₁ : ∀ p ∈ L₁.ribbon, 0 < (p.2 : ℝ)) (h₂ : ∀ p ∈ L₂.ribbon, (p.2 : ℝ) < 0)
    (h : L.ribbon = L₁.ribbon ∪ L₂.ribbon) :
    SkeinAlgebra.of F o R A L₁ * SkeinAlgebra.of F o R A L₂ = SkeinAlgebra.of F o R A L :=
  (map_mul _ _ _).symm.trans
    (RingQuot.mkAlgHom_rel R (s := stackRel F o R A) (Or.inl ⟨L₁, L₂, L, h₁, h₂, h, rfl, rfl⟩))

/-- The skein module of `F × (-1,1)` maps the class of the empty link to the unit of `K_A(F)`.
Catalogue: qt-def-kauffman-bracket-skein-algebra. -/
theorem skeinAlgebra_ofSkeinModule_empty :
    SkeinAlgebra.ofSkeinModule F o R A (Submodule.Quotient.mk
      (.single (Quot.mk _ (FramedLink.empty (F × Ioo (-1 : ℝ) 1))) 1)) = 1 := by
  rw [SkeinAlgebra.ofSkeinModule, Submodule.liftQ_apply, LinearMap.comp_apply,
    Finsupp.linearCombination_single, one_smul, AlgHom.toLinearMap_apply]
  exact skeinAlgebra_of_empty F o R A

/-- Isotopic framed links have one class. -/
theorem skeinAlgebra_of_eq_of_isotopic {L L' : FramedLink (F × Ioo (-1 : ℝ) 1)}
    (h : L.Isotopic L') : SkeinAlgebra.of F o R A L = SkeinAlgebra.of F o R A L' :=
  SkeinAlgebra.of_eq_of_isotopic F o R A h

/-- The class of a framed link in the algebra is the image of its class in the skein module. -/
theorem skeinAlgebra_ofSkeinModule_single (L : FramedLink (F × Ioo (-1 : ℝ) 1)) :
    SkeinAlgebra.ofSkeinModule F o R A (Submodule.Quotient.mk (.single (Quot.mk _ L) 1)) =
      SkeinAlgebra.of F o R A L :=
  SkeinAlgebra.ofSkeinModule_mk_single F o R A L

/-- The product of two classes of framed links is the class of a framed link. -/
theorem skeinAlgebra_exists_of_mul_of (L₁ L₂ : FramedLink (F × Ioo (-1 : ℝ) 1)) :
    ∃ L, SkeinAlgebra.of F o R A L₁ * SkeinAlgebra.of F o R A L₂ = SkeinAlgebra.of F o R A L :=
  SkeinAlgebra.exists_of_mul_of F o R A L₁ L₂

/-- The classes of framed links span the algebra. -/
theorem skeinAlgebra_ofSkeinModule_surjective :
    Function.Surjective (SkeinAlgebra.ofSkeinModule F o R A) :=
  SkeinAlgebra.ofSkeinModule_surjective F o R A

/-- An algebra map out of `K_A(F)` from a function of framed link classes which is `1` on empty
links, multiplicative for stacking and zero on the specialised Kauffman relations. -/
theorem exists_algHom_of_classFunction (f : FramedLinkClass (F × Ioo (-1 : ℝ) 1) → R)
    (hmul : ∀ L₁ L₂ L : FramedLink (F × Ioo (-1 : ℝ) 1), L.ribbon = L₁.ribbon ∪ L₂.ribbon →
      f (Quot.mk _ L₁) * f (Quot.mk _ L₂) = f (Quot.mk _ L))
    (hone : ∀ L : FramedLink (F × Ioo (-1 : ℝ) 1), L.ribbon = ∅ → f (Quot.mk _ L) = 1)
    (hrel : ∀ x ∈ skeinRelations (F × Ioo (-1 : ℝ) 1) o,
      Finsupp.linearCombination R f
        (Finsupp.mapRange (eval₂ (Int.castRingHom R) A) (map_zero _) x) = 0) :
    ∃ φ : SkeinAlgebra F o R A →ₐ[R] R,
      ∀ L, φ (SkeinAlgebra.of F o R A L) = f (Quot.mk _ L) := by
  have hlin : ∀ z : FramedLinkClass (F × Ioo (-1 : ℝ) 1) →₀ R,
      FreeAlgebra.lift R f (Finsupp.linearCombination R (FreeAlgebra.ι R) z) =
        Finsupp.linearCombination R f z := by
    intro z
    simp [Finsupp.linearCombination_apply, map_finsuppSum]
  have hf : ∀ ⦃x y⦄, stackRel F o R A x y →
      FreeAlgebra.lift R f x = FreeAlgebra.lift R f y := by
    rintro x y (⟨L₁, L₂, L, -, -, h, rfl, rfl⟩ | ⟨L, h, rfl, rfl⟩ | ⟨z, hz, rfl, rfl⟩)
    · simpa using hmul L₁ L₂ L h
    · simpa using hone L h
    · rw [hlin, map_zero]
      refine LinearMap.mem_ker.1 (Submodule.span_le.2 ?_ hz)
      rintro _ ⟨x, hx, rfl⟩
      exact hrel x hx
  exact ⟨RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R f, hf⟩, fun L => by
    simp [SkeinAlgebra.of]⟩

/-- If `A² - A + 1 = 0`, then `[L] ↦ 1` is a character of `K_A(F)`: then `A + A⁻¹ = 1` and the
loop value `-(A² + A⁻²)` is `1`. -/
theorem exists_character_const (hA : (A : R) ^ 2 - A + 1 = 0) :
    ∃ φ : SkeinAlgebra F o R A →ₐ[R] R, ∀ L, φ (SkeinAlgebra.of F o R A L) = 1 := by
  have hinv : (↑A⁻¹ : R) = 1 - A := by
    have h : (A : R) * (1 - A) = 1 := by linear_combination -hA
    exact (Units.inv_eq_of_mul_eq_one_right h)
  refine exists_algHom_of_classFunction F o R A (fun _ => 1) (fun _ _ _ _ => one_mul 1)
    (fun _ _ => rfl) fun x hx => ?_
  rcases hx with ⟨β, -, L, L₀, L₁, -, -, -, -, -, -, rfl⟩ | ⟨β, -, L, L', -, -, rfl⟩
  · simp only [Finsupp.mapRange_sub', Finsupp.mapRange_single, map_one, eval₂_T, zpow_one,
      zpow_neg_one, map_sub, Finsupp.linearCombination_single, smul_eq_mul, mul_one]
    rw [hinv]
    ring
  · have hv : eval₂ (Int.castRingHom R) A (T 2 + T (-2)) = (A : R) ^ 2 + (↑A⁻¹ : R) ^ 2 := by
      rw [map_add, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, eval₂_T_n, eval₂_T_neg_n]
    simp only [Finsupp.mapRange_add', Finsupp.mapRange_single, hv, map_one, map_add,
      Finsupp.linearCombination_single, smul_eq_mul, mul_one]
    rw [hinv]
    linear_combination 2 * hA

/-- No framed link is zero in `K_A(F)` when `A² - A + 1 = 0`: the algebra is not zero. -/
theorem skeinAlgebra_of_ne_zero [Nontrivial R] (hA : (A : R) ^ 2 - A + 1 = 0)
    (L : FramedLink (F × Ioo (-1 : ℝ) 1)) : SkeinAlgebra.of F o R A L ≠ 0 := by
  obtain ⟨φ, hφ⟩ := exists_character_const F o R A hA
  intro h
  simpa [h] using hφ L

/-- At `A = 1` in characteristic two, where the loop value is `0`, the function which is `1` on
the empty link and `0` on every other is a character. So a link whose class is the unit of
`K_1(F)` is empty. -/
theorem skeinAlgebra_of_eq_one_iff (L : FramedLink (F × Ioo (-1 : ℝ) 1)) :
    SkeinAlgebra.of F o (ZMod 2) 1 L = 1 ↔ L.ribbon = ∅ := by
  classical
  let f : FramedLinkClass (F × Ioo (-1 : ℝ) 1) → ZMod 2 :=
    Quot.lift (fun L => if L.ribbon = ∅ then 1 else 0) fun K K' ⟨φ, _, h⟩ => by
      simp only [← h, image_eq_empty]
  have hpic : ∀ {β : C(SkeinCube, F × Ioo (-1 : ℝ) 1)} {K : FramedLink (F × Ioo (-1 : ℝ) 1)}
      {S : Set SkeinCube}, β ⁻¹' K.ribbon = S → S.Nonempty → f (Quot.mk _ K) = 0 := by
    rintro β K S rfl ⟨p, hp⟩
    exact if_neg (Set.nonempty_iff_ne_empty.1 (⟨β p, hp⟩ : K.ribbon.Nonempty))
  obtain ⟨φ, hφ⟩ := exists_algHom_of_classFunction F o (ZMod 2) 1 f
    (fun L₁ L₂ L h => by
      change (if L₁.ribbon = ∅ then (1 : ZMod 2) else 0) * (if L₂.ribbon = ∅ then 1 else 0) =
        if L.ribbon = ∅ then 1 else 0
      by_cases h₁ : L₁.ribbon = ∅ <;> simp [h, h₁])
    (fun L h => if_pos h)
    (fun x hx => by
      rcases hx with ⟨β, -, L, L₀, L₁, -, -, hc, ha, hb, -, rfl⟩ | ⟨β, -, L, L', -, h, rfl⟩
      · simp [hpic hc crossingRibbon_nonempty, hpic ha aSmoothingRibbon_nonempty,
          hpic hb bSmoothingRibbon_nonempty, Finsupp.mapRange_sub', Finsupp.mapRange_single]
      · have h' : f (Quot.mk _ L') = 0 := if_neg (Set.nonempty_iff_ne_empty.1
          ((unknotRibbon_nonempty.image β).mono (h ▸ subset_union_right)))
        simp [h', Finsupp.mapRange_add', Finsupp.mapRange_single, CharTwo.add_self_eq_zero])
  refine ⟨fun h => ?_, fun h => (RingQuot.mkAlgHom_rel (ZMod 2)
    (s := stackRel F o (ZMod 2) 1) (Or.inr (Or.inl ⟨L, h, rfl, rfl⟩))).trans (map_one _)⟩
  have h₂ := hφ L
  rw [h, map_one] at h₂
  by_contra hne
  exact one_ne_zero (h₂.trans (if_neg hne))

section Plane

/-- A planar round band at height zero in the thickened plane. -/
def planarAnnulus : FramedLink (ℂ × Ioo (-1 : ℝ) 1) where
  ι := Unit
  toFun _ := ⟨fun x => (((2 + (x.2.1 : ℝ) : ℝ) : ℂ) * (x.1 : ℂ),
    ⟨((x.2.2 : ℝ) - 1 / 2), by constructor <;> linarith [x.2.2.2.1, x.2.2.2.2]⟩), by fun_prop⟩
  injective := by
    rintro ⟨⟨⟩, θ, s, u⟩ ⟨⟨⟩, θ', s', u'⟩ h
    obtain ⟨hc, hu⟩ := Prod.mk.inj h
    replace hc : ((2 + (s : ℝ) : ℝ) : ℂ) * (θ : ℂ) = ((2 + (s' : ℝ) : ℝ) : ℂ) * (θ' : ℂ) := hc
    replace hu : (u : ℝ) = u' := sub_left_inj.1 (congrArg Subtype.val hu)
    have hs0 : (0 : ℝ) ≤ s := s.2.1
    have hs0' : (0 : ℝ) ≤ s' := s'.2.1
    have hn := congrArg (‖·‖) hc
    simp only [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real] at hn
    rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)] at hn
    obtain rfl : s = s' := Subtype.ext (by linarith)
    obtain rfl : θ = θ' :=
      Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by linarith)) hc)
    obtain rfl : u = u' := Subtype.ext hu
    rfl

instance : Fact (Module.finrank ℝ ℂ = 2) := ⟨Complex.finrank_real_complex⟩

/-- The thickened plane, oriented in its one chart. -/
def planeOrientation : ManifoldOrientation (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (ℂ × Ioo (-1 : ℝ) 1) :=
  ManifoldOrientation.ofSingleChart (fun _ _ => rfl) (Module.finBasis ℝ (ℂ × ℝ)).orientation

/-- In the plane the empty link and a planar circle have different classes: at `A = 1` over
`ZMod 2` the circle is not the unit, and at `A = -1` over `ZMod 3` it is not zero. -/
theorem skeinAlgebra_plane_annulus :
    SkeinAlgebra.of ℂ planeOrientation (ZMod 2) 1 planarAnnulus ≠ 1 ∧
      SkeinAlgebra.of ℂ planeOrientation (ZMod 3) (-1) planarAnnulus ≠ 0 :=
  ⟨fun h => (Set.nonempty_iff_ne_empty.1
        (⟨_, (), 1, 0, rfl⟩ : planarAnnulus.ribbon.Nonempty))
      ((skeinAlgebra_of_eq_one_iff ℂ planeOrientation planarAnnulus).1 h),
    @skeinAlgebra_of_ne_zero _ _ _ _ _ _ _ ℂ _ _ _ _ _ planeOrientation (ZMod 3) _ (-1) _
      (by decide) planarAnnulus⟩

/-- For every orientation of the thickened plane the algebra at `A = -1` over `ZMod 3` is not
zero, both maps send the empty link to the unit, and no link goes to zero. -/
theorem skeinAlgebra_plane (o : ManifoldOrientation (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ))
    (ℂ × Ioo (-1 : ℝ) 1)) :
    (1 : SkeinAlgebra ℂ o (ZMod 3) (-1)) ≠ 0 ∧
      SkeinAlgebra.of ℂ o (ZMod 3) (-1) (FramedLink.empty _) = 1 ∧
      SkeinAlgebra.ofSkeinModule ℂ o (ZMod 3) (-1) (Submodule.Quotient.mk
        (.single (Quot.mk _ (FramedLink.empty (ℂ × Ioo (-1 : ℝ) 1))) 1)) = 1 ∧
      ∀ L, SkeinAlgebra.of ℂ o (ZMod 3) (-1) L ≠ 0 :=
  have h := skeinAlgebra_of_ne_zero ℂ o (ZMod 3) (-1) (by decide)
  ⟨skeinAlgebra_of_empty ℂ o (ZMod 3) (-1) ▸ h _, skeinAlgebra_of_empty ℂ o (ZMod 3) (-1),
    skeinAlgebra_ofSkeinModule_empty ℂ o (ZMod 3) (-1), h⟩

/-- In a thickened plane a link which is not empty is not the unit at `A = 1` over `ZMod 2`. -/
theorem skeinAlgebra_plane_ne_one (o : ManifoldOrientation (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ))
    (ℂ × Ioo (-1 : ℝ) 1)) (L : FramedLink (ℂ × Ioo (-1 : ℝ) 1)) (hL : L.ribbon.Nonempty) :
    SkeinAlgebra.of ℂ o (ZMod 2) 1 L ≠ 1 := fun h =>
  Set.nonempty_iff_ne_empty.1 hL ((skeinAlgebra_of_eq_one_iff ℂ o L).1 h)

end Plane

section Torus

open TorusCurves

instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 2) :=
  ⟨by rw [Module.finrank_prod, finrank_euclideanSpace_fin]⟩

variable (R : Type*) [CommRing R] (A : Rˣ)
  (o : ManifoldOrientation (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × Ioo (-1 : ℝ) 1))

/-- Products of two generators of a free algebra are equal only if the generators are. -/
theorem ι_mul_ι_injective {X : Type*} [Nontrivial R] {a b a' b' : X}
    (h : FreeAlgebra.ι R a * FreeAlgebra.ι R b = FreeAlgebra.ι R a' * FreeAlgebra.ι R b') :
    a = a' ∧ b = b' := by
  have h1 := congrArg (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := R)) h
  have h2 : ∀ x : X, FreeAlgebra.equivMonoidAlgebraFreeMonoid (FreeAlgebra.ι R x) =
      MonoidAlgebra.of R _ (FreeMonoid.of x) := fun x => by
    simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid]
  rw [map_mul, map_mul, h2, h2, h2, h2, ← map_mul, ← map_mul] at h1
  have h3 := congrArg FreeMonoid.toList (MonoidAlgebra.of_injective h1)
  simpa using h3

/-- On the torus the first coordinate curve times the second is the class of the two curves with
the first above the second. -/
theorem skeinAlgebra_torus_mul :
    SkeinAlgebra.of (Circle × Circle) o R A (curve false true) *
        SkeinAlgebra.of (Circle × Circle) o R A (curve true false) =
      SkeinAlgebra.of (Circle × Circle) o R A (curves true) :=
  (map_mul _ _ _).symm.trans (RingQuot.mkAlgHom_rel R (s := stackRel (Circle × Circle) o R A)
    (Or.inl ⟨_, _, _, fun p hp => by rw [height_of_mem_ribbon hp]; norm_num [height],
      fun p hp => by rw [height_of_mem_ribbon hp]; norm_num [height], ribbon_curves true, rfl, rfl⟩))

/-- The order of the factors matters: no relation makes the first coordinate curve times the second
the class of the two curves with the second above the first. -/
theorem not_stackRel_torus [Nontrivial R] (up down : Bool) :
    ¬ stackRel (Circle × Circle) o R A
      (FreeAlgebra.ι R (Quot.mk _ (curve false up)) * FreeAlgebra.ι R (Quot.mk _ (curve true down)))
      (FreeAlgebra.ι R (Quot.mk _ (curves false))) := by
  rintro (⟨L₁, L₂, L, h₁, h₂, h, hx, hy⟩ | ⟨L, -, -, hy⟩ | ⟨z, -, -, hy⟩)
  · obtain ⟨h3, h4⟩ := ι_mul_ι_injective R hx
    exact not_isotopic_curves h₁ h₂ h (mk_eq_mk_iff.1 h3) (mk_eq_mk_iff.1 h4)
      (mk_eq_mk_iff.1 (FreeAlgebra.ι_injective hy))
  · exact FreeAlgebra.ι_ne_one _ hy
  · exact FreeAlgebra.ι_ne_zero _ hy

end Torus

end Kauffman
