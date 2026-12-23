import Canon.Lemmas.ComplementaryLemmas.BettiSheaf.ConstantComplex
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.Integral
import Canon.Lemmas.MicrolocalSheaf.Manifold.ConstantSheafMicroSupport
import Canon.MainEquivalence.PointValues.Sanity
import Canon.RepresentationTheory.GeometricLanglands.Betti.Automorphic

/-!
# Tests for the Betti automorphic category

For a connected reductive group the constant sheaves on `Bun_G` lie in the automorphic category.
Nilpotent covectors come from covectors of `Bun_G`: where the bundle does not change there is none
but zero.

For a point in place of the `G`-variety, the loop space modulo the arc group carries the constant
sheaves of finite rank. On the loop space of the affine line constant sheaves are not constructible,
as the orders of the poles of Laurent series are not bounded.
-/

namespace ComplementaryLemmas.AutomorphicSanity

open AlgebraicGeometry CategoryTheory ClassicalLanglands DerivedGeometry HopfAlgebra
  LanglandsStatement Limits MonoidalCategory Opposite SatakeTheory.MainEquivalence StatementNotions
open DerivedGeometry.ClassicalPrestack
open SatakeTheory.MainEquivalence.PointValuesSanity (isNilpotentAt_zeroCovector zeroCovector)
open scoped ContDiff Manifold

universe w w'

section Curve

variable {C : Over (Spec (.of ℂ))} [IsSmoothProjectiveCurve C.hom]
  {H : Type} [CommRing H] [HopfAlgebra ℂ H] [Algebra.FiniteType ℂ H]

/-- **Nilpotent covectors come from `Bun_G`**: where the bundle does not change there is none but
zero. -/
theorem snd_eq_zero_of_isNilpotentCovector {a : BunPoint C (hopfGroup ℂ H)} {n : ℕ} {M : Type 1}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (y : analyticPoints ((algSpec (.of ℂ)).obj (op a.algebra)))
    {p : Manifold.CotangentBundle (𝓡 n) M} (hp : IsNilpotentCovector (fun _ : M => y) p) :
    p.snd = 0 := by
  obtain ⟨T, g, ξ, -, -, h⟩ := hp
  refine ContinuousLinearMap.ext fun v => ?_
  refine (h v 0 fun f => ?_).trans (congrArg Complex.re (map_zero (ξ.toFun g)))
  exact (congrArg (fun L : TangentSpace (𝓡 n) p.proj →L[ℝ] ℂ => L v) (mvfderiv_const _)).symm

omit [IsSmoothProjectiveCurve C.hom] [Algebra.FiniteType ℂ H] in
/-- Every complex point of a family of bundles is a bundle. -/
theorem exists_hom_point {a : BunPoint C (hopfGroup ℂ H)}
    (x : analyticPoints ((algSpec (.of ℂ)).obj (op a.algebra))) :
    ∃ (T : SchemeTorsor (hopfGroup ℂ H) (C ⊗ (algSpec (.of ℂ)).obj (op (.of ℂ ℂ))))
      (g : a ⟶ ⟨.of ℂ ℂ, T⟩), x.1 = ((algSpec (.of ℂ)).map g.map.op).left := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨f, rfl⟩ := Spec.map_surjective x
  let φ : a.algebra ⟶ CommAlgCat.of ℂ ℂ := CommAlgCat.ofHom
    { f.hom with
      commutes' := fun c => ConcreteCategory.congr_hom
        (Spec.map_injective ((Spec.map_comp _ _).trans hx) :
          CommRingCat.ofHom (algebraMap ℂ a.algebra) ≫ f = _) c }
  exact ⟨a.torsor.pullback (C ◁ (algSpec (.of ℂ)).map φ.op), ⟨φ, .ofPullback _ _⟩, rfl⟩

variable [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive ℂ H) (C) (e : Type) [Field e]
  [HasDerivedCategory.{w} (DiagramSheaf (complexPointDiagram (bunStack C (hopfGroup ℂ H)))
    (ULift.{1} e))]
  [∀ X : TopCat.{1}, HasDerivedCategory.{w'} (X.Sheaf (ModuleCat.{1} (ULift.{1} e)))]

include hG in
/-- **The constant sheaf has nilpotent singular support.** -/
theorem nilpotentSupport_constant (A : ModuleCat.{1} (ULift.{1} e)) :
    nilpotentSupport C H e (constantBettiSheaf (bunStack C (hopfGroup ℂ H)) e A).obj := by
  have := hG.1
  obtain ⟨μ, hμ⟩ := hG.exists_isNormalizedIntegral
  intro a _ _ n M _ _ _ j J _ p hp
  have h₁ := MicrolocalSheaf.microSupport_constant_subset (ULift.{1} e) A
    ((MicrolocalSheaf.microSupport_congr (I := 𝓡 n) (inverseImageConstantIso
      (𝒴 := bunStack C (hopfGroup ℂ H)) (ULift.{1} e) A a j)).subset hp)
  obtain ⟨T, g, hg⟩ := exists_hom_point (j p.proj)
  exact ⟨T, g, zeroCovector _, hg, fun _ => isNilpotentAt_zeroCovector hμ, fun v D _ => by
    rw [show p.snd = 0 from h₁]
    rfl⟩

/-- The constant sheaf as an object of the automorphic category. -/
noncomputable def constantAutomorphicSheaf (A : ModuleCat.{1} (ULift.{1} e)) :
    AutomorphicSheaf C H e :=
  ⟨constantBettiSheaf _ e A, nilpotentSupport_constant C hG e A⟩

end Curve

section LoopSpace

variable (H : Type) [CommRing H] [HopfAlgebra ℂ H] (e : Type) [Field e]
  (A : ModuleCat.{1} (ULift.{1} e)) [Nontrivial A]

/-- **The point**: its loop space modulo the arc group carries the constant sheaves of finite rank,
but not those of infinite rank. -/
theorem constructibleBettiSheaves_point_iff [HasDerivedCategory.{w} (DiagramSheaf
      (complexPointDiagram (quotient (loopSpaceAction (.point (affineGroupFunctor ℂ H)))))
        (ULift.{1} e))] :
    constructibleBettiSheaves (quotient (loopSpaceAction (.point (affineGroupFunctor ℂ H)))) e
      (constantBettiSheaf _ e A) ↔ Module.Finite (ULift.{1} e) A := by
  let a : (quotient (loopSpaceAction (.point (affineGroupFunctor ℂ H)))).obj :=
    ActedFunctor.QuotientPoint.mk (.of ℂ ℂ) PUnit.unit
  refine (constructibleBettiSheaves_constant_iff A a ⟨Iso.refl _⟩).trans
    (and_iff_left ⟨a, fun b _ => ⟨?_⟩⟩)
  exact ActedFunctor.QuotientPoint.Hom.mk (CommAlgCat.ofHom (Algebra.ofId ℂ b.base)) 1 rfl

/-- The affine line with the trivial action. -/
noncomputable def affineLine : ActedFunctor (affineGroupFunctor ℂ H) where
  space := forget _
  act _ := 1
  natural _ _ _ := rfl

/-- **The affine line**: constant sheaves on its loop space are not constructible, as the orders of
the poles of Laurent series are not bounded. -/
theorem not_constructibleBettiSheaves_affineLine [HasDerivedCategory.{w} (DiagramSheaf
      (complexPointDiagram (quotient (loopSpaceAction (affineLine H)))) (ULift.{1} e))] :
    ¬ constructibleBettiSheaves (quotient (loopSpaceAction (affineLine H))) e
      (constantBettiSheaf _ e A) := by
  let b (n : ℤ) : (quotient (loopSpaceAction (affineLine H))).obj :=
    ActedFunctor.QuotientPoint.mk (.of ℂ ℂ) (HahnSeries.single n 1 : LaurentSeries ℂ)
  intro h
  obtain ⟨-, a, ha⟩ := (constructibleBettiSheaves_constant_iff A (b 0)
    ⟨Iso.refl _⟩).1 h
  let x : LaurentSeries a.base := a.point
  obtain ⟨⟨f, g, hf⟩⟩ := ha (b (x.order - 1)) ⟨Iso.refl _⟩
  have h₁ : f.hom (x.coeff (x.order - 1)) = (HahnSeries.single (x.order - 1) (1 : ℂ)).coeff _ :=
    congrArg (fun y : LaurentSeries ℂ => y.coeff (x.order - 1)) hf
  rw [HahnSeries.coeff_eq_zero_of_lt_order (sub_one_lt _), map_zero, HahnSeries.coeff_single_same]
    at h₁
  exact zero_ne_one h₁

end LoopSpace

end ComplementaryLemmas.AutomorphicSanity

namespace Subgroup

variable {G : Type*} [Group G]
  (B : Subgroup G)
  {T : Type*} [CommGroup T]
  (π : B →* T)

/-- The projection `Ǧ^f → Ť` is a function: every `(g, x) ∈ Ǧ^f` lies over exactly one `t ∈ Ť`.
Catalogue: rt-con-group-version-steinberg-variety-st-grp-t1-t2-fibers. -/
theorem existsUnique_liesOver
    {q : G × G ⧸ B} (hq : q ∈ B.fixedFlags) : ∃! t : T, B.LiesOver π q t := by
  rcases q with ⟨a, y⟩
  have ⟨c, hc⟩ := QuotientGroup.mk_surjective y
  subst hc
  have hmem : c⁻¹ * a * c ∈ B := by
    have hstab : ((a * c : G) : G ⧸ B) = c := hq
    simpa only [mul_assoc] using QuotientGroup.eq.1 hstab.symm
  refine ⟨π ⟨c⁻¹ * a * c, hmem⟩, ⟨c, rfl, hmem, rfl⟩, fun t ht => ?_⟩
  obtain ⟨d, hd, hdm, rfl⟩ := ht
  have hcd : (d : G ⧸ B) = c := hd
  have hbm : c⁻¹ * d ∈ B := QuotientGroup.eq.1 hcd.symm
  -- the two conjugates of `a` differ by `c⁻¹ d ∈ B`, which `π` cannot see
  have intertwine : (⟨c⁻¹ * d, hbm⟩ : B) * ⟨d⁻¹ * a * d, hdm⟩ =
      ⟨c⁻¹ * a * c, hmem⟩ * ⟨c⁻¹ * d, hbm⟩ := by
    apply Subtype.ext
    simp only [Subgroup.coe_mul]
    group
  have himage := congrArg π intertwine
  rw [map_mul, map_mul] at himage
  exact mul_left_cancel (himage.trans (mul_comm _ _))

/-- `ℤ/2`, written multiplicatively. -/
abbrev C₂ : Type :=
  Multiplicative (ZMod 2)

/-- For the trivial Borel `B = ⊥` in `ℤ/2`, the identity fixes every flag and the
nontrivial element fixes none.
Catalogue: rt-con-group-version-steinberg-variety-st-grp-t1-t2-fibers. -/
theorem fixedFlags_bot : ((1 : C₂),
      ((Multiplicative.ofAdd 1 : C₂) : C₂ ⧸ (⊥ : Subgroup C₂))) ∈ (⊥ : Subgroup C₂).fixedFlags ∧
    ((Multiplicative.ofAdd 1 : C₂),
      ((1 : C₂) : C₂ ⧸ (⊥ : Subgroup C₂))) ∉ (⊥ : Subgroup C₂).fixedFlags := by
  refine ⟨one_smul _ _, fun hmove => ?_⟩
  have hcos : ((Multiplicative.ofAdd 1 * 1 : C₂) : C₂ ⧸ (⊥ : Subgroup C₂)) =
      ((1 : C₂) : _) := hmove
  have htriv := Subgroup.mem_bot.1 (QuotientGroup.eq.1 hcos)
  exact absurd htriv (by decide)

/-- For the torus `G = B = Ť = ℤ/2` (`π = id`), `(g, pt)` lies over `g` and not over `1`
when `g ≠ 1`.
Catalogue: rt-con-group-version-steinberg-variety-st-grp-t1-t2-fibers. -/
theorem liesOver_torus : (⊤ : Subgroup C₂).LiesOver
      (⊤ : Subgroup C₂).subtype (Multiplicative.ofAdd 1,
        ((1 : C₂) : C₂ ⧸ (⊤ : Subgroup C₂)))
      (Multiplicative.ofAdd 1) ∧
    ¬ (⊤ : Subgroup C₂).LiesOver
      (⊤ : Subgroup C₂).subtype (Multiplicative.ofAdd 1,
        ((1 : C₂) : C₂ ⧸ (⊤ : Subgroup C₂)))
      (Multiplicative.ofAdd 0) := by
  refine ⟨⟨1, rfl, Subgroup.mem_top _, by decide⟩, ?_⟩
  rintro ⟨z, -, hz, hzt⟩
  have hz0 : z⁻¹ * Multiplicative.ofAdd (1 : ZMod 2) * z = Multiplicative.ofAdd 0 := hzt
  rw [mul_right_comm, inv_mul_cancel, one_mul] at hz0
  exact absurd hz0 (by decide)

/-- For the torus `G = B = Ť = ℤ/2`, the fibre `St^{1, t}_grp` over `t ≠ 1` is empty
(both points of `St_grp` have the same group element).
Catalogue: rt-con-group-version-steinberg-variety-st-grp-t1-t2-fibers. -/
theorem groupSteinbergFiber_torus_eq_empty : (⊤ : Subgroup C₂).groupSteinbergFiber
    (⊤ : Subgroup C₂).subtype
    (Multiplicative.ofAdd 0) (Multiplicative.ofAdd 1) = ∅ := by
  have hconj (z a : C₂) : z⁻¹ * a * z = a := by
    rw [mul_right_comm, inv_mul_cancel, one_mul]
  refine Set.eq_empty_of_subset_empty fun w hw => ?_
  obtain ⟨⟨y, -, hym, hy⟩, ⟨z, -, hzm, hz⟩⟩ := hw
  have h01 : (Multiplicative.ofAdd 0 : C₂) = Multiplicative.ofAdd 1 :=
    calc
      (Multiplicative.ofAdd 0 : C₂) = w.1.1.1.1 :=
        ((hconj y w.1.1.1.1).symm.trans hy).symm
      _ = w.1.2.1.1 := w.2
      _ = Multiplicative.ofAdd 1 := (hconj z w.1.2.1.1).symm.trans hz
  exact absurd h01 (by decide)

/-- `St_grp` is Mathlib's fibre product `Ǧ^f ×_Ǧ Ǧ^f` of the projections to `Ǧ`.
Catalogue: rt-con-group-version-steinberg-variety-st-grp-t1-t2-fibers. -/
theorem groupSteinberg_eq_pullback : B.GroupSteinberg =
    Function.Pullback (fun x : B.fixedFlags => x.1.1)
      (fun x : B.fixedFlags => x.1.1) := by
  rfl

end Subgroup
