/-
Tests of the element of the skein module at `A = -1` given by the knots of a class of loops.
-/
import Canon.Lemmas.CharacterVariety.GroupSkein
import Canon.Lemmas.Skein.AnnulusCore
import Canon.Lemmas.Skein.CharacterRing.Assembly
import Canon.Lemmas.Skein.CharacterRing.Isomorphism
import Canon.Lemmas.Skein.KnotOfClass
import Canon.Lemmas.Skein.UnionProduct
import Canon.Lemmas.Skein.WordMap
import Canon.Skein.BullockMap
import Canon.Skein.BullockMap.Sanity
import Canon.Skein.KnotOfClass
import Canon.Skein.TraceHom.Sanity
import Canon.Surface.Torus

/-!
# Tests of the knot of a class of loops

* The element is the class of every framed knot of the class of loops, there is such a knot, and
  an element with this property is the element: the choice of the knot does not matter.
* The class of the identity element gives the trivial knot, which is `-2` times the empty link.
* Under an algebra structure given by disjoint union: the knots of the classes of `g` and `h`
  multiply to minus the sum of the knots of the classes of
  `g h` and `g h⁻¹`; the knots of the classes generate the algebra.
* The Bullock map sends the knot of the class of `g` to minus the trace function of `g`.
* The open solid torus `(Circle × ℝ) × ℝ`: the knot of the class of the core is the core knot,
  whose value at the representation sending the core to the matrix with rows `(2, 1)` and
  `(1, 1)` is `-3`; it is not the knot of the class of the identity element.
-/

namespace Skein.KnotOfClassSanity

open scoped Manifold ContDiff
open CharacterVariety

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [ConnectedSpace M]
  (hE : Module.finrank ℝ E = 3) (o : Manifold.Orientation I M) (x : M)

/-- The element of the class of `g` is the class of any framed knot whose core curve is
represented by `g`. -/
theorem knotOfClass_mk {K : FramedLink I M} {c : C(Circle, M)} {g : FundamentalGroup M x}
    (hK : K.HasCores fun _ : Fin 1 => c) (hg : FundamentalGroup.RepresentsLoop g c) :
    SkeinModule.knotOfClass hE o x (Quot.mk _ g) = SkeinModule.mk o ℂ (-1) K :=
  (Classical.choose_spec (SkeinModule.exists_forall_mk_eq_of_class hE o x (Quot.mk _ g))
    K c g hK hg rfl).symm

/-- The element is the class of a framed knot of the class of loops. -/
theorem exists_knotOfClass_eq_mk
    (w : Quot fun a b : FundamentalGroup M x => b = a⁻¹ ∨ IsConj a b) :
    ∃ (K : FramedLink I M) (c : C(Circle, M)) (g : FundamentalGroup M x),
      (K.HasCores fun _ : Fin 1 => c) ∧ FundamentalGroup.RepresentsLoop g c ∧
        Quot.mk _ g = w ∧ SkeinModule.knotOfClass hE o x w = SkeinModule.mk o ℂ (-1) K := by
  induction w using Quot.ind with
  | mk g =>
    obtain ⟨K, c, hK, hc⟩ := FramedLink.exists_hasCores_representsLoop (I := I) hE x g
    exact ⟨K, c, g, hK, hc, rfl, knotOfClass_mk hE o x hK hc⟩

/-- Uniqueness: an element of the skein module which is the class of every framed knot of the
class of loops is the element of this class. -/
theorem eq_knotOfClass_of_forall
    (w : Quot fun a b : FundamentalGroup M x => b = a⁻¹ ∨ IsConj a b) (v : SkeinModule o ℂ (-1))
    (h : ∀ (K : FramedLink I M) (c : C(Circle, M)) (g : FundamentalGroup M x),
      (K.HasCores fun _ : Fin 1 => c) → FundamentalGroup.RepresentsLoop g c →
        Quot.mk _ g = w → SkeinModule.mk o ℂ (-1) K = v) :
    v = SkeinModule.knotOfClass hE o x w := by
  obtain ⟨K, c, g, hK, hc, hw, hv⟩ := exists_knotOfClass_eq_mk hE o x w
  rw [hv, h K c g hK hc hw]

/-- The loops are unoriented: an element and its inverse have the same knot. -/
theorem knotOfClass_inv (g : FundamentalGroup M x) :
    SkeinModule.knotOfClass hE o x (Quot.mk _ g⁻¹) =
      SkeinModule.knotOfClass hE o x (Quot.mk _ g) := by
  have h : Quot.mk (fun a b : FundamentalGroup M x => b = a⁻¹ ∨ IsConj a b) g =
      Quot.mk _ g⁻¹ := Quot.sound (Or.inl rfl)
  rw [h]

/-- The loops are free: conjugate elements have the same knot. -/
theorem knotOfClass_conj (g h : FundamentalGroup M x) :
    SkeinModule.knotOfClass hE o x (Quot.mk _ (h * g * h⁻¹)) =
      SkeinModule.knotOfClass hE o x (Quot.mk _ g) := by
  have h' : Quot.mk (fun a b : FundamentalGroup M x => b = a⁻¹ ∨ IsConj a b) g =
      Quot.mk _ (h * g * h⁻¹) := Quot.sound (Or.inr (isConj_iff.2 ⟨h, rfl⟩))
  rw [h']

/-- The class of the identity element gives the trivial knot: `-2` times the empty link. -/
theorem knotOfClass_one :
    SkeinModule.knotOfClass hE o x (Quot.mk _ 1) = (-2 : ℂ) • SkeinModule.mk o ℂ (-1) ∅ := by
  obtain ⟨e₀, he₀⟩ := exists_linearEquiv_groupSkeinAlgebra o hE x
  have hu : SkeinModule.IsUnionAlgebra e₀ :=
    SkeinModule.isUnionAlgebra_of_forall_eq_prod x (fun g => -GroupSkeinAlgebra.of ℂ g) he₀
  have h1 : e₀ (SkeinModule.mk o ℂ (-1) ∅) = 1 := hu.1
  obtain ⟨K, c, hK, hc⟩ := FramedLink.exists_hasCores_representsLoop (I := I) hE x
    (1 : FundamentalGroup M x)
  have h := he₀ 1 K (fun _ => c) hK (fun _ => 1) fun _ => hc
  rw [Fin.prod_univ_one, GroupSkeinAlgebra.of_one] at h
  rw [knotOfClass_mk hE o x hK hc]
  apply e₀.injective
  rw [h, map_smul, h1, Algebra.smul_def, mul_one, map_neg, map_ofNat]

/-- The Bullock map sends the knot of the class of `g` to minus the trace function of `g` on
the set of characters of the fundamental group. -/
theorem bullockMap_knotOfClass (g : FundamentalGroup M x) :
    (SkeinModule.bullockMap o x (SkeinModule.knotOfClass hE o x (Quot.mk _ g)) :
      characterSet (FundamentalGroup M x) → ℂ) = -traceFunction g := by
  obtain ⟨K, c, hK, hc⟩ := FramedLink.exists_hasCores_representsLoop (I := I) hE x g
  rw [knotOfClass_mk hE o x hK hc, BullockMapSanity.bullockMap_mk_knot o x hK hc]

variable {o} {V : Type*} [CommRing V] [Algebra ℂ V] {e : SkeinModule o ℂ (-1) ≃ₗ[ℂ] V}
  (he : SkeinModule.IsUnionAlgebra e)
include he

/-- The product of two knots under disjoint union: the knots of the classes of `g` and `h`
multiply to minus the sum of the knots of the classes of `g h` and `g h⁻¹`. -/
theorem map_knotOfClass_mul (g h : FundamentalGroup M x) :
    e (SkeinModule.knotOfClass hE o x (Quot.mk _ g)) *
        e (SkeinModule.knotOfClass hE o x (Quot.mk _ h)) =
      -(e (SkeinModule.knotOfClass hE o x (Quot.mk _ (g * h))) +
        e (SkeinModule.knotOfClass hE o x (Quot.mk _ (g * h⁻¹)))) := by
  obtain ⟨T, -, hT⟩ := SkeinModule.exists_algHom_groupSkeinAlgebra hE he x
  have hK : ∀ g, e (SkeinModule.knotOfClass hE o x (Quot.mk _ g)) =
      -T (GroupSkeinAlgebra.of ℂ g) := fun g => by
    obtain ⟨K, c, hK, hc⟩ := FramedLink.exists_hasCores_representsLoop (I := I) hE x g
    have h1 := hT 1 K (fun _ => c) hK (fun _ => g) fun _ => hc
    rw [Fin.prod_univ_one, map_neg] at h1
    rw [knotOfClass_mk hE o x hK hc, ← h1]
  rw [hK, hK, hK, hK, neg_mul_neg, ← map_mul, GroupSkeinAlgebra.of_mul_of, map_add, neg_add,
    neg_neg, neg_neg]

/-- The knots of the classes of loops generate an algebra under disjoint union on the skein
module. -/
theorem adjoin_range_knotOfClass :
    Algebra.adjoin ℂ (Set.range fun w => e (SkeinModule.knotOfClass hE o x w)) = ⊤ := by
  obtain ⟨T, hTb, hT⟩ := SkeinModule.exists_algHom_groupSkeinAlgebra hE he x
  refine top_le_iff.1 ?_
  rw [← AlgHom.range_eq_top T |>.2 hTb.surjective, ← Algebra.map_top,
    ← GroupSkeinAlgebra.adjoin_range_of (R := ℂ), AlgHom.map_adjoin]
  refine Algebra.adjoin_le ?_
  rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
  obtain ⟨K, c, hK, hc⟩ := FramedLink.exists_hasCores_representsLoop (I := I) hE x g
  have h1 := hT 1 K (fun _ => c) hK (fun _ => g) fun _ => hc
  rw [Fin.prod_univ_one, map_neg, ← knotOfClass_mk hE o x hK hc, neg_eq_iff_eq_neg] at h1
  rw [h1]
  exact neg_mem (Algebra.subset_adjoin ⟨Quot.mk _ g, rfl⟩)

end Manifold

section SolidTorus

attribute [local instance] connectedSpace_annulus

/-- The solid torus: the knot of the class of the identity element is `-2` times the empty
link. -/
theorem knotOfClass_one_solidTorus :
    SkeinModule.knotOfClass finrank_thickenedAnnulusModel
        (thickenedOrientation (thickenedOrientation Surface.circleOrientation))
        (((1 : Circle), (0 : ℝ)), (0 : ℝ)) (Quot.mk _ 1) =
      (-2 : ℂ) • SkeinModule.mk
        (thickenedOrientation (thickenedOrientation Surface.circleOrientation)) ℂ (-1) ∅ :=
  knotOfClass_one finrank_thickenedAnnulusModel _ _

/-- The solid torus: the knot of the class of the core is the core knot. -/
theorem knotOfClass_annulusCore
    {a : FundamentalGroup ((Circle × ℝ) × ℝ) (((1 : Circle), (0 : ℝ)), (0 : ℝ))}
    (ha : FundamentalGroup.RepresentsLoop a annulusCoreLoop) :
    SkeinModule.knotOfClass finrank_thickenedAnnulusModel
        (thickenedOrientation (thickenedOrientation Surface.circleOrientation))
        (((1 : Circle), (0 : ℝ)), (0 : ℝ)) (Quot.mk _ a) =
      SkeinModule.mk (thickenedOrientation (thickenedOrientation Surface.circleOrientation))
        ℂ (-1) annulusCore :=
  knotOfClass_mk finrank_thickenedAnnulusModel _ _ hasCores_annulusCore ha

/-- The solid torus: the image under the Bullock map of the knot of the class of the core takes
the value `-3` at the character of the representation which sends this class to the matrix with
rows `(2, 1)` and `(1, 1)`. -/
theorem bullockMap_knotOfClass_annulusCore
    {a : FundamentalGroup ((Circle × ℝ) × ℝ) (((1 : Circle), (0 : ℝ)), (0 : ℝ))}
    (ha : FundamentalGroup.RepresentsLoop a annulusCoreLoop) :
    (SkeinModule.bullockMap
        (thickenedOrientation (thickenedOrientation Surface.circleOrientation))
        (((1 : Circle), (0 : ℝ)), (0 : ℝ))
        (SkeinModule.knotOfClass finrank_thickenedAnnulusModel
          (thickenedOrientation (thickenedOrientation Surface.circleOrientation))
          (((1 : Circle), (0 : ℝ)), (0 : ℝ)) (Quot.mk _ a)) :
      characterSet (FundamentalGroup ((Circle × ℝ) × ℝ) (((1 : Circle), (0 : ℝ)), (0 : ℝ))) →
        ℂ) (characterMapB (solidTorusRep TraceHomSanity.coreMatrix)) = -3 := by
  rw [bullockMap_knotOfClass]
  show -Matrix.trace (solidTorusRep TraceHomSanity.coreMatrix a : Matrix (Fin 2) (Fin 2) ℂ) = -3
  rw [solidTorusRep_apply_of_representsLoop _ ha, TraceHomSanity.coreMatrix,
    Matrix.trace_fin_two_of]
  norm_num

/-- The solid torus: the class of the core and the class of the identity element have different
knots, so the core knot is not `-2` times the empty link. -/
theorem knotOfClass_annulusCore_ne
    {a : FundamentalGroup ((Circle × ℝ) × ℝ) (((1 : Circle), (0 : ℝ)), (0 : ℝ))}
    (ha : FundamentalGroup.RepresentsLoop a annulusCoreLoop) :
    SkeinModule.knotOfClass finrank_thickenedAnnulusModel
        (thickenedOrientation (thickenedOrientation Surface.circleOrientation))
        (((1 : Circle), (0 : ℝ)), (0 : ℝ)) (Quot.mk _ a) ≠
      SkeinModule.knotOfClass finrank_thickenedAnnulusModel
        (thickenedOrientation (thickenedOrientation Surface.circleOrientation))
        (((1 : Circle), (0 : ℝ)), (0 : ℝ)) (Quot.mk _ 1) := by
  intro h
  have h1 := bullockMap_knotOfClass_annulusCore ha
  rw [h, bullockMap_knotOfClass, Pi.neg_apply, traceFunction_one_eq_two] at h1
  norm_num at h1

end SolidTorus

end Skein.KnotOfClassSanity
