import Canon.Lemmas.ConfigurationSpace.ConfigurationBetti
import Canon.Published3.Braid.ArnoldHom
import Canon.Published3.ConfigurationSpace.CohomologySplitting

/-!
# Tests for the cohomology of the configurations of the plane, one point at a time

The map of Leray and Hirsch is linear over the cohomology of the base, has the classes as its values
at the unit and is not injective when two of them are equal.  For the points `(x, w)` off finitely
many disjoint sections of `X × ℂ` and the classes of the turns of `w` around them it is bijective;
its value on a turn around a section is computed.  The splitting for the configurations of the plane
is the inverse of that map for the projection that forgets the last point; it is computed on the
classes of the differences of two points and on their products with classes of the first points.
-/

namespace Published3.CohomologySplittingSanity

open AlgebraicTopology DirectSum

universe u w

variable (R : Type w) [CommRing R]

section LerayHirsch

variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] (p : C(E, B)) {ι : Type*}
  {d : ι → ℕ} (c : (j : ι) → singularCohomologyB R E R (d j))

/-- The value of the map at one class, as a product in the cohomology ring. -/
theorem lerayHirschMap_single (j : ι) (b : ⨁ k, singularCohomologyB R B R k) :
    lerayHirschMap R p c (Finsupp.single j b) = singularCohomologyRingMap R p b *
      DirectSum.of (fun k => singularCohomologyB R E R k) (d j) (c j) := by
  rw [lerayHirschMap, Finsupp.lsum_single]
  induction b using DirectSum.induction_on with
  | zero => simp
  | of k a =>
    rw [singularCohomologyRingMap_of]
    exact (DirectSum.toModule_lof R k a).trans (DirectSum.of_mul_of _ _).symm
  | add x y hx hy => rw [map_add, map_add, add_mul, hx, hy]

/-- The classes are the images of the unit. -/
theorem lerayHirschMap_single_one (j : ι) : lerayHirschMap R p c (Finsupp.single j 1) =
    DirectSum.of (fun k => singularCohomologyB R E R k) (d j) (c j) := by
  rw [lerayHirschMap_single, map_one, one_mul]

/-- **Linearity over the cohomology ring of the base**, from the left. -/
theorem lerayHirschMap_smul (x : ⨁ k, singularCohomologyB R B R k)
    (b : ι →₀ ⨁ k, singularCohomologyB R B R k) :
    lerayHirschMap R p c (x • b) = singularCohomologyRingMap R p x * lerayHirschMap R p c b := by
  induction b using Finsupp.induction_linear with
  | zero => simp
  | add y z hy hz => rw [smul_add, map_add, map_add, mul_add, hy, hz]
  | single j y =>
    rw [Finsupp.smul_single, lerayHirschMap_single, lerayHirschMap_single, smul_eq_mul, map_mul,
      mul_assoc]

/-- The cohomology ring of a non-empty space is not zero. -/
theorem nontrivial_cohomologyRing [Nontrivial R] [Nonempty B] :
    Nontrivial (⨁ k, singularCohomologyB R B R k) := by
  obtain ⟨x⟩ := ‹Nonempty B›
  refine ⟨0, 1, fun h => ?_⟩
  have h1 := congrArg (singularCohomologyRingMap R (ContinuousMap.const PUnit.{u + 1} x)) h
  rw [map_zero, map_one] at h1
  have h2 : singularCohomologyZeroEquivOfPathConnected R PUnit.{u + 1} R
      ((1 : ⨁ k, singularCohomologyB R PUnit.{u + 1} R k) 0) = 1 :=
    (congrArg _ (DirectSum.of_eq_same 0 _)).trans
      (singularCohomologyZeroEquivOfPathConnected_mk _ PUnit.unit)
  rw [← h1, DirectSum.zero_apply] at h2
  exact zero_ne_one ((LinearEquiv.map_zero _).symm.trans h2)

/-- If two of the classes are equal, the map is not injective. -/
theorem not_injective_of_eq [Nontrivial R] [Nonempty B] {i j : ι} (hij : i ≠ j)
    (h : DirectSum.of (fun k => singularCohomologyB R E R k) (d i) (c i) =
      DirectSum.of (fun k => singularCohomologyB R E R k) (d j) (c j)) :
    ¬ Function.Injective (lerayHirschMap R p c) := by
  intro hinj
  have := nontrivial_cohomologyRing R (B := B)
  rw [← lerayHirschMap_single_one R p, ← lerayHirschMap_single_one R p] at h
  exact hij ((Finsupp.single_left_inj one_ne_zero).1 (hinj h))

end LerayHirsch

section Sections

variable {X : Type} [TopologicalSpace X] {m : ℕ} (s : Fin m → C(X, ℂ))

/-- The projection of the complement of the sections to the base. -/
def projection : C({q : X × ℂ // ∀ j, q.2 ≠ s j q.1}, X) := ⟨fun q => q.1.1, by fun_prop⟩

/-- The unit class and, for each section, the class of the turns around it. -/
noncomputable def classes : (j : Option (Fin m)) →
    singularCohomologyB R {q : X × ℂ // ∀ j, q.2 ≠ s j q.1} R (j.elim 0 fun _ => 1)
  | none => GradedMonoid.GOne.one
  | some j => turnClass R ⟨fun q => q.1.2 - s j q.1.1, by fun_prop⟩ fun q => sub_ne_zero.2 (q.2 j)

/-- The components of the value of the map. -/
theorem lerayHirschMap_apply (b : Option (Fin m) →₀ ⨁ k, singularCohomologyB R X R k) :
    lerayHirschMap R (projection s) (classes R s) b 0 =
        singularCohomologyB.map R R 0 (projection s) (b none 0) ∧
      ∀ k, lerayHirschMap R (projection s) (classes R s) b (k + 1) =
        AvoidSections.avoidSum R s k (b none (k + 1), fun j => b (some j) k) := by
  have h : lerayHirschMap R (projection s) (classes R s) b =
      singularCohomologyRingMap R (projection s) (b none) +
        ∑ j, singularCohomologyRingMap R (projection s) (b (some j)) *
          ofDegreeOne R (AvoidSections.cls R s j) := by
    conv_lhs => rw [← Finsupp.univ_sum_single b, map_sum, Fintype.sum_option]
    simp only [lerayHirschMap_single]
    exact congrArg₂ (· + ·) (mul_one _) rfl
  rw [h]
  refine ⟨?_, fun k => ?_⟩
  · simp [ConfigurationSpace.singularCohomologyRingMap_apply,
      ConfigurationSpace.mul_ofDegreeOne_apply_zero]
  · simp [ConfigurationSpace.singularCohomologyRingMap_apply,
      ConfigurationSpace.mul_ofDegreeOne_apply_succ, AvoidSections.avoidSum]
    rfl

/-- **The theorem of Leray and Hirsch** for disjoint sections. -/
theorem bijective_lerayHirschMap (hs : ∀ i j, i ≠ j → ∀ x, s i x ≠ s j x) :
    Function.Bijective (lerayHirschMap R (projection s) (classes R s)) := by
  have h0 := AvoidSections.bijective_zero R s hs
  have h1 := AvoidSections.bijective_avoidSum R s hs
  constructor
  · intro u v h
    have hk : ∀ k, (u none (k + 1), fun j => u (some j) k) =
        (v none (k + 1), fun j => v (some j) k) := fun k => (h1 k).1 (by
      rw [← (lerayHirschMap_apply R s u).2, h, (lerayHirschMap_apply R s v).2])
    refine Finsupp.ext fun j => DFinsupp.ext fun k => ?_
    rcases j with _ | j
    · rcases k with _ | k
      · exact h0.1 ((lerayHirschMap_apply R s u).1.symm.trans
          ((congrArg (fun y => y 0) h).trans (lerayHirschMap_apply R s v).1))
      · exact congrArg Prod.fst (hk k)
    · exact congrFun (congrArg Prod.snd (hk k)) j
  · intro γ
    induction γ using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | add x y hx hy =>
      obtain ⟨u, rfl⟩ := hx
      obtain ⟨v, rfl⟩ := hy
      exact ⟨u + v, map_add _ _ _⟩
    | of k γ =>
      rcases k with _ | k
      · obtain ⟨a, rfl⟩ := h0.2 γ
        refine ⟨Finsupp.single none (DirectSum.of _ 0 a), ?_⟩
        rw [lerayHirschMap_single, singularCohomologyRingMap_of]
        exact mul_one _
      · obtain ⟨⟨a, b⟩, rfl⟩ := (h1 k).2 γ
        refine ⟨Finsupp.single none (DirectSum.of _ (k + 1) a) +
          ∑ j, Finsupp.single (some j) (DirectSum.of _ k (b j)), ?_⟩
        rw [map_add, map_sum, AvoidSections.avoidSum, map_add, map_sum]
        simp only [lerayHirschMap_single, singularCohomologyRingMap_of]
        exact congrArg₂ (· + ·) (mul_one _)
          (Finset.sum_congr rfl fun j _ => DirectSum.of_mul_of _ _)

/-- **A turn around a section.** The image of the unit class at the section `j` has the value `1`
on the loop in which `w` runs once counterclockwise around `s j x` and `x` is fixed. -/
theorem value_turn (x : X) (j : Fin m) (γ : C(Circle, {q : X × ℂ // ∀ j, q.2 ≠ s j q.1}))
    (hγ : ∀ w, (γ w).1 = (x, s j x + w)) :
    singularCohomologyOneCircle R R (singularCohomologyB.map R R 1 γ
      (lerayHirschMap R (projection s) (classes R s) (Finsupp.single (some j) 1) 1)) = 1 := by
  rw [lerayHirschMap_single_one]
  refine (congrArg (fun y => singularCohomologyOneCircle R R (singularCohomologyB.map R R 1 γ y))
    (DirectSum.of_eq_same 1 (AvoidSections.cls R s j))).trans ?_
  have e : ∀ (h : C(Circle, ℂ)) (hne : ∀ w, h w ≠ 0), (∀ w : Circle, h w = w) →
      Circle.unitDirection h hne = ContinuousMap.id Circle := fun h hne hw =>
    ContinuousMap.ext fun w => Circle.ext (by
      rw [Circle.coe_unitDirection, hw, Circle.norm_coe, Complex.ofReal_one, div_one]
      rfl)
  rw [AvoidSections.cls, map_directionClass, directionClass, e _ _ fun w => by
    simp [AvoidSections.diff, hγ], singularCohomologyB.map_id, LinearMap.id_apply,
    singularCohomologyOneCircle_circleGenerator]

end Sections

section Splitting

open Braid _root_.Published3.ConfigurationSpace

variable (n k : ℕ)

/-- The element of the cohomology of the configurations of `n + 1` points with given components. -/
theorem cohomologySplitting_symm_apply
    (a : singularCohomologyB R (TopCat.configurationSpace (Fin n) ℂ) R (k + 1))
    (b : Fin n → singularCohomologyB R (TopCat.configurationSpace (Fin n) ℂ) R k) :
    (cohomologySplitting R n k).symm (a, b) =
      singularCohomologyB.map R R (k + 1) (forgetLast ℂ n) a +
        ∑ j, cupProductB (LinearMap.mul R R) (singularCohomologyB.map R R k (forgetLast ℂ n) (b j))
          (turnClass R ⟨fun z => z.1 (Fin.last n) - z.1 j.castSucc,
              ((continuous_apply (Fin.last n)).comp continuous_subtype_val).sub
                ((continuous_apply j.castSucc).comp continuous_subtype_val)⟩
            fun z => sub_ne_zero.2 fun h => (Fin.castSucc_lt_last j).ne' (z.2 h)) := by
  refine (LinearMap.coprod_apply _ _ _).trans (congrArg _ ?_)
  rw [LinearMap.sum_apply]
  rfl

/-- The unit class and, for each of the first points, the class of the turns of the last point
around it. -/
noncomputable def pointClasses : (j : Option (Fin n)) →
    singularCohomologyB R (TopCat.configurationSpace (Fin (n + 1)) ℂ) R (j.elim 0 fun _ => 1)
  | none => GradedMonoid.GOne.one
  | some j => turnClass R ⟨fun z => z.1 (Fin.last n) - z.1 j.castSucc,
        ((continuous_apply (Fin.last n)).comp continuous_subtype_val).sub
          ((continuous_apply j.castSucc).comp continuous_subtype_val)⟩
      fun z => sub_ne_zero.2 fun h => (Fin.castSucc_lt_last j).ne' (z.2 h)

/-- **The splitting and the map of Leray and Hirsch.** In each positive degree the inverse of the
splitting is the map of Leray and Hirsch for the projection that forgets the last point. -/
theorem of_cohomologySplitting_symm
    (a : singularCohomologyB R (TopCat.configurationSpace (Fin n) ℂ) R (k + 1))
    (b : Fin n → singularCohomologyB R (TopCat.configurationSpace (Fin n) ℂ) R k) :
    DirectSum.of (fun k => singularCohomologyB R (TopCat.configurationSpace (Fin (n + 1)) ℂ) R k)
        (k + 1) ((cohomologySplitting R n k).symm (a, b)) =
      lerayHirschMap R (forgetLast ℂ n) (pointClasses R n)
        (Finsupp.single none (DirectSum.of _ (k + 1) a) +
          ∑ j, Finsupp.single (some j) (DirectSum.of _ k (b j))) := by
  rw [cohomologySplitting_symm_apply, map_add, map_sum, map_add, map_sum]
  simp only [lerayHirschMap_single, singularCohomologyRingMap_of]
  exact congrArg₂ (· + ·) (mul_one _).symm
    (Finset.sum_congr rfl fun j _ => (DirectSum.of_mul_of _ _).symm)

/-- A class that comes from the first points is its own first component. -/
theorem cohomologySplitting_map_forgetLast
    (a : singularCohomologyB R (TopCat.configurationSpace (Fin n) ℂ) R (k + 1)) :
    cohomologySplitting R n k (singularCohomologyB.map R R (k + 1) (forgetLast ℂ n) a) =
      (a, 0) := by
  rw [← LinearEquiv.eq_symm_apply, cohomologySplitting_symm_apply]
  refine ((add_zero _).symm.trans (congrArg _ (Finset.sum_eq_zero fun j _ => ?_).symm))
  rw [Pi.zero_apply, map_zero, map_zero, LinearMap.zero_apply]

/-- The product of a class of the first points with the class of the last point and the `j`-th one
is the class of the first points in the summand `j`. -/
theorem cohomologySplitting_cup_arnoldClass
    (b : singularCohomologyB ℤ (TopCat.configurationSpace (Fin n) ℂ) ℤ k) (j : Fin n) :
    cohomologySplitting ℤ n k (cupProductB (LinearMap.mul ℤ ℤ)
        (singularCohomologyB.map ℤ ℤ k (forgetLast ℂ n) b)
        (arnoldClass (Fin.last n) j.castSucc)) = (0, Pi.single j b) := by
  rw [← LinearEquiv.eq_symm_apply, cohomologySplitting_symm_apply, map_zero]
  refine Eq.trans ?_ (zero_add _).symm
  refine Eq.trans ?_ (Finset.sum_eq_single j (fun i _ hi => ?_)
    fun h => absurd (Finset.mem_univ j) h).symm
  · rw [Pi.single_eq_same, arnoldClass_eq_directionClass,
      ConfigurationSpace.pairClass_of_ne ℤ (n + 1) (Fin.castSucc_lt_last j).ne']
    rfl
  · rw [Pi.single_eq_of_ne hi, map_zero, map_zero, LinearMap.zero_apply]

/-- The classes of the differences of two points in degree one: those of two of the first points
keep their place, and that of the last point and the `j`-th one is the unit in the summand `j`. -/
theorem cohomologySplitting_arnoldClass :
    (∀ i j : Fin n, cohomologySplitting ℤ n 0 (arnoldClass i.castSucc j.castSucc) =
        (arnoldClass i j, 0)) ∧
      ∀ j : Fin n, cohomologySplitting ℤ n 0 (arnoldClass (Fin.last n) j.castSucc) =
        (0, Pi.single j GradedMonoid.GOne.one) := by
  refine ⟨fun i j => ?_, fun j => ?_⟩
  · rw [← cohomologySplitting_map_forgetLast]
    refine congrArg _ ?_
    by_cases h : i = j
    · rw [h, arnoldClass, dif_pos rfl, arnoldClass, dif_pos rfl, map_zero]
    · rw [arnoldClass, dif_neg ((Fin.castSucc_injective n).ne h), arnoldClass, dif_neg h,
        ← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
      rfl
  · rw [← cohomologySplitting_cup_arnoldClass]
    exact congrArg _ (cupProductB_one_left_degree_one ℤ _).symm

/-- **The ranks**: that of degree `k + 1` grows by `n` times that of degree `k`. -/
theorem finrank_succ [Nontrivial R] :
    Module.finrank R
        (singularCohomologyB R (TopCat.configurationSpace (Fin (n + 1)) ℂ) R (k + 1)) =
      Module.finrank R (singularCohomologyB R (TopCat.configurationSpace (Fin n) ℂ) R (k + 1)) +
        n * Module.finrank R (singularCohomologyB R (TopCat.configurationSpace (Fin n) ℂ) R k) := by
  have h1 : Module.Free R (singularCohomologyB R (TopCat.configurationSpace (Fin n) ℂ) R (k + 1)) :=
    (ConfigurationSpace.free_finite_cohomology R n (k + 1)).1
  have h2 : Module.Finite R
      (singularCohomologyB R (TopCat.configurationSpace (Fin n) ℂ) R (k + 1)) :=
    (ConfigurationSpace.free_finite_cohomology R n (k + 1)).2
  have h3 : Module.Free R (singularCohomologyB R (TopCat.configurationSpace (Fin n) ℂ) R k) :=
    (ConfigurationSpace.free_finite_cohomology R n k).1
  have h4 : Module.Finite R (singularCohomologyB R (TopCat.configurationSpace (Fin n) ℂ) R k) :=
    (ConfigurationSpace.free_finite_cohomology R n k).2
  rw [(cohomologySplitting R n k).finrank_eq, Module.finrank_prod, Module.finrank_pi_fintype,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

end Splitting

end Published3.CohomologySplittingSanity
