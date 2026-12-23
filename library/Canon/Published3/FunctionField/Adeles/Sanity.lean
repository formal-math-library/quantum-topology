import Canon.Lemmas.Links3.FunctionField.RationalLine
import Canon.Published3.FunctionField.Adeles

/-!
# Tests of the adeles and the cohomology of a bundle on a curve

The adeles that are trivial in the cohomology, the largest family, the projective line with its
structure sheaf (its genus is zero) and with its canonical bundle, whose first cohomology is a line.
-/

namespace Published3.FunctionField.AdelesSanity

open AlgebraicSet IsDedekindDomain Module

section

variable {k K V : Type*} [Field k] [Field K] [Algebra k K] [AddCommGroup V] [Module k V]
  {L : Place k K → Submodule k V}

/-- A function from the places to `V` is an adele if it is regular at almost all places. -/
theorem mem_adeles_iff {r : Place k K → V} : r ∈ adeles L ↔ {x | r x ∉ L x}.Finite :=
  Filter.eventually_cofinite

/-- An adele is bounded if it is regular at every place. -/
theorem mem_boundedAdeles_iff {r : adeles L} : r ∈ boundedAdeles L ↔ ∀ x, r.1 x ∈ L x :=
  ⟨fun h x => h x trivial, fun h x _ => h x⟩

/-- An adele is trivial in the cohomology if one vector differs from each of its values by a regular
one. -/
theorem mem_trivialAdeles_iff {r : adeles L} :
    r ∈ trivialAdeles L ↔ ∃ v : V, ∀ x, r.1 x - v ∈ L x := by
  constructor
  · intro h
    obtain ⟨b, hb, c, ⟨v, hv⟩, rfl⟩ := Submodule.mem_sup.1 h
    refine ⟨v, fun x => ?_⟩
    have h1 : c.1 x = v := (congrFun hv x).symm
    have h2 : (b + c).1 x - v = b.1 x := by
      rw [← h1]
      exact add_sub_cancel_right _ _
    rw [h2]
    exact mem_boundedAdeles_iff.1 hb x
  · rintro ⟨v, hv⟩
    have hb : (fun x => r.1 x - v) ∈ adeles L :=
      mem_adeles_iff.2 (Set.finite_empty.subset fun x hx => hx (hv x))
    have hc : (fun _ => v) ∈ adeles L := by
      have h := sub_mem r.2 hb
      have e : r.1 - (fun x => r.1 x - v) = fun _ => v := funext fun x => sub_sub_cancel _ _
      rwa [e] at h
    exact Submodule.mem_sup.2 ⟨⟨_, hb⟩, mem_boundedAdeles_iff.2 hv, ⟨_, hc⟩, ⟨v, rfl⟩,
      Subtype.ext (funext fun x => sub_add_cancel _ _)⟩

/-- The first cohomology is zero exactly when every adele can be matched by one vector. -/
theorem subsingleton_H1_iff : Subsingleton (H1 L) ↔
    ∀ r ∈ adeles L, ∃ v : V, ∀ x, r x - v ∈ L x := by
  rw [Submodule.Quotient.subsingleton_iff, Submodule.eq_top_iff']
  exact ⟨fun h r hr => mem_trivialAdeles_iff.1 (h ⟨r, hr⟩), fun h r =>
    mem_trivialAdeles_iff.2 (h r.1 r.2)⟩

end

section ProjectiveLine

open Polynomial

variable (k : Type*) [Field k]

/-- The first cohomology of the structure sheaf of the projective line is zero. -/
theorem subsingleton_H1_ratFunc : Subsingleton (H1 (localRing (k := k) (K := RatFunc k))) := by
  refine subsingleton_H1_iff.2 fun r hr => ?_
  obtain ⟨f, hf⟩ := exists_forall_sub_mem_placeOfPrime r hr
  obtain ⟨p, hp⟩ := exists_sub_mem_placeInfty (r (placeInfty k) - f)
  refine ⟨f + algebraMap k[X] (RatFunc k) p, fun x => ?_⟩
  rw [← sub_sub]
  rcases x.eq_placeInfty_or_exists_eq_placeOfPrime with rfl | ⟨u, rfl⟩
  · exact hp
  · exact sub_mem (hf u) (u.valuation_le_one p)

/-- The projective line has genus zero. -/
theorem genus_ratFunc : genus k (RatFunc k) = 0 :=
  have := subsingleton_H1_ratFunc k
  finrank_zero_of_subsingleton

/-- The regular functions on the projective line are the constants. -/
theorem finrank_globalSections_ratFunc :
    finrank k (globalSections (localRing (k := k) (K := RatFunc k))) = 1 := by
  have h1 : (1 : RatFunc k) ∈ globalSections (localRing (k := k) (K := RatFunc k)) :=
    (Submodule.mem_iInf _).2 fun x => one_mem x.ring
  refine (finrank_eq_one_iff_of_nonzero' ⟨1, h1⟩ fun h => one_ne_zero (congrArg Subtype.val h)).2
    fun f => ?_
  obtain ⟨c, hc⟩ := exists_eq_algebraMap_of_forall_mem_ring f.1 ((Submodule.mem_iInf _).1 f.2)
  exact ⟨c, Subtype.ext ((Algebra.algebraMap_eq_smul_one c).symm.trans hc.symm)⟩

/-- The Euler characteristic of the structure sheaf of the projective line is one. -/
theorem eulerCharacteristic_ratFunc :
    eulerCharacteristic (localRing (k := k) (K := RatFunc k)) = 1 := by
  have h := genus_ratFunc k
  rw [genus] at h
  rw [eulerCharacteristic, finrank_globalSections_ratFunc, h]
  norm_num

open scoped Classical in
/-- The canonical bundle of the projective line: the rational functions with a double zero at
infinity. -/
noncomputable def doubleZero (x : Place k (RatFunc k)) : Submodule k (RatFunc k) :=
  if x = placeInfty k then (localRing x).comap (LinearMap.mulLeft k (RatFunc.X ^ 2))
  else localRing x

variable {k}

/-- The functions with a double zero at infinity. -/
theorem mem_doubleZero_placeInfty {f : RatFunc k} :
    f ∈ doubleZero k (placeInfty k) ↔ RatFunc.X ^ 2 * f ∈ (placeInfty k).ring := by
  rw [doubleZero, if_pos rfl]
  rfl

private theorem placeOfPrime_ne (u : HeightOneSpectrum k[X]) : placeOfPrime u ≠ placeInfty k := by
  have hX : algebraMap k[X] (RatFunc k) X ∈ (placeOfPrime u).ring := u.valuation_le_one _
  rw [RatFunc.algebraMap_X] at hX
  exact fun h => X_notMem_ring_placeInfty (h ▸ hX)

/-- There is no further condition at the other places. -/
theorem mem_doubleZero_placeOfPrime {f : RatFunc k} {u : HeightOneSpectrum k[X]} :
    f ∈ doubleZero k (placeOfPrime u) ↔ f ∈ (placeOfPrime u).ring := by
  rw [doubleZero, if_neg (placeOfPrime_ne u)]
  rfl

/-- A polynomial `p` with `X² p + c X` regular at infinity is zero, and so is `c`. -/
theorem eq_zero_of_mem_placeInfty {p : k[X]} {c : k}
    (h : algebraMap k[X] (RatFunc k) (X ^ 2 * p + C c * X) ∈ (placeInfty k).ring) :
    p = 0 ∧ c = 0 := by
  have h1 := (RatFunc.algebraMap_mem_ringAtInfty_iff _).1 h
  have h2 (n : ℕ) : (X ^ 2 * p + C c * X).coeff (n + 1) = 0 :=
    coeff_eq_zero_of_natDegree_lt (by omega)
  constructor
  · ext n
    simpa [coeff_X] using h2 (n + 1)
  · simpa [coeff_X, coeff_X_pow_mul'] using h2 0

/-- The canonical bundle of the projective line has no global sections. -/
theorem globalSections_doubleZero : globalSections (doubleZero k) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun f hf => ?_
  rw [globalSections, Submodule.mem_iInf] at hf
  obtain ⟨p, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (RatFunc k) f
    fun u => mem_doubleZero_placeOfPrime.1 (hf (placeOfPrime u))
  have h := mem_doubleZero_placeInfty.1 (hf (placeInfty k))
  rw [← RatFunc.algebraMap_X, ← map_pow, ← map_mul] at h
  have h0 : p = 0 ∧ (0 : k) = 0 := eq_zero_of_mem_placeInfty (by simpa using h)
  rw [h0.1, map_zero]

open scoped Classical in
/-- The first cohomology of the canonical bundle of the projective line is one-dimensional. -/
theorem finrank_H1_doubleZero : finrank k (H1 (doubleZero k)) = 1 := by
  have hs : Pi.single (placeInfty k) RatFunc.X⁻¹ ∈ adeles (doubleZero k) :=
    mem_adeles_iff.2 ((Set.finite_singleton (placeInfty k)).subset fun x hx => by
      by_contra h
      exact hx (by rw [Pi.single_eq_of_ne h]; exact zero_mem _))
  refine (finrank_eq_one_iff_of_nonzero' (Submodule.Quotient.mk ⟨_, hs⟩) fun h => ?_).2 fun w => ?_
  · obtain ⟨f, hf⟩ := mem_trivialAdeles_iff.1 ((Submodule.Quotient.mk_eq_zero _).1 h)
    change ∀ x, (Pi.single (placeInfty k) RatFunc.X⁻¹ : Place k (RatFunc k) → RatFunc k) x - f ∈
      doubleZero k x at hf
    obtain ⟨p, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (RatFunc k) f fun u => by
      have h := mem_doubleZero_placeOfPrime.1 (hf (placeOfPrime u))
      rw [Pi.single_eq_of_ne (placeOfPrime_ne u), zero_sub, neg_mem_iff] at h
      exact h
    have h := mem_doubleZero_placeInfty.1 (hf (placeInfty k))
    rw [Pi.single_eq_same] at h
    have e : RatFunc.X ^ 2 * (RatFunc.X⁻¹ - algebraMap k[X] (RatFunc k) p) =
        algebraMap k[X] (RatFunc k) (X ^ 2 * -p + C 1 * X) := by
      rw [C_1, one_mul, map_add, map_mul, map_neg, map_pow, RatFunc.algebraMap_X, mul_sub, sq,
        mul_assoc, mul_inv_cancel₀ RatFunc.X_ne_zero]
      ring
    rw [e] at h
    exact one_ne_zero (eq_zero_of_mem_placeInfty h).2
  · obtain ⟨⟨r, hr⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    obtain ⟨f, hf⟩ := exists_forall_sub_mem_placeOfPrime r (Filter.eventually_cofinite.2
      (((mem_adeles_iff.1 hr).union (Set.finite_singleton (placeInfty k))).subset fun x hx => by
        rcases x.eq_placeInfty_or_exists_eq_placeOfPrime with rfl | ⟨u, rfl⟩
        · exact .inr rfl
        · exact .inl fun h => hx (mem_doubleZero_placeOfPrime.1 h)))
    obtain ⟨q, hq⟩ := exists_sub_mem_placeInfty (RatFunc.X ^ 2 * (r (placeInfty k) - f))
    refine ⟨q.coeff 1, (Submodule.Quotient.eq _).2 (mem_trivialAdeles_iff.2
      ⟨-(f + algebraMap k[X] (RatFunc k) q.divX.divX), fun x => ?_⟩)⟩
    change q.coeff 1 • (Pi.single (placeInfty k) RatFunc.X⁻¹ : Place k (RatFunc k) → RatFunc k) x -
      r x - _ ∈ doubleZero k x
    rcases x.eq_placeInfty_or_exists_eq_placeOfPrime with rfl | ⟨u, rfl⟩
    · rw [Pi.single_eq_same, mem_doubleZero_placeInfty]
      have e : RatFunc.X ^ 2 * (q.coeff 1 • RatFunc.X⁻¹ - r (placeInfty k) -
          -(f + algebraMap k[X] (RatFunc k) q.divX.divX)) =
          -(RatFunc.X ^ 2 * (r (placeInfty k) - f) - algebraMap k[X] (RatFunc k) q) -
            algebraMap k (RatFunc k) (q.coeff 0) := by
        have h : q = q.divX.divX * X ^ 2 + C (q.coeff 1) * X + C (q.coeff 0) := by
          conv_lhs => rw [← divX_mul_X_add q, ← divX_mul_X_add q.divX, coeff_divX]
          ring
        have h' := congrArg (algebraMap k[X] (RatFunc k)) h
        simp only [map_add, map_mul, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C] at h'
        rw [h', Algebra.smul_def, RatFunc.algebraMap_eq_C, mul_sub, mul_sub, mul_left_comm, sq,
          mul_assoc, mul_inv_cancel₀ RatFunc.X_ne_zero]
        ring
      rw [e]
      exact sub_mem (neg_mem hq) ((placeInfty k).algebraMap_mem _)
    · rw [Pi.single_eq_of_ne (placeOfPrime_ne u), smul_zero, zero_sub, mem_doubleZero_placeOfPrime]
      have e : -r (placeOfPrime u) - -(f + algebraMap k[X] (RatFunc k) q.divX.divX) =
          algebraMap k[X] (RatFunc k) q.divX.divX - (r (placeOfPrime u) - f) := by
        ring
      rw [e]
      exact sub_mem (u.valuation_le_one _) (hf u)

/-- The Euler characteristic of the canonical bundle of the projective line is minus one. -/
theorem eulerCharacteristic_doubleZero : eulerCharacteristic (doubleZero k) = -1 := by
  rw [eulerCharacteristic, globalSections_doubleZero, finrank_H1_doubleZero, finrank_bot]
  norm_num

end ProjectiveLine

end Published3.FunctionField.AdelesSanity
