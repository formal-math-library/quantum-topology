/-
The Poincaré series of triply graded homology in the normalisation of reduced homology.
-/
import Canon.Lemmas.Braid.ExponentSum
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Soergel.LinkInvariance
import Canon.Lemmas.Soergel.Yified.ReducedRanks
import Canon.PlaneCurve.WeightSeries.Proofs

/-!
# The reduced Poincaré series is an invariant of links

The ranks of the triply graded homology of a braid word, regraded as reduced homology is, form a
series `U` with `(1 + a² t) P̄ = (1 - q²) U` at every base point.  The Markov moves keep `U`, so
the reduced Poincaré series depends only on the closure and not on the word or the base point.

## Main results

* `ConjectureProofs.ORS.factor_mul_reducedPoincareSeries`: `(1 + a² t) P̄ = (1 - q²) U`.
* `ConjectureProofs.ORS.unreducedPoincareSeries_eq_of_equivalent`: `U` is an invariant.
* `ConjectureProofs.ORS.reducedPoincareSeries_eq_of_equivalent`: so is `P̄`, at any base points.
-/

open scoped Manifold
open LaurentPolynomial (T C)
open Soergel

noncomputable section

namespace ConjectureProofs.ORS

/-- Series in `q` over the Laurent polynomials in `t` over those in `a`. -/
abbrev Series := LaurentSeries (LaurentPolynomial (LaurentPolynomial ℤ))

/-- The exponent sum of a braid word. -/
def expSum (n : ℕ) (w : List (Fin (n - 1) × Bool)) : ℤ :=
  Multiplicative.toAdd (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w)))

/-- The monomial `a^i t^l`. -/
def mono (i l : ℤ) : LaurentPolynomial (LaurentPolynomial ℤ) := C (T i) * T l

theorem mono_mul (i l i' l' : ℤ) : mono i l * mono i' l' = mono (i + i') (l + l') := by
  simp only [mono, LaurentPolynomial.T_add, map_mul]
  ring

variable {n : ℕ}

/-- The summand of the coefficient of `q^j` at the tridegree `x`. -/
def unreducedTerm (n : ℕ) (w : List (Fin (n - 1) × Bool)) (j : ℤ) (x : ℤ × ℤ) :
    LaurentPolynomial (LaurentPolynomial ℤ) :=
  Module.finrank ℚ (tripleHomology (rouquierEH ℚ n w) x.1 (j - n + 1) x.2) •
    mono ((n : ℤ) - 2 * x.1 + expSum n w + 1) ((n : ℤ) - x.1 - x.2 + expSum n w)

theorem finite_support_unreducedTerm (w : List (Fin (n - 1) × Bool)) (j : ℤ) :
    (Function.support (unreducedTerm n w j)).Finite :=
  ((finite_tripleHomology_rouquierEH (K := ℚ) w).2.1 (j - n + 1)).subset fun x hx => by
    refine not_subsingleton_iff_nontrivial.1 fun h => hx ?_
    have := h
    rw [unreducedTerm, Module.finrank_zero_of_subsingleton, zero_smul]

/-- The Poincaré series of the triply graded homology of a word, in the normalisation of the
reduced one. -/
def unreducedPoincareSeries (n : ℕ) (w : List (Fin (n - 1) × Bool)) : Series :=
  HahnSeries.ofSuppBddBelow (fun j => ∑ᶠ x, unreducedTerm n w j x) (by
    obtain ⟨c, hc⟩ := (finite_tripleHomology_rouquierEH (K := ℚ) w).2.2
    refine ⟨c + n - 1, fun j hj => ?_⟩
    obtain ⟨x, hx⟩ : ∃ x, unreducedTerm n w j x ≠ 0 := by
      by_contra! h
      exact hj (finsum_eq_zero_of_forall_eq_zero h)
    have hne : Nontrivial (tripleHomology (rouquierEH ℚ n w) x.1 (j - n + 1) x.2) :=
      not_subsingleton_iff_nontrivial.1 fun h => hx (by
        have := h
        rw [unreducedTerm, Module.finrank_zero_of_subsingleton, zero_smul])
    have := hc ⟨x.1, x.2, hne⟩
    omega)

theorem coeff_unreducedPoincareSeries (w : List (Fin (n - 1) × Bool)) (j : ℤ) :
    (unreducedPoincareSeries n w).coeff j = ∑ᶠ x, unreducedTerm n w j x := by
  rw [unreducedPoincareSeries, HahnSeries.coeff_ofSuppBddBelow]

/-- The summand of the coefficient of `q^j` of the reduced series at the base point degrees `y`. -/
def reducedTerm (n : ℕ) (w : List (Fin (n - 1) × Bool)) (r : Fin n) (j : ℤ) (y : ℤ × ℤ) :
    LaurentPolynomial (LaurentPolynomial ℤ) :=
  Module.finrank ℚ ↥((rouquierEH ℚ n w).basepointPiece (Finset.univ.erase r) r
    (j - 2 * y.1 - n + 1) y.1 y.2) •
    mono (2 * y.1 - n + expSum n w + 1) (y.1 - y.2 + expSum n w)

theorem coeff_reducedPoincareSeries_eq (w : List (Fin (n - 1) × Bool)) (r : Fin n) (j : ℤ) :
    (reducedPoincareSeries ℚ n w r).coeff j = ∑ᶠ y, reducedTerm n w r j y := by
  obtain ⟨e, he⟩ : ∃ e, expSum n w = e := ⟨_, rfl⟩
  let g : ℤ × ℤ → ℤ × ℤ := fun y => (2 * y.1 - n + e + 1, y.1 - y.2 + e)
  have hg : Function.Injective g := fun y y' h => by
    simp only [g, Prod.mk.injEq] at h
    exact Prod.ext (by omega) (by omega)
  let F : ℤ × ℤ → LaurentPolynomial (LaurentPolynomial ℤ) := fun x =>
    Module.finrank ℚ ↥(reducedPiece ℚ n w r x.1 j x.2) • mono x.1 x.2
  have hsupp : Function.support F ⊆ Set.range g := fun x hx => by
    by_contra hc
    refine hx ?_
    have hbot : reducedPiece ℚ n w r x.1 j x.2 = ⊥ := by
      refine eq_bot_iff.2 (iSup_le fun a' => iSup_le fun l => iSup_le fun b => iSup_le fun h1 =>
        iSup_le fun h2 => iSup_le fun h3 => absurd ⟨(l, b), ?_⟩ hc)
      simp only [g]
      rw [show Multiplicative.toAdd (Braid.BraidGroup.exponentSum n
        (Braid.BraidGroup.mk n (FreeGroup.mk w))) = e from he] at h1 h3
      exact Prod.ext h1 h3
    show Module.finrank ℚ ↥(reducedPiece ℚ n w r x.1 j x.2) • mono x.1 x.2 = 0
    rw [hbot, finrank_bot, zero_smul]
  rw [coeff_reducedPoincareSeries]
  show ∑ᶠ x, F x = _
  rw [← finsum_mem_univ, finsum_mem_inter_support_eq' F Set.univ (Set.range g)
    (fun x hx => iff_of_true (Set.mem_univ x) (hsupp hx)), finsum_mem_range hg]
  refine finsum_congr fun y => ?_
  dsimp only [F, g, reducedTerm]
  rw [reducedPiece_eq_basepointPiece r he (a' := j - 2 * y.1 - n + 1) (j := y.1) (b := y.2)
    rfl (by ring) rfl, he]

/-- In each power of `q` the reduced terms at two degrees are a first difference of unreduced
ones. -/
theorem unreducedTerm_sub (w : List (Fin (n - 1) × Bool)) (r : Fin n) (j : ℤ) (y : ℤ × ℤ) :
    unreducedTerm n w j ((n : ℤ) - y.1, y.2) - unreducedTerm n w (j - 2) ((n : ℤ) - y.1, y.2) =
      reducedTerm n w r j y + mono 2 1 * reducedTerm n w r j (y.1 - 1, y.2) := by
  have h := finrank_basepointPiece_sub_eq (k := ℚ) w r (j - 2 * y.1 - n + 1) y.1 y.2
  rw [show j - 2 * y.1 - (n : ℤ) + 1 + 2 * y.1 = j - n + 1 by ring,
    show j - (n : ℤ) + 1 - 2 = j - 2 - n + 1 by ring,
    show j - 2 * y.1 - (n : ℤ) + 1 + 2 = j - 2 * (y.1 - 1) - n + 1 by ring] at h
  simp only [unreducedTerm, reducedTerm, mul_smul_comm, mono_mul]
  rw [show (n : ℤ) - 2 * ((n : ℤ) - y.1) + expSum n w + 1 = 2 * y.1 - n + expSum n w + 1 by ring,
    show (n : ℤ) - ((n : ℤ) - y.1) - y.2 + expSum n w = y.1 - y.2 + expSum n w by ring,
    show 2 + (2 * (y.1 - 1) - (n : ℤ) + expSum n w + 1) = 2 * y.1 - n + expSum n w + 1 by ring,
    show 1 + (y.1 - 1 - y.2 + expSum n w) = y.1 - y.2 + expSum n w by ring]
  simp only [← natCast_zsmul]
  rw [← sub_smul, ← add_smul, h]

theorem finite_support_reducedTerm (w : List (Fin (n - 1) × Bool)) (r : Fin n) (j : ℤ) :
    (Function.support (reducedTerm n w r j)).Finite := by
  refine (((finite_tripleHomology_rouquierEH (K := ℚ) w).2.1 (j - n + 1)).image fun x =>
    ((n : ℤ) - x.1, x.2)).subset fun y hy => ⟨((n : ℤ) - y.1, y.2), ?_, by simp⟩
  have hb : (rouquierEH ℚ n w).basepointPiece (Finset.univ.erase r) r
      (j - 2 * y.1 - n + 1) y.1 y.2 ≠ ⊥ := fun h0 =>
        hy (by rw [reducedTerm, h0, finrank_bot, zero_smul])
  have hn := nontrivial_tripleHomology_of_basepointPiece_ne_bot w r hb
  rwa [show j - 2 * y.1 - (n : ℤ) + 1 + 2 * y.1 = j - n + 1 by ring] at hn

/-- **`(1 + a² t) P̄ = (1 - q²) U`**: the unreduced series is the reduced one times the series of
the unknot, at every base point. -/
theorem factor_mul_reducedPoincareSeries (w : List (Fin (n - 1) × Bool)) (r : Fin n) :
    HahnSeries.C (1 + C (T 2) * T 1) * reducedPoincareSeries ℚ n w r =
      (1 - HahnSeries.single 2 1) * unreducedPoincareSeries n w := by
  refine HahnSeries.ext (funext fun j => ?_)
  have hU := finite_support_unreducedTerm w
  have hD := finite_support_reducedTerm w r j
  let σ : ℤ × ℤ ≃ ℤ × ℤ := (Equiv.subRight (1 : ℤ)).prodCongr (Equiv.refl ℤ)
  let τ : ℤ × ℤ ≃ ℤ × ℤ := (Equiv.subLeft (n : ℤ)).prodCongr (Equiv.refl ℤ)
  have hσ : (Function.support fun y => mono 2 1 * reducedTerm n w r j (σ y)).Finite :=
    (hD.preimage σ.injective.injOn).subset fun y hy => right_ne_zero_of_mul hy
  rw [HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul, sub_mul (1 : Series), one_mul,
    HahnSeries.coeff_sub, HahnSeries.coeff_single_mul, one_mul, coeff_unreducedPoincareSeries,
    coeff_unreducedPoincareSeries, coeff_reducedPoincareSeries_eq w r, add_mul, one_mul,
    ← finsum_sub_distrib (hU _) (hU _),
    ← finsum_comp_equiv τ (f := fun x => unreducedTerm n w j x - unreducedTerm n w (j - 2) x),
    show (C (T 2) * T 1 : LaurentPolynomial (LaurentPolynomial ℤ)) = mono 2 1 from rfl,
    mul_finsum _ (mono 2 1), ← finsum_comp_equiv σ (f := fun y => mono 2 1 * reducedTerm n w r j y),
    ← finsum_add_distrib hD hσ]
  exact finsum_congr fun y => (unreducedTerm_sub w r j y).symm

theorem expSum_stabilise (w : List (Fin (n - 1) × Bool)) (i : Fin (n + 1 - 1)) (e : Bool) :
    expSum (n + 1) ((i, e) :: w.map fun x => ((⟨x.1.val, by omega⟩ : Fin (n + 1 - 1)), x.2)) =
      expSum n w + if e then 1 else -1 := by
  simp only [expSum, Braid.BraidGroup.toAdd_exponentSum_mk, List.countP_cons, List.countP_map]
  cases e <;> simp [Function.comp_def] <;> ring

/-- Two words with the same terms up to a translation of the tridegrees have the same series. -/
theorem unreducedPoincareSeries_eq_of_equiv {n' : ℕ} {w : List (Fin (n - 1) × Bool)}
    {w' : List (Fin (n' - 1) × Bool)} (φ : ℤ × ℤ ≃ ℤ × ℤ)
    (h : ∀ j x, unreducedTerm n w j x = unreducedTerm n' w' j (φ x)) :
    unreducedPoincareSeries n w = unreducedPoincareSeries n' w' := by
  refine HahnSeries.ext (funext fun j => ?_)
  rw [coeff_unreducedPoincareSeries, coeff_unreducedPoincareSeries,
    ← finsum_comp_equiv φ (f := unreducedTerm n' w' j)]
  exact finsum_congr (h j)

/-- **The unreduced series depends only on the closure.** -/
theorem unreducedPoincareSeries_eq_of_equivalent {n n' m : ℕ} (w : List (Fin (n - 1) × Bool))
    (w' : List (Fin (n' - 1) × Bool)) (hn : 0 < n) (hn' : 0 < n')
    {K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hK : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) K)
    (hK' : Braid.IsClosure (Braid.BraidGroup.mk n' (FreeGroup.mk w')) K')
    (h : K.Equivalent K') : unreducedPoincareSeries n w = unreducedPoincareSeries n' w' := by
  let R : (Σ n, List (Fin (n - 1) × Bool)) → (Σ n, List (Fin (n - 1) × Bool)) → Prop :=
    fun x y => unreducedPoincareSeries x.1 x.2 = unreducedPoincareSeries y.1 y.2
  refine Braid.rel_of_markovEquiv R ⟨fun _ => rfl, Eq.symm, Eq.trans⟩ ?_ ?_ ?_ w w'
    (Braid.markovEquiv_of_equivalent_closures hn hn' hK hK' h)
  · intro n w w' hww'
    refine unreducedPoincareSeries_eq_of_equiv (Equiv.refl _) fun j x => ?_
    simp only [unreducedTerm, expSum, hww', Equiv.refl_apply]
    obtain ⟨f⟩ := BimoduleComplex.tripleHomology_equiv_of_homotopyEquivalent
      (homotopyEquivalent_rouquierEH_of_mk_eq ℚ n w w' hww') x.1 (j - n + 1) x.2
    rw [f.finrank_eq]
    rfl
  · intro n w₁ w₂
    refine unreducedPoincareSeries_eq_of_equiv (Equiv.refl _) fun j x => ?_
    have he : expSum n (w₁ ++ w₂) = expSum n (w₂ ++ w₁) := by
      simp only [expSum, Braid.BraidGroup.toAdd_exponentSum_mk, List.countP_append]
      push_cast
      ring
    obtain ⟨f⟩ := tripleHomology_rouquierEH_append_comm (k := ℚ) w₁ w₂ x.1 (j - n + 1) x.2
    simp only [unreducedTerm, he, Equiv.refl_apply]
    rw [f.finrank_eq]
    rfl
  · intro n hn w e
    cases e
    · refine unreducedPoincareSeries_eq_of_equiv (Equiv.refl _) fun j x => ?_
      obtain ⟨f⟩ := nonempty_tripleHomology_rouquierEH_stabilisation_neg (k := ℚ) n hn w x.1
        (j - n) x.2
      simp only [unreducedTerm, expSum_stabilise, Equiv.refl_apply, Bool.false_eq_true, if_false]
      rw [show j - ((n + 1 : ℕ) : ℤ) + 1 = j - n by push_cast; ring, f.finrank_eq]
      push_cast
      ring_nf
      rfl
    · refine unreducedPoincareSeries_eq_of_equiv
        ((Equiv.subRight (1 : ℤ)).prodCongr (Equiv.subRight (1 : ℤ))) fun j x => ?_
      obtain ⟨f⟩ := nonempty_tripleHomology_rouquierEH_stabilisation_pos (k := ℚ) n hn w x.1
        (j - n) x.2
      simp only [unreducedTerm, expSum_stabilise, Equiv.prodCongr_apply, Prod.map,
        Equiv.subRight_apply, if_true]
      rw [show j - ((n + 1 : ℕ) : ℤ) + 1 = j - n by push_cast; ring, f.finrank_eq]
      push_cast
      ring_nf
      rfl

/-- The factor `1 + a² t` is not zero. -/
theorem C_one_add_ne_zero : (HahnSeries.C (1 + C (T 2) * T 1) : Series) ≠ 0 := by
  intro h
  have h0 : (1 + C (T 2) * T 1 : LaurentPolynomial (LaurentPolynomial ℤ)) = 0 :=
    HahnSeries.C_injective (h.trans (map_zero _).symm)
  have h1 := congrArg (fun p : LaurentPolynomial (LaurentPolynomial ℤ) => p.coeff 0) h0
  simp [← LaurentPolynomial.single_eq_C_mul_T] at h1

/-- **The reduced Poincaré series depends only on the link**: two braid words with closures
equivalent in the sphere to one link have the same series at any base points. -/
theorem reducedPoincareSeries_eq_of_equivalent {n n' m : ℕ} (w : List (Fin (n - 1) × Bool))
    (w' : List (Fin (n' - 1) × Bool)) (r : Fin n) (r' : Fin n')
    {K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hK : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) K)
    (hK' : Braid.IsClosure (Braid.BraidGroup.mk n' (FreeGroup.mk w')) K')
    (h : K.Equivalent K') :
    reducedPoincareSeries ℚ n w r = reducedPoincareSeries ℚ n' w' r' := by
  refine mul_left_cancel₀ C_one_add_ne_zero ?_
  rw [factor_mul_reducedPoincareSeries, factor_mul_reducedPoincareSeries,
    unreducedPoincareSeries_eq_of_equivalent w w' r.pos r'.pos hK hK' h]

end ConjectureProofs.ORS
