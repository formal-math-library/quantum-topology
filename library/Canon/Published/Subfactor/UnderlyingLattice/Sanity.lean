/-
Tests for the λ-lattice of commuting squares under a tracial λ-lattice.
-/
import Canon.Published.Subfactor.UnderlyingLattice
import Canon.Lemmas.Links.Subfactor.ForgetTrace
import Canon.Lemmas.LambdaLattice.Clifford
import Canon.Lemmas.LambdaLattice.IndexTwo
import Canon.Lemmas.LambdaLattice.Weighted

/-!
# Tests for the λ-lattice of commuting squares under a tracial λ-lattice

* Every tracial λ-lattice has exactly one underlying lattice, and is determined by it.
* A λ-lattice of commuting squares underlies a tracial λ-lattice exactly when its union carries a
  faithful tracial state that all its expectations preserve.
* The weighted tensor lattice on the tensor powers of the two-by-two matrices, with weight `t`,
  underlies a tracial λ-lattice only for `t = 1 / 2`.
* On the Clifford lattice the expectation of the first Jones projection is one half.
-/

namespace Published.Subfactor

namespace UnderlyingLatticeSanity

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- Property. What is left of a tracial λ-lattice when its trace is forgotten is its only underlying
lattice. -/
theorem isUnderlyingLattice_iff {G : CommutingSquareLattice 𝔄} {L : LambdaLattice 𝔄} :
    IsUnderlyingLattice G L ↔ G = forgetTrace L := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨alg, condR, condL, e, modulus⟩ := G
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    simp only at h1 h2 h3 h4 h5
    obtain rfl : alg = L.alg := funext fun i => funext fun j => h1 i j
    obtain rfl : e = L.e := funext h2
    obtain rfl : modulus = L.modulus := h3
    obtain rfl : condR = fun i j => restrictCond L i (j + 1) i j :=
      funext fun i => funext fun j => LinearMap.ext fun x => Subtype.ext (h4 i j x)
    obtain rfl : condL = fun i j => restrictCond L i j (i + 1) j :=
      funext fun i => funext fun j => LinearMap.ext fun x => Subtype.ext (h5 i j x)
    rfl
  · rintro rfl
    exact ⟨fun _ _ => rfl, fun _ => rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- Property. Every tracial λ-lattice has exactly one underlying lattice. -/
theorem existsUnique_isUnderlyingLattice (L : LambdaLattice 𝔄) :
    ∃! G, IsUnderlyingLattice G L :=
  ⟨forgetTrace L, isUnderlyingLattice_iff.2 rfl, fun _ h => isUnderlyingLattice_iff.1 h⟩

/-- Property. A tracial λ-lattice is determined by its underlying lattice. -/
theorem eq_of_isUnderlyingLattice {G : CommutingSquareLattice 𝔄} {L L' : LambdaLattice 𝔄}
    (h : IsUnderlyingLattice G L) (h' : IsUnderlyingLattice G L') : L = L' :=
  LambdaLattice.eq_of_alg_eq_of_e_eq (fun i j => (h.alg_eq i j).symm.trans (h'.alg_eq i j))
    fun j => (h.e_eq j).symm.trans (h'.e_eq j)

/-- Property. A λ-lattice of commuting squares underlies a tracial λ-lattice exactly when its union
has a faithful tracial state that all its horizontal and vertical expectations preserve. -/
theorem exists_isUnderlyingLattice_iff (G : CommutingSquareLattice 𝔄) :
    (∃ L, IsUnderlyingLattice G L) ↔
      ∃ tr : 𝔄 →ₗ[ℂ] ℂ, tr 1 = 1 ∧ (∀ x y, tr (x * y) = tr (y * x)) ∧
        (∀ x, x ≠ 0 → ∃ r : ℝ, 0 < r ∧ tr (star x * x) = r) ∧
        (∀ i j (x : G.alg i (j + 1)), tr (G.condR i j x : 𝔄) = tr (x : 𝔄)) ∧
        ∀ i j (x : G.alg i j), tr (G.condL i j x : 𝔄) = tr (x : 𝔄) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨L, h⟩
    refine ⟨L.tr, L.tr_one, L.tr_mul_comm, L.tr_star_mul_self_pos, fun i j x => ?_, fun i j x => ?_⟩
    · rw [h.condR_eq, L.tr_cond]
    · rw [h.condL_eq, L.tr_cond]
  · rintro ⟨tr, h1, h2, h3, h4, h5⟩
    have h : G.IsTrace tr := ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h.toLambdaLattice, fun _ _ => rfl, fun _ => rfl, rfl, fun i j x => ?_, fun i j x => ?_⟩
    · rw [← CommutingSquareLattice.er_coe]
      exact (h.toLambdaLattice.cond_eq_of_tr_mul_eq (G.er_mem i j x)
        fun z hz => h.tr_er_mul x.2 hz).symm
    · rw [← CommutingSquareLattice.el_coe]
      exact (h.toLambdaLattice.cond_eq_of_tr_mul_eq (G.el_mem i j x)
        fun z hz => h.tr_el_mul x.2 hz).symm

/-- Example and non-example. The weighted tensor lattice on the tensor powers of the two-by-two
matrices, whose expectations integrate against the diagonal states of weights `t` and `1 - t`,
underlies a tracial λ-lattice exactly for `t = 1 / 2`. -/
theorem exists_isUnderlyingLattice_weighted_iff (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    (∃ L, IsUnderlyingLattice (CommutingSquareLattice.weighted t ht ht') L) ↔ t = 1 / 2 := by
  rw [exists_isUnderlyingLattice_iff, ← CommutingSquareLattice.exists_isTrace_weighted_iff ht ht']
  exact exists_congr fun tr => ⟨fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩⟩

/-- Example. The Clifford lattice, of modulus the square root of two, has an underlying lattice. -/
theorem exists_isUnderlyingLattice_clifford :
    ∃ G, IsUnderlyingLattice G LambdaLattice.clifford :=
  (existsUnique_isUnderlyingLattice _).exists

/-- Value. In the underlying lattice of the Clifford lattice the horizontal expectation of the
first Jones projection is one half. -/
theorem condR_eq_half_of_isUnderlyingLattice_clifford {G : CommutingSquareLattice IndexTwoAlg}
    (h : IsUnderlyingLattice G LambdaLattice.clifford) (x : G.alg 0 2)
    (hx : (x : IndexTwoAlg) = LambdaLattice.clifford.e 1) :
    (G.condR 0 1 x : IndexTwoAlg) = (1 / 2 : ℂ) • 1 := by
  rw [h.condR_eq, hx, LambdaLattice.clifford.cond_e 0 1 le_rfl]
  exact congrArg (· • 1) IndexTwoAlg.inv_sqrt_two_sq

/-- Non-example. The lattice of index two and the one with `1 - e 1` in place of its first Jones
projection `e 1` have the same algebras and the same trace, but no common underlying lattice. -/
theorem not_exists_isUnderlyingLattice_flip :
    ¬ ∃ G, IsUnderlyingLattice G LambdaLattice.indexTwo ∧
      IsUnderlyingLattice G
        (LambdaLattice.indexTwo.map (IndexTwoAlg.flip fun m => if m = 0 then 1 else 0)) := by
  rintro ⟨G, h, h'⟩
  have h1 : IndexTwoAlg.jones 1 = IndexTwoAlg.flip _ (IndexTwoAlg.jones 1) :=
    (h.e_eq 1).symm.trans (h'.e_eq 1)
  have h2 := congrArg (fun x : IndexTwoAlg => x (Finsupp.single 0 1)) h1
  rw [IndexTwoAlg.flip_apply, IndexTwoAlg.flipWeight_single, IndexTwoAlg.jones_succ 0,
    IndexTwoAlg.smul_apply, IndexTwoAlg.add_apply, IndexTwoAlg.one_def, IndexTwoAlg.gen,
    IndexTwoAlg.of_apply, IndexTwoAlg.of_apply, if_neg (Finsupp.single_ne_zero.2 one_ne_zero).symm,
    if_pos rfl, if_pos rfl, IndexTwoAlg.signOf, if_neg one_ne_zero] at h2
  norm_num at h2

/-- Property. The underlying lattice is standard exactly when the tracial λ-lattice is. -/
theorem isStandard_iff_of_isUnderlyingLattice {G : CommutingSquareLattice 𝔄} {L : LambdaLattice 𝔄}
    (h : IsUnderlyingLattice G L) : G.IsStandard ↔ L.IsStandard := by
  simp only [CommutingSquareLattice.IsStandard, LambdaLattice.IsStandard, h.alg_eq]

end UnderlyingLatticeSanity

end Published.Subfactor
