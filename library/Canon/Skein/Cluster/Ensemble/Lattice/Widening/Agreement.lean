import Canon.Skein.Cluster.Ensemble.Lattice

namespace ClusterAlgebra

namespace FeedLattice

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ]

/-- The exchange matrix of the feed of a lattice form is `ε_ij := d_j (e_i, e_j)_X`, read in
`ℚ`, for every lattice form and all indices. The definition takes the floor of the rational
number `d_j (e_i, e_j)_X`; since that number is an integer (the integrality field of a lattice
form), the floor only extracts the integer and never rounds.
See more: fock-goncharov-quantum-dilogarithm, §2.3, unnumbered, formula (26). -/
theorem toFeed_ε_cast (L : FeedLattice I Λ) (i j : I) :
    ((L.toFeed.ε i j : ℤ) : ℚ) = (L.d j : ℚ) * L.form (L.basis i) (L.basis j) := by
  obtain ⟨n, hn⟩ := L.integral i j
  simp only [toFeed, Matrix.of_apply, hn, Int.floor_intCast]

/-- The multipliers of the feed of a lattice form are the multipliers `d_i` of the lattice form,
as in the quadruple `(Λ_X, (∗,∗)_X, {e_i}, {d_i})`.
See more: fock-goncharov-quantum-dilogarithm, §2.3, unnumbered, formula (26). -/
theorem toFeed_d (L : FeedLattice I Λ) : L.toFeed.d = L.d := rfl

variable [DecidableEq I]

/-- The dictionary (26) from feeds to lattice forms and back: the feed read off the lattice form
`Feed.toFeedLattice i` of a feed `i` is `i` itself, since `d_b · (e_a, e_b)_X = d_b · ε_ab / d_b`
is `ε_ab`.
See more: fock-goncharov-quantum-dilogarithm, §2.3, unnumbered, formula (26). -/
theorem toFeed_toFeedLattice (i : Feed I) : i.toFeedLattice.toFeed = i := by
  refine Feed.ext (Matrix.ext fun a b => ?_) rfl
  have hb : (i.d b : ℚ) ≠ 0 := by exact_mod_cast (i.d_pos b).ne'
  have h : (i.d b : ℚ) * i.toFeedLattice.form (Pi.basisFun ℤ I a) (Pi.basisFun ℤ I b) =
      i.ε a b := by
    simp [Feed.toFeedLattice, Pi.basisFun_apply, Pi.single_apply]
    field_simp
  exact_mod_cast (toFeed_ε_cast i.toFeedLattice a b).trans h

/-- The dictionary (26) from lattice forms to feeds and back: the coordinate isomorphism
`L.basis.equivFun : Λ_X ≃ ℤ^I` of a lattice form `L` carries the basis `{e_i}` to the standard
basis, keeps the multipliers `{d_i}`, and carries the form `(∗,∗)_X` to the form of the lattice
form `Feed.toFeedLattice L.toFeed` of its feed.
See more: fock-goncharov-quantum-dilogarithm, §2.3, unnumbered, formula (26). -/
theorem basis_equivFun_toFeedLattice_toFeed (L : FeedLattice I Λ) :
    (∀ i, L.basis.equivFun (L.basis i) = L.toFeed.toFeedLattice.basis i) ∧
      L.toFeed.toFeedLattice.d = L.d ∧
      ∀ x y, L.toFeed.toFeedLattice.form (L.basis.equivFun x) (L.basis.equivFun y) =
        L.form x y := by
  have he : ∀ k, L.basis.equivFun (L.basis k) = Pi.single k 1 := fun k => funext fun j => by
    rw [Module.Basis.equivFun_self, Pi.single_apply]
    exact if_congr eq_comm rfl rfl
  refine ⟨fun i => ?_, rfl, fun x y => ?_⟩
  · rw [he]
    exact (Pi.basisFun_apply ℤ I i).symm
  · have key : L.toFeed.toFeedLattice.form.compl₁₂ L.basis.equivFun.toLinearMap
        L.basis.equivFun.toLinearMap = L.form := L.basis.ext fun a => L.basis.ext fun b => by
      have hb : (L.d b : ℚ) ≠ 0 := by exact_mod_cast (L.d_pos b).ne'
      have hε := toFeed_ε_cast L a b
      rw [LinearMap.compl₁₂_apply]
      simp only [LinearEquiv.coe_coe, he, Feed.toFeedLattice, LinearMap.mk₂_apply,
        Pi.single_apply, Int.cast_ite, Int.cast_one, Int.cast_zero, mul_ite, mul_one, mul_zero,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, toFeed_d]
      rw [hε]
      field_simp
    exact LinearMap.congr_fun₂ key x y

end FeedLattice

end ClusterAlgebra
