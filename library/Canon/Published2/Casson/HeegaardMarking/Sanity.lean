/-
Tests for markings of a Heegaard splitting.
-/
import Canon.TopologicalTheories.SkeinFloer.SplittingMarking
import Canon.Lemmas.Casson.HomologyMatrix
import Canon.Lemmas.Links2.CliffordCrossing
import Canon.Lemmas.Manifold3.HeegaardVanKampen
import Canon.Published2.Casson.HeegaardMarking

/-!
# Tests for markings of a Heegaard splitting

The real example is the Clifford torus in the 3-sphere, with its two coordinate circles.  The second
circle crosses the first one positively (`crossPositively_clifford`), and in the other order they do
not cross positively (`not_crossPositively_clifford`): two classes that cross positively and span
the homology of the torus have winding numbers of determinant one (`det_pos_of_crossPositively`).
So the splitting has a marking (`cliffordMarking`), whose matrix exchanges the two coordinates
(`homologyMatrix_cliffordMarking`), and the first pair of every marking of it has winding numbers of
determinant one (`det_winding_eq_one`).

For every marking of every splitting of a simply connected 3-manifold the matrix is invertible over
the integers (`isUnit_det_homologyMatrix`): it presents the first homology of the manifold.

The markings by words, without an orientation, of `FarTopology.SkeinFloer.SplittingMarking` are
markings here as soon as the first pair crosses positively (`ofSplittingMarking`).
-/

namespace Published2.Casson.HeegaardMarkingTest

open Set Filter Topology Manifold3
open scoped Manifold ContDiff unitInterval
open Published2.Clifford

/-! ### Crossings on the Clifford torus -/

/-- **A positive crossing.** On the Clifford torus, oriented as the boundary of the solid torus
where the second pair of coordinates is the larger one, the second coordinate circle crosses the
first one positively. -/
theorem crossPositively_clifford :
    CrossPositively (Manifold.sphereOrientation 3) (cliffordClass 1 0) (cliffordClass 0 1) :=
  ⟨_, _, _, isDiscChart_clifford, cliffordChart_zero, rfl, rfl,
    fun _ _ => endpoints_of_cliffordLoop_eq,
    crossing.mono fun _ ⟨r, hr, h⟩ => ⟨r, hr, r, hr, r, hr, r, hr, h⟩⟩

/-- **The sign of a positive crossing.** If two classes on the Clifford torus cross positively, the
determinant of their winding numbers is positive, if it is not zero. -/
theorem det_pos_of_crossPositively {k l k' l' : ℤ}
    (h : CrossPositively (Manifold.sphereOrientation 3) (cliffordClass k l) (cliffordClass k' l'))
    (hdet : k * l' - l * k' ≠ 0) : 0 < k * l' - l * k' := by
  obtain ⟨ψ, p, q, hψ, hψ0, hp, hq, hpq, hloc⟩ := h
  exact det_pos hψ hψ0 hp hq hpq hloc hdet

/-- In the other order the two coordinate circles do not cross positively. -/
theorem not_crossPositively_clifford :
    ¬ CrossPositively (Manifold.sphereOrientation 3) (cliffordClass 0 1) (cliffordClass 1 0) :=
  fun h => absurd (det_pos_of_crossPositively h (by decide)) (by decide)

/-! ### A marking of the Clifford splitting -/

/-- **A marking of the Clifford splitting of the 3-sphere**, by the two coordinate circles of the
torus and the core circles of the two solid tori. -/
noncomputable def cliffordMarking :
    HeegaardMarking (Manifold.sphereOrientation 3) isHeegaardSplitting_clifford_sphere where
  base := cliffordBase
  a _ := cliffordClass 1 0
  b _ := cliffordClass 0 1
  isStandardGenerators := isStandardGenerators_of_surjective fun γ =>
    ⟨FreeGroup.of (Sum.inl 0) ^ (cliffordEquiv γ).1.toAdd *
      FreeGroup.of (Sum.inr 0) ^ (cliffordEquiv γ).2.toAdd, by
        rw [map_mul, map_zpow, map_zpow, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
        exact zpow_mul_zpow_cliffordClass γ⟩
  crossPositively _ := crossPositively_clifford
  fst := lowerBasis
  snd := upperBasis

/-- The first coordinate circle bounds in the first solid torus and runs once round the second one,
and the second circle does the opposite. -/
theorem homologyMatrix_cliffordMarking :
    cliffordMarking.homologyMatrix = (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) := by
  ext i j
  fin_cases i <;> fin_cases j
  exacts [exponentSum_lowerBasis 1 0 0, exponentSum_lowerBasis 0 1 0, exponentSum_upperBasis 1 0 0,
    exponentSum_upperBasis 0 1 0]

open Casson.CliffordSplitting in
/-- **Every marking of the Clifford splitting respects the orientation**: the winding numbers of its
first pair of generators round the two solid tori have determinant one. -/
theorem det_winding_eq_one
    (m : HeegaardMarking (Manifold.sphereOrientation 3) isHeegaardSplitting_clifford_sphere)
    (hm : m.base = cliffordBase) :
    (winding upperAngle _ (FundamentalGroup.map (.inclusion inter_subset_right) m.base
          (m.a 0))).toAdd *
        (winding cliffordLowerAngle _ (FundamentalGroup.map (.inclusion inter_subset_left) m.base
          (m.b 0))).toAdd -
      (winding cliffordLowerAngle _ (FundamentalGroup.map (.inclusion inter_subset_left) m.base
          (m.a 0))).toAdd *
        (winding upperAngle _ (FundamentalGroup.map (.inclusion inter_subset_right) m.base
          (m.b 0))).toAdd = 1 := by
  obtain ⟨base, a, b, hab, hcross, x₁, x₂⟩ := m
  obtain rfl : base = cliffordBase := hm
  have hcl : ∀ γ : FundamentalGroup ↥(cliffordLowerSide ∩ cliffordUpperSide) cliffordBase,
      ∃ k l : ℤ, γ = cliffordClass k l := fun γ =>
    ⟨_, _, cliffordEquiv.injective (cliffordEquiv_cliffordClass _ _).symm⟩
  obtain ⟨k, l, ha⟩ := hcl (a 0)
  obtain ⟨k', l', hb⟩ := hcl (b 0)
  have hpos := hcross one_pos
  simp only [Fin.zero_eta] at hpos
  rw [ha, hb] at hpos
  simp only [ha, hb, winding_cliffordClass]
  show k * l' - l * k' = 1
  -- a linear function of the winding numbers is a multiple of `d` if it is one on the generators
  have key : ∀ d x y : ℤ, d ∣ x * k + y * l → d ∣ x * k' + y * l' → d ∣ x ∧ d ∣ y := by
    intro d x y h1 h2
    let f' : Multiplicative ℤ × Multiplicative ℤ →* Multiplicative ℤ :=
      (zpowGroupHom x).comp (MonoidHom.fst _ _) * (zpowGroupHom y).comp (MonoidHom.snd _ _)
    let f := f'.comp cliffordEquiv.toMonoidHom
    have hf : ∀ k l : ℤ, f (cliffordClass k l) = .ofAdd (x * k + y * l) := fun k l => by
      show (cliffordEquiv (cliffordClass k l)).1 ^ x * (cliffordEquiv (cliffordClass k l)).2 ^ y = _
      rw [cliffordEquiv_cliffordClass, ← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add, smul_eq_mul,
        smul_eq_mul]
    let S := (Subgroup.zpowers (Multiplicative.ofAdd d)).comap f
    have hS : ∀ k l : ℤ, cliffordClass k l ∈ S ↔ d ∣ x * k + y * l := fun k l => by
      rw [Subgroup.mem_comap, hf, Subgroup.mem_zpowers_iff]
      refine exists_congr fun j => ?_
      rw [← ofAdd_zsmul, smul_eq_mul, Multiplicative.ofAdd.injective.eq_iff, eq_comm, mul_comm j]
    have hle : (FreeGroup.lift (Sum.elim a b)).range ≤ S := FreeGroup.range_lift_le (by
      rintro _ ⟨i | i, rfl⟩
      · rw [Subsingleton.elim i 0, Sum.elim_inl, ha]
        exact (hS k l).2 h1
      · rw [Subsingleton.elim i 0, Sum.elim_inr, hb]
        exact (hS k' l').2 h2)
    have htop : ∀ γ, γ ∈ S := fun γ => hle (hab.1 γ)
    exact ⟨by simpa using (hS 1 0).1 (htop _), by simpa using (hS 0 1).1 (htop _)⟩
  have h1 := key (k * l' - l * k') l (-k) ⟨0, by ring⟩ ⟨-1, by ring⟩
  have h2 := key (k * l' - l * k') l' (-k') ⟨1, by ring⟩ ⟨0, by ring⟩
  have h0 : k * l' - l * k' ≠ 0 := fun h0 => by
    rw [h0, zero_dvd_iff, zero_dvd_iff, neg_eq_zero] at h1 h2
    have h3 := (key 0 1 0 (by simp [h1]) (by simp [h2])).1
    exact one_ne_zero (zero_dvd_iff.1 h3)
  have hp := det_pos_of_crossPositively hpos h0
  have h3 : (k * l' - l * k') * (k * l' - l * k') ∣ (k * l' - l * k') * 1 := by
    have := dvd_sub (mul_dvd_mul (dvd_neg.1 h1.2) h2.1) (mul_dvd_mul h1.1 (dvd_neg.1 h2.2))
    rwa [mul_one]
  exact Int.eq_one_of_dvd_one hp.le ((mul_dvd_mul_iff_left h0).1 h3)

/-! ### The homology matrix -/

/-- A homomorphism of a free group to a commutative group, by its values and the exponent sums. -/
theorem toAdd_lift_eq_sum {n : ℕ} {F R : Type*} [Group F] [Ring R] (x : FreeGroupBasis (Fin n) F)
    (φ : Fin n → R) (γ : F) :
    Multiplicative.toAdd (x.lift (fun i => Multiplicative.ofAdd (φ i)) γ) =
      ∑ i, φ i * Casson.IsCassonOrientation.exponentSum x γ i := by
  let f : F →* Multiplicative R :=
    { toFun := fun γ => .ofAdd (∑ i, φ i * Casson.IsCassonOrientation.exponentSum x γ i)
      map_one' := by simp [Casson.exponentSum_one]
      map_mul' := fun γ δ => by
        simp [Casson.exponentSum_mul, mul_add, Finset.sum_add_distrib] }
  have h : x.lift (fun i => Multiplicative.ofAdd (φ i)) = f := x.ext_hom _ _ fun i => by
    refine Multiplicative.toAdd.injective ?_
    show _ = ∑ j, φ j * Casson.IsCassonOrientation.exponentSum x (x i) j
    simp [Casson.exponentSum_basis, Pi.single_apply]
  rw [h]
  rfl

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M} {g : ℕ} {H₁ H₂ : Set M}
  {hs : Manifold3.IsHeegaardSplitting g H₁ H₂}

/-- **The matrix presents the homology of the 3-manifold**, here the trivial one: for every marking
of every splitting of a simply connected 3-manifold the homology matrix is invertible over the
integers. -/
theorem isUnit_det_homologyMatrix [SimplyConnectedSpace M] (m : HeegaardMarking o hs) :
    IsUnit m.homologyMatrix.det := by
  by_contra hdet
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (n := m.homologyMatrix.det.natAbs)
    fun h => hdet (Int.isUnit_iff_natAbs_eq.2 h)
  have : Fact p.Prime := ⟨hp⟩
  have hdet0 : (m.homologyMatrix.map (Int.cast : ℤ → ZMod p)).det = 0 := by
    have h := (Int.castRingHom (ZMod p)).map_det m.homologyMatrix
    rw [RingHom.mapMatrix_apply] at h
    exact h.symm.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (Int.natCast_dvd.2 hpd))
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet0
  let φ₁ : Fin g → ZMod p := fun i => v ⟨i, by omega⟩
  let φ₂ : Fin g → ZMod p := fun i => -v ⟨g + i, by omega⟩
  -- the columns of the matrix
  have hcol : ∀ (i : Fin g) (e : Fin 2) (γ : FundamentalGroup ↥(H₁ ∩ H₂) m.base),
      ![m.a i, m.b i] e = γ →
        Multiplicative.toAdd (m.fst.lift (fun i => Multiplicative.ofAdd (φ₁ i))
          (FundamentalGroup.map (.inclusion inter_subset_left) m.base γ)) =
        Multiplicative.toAdd (m.snd.lift (fun i => Multiplicative.ofAdd (φ₂ i))
          (FundamentalGroup.map (.inclusion inter_subset_right) m.base γ)) := by
    rintro i e γ rfl
    refine (toAdd_lift_eq_sum _ _ _).trans (Eq.trans ?_ (toAdd_lift_eq_sum _ _ _).symm)
    have hs := congrFun hv ((finProdFinEquiv (i, e)).cast (Nat.mul_comm g 2))
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at hs
    rw [← (finCongr (two_mul g).symm).sum_comp, Fin.sum_univ_add] at hs
    simp [HeegaardMarking.homologyMatrix, Casson.IsCassonOrientation.homologyMatrix, Fin.castAdd,
      Fin.castLE, Fin.natAdd] at hs
    have h1 : (finProdFinEquiv (i, e)).divNat = i :=
      congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i, e))
    have h2 : (finProdFinEquiv (i, e)).modNat = e :=
      congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (i, e))
    rw [h1, h2] at hs
    simp only [φ₁, φ₂, neg_mul, Finset.sum_neg_distrib]
    exact eq_neg_of_add_eq_zero_left hs
  let f₁ : FundamentalGroup ↥H₁ ⟨m.base, m.base.2.1⟩ →* Multiplicative (ZMod p) :=
    m.fst.lift fun i => Multiplicative.ofAdd (φ₁ i)
  let f₂ : FundamentalGroup ↥H₂ ⟨m.base, m.base.2.2⟩ →* Multiplicative (ZMod p) :=
    m.snd.lift fun i => Multiplicative.ofAdd (φ₂ i)
  let F₁ : FundamentalGroup ↥(H₁ ∩ H₂) m.base →* Multiplicative (ZMod p) :=
    f₁.comp (FundamentalGroup.map (.inclusion inter_subset_left) m.base)
  let F₂ : FundamentalGroup ↥(H₁ ∩ H₂) m.base →* Multiplicative (ZMod p) :=
    f₂.comp (FundamentalGroup.map (.inclusion inter_subset_right) m.base)
  have hF : F₁.comp (FreeGroup.lift (Sum.elim m.a m.b)) =
      F₂.comp (FreeGroup.lift (Sum.elim m.a m.b)) := by
    refine FreeGroup.ext_hom _ _ ?_
    rintro (i | i)
    · rw [MonoidHom.comp_apply, MonoidHom.comp_apply, FreeGroup.lift_apply_of]
      exact Multiplicative.toAdd.injective (hcol i 0 _ rfl)
    · rw [MonoidHom.comp_apply, MonoidHom.comp_apply, FreeGroup.lift_apply_of]
      exact Multiplicative.toAdd.injective (hcol i 1 _ rfl)
  obtain ⟨e₁, e₂⟩ := hs.eq_one_of_simplyConnected m.base.2 f₁ f₂ (MonoidHom.ext fun γ => by
    obtain ⟨w, rfl⟩ := m.isStandardGenerators.1 γ
    exact DFunLike.congr_fun hF w)
  refine hv0 (funext fun q => ?_)
  by_cases hq : (q : ℕ) < g
  · have h : f₁ (m.fst ⟨q, hq⟩) = .ofAdd (v q) :=
      (m.fst.lift_apply_apply _ _).trans (by rw [FreeGroupBasis.repr_apply_coe, FreeGroup.lift_apply_of])
    rw [e₁, MonoidHom.one_apply] at h
    exact (congrArg Multiplicative.toAdd h).symm
  · have h : f₂ (m.snd ⟨q - g, by omega⟩) = .ofAdd (-v ⟨g + (q - g), by omega⟩) :=
      (m.snd.lift_apply_apply _ _).trans (by rw [FreeGroupBasis.repr_apply_coe, FreeGroup.lift_apply_of])
    rw [e₂, MonoidHom.one_apply] at h
    simpa [show g + ((q : ℕ) - g) = q by omega] using (congrArg Multiplicative.toAdd h).symm

/-! ### Markings without an orientation -/

/-- **Comparison with the markings without an orientation.** A marking of the splitting by words in
standard generators is a marking in the present sense, as soon as its first pair of generators
crosses positively. -/
noncomputable def ofSplittingMarking (m : FarTopology.SkeinFloer.SplittingMarking g H₁ H₂)
    (hm : ∀ h : 0 < g, CrossPositively o (m.surfaceGroup (.of (Sum.inl ⟨0, h⟩)))
      (m.surfaceGroup (.of (Sum.inr ⟨0, h⟩)))) : HeegaardMarking o hs where
  base := m.base
  a i := m.surfaceGroup (.of (Sum.inl i))
  b i := m.surfaceGroup (.of (Sum.inr i))
  isStandardGenerators := by
    have h := SU2Rep.isStandardGenerators_presentedGroup g
    have hr : Surface.surfaceRelator g = SU2Rep.commutatorProd
        (fun j : Fin g => FreeGroup.of (Sum.inl j : Fin g ⊕ Fin g))
        (fun j : Fin g => FreeGroup.of (Sum.inr j)) g := by
      simp [Surface.surfaceRelator, SU2Rep.commutatorProd, List.take_of_length_le]
    rw [← hr] at h
    exact h.map_mulEquiv m.surfaceGroup
  crossPositively := hm
  fst := .ofRepr (MulEquiv.ofBijective _ m.fst_basis).symm
  snd := .ofRepr (MulEquiv.ofBijective _ m.snd_basis).symm

/-- The free generators of the handlebodies are the images of the words. -/
theorem ofSplittingMarking_fst (m : FarTopology.SkeinFloer.SplittingMarking g H₁ H₂)
    (hm : ∀ h : 0 < g, CrossPositively o (m.surfaceGroup (.of (Sum.inl ⟨0, h⟩)))
      (m.surfaceGroup (.of (Sum.inr ⟨0, h⟩)))) (j : Fin g) :
    (ofSplittingMarking (hs := hs) m hm).fst j = FundamentalGroup.map (.inclusion inter_subset_left)
      m.base (m.surfaceGroup (FarTopology.SkeinFloer.surfaceClass g (m.fstWord j))) :=
  FreeGroup.lift_apply_of (f := fun j => FarTopology.SkeinFloer.inclusionMap inter_subset_left m.base
    (m.surfaceGroup (FarTopology.SkeinFloer.surfaceClass g (m.fstWord j))))

end Published2.Casson.HeegaardMarkingTest
