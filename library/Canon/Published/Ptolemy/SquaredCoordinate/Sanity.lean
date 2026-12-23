import Canon.Ptolemy.Decoration
import Canon.Published.Ptolemy.SquaredCoordinate
import Canon.QuantumHyperbolic.DTriangulation
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Tests for the squared Ptolemy coordinates for `SL(n, ℂ)` modulo signs

The squared coordinates are invariant under a change of frame and do not depend on the order of the
cosets. The coordinate of a vertex is `1`, and a coordinate vanishes if a coset is used twice. For a
representation in `SL(n, ℂ)` they are the squares of the Ptolemy coordinates.

For `n = 2` the group is `PSL(2, ℂ)`, and the squared coordinate of an edge vanishes exactly if its
two cosets belong to the same point of the projective line. The six squared coordinates of a
tetrahedron have square roots that satisfy the Ptolemy relation. In a triangulation with a cocycle
they give a function on the edges.
-/

namespace Published.Ptolemy.SquaredCoordinateSanity

open Matrix MatrixGroups

section General

variable {n k : ℕ}

/-- If `n` is odd, then `-1` is not in the group. -/
theorem signs_eq_bot (hn : Odd n) : signs n = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun a ha => ?_
  rcases ha with ha | ha
  · exact Subtype.ext ha
  · have h := a.2
    rw [ha, det_neg, det_one, Fintype.card_fin, hn.neg_one_pow, mul_one] at h
    norm_num at h

/-- Every tuple of cosets has representatives in `SL(n, ℂ)`. -/
theorem exists_coset_eq (x : Fin k → (SL(n, ℂ) ⧸ signs n) ⧸ unipotentModSigns n) :
    ∃ a : Fin k → SL(n, ℂ), (fun i => coset (a i)) = x := by
  choose a ha using fun i =>
    QuotientGroup.mk_surjective.comp (QuotientGroup.mk_surjective (s := signs n)) (x i)
  exact ⟨a, funext ha⟩

/-- A matrix and its negative represent the same coset. -/
theorem coset_eq_of_eq_neg {a b : SL(n, ℂ)} (h : b.1 = -a.1) : coset a = coset b := by
  refine congrArg QuotientGroup.mk (QuotientGroup.eq.2 (Or.inr ?_))
  rw [SpecialLinearGroup.coe_mul, h, mul_neg, ← SpecialLinearGroup.coe_mul, inv_mul_cancel,
    SpecialLinearGroup.coe_one]

/-- The squared coordinates are invariant under a change of the common frame. -/
theorem sqCoordinate_smul (g : SL(n, ℂ) ⧸ signs n)
    (x : Fin k → (SL(n, ℂ) ⧸ signs n) ⧸ unipotentModSigns n) (t : Fin k → ℕ)
    (ht : ∑ i, t i = n) : sqCoordinate (fun i => g • x i) t ht = sqCoordinate x t ht := by
  obtain ⟨a, rfl⟩ := exists_coset_eq x
  obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective g
  have h : initialColumns (fun i => c * a i) t ht = c.1 * initialColumns a t ht := by
    ext r s
    simp only [initialColumns, of_apply, SpecialLinearGroup.coe_mul, mul_apply]
  refine (sqCoordinate_coset (fun i => c * a i) t ht).trans ?_
  rw [sqCoordinate_coset, detColumns, h, ← submatrix_mul_equiv _ _ _ (Equiv.refl _), det_mul,
    Equiv.coe_refl, submatrix_id_id, c.2, one_mul, detColumns]

/-- The squared determinant of some vectors does not depend on their order. -/
theorem sq_det_submatrix {ι : Type*} (A : Matrix (Fin n) ι ℂ) (e e' : Fin n ≃ ι) :
    (A.submatrix id e).det ^ 2 = (A.submatrix id e').det ^ 2 := by
  have h : A.submatrix id e = (A.submatrix id e').submatrix id (e.trans e'.symm) := by
    ext i j
    simp
  rw [h, det_permute', mul_pow]
  norm_cast
  rw [Int.units_sq, Units.val_one, Int.cast_one, one_mul]

/-- The squared coordinates do not depend on the order of the cosets. -/
theorem sqCoordinate_comp (σ : Equiv.Perm (Fin k))
    (x : Fin k → (SL(n, ℂ) ⧸ signs n) ⧸ unipotentModSigns n) (t : Fin k → ℕ)
    (ht : ∑ i, t i = n) :
    sqCoordinate (x ∘ σ) (t ∘ σ) ((Equiv.sum_comp σ t).trans ht) = sqCoordinate x t ht :=
  sq_det_submatrix (initialColumns (fun i => (x i).out.out) t ht)
    (((finCongr ((Equiv.sum_comp σ t).trans ht).symm).trans finSigmaFinEquiv.symm).trans
      (Equiv.sigmaCongrLeft (β := fun i => Fin (t i)) σ)) _

/-- The squared coordinate of a vertex is `1`. -/
theorem sqCoordinate_single (x : Fin k → (SL(n, ℂ) ⧸ signs n) ⧸ unipotentModSigns n) (i : Fin k) :
    sqCoordinate x (Pi.single i n) (Fintype.sum_pi_single' i n) = 1 := by
  have hi : (Pi.single i n : Fin k → ℕ) i = n := by simp
  have he : Function.Bijective fun r : Fin n =>
      (⟨i, Fin.cast hi.symm r⟩ : Σ j, Fin ((Pi.single i n : Fin k → ℕ) j)) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun r s h => ?_, ?_⟩
    · exact Fin.cast_injective _ (eq_of_heq (Sigma.mk.inj h).2)
    · rw [Fintype.card_sigma]
      simp only [Fintype.card_fin, Fintype.sum_pi_single']
  refine (sq_det_submatrix _ _ (Equiv.ofBijective _ he)).trans ?_
  exact (congrArg (· ^ 2) (x i).out.out.2).trans (one_pow 2)

/-- If the same coset is at two places of a tuple, then the coordinates that use both places are
`0`. -/
theorem sqCoordinate_eq_zero {x : Fin k → (SL(n, ℂ) ⧸ signs n) ⧸ unipotentModSigns n} {i j : Fin k}
    (hij : i ≠ j) (hx : x i = x j) {t : Fin k → ℕ} (ht : ∑ i, t i = n) (hi : 0 < t i)
    (hj : 0 < t j) : sqCoordinate x t ht = 0 := by
  let e := (finCongr ht.symm).trans (finSigmaFinEquiv (n := t)).symm
  refine (pow_eq_zero_iff two_ne_zero).2 (det_zero_of_column_eq (i := e.symm ⟨i, 0, hi⟩)
    (j := e.symm ⟨j, 0, hj⟩) (fun h => hij (congrArg Sigma.fst (e.symm.injective h))) fun r => ?_)
  have h : initialColumns (fun i => (x i).out.out) t ht r ⟨i, 0, hi⟩ =
      initialColumns (fun i => (x i).out.out) t ht r ⟨j, 0, hj⟩ := by
    simp only [initialColumns, of_apply, hx]
    rfl
  simpa [e] using h

/-- For a decorated representation in `SL(n, ℂ)` the squared coordinates are the squares of its
Ptolemy coordinates. -/
theorem sq_eq_sqCoordinate {Y τ : Type*} [TopologicalSpace Y] {g : TetrahedralGluing τ}
    {ι : C(↥(g.idealVerticesᶜ), Y)} {y₀ : Y} (d : Ptolemy.DecoratedRepresentation g ι y₀ n)
    {c : τ → Ptolemy.Index n → ℂ} (hc : d.HasCoordinates c) (t : τ)
    (ξ : Path.Homotopic.Quotient y₀ (ι (g.centre t))) (a : Fin 4 → SL(n, ℂ))
    (ha : ∀ i, (a i : SL(n, ℂ) ⧸ Ptolemy.unipotentSubgroup n) = d.coset t ξ i)
    (p : Ptolemy.Index n) : c t p ^ 2 = sqCoordinate (fun i => coset (a i)) p.1 p.2.1 := by
  rw [hc t ξ a ha, sqCoordinate_coset]
  rfl

end General

/-- The squared coordinate of the coset of a matrix `a` and a coset with first column `(0, 1)` is
the square of the first entry of `a`. -/
theorem sqCoordinate_edge_apply {a b : SL(2, ℂ)} (h0 : b 0 0 = 0) (h1 : b 1 0 = 1) :
    sqCoordinate ![coset a, coset b] ![1, 1] sum_edge = a 0 0 ^ 2 := by
  rw [sqCoordinate_edge, h0, h1]
  ring

/-- Every complex number is the squared coordinate of an edge. -/
theorem exists_sqCoordinate_eq (z : ℂ) : ∃ x, sqCoordinate x ![1, 1] sum_edge = z := by
  obtain ⟨s, rfl⟩ := IsAlgClosed.exists_pow_nat_eq z two_pos
  by_cases hs : s = 0
  · exact ⟨![coset 1, coset 1], by rw [sqCoordinate_edge, hs]; ring⟩
  · exact ⟨![coset ⟨!![s, 0; 0, s⁻¹], by simp [det_fin_two_of, hs]⟩,
      coset ⟨!![0, -1; 1, 0], by simp [det_fin_two_of]⟩], sqCoordinate_edge_apply rfl rfl⟩

/-- A change of the coset by an upper triangular matrix multiplies the coordinate by the first
diagonal entry. -/
theorem sqCoordinate_mul (a b : SL(2, ℂ)) {d : SL(2, ℂ)} (hd : d 1 0 = 0) :
    sqCoordinate ![coset (a * d), coset b] ![1, 1] sum_edge =
      d 0 0 ^ 2 * sqCoordinate ![coset a, coset b] ![1, 1] sum_edge := by
  simp only [sqCoordinate_edge, SpecialLinearGroup.coe_mul, mul_apply, Fin.sum_univ_two, hd]
  ring

/-- The squared coordinate of an edge vanishes exactly if its two cosets belong to the same point of
the projective line. -/
theorem sqCoordinate_eq_zero_iff (a b : SL(2, ℂ)) :
    sqCoordinate ![coset a, coset b] ![1, 1] sum_edge = 0 ↔ ∃ r : ℂ, ∀ i, b i 0 = r * a i 0 := by
  rw [sqCoordinate_edge]
  constructor
  · intro h
    have h := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h)
    have ha := det_fin_two (a : Matrix (Fin 2) (Fin 2) ℂ)
    rw [a.2] at ha
    refine ⟨b 0 0 * a 1 1 - a 0 1 * b 1 0, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · linear_combination (b 0 0) * ha + a 0 1 * h
    · linear_combination (b 1 0) * ha + a 1 1 * h
  · rintro ⟨r, hr⟩
    rw [hr, hr]
    ring

/-- The squared coordinates of the six edges of a tetrahedron have square roots that satisfy the
Ptolemy relation. -/
theorem exists_ptolemy (x : Fin 4 → (SL(2, ℂ) ⧸ signs 2) ⧸ unipotentModSigns 2) :
    ∃ c : Fin 4 → Fin 4 → ℂ,
      (∀ i j, c i j ^ 2 = sqCoordinate ![x i, x j] ![1, 1] sum_edge) ∧
        c 0 3 * c 1 2 + c 0 1 * c 2 3 = c 0 2 * c 1 3 := by
  obtain ⟨a, rfl⟩ := exists_coset_eq x
  exact ⟨fun i j => a i 0 0 * a j 1 0 - a j 0 0 * a i 1 0,
    fun i j => (sqCoordinate_edge _ _).symm, by ring⟩

/-- The squared coordinate of an edge does not change if its ends are exchanged and the frame is
changed. -/
theorem sqCoordinate_edge_smul (g : SL(2, ℂ) ⧸ signs 2)
    (x y : (SL(2, ℂ) ⧸ signs 2) ⧸ unipotentModSigns 2) :
    sqCoordinate ![g • y, g • x] ![1, 1] sum_edge = sqCoordinate ![x, y] ![1, 1] sum_edge := by
  have h : ![g • y, g • x] = fun i => g • ![y, x] i :=
    funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  rw [h, sqCoordinate_smul]
  obtain ⟨a, ha⟩ := exists_coset_eq ![x, y]
  rw [← show coset (a 0) = x from congrFun ha 0, ← show coset (a 1) = y from congrFun ha 1,
    sqCoordinate_edge, sqCoordinate_edge]
  ring

/-- In a triangulation with a cocycle in `PSL(2, ℂ)` and a coset at each vertex, the squared
coordinate of an edge does not depend on the direction of the edge. -/
theorem sqCoordinate_reverse {W : Type*} [TopologicalSpace W] (T : TuraevViro.GluedTetrahedra W)
    {z : T.Tet → Fin 4 → Fin 4 → PSL(2, ℂ)} (hz : QuantumHyperbolic.IsCocycle T z)
    (x : T.Tet → Fin 4 → (SL(2, ℂ) ⧸ signs 2) ⧸ unipotentModSigns 2) (t : T.Tet) (a b : Fin 4) :
    sqCoordinate ![x t b, pslEquiv (z t b a) • x t a] ![1, 1] sum_edge =
      sqCoordinate ![x t a, pslEquiv (z t a b) • x t b] ![1, 1] sum_edge := by
  have h : z t a a = 1 := mul_eq_left.1 (hz.1 t a a a)
  rw [← sqCoordinate_edge_smul (pslEquiv (z t a b)), smul_smul, ← map_mul, hz.1, h, map_one,
    one_smul]

/-- In a triangulation with a cocycle in `PSL(2, ℂ)` and a coset at each vertex, an edge has the
same squared coordinate in all tetrahedra that contain it. -/
theorem sqCoordinate_perm {W : Type*} [TopologicalSpace W] (T : TuraevViro.GluedTetrahedra W)
    {z : T.Tet → Fin 4 → Fin 4 → PSL(2, ℂ)} (hz : QuantumHyperbolic.IsCocycle T z)
    {x : T.Tet → Fin 4 → (SL(2, ℂ) ⧸ signs 2) ⧸ unipotentModSigns 2}
    (hx : ∀ (f : T.Face) (a : Fin 4), a ≠ (T.side (f, false)).2 →
      x (T.side (f, true)).1 (T.perm f a) = x (T.side (f, false)).1 a)
    (f : T.Face) {a b : Fin 4} (ha : a ≠ (T.side (f, false)).2) (hb : b ≠ (T.side (f, false)).2) :
    sqCoordinate ![x (T.side (f, true)).1 (T.perm f a),
        pslEquiv (z (T.side (f, true)).1 (T.perm f a) (T.perm f b)) •
          x (T.side (f, true)).1 (T.perm f b)] ![1, 1] sum_edge =
      sqCoordinate ![x (T.side (f, false)).1 a,
        pslEquiv (z (T.side (f, false)).1 a b) • x (T.side (f, false)).1 b] ![1, 1] sum_edge := by
  rw [hx f a ha, hx f b hb, hz.2 f a b ha hb]

end Published.Ptolemy.SquaredCoordinateSanity
