import Canon.Subfactor.Conjugacy
import Canon.Lemmas.VonNeumann.Basic
import Canon.Lemmas.VonNeumann.DiagonalOperators
import Canon.Lemmas.VonNeumann.UnitaryTransfer
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Tests for conjugate inclusions

* Conjugacy is an equivalence relation.
* An inclusion of an algebra in itself is conjugate only to such inclusions.
* For inclusions `N ⊆ M` and `P ⊆ Q` the relation says that some star-isomorphism of `M` onto `Q`
  maps the set `N` onto the set `P`.
* A unitary `e` makes every inclusion `N ⊆ M` conjugate to its spatial image, the inclusion of
  `e N e⁻¹` in `e M e⁻¹`.
* An isometry carries the scalars in all operators of one space onto those of another, and the
  scalars in themselves are conjugate on any two nonzero spaces, whatever their dimensions: no
  spatial implementation is asked.
* The scalars in the operators of the plane are not conjugate to the operators in themselves,
  and an isomorphism of the larger algebras that maps the smaller one only into the other one is
  not enough.
* The algebra of a projection of rank `1` and that of one of rank `2` in the operators of `ℂ⁴` are
  isomorphic and their inclusions are not conjugate; the flip of two coordinates of `ℂ³` makes the
  inclusions of the different algebras of two coordinate projections conjugate.
* The scalars in the operators of the plane are not conjugate to the scalars in the diagonal
  operators of a four-dimensional space, although the larger algebras have equal dimension: the
  product matters.
-/

namespace Subfactor

universe u v w

open VonNeumannAlgebra

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {L : Type w} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

/-- Every inclusion is conjugate to itself. -/
theorem AreConjugate.refl (N M : VonNeumannAlgebra H) : AreConjugate N M N M :=
  ⟨StarAlgEquiv.refl _ _, fun _ => Iff.rfl⟩

/-- Conjugacy is symmetric. -/
theorem AreConjugate.symm {N M : VonNeumannAlgebra H} {P Q : VonNeumannAlgebra K}
    (h : AreConjugate N M P Q) : AreConjugate P Q N M := by
  obtain ⟨θ, hθ⟩ := h
  exact ⟨θ.symm, fun y => by simpa using (hθ (θ.symm y)).symm⟩

/-- Conjugacy is transitive. -/
theorem AreConjugate.trans {N M : VonNeumannAlgebra H} {P Q : VonNeumannAlgebra K}
    {A B : VonNeumannAlgebra L} (h : AreConjugate N M P Q) (h' : AreConjugate P Q A B) :
    AreConjugate N M A B := by
  obtain ⟨θ, hθ⟩ := h
  obtain ⟨θ', hθ'⟩ := h'
  exact ⟨θ.trans θ', fun x => (hθ' (θ x)).trans (hθ x)⟩

/-- For inclusions the relation is the source's: some star-isomorphism of `M` onto `Q` has `P` as
the image of `N`. -/
theorem areConjugate_iff_image {N M : VonNeumannAlgebra H} {P Q : VonNeumannAlgebra K}
    (hNM : N ≤ M) (hPQ : P ≤ Q) :
    AreConjugate N M P Q ↔ ∃ θ : M.toStarSubalgebra ≃⋆ₐ[ℂ] Q.toStarSubalgebra,
      {y : K →L[ℂ] K | ∃ a, ∃ ha : a ∈ N, (θ ⟨a, hNM ha⟩ : K →L[ℂ] K) = y} =
        {y : K →L[ℂ] K | y ∈ P} := by
  refine exists_congr fun θ => ⟨fun h => ?_, fun h x => ?_⟩
  · ext y
    refine ⟨fun ⟨a, ha, hy⟩ => hy ▸ (h ⟨a, hNM ha⟩).2 ha, fun hy => ?_⟩
    exact ⟨(θ.symm ⟨y, hPQ hy⟩).1, (h _).1 (by simpa using hy), by simp⟩
  · refine ⟨fun hx => ?_, fun hx => h.subset ⟨x.1, hx, rfl⟩⟩
    obtain ⟨a, ha, hax⟩ := h.symm.subset hx
    have he : (⟨a, hNM ha⟩ : M.toStarSubalgebra) = x := EquivLike.injective θ (Subtype.ext hax)
    rw [← he]
    exact ha

/-- A unitary `e` of `H` onto `K` carries every inclusion `N ⊆ M` on `H` to the inclusion of
`P = e N e⁻¹` in `Q = e M e⁻¹` on `K`, and these two inclusions are conjugate. -/
theorem exists_areConjugate_spatialImage (e : H ≃ₗᵢ[ℂ] K) {N M : VonNeumannAlgebra H}
    (hNM : N ≤ M) :
    ∃ P Q : VonNeumannAlgebra K, (P : Set (K →L[ℂ] K)) = e.conjStarAlgEquiv '' N ∧
      (Q : Set (K →L[ℂ] K)) = e.conjStarAlgEquiv '' M ∧ P ≤ Q ∧ AreConjugate N M P Q := by
  obtain ⟨P, hP⟩ := exists_map_conj e N
  obtain ⟨Q, hQ⟩ := exists_map_conj e M
  let φ : M.toStarSubalgebra →⋆ₐ[ℂ] Q.toStarSubalgebra :=
    ((e.conjStarAlgEquiv : (H →L[ℂ] H) →⋆ₐ[ℂ] (K →L[ℂ] K)).comp
      M.toStarSubalgebra.subtype).codRestrict Q.toStarSubalgebra
      fun x => (conj_mem_iff_of_coe_eq hQ x).2 x.2
  refine ⟨P, Q, hP, hQ, hP.subset.trans ((Set.image_mono hNM).trans hQ.superset),
    StarAlgEquiv.ofBijective φ ⟨fun x y h => Subtype.ext
      (EquivLike.injective e.conjStarAlgEquiv (congrArg Subtype.val h)), fun y => ?_⟩,
    fun x => conj_mem_iff_of_coe_eq hP x⟩
  obtain ⟨x, hx, h⟩ := hQ.subset y.2
  exact ⟨⟨x, hx⟩, Subtype.ext h⟩

/-- An isometry of Hilbert spaces makes the scalars in all operators of one conjugate to the
scalars in all operators of the other. -/
theorem areConjugate_of_linearIsometryEquiv (e : H ≃ₗᵢ[ℂ] K) :
    AreConjugate (scalarOperators H) (allOperators H) (scalarOperators K) (allOperators K) := by
  let θ : (allOperators H).toStarSubalgebra ≃⋆ₐ[ℂ] (allOperators K).toStarSubalgebra :=
    { toFun := fun x => ⟨e.conjStarAlgEquiv x, mem_allOperators _⟩
      invFun := fun y => ⟨e.conjStarAlgEquiv.symm y, mem_allOperators _⟩
      left_inv := fun x => Subtype.ext (e.conjStarAlgEquiv.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.conjStarAlgEquiv.apply_symm_apply y.1)
      map_mul' := fun x y => Subtype.ext (map_mul e.conjStarAlgEquiv x.1 y.1)
      map_add' := fun x y => Subtype.ext (map_add e.conjStarAlgEquiv x.1 y.1)
      map_star' := fun x => Subtype.ext (map_star e.conjStarAlgEquiv x.1)
      map_smul' := fun c x => Subtype.ext (map_smul e.conjStarAlgEquiv c x.1) }
  refine ⟨θ, fun x => ?_⟩
  change e.conjStarAlgEquiv x.1 ∈ scalarOperators K ↔ _
  simp only [mem_scalarOperators]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, EquivLike.injective e.conjStarAlgEquiv (by rw [hc, map_smul, map_one])⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, by rw [hc, map_smul, map_one]⟩

/-- The scalars in themselves on two nonzero spaces are conjugate, also when the spaces have
different dimensions: the star-isomorphism need not be given by an isometry of the spaces. -/
theorem areConjugate_scalarOperators_self [Nontrivial H] [Nontrivial K] :
    AreConjugate (scalarOperators H) (scalarOperators H) (scalarOperators K)
      (scalarOperators K) := by
  have bH : Function.Bijective (StarAlgHom.ofId ℂ (scalarOperators H).toStarSubalgebra) := by
    refine ⟨(algebraMap ℂ _).injective, fun y => ?_⟩
    obtain ⟨c, hc⟩ := (mem_scalarOperators (H := H)).1 y.2
    exact ⟨c, Subtype.ext ((Algebra.algebraMap_eq_smul_one c).trans hc.symm)⟩
  have bK : Function.Bijective (StarAlgHom.ofId ℂ (scalarOperators K).toStarSubalgebra) := by
    refine ⟨(algebraMap ℂ _).injective, fun y => ?_⟩
    obtain ⟨c, hc⟩ := (mem_scalarOperators (H := K)).1 y.2
    exact ⟨c, Subtype.ext ((Algebra.algebraMap_eq_smul_one c).trans hc.symm)⟩
  exact ⟨(StarAlgEquiv.ofBijective _ bH).symm.trans (StarAlgEquiv.ofBijective _ bK),
    fun x => iff_of_true (Subtype.coe_prop _) x.2⟩

/-- A closed instance in different dimensions: the scalars on the line and on the plane. -/
theorem areConjugate_scalarOperators_line_plane :
    AreConjugate (scalarOperators (EuclideanSpace ℂ (Fin 1)))
      (scalarOperators (EuclideanSpace ℂ (Fin 1))) (scalarOperators (EuclideanSpace ℂ (Fin 2)))
      (scalarOperators (EuclideanSpace ℂ (Fin 2))) :=
  areConjugate_scalarOperators_self

/-- An inclusion conjugate to an algebra in itself has its two algebras equal. -/
theorem AreConjugate.le_of_self {M : VonNeumannAlgebra H} {P Q : VonNeumannAlgebra K}
    (h : AreConjugate M M P Q) : ∀ y ∈ Q, y ∈ P := by
  obtain ⟨θ, hθ⟩ := h
  intro y hy
  have := (hθ (θ.symm ⟨y, hy⟩)).2 (θ.symm ⟨y, hy⟩).2
  simpa using this

/-- The scalars in the operators of the plane and the operators of the plane in themselves are
not conjugate, in either order, although the scalars are among the operators. -/
theorem not_areConjugate_scalarOperators :
    ¬ AreConjugate (scalarOperators (EuclideanSpace ℂ (Fin 2)))
        (allOperators (EuclideanSpace ℂ (Fin 2))) (allOperators (EuclideanSpace ℂ (Fin 2)))
        (allOperators (EuclideanSpace ℂ (Fin 2))) ∧
      ¬ AreConjugate (allOperators (EuclideanSpace ℂ (Fin 2)))
        (allOperators (EuclideanSpace ℂ (Fin 2))) (scalarOperators (EuclideanSpace ℂ (Fin 2)))
        (allOperators (EuclideanSpace ℂ (Fin 2))) := by
  have key : ¬ AreConjugate (allOperators (EuclideanSpace ℂ (Fin 2)))
      (allOperators (EuclideanSpace ℂ (Fin 2))) (scalarOperators (EuclideanSpace ℂ (Fin 2)))
      (allOperators (EuclideanSpace ℂ (Fin 2))) := by
    intro h
    let P : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      innerSL ℂ (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) |>.smulRight
        (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
    obtain ⟨c, hc⟩ := (mem_scalarOperators (H := EuclideanSpace ℂ (Fin 2))).1
      (h.le_of_self P (mem_allOperators P))
    have h0 := congrArg (fun T => T (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) 0) hc
    have h1 := congrArg (fun T => T (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) 1) hc
    simp [P, EuclideanSpace.inner_single_left] at h0 h1
    rw [← h1] at h0
    simp at h0
  exact ⟨fun h => key h.symm, key⟩

/-- The operators of the plane and the diagonal operators in four dimensions have the same
dimension, but with the scalars in them they are not conjugate: the latter commute. -/
theorem not_areConjugate_plane_diagonal :
    ¬ AreConjugate (scalarOperators (EuclideanSpace ℂ (Fin 2)))
        (allOperators (EuclideanSpace ℂ (Fin 2))) (scalarOperators (EuclideanSpace ℂ (Fin 4)))
        (diagonalOperators (EuclideanSpace.basisFun (Fin 4) ℂ)) := by
  rintro ⟨θ, -⟩
  let e : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun i => EuclideanSpace.single i (1 : ℂ)
  let A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    InnerProductSpace.rankOne ℂ (e 0) (e 1)
  let B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    InnerProductSpace.rankOne ℂ (e 1) (e 0)
  have hcomm : ∀ x y : (diagonalOperators
      (EuclideanSpace.basisFun (Fin 4) ℂ)).toStarSubalgebra, x * y = y * x := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    refine Subtype.ext (ext_orthonormalBasis (EuclideanSpace.basisFun (Fin 4) ℂ) fun j => ?_)
    change x (y _) = y (x _)
    obtain ⟨c, hc⟩ : ∃ c : ℂ, x (EuclideanSpace.basisFun (Fin 4) ℂ j) =
        c • EuclideanSpace.basisFun (Fin 4) ℂ j := ⟨_, mem_diagonalOperators.1 hx j⟩
    obtain ⟨d, hd⟩ : ∃ d : ℂ, y (EuclideanSpace.basisFun (Fin 4) ℂ j) =
        d • EuclideanSpace.basisFun (Fin 4) ℂ j := ⟨_, mem_diagonalOperators.1 hy j⟩
    rw [hc, hd, map_smul, map_smul, hc, hd, smul_comm]
  have h : A * B = B * A := by
    have h1 := hcomm (θ ⟨A, mem_allOperators A⟩) (θ ⟨B, mem_allOperators B⟩)
    rw [← map_mul, ← map_mul] at h1
    exact congrArg Subtype.val (EquivLike.injective θ h1)
  have h0 := congrArg (fun T => T (e 0) 0) h
  simp [A, B, e, EuclideanSpace.inner_single_left] at h0

open Matrix

/-- The projection on the class `true` of `f`. -/
noncomputable def classProj {n : ℕ} (f : Fin n → Bool) :
    Matrix (Fin n) (Fin n) ℂ :=
  diagonal fun i => if f i then 1 else 0

/-- The von Neumann algebra of the operators on `ℂⁿ` that are given by diagonal matrices constant
on the classes of `f`: the commutant of the operators that commute with the projections on them. -/
noncomputable def classAlgebra {n : ℕ} (f : Fin n → Bool) :
    VonNeumannAlgebra (EuclideanSpace ℂ (Fin n)) :=
  (ofCommutant {toEuclideanCLM (𝕜 := ℂ) (classProj f)}).commutant

/-- The projection lies in its algebra. -/
theorem classProj_mem {n : ℕ} (f : Fin n → Bool) :
    toEuclideanCLM (𝕜 := ℂ) (classProj f) ∈ classAlgebra f := by
  rw [classAlgebra, mem_commutant_iff]
  intro g hg
  exact ((mem_ofCommutant.1 hg) _ rfl).1.symm

/-- An element of the algebra of the classes is diagonal and constant on each class. -/
theorem classAlgebra_entries {n : ℕ} (f : Fin n → Bool) (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : toEuclideanCLM (𝕜 := ℂ) A ∈ classAlgebra f) (i j : Fin n) :
    (i ≠ j → A i j = 0) ∧ (f i = f j → A i i = A j j) := by
  have key : ∀ a b, f a = f b → single a b (1 : ℂ) * A = A * single a b 1 := by
    intro a b hab
    refine EquivLike.injective (toEuclideanCLM (n := Fin n) (𝕜 := ℂ)) ?_
    rw [map_mul, map_mul]
    refine (mem_commutant_iff.1 hA) _ (mem_ofCommutant.2 ?_)
    rintro g rfl
    have h1 : classProj f * single a b (1 : ℂ) = single a b 1 * classProj f := by
      ext x y
      simp only [classProj, diagonal_mul, mul_diagonal]
      by_cases hx : a = x ∧ b = y
      · obtain ⟨rfl, rfl⟩ := hx
        rw [hab, mul_comm]
      · simp [Matrix.single_apply_of_ne _ _ _ _ _ hx]
    have hs : star (classProj f) = classProj f := by
      rw [classProj, star_eq_conjTranspose, diagonal_conjTranspose]
      congr 1
      funext x
      cases h : f x <;> simp [h]
    refine ⟨by rw [← map_mul, ← map_mul]; exact congrArg _ h1, ?_⟩
    rw [← map_star, ← map_mul, ← map_mul]
    exact congrArg _ (by rw [hs]; exact h1)
  refine ⟨fun hij => ?_, fun hij => ?_⟩
  · have := congrArg (fun B : Matrix (Fin n) (Fin n) ℂ => B i j) (key i i rfl)
    simpa [hij, hij.symm] using this
  · have := congrArg (fun B : Matrix (Fin n) (Fin n) ℂ => B i j) (key i j hij)
    simpa using this.symm

/-- All operators, as operators. -/
noncomputable def allOperatorsEquiv (n : ℕ) :
    (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) ≃⋆ₐ[ℂ]
      (allOperators (EuclideanSpace ℂ (Fin n))).toStarSubalgebra where
  toFun T := ⟨T, mem_allOperators T⟩
  invFun T := T.1
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_star' _ := rfl
  map_smul' _ _ := rfl

/-- An algebra automorphism does not send a projection of rank `1` to one of rank `2`. -/
theorem classProj_rank_ne (ψ : Matrix (Fin 4) (Fin 4) ℂ ≃⋆ₐ[ℂ] Matrix (Fin 4) (Fin 4) ℂ)
    (hd : ∀ i j, i ≠ j → ψ (classProj fun i => decide (i = 0)) i j = 0)
    (h01 : ψ (classProj fun i => decide (i = 0)) 0 0 = ψ (classProj fun i => decide (i = 0)) 1 1)
    (h23 : ψ (classProj fun i => decide (i = 0)) 2 2 = ψ (classProj fun i => decide (i = 0)) 3 3) :
    False := by
  set p : Matrix (Fin 4) (Fin 4) ℂ := classProj fun i => decide (i = 0) with hp
  have hp00 : ∀ B : Matrix (Fin 4) (Fin 4) ℂ, p * B * p = B 0 0 • p := by
    intro B
    ext x y
    fin_cases x <;> fin_cases y <;> simp [hp, classProj]
  have hmin : ∀ B, ∃ c : ℂ, ψ p * B * ψ p = c • ψ p := fun B =>
    ⟨ψ.symm B 0 0, by rw [← map_smul, ← hp00, map_mul, map_mul, ψ.apply_symm_apply]⟩
  set q := ψ p
  have ha : q 0 0 = 0 := by
    obtain ⟨c, hc⟩ := hmin (single 0 1 1)
    have := congrFun (congrFun hc 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_four, hd 0 1 (by decide), hd 1 0 (by decide),
      hd 2 1 (by decide), hd 3 1 (by decide), ← h01] using this
  have hb : q 2 2 = 0 := by
    obtain ⟨c, hc⟩ := hmin (single 2 3 1)
    have := congrFun (congrFun hc 2) 3
    simpa [Matrix.mul_apply, Fin.sum_univ_four, hd 2 3 (by decide), hd 3 2 (by decide),
      hd 0 3 (by decide), hd 1 3 (by decide), ← h23] using this
  have hq : q = 0 := by
    ext i j
    rcases eq_or_ne i j with rfl | h
    · fin_cases i
      exacts [ha, h01 ▸ ha, hb, h23 ▸ hb]
    · exact hd i j h
  have h0 := congrFun (congrFun (EquivLike.injective ψ (hq.trans (map_zero ψ).symm)) 0) 0
  simp [hp, classProj] at h0

/-- **Rank is seen by conjugacy.** In the operators of `ℂ⁴` the algebra of one projection of rank
`1` and the algebra of one of rank `2` are isomorphic, and the inclusions are not conjugate. -/
theorem not_areConjugate_rank :
    ¬ AreConjugate (classAlgebra fun i : Fin 4 => decide (i = 0))
      (allOperators (EuclideanSpace ℂ (Fin 4))) (classAlgebra fun i : Fin 4 => decide (i.val < 2))
      (allOperators (EuclideanSpace ℂ (Fin 4))) := by
  rintro ⟨θ, hθ⟩
  let u := (toEuclideanCLM (n := Fin 4) (𝕜 := ℂ)).trans (allOperatorsEquiv 4)
  let ψ := u.trans (θ.trans u.symm)
  have hmem : toEuclideanCLM (𝕜 := ℂ) (ψ (classProj fun i => decide (i = 0))) ∈
      classAlgebra fun i : Fin 4 => decide (i.val < 2) := by
    have h := (hθ (u (classProj fun i => decide (i = 0)))).2 (classProj_mem _)
    rw [← u.apply_symm_apply (θ (u (classProj fun i => decide (i = 0))))] at h
    exact h
  exact classProj_rank_ne ψ (fun i j => (classAlgebra_entries _ _ hmem i j).1)
    ((classAlgebra_entries _ _ hmem 0 1).2 (by decide))
    ((classAlgebra_entries _ _ hmem 2 3).2 (by decide))

set_option synthInstance.maxHeartbeats 80000 in
-- the search for `StarHomClass` of an automorphism of the bounded operators is long
/-- An automorphism of the operators carries the algebra of a projection to that of its image. -/
theorem apply_mem_classAlgebra_iff {n : ℕ} (f g : Fin n → Bool)
    (Φ : (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) ≃⋆ₐ[ℂ]
      (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)))
    (hΦ : Φ (toEuclideanCLM (𝕜 := ℂ) (classProj f)) = toEuclideanCLM (𝕜 := ℂ) (classProj g))
    (T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
    Φ T ∈ classAlgebra g ↔ T ∈ classAlgebra f := by
  simp only [classAlgebra, mem_commutant_iff]
  constructor
  · intro h a ha
    refine EquivLike.injective Φ ?_
    rw [map_mul, map_mul]
    refine h _ (mem_ofCommutant.2 ?_)
    rintro b rfl
    obtain ⟨h1, h2⟩ := mem_ofCommutant.1 ha _ rfl
    rw [← hΦ, ← map_star, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
    exact ⟨congrArg Φ h1, congrArg Φ h2⟩
  · intro h a ha
    obtain ⟨a, rfl⟩ := EquivLike.surjective Φ a
    rw [← map_mul, ← map_mul, h a (mem_ofCommutant.2 ?_)]
    rintro b rfl
    obtain ⟨h1, h2⟩ := mem_ofCommutant.1 ha _ rfl
    rw [← hΦ, ← map_mul, ← map_mul] at h1
    rw [← hΦ, ← map_star, ← map_mul, ← map_mul] at h2
    exact ⟨EquivLike.injective Φ h1, EquivLike.injective Φ h2⟩

/-- **A moving unitary.** The flip of the first two coordinates of `ℂ³` moves the algebra of the
projection on the first coordinate to that of the projection on the second. These are different
algebras, and their inclusions in all operators are conjugate. -/
theorem areConjugate_flip :
    classAlgebra (fun i : Fin 3 => decide (i = 0)) ≠
        classAlgebra (fun i : Fin 3 => decide (i = 1)) ∧
    AreConjugate (classAlgebra fun i : Fin 3 => decide (i = 0))
      (allOperators (EuclideanSpace ℂ (Fin 3))) (classAlgebra fun i : Fin 3 => decide (i = 1))
      (allOperators (EuclideanSpace ℂ (Fin 3))) := by
  refine ⟨fun h => ?_, ?_⟩
  · have h0 := classProj_mem fun i : Fin 3 => decide (i = 0)
    rw [h] at h0
    simpa [classProj] using (classAlgebra_entries _ _ h0 0 2).2 (by decide)
  let R : Matrix (Fin 3) (Fin 3) ℂ ≃⋆ₐ[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
    { reindexAlgEquiv ℂ ℂ (Equiv.swap (0 : Fin 3) 1) with
      map_smul' := fun c A => map_smul (reindexAlgEquiv ℂ ℂ (Equiv.swap (0 : Fin 3) 1)) c A
      map_star' := fun A => (conjTranspose_reindex _ _ A).symm }
  let e := toEuclideanCLM (n := Fin 3) (𝕜 := ℂ)
  let Φ := e.symm.trans (R.trans e)
  refine ⟨(allOperatorsEquiv 3).symm.trans (Φ.trans (allOperatorsEquiv 3)), fun x =>
    apply_mem_classAlgebra_iff _ _ Φ ?_ x.1⟩
  change e (R (e.symm (e _))) = _
  rw [e.symm_apply_apply]
  refine congrArg e ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [R, classProj, Equiv.swap_apply_of_ne_of_ne]

end Subfactor
