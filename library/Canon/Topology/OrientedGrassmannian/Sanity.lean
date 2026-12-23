import Canon.Topology.OrientedGrassmannian
import Canon.Topology.GrassmannianOfFrames.Sanity
import Canon.Lemmas.Topology.OrientedPlane
import Mathlib.Analysis.InnerProductSpace.Orientation

/-!
# Tests for the oriented Grassmannian

* The map `q` from the orthonormal frames to the oriented planes is a quotient map: every
  oriented plane is the oriented plane of an orthonormal frame, and a set of oriented planes
  is open exactly when the frames of its members form an open set.
* The identifications: two frames give the same oriented plane exactly when they span the same
  subspace and differ by a matrix of positive determinant. Reversing one vector of a frame
  reverses the orientation and gives another point.
* Forgetting the orientation is a continuous map onto the Grassmannian `Gr(n, n + k)`, and
  each of its fibres consists of the two orientations of one plane.
* Values: the oriented lines of `ℝ^{1+k}` form the unit sphere, `n`-planes in `ℝⁿ` give two
  points for `n ≥ 1`, the oriented `0`-planes form a point, and the space is compact.
* The link with `OrientedGrassmannian`, the frames of linearly independent vectors modulo the
  matrices of positive determinant.
-/

namespace TopCat.orientedGrassmannian.Sanity

open TopCat Module Set

/-! ### The quotient map -/

/-- The map `q` from the orthonormal `n`-frames of `ℝ^{n+k}` to the oriented Grassmannian: the
span of a frame, oriented by the frame. -/
noncomputable def q (n k : ℕ)
    (v : {v : Fin n → EuclideanSpace ℝ (Fin (n + k)) // Orthonormal ℝ v}) :
    orientedGrassmannian n k :=
  orientedGrassmannian.ofFrame v

/-- The plane of an oriented plane: the subspace without its orientation. -/
def plane {n k : ℕ} (X : orientedGrassmannian n k) :
    Submodule ℝ (EuclideanSpace ℝ (Fin (n + k))) :=
  X.1.1

/-- The oriented plane with the same plane and the opposite orientation, for `n ≥ 1`: the
opposite orientation is that of a basis with one vector reversed. -/
def neg {n k : ℕ} (hn : n ≠ 0) (X : orientedGrassmannian n k) : orientedGrassmannian n k :=
  ⟨X.1, ⟨-X.2.1, by
    obtain ⟨b, hb⟩ := X.2.2
    exact ⟨b.unitsSMul (Function.update 1 ⟨0, Nat.pos_of_ne_zero hn⟩ (-1)),
      (Module.Basis.orientation_neg_single b _).trans (congrArg Neg.neg hb)⟩⟩⟩

/-- The plane of the oriented plane of a frame is the span of the frame. -/
theorem plane_q (n k : ℕ)
    (v : {v : Fin n → EuclideanSpace ℝ (Fin (n + k)) // Orthonormal ℝ v}) :
    plane (q n k v) = Submodule.span ℝ (range v.1) :=
  rfl

/-- The oriented plane of a subspace `W` of dimension `n` with a basis. -/
noncomputable def ofBasis {n k : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin (n + k))))
    (b : Module.Basis (Fin n) ℝ W) : orientedGrassmannian n k :=
  ⟨⟨W, (Module.finrank_eq_card_basis b).trans (Fintype.card_fin n)⟩, ⟨b.orientation, b, rfl⟩⟩

/-- Two subspaces with bases give the same oriented plane exactly when they are equal and the
second basis is obtained from the first by a matrix of positive determinant. -/
theorem ofBasis_eq_ofBasis_iff {n k : ℕ} (W W' : Submodule ℝ (EuclideanSpace ℝ (Fin (n + k))))
    (b : Module.Basis (Fin n) ℝ W) (b' : Module.Basis (Fin n) ℝ W') :
    ofBasis W b = ofBasis W' b' ↔ W = W' ∧ ∃ g : Matrix (Fin n) (Fin n) ℝ, 0 < g.det ∧
      ∀ j, (b' j : EuclideanSpace ℝ (Fin (n + k))) =
        ∑ i, g i j • (b i : EuclideanSpace ℝ (Fin (n + k))) := by
  constructor
  · intro h
    have hW : W = W' := congrArg (fun X : orientedGrassmannian n k => X.1.1) h
    subst hW
    refine ⟨rfl, (Module.Basis.orientation_eq_iff_exists_matrix b b').1 ?_⟩
    exact congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
  · rintro ⟨rfl, hg⟩
    have h1 := (Module.Basis.orientation_eq_iff_exists_matrix b b').2 hg
    exact congrArg (Sigma.mk _) (Subtype.ext h1)

/-- The oriented plane of a frame is the oriented plane of its span with the basis that the
frame gives. -/
theorem q_eq_ofBasis (n k : ℕ)
    (v : {v : Fin n → EuclideanSpace ℝ (Fin (n + k)) // Orthonormal ℝ v}) :
    q n k v = ofBasis (Submodule.span ℝ (range v.1)) (Module.Basis.span v.2.linearIndependent) :=
  rfl

/-- **The identifications.** Two orthonormal frames give the same oriented plane exactly when
they span the same subspace and the second is obtained from the first by a matrix of positive
determinant. -/
theorem q_eq_q_iff (n k : ℕ)
    (v w : {v : Fin n → EuclideanSpace ℝ (Fin (n + k)) // Orthonormal ℝ v}) :
    q n k v = q n k w ↔ Submodule.span ℝ (range v.1) = Submodule.span ℝ (range w.1) ∧
      ∃ g : Matrix (Fin n) (Fin n) ℝ, 0 < g.det ∧ ∀ j, w.1 j = ∑ i, g i j • v.1 i := by
  rw [q_eq_ofBasis, q_eq_ofBasis, ofBasis_eq_ofBasis_iff]
  simp only [Module.Basis.span_apply]

/-- **No oriented plane at `n = 0` beside one.** The zero subspace has the one class of its
empty basis: any two oriented `0`-planes are equal. -/
theorem eq_of_zero (k : ℕ) (X Y : orientedGrassmannian 0 k) : X = Y := by
  obtain ⟨⟨W, hW⟩, ⟨o, b, rfl⟩⟩ := X
  obtain ⟨⟨W', hW'⟩, ⟨o', b', rfl⟩⟩ := Y
  have h1 : W = W' := (Submodule.finrank_eq_zero.1 hW).trans (Submodule.finrank_eq_zero.1 hW').symm
  exact (ofBasis_eq_ofBasis_iff W W' b b').2 ⟨h1, 1, by simp, fun j => j.elim0⟩

/-- Every oriented plane is the oriented plane of an orthonormal frame. -/
theorem surjective_q (n k : ℕ) : Function.Surjective (q n k) := by
  rintro ⟨⟨W, hW⟩, ⟨o, b', hb'⟩⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨⟨fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩⟩, eq_of_zero k _ _⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let b₀ : OrthonormalBasis (Fin n) ℝ W := (stdOrthonormalBasis ℝ W).reindex (finCongr hW)
  let b : OrthonormalBasis (Fin n) ℝ W := b₀.adjustToOrientation o
  have hb : b.toBasis.orientation = o := b₀.orientation_adjustToOrientation o
  have hv : Orthonormal ℝ fun i => (b i : EuclideanSpace ℝ (Fin (n + k))) :=
    b.orthonormal.comp_linearIsometry W.subtypeₗᵢ
  have hspan : Submodule.span ℝ (range fun i => (b i : EuclideanSpace ℝ (Fin (n + k)))) = W := by
    have h1 : (range fun i => (b i : EuclideanSpace ℝ (Fin (n + k)))) = W.subtype '' range b := by
      rw [← range_comp]
      rfl
    rw [h1, Submodule.span_image]
    have h2 : Submodule.span ℝ (range b) = ⊤ := by
      rw [← b.coe_toBasis]
      exact b.toBasis.span_eq
    rw [h2, Submodule.map_top, Submodule.range_subtype]
  refine ⟨⟨_, hv⟩, ?_⟩
  have h3 : (⟨⟨W, hW⟩, ⟨o, b', hb'⟩⟩ : orientedGrassmannian n k) = ofBasis W b.toBasis :=
    congrArg (Sigma.mk _) (Subtype.ext hb.symm)
  rw [h3, q_eq_ofBasis, ofBasis_eq_ofBasis_iff]
  refine ⟨hspan, 1, by simp, fun j => ?_⟩
  simp [Matrix.one_apply, Finset.sum_ite_eq']

/-- **The quotient topology.** The map `q` from the orthonormal `n`-frames of `ℝ^{n+k}` to the
oriented Grassmannian is a quotient map. -/
theorem isQuotientMap_q (n k : ℕ) : Topology.IsQuotientMap (q n k) :=
  ⟨⟨rfl⟩, surjective_q n k⟩

/-- **The source's wording.** A set of oriented planes is open exactly when the orthonormal
frames whose oriented plane lies in it form an open set of frames. -/
theorem isOpen_iff (n k : ℕ) (U : Set (orientedGrassmannian n k)) :
    IsOpen U ↔ IsOpen (q n k ⁻¹' U) :=
  Iff.rfl

/-! ### The two orientations of a plane -/

/-- Reversing the orientation does not change the plane. -/
theorem plane_neg {n k : ℕ} (hn : n ≠ 0) (X : orientedGrassmannian n k) :
    plane (neg hn X) = plane X :=
  rfl

/-- Reversing the orientation gives another oriented plane. -/
theorem neg_ne {n k : ℕ} (hn : n ≠ 0) (X : orientedGrassmannian n k) : neg hn X ≠ X := by
  intro h
  have h1 : -X.2.1 = X.2.1 := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
  exact Module.Ray.ne_neg_self X.2.1 h1.symm

/-- Reversing the orientation twice gives the oriented plane back. -/
theorem neg_neg {n k : ℕ} (hn : n ≠ 0) (X : orientedGrassmannian n k) :
    neg hn (neg hn X) = X := by
  obtain ⟨W, o⟩ := X
  exact congrArg (Sigma.mk W) (Subtype.ext (_root_.neg_neg o.1))

/-- The orthonormal frame obtained by replacing the `i`-th vector by its opposite. -/
noncomputable def flip {n k : ℕ}
    (v : {v : Fin n → EuclideanSpace ℝ (Fin (n + k)) // Orthonormal ℝ v}) (i : Fin n) :
    {v : Fin n → EuclideanSpace ℝ (Fin (n + k)) // Orthonormal ℝ v} :=
  ⟨Function.update v.1 i (-(v.1 i)), by
    have h : Function.update v.1 i (-(v.1 i)) =
        fun j => ((Function.update (1 : Fin n → ℝˣ) i (-1) j : ℝˣ) : ℝ) • v.1 j := by
      funext j
      by_cases hj : j = i
      · subst hj
        simp
      · simp [Function.update_of_ne hj]
    have hu : ∀ j, ((Function.update (1 : Fin n → ℝˣ) i (-1) j : ℝˣ) : ℝ) = 1 ∨
        ((Function.update (1 : Fin n → ℝˣ) i (-1) j : ℝˣ) : ℝ) = -1 := by
      intro j
      by_cases hj : j = i
      · subst hj
        simp
      · simp [Function.update_of_ne hj]
    rw [h]
    refine ⟨fun j => ?_, fun a b hab => ?_⟩
    · rcases hu j with h1 | h1 <;> simp [h1, v.2.1 j]
    · simp only [inner_smul_left, inner_smul_right, v.2.2 hab, mul_zero]⟩

/-- **Orientation matters.** Replacing a vector of a frame by its opposite keeps the span and
reverses the orientation: the frame and the new frame give the two oriented planes of one
plane. -/
theorem q_flip (n k : ℕ)
    (v : {v : Fin n → EuclideanSpace ℝ (Fin (n + k)) // Orthonormal ℝ v}) (i : Fin n) :
    q n k (flip v i) = neg (Fin.pos i).ne' (q n k v) := by
  let b := Module.Basis.span v.2.linearIndependent
  have h1 : neg (Fin.pos i).ne' (q n k v) = ofBasis (Submodule.span ℝ (range v.1))
      (b.unitsSMul (Function.update 1 i (-1))) :=
    congrArg (Sigma.mk _) (Subtype.ext (Module.Basis.orientation_neg_single b i).symm)
  have hspan : Submodule.span ℝ (range (flip v i).1) = Submodule.span ℝ (range v.1) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      by_cases hj : j = i
      · subst hj
        simp only [flip, Function.update_self]
        exact Submodule.neg_mem _ (Submodule.subset_span (mem_range_self j))
      · simp only [flip, Function.update_of_ne hj]
        exact Submodule.subset_span (mem_range_self j)
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      by_cases hj : j = i
      · subst hj
        have h2 : v.1 j = -((flip v j).1 j) := by simp [flip]
        rw [h2]
        exact Submodule.neg_mem _ (Submodule.subset_span (mem_range_self j))
      · have h2 : v.1 j = (flip v i).1 j := by simp [flip, Function.update_of_ne hj]
        rw [h2]
        exact Submodule.subset_span (mem_range_self j)
  rw [h1, q_eq_ofBasis, ofBasis_eq_ofBasis_iff]
  refine ⟨hspan, 1, by simp, fun j => ?_⟩
  simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Module.Basis.span_apply, Module.Basis.unitsSMul_apply]
  by_cases hj : j = i
  · subst hj
    simp [flip, b]
  · simp [flip, Function.update_of_ne hj, b]

/-- A frame and the frame with one vector reversed give different oriented planes. -/
theorem q_flip_ne (n k : ℕ)
    (v : {v : Fin n → EuclideanSpace ℝ (Fin (n + k)) // Orthonormal ℝ v}) (i : Fin n) :
    q n k (flip v i) ≠ q n k v := by
  rw [q_flip]
  exact neg_ne _ _

/-! ### Forgetting the orientation -/

/-- The map to the Grassmannian `Gr(n, n + k)` that forgets the orientation. -/
def forget {n k : ℕ} (X : orientedGrassmannian n k) : grassmannian n k :=
  X.1

/-- The forgetful map sends the oriented plane of a frame to the span of the frame. -/
theorem forget_q (n k : ℕ)
    (v : {v : Fin n → EuclideanSpace ℝ (Fin (n + k)) // Orthonormal ℝ v}) :
    forget (q n k v) = grassmannian.Sanity.q n k ⟨v.1, v.2.linearIndependent⟩ :=
  rfl

/-- Forgetting the orientation is continuous. -/
theorem continuous_forget (n k : ℕ) :
    Continuous (forget : orientedGrassmannian n k → grassmannian n k) := by
  refine (isQuotientMap_q n k).continuous_iff.2 ?_
  have h1 : Continuous fun v : {v : Fin n → EuclideanSpace ℝ (Fin (n + k)) // Orthonormal ℝ v} =>
      (⟨v.1, v.2.linearIndependent⟩ :
        {v : Fin n → EuclideanSpace ℝ (Fin (n + k)) // LinearIndependent ℝ v}) :=
    continuous_subtype_val.subtype_mk _
  exact (grassmannian.Sanity.isQuotientMap_q n k).continuous.comp h1

/-- Every plane has an orientation: the forgetful map is onto. -/
theorem surjective_forget (n k : ℕ) :
    Function.Surjective (forget : orientedGrassmannian n k → grassmannian n k) :=
  fun W => ⟨⟨W, ⟨(Module.finBasisOfFinrankEq ℝ W.1 W.2).orientation, _, rfl⟩⟩, rfl⟩

/-- **Two sheets.** For `n ≥ 1` two oriented planes have the same plane exactly when they are
equal or differ by the reversal of the orientation. -/
theorem forget_eq_forget_iff {n k : ℕ} (hn : n ≠ 0) (X Y : orientedGrassmannian n k) :
    forget Y = forget X ↔ Y = X ∨ Y = neg hn X := by
  constructor
  · obtain ⟨W, o⟩ := X
    obtain ⟨W', o'⟩ := Y
    rintro (rfl : W' = W)
    rcases Orientation.eq_or_eq_neg o'.1 o.1 ((Fintype.card_fin n).trans W'.2.symm) with h | h
    · exact Or.inl (congrArg (Sigma.mk W') (Subtype.ext h))
    · exact Or.inr (congrArg (Sigma.mk W') (Subtype.ext h))
  · rintro (rfl | rfl) <;> rfl

/-- The fibre of the forgetful map through an oriented plane consists of it and of the plane
with the opposite orientation, two points. -/
theorem forget_preimage {n k : ℕ} (hn : n ≠ 0) (X : orientedGrassmannian n k) :
    forget ⁻¹' {forget X} = {X, neg hn X} := by
  ext Y
  exact forget_eq_forget_iff hn X Y

/-! ### Values -/

/-- The oriented Grassmannian is compact. -/
theorem compactSpace (n k : ℕ) : CompactSpace (orientedGrassmannian n k) := by
  have : CompactSpace {v : Fin n → EuclideanSpace ℝ (Fin (n + k)) // Orthonormal ℝ v} :=
    isCompact_iff_compactSpace.1 (grassmannian.Sanity.isCompact_setOf_orthonormal n k)
  exact (surjective_q n k).compactSpace (isQuotientMap_q n k).continuous

/-- For `n ≥ 1` the oriented Grassmannian of `n`-planes in `ℝⁿ` has two points, the two
orientations of `ℝⁿ`. -/
theorem exists_forall_eq_or_eq_neg (n : ℕ) (hn : n ≠ 0) :
    ∃ X₀ : orientedGrassmannian n 0, plane X₀ = ⊤ ∧ neg hn X₀ ≠ X₀ ∧
      ∀ X : orientedGrassmannian n 0, X = X₀ ∨ X = neg hn X₀ := by
  obtain ⟨W₀, hW₀, hall⟩ := grassmannian.Sanity.exists_eq_top_and_forall_eq n
  obtain ⟨X₀, hX₀⟩ := surjective_forget n 0 W₀
  refine ⟨X₀, ?_, neg_ne hn X₀, fun X => (forget_eq_forget_iff hn X₀ X).1 ?_⟩
  · exact (congrArg Subtype.val hX₀).trans hW₀
  · rw [hall (forget X), hall (forget X₀)]

/-- The orthonormal frame of one unit vector. -/
noncomputable def unitFrame (k : ℕ) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (1 + k))) 1) :
    {v : Fin 1 → EuclideanSpace ℝ (Fin (1 + k)) // Orthonormal ℝ v} :=
  ⟨fun _ => u.1, ⟨fun _ => mem_sphere_zero_iff_norm.1 u.2,
    fun i j hij => (hij (Subsingleton.elim i j)).elim⟩⟩

/-- Two orthonormal frames of one vector give the same oriented line only if they are equal. -/
theorem injective_q_one (k : ℕ) : Function.Injective (q 1 k) := by
  intro v w h
  obtain ⟨-, g, hg, hw⟩ := (q_eq_q_iff 1 k v w).1 h
  have h1 : w.1 0 = g 0 0 • v.1 0 := by simpa using hw 0
  have h2 : |g 0 0| = 1 := by
    have h3 := congrArg norm h1
    rw [norm_smul, w.2.1 0, v.2.1 0, mul_one, Real.norm_eq_abs] at h3
    exact h3.symm
  have h4 : g 0 0 = 1 := by
    rw [Matrix.det_fin_one] at hg
    rwa [abs_of_pos hg] at h2
  apply Subtype.ext
  funext i
  rw [Subsingleton.elim i 0, h1, h4, one_smul]

/-- **Oriented lines.** The oriented Grassmannian of oriented lines in `ℝ^{1+k}` is the unit
sphere: sending a unit vector to the line that it spans, oriented by it, is a homeomorphism. -/
theorem exists_homeomorph_sphere (k : ℕ) :
    ∃ h : Metric.sphere (0 : EuclideanSpace ℝ (Fin (1 + k))) 1 ≃ₜ orientedGrassmannian 1 k,
      ∀ u, h u = q 1 k (unitFrame k u) := by
  let e₁ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (1 + k))) 1 ≃ₜ
      {v : Fin 1 → EuclideanSpace ℝ (Fin (1 + k)) // Orthonormal ℝ v} :=
    { toFun := unitFrame k
      invFun := fun v => ⟨v.1 0, mem_sphere_zero_iff_norm.2 (v.2.1 0)⟩
      left_inv := fun u => rfl
      right_inv := fun v => Subtype.ext (funext fun i => by
        rw [Subsingleton.elim i 0]
        rfl)
      continuous_toFun := (continuous_pi fun _ => continuous_subtype_val).subtype_mk _
      continuous_invFun := ((continuous_apply 0).comp continuous_subtype_val).subtype_mk _ }
  let e₂ : {v : Fin 1 → EuclideanSpace ℝ (Fin (1 + k)) // Orthonormal ℝ v} ≃ₜ
      orientedGrassmannian 1 k :=
    (Equiv.ofBijective (q 1 k) ⟨injective_q_one k, surjective_q 1 k⟩).toHomeomorph
      fun _ => (isQuotientMap_q 1 k).isOpen_preimage
  exact ⟨e₁.trans e₂, fun u => rfl⟩

/-! ### The link with `OrientedGrassmannian` -/

/-- **The link with the frames modulo positive determinant.** The classes of the frames of `n`
linearly independent vectors of `ℝ^{n+k}`, two frames being identified when they span the same
subspace and differ by a matrix of positive determinant, are the oriented planes: the class of
a frame goes to its span oriented by the frame, compatibly with the maps to the planes. -/
theorem exists_bijective_orientedGrassmannian (n k : ℕ) :
    ∃ Φ : OrientedGrassmannian (EuclideanSpace ℝ (Fin (n + k))) n → orientedGrassmannian n k,
      Function.Bijective Φ ∧ (∀ x, plane (Φ x) = (OrientedGrassmannian.proj x).1) ∧
      ∀ v : {v : Fin n → EuclideanSpace ℝ (Fin (n + k)) // Orthonormal ℝ v},
        Φ (Quot.mk _ ⟨v.1, v.2.linearIndependent⟩) = q n k v := by
  refine ⟨Quot.lift (fun v : StiefelManifold ℝ (EuclideanSpace ℝ (Fin (n + k))) n =>
      ofBasis (Submodule.span ℝ (range v.1)) (Module.Basis.span v.2)) ?_, ⟨?_, ?_⟩, ?_,
    fun v => rfl⟩
  · rintro v w ⟨hspan, g, hg, hw⟩
    exact (ofBasis_eq_ofBasis_iff _ _ _ _).2 ⟨congrArg Subtype.val hspan, g, hg,
      by simpa only [Module.Basis.span_apply] using hw⟩
  · intro x y
    induction x using Quot.ind with | _ v => ?_
    induction y using Quot.ind with | _ w => ?_
    intro h
    obtain ⟨hspan, g, hg, hw⟩ := (ofBasis_eq_ofBasis_iff _ _ _ _).1 h
    exact Quot.sound ⟨Subtype.ext hspan, g, hg,
      by simpa only [Module.Basis.span_apply] using hw⟩
  · intro X
    obtain ⟨v, rfl⟩ := surjective_q n k X
    exact ⟨Quot.mk _ ⟨v.1, v.2.linearIndependent⟩, rfl⟩
  · intro x
    induction x using Quot.ind with | _ v => ?_
    rfl

end TopCat.orientedGrassmannian.Sanity
