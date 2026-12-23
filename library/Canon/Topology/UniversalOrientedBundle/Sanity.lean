import Canon.Topology.UniversalOrientedBundle
import Canon.Topology.InfiniteGrassmannian.Sanity
import Canon.Topology.OrientedGrassmannian.Sanity
import Canon.Lemmas.Topology.OrientedPlane
import Canon.Lemmas.Topology.OrientedSubspace
import Canon.Lemmas.Topology.OrientedSubspaceSign
import Mathlib.Topology.Covering.Quotient

/-!
# Tests for the universal oriented `n`-plane bundle

* The space `ℝ^∞`: the topology of the union of the spaces `ℝ^q`, the universal property for
  the maps out of it, and the origin, which is not open.
* The oriented Grassmannian `G̃_n(ℝ^∞)`: the topology of the union, read on the frames of the
  Stiefel manifolds and on the oriented Grassmannians `G̃_n(ℝ^{n+k})`, the spaces
  `TopCat.orientedGrassmannian n k`, which are included by continuous maps and whose union is
  everything. Two bases give the same oriented plane exactly when they span the same subspace
  and differ by a matrix of positive determinant; reversing a vector of a frame gives the
  other orientation; forgetting the orientation is a continuous map onto `G_n(ℝ^∞)` whose
  fibres are the two orientations of a subspace; `G̃_0(ℝ^∞)` is a point.
* Oriented lines: the oriented lines through `(cos t, sin t, 0, …)` form a path from an
  oriented line to the same line with the opposite orientation, and a point is not open.
* The bundle: the projection is `(ℓ, v) ↦ ℓ`; the fibre over `ℓ` is a real vector space of
  dimension `n`, linearly isomorphic to the subspace beneath `ℓ` by `(ℓ, v) ↦ v`, with linear
  combinations taken on the vectors, and its orientation is the one that `ℓ` carries, that of
  the frame for the oriented plane of a frame; the zero section; for `n = 0` the projection is
  a bijection; the continuous charts of the frames cover the total space, and the coefficients
  of a frame are coordinates of the fibre.
* The total space is the pullback of the tautological bundle over `G_n(ℝ^∞)` along the map
  that forgets the orientation.
* Links: the space `ℝ^∞` is the space `RealInfinity` with its direct limit topology, and the
  oriented planes are the points of `OrientedGrassmannian`, the frames of linearly independent
  vectors of `ℝ^∞` modulo the matrices of positive determinant.
* The forgetful double cover `TopCat.orientedGrassmannianCover n : BSO(n) → BO(n)`: it is
  continuous, onto and a quotient map; for `n ≥ 1` the fibre over a plane is the plane with its
  two orientations, exchanged by a continuous involution without fixed points, and each oriented
  plane has a neighbourhood disjoint from its image under the involution, so that the map is a
  covering map; for `n = 0` it is a bijection of one-point spaces. Over the loop of the lines
  through `(cos t, sin t, 0, …)` the two sheets are joined, so that the cover of `G_1(ℝ^∞)` is
  not the trivial one; under the bijection with the frames modulo positive determinant the map
  is `OrientedGrassmannian.proj`.
-/

namespace TopCat.universalOrientedBundle.Sanity

open TopCat Module Set

/-! ### The space `ℝ^∞` -/

/-- The inclusion of `ℝ^q` in `ℝ^∞`, as a map to the space `ℝ^∞`. -/
noncomputable def incl (q : ℕ) (x : EuclideanSpace ℝ (Fin q)) : realInfinity :=
  finiteCoordinates q x

/-- **The topology of the union.** A set of finitely supported sequences is open exactly when,
for every `q`, the vectors of `ℝ^q` that lie in it form an open set. -/
theorem realInfinity_isOpen_iff (U : Set realInfinity) :
    IsOpen U ↔ ∀ q, IsOpen (incl q ⁻¹' U) :=
  isOpen_iSup_iff (t := fun q => TopologicalSpace.coinduced (finiteCoordinates q) inferInstance)

/-- The inclusions `ℝ^q → ℝ^∞` are continuous. -/
theorem continuous_incl (q : ℕ) : Continuous (incl q) :=
  continuous_def.2 fun U hU => (realInfinity_isOpen_iff U).1 hU q

/-- **The universal property of the union.** A map out of `ℝ^∞` is continuous exactly when its
restrictions to all the `ℝ^q` are continuous. -/
theorem realInfinity_continuous_iff {X : Type*} [TopologicalSpace X] (f : realInfinity → X) :
    Continuous f ↔ ∀ q, Continuous fun x => f (incl q x) :=
  ⟨fun hf q => hf.comp (continuous_incl q), fun h => continuous_def.2 fun U hU =>
    (realInfinity_isOpen_iff _).2 fun q => (h q).isOpen_preimage U hU⟩

/-- **Something that fails.** The origin of `ℝ^∞`, the image of the origin of the line `ℝ^1`,
is not an open set: its trace on `ℝ^1` is the origin of the line. -/
theorem not_isOpen_singleton_zero : ¬ IsOpen ({incl 1 0} : Set realInfinity) := by
  intro h
  have h1 : IsOpen (incl 1 ⁻¹' {incl 1 0}) := (realInfinity_isOpen_iff _).1 h 1
  have h2 : incl 1 ⁻¹' {incl 1 0} = {0} := by
    ext x
    exact (finiteCoordinates_injective 1).eq_iff
  rw [h2] at h1
  exact not_isOpen_singleton (0 : EuclideanSpace ℝ (Fin 1)) h1

/-! ### The oriented Grassmannian `G̃_n(ℝ^∞)` -/

/-- The base of the universal oriented bundle of rank `n`: the oriented Grassmannian
`G̃_n(ℝ^∞)`. -/
noncomputable abbrev base (n : ℕ) : TopCat :=
  infiniteOrientedGrassmannian n

/-- The oriented plane of `ℝ^∞` of an orthonormal `n`-frame of `ℝ^q`, as a point of the space
`G̃_n(ℝ^∞)`. -/
noncomputable def orientedPlane (n q : ℕ)
    (v : {v : Fin n → EuclideanSpace ℝ (Fin q) // Orthonormal ℝ v}) :
    infiniteOrientedGrassmannian n :=
  infiniteOrientedGrassmannianSpan v

/-- **The topology of the union, on frames.** A set of oriented planes of `ℝ^∞` is open exactly
when, for every `q`, the orthonormal `n`-frames of `ℝ^q` whose oriented plane lies in it form
an open set. -/
theorem isOpen_iff (n : ℕ) (U : Set (infiniteOrientedGrassmannian n)) :
    IsOpen U ↔ ∀ q, IsOpen (orientedPlane n q ⁻¹' U) :=
  isOpen_iSup_iff (t := fun q => TopologicalSpace.coinduced
    (infiniteOrientedGrassmannianSpan (n := n) (q := q)) instTopologicalSpaceSubtype)

/-- The maps from the Stiefel manifolds `V_n(ℝ^q)` to `G̃_n(ℝ^∞)` are continuous. -/
theorem continuous_orientedPlane (n q : ℕ) : Continuous (orientedPlane n q) :=
  continuous_def.2 fun U hU => (isOpen_iff n U).1 hU q

/-- **The universal property of the union.** A map out of `G̃_n(ℝ^∞)` is continuous exactly
when its composites with the maps from all the Stiefel manifolds `V_n(ℝ^q)` are continuous. -/
theorem continuous_iff (n : ℕ) {X : Type*} [TopologicalSpace X]
    (f : infiniteOrientedGrassmannian n → X) :
    Continuous f ↔ ∀ q, Continuous fun v => f (orientedPlane n q v) :=
  ⟨fun hf q => hf.comp (continuous_orientedPlane n q), fun h => continuous_def.2 fun U hU =>
    (isOpen_iff n _).2 fun q => (h q).isOpen_preimage U hU⟩

/-- The subspace beneath an oriented plane. -/
def plane {n : ℕ} (X : infiniteOrientedGrassmannian n) : Submodule ℝ (ℕ →₀ ℝ) :=
  X.1.1

/-- The map `G̃_n(ℝ^∞) → G_n(ℝ^∞)` that forgets the orientation. -/
def forget {n : ℕ} (X : infiniteOrientedGrassmannian n) : infiniteGrassmannian n :=
  X.1

/-- The forgetful map sends the oriented plane of a frame to the span of the frame. -/
theorem forget_orientedPlane (n q : ℕ)
    (v : {v : Fin n → EuclideanSpace ℝ (Fin q) // Orthonormal ℝ v}) :
    forget (orientedPlane n q v) = infiniteGrassmannian.Sanity.plane n q v :=
  rfl

/-- Forgetting the orientation is continuous. -/
theorem continuous_forget (n : ℕ) :
    Continuous (forget : infiniteOrientedGrassmannian n → infiniteGrassmannian n) :=
  (continuous_iff n _).2 fun q => infiniteGrassmannian.Sanity.continuous_plane n q

/-- The oriented plane of a subspace `W` of `ℝ^∞` with a basis of `n` vectors. -/
noncomputable def ofBasis {n : ℕ} (W : Submodule ℝ (ℕ →₀ ℝ)) (b : Module.Basis (Fin n) ℝ W) :
    infiniteOrientedGrassmannian n :=
  ⟨⟨W, (rank_eq_card_basis b).trans (by rw [Fintype.card_fin])⟩,
    ⟨b.orientation (M := W), b, rfl⟩⟩

/-- **The identifications.** Two subspaces with bases give the same oriented plane exactly when
they are equal and the second basis is obtained from the first by a matrix of positive
determinant. -/
theorem ofBasis_eq_ofBasis_iff {n : ℕ} (W W' : Submodule ℝ (ℕ →₀ ℝ))
    (b : Module.Basis (Fin n) ℝ W) (b' : Module.Basis (Fin n) ℝ W') :
    ofBasis W b = ofBasis W' b' ↔ W = W' ∧ ∃ g : Matrix (Fin n) (Fin n) ℝ, 0 < g.det ∧
      ∀ j, (b' j : ℕ →₀ ℝ) = ∑ i, g i j • (b i : ℕ →₀ ℝ) := by
  constructor
  · intro h
    have hW : W = W' := congrArg (fun X : infiniteOrientedGrassmannian n => X.1.1) h
    subst hW
    refine ⟨rfl, (Module.Basis.orientation_eq_iff_exists_matrix b b').1 ?_⟩
    exact congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
  · rintro ⟨rfl, hg⟩
    have h1 := (Module.Basis.orientation_eq_iff_exists_matrix b b').2 hg
    exact congrArg (Sigma.mk _) (Subtype.ext h1)

/-- The oriented plane of a frame is the oriented plane of its span with the basis that the
frame gives. -/
theorem orientedPlane_eq_ofBasis (n q : ℕ)
    (v : {v : Fin n → EuclideanSpace ℝ (Fin q) // Orthonormal ℝ v}) :
    orientedPlane n q v = ofBasis (Submodule.span ℝ (range fun i => finiteCoordinates q (v.1 i)))
      (Module.Basis.span (v.2.linearIndependent.map' (finiteCoordinates q)
        (LinearMap.ker_eq_bot.2 (finiteCoordinates_injective q)))) :=
  rfl

/-- **No oriented plane at `n = 0` beside one.** The zero subspace has the one class of its
empty basis: the space `G̃_0(ℝ^∞)` is a point. -/
theorem eq_of_zero (X Y : base 0) : X = Y := by
  obtain ⟨⟨W, hW⟩, ⟨o, b, rfl⟩⟩ := X
  obtain ⟨⟨W', hW'⟩, ⟨o', b', rfl⟩⟩ := Y
  have h1 : W = W' := (Submodule.rank_eq_zero.1 (hW.trans Nat.cast_zero)).trans
    (Submodule.rank_eq_zero.1 (hW'.trans Nat.cast_zero)).symm
  exact (ofBasis_eq_ofBasis_iff W W' b b').2 ⟨h1, 1, by simp, fun j => j.elim0⟩

/-! ### The two orientations of a plane -/

/-- The oriented plane with the same subspace and the opposite orientation, for `n ≥ 1`: the
opposite orientation is that of a basis with one vector reversed. -/
noncomputable def neg {n : ℕ} (hn : n ≠ 0) (X : infiniteOrientedGrassmannian n) :
    infiniteOrientedGrassmannian n :=
  ⟨X.1, ⟨-X.2.1, Submodule.exists_basis_orientation_eq_neg hn X.2.2⟩⟩

/-- Reversing the orientation does not change the subspace. -/
theorem plane_neg {n : ℕ} (hn : n ≠ 0) (X : infiniteOrientedGrassmannian n) :
    plane (neg hn X) = plane X :=
  rfl

/-- Reversing the orientation gives another oriented plane. -/
theorem neg_ne {n : ℕ} (hn : n ≠ 0) (X : infiniteOrientedGrassmannian n) : neg hn X ≠ X := by
  intro h
  have h1 : -X.2.1 = X.2.1 := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
  exact Module.Ray.ne_neg_self X.2.1 h1.symm

/-- Reversing the orientation twice gives the oriented plane back. -/
theorem neg_neg {n : ℕ} (hn : n ≠ 0) (X : infiniteOrientedGrassmannian n) :
    neg hn (neg hn X) = X := by
  obtain ⟨W, o⟩ := X
  exact congrArg (Sigma.mk W) (Subtype.ext (_root_.neg_neg o.1))

/-- Every subspace of dimension `n` of `ℝ^∞` has an orientation: the forgetful map is onto. -/
theorem surjective_forget (n : ℕ) :
    Function.Surjective (forget : infiniteOrientedGrassmannian n → infiniteGrassmannian n) := by
  intro W
  obtain ⟨b⟩ := Submodule.nonempty_basis_of_rank_eq W.2
  exact ⟨ofBasis W.1 b, rfl⟩

/-- **Two sheets.** For `n ≥ 1` two oriented planes have the same subspace exactly when they
are equal or differ by the reversal of the orientation. -/
theorem forget_eq_forget_iff {n : ℕ} (hn : n ≠ 0) (X Y : infiniteOrientedGrassmannian n) :
    forget Y = forget X ↔ Y = X ∨ Y = neg hn X := by
  constructor
  · obtain ⟨W, o⟩ := X
    obtain ⟨W', o'⟩ := Y
    rintro (rfl : W' = W)
    rcases Submodule.orientation_eq_or_eq_neg_of_rank_eq W'.2 o.1 o'.1 with h | h
    · exact Or.inl (congrArg (Sigma.mk W') (Subtype.ext h))
    · exact Or.inr (congrArg (Sigma.mk W') (Subtype.ext h))
  · rintro (rfl | rfl) <;> rfl

/-- The fibre of the forgetful map through an oriented plane consists of it and of the plane
with the opposite orientation, two points. -/
theorem forget_preimage {n : ℕ} (hn : n ≠ 0) (X : infiniteOrientedGrassmannian n) :
    forget ⁻¹' {forget X} = {X, neg hn X} := by
  ext Y
  exact forget_eq_forget_iff hn X Y

/-- The orthonormal frame obtained by replacing the `i`-th vector by its opposite. -/
noncomputable def flip {n q : ℕ}
    (v : {v : Fin n → EuclideanSpace ℝ (Fin q) // Orthonormal ℝ v}) (i : Fin n) :
    {v : Fin n → EuclideanSpace ℝ (Fin q) // Orthonormal ℝ v} :=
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

/-- The opposite of the oriented plane of a basis is the oriented plane of the basis with one
vector reversed. -/
theorem neg_ofBasis {n : ℕ} (hn : n ≠ 0) (W : Submodule ℝ (ℕ →₀ ℝ))
    (b : Module.Basis (Fin n) ℝ W) (i : Fin n) :
    neg hn (ofBasis W b) = ofBasis W (b.unitsSMul (Function.update 1 i (-1))) :=
  congrArg (Sigma.mk _) (Subtype.ext (Submodule.neg_orientation_eq_orientation_unitsSMul b i))

/-- **Orientation matters.** Replacing a vector of a frame by its opposite keeps the span and
reverses the orientation: the frame and the new frame give the two oriented planes of one
subspace. -/
theorem orientedPlane_flip (n q : ℕ)
    (v : {v : Fin n → EuclideanSpace ℝ (Fin q) // Orthonormal ℝ v}) (i : Fin n) :
    orientedPlane n q (flip v i) = neg (Fin.pos i).ne' (orientedPlane n q v) := by
  have hspan : Submodule.span ℝ (range fun j => finiteCoordinates q ((flip v i).1 j)) =
      Submodule.span ℝ (range fun j => finiteCoordinates q (v.1 j)) := by
    have h2 : (fun j => finiteCoordinates q ((flip v i).1 j)) =
        Function.update (fun j => finiteCoordinates q (v.1 j)) i
          (-(finiteCoordinates q (v.1 i))) := by
      funext j
      by_cases hj : j = i
      · subst hj
        simp [flip]
      · simp [flip, Function.update_of_ne hj]
    rw [h2]
    exact Submodule.span_range_update_neg _ i
  rw [orientedPlane_eq_ofBasis, orientedPlane_eq_ofBasis, neg_ofBasis _ _ _ i,
    ofBasis_eq_ofBasis_iff]
  refine ⟨hspan, 1, by simp, fun j => ?_⟩
  simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Module.Basis.span_apply, Module.Basis.unitsSMul_apply]
  by_cases hj : j = i
  · subst hj
    simp [flip]
  · simp [flip, Function.update_of_ne hj]

/-- A frame and the frame with one vector reversed give different oriented planes. -/
theorem orientedPlane_flip_ne (n q : ℕ)
    (v : {v : Fin n → EuclideanSpace ℝ (Fin q) // Orthonormal ℝ v}) (i : Fin n) :
    orientedPlane n q (flip v i) ≠ orientedPlane n q v := by
  rw [orientedPlane_flip]
  exact neg_ne _ _

/-- **The union.** Every oriented plane of `ℝ^∞` is the oriented plane of an orthonormal frame
of some `ℝ^q`. -/
theorem exists_orientedPlane_eq (n : ℕ) (X : infiniteOrientedGrassmannian n) :
    ∃ (q : ℕ) (v : {v : Fin n → EuclideanSpace ℝ (Fin q) // Orthonormal ℝ v}),
      orientedPlane n q v = X := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, ⟨fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩⟩, eq_of_zero _ _⟩
  obtain ⟨q, v, hv⟩ :=
    infiniteGrassmannian.Sanity.exists_infiniteGrassmannianSpan_eq n (forget X)
  rcases (forget_eq_forget_iff hn.ne' (orientedPlane n q v) X).1 hv.symm with h | h
  · exact ⟨q, v, h.symm⟩
  · exact ⟨q, flip v ⟨0, hn⟩, (orientedPlane_flip n q v ⟨0, hn⟩).trans h.symm⟩

/-! ### The union of the oriented Grassmannians `G̃_n(ℝ^{n+k})` -/

/-- The inclusion of the oriented Grassmannian `G̃_n(ℝ^{n+k})` in `G̃_n(ℝ^∞)`: an oriented plane
of `ℝ^{n+k}`, as an oriented plane of `ℝ^∞`, with the orientation carried over by the inclusion
`ℝ^{n+k} → ℝ^∞`. -/
noncomputable def stage (n k : ℕ) (X : orientedGrassmannian n k) :
    infiniteOrientedGrassmannian n :=
  ⟨infiniteGrassmannian.Sanity.stage n k X.1,
    ⟨Orientation.map (Fin n) (Submodule.equivMapOfInjective (finiteCoordinates (n + k))
        (finiteCoordinates_injective (n + k)) X.1.1) X.2.1,
      Submodule.exists_basis_orientation_eq_map _ _ X.2.2⟩⟩

/-- The stage of the oriented plane of a basis is the oriented plane of the image basis. -/
theorem stage_ofBasis (n k : ℕ) (W : Submodule ℝ (EuclideanSpace ℝ (Fin (n + k))))
    (b : Module.Basis (Fin n) ℝ W) :
    stage n k (orientedGrassmannian.Sanity.ofBasis W b) =
      ofBasis (W.map (finiteCoordinates (n + k)))
        (b.map (Submodule.equivMapOfInjective (finiteCoordinates (n + k))
          (finiteCoordinates_injective (n + k)) W)) :=
  congrArg (Sigma.mk _) (Subtype.ext (Submodule.orientation_map_equivMapOfInjective _ _ b))

/-- The oriented plane of `ℝ^∞` of an orthonormal frame of `ℝ^{n+k}` is the image of its
oriented plane in `ℝ^{n+k}`. -/
theorem orientedPlane_eq_stage (n k : ℕ)
    (v : {v : Fin n → EuclideanSpace ℝ (Fin (n + k)) // Orthonormal ℝ v}) :
    orientedPlane n (n + k) v = stage n k (orientedGrassmannian.Sanity.q n k v) := by
  rw [orientedGrassmannian.Sanity.q_eq_ofBasis, stage_ofBasis, orientedPlane_eq_ofBasis,
    ofBasis_eq_ofBasis_iff]
  refine ⟨by rw [Submodule.map_span, ← range_comp]; rfl, 1, by simp, fun j => ?_⟩
  simp [Matrix.one_apply, Finset.sum_ite_eq', Module.Basis.span_apply,
    Submodule.coe_equivMapOfInjective_apply]

/-- **The source's wording, on the oriented Grassmannians.** A set of oriented planes of `ℝ^∞`
is open in `G̃_n(ℝ^∞)` exactly when its intersection with every oriented Grassmannian
`G̃_n(ℝ^{n+k})`, the quotient of the Stiefel manifold of `n`-frames of `ℝ^{n+k}`, is open
there. -/
theorem isOpen_iff_forall_stage (n : ℕ) (U : Set (infiniteOrientedGrassmannian n)) :
    IsOpen U ↔ ∀ k, IsOpen (stage n k ⁻¹' U) := by
  rw [isOpen_iff]
  have key : ∀ k, orientedPlane n (n + k) ⁻¹' U =
      orientedGrassmannian.Sanity.q n k ⁻¹' (stage n k ⁻¹' U) := fun k => by
    ext v
    exact iff_of_eq (congrArg (fun W => W ∈ U) (orientedPlane_eq_stage n k v))
  constructor
  · intro h k
    rw [← (orientedGrassmannian.Sanity.isQuotientMap_q n k).isOpen_preimage, ← key]
    exact h (n + k)
  · intro h q
    rcases lt_or_ge q n with hq | hq
    · have := infiniteGrassmannian.Sanity.isEmpty_orthonormal hq
      rw [eq_empty_of_isEmpty (orientedPlane n q ⁻¹' U)]
      exact isOpen_empty
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hq
      rw [key]
      exact (orientedGrassmannian.Sanity.isQuotientMap_q n k).continuous.isOpen_preimage _ (h k)

/-- The inclusion of each oriented Grassmannian `G̃_n(ℝ^{n+k})` in `G̃_n(ℝ^∞)` is continuous. -/
theorem continuous_stage (n k : ℕ) : Continuous (stage n k) :=
  continuous_def.2 fun U hU => (isOpen_iff_forall_stage n U).1 hU k

/-- The inclusions of the oriented Grassmannians are compatible with forgetting the
orientation. -/
theorem forget_stage (n k : ℕ) (X : orientedGrassmannian n k) :
    forget (stage n k X) =
      infiniteGrassmannian.Sanity.stage n k (orientedGrassmannian.Sanity.forget X) :=
  rfl

/-- **The union.** Every oriented plane of `ℝ^∞` lies in some `G̃_n(ℝ^{n+k})`. -/
theorem iUnion_range_stage (n : ℕ) : ⋃ k, range (stage n k) = univ := by
  refine eq_univ_of_forall fun X => mem_iUnion.2 ?_
  obtain ⟨q, v, rfl⟩ := exists_orientedPlane_eq n X
  rcases lt_or_ge q n with hq | hq
  · exact ((infiniteGrassmannian.Sanity.isEmpty_orthonormal hq).false v).elim
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hq
    exact ⟨k, _, (orientedPlane_eq_stage n k v).symm⟩

/-! ### Oriented lines -/

/-- The line of `ℝ^∞` through the vector `(cos t, sin t, 0, 0, …)`, oriented by that vector: a
point of `G̃_1(ℝ^∞)`. -/
noncomputable def orientedLine (t : ℝ) : infiniteOrientedGrassmannian 1 :=
  orientedPlane 1 2 (infiniteGrassmannian.Sanity.circleFrame t)

theorem continuous_orientedLine : Continuous orientedLine :=
  (continuous_orientedPlane 1 2).comp infiniteGrassmannian.Sanity.continuous_circleFrame

theorem forget_orientedLine (t : ℝ) :
    forget (orientedLine t) = infiniteGrassmannian.Sanity.line t :=
  rfl

/-- **A half turn reverses the orientation.** The oriented line through `(cos π, sin π) =
(-1, 0)` is the line through `(1, 0)` with the opposite orientation. -/
theorem orientedLine_pi : orientedLine Real.pi = neg one_ne_zero (orientedLine 0) := by
  have h : infiniteGrassmannian.Sanity.circleFrame Real.pi =
      flip (infiniteGrassmannian.Sanity.circleFrame 0) 0 := by
    apply Subtype.ext
    funext i
    rw [Subsingleton.elim i 0]
    ext j
    fin_cases j <;> simp [infiniteGrassmannian.Sanity.circleFrame, flip]
  show orientedPlane 1 2 _ = _
  rw [h]
  exact orientedPlane_flip 1 2 _ 0

/-- **The two sheets are joined.** In `G̃_1(ℝ^∞)` there is a path from an oriented line to the
same line with the opposite orientation, another point: the oriented Grassmannian is not the
disjoint union of two copies of the Grassmannian. -/
theorem exists_continuous_neg : ∃ (c : ℝ → infiniteOrientedGrassmannian 1) (s t : ℝ),
    Continuous c ∧ c t = neg one_ne_zero (c s) ∧ c t ≠ c s :=
  ⟨orientedLine, 0, Real.pi, continuous_orientedLine, orientedLine_pi,
    orientedLine_pi ▸ neg_ne one_ne_zero (orientedLine 0)⟩

/-- **Something that fails.** The oriented line through `(1, 0, 0, …)` is not an open point of
`G̃_1(ℝ^∞)`: every neighbourhood of it contains other oriented lines. -/
theorem not_isOpen_singleton_orientedLine_zero :
    ¬ IsOpen ({orientedLine 0} : Set (infiniteOrientedGrassmannian 1)) := by
  intro h
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (h.preimage continuous_orientedLine) 0 rfl
  have ht0 : 0 < min (ε / 2) 1 := lt_min (half_pos hε) one_pos
  have ht : min (ε / 2) 1 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have h1 : infiniteGrassmannian.Sanity.line (min (ε / 2) 1) = infiniteGrassmannian.Sanity.line 0 :=
    congrArg forget (hball ht : orientedLine (min (ε / 2) 1) = orientedLine 0)
  have h2 := (infiniteGrassmannian.Sanity.single_mem_line_iff 0).2 Real.sin_zero
  rw [← h1, infiniteGrassmannian.Sanity.single_mem_line_iff] at h2
  have h3 : 0 < Real.sin (min (ε / 2) 1) :=
    Real.sin_pos_of_pos_of_lt_pi ht0
      (lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.two_le_pi]))
  exact h3.ne' h2

/-- **Something that fails.** The space `G̃_1(ℝ^∞)` of the oriented lines of `ℝ^∞` is not a
discrete space. -/
theorem not_discreteTopology_one : ¬ DiscreteTopology (base 1) :=
  fun _ => not_isOpen_singleton_orientedLine_zero (isOpen_discrete _)

/-! ### The bundle -/

/-- The sequence of the coordinates of a point of `ℝ^∞`. -/
def coords (x : realInfinity) : ℕ →₀ ℝ :=
  x

/-- **The projection.** The map sends a pair `(ℓ, v)` of an oriented plane and a vector of its
subspace to `ℓ`. -/
theorem proj_apply (n : ℕ) (ℓ : infiniteOrientedGrassmannian n) (v : realInfinity)
    (h : v ∈ plane ℓ) : (universalOrientedBundle n).1.hom ⟨(ℓ, v), h⟩ = ℓ :=
  rfl

/-- **The fibre.** The vectors of the points of the total space over an oriented plane `ℓ` are
exactly the vectors of the subspace beneath `ℓ`: the fibre is `{ℓ} × ℓ`. -/
theorem exists_proj_eq_iff (n : ℕ) (ℓ : infiniteOrientedGrassmannian n) (v : realInfinity) :
    (∃ z, (universalOrientedBundle n).1.hom z = ℓ ∧ z.1.2 = v) ↔ v ∈ plane ℓ := by
  constructor
  · rintro ⟨z, rfl, rfl⟩
    exact z.2
  · intro h
    exact ⟨⟨(ℓ, v), h⟩, rfl, rfl⟩

/-- Two points of the total space over the same oriented plane with the same vector are
equal. -/
theorem ext (n : ℕ) (z z' : {z : infiniteOrientedGrassmannian n × realInfinity // z.2 ∈ z.1.1.1})
    (h : (universalOrientedBundle n).1.hom z = (universalOrientedBundle n).1.hom z')
    (h' : z.1.2 = z'.1.2) : z = z' :=
  Subtype.ext (Prod.ext h h')

/-- The zero section: an oriented plane with the zero vector. -/
noncomputable def zeroSection (n : ℕ) (ℓ : infiniteOrientedGrassmannian n) :
    {z : infiniteOrientedGrassmannian n × realInfinity // z.2 ∈ z.1.1.1} :=
  ⟨(ℓ, (0 : ℕ →₀ ℝ)), (Submodule.zero_mem ℓ.1.1 : (0 : ℕ →₀ ℝ) ∈ ℓ.1.1)⟩

/-- The zero section is continuous. -/
theorem continuous_zeroSection (n : ℕ) : Continuous (zeroSection n) :=
  (Continuous.prodMk continuous_id continuous_const).subtype_mk _

/-- The zero section is a section of the projection. -/
theorem proj_zeroSection (n : ℕ) (ℓ : infiniteOrientedGrassmannian n) :
    (universalOrientedBundle n).1.hom (zeroSection n ℓ) = ℓ :=
  rfl

/-- The projection is onto. -/
theorem surjective_proj (n : ℕ) : Function.Surjective (universalOrientedBundle n).1.hom :=
  fun ℓ => ⟨zeroSection n ℓ, rfl⟩

/-- The fibres are vector spaces of dimension `n`: the subspace beneath an oriented plane has
dimension `n`. -/
theorem finrank_plane {n : ℕ} (ℓ : infiniteOrientedGrassmannian n) :
    Module.finrank ℝ (plane ℓ) = n :=
  infiniteGrassmannian.Sanity.finrank_eq n (forget ℓ)

/-- **The fibre, as a space.** The fibre of the projection over an oriented plane `ℓ` is
homeomorphic to the subspace beneath `ℓ`, a subspace of `ℝ^∞`, by `(ℓ, v) ↦ v`. -/
theorem exists_homeomorph_fibre (n : ℕ) (ℓ : infiniteOrientedGrassmannian n) :
    ∃ h : {z // (universalOrientedBundle n).1.hom z = ℓ} ≃ₜ {v : realInfinity // v ∈ plane ℓ},
      ∀ z, (h z).1 = z.1.1.2 := by
  refine ⟨{ toFun := fun z => ⟨z.1.1.2, by obtain ⟨z, rfl⟩ := z; exact z.2⟩
            invFun := fun v => ⟨⟨(ℓ, v.1), v.2⟩, rfl⟩
            left_inv := ?_
            right_inv := fun v => rfl
            continuous_toFun := ?_
            continuous_invFun := ?_ }, fun z => rfl⟩
  · rintro ⟨z, rfl⟩
    rfl
  · exact (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  · exact ((Continuous.prodMk continuous_const continuous_subtype_val).subtype_mk _).subtype_mk _

/-- **The bundle of rank zero.** For `n = 0` the projection is a bijection: the base is a
point, the only vector is zero, and the total space is a point. -/
theorem bijective_proj_zero : Function.Bijective (universalOrientedBundle 0).1.hom := by
  refine ⟨fun z z' h => ext 0 z z' h ?_, surjective_proj 0⟩
  have h0 : ∀ y : {z : infiniteOrientedGrassmannian 0 × realInfinity // z.2 ∈ z.1.1.1},
      coords y.1.2 = 0 := fun y =>
    (Submodule.mem_bot ℝ).1 (Eq.mp (congrArg (fun W : Submodule ℝ (ℕ →₀ ℝ) => coords y.1.2 ∈ W)
      (infiniteGrassmannian.Sanity.eq_bot_of_zero (forget y.1.1))) y.2)
  exact (h0 z).trans (h0 z').symm

/-! ### The fibres: oriented vector spaces -/

/-- The point `(ℓ, v)` of the fibre of the projection over `ℓ`, for a vector `v` of the
subspace beneath `ℓ`. -/
def fibreMk {n : ℕ} (ℓ : infiniteOrientedGrassmannian n) (v : plane ℓ) :
    {z // (universalOrientedBundle n).1.hom z = ℓ} :=
  ⟨⟨(ℓ, v.1), v.2⟩, rfl⟩

/-- **The vector space structure of the fibres.** In the vector space of the bundle over `ℓ`,
the linear combination `t₁ (ℓ, v₁) + t₂ (ℓ, v₂)` is the point `(ℓ, t₁ v₁ + t₂ v₂)`. -/
theorem smul_add_smul (n : ℕ) (ℓ : infiniteOrientedGrassmannian n) (t₁ t₂ : ℝ)
    (v₁ v₂ : plane ℓ) :
    letI := ((universalOrientedBundle n).2 ℓ).1
    letI := ((universalOrientedBundle n).2 ℓ).2.1
    t₁ • fibreMk ℓ v₁ + t₂ • fibreMk ℓ v₂ = fibreMk ℓ (t₁ • v₁ + t₂ • v₂) :=
  rfl

/-- The zero vector of the fibre over `ℓ` is the point of the zero section. -/
theorem zero_eq (n : ℕ) (ℓ : infiniteOrientedGrassmannian n) :
    letI := ((universalOrientedBundle n).2 ℓ).1
    (0 : {z // (universalOrientedBundle n).1.hom z = ℓ}) = ⟨zeroSection n ℓ, rfl⟩ :=
  rfl

/-- **The fibre is the oriented vector space of the base point.** The fibre over `ℓ`, with its
structure of a vector space, is isomorphic to the subspace beneath `ℓ` by a linear map that
sends the point `(ℓ, v)` to the vector `v`, and this map carries the orientation of the fibre
to the orientation of the subspace that `ℓ` carries. -/
theorem exists_linearEquiv_fibre (n : ℕ) (ℓ : infiniteOrientedGrassmannian n) :
    letI := ((universalOrientedBundle n).2 ℓ).1
    letI := ((universalOrientedBundle n).2 ℓ).2.1
    ∃ e : {z // (universalOrientedBundle n).1.hom z = ℓ} ≃ₗ[ℝ] plane ℓ,
      (∀ v, e (fibreMk ℓ v) = v) ∧
        Orientation.map (Fin n) e ((universalOrientedBundle n).2 ℓ).2.2 = ℓ.2.1 := by
  let _ := ((universalOrientedBundle n).2 ℓ).1
  let _ := ((universalOrientedBundle n).2 ℓ).2.1
  let e : {z // (universalOrientedBundle n).1.hom z = ℓ} ≃ₗ[ℝ] plane ℓ :=
    (universalOrientedBundle.fibreEquiv ℓ).linearEquiv ℝ
  refine ⟨e, fun _ => rfl, ?_⟩
  have h := (Orientation.map (Fin n) e).apply_symm_apply (ℓ.2 : Orientation ℝ ℓ.1.1 (Fin n))
  rw [Orientation.map_symm] at h
  exact h

/-- **The rank.** The fibres are real vector spaces of dimension `n`. -/
theorem finrank_fibre (n : ℕ) (ℓ : infiniteOrientedGrassmannian n) :
    letI := ((universalOrientedBundle n).2 ℓ).1
    letI := ((universalOrientedBundle n).2 ℓ).2.1
    Module.finrank ℝ {z // (universalOrientedBundle n).1.hom z = ℓ} = n := by
  let _ := ((universalOrientedBundle n).2 ℓ).1
  let _ := ((universalOrientedBundle n).2 ℓ).2.1
  let e : {z // (universalOrientedBundle n).1.hom z = ℓ} ≃ₗ[ℝ] plane ℓ :=
    (universalOrientedBundle.fibreEquiv ℓ).linearEquiv ℝ
  exact e.finrank_eq.trans (finrank_plane ℓ)

/-! ### The orientation of the fibres -/

/-- The orientation of the fibre over an oriented plane `ℓ`, carried to the subspace beneath
`ℓ` by the linear bijection `(ℓ, v) ↦ v` of the fibre with that subspace. -/
noncomputable def fibreOrientation {n : ℕ} (ℓ : infiniteOrientedGrassmannian n) :
    Orientation ℝ (plane ℓ) (Fin n) :=
  letI := ((universalOrientedBundle n).2 ℓ).1
  letI := ((universalOrientedBundle n).2 ℓ).2.1
  let e : {z // (universalOrientedBundle n).1.hom z = ℓ} ≃ₗ[ℝ] plane ℓ :=
    (universalOrientedBundle.fibreEquiv ℓ).linearEquiv ℝ
  Orientation.map (Fin n) e ((universalOrientedBundle n).2 ℓ).2.2

/-- **Each fibre carries the orientation given by its base point.** The orientation of the
fibre over `ℓ` is, on the subspace beneath `ℓ`, the orientation that `ℓ` carries. -/
theorem fibreOrientation_eq {n : ℕ} (ℓ : infiniteOrientedGrassmannian n) :
    fibreOrientation ℓ = ℓ.2.1 := by
  let _ := ((universalOrientedBundle n).2 ℓ).1
  let _ := ((universalOrientedBundle n).2 ℓ).2.1
  let e : {z // (universalOrientedBundle n).1.hom z = ℓ} ≃ₗ[ℝ] plane ℓ :=
    (universalOrientedBundle.fibreEquiv ℓ).linearEquiv ℝ
  have h := (Orientation.map (Fin n) e).apply_symm_apply (ℓ.2 : Orientation ℝ ℓ.1.1 (Fin n))
  rw [Orientation.map_symm] at h
  exact h

/-- The fibre over the oriented plane of a frame is oriented by the frame. -/
theorem fibreOrientation_orientedPlane (n q : ℕ)
    (v : {v : Fin n → EuclideanSpace ℝ (Fin q) // Orthonormal ℝ v}) :
    fibreOrientation (orientedPlane n q v) =
      (Module.Basis.span (v.2.linearIndependent.map' (finiteCoordinates q)
        (LinearMap.ker_eq_bot.2 (finiteCoordinates_injective q)))).orientation
          (M := Submodule.span ℝ (range fun i => finiteCoordinates q (v.1 i))) :=
  fibreOrientation_eq _

/-- The fibres over the two oriented planes of one subspace are the same vector space with
opposite orientations. -/
theorem fibreOrientation_neg {n : ℕ} (hn : n ≠ 0) (ℓ : infiniteOrientedGrassmannian n) :
    fibreOrientation (neg hn ℓ) = -fibreOrientation ℓ := by
  rw [fibreOrientation_eq, fibreOrientation_eq]
  rfl

/-! ### Frames -/

/-- The chart of the frames of `ℝ^q`: a frame `v` and coefficients `a` go to the oriented plane
of the frame with the vector `∑ aᵢ vᵢ`. -/
noncomputable def frameChart (n q : ℕ)
    (p : {v : Fin n → EuclideanSpace ℝ (Fin q) // Orthonormal ℝ v} × (Fin n → ℝ)) :
    {z : infiniteOrientedGrassmannian n × realInfinity // z.2 ∈ z.1.1.1} :=
  ⟨(orientedPlane n q p.1, incl q (∑ i, p.2 i • p.1.1 i)), by
    show finiteCoordinates q (∑ i, p.2 i • p.1.1 i) ∈
      Submodule.span ℝ (range fun i => finiteCoordinates q (p.1.1 i))
    rw [map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))⟩

/-- The chart of the frames of `ℝ^q` is continuous, for the product topology of the total
space. -/
theorem continuous_frameChart (n q : ℕ) : Continuous (frameChart n q) := by
  refine Continuous.subtype_mk (Continuous.prodMk
    ((continuous_orientedPlane n q).comp continuous_fst) ((continuous_incl q).comp ?_)) _
  exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_snd).smul
    ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst))

/-- The chart of a frame lies over the oriented plane of the frame. -/
theorem proj_frameChart (n q : ℕ)
    (p : {v : Fin n → EuclideanSpace ℝ (Fin q) // Orthonormal ℝ v} × (Fin n → ℝ)) :
    (universalOrientedBundle n).1.hom (frameChart n q p) = orientedPlane n q p.1 :=
  rfl

/-- Every point of the total space is in the image of a chart of frames. -/
theorem exists_frameChart_eq (n : ℕ)
    (z : {z : infiniteOrientedGrassmannian n × realInfinity // z.2 ∈ z.1.1.1}) :
    ∃ q p, frameChart n q p = z := by
  obtain ⟨⟨ℓ, w⟩, hw⟩ := z
  obtain ⟨q, v, rfl⟩ := exists_orientedPlane_eq n ℓ
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
    (show coords w ∈ Submodule.span ℝ (range fun i => finiteCoordinates q (v.1 i)) from hw)
  refine ⟨q, (v, a), Subtype.ext (Prod.ext rfl ?_)⟩
  exact (map_sum (finiteCoordinates q) _ _).trans
    ((Finset.sum_congr rfl fun i _ => map_smul _ _ _).trans ha)

/-- **The fibre over the oriented plane of a frame is `ℝⁿ`.** Different coefficients of one
frame give different vectors. -/
theorem frameChart_injective (n q : ℕ)
    (v : {v : Fin n → EuclideanSpace ℝ (Fin q) // Orthonormal ℝ v}) :
    Function.Injective fun a : Fin n → ℝ => frameChart n q (v, a) := by
  intro a a' h
  have h1 : finiteCoordinates q (∑ i, a i • v.1 i) = finiteCoordinates q (∑ i, a' i • v.1 i) :=
    congrArg (fun z : {z : infiniteOrientedGrassmannian n × realInfinity // z.2 ∈ z.1.1.1} =>
      z.1.2) h
  have h2 := finiteCoordinates_injective q h1
  exact v.2.linearIndependent.fintypeLinearCombination_injective
    (by simpa only [Fintype.linearCombination_apply] using h2)

/-- **The fibres are not points.** Over the oriented line through `(1, 0, 0, …)` the vectors
`t · (1, 0, 0, …)` form a continuous path of the total space that is not constant. -/
theorem exists_continuous_fibre_path :
    ∃ c : ℝ → {z : infiniteOrientedGrassmannian 1 × realInfinity // z.2 ∈ z.1.1.1},
      Continuous c ∧ ∀ t, (universalOrientedBundle 1).1.hom (c t) = orientedLine 0 ∧
        coords (c t).1.2 0 = t := by
  refine ⟨fun t => frameChart 1 2 (infiniteGrassmannian.Sanity.circleFrame 0, fun _ => t),
    (continuous_frameChart 1 2).comp
      (Continuous.prodMk continuous_const (continuous_pi fun _ => continuous_id)),
    fun t => ⟨rfl, ?_⟩⟩
  show finiteCoordinates 2 (∑ i : Fin 1, t • (infiniteGrassmannian.Sanity.circleFrame 0).1 i) 0 = t
  rw [finiteCoordinates_apply, dif_pos (by norm_num)]
  simp [infiniteGrassmannian.Sanity.circleFrame]

/-! ### The pullback of the tautological bundle -/

/-- **The pullback of the tautological bundle.** The total space is the pullback, along the map
`G̃_n(ℝ^∞) → G_n(ℝ^∞)` that forgets the orientation, of the tautological bundle over
`G_n(ℝ^∞)`, the pairs of a subspace of dimension `n` of `ℝ^∞` and a vector of it: the pairs of
an oriented plane and a point of the tautological bundle over its subspace form a space
homeomorphic to the total space, compatibly with the projections and the vectors. -/
theorem exists_homeomorph_pullback (n : ℕ) :
    ∃ h : {z : infiniteOrientedGrassmannian n × realInfinity // z.2 ∈ z.1.1.1} ≃ₜ
        {p : infiniteOrientedGrassmannian n ×
          {y : infiniteGrassmannian n × realInfinity // y.2 ∈ y.1.1} // forget p.1 = p.2.1.1},
      ∀ z, (h z).1.1 = (universalOrientedBundle n).1.hom z ∧ (h z).1.2.1.2 = z.1.2 := by
  refine ⟨{ toFun := fun z => ⟨(z.1.1, ⟨(forget z.1.1, z.1.2), z.2⟩), rfl⟩
            invFun := fun p => ⟨(p.1.1, p.1.2.1.2), by
              have h := p.1.2.2
              rw [← p.2] at h
              exact h⟩
            left_inv := fun z => rfl
            right_inv := fun p => Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext p.2 rfl)))
            continuous_toFun := ?_
            continuous_invFun := ?_ }, fun z => ⟨rfl, rfl⟩⟩
  · exact Continuous.subtype_mk (Continuous.prodMk (continuous_fst.comp continuous_subtype_val)
      (Continuous.subtype_mk (Continuous.prodMk
        ((continuous_forget n).comp (continuous_fst.comp continuous_subtype_val))
        (continuous_snd.comp continuous_subtype_val)) _)) _
  · exact Continuous.subtype_mk (Continuous.prodMk (continuous_fst.comp continuous_subtype_val)
      (continuous_snd.comp (continuous_subtype_val.comp
        (continuous_snd.comp continuous_subtype_val)))) _

/-! ### Links -/

/-- **The link with `RealInfinity`.** The space `ℝ^∞` is the space `RealInfinity` of the
finitely supported sequences with the direct limit topology of its stages `ℝ^k`, by the
homeomorphism that keeps each sequence. -/
theorem exists_homeomorph_realInfinity :
    ∃ h : realInfinity ≃ₜ RealInfinity, ∀ (x : realInfinity) (i : ℕ), h x i = coords x i := by
  refine ⟨{ toFun := fun x => x
            invFun := fun x => x
            left_inv := fun x => rfl
            right_inv := fun x => rfl
            continuous_toFun := continuous_def.2 fun U hU => (realInfinity_isOpen_iff _).2 ?_
            continuous_invFun := continuous_def.2 fun U hU =>
              (RealInfinity.isSeqColimit_ofEuclidean.isOpen_iff _).2 ?_ }, fun x i => rfl⟩
  · exact (RealInfinity.isSeqColimit_ofEuclidean.isOpen_iff U).1 hU
  · exact (realInfinity_isOpen_iff U).1 hU

/-- **The link with the frames modulo positive determinant.** The classes of the frames of `n`
linearly independent vectors of `ℝ^∞`, two frames being identified when they span the same
subspace and differ by a matrix of positive determinant, are the oriented planes of `ℝ^∞`: the
class of a frame goes to its span oriented by the frame, compatibly with the maps to the
subspaces. -/
theorem exists_bijective_orientedGrassmannian (n : ℕ) :
    ∃ Φ : OrientedGrassmannian (ℕ →₀ ℝ) n → infiniteOrientedGrassmannian n,
      Function.Bijective Φ ∧ (∀ x, plane (Φ x) = (OrientedGrassmannian.proj x).1) ∧
      ∀ v : StiefelManifold ℝ (ℕ →₀ ℝ) n,
        Φ (Quot.mk _ v) = ofBasis (Submodule.span ℝ (range v.1)) (Module.Basis.span v.2) := by
  refine ⟨Quot.lift (fun v : StiefelManifold ℝ (ℕ →₀ ℝ) n =>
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
  · rintro ⟨⟨W, hW⟩, ⟨o, b, rfl⟩⟩
    refine ⟨Quot.mk _ ⟨fun i => (b i : ℕ →₀ ℝ), Submodule.linearIndependent_coe_basis b⟩, ?_⟩
    show ofBasis (Submodule.span ℝ (range fun i => (b i : ℕ →₀ ℝ)))
      (Module.Basis.span (Submodule.linearIndependent_coe_basis b)) = ofBasis W b
    rw [ofBasis_eq_ofBasis_iff]
    refine ⟨Submodule.span_range_coe_basis b, 1, by simp, fun j => ?_⟩
    simp [Matrix.one_apply, Finset.sum_ite_eq', Module.Basis.span_apply]
  · intro x
    induction x using Quot.ind with | _ v => ?_
    rfl

end TopCat.universalOrientedBundle.Sanity

namespace TopCat.orientedGrassmannianCover.Sanity

open TopCat Module Set

/-! ### The map -/

/-- The map forgets the orientation: the image of an oriented plane is its subspace. -/
theorem coe_apply (n : ℕ) (X : infiniteOrientedGrassmannian n) :
    ((orientedGrassmannianCover n).hom X).1 = X.1.1 :=
  rfl

/-- The oriented plane of an orthonormal frame of `ℝ^q` goes to the span of the frame. -/
theorem apply_span (n q : ℕ) (v : {v : Fin n → EuclideanSpace ℝ (Fin q) // Orthonormal ℝ v}) :
    (orientedGrassmannianCover n).hom (infiniteOrientedGrassmannianSpan v) =
      infiniteGrassmannianSpan v :=
  rfl

/-- The map is continuous. -/
theorem continuous (n : ℕ) : Continuous (orientedGrassmannianCover n).hom :=
  universalOrientedBundle.Sanity.continuous_forget n

/-- Every plane has an orientation: the map is onto. -/
theorem surjective (n : ℕ) : Function.Surjective (orientedGrassmannianCover n).hom :=
  universalOrientedBundle.Sanity.surjective_forget n

/-! ### The two sheets -/

/-- The oriented plane with the same subspace and the opposite orientation, for `n ≥ 1`. -/
noncomputable def opposite {n : ℕ} (hn : n ≠ 0) (X : infiniteOrientedGrassmannian n) :
    infiniteOrientedGrassmannian n :=
  ⟨X.1, ⟨-X.2.1, Submodule.exists_basis_orientation_eq_neg hn X.2.2⟩⟩

/-- Reversing the orientation does not change the image. -/
theorem apply_opposite {n : ℕ} (hn : n ≠ 0) (X : infiniteOrientedGrassmannian n) :
    (orientedGrassmannianCover n).hom (opposite hn X) = (orientedGrassmannianCover n).hom X :=
  rfl

/-- Reversing the orientation gives another oriented plane. -/
theorem opposite_ne {n : ℕ} (hn : n ≠ 0) (X : infiniteOrientedGrassmannian n) :
    opposite hn X ≠ X :=
  universalOrientedBundle.Sanity.neg_ne hn X

/-- Reversing the orientation twice gives the oriented plane back. -/
theorem opposite_opposite {n : ℕ} (hn : n ≠ 0) (X : infiniteOrientedGrassmannian n) :
    opposite hn (opposite hn X) = X :=
  universalOrientedBundle.Sanity.neg_neg hn X

/-- **Two sheets.** For `n ≥ 1` two oriented planes have the same image exactly when they are
equal or opposite. -/
theorem apply_eq_iff {n : ℕ} (hn : n ≠ 0) (X Y : infiniteOrientedGrassmannian n) :
    (orientedGrassmannianCover n).hom Y = (orientedGrassmannianCover n).hom X ↔
      Y = X ∨ Y = opposite hn X :=
  universalOrientedBundle.Sanity.forget_eq_forget_iff hn X Y

/-- For `n ≥ 1` the fibre over a plane consists of two points, the plane with its two
orientations. -/
theorem ncard_preimage {n : ℕ} (hn : n ≠ 0) (W : infiniteGrassmannian n) :
    ((orientedGrassmannianCover n).hom ⁻¹' {W}).ncard = 2 := by
  obtain ⟨X, rfl⟩ := surjective n W
  have h : (orientedGrassmannianCover n).hom ⁻¹' {(orientedGrassmannianCover n).hom X} =
      {X, opposite hn X} := by
    ext Y
    exact apply_eq_iff hn X Y
  rw [h]
  exact Set.ncard_pair (opposite_ne hn X).symm

/-- Reversing the orientation is continuous. -/
theorem continuous_opposite {n : ℕ} (hn : n ≠ 0) : Continuous (opposite hn) := by
  refine (universalOrientedBundle.Sanity.continuous_iff n _).2 fun q => ?_
  have h : (fun v => opposite hn (universalOrientedBundle.Sanity.orientedPlane n q v)) =
      fun v => universalOrientedBundle.Sanity.orientedPlane n q
        (universalOrientedBundle.Sanity.flip v ⟨0, Nat.pos_of_ne_zero hn⟩) :=
    funext fun v => (universalOrientedBundle.Sanity.orientedPlane_flip n q v _).symm
  rw [h]
  refine (universalOrientedBundle.Sanity.continuous_orientedPlane n q).comp ?_
  exact Continuous.subtype_mk (Continuous.update continuous_subtype_val _
    ((continuous_apply _).comp continuous_subtype_val).neg) _

/-- The map is a quotient map. -/
theorem isQuotientMap (n : ℕ) : Topology.IsQuotientMap (orientedGrassmannianCover n).hom := by
  refine ⟨Topology.isCoinducing_iff.2 fun s => ⟨fun h => ?_, fun h => h.preimage (continuous n)⟩,
    surjective n⟩
  exact (infiniteGrassmannian.Sanity.isOpen_iff n s).2 fun q =>
    (universalOrientedBundle.Sanity.isOpen_iff n _).1 h q


/-! ### The covering -/

/-- The group of order two acts on the oriented planes, for `n ≥ 1`: the element `-1`
reverses the orientation. -/
@[reducible] noncomputable def signAction {n : ℕ} (hn : n ≠ 0) :
    MulAction ℤˣ (infiniteOrientedGrassmannian n) where
  smul u X := if u = 1 then X else opposite hn X
  one_smul X := if_pos rfl
  mul_smul u v X := by
    change (if u * v = 1 then X else opposite hn X) =
      if u = 1 then (if v = 1 then X else opposite hn X)
      else opposite hn (if v = 1 then X else opposite hn X)
    have h : (-1 : ℤˣ) ≠ 1 := by decide
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl
    · simp
    · simp [h]
    · simp [h]
    · simp [h, opposite_opposite]

/-- **A sheet around an oriented plane.** For linear forms `φ₁, …, φₙ` on `ℝ^∞`, the oriented
planes with a positive basis `c` whose matrix `(φᵢ (cⱼ))` has a positive determinant form an
open set of `G̃_n(ℝ^∞)`. -/
theorem isOpen_setOf_det_pos (n : ℕ) (φ : Fin n → (ℕ →₀ ℝ) →ₗ[ℝ] ℝ) :
    IsOpen {Y : infiniteOrientedGrassmannian n | ∃ c : Module.Basis (Fin n) ℝ Y.1.1,
      c.orientation (M := Y.1.1) = Y.2.1 ∧
        0 < Matrix.det (Matrix.of fun i j => φ i (c j : ℕ →₀ ℝ))} := by
  refine (universalOrientedBundle.Sanity.isOpen_iff n _).2 fun q => ?_
  have h : universalOrientedBundle.Sanity.orientedPlane n q ⁻¹'
      {Y : infiniteOrientedGrassmannian n | ∃ c : Module.Basis (Fin n) ℝ Y.1.1,
        c.orientation (M := Y.1.1) = Y.2.1 ∧
          0 < Matrix.det (Matrix.of fun i j => φ i (c j : ℕ →₀ ℝ))} =
      {w | 0 < Matrix.det (Matrix.of fun i j => φ i (finiteCoordinates q (w.1 j)))} := by
    ext w
    have hli := w.2.linearIndependent.map' (finiteCoordinates q)
      (LinearMap.ker_eq_bot.2 (finiteCoordinates_injective q))
    have hc₀ : (Matrix.of fun i j => φ i ((Module.Basis.span hli j : _) : ℕ →₀ ℝ)) =
        Matrix.of fun i j => φ i (finiteCoordinates q (w.1 j)) := by
      ext i j
      simp only [Matrix.of_apply, Module.Basis.span_apply, Function.comp_apply]
    constructor
    · rintro ⟨c, hc, hpos⟩
      change 0 < Matrix.det (Matrix.of fun i j => φ i (finiteCoordinates q (w.1 j)))
      rw [← hc₀]
      exact (Submodule.det_forms_pos_iff_of_orientation_eq φ (c := Module.Basis.span hli)
        (c' := c) hc.symm).1 hpos
    · intro hpos
      change 0 < Matrix.det (Matrix.of fun i j => φ i (finiteCoordinates q (w.1 j))) at hpos
      rw [← hc₀] at hpos
      exact ⟨Module.Basis.span hli, rfl, hpos⟩
  rw [h]
  refine isOpen_lt continuous_const (Continuous.matrix_det (continuous_pi fun i =>
    continuous_pi fun j => ?_))
  exact ((φ i).comp (finiteCoordinates q)).continuous_of_finiteDimensional.comp
    ((continuous_apply j).comp continuous_subtype_val)


/-- An oriented plane and its opposite do not both have a positive basis on which the matrix
of `n` linear forms has a positive determinant. -/
theorem not_det_pos_opposite {n : ℕ} (hn : n ≠ 0) (φ : Fin n → (ℕ →₀ ℝ) →ₗ[ℝ] ℝ)
    (Y : infiniteOrientedGrassmannian n)
    (h : ∃ c : Module.Basis (Fin n) ℝ Y.1.1, c.orientation (M := Y.1.1) = Y.2.1 ∧
      0 < Matrix.det (Matrix.of fun i j => φ i (c j : ℕ →₀ ℝ))) :
    ¬ ∃ c : Module.Basis (Fin n) ℝ (opposite hn Y).1.1,
      c.orientation (M := (opposite hn Y).1.1) = (opposite hn Y).2.1 ∧
        0 < Matrix.det (Matrix.of fun i j => φ i (c j : ℕ →₀ ℝ)) := by
  rintro ⟨c', hc', hpos'⟩
  obtain ⟨c, hc, hpos⟩ := h
  exact Submodule.not_det_forms_pos_of_orientation_eq_neg φ (c := c) (c' := c')
    (hc'.trans (congrArg Neg.neg hc.symm)) hpos hpos'

/-- **The forgetful map is a covering map**: the quotient of `G̃_n(ℝ^∞)` by the reversal of the
orientation, each oriented plane having a neighbourhood disjoint from its image under the
reversal; for `n = 0` it is a map between two points. -/
theorem isCoveringMap (n : ℕ) : IsCoveringMap (orientedGrassmannianCover n).hom := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · have h1 : Subsingleton (infiniteOrientedGrassmannian 0) :=
      ⟨universalOrientedBundle.Sanity.eq_of_zero⟩
    have h2 := infiniteGrassmannian.Sanity.subsingleton_zero
    exact IsCoveringMap.of_discreteTopology (E := infiniteOrientedGrassmannian 0)
      (X := infiniteGrassmannian 0) _
  have hn : n ≠ 0 := hpos.ne'
  let _ : MulAction ℤˣ (infiniteOrientedGrassmannian n) := signAction hn
  have hneg : ∀ X : infiniteOrientedGrassmannian n, (-1 : ℤˣ) • X = opposite hn X := fun X =>
    if_neg (by decide)
  refine (show IsQuotientCoveringMap (orientedGrassmannianCover n).hom ℤˣ from
    ⟨isQuotientMap n, ⟨fun u => ?_⟩, ?_, ?_⟩).isCoveringMap
  · rcases Int.units_eq_one_or u with rfl | rfl
    · have h : (fun X : infiniteOrientedGrassmannian n => (1 : ℤˣ) • X) = id :=
        funext fun X => one_smul _ X
      rw [h]
      exact continuous_id
    · have h : (fun X : infiniteOrientedGrassmannian n => (-1 : ℤˣ) • X) = opposite hn :=
        funext hneg
      rw [h]
      exact continuous_opposite hn
  · intro X Y
    rw [apply_eq_iff hn Y X, MulAction.mem_orbit_iff]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨1, one_smul _ _⟩
      · exact ⟨-1, hneg Y⟩
    · rintro ⟨u, rfl⟩
      rcases Int.units_eq_one_or u with rfl | rfl
      · exact Or.inl (one_smul _ _)
      · exact Or.inr (hneg Y)
  · intro X
    obtain ⟨b, hb⟩ := X.2.2
    obtain ⟨φ, hφ⟩ := Submodule.exists_forms_det_basis_eq_one b
    refine ⟨_, (isOpen_setOf_det_pos n φ).mem_nhds ⟨b, hb, hφ ▸ one_pos⟩, fun u hu => ?_⟩
    rcases Int.units_eq_one_or u with rfl | rfl
    · rfl
    · obtain ⟨_, ⟨Y, hY, rfl⟩, hY'⟩ := hu
      have e : (fun X : infiniteOrientedGrassmannian n => (-1 : ℤˣ) • X) Y = opposite hn Y :=
        hneg Y
      rw [e] at hY'
      exact absurd hY' (not_det_pos_opposite hn φ Y hY)

/-- The map is open. -/
theorem isOpenMap (n : ℕ) : IsOpenMap (orientedGrassmannianCover n).hom :=
  (isCoveringMap n).isOpenMap

/-- The map is a local homeomorphism. -/
theorem isLocalHomeomorph (n : ℕ) : IsLocalHomeomorph (orientedGrassmannianCover n).hom :=
  (isCoveringMap n).isLocalHomeomorph

/-- **The case `n = 0`.** Both spaces are points: the map is a bijection, not a double cover. -/
theorem bijective_zero : Function.Bijective (orientedGrassmannianCover 0).hom :=
  ⟨fun X Y _ => universalOrientedBundle.Sanity.eq_of_zero X Y, surjective 0⟩

/-! ### The cover is not trivial -/

/-- **The two sheets are joined.** The loop of the lines through `(cos t, sin t, 0, …)`,
`0 ≤ t ≤ π`, lifts to a path of oriented lines that ends at the other orientation of the line
at which it starts. -/
theorem exists_path_opposite : ∃ c : ℝ → infiniteOrientedGrassmannian 1, Continuous c ∧
    (orientedGrassmannianCover 1).hom (c Real.pi) = (orientedGrassmannianCover 1).hom (c 0) ∧
      c Real.pi ≠ c 0 :=
  ⟨universalOrientedBundle.Sanity.orientedLine,
    universalOrientedBundle.Sanity.continuous_orientedLine,
    (congrArg (orientedGrassmannianCover 1).hom
      universalOrientedBundle.Sanity.orientedLine_pi).trans rfl,
    universalOrientedBundle.Sanity.orientedLine_pi ▸
      universalOrientedBundle.Sanity.neg_ne one_ne_zero _⟩

/-- **Something that fails.** The cover of the lines is not the trivial double cover: no
homeomorphism of `G̃_1(ℝ^∞)` with two copies of `G_1(ℝ^∞)` commutes with the projections. -/
theorem not_exists_homeomorph_prod_bool :
    ¬ ∃ h : infiniteOrientedGrassmannian 1 ≃ₜ infiniteGrassmannian 1 × Bool,
      ∀ X, (h X).1 = (orientedGrassmannianCover 1).hom X := by
  rintro ⟨h, hh⟩
  obtain ⟨c, hc, h1, h2⟩ := exists_path_opposite
  have h3 : Continuous fun t => (h (c t)).2 := continuous_snd.comp (h.continuous.comp hc)
  have h4 : (h (c Real.pi)).2 = (h (c 0)).2 :=
    (PreconnectedSpace.constant inferInstance h3 : _)
  exact h2 (h.injective (Prod.ext ((hh _).trans (h1.trans (hh _).symm)) h4))

/-! ### Link -/

/-- **The link with the frames modulo positive determinant.** Under the bijection of the
classes of frames of `n` linearly independent vectors of `ℝ^∞` with the oriented planes, the
map is the projection `OrientedGrassmannian.proj` to the span of a frame. -/
theorem exists_bijective_proj (n : ℕ) :
    ∃ Φ : OrientedGrassmannian (ℕ →₀ ℝ) n → infiniteOrientedGrassmannian n,
      Function.Bijective Φ ∧
        ∀ x, ((orientedGrassmannianCover n).hom (Φ x)).1 = (OrientedGrassmannian.proj x).1 := by
  obtain ⟨Φ, hΦ, h, -⟩ := universalOrientedBundle.Sanity.exists_bijective_orientedGrassmannian n
  exact ⟨Φ, hΦ, h⟩

end TopCat.orientedGrassmannianCover.Sanity
