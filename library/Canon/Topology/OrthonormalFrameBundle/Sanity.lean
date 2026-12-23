import Canon.Topology.OrthonormalFrameBundle
import Canon.Topology.Models.MobiusBundle
import Canon.Lemmas.Topology.OrthonormalFrameBases
import Canon.Lemmas.Topology.OrthonormalFrameTrivial

/-!
# Tests for the bundle of orthonormal frames

Values: the frame bundle of the trivial bundle with fibre `ℝⁿ` over `B` is `B × O(n)`, the rows of
the matrix being the vectors of the frame and the group multiplying on the left; over a point the
line has exactly two frames; the frame bundle of a bundle of rank `0` projects homeomorphically
onto the base; the frame bundle of the Möbius bundle over the circle has no continuous section,
while that of the trivial line bundle has one, and it is the connected double cover of the circle
by squaring, with `-1` exchanging antipodal points; the standard frame of the flat plane at
`(1, 2)` corresponds to that point with the identity matrix; the quarter turn of the plane sends a
frame `(b₀, b₁)` to `(-b₁, b₀)`, and `-1` negates every vector of a frame; for a homomorphism
`χ : G → O(n)` and a principal `G`-bundle `P` that maps equivariantly to the frames, as `EG` over
`BG` does for the bundle `(ℝⁿ × EG) / G`, the frame bundle is `(P × O(n)) / G`. Properties: a
point of the total space is a point of the base with a linear isometry from `ℝⁿ` onto the fibre;
the vectors of a frame are orthonormal and span the fibre; every unit vector is the first vector
of a frame, two frames have the same first vector exactly when a matrix fixing the first
coordinate moves one to the other, and the first vector is an open quotient map onto the unit
sphere bundle; the group moves frames within fibres, by the rows of the matrix, freely and
transitively on each fibre, and a choice of an orthonormal basis in every fibre identifies the set
of frames with `B × O(n)`; a map into the total space is continuous exactly when its base point
and its frame vectors are; the bundle is locally the product of the base with `O(n)`, with the
group multiplying on the left, and its projection is an open quotient map.
Non-examples: `-1` fixes no frame of a bundle of positive rank, and the quarter turn does not
act on a frame of the plane as its inverse does.
-/

namespace Bundle.FrameBundleSanity

open Bundle

section Fibre

variable {B : Type*} [TopologicalSpace B] {n : ℕ} {E : B → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]

/-- The projection of the frame bundle sends a frame to its base point. -/
theorem proj_apply (p : (orthonormalFrameBundle n E).TotalSpace) :
    (orthonormalFrameBundle n E).proj p = p.proj := rfl

/-- The vectors of a frame are orthonormal. -/
theorem inner_frame (p : (orthonormalFrameBundle n E).TotalSpace) (i j : Fin n) :
    inner ℝ (p.basis i) (p.basis j) = if i = j then 1 else 0 :=
  orthonormal_iff_ite.mp p.basis.orthonormal i j

/-- The vectors of a frame are unit vectors. -/
theorem norm_frame (p : (orthonormalFrameBundle n E).TotalSpace) (i : Fin n) :
    ‖p.basis i‖ = 1 :=
  p.basis.orthonormal.1 i

/-- Every vector of the fibre is recovered from its inner products with the frame. -/
theorem sum_inner_smul_frame (p : (orthonormalFrameBundle n E).TotalSpace) (v : E p.proj) :
    ∑ i, inner ℝ (p.basis i) v • p.basis i = v :=
  p.basis.sum_repr' v

/-- A point of the frame bundle is the same as a point `x` of the base together with a linear
isometry from `ℝⁿ` onto the fibre over `x`. -/
noncomputable def equivSigmaIsometry :
    (orthonormalFrameBundle n E).TotalSpace ≃
      Σ x : B, (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] E x) where
  toFun p := ⟨p.proj, p.basis.repr.symm⟩
  invFun q := ⟨q.1, OrthonormalBasis.ofRepr q.2.symm⟩
  left_inv p := by
    obtain ⟨x, b⟩ := p
    rfl
  right_inv q := by
    obtain ⟨x, f⟩ := q
    rfl

/-- The isometry of a frame lies over the image of the frame under the projection. -/
theorem equivSigmaIsometry_fst (p : (orthonormalFrameBundle n E).TotalSpace) :
    (equivSigmaIsometry p).1 = (orthonormalFrameBundle n E).proj p := rfl

/-- The isometry of a frame sends the standard basis of `ℝⁿ` to the vectors of the frame. -/
theorem equivSigmaIsometry_snd_single (p : (orthonormalFrameBundle n E).TotalSpace)
    (i : Fin n) : (equivSigmaIsometry p).2 (EuclideanSpace.single i 1) = p.basis i :=
  p.basis.repr_symm_single i

end Fibre

section FirstVector

variable {B : Type*} [TopologicalSpace B] {n : ℕ} {E : B → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin (n + 1))) E]
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin (n + 1))) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1))) E]

/-- Every unit vector of a bundle of rank `n + 1` is the first vector of a frame: the first
vector maps the frame bundle onto the unit sphere bundle. -/
theorem exists_frame_zero_eq (x : B) (v : E x) (hv : ‖v‖ = 1) :
    ∃ p : (orthonormalFrameBundle (n + 1) E).TotalSpace,
      (⟨p.proj, p.basis 0⟩ : Σ y, E y) = ⟨x, v⟩ := by
  obtain ⟨q, hq⟩ := (orthonormalFrameBundle (n + 1) E).isPrincipalBundle.surjective x
  obtain ⟨y, b₀⟩ := q
  obtain rfl : y = x := hq
  have hcard : Module.finrank ℝ (E y) = Fintype.card (Fin (n + 1)) :=
    Module.finrank_eq_card_basis b₀.toBasis
  have hfin : FiniteDimensional ℝ (E y) := Module.Finite.of_basis b₀.toBasis
  have hon : Orthonormal ℝ (({0} : Set (Fin (n + 1))).domRestrict (fun _ => v)) := by
    refine ⟨fun _ => hv, fun i j hij => ?_⟩
    exact absurd (Subtype.ext (i.2.trans j.2.symm)) hij
  obtain ⟨b, hb⟩ := hon.exists_orthonormalBasis_extension_of_card_eq hcard
  refine ⟨OrthonormalFrameB.mk y b, ?_⟩
  change (⟨y, b 0⟩ : Σ y, E y) = ⟨y, v⟩
  rw [hb 0 rfl]

/-- Two frames have the same first vector exactly when one is moved to the other by an
orthogonal matrix whose first row is the first standard basis vector: the unit sphere bundle
is the quotient of the frame bundle by the orthogonal group of one dimension less. -/
theorem basis_zero_eq_iff (p q : (orthonormalFrameBundle (n + 1) E).TotalSpace) :
    (⟨p.proj, p.basis 0⟩ : Σ y, E y) = ⟨q.proj, q.basis 0⟩ ↔
      ∃ g : Matrix.orthogonalGroup (Fin (n + 1)) ℝ,
        (∀ i, (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) 0 i = if i = 0 then 1 else 0) ∧
          g • p = q := by
  have hrow : ∀ (g : Matrix.orthogonalGroup (Fin (n + 1)) ℝ) (x : B)
      (b : OrthonormalBasis (Fin (n + 1)) ℝ (E x)),
      rotateBasis g b 0 = b 0 ↔
        ∀ i, (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) 0 i = if i = 0 then 1 else 0 := by
    intro g x b
    rw [rotateBasis_apply]
    have hb : b 0 = ∑ i, (if i = 0 then (1 : ℝ) else 0) • b i := by
      simp [ite_smul]
    constructor
    · intro h i
      rw [hb] at h
      exact congrFun (eq_of_sum_smul_eq b h) i
    · intro h
      rw [hb]
      exact Finset.sum_congr rfl (fun i _ => by rw [h i])
  obtain ⟨x, b⟩ := p
  obtain ⟨y, c⟩ := q
  constructor
  · intro h
    obtain rfl : x = y := congrArg Sigma.fst h
    have hv : b 0 = c 0 := eq_of_heq (Sigma.mk.inj h).2
    obtain ⟨g, hg⟩ := ((orthonormalFrameBundle (n + 1) E).isPrincipalBundle.apply_eq_iff
      (p := (⟨x, b⟩ : OrthonormalFrameB (n + 1) E)) (q := ⟨x, c⟩)).mp rfl
    refine ⟨g, (hrow g x b).mp ?_, hg⟩
    have hc : rotateBasis g b = c := eq_of_heq (TotalSpace.mk.inj hg).2
    rw [hc, hv]
  · rintro ⟨g, hrow0, hg⟩
    have hx : x = y := congrArg TotalSpace.proj hg
    subst hx
    have hc : rotateBasis g b = c := eq_of_heq (TotalSpace.mk.inj hg).2
    change (⟨x, b 0⟩ : Σ y, E y) = ⟨x, c 0⟩
    rw [← hc, (hrow g x b).mpr hrow0]

/-- The first vector is an open quotient map from the frame bundle of a bundle of rank `n + 1`
onto its unit sphere bundle: with `basis_zero_eq_iff`, the unit sphere bundle is the quotient
space of the frame bundle by the orthogonal matrices fixing the first coordinate. -/
theorem isOpenQuotientMap_basis_zero :
    IsOpenQuotientMap (fun p : (orthonormalFrameBundle (n + 1) E).TotalSpace =>
      (⟨⟨p.proj, p.basis 0⟩, p.basis.orthonormal.1 0⟩ :
        {v : TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E // ‖v.2‖ = 1})) := by
  refine ⟨fun v => ?_, Continuous.subtype_mk (OrthonormalFrameB.continuous_basis_apply 0) _, ?_⟩
  · obtain ⟨⟨x, u⟩, hu⟩ := v
    obtain ⟨⟨y, b⟩, hp⟩ := exists_frame_zero_eq (n := n) (E := E) x u hu
    obtain rfl : y = x := congrArg Sigma.fst hp
    exact ⟨⟨y, b⟩, Subtype.ext (congrArg (TotalSpace.mk y) (eq_of_heq (Sigma.mk.inj hp).2))⟩
  · refine IsOpenMap.of_nhds_le fun p₀ => ?_
    obtain ⟨O, hO, hmem, σ, hσ, hσ₀, hσ₁⟩ :=
      OrthonormalFrameB.exists_continuousOn_frame_basis_zero (n := n) (E := E) p₀
    set first : (orthonormalFrameBundle (n + 1) E).TotalSpace →
        {v : TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E // ‖v.2‖ = 1} :=
      fun p => ⟨⟨p.proj, p.basis 0⟩, p.basis.orthonormal.1 0⟩ with hfirst
    have hev : (fun s => first (σ s.1)) =ᶠ[nhds (first p₀)] id := by
      filter_upwards [(hO.preimage continuous_subtype_val).mem_nhds hmem] with s hs
      exact Subtype.ext (hσ₁ s.1 hs s.2)
    have hcont : Filter.Tendsto (fun s : {v : TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E //
        ‖v.2‖ = 1} => σ s.1) (nhds (first p₀)) (nhds p₀) := by
      have h1 : ContinuousAt σ (first p₀).1 := hσ.continuousAt (hO.mem_nhds hmem)
      have h2 : Filter.Tendsto (fun s : {v : TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E //
          ‖v.2‖ = 1} => σ s.1) (nhds (first p₀)) (nhds (σ (first p₀).1)) :=
        ContinuousAt.comp (g := σ) (f := Subtype.val) h1 continuous_subtype_val.continuousAt
      have h3 : σ (first p₀).1 = p₀ := hσ₀
      rwa [h3] at h2
    intro t ht
    filter_upwards [hcont ht, hev] with s hs hs'
    have h4 : first (σ s.1) = s := hs'
    rw [← h4]
    exact hs

/-- The matrix `-1` fixes no frame of a bundle of positive rank. -/
theorem neg_one_smul_ne (p : (orthonormalFrameBundle (n + 1) E).TotalSpace) :
    (-1 : Matrix.orthogonalGroup (Fin (n + 1)) ℝ) • p ≠ p := by
  intro h
  have h1 : (-1 : Matrix.orthogonalGroup (Fin (n + 1)) ℝ) = 1 :=
    (orthonormalFrameBundle (n + 1) E).isPrincipalBundle.eq_one_of_smul_eq h
  have h2 := congrArg (fun g : Matrix.orthogonalGroup (Fin (n + 1)) ℝ =>
    (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) 0 0) h1
  change (-(1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) 0 0 =
    (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) 0 0 at h2
  simp at h2
  linarith

end FirstVector

section Action

variable {B : Type*} [TopologicalSpace B] {n : ℕ} {E : B → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]

/-- The group moves frames within the fibres of the projection. -/
theorem smul_proj (g : Matrix.orthogonalGroup (Fin n) ℝ)
    (p : (orthonormalFrameBundle n E).TotalSpace) : (g • p).proj = p.proj := rfl

/-- The vectors of the frame moved by a matrix are the combinations of the old ones with the
rows of the matrix as coefficients. -/
theorem smul_basis_apply (g : Matrix.orthogonalGroup (Fin n) ℝ)
    (p : (orthonormalFrameBundle n E).TotalSpace) (j : Fin n) :
    (g • p).basis j = ∑ i, (g : Matrix (Fin n) (Fin n) ℝ) j i • p.basis i :=
  rotateBasis_apply g p.basis j

/-- The isometry from `ℝⁿ` onto the fibre given by the moved frame is the old one composed
with the inverse matrix: the combination of the moved frame with coefficients `c` is the
combination of the old frame with coefficients `g⁻¹ c`. -/
theorem sum_smul_smul_basis (g : Matrix.orthogonalGroup (Fin n) ℝ)
    (p : (orthonormalFrameBundle n E).TotalSpace) (c : Fin n → ℝ) :
    ∑ j, c j • (g • p).basis j =
      ∑ i, (∑ j, ((g⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ) :
        Matrix (Fin n) (Fin n) ℝ) i j * c j) • p.basis i := by
  have hinv : ∀ i j, ((g⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ) :
      Matrix (Fin n) (Fin n) ℝ) i j = (g : Matrix (Fin n) (Fin n) ℝ) j i := fun i j => rfl
  simp only [hinv]
  exact sum_smul_rotateBasis g p.basis c

/-- The matrix `-1` negates every vector of a frame. -/
theorem neg_one_smul_basis_apply (p : (orthonormalFrameBundle n E).TotalSpace) (j : Fin n) :
    ((-1 : Matrix.orthogonalGroup (Fin n) ℝ) • p).basis j = -p.basis j := by
  rw [smul_basis_apply]
  have h : ∀ i, ((-1 : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) j i =
      if j = i then -1 else 0 := by
    intro i
    change (-(1 : Matrix (Fin n) (Fin n) ℝ)) j i = _
    rw [Matrix.neg_apply, Matrix.one_apply]
    split_ifs <;> simp
  simp only [h, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact neg_one_smul ℝ _

/-- Two frames lie over the same point exactly when a matrix moves one to the other: the
fibres of the projection are the orbits of the orthogonal group. -/
theorem proj_eq_iff (p q : (orthonormalFrameBundle n E).TotalSpace) :
    (orthonormalFrameBundle n E).proj p = (orthonormalFrameBundle n E).proj q ↔
      ∃ g : Matrix.orthogonalGroup (Fin n) ℝ, g • p = q :=
  (orthonormalFrameBundle n E).isPrincipalBundle.apply_eq_iff

/-- The action is free: a matrix is determined by what it does to one frame. -/
theorem smul_left_injective (p : (orthonormalFrameBundle n E).TotalSpace) :
    Function.Injective (fun g : Matrix.orthogonalGroup (Fin n) ℝ => g • p) :=
  OrthonormalFrameB.smul_left_injective p

/-- A choice `s` of an orthonormal basis in every fibre, continuous or not, identifies the set
of frames with `B × O(n)`, over the base and with the group multiplying on the left: a frame
`(x, b)` corresponds to `(x, g)`, where `b j = ∑ i, g j i • s x i`. So the topology, not the
set of frames with its action, tells the frame bundle from the product. -/
theorem exists_equiv_prod_of_bases (s : ∀ x, OrthonormalBasis (Fin n) ℝ (E x)) :
    ∃ e : (orthonormalFrameBundle n E).TotalSpace ≃ B × Matrix.orthogonalGroup (Fin n) ℝ,
      (∀ p, (e p).1 = (orthonormalFrameBundle n E).proj p ∧
        ∀ j, p.basis j = ∑ i, ((e p).2 : Matrix (Fin n) (Fin n) ℝ) j i • s p.proj i) ∧
      ∀ (g : Matrix.orthogonalGroup (Fin n) ℝ) (p : (orthonormalFrameBundle n E).TotalSpace),
        e (g • p) = ((e p).1, g * (e p).2) := by
  refine ⟨OrthonormalFrameB.equivProdOfBases s, fun p => ⟨rfl, fun j => ?_⟩,
    OrthonormalFrameB.equivProdOfBases_smul s⟩
  exact (DFunLike.congr_fun (rotateBasis_frameMatrix (s p.proj) p.basis) j).symm.trans
    (rotateBasis_apply _ _ j)

end Action

section QuarterTurn

/-- The rotation of the plane by a quarter turn, as an orthogonal matrix. -/
noncomputable def quarterTurn : Matrix.orthogonalGroup (Fin 2) ℝ :=
  ⟨!![0, -1; 1, 0], by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

variable {B : Type*} [TopologicalSpace B] {E : B → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]

/-- The quarter turn sends the frame `(b₀, b₁)` to a frame whose first vector is `-b₁`. -/
theorem quarterTurn_smul_basis_zero (p : (orthonormalFrameBundle 2 E).TotalSpace) :
    (quarterTurn • p).basis 0 = -p.basis 1 := by
  rw [smul_basis_apply, Fin.sum_univ_two]
  change (0 : ℝ) • p.basis 0 + (-1 : ℝ) • p.basis 1 = -p.basis 1
  rw [zero_smul, zero_add, neg_one_smul]

/-- The quarter turn sends the frame `(b₀, b₁)` to a frame whose second vector is `b₀`. -/
theorem quarterTurn_smul_basis_one (p : (orthonormalFrameBundle 2 E).TotalSpace) :
    (quarterTurn • p).basis 1 = p.basis 0 := by
  rw [smul_basis_apply, Fin.sum_univ_two]
  change (1 : ℝ) • p.basis 0 + (0 : ℝ) • p.basis 1 = p.basis 0
  rw [zero_smul, add_zero, one_smul]

/-- The quarter turn does not send a frame `(b₀, b₁)` to a frame with first vector `b₁`, as
its inverse does. -/
theorem quarterTurn_smul_basis_zero_ne (p : (orthonormalFrameBundle 2 E).TotalSpace) :
    (quarterTurn • p).basis 0 ≠ p.basis 1 := by
  rw [quarterTurn_smul_basis_zero]
  intro h
  have h1 : ‖p.basis 1‖ = 1 := p.basis.orthonormal.1 1
  have h2 : p.basis 1 = 0 := by
    have h3 : (2 : ℝ) • p.basis 1 = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← h]
      exact neg_add_cancel _
    exact (smul_eq_zero.mp h3).resolve_left two_ne_zero
  rw [h2, norm_zero] at h1
  exact zero_ne_one h1

end QuarterTurn

section Topology

variable {B : Type*} [TopologicalSpace B] {n : ℕ} {E : B → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]

/-- A map into the total space of the frame bundle is continuous exactly when its base point
and each of its frame vectors are continuous. -/
theorem continuous_iff {Y : Type*} [TopologicalSpace Y]
    (f : Y → (orthonormalFrameBundle n E).TotalSpace) :
    Continuous f ↔ Continuous (fun y => (f y).proj) ∧
      ∀ i, Continuous (fun y =>
        (⟨(f y).proj, (f y).basis i⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E)) := by
  have key : Continuous f ↔ Continuous (fun y => ((f y).proj, fun i =>
      (⟨(f y).proj, (f y).basis i⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E))) :=
    (OrthonormalFrameB.isInducing_toProd (n := n) (E := E)).continuous_iff
  rw [key]
  constructor
  · intro h
    exact ⟨continuous_fst.comp h, fun i => (continuous_apply i).comp (continuous_snd.comp h)⟩
  · rintro ⟨h₁, h₂⟩
    exact h₁.prodMk (continuous_pi h₂)

/-- The frame bundle is locally the product of the base with the orthogonal group: every
point of the base lies in the domain of a local trivialisation of the projection with fibre
`O(n)` that carries the action on frames to left multiplication on the second factor. -/
theorem exists_trivialization (x₀ : B) :
    ∃ e : Trivialization (Matrix.orthogonalGroup (Fin n) ℝ) (orthonormalFrameBundle n E).proj,
      x₀ ∈ e.baseSet ∧ ∀ p ∈ e.source, ∀ g : Matrix.orthogonalGroup (Fin n) ℝ,
        g • p ∈ e.source ∧ e (g • p) = ((e p).1, g * (e p).2) :=
  (orthonormalFrameBundle n E).isPrincipalBundle.exists_leftChart x₀

/-- The projection of the frame bundle is an open quotient map; in particular every fibre has
an orthonormal frame. -/
theorem isOpenQuotientMap_proj : IsOpenQuotientMap (orthonormalFrameBundle n E).proj :=
  (orthonormalFrameBundle n E).isPrincipalBundle.isOpenQuotientMap

/-- The action of the orthogonal group on the total space of the frame bundle is jointly
continuous. -/
theorem continuous_smul_totalSpace :
    Continuous (fun q : Matrix.orthogonalGroup (Fin n) ℝ ×
      (orthonormalFrameBundle n E).TotalSpace => q.1 • q.2) :=
  continuous_smul

end Topology

section RankZero

variable {B : Type*} [TopologicalSpace B] {E : B → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 0)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 0)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 0)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 0)) E]

/-- For a bundle of rank `0` the projection of the frame bundle is a homeomorphism onto the
base: every fibre has exactly one frame, the empty one, and the frames carry the topology of
the base. -/
theorem isHomeomorph_proj_zero : IsHomeomorph (orthonormalFrameBundle 0 E).proj := by
  have h := isOpenQuotientMap_proj (n := 0) (E := E)
  refine ⟨h.continuous, h.isOpenMap, fun p q hpq => ?_, h.surjective⟩
  obtain ⟨g, rfl⟩ := (proj_eq_iff p q).mp hpq
  have hg : g = 1 := Subtype.ext (Subsingleton.elim _ _)
  rw [hg, one_smul]

end RankZero

section Trivial

variable {B : Type*} [TopologicalSpace B] {n : ℕ}

/-- For the trivial bundle with fibre `ℝⁿ` the total space of the frame bundle is homeomorphic
to `B × O(n)`, by a homeomorphism over the base. -/
theorem trivialHomeomorph_fst
    (p : (orthonormalFrameBundle n (Bundle.Trivial B (EuclideanSpace ℝ (Fin n)))).TotalSpace) :
    (OrthonormalFrameB.trivialHomeomorph B n p).1 =
      (orthonormalFrameBundle n (Bundle.Trivial B (EuclideanSpace ℝ (Fin n)))).proj p :=
  OrthonormalFrameB.trivialHomeomorph_fst p

/-- For the trivial bundle with fibre `ℝⁿ` the map to `B × O(n)` is a homeomorphism from the
total space of the frame bundle. -/
theorem isHomeomorph_trivialHomeomorph :
    IsHomeomorph (fun p : (orthonormalFrameBundle n
        (Bundle.Trivial B (EuclideanSpace ℝ (Fin n)))).TotalSpace =>
      OrthonormalFrameB.trivialHomeomorph B n p) :=
  (OrthonormalFrameB.trivialHomeomorph B n).isHomeomorph

/-- For the trivial bundle with fibre `ℝⁿ` the rows of the orthogonal matrix of a frame are
the vectors of the frame. -/
theorem trivialHomeomorph_snd_apply
    (p : (orthonormalFrameBundle n (Bundle.Trivial B (EuclideanSpace ℝ (Fin n)))).TotalSpace)
    (j i : Fin n) :
    ((OrthonormalFrameB.trivialHomeomorph B n p).2 : Matrix (Fin n) (Fin n) ℝ) j i =
      (p.basis j : EuclideanSpace ℝ (Fin n)) i :=
  OrthonormalFrameB.trivialHomeomorph_snd_apply p j i

/-- For the trivial bundle with fibre `ℝⁿ` the orthogonal group acts on `B × O(n)` by left
multiplication on the second factor. -/
theorem trivialHomeomorph_smul (g : Matrix.orthogonalGroup (Fin n) ℝ)
    (p : (orthonormalFrameBundle n (Bundle.Trivial B (EuclideanSpace ℝ (Fin n)))).TotalSpace) :
    OrthonormalFrameB.trivialHomeomorph B n (g • p) =
      ((orthonormalFrameBundle n (Bundle.Trivial B (EuclideanSpace ℝ (Fin n)))).proj p,
        g * (OrthonormalFrameB.trivialHomeomorph B n p).2) :=
  OrthonormalFrameB.trivialHomeomorph_smul g p

end Trivial

section Line

/-- Over a point the line has exactly two frames. -/
theorem card_totalSpace_line :
    Nat.card (orthonormalFrameBundle 1
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1)))).TotalSpace = 2 := by
  refine (Nat.card_congr ((OrthonormalFrameB.trivialHomeomorph PUnit 1).toEquiv.trans
    (Equiv.punitProd _))).trans ?_
  rw [Nat.card_eq_two_iff]
  refine ⟨1, -1, fun h => ?_, Set.eq_univ_of_forall fun g => ?_⟩
  · have h2 := congrArg (fun g : Matrix.orthogonalGroup (Fin 1) ℝ =>
      (g : Matrix (Fin 1) (Fin 1) ℝ) 0 0) h
    change (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = (-(1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 at h2
    simp at h2
    linarith
  · have hmem := g.2
    rw [Matrix.mem_orthogonalGroup_iff] at hmem
    have h00 := congrFun (congrFun hmem 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one, Matrix.one_apply_eq]
      at h00
    rcases mul_self_eq_one_iff.mp h00 with h | h
    · refine Or.inl (Subtype.ext (Matrix.ext fun i j => ?_))
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0, h]
      rfl
    · refine Or.inr (Subtype.ext (Matrix.ext fun i j => ?_))
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0, h]
      change (-1 : ℝ) = (-(1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0
      simp

end Line

section Mobius

/-- The frame bundle of the trivial line bundle over the circle has a continuous section. -/
theorem exists_continuous_section_trivial :
    ∃ s : Circle → (orthonormalFrameBundle 1
        (Bundle.Trivial Circle (EuclideanSpace ℝ (Fin 1)))).TotalSpace,
      Continuous s ∧ ∀ z, (orthonormalFrameBundle 1
        (Bundle.Trivial Circle (EuclideanSpace ℝ (Fin 1)))).proj (s z) = z :=
  ⟨fun z => (OrthonormalFrameB.trivialHomeomorph Circle 1).symm (z, 1),
    (OrthonormalFrameB.trivialHomeomorph Circle 1).symm.continuous.comp
      (continuous_id.prodMk continuous_const), fun _ => rfl⟩

/-- The frame bundle of the Möbius bundle over the circle has no continuous section: the
vectors of the frames of a section would be unit vectors of the Möbius bundle that depend
continuously on the point. So this frame bundle is not the product of the circle with
`O(1)`. -/
theorem not_exists_continuous_section_mobius :
    ¬ ∃ s : Circle → (orthonormalFrameBundle 1 MobiusLine).TotalSpace,
      Continuous s ∧ ∀ z, (orthonormalFrameBundle 1 MobiusLine).proj (s z) = z := by
  rintro ⟨s, hs, hsz⟩
  exact Mobius.not_exists_continuous_unit_section
    ⟨fun z => ⟨(s z).proj, (s z).basis 0⟩, ((continuous_iff s).mp hs).2 0,
      fun z => ⟨hsz z, (s z).basis.orthonormal.1 0⟩⟩

end Mobius

section Plane

/-- The frame bundle of the flat plane: the standard frame `(e₀, e₁)` at the point `(1, 2)`
corresponds to the pair of that point and the identity matrix. -/
theorem trivialHomeomorph_standardFrame :
    OrthonormalFrameB.trivialHomeomorph (EuclideanSpace ℝ (Fin 2)) 2
      (⟨!₂[1, 2], EuclideanSpace.basisFun (Fin 2) ℝ⟩ :
        (orthonormalFrameBundle 2 (Bundle.Trivial (EuclideanSpace ℝ (Fin 2))
          (EuclideanSpace ℝ (Fin 2)))).TotalSpace) = (!₂[1, 2], 1) :=
  ((OrthonormalFrameB.trivialHomeomorph (EuclideanSpace ℝ (Fin 2)) 2).symm_apply_eq.mp
    (congrArg (fun b => (⟨!₂[1, 2], b⟩ : OrthonormalFrameB 2 (Bundle.Trivial
      (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))))) (rotateBasis_one _))).symm

/-- The quarter turn moves the standard frame at `(1, 2)` to the frame `(-e₁, e₀)` at the same
point. -/
theorem quarterTurn_smul_standardFrame :
    let p : (orthonormalFrameBundle 2 (Bundle.Trivial (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2)))).TotalSpace :=
        ⟨!₂[1, 2], EuclideanSpace.basisFun (Fin 2) ℝ⟩
    (quarterTurn • p).proj = !₂[1, 2] ∧
      ((quarterTurn • p).basis 0 : EuclideanSpace ℝ (Fin 2)) = -EuclideanSpace.single 1 1 ∧
      ((quarterTurn • p).basis 1 : EuclideanSpace ℝ (Fin 2)) = EuclideanSpace.single 0 1 :=
  ⟨rfl, (quarterTurn_smul_basis_zero _).trans
      (congrArg Neg.neg (EuclideanSpace.basisFun_apply (Fin 2) ℝ 1)),
    (quarterTurn_smul_basis_one _).trans (EuclideanSpace.basisFun_apply (Fin 2) ℝ 0)⟩

end Plane

section MobiusCover

open Classical in
/-- A choice of sign over the point `w ^ 2` of the circle: the sign of `im w`, and `re w` where
`im w = 0`. -/
noncomputable def rootSign (w : Circle) : ℝ :=
  if 0 < (w : ℂ).im then 1 else if (w : ℂ).im < 0 then -1 else (w : ℂ).re

/-- The chosen sign has square `1`. -/
theorem rootSign_mul_self (w : Circle) : rootSign w * rootSign w = 1 := by
  unfold rootSign
  split_ifs with h1 h2
  · norm_num
  · norm_num
  · have h := Circle.normSq_coe w
    rw [Complex.normSq_apply, le_antisymm (not_lt.1 h1) (not_lt.1 h2)] at h
    linarith

/-- Antipodal points get opposite signs. -/
theorem rootSign_neg (w : Circle) : rootSign (-w) = -rootSign w := by
  unfold rootSign
  rw [Circle.coe_neg, Complex.neg_im, Complex.neg_re]
  simp only [neg_pos, neg_lt_zero]
  split_ifs <;> linarith

/-- The sign at `w`, as an orthogonal matrix of size one. -/
noncomputable def rootMatrix (w : Circle) : Matrix.orthogonalGroup (Fin 1) ℝ :=
  ⟨Matrix.diagonal fun _ => rootSign w, by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.diagonal_transpose,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun _ => rootSign_mul_self w)⟩

/-- The frame of the Möbius bundle over `z` that the matrix `g` makes of the standard basis of
`ℝ¹`, read in the preferred chart at `z`. -/
noncomputable def chartFrame (z : Circle) (g : Matrix.orthogonalGroup (Fin 1) ℝ) :
    (orthonormalFrameBundle 1 MobiusLine).TotalSpace :=
  OrthonormalFrameB.mk z (show OrthonormalBasis (Fin 1) ℝ (MobiusLine z) from
    rotateBasis g (EuclideanSpace.basisFun (Fin 1) ℝ))

/-- The frame of the Möbius bundle at `w ^ 2` given by the sign at `w`. -/
noncomputable def rootFrame (w : Circle) : (orthonormalFrameBundle 1 MobiusLine).TotalSpace :=
  chartFrame (w * w) (rootMatrix w)

/-- The map to the frames lies over the squaring map of the circle. -/
theorem proj_rootFrame (w : Circle) :
    (orthonormalFrameBundle 1 MobiusLine).proj (rootFrame w) = w * w := rfl

/-- Antipodal points give the two frames of the same fibre, exchanged by `-1`. -/
theorem neg_one_smul_rootFrame (w : Circle) :
    (-1 : Matrix.orthogonalGroup (Fin 1) ℝ) • rootFrame w = rootFrame (-w) := by
  have h1 : (-w) * (-w) = w * w := neg_mul_neg w w
  have h2 : (-1 : Matrix.orthogonalGroup (Fin 1) ℝ) * rootMatrix w = rootMatrix (-w) := by
    refine Subtype.ext ?_
    change -(1 : Matrix (Fin 1) (Fin 1) ℝ) * Matrix.diagonal (fun _ => rootSign w) =
      Matrix.diagonal (fun _ => rootSign (-w))
    rw [neg_mul, one_mul, Matrix.diagonal_neg, rootSign_neg]
  unfold rootFrame
  rw [h1, ← h2]
  exact congrArg (OrthonormalFrameB.mk (n := 1) (E := MobiusLine) (w * w))
    (rotateBasis_mul (-1) (rootMatrix w)
      (show OrthonormalBasis (Fin 1) ℝ (MobiusLine (w * w)) from
        EuclideanSpace.basisFun (Fin 1) ℝ)).symm

/-- The frames given by the points of the circle are all frames of the Möbius bundle. -/
theorem surjective_rootFrame : Function.Surjective rootFrame := by
  intro p
  obtain ⟨w, hw⟩ : ∃ w : Circle, w * w = p.proj :=
    ⟨Circle.exp (Complex.arg p.proj / 2), by
      rw [← Circle.exp_add, add_halves, Circle.exp_arg]⟩
  obtain ⟨g, hg⟩ := (proj_eq_iff (n := 1) (E := MobiusLine) (rootFrame w) p).1 hw
  have hmem := g.2
  rw [Matrix.mem_orthogonalGroup_iff] at hmem
  have h00 := congrFun (congrFun hmem 0) 0
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one, Matrix.one_apply_eq]
    at h00
  rcases mul_self_eq_one_iff.mp h00 with h | h
  · refine ⟨w, ?_⟩
    rw [← hg, show g = 1 from Subtype.ext (Matrix.ext fun i j => by
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0, h]; rfl), one_smul]
  · refine ⟨-w, ?_⟩
    rw [← hg, show g = -1 from Subtype.ext (Matrix.ext fun i j => by
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0, h]
      change (-1 : ℝ) = (-(1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0
      simp), neg_one_smul_rootFrame]

/-- Near each point of the circle the sign, read in a fixed chart of the Möbius bundle around
the square of that point, is constant: it is the sign of `im w` away from `w ^ 2 = 1` and that
of `re w` away from `w ^ 2 = -1`. -/
theorem continuousAt_rootSign_chart (b : Bool) (w : Circle)
    (hw : w * w ∈ Mobius.core.baseSet b) :
    ContinuousAt (fun x : Circle => (if Mobius.core.indexAt (x * x) = b then 1
      else Mobius.sign (x * x)) * rootSign x) w := by
  have hre : Continuous fun x : Circle => (x : ℂ).re :=
    Complex.continuous_re.comp continuous_subtype_val
  have him : Continuous fun x : Circle => (x : ℂ).im :=
    Complex.continuous_im.comp continuous_subtype_val
  have hsq : ∀ x : Circle, (x : ℂ).re * (x : ℂ).re + (x : ℂ).im * (x : ℂ).im = 1 := fun x => by
    rw [← Complex.normSq_apply]
    exact Circle.normSq_coe x
  have hsqre : ∀ x : Circle, ((x * x : Circle) : ℂ).re =
      (x : ℂ).re * (x : ℂ).re - (x : ℂ).im * (x : ℂ).im := fun x => by
    rw [Circle.coe_mul, Complex.mul_re]
  have hsqim : ∀ x : Circle, ((x * x : Circle) : ℂ).im = 2 * ((x : ℂ).re * (x : ℂ).im) :=
    fun x => by rw [Circle.coe_mul, Complex.mul_im]; ring
  -- `x * x` differs from `1` off the real axis
  have hne : ∀ x : Circle, (x : ℂ).im ≠ 0 → x * x ≠ 1 := fun x hx h => by
    have h' := hsqre x
    rw [h, Circle.coe_one, Complex.one_re] at h'
    exact hx (mul_self_eq_zero.1 (by linarith [hsq x]))
  cases b with
  | false =>
    have hw' : w * w ≠ 1 := hw
    have him0 : (w : ℂ).im ≠ 0 := fun h => by
      refine hw' (Circle.ext (Complex.ext ?_ ?_))
      · rw [hsqre, h, Circle.coe_one, Complex.one_re, mul_zero, sub_zero]
        linarith [hsq w, congrArg (fun t => t * t) h]
      · rw [hsqim, h, mul_zero, mul_zero, Circle.coe_one, Complex.one_im]
    rcases lt_or_gt_of_ne him0 with h | h
    · refine (continuousAt_const (y := (-1 : ℝ))).congr ?_
      filter_upwards [(isOpen_lt him continuous_const).mem_nhds h] with x (hx : (x : ℂ).im < 0)
      rw [if_pos (Mobius.indexAt_of_ne (hne x hx.ne)), one_mul, rootSign, if_neg hx.not_gt,
        if_pos hx]
    · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
      filter_upwards [(isOpen_lt continuous_const him).mem_nhds h] with x (hx : 0 < (x : ℂ).im)
      rw [if_pos (Mobius.indexAt_of_ne (hne x hx.ne')), one_mul, rootSign, if_pos hx]
  | true =>
    have hw' : w * w ≠ -1 := hw
    have hre0 : (w : ℂ).re ≠ 0 := fun h => by
      refine hw' (Circle.ext (Complex.ext ?_ ?_))
      · rw [hsqre, h, Circle.coe_neg, Circle.coe_one, Complex.neg_re, Complex.one_re, mul_zero]
        linarith [hsq w, congrArg (fun t => t * t) h]
      · rw [hsqim, h, zero_mul, mul_zero, Circle.coe_neg, Circle.coe_one, Complex.neg_im,
          Complex.one_im, neg_zero]
    -- the value is the sign of the real part
    have hval : ∀ x : Circle, (x : ℂ).re ≠ 0 →
        (if Mobius.core.indexAt (x * x) = true then 1 else Mobius.sign (x * x)) * rootSign x =
          if 0 < (x : ℂ).re then 1 else -1 := fun x hx => by
      by_cases him' : (x : ℂ).im = 0
      · have h1 : x * x = 1 := by
          refine Circle.ext (Complex.ext ?_ ?_)
          · rw [hsqre, him', Circle.coe_one, Complex.one_re, mul_zero, sub_zero]
            linarith [hsq x, congrArg (fun t => t * t) him']
          · rw [hsqim, him', mul_zero, mul_zero, Circle.coe_one, Complex.one_im]
        have hidx : Mobius.core.indexAt (x * x) = true := by
          rw [h1]
          classical
          exact decide_eq_true (Eq.refl (1 : Circle))
        rw [if_pos hidx, one_mul, rootSign, him', if_neg (lt_irrefl _), if_neg (lt_irrefl _)]
        have h2 := hsq x
        rw [him'] at h2
        rcases mul_self_eq_one_iff.mp (by linarith : (x : ℂ).re * (x : ℂ).re = 1) with h | h <;>
          rw [h] <;> norm_num
      · rw [if_neg (by rw [Mobius.indexAt_of_ne (hne x him')]; exact Bool.false_ne_true),
          Mobius.sign, rootSign, hsqim]
        rcases lt_or_gt_of_ne hx with hr | hr <;> rcases lt_or_gt_of_ne him' with hi | hi
        · rw [if_pos (by nlinarith), if_neg hi.not_gt, if_pos hi, if_neg hr.not_gt, one_mul]
        · rw [if_neg (by nlinarith), if_pos hi, if_neg hr.not_gt, mul_one]
        · rw [if_neg (by nlinarith), if_neg hi.not_gt, if_pos hi, if_pos hr]
          norm_num
        · rw [if_pos (by nlinarith), if_pos hi, if_pos hr, one_mul]
    rcases lt_or_gt_of_ne hre0 with h | h
    · refine (continuousAt_const (y := (-1 : ℝ))).congr ?_
      filter_upwards [(isOpen_lt hre continuous_const).mem_nhds h] with x (hx : (x : ℂ).re < 0)
      rw [hval x hx.ne, if_neg hx.not_gt]
    · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
      filter_upwards [(isOpen_lt continuous_const hre).mem_nhds h] with x (hx : 0 < (x : ℂ).re)
      rw [hval x hx.ne', if_pos hx]

/-- The vector of the frame over `w ^ 2`, in the preferred chart there. -/
theorem coord_rootFrame (w : Circle) :
    Mobius.coord ((rootFrame w).basis 0) = rootSign w := by
  change (rotateBasis (rootMatrix w) (EuclideanSpace.basisFun (Fin 1) ℝ) 0 :
    EuclideanSpace ℝ (Fin 1)) 0 = _
  rw [rotateBasis_apply, Fin.sum_univ_one]
  simp [rootMatrix]

/-- The frames depend continuously on the point of the circle. -/
theorem continuous_rootFrame : Continuous rootFrame := by
  refine (continuous_iff rootFrame).2 ⟨continuous_id.mul continuous_id, fun i => ?_⟩
  rw [Subsingleton.elim i 0, _root_.continuous_iff_continuousAt]
  intro w
  refine (FiberBundle.continuousAt_totalSpace (F := EuclideanSpace ℝ (Fin 1)) (E := MobiusLine)
    _).2 ⟨(continuous_id.mul continuous_id).continuousAt, ?_⟩
  have h := (continuousAt_rootSign_chart (Mobius.core.indexAt (w * w)) w
    (Mobius.core.mem_baseSet_at (w * w))).smul
      (continuousAt_const (y := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  ext j
  rw [Subsingleton.elim j 0]
  refine Eq.trans ?_ (Mobius.localTriv_apply_zero (Mobius.core.indexAt (w * w))
    (⟨(rootFrame x).proj, (rootFrame x).basis 0⟩ :
      TotalSpace (EuclideanSpace ℝ (Fin 1)) MobiusLine)).symm
  rw [coord_rootFrame]
  change (((if Mobius.core.indexAt (x * x) = Mobius.core.indexAt (w * w) then 1
      else Mobius.sign (x * x)) * rootSign x) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = _
  rw [PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul, mul_one]
  rfl

/-- The frame bundle of the Möbius bundle is the connected double cover of the circle, the
bundle associated to the squaring map and the sign character: its total space is connected,
while that of a trivial line bundle has the two signs as separate sheets. -/
theorem connectedSpace_mobius :
    ConnectedSpace (orthonormalFrameBundle 1 MobiusLine).TotalSpace :=
  surjective_rootFrame.connectedSpace continuous_rootFrame

end MobiusCover

section StructureGroup

open Topology

variable {B : Type*} [TopologicalSpace B] {n : ℕ} {E : B → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
  {G P : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace P] [MulAction G P] {pr : P → B}
  {χ : G →* Matrix.orthogonalGroup (Fin n) ℝ} {φ : P → (orthonormalFrameBundle n E).TotalSpace}

/-- For a principal `G`-bundle `P` over the base with a map `φ` to the frames that is equivariant
along `χ : G → O(n)`, as `EG` over `BG` has for the bundle `(ℝⁿ × EG) / G`, two pairs `(p, a)` and
`(q, b)` in `P × O(n)` give the same frame `a • φ p = b • φ q` exactly when they lie in one orbit
of `G`, which acts by `g • (p, a) = (g • p, a * (χ g)⁻¹)`. -/
theorem smul_reduction_eq_iff (h : IsPrincipalBundle G pr)
    (hφ : ∀ p, (orthonormalFrameBundle n E).proj (φ p) = pr p)
    (hχ : ∀ (g : G) (p : P), φ (g • p) = χ g • φ p) (p q : P)
    (a b : Matrix.orthogonalGroup (Fin n) ℝ) :
    a • φ p = b • φ q ↔ ∃ g : G, g • p = q ∧ a * (χ g)⁻¹ = b := by
  have hX := (orthonormalFrameBundle n E).isPrincipalBundle
  constructor
  · intro hab
    have hpq : pr p = pr q := by
      rw [← hφ, ← hφ, ← hX.map_smul a (φ p), hab, hX.map_smul]
    obtain ⟨g, rfl⟩ := h.exists_smul_eq hpq
    refine ⟨g, rfl, ?_⟩
    rw [hχ, smul_smul] at hab
    exact (eq_mul_inv_of_mul_eq (smul_left_injective (φ p) hab).symm).symm
  · rintro ⟨g, rfl, rfl⟩
    rw [hχ, smul_smul, inv_mul_cancel_right]

/-- For such a bundle `P` the map `(p, a) ↦ a • φ p` is an open quotient map onto the frame bundle:
with `smul_reduction_eq_iff`, the frame bundle is the quotient space `(P × O(n)) / G`. -/
theorem isOpenQuotientMap_smul_reduction (h : IsPrincipalBundle G pr) (hc : Continuous φ)
    (hφ : ∀ p, (orthonormalFrameBundle n E).proj (φ p) = pr p) :
    IsOpenQuotientMap (fun y : P × Matrix.orthogonalGroup (Fin n) ℝ => y.2 • φ y.1) := by
  have hX := (orthonormalFrameBundle n E).isPrincipalBundle
  refine ⟨fun x => ?_, continuous_snd.smul (hc.comp continuous_fst),
    IsOpenMap.of_nhds_le fun ⟨p₀, a₀⟩ => ?_⟩
  · obtain ⟨p, hp⟩ := h.surjective ((orthonormalFrameBundle n E).proj x)
    obtain ⟨a, ha⟩ := hX.exists_smul_eq ((hφ p).trans hp)
    exact ⟨(p, a), ha⟩
  -- a local section `s` of `pr` with the value `p₀`, and a local trivialisation of the frames
  obtain ⟨d, hd, -⟩ := h (pr p₀)
  obtain ⟨e, he, hsm⟩ := hX.exists_leftChart (pr p₀)
  have hp₀ : p₀ ∈ d.source := d.mem_source.mpr hd
  set s : B → P := fun x => d.toOpenPartialHomeomorph.symm (x, (d p₀).2) with hs
  have hs₀ : s (pr p₀) = p₀ := by
    have h1 : (pr p₀, (d p₀).2) = d p₀ := by rw [← d.coe_fst hp₀]
    rw [hs]
    exact (congrArg _ h1).trans (d.toOpenPartialHomeomorph.left_inv hp₀)
  have hs_pr : ∀ x ∈ d.baseSet, pr (s x) = x := fun x hx => d.proj_symm_apply (d.mem_target.mpr hx)
  have hs_cont : ContinuousAt s (pr p₀) :=
    (d.toOpenPartialHomeomorph.continuousOn_symm.comp (continuous_id.prodMk
      continuous_const).continuousOn fun x hx => d.mem_target.mpr hx).continuousAt
        (d.open_baseSet.mem_nhds hd)
  set f := fun y : P × Matrix.orthogonalGroup (Fin n) ℝ => y.2 • φ y.1 with hf
  have hproj : ∀ y, (orthonormalFrameBundle n E).proj (f y) = pr y.1 := fun y =>
    (hX.map_smul _ _).trans (hφ _)
  have hcp := hX.continuous
  have hφe : φ p₀ ∈ e.source := e.mem_source.mpr (by rwa [hφ])
  have hfe : f (p₀, a₀) ∈ e.source := e.mem_source.mpr (by rwa [hproj])
  set σ : (orthonormalFrameBundle n E).TotalSpace → P × Matrix.orthogonalGroup (Fin n) ℝ := fun x =>
    (s ((orthonormalFrameBundle n E).proj x),
      (e x).2 * ((e (φ (s ((orthonormalFrameBundle n E).proj x)))).2)⁻¹) with hσ
  have hσ₀ : σ (f (p₀, a₀)) = (p₀, a₀) := by
    rw [hσ]
    simp only [hproj, hs₀]
    rw [(hsm _ hφe a₀).2, mul_inv_cancel_right]
  have hσc : ContinuousAt σ (f (p₀, a₀)) := by
    have h1 : ContinuousAt (fun x => s ((orthonormalFrameBundle n E).proj x)) (f (p₀, a₀)) :=
      ContinuousAt.comp (g := s) (by rwa [hproj]) hcp.continuousAt
    have h2 : ContinuousAt (fun x => e (φ (s ((orthonormalFrameBundle n E).proj x))))
        (f (p₀, a₀)) := by
      refine ContinuousAt.comp (g := fun x => e (φ x)) ?_ h1
      rw [hproj, hs₀]
      exact ContinuousAt.comp (e.continuousAt hφe) hc.continuousAt
    exact h1.prodMk ((continuous_snd.continuousAt.comp (e.continuousAt hfe)).mul
      (continuous_snd.continuousAt.comp h2).inv)
  have hev : f ∘ σ =ᶠ[𝓝 (f (p₀, a₀))] id := by
    have h1 := hcp.continuousAt.preimage_mem_nhds
      ((d.open_baseSet.inter e.open_baseSet).mem_nhds (x := (orthonormalFrameBundle n E).proj
        (f (p₀, a₀))) (by rw [hproj]; exact ⟨hd, he⟩))
    filter_upwards [h1] with x hx
    have h2 : φ (s ((orthonormalFrameBundle n E).proj x)) ∈ e.source :=
      e.mem_source.mpr (by rw [hφ, hs_pr _ hx.1]; exact hx.2)
    have h3 : x ∈ e.source := e.mem_source.mpr hx.2
    refine e.injOn (hsm _ h2 _).1 h3 ?_
    refine (hsm _ h2 _).2.trans (Prod.ext ?_ (inv_mul_cancel_right _ _))
    rw [e.coe_fst h2, hφ, hs_pr _ hx.1]
    exact (e.coe_fst h3).symm
  change 𝓝 (f (p₀, a₀)) ≤ _
  calc 𝓝 (f (p₀, a₀)) = Filter.map (f ∘ σ) (𝓝 (f (p₀, a₀))) := by
        rw [Filter.map_congr hev, Filter.map_id]
    _ = Filter.map f (Filter.map σ (𝓝 (f (p₀, a₀)))) := Filter.map_map.symm
    _ ≤ Filter.map f (𝓝 (p₀, a₀)) := Filter.map_mono (by rwa [ContinuousAt, hσ₀] at hσc)

end StructureGroup

end Bundle.FrameBundleSanity
