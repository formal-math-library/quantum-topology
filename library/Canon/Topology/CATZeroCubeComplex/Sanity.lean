/-
Tests for CAT(0) cube complexes and cubical actions.
-/
import Canon.Topology.CATZeroCubeComplex
import Canon.Lemmas.Topology.CubeComplex.Combinatorial
import Canon.Lemmas.Topology.CubeComplex.DihedralLine
import Canon.Lemmas.Topology.CubeComplex.CATZeroExamples
import Canon.Lemmas.Topology.CubeComplex.SpecialInvariance
import Canon.Lemmas.Topology.CubeComplex.StandardCubeHyperplanes
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Topology.SpecialCubeComplex.Sanity
import Canon.Geometry.Metric.CATZero.Sanity
import Mathlib.Analysis.Convex.Contractible
import Mathlib.GroupTheory.Index
import Mathlib.Topology.Algebra.Order.Group

/-!
# Tests for CAT(0) cube complexes and cubical actions

* CAT(0): the cube of every dimension and the line, which with their Euclidean metrics are
  CAT(0) metric spaces too. Not CAT(0): the circle made of one loop,
  which is nonpositively curved and not simply connected; three squares around a corner, which
  are contractible and whose link at the corner is an empty triangle; the empty complex.
* The combinatorial maps of a cube to itself are exactly its isometries; a homeomorphism that
  keeps every cube and is no isometry is not combinatorial, nor is a projection.
* Cubical actions: the integers translating the line, proper, free and cocompact; translation by
  reals is not cubical; reflection of the interval is proper and cocompact, not free, and has no
  quotient complex; a trivial action is cubical.
* A free cubical action has exactly one quotient complex up to reindexing and isometries of the
  cubes, and its cubes are the orbits of cubes: the circle of one edge for the line.
* The infinite dihedral group, word-hyperbolic, acts on the line properly and cocompactly, not
  freely; its translations are a subgroup of index two, free, with special quotient.
* A cubical action is proper exactly when point stabilisers are finite, and cocompact exactly
  when there are finitely many orbits of cubes.
-/

noncomputable section

universe u v

namespace CubeComplex.CATZeroSanity

open MulAction

/-! ### CAT(0) complexes -/

/-- The cube of every dimension is CAT(0): here its simple connectedness. -/
theorem simplyConnectedSpace_cube (N : ℕ) : SimplyConnectedSpace (Cube N) := by
  have h : ContractibleSpace (Set.univ.pi fun _ : Fin N => Set.Icc (0 : ℝ) 1) :=
    (convex_pi fun _ _ => convex_Icc 0 1).contractibleSpace ⟨fun _ => 0, fun _ _ => by simp⟩
  have e : Cube N ≃ₜ (Set.univ.pi fun _ : Fin N => Set.Icc (0 : ℝ) 1) :=
    { toFun := fun x => ⟨fun i => x i, fun i _ => (x i).2⟩
      invFun := fun y i => ⟨y.1 i, y.2 i trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_pi fun i =>
        continuous_subtype_val.comp (continuous_apply i)).subtype_mk _
      continuous_invFun := continuous_pi fun i =>
        ((continuous_apply i).comp continuous_subtype_val).subtype_mk _ }
  have := e.contractibleSpace
  infer_instance

/-- The cube of every dimension is CAT(0). -/
theorem isCATZero_cube (N : ℕ) : (StandardCube.complex N).IsCATZero :=
  ⟨simplyConnectedSpace_cube N, (SpecialSanity.isSpecial_cube N).1⟩

/-- The line is CAT(0). -/
theorem isCATZero_line : Line.complex.IsCATZero :=
  ⟨inferInstance, Line.complex.isNonpositivelyCurved_of_isEmpty fun _ =>
    inferInstanceAs (IsEmpty Empty)⟩

/-- The CAT(0) complexes are path-connected and nonempty. -/
theorem pathConnectedSpace_of_isCATZero {X : Type u} [TopologicalSpace X] {K : CubeComplex X}
    (h : K.IsCATZero) : PathConnectedSpace X :=
  have := h.1
  inferInstance

/-- An empty complex is not CAT(0). -/
theorem not_isCATZero_of_isEmpty {X : Type u} [TopologicalSpace X] [IsEmpty X]
    (K : CubeComplex X) : ¬K.IsCATZero :=
  fun h => isEmptyElim ((pathConnectedSpace_of_isCATZero h).nonempty.some)

/-- A convex set in an inner product space is a CAT(0) metric space. -/
theorem isCATZero_convex {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : Set E}
    (hS : Convex ℝ S) : EMetric.IsCATZero S := by
  obtain ⟨-, -, hcmp⟩ := EMetric.CATZeroSanity.isCATZero_innerProductSpace (E := E)
  refine ⟨fun x y h => edist_eq_zero.1 h, fun x y => ?_, fun a γ L b hγ hb i j s hs t ht =>
    hcmp (fun i => a i) (fun i u => γ i u) L b (fun i => ⟨(hγ i).1, congrArg Subtype.val (hγ i).2.1,
      congrArg Subtype.val (hγ i).2.2.1, (hγ i).2.2.2⟩) hb i j s hs t ht⟩
  obtain ⟨h0, hx, hy, hd⟩ := EMetric.CATZeroSanity.isGeodesic_segment (x : E) y
  have hmem : ∀ t : ℝ, AffineMap.lineMap (x : E) y
      ((Set.projIcc 0 (dist (x : E) y) h0 t : ℝ) / dist (x : E) y) ∈ S := fun t =>
    hS.segment_subset x.2 y.2 (by
      rw [segment_eq_image_lineMap]
      exact ⟨_, ⟨div_nonneg (Set.projIcc 0 _ h0 t).2.1 dist_nonneg,
        div_le_one_of_le₀ (Set.projIcc 0 _ h0 t).2.2 dist_nonneg⟩, rfl⟩)
  refine ⟨fun t => ⟨_, hmem t⟩, _, h0, Subtype.ext ?_, Subtype.ext ?_, fun s hs t ht => ?_⟩
  · simp
  · simpa [Set.projIcc_of_mem h0 (Set.right_mem_Icc.2 h0)] using hy
  · rw [Subtype.edist_eq]
    simpa [Set.projIcc_of_mem h0 hs, Set.projIcc_of_mem h0 ht] using hd s hs t ht

/-- The combinatorial notion agrees with the metric one on the line and on every cube with the
Euclidean metric. -/
theorem isCATZero_metric_agreement (N : ℕ) :
    (Line.complex.IsCATZero ∧ EMetric.IsCATZero ℝ) ∧
      (StandardCube.complex N).IsCATZero ∧
        EMetric.IsCATZero {x : EuclideanSpace ℝ (Fin N) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} :=
  ⟨⟨isCATZero_line, EMetric.CATZeroSanity.isCATZero_real⟩, isCATZero_cube N,
    isCATZero_convex fun _ hx _ hy _ _ ha hb hab i =>
      convex_Icc (0 : ℝ) 1 (hx i) (hy i) ha hb hab⟩

/-! ### The three squares at a corner -/

/-- The three squares are simply connected: they are a cone over the corner. -/
theorem simplyConnectedSpace_threeSquares : SimplyConnectedSpace cornerSet := by
  let S : Set (Fin 3 → ℝ) := {x | (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧ ∃ i, x i = 0}
  have hstar : StarConvex ℝ 0 S := starConvex_zero_iff.2 fun x hx a ha0 ha1 =>
    ⟨fun i => ⟨mul_nonneg ha0 (hx.1 i).1, mul_le_one₀ ha1 (hx.1 i).1 (hx.1 i).2⟩,
      hx.2.imp fun i hi => by simp [hi]⟩
  have : ContractibleSpace S := hstar.contractibleSpace ⟨0, fun i => by simp, 0, rfl⟩
  have e : cornerSet ≃ₜ S :=
    { toFun := fun x => ⟨fun i => x.1 i, fun i => (x.1 i).2, x.2.imp fun i hi => by simp [hi]⟩
      invFun := fun y => ⟨fun i => ⟨y.1 i, y.2.1 i⟩, y.2.2.imp fun i hi => Subtype.ext hi⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_pi fun i => continuous_subtype_val.comp
        ((continuous_apply i).comp continuous_subtype_val)).subtype_mk _
      continuous_invFun := (continuous_pi fun i => ((continuous_apply i).comp
        continuous_subtype_val).subtype_mk _).subtype_mk _ }
  have := e.contractibleSpace
  infer_instance

/-- The square of the corner in which the coordinate `k` is zero. -/
def cornerSquare (k : Fin 3) : threeSquares.cell 2 :=
  ⟨⟨Fin.succAboveOrderEmb k, fun _ => false, fun _ => rfl⟩,
    fun y => ⟨k, StandardCube.Face.point_fixed _ y fun i => Fin.succAbove_ne k i⟩⟩

/-- The end at the corner in direction `j`. -/
def cornerEnd (j : Fin 3) : threeSquares.End :=
  (⟨(StandardCube.endOf (fun _ => false) j).1, fun y => ⟨j + 1,
    (StandardCube.Face.point_fixed _ y fun i =>
      show j ≠ j + 1 by revert j; decide).trans (by simp [StandardCube.endOf, endPoint])⟩⟩,
    (StandardCube.endOf (fun _ => false) j).2)

/-- The side of a face of the three squares is the same as in the cube. -/
theorem isEdgeAt_threeSquares {n : ℕ} (e : threeSquares.cell n) (c : Fin n → Bool) (i : Fin n)
    (a : threeSquares.End) :
    threeSquares.IsEdgeAt e c i a ↔
      (StandardCube.complex 3).IsEdgeAt e.1 c i (a.1.1, a.2) := by
  constructor
  · exact fun h t => congrArg Subtype.val (h t)
  · exact fun h t => Subtype.ext (h t)

/-- The three ends at the corner are pairwise adjacent in the link. -/
theorem adjacent_cornerEnd {i j : Fin 3} (h : i ≠ j) :
    threeSquares.Adjacent (cornerEnd i) (cornerEnd j) := by
  obtain ⟨k, hki, hkj⟩ : ∃ k, k ≠ i ∧ k ≠ j := by revert i j; decide
  refine ⟨fun he => h ?_, cornerSquare k, fun _ => false, ?_⟩
  · have := congrArg (fun a : threeSquares.End => a.1.1.free 0) he
    simpa [cornerEnd, StandardCube.endOf] using this
  · have hv : StandardCube.cornerVertex (cornerSquare k).1 (fun _ : Fin 2 => false) =
        fun _ => false := funext fun l => by
      by_cases hl : ∃ m, (cornerSquare k).1.free m = l
      · obtain ⟨m, rfl⟩ := hl
        exact StandardCube.cornerVertex_free _ _ m
      · push Not at hl
        exact StandardCube.cornerVertex_fixed _ _ hl
    have hside : ∀ (m : Fin 2) (a : threeSquares.End),
        threeSquares.IsEdgeAt (cornerSquare k) (fun _ => false) m a ↔
          a = cornerEnd (k.succAbove m) := fun m a => by
      refine (isEdgeAt_threeSquares _ _ _ _).trans
        ((StandardCube.isEdgeAt_iff _ _ _ _).trans ?_)
      rw [hv]
      constructor
      · intro he
        have h₁ := congrArg Prod.fst he
        have h₂ := congrArg Prod.snd he
        exact Prod.ext (Subtype.ext h₁) h₂
      · rintro rfl
        rfl
    ext a
    simp only [endsAt, Set.mem_ofPred_eq, hside, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨m, rfl⟩
      have key : ∀ i j k : Fin 3, i ≠ j → k ≠ i → k ≠ j → ∀ m : Fin 2,
          k.succAbove m = i ∨ k.succAbove m = j := by decide
      exact (key i j k h hki hkj m).imp (congrArg cornerEnd) (congrArg cornerEnd)
    · rintro (rfl | rfl)
      · obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq hki.symm
        exact ⟨m, by rw [hm]⟩
      · obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq hkj.symm
        exact ⟨m, by rw [hm]⟩

/-- The three squares at a corner are contractible and not CAT(0). -/
theorem not_isCATZero_threeSquares :
    SimplyConnectedSpace cornerSet ∧ ¬threeSquares.IsCATZero := by
  classical
  refine ⟨simplyConnectedSpace_threeSquares, fun ⟨_, _, _, hflag⟩ => ?_⟩
  obtain ⟨n, e, c, hec⟩ := hflag (Finset.univ.image cornerEnd) (by simp) (by
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    exact adjacent_cornerEnd fun h => hij (congrArg cornerEnd h))
  have hmem : ∀ j, ∃ i, threeSquares.IsEdgeAt e c i (cornerEnd j) := fun j =>
    show cornerEnd j ∈ threeSquares.endsAt e c by rw [hec]; simp
  choose f hf using hmem
  have hfree : ∀ j, e.1.free (f j) = j := fun j => by
    have := (StandardCube.isEdgeAt_iff _ _ _ _).1 ((isEdgeAt_threeSquares _ _ _ _).1 (hf j))
    exact (congrArg StandardCube.direction this).symm.trans rfl
  obtain ⟨z, hz'⟩ := e.2 fun _ => 1
  have hz : e.1.point (fun _ => 1) z = 0 := hz'
  rw [← hfree z] at hz
  exact absurd ((StandardCube.Face.point_free _ _ (f z)).symm.trans hz) one_ne_zero

/-! ### Combinatorial maps -/

/-- The combinatorial maps of a cube to itself are the isometries of the cube. -/
theorem isCombinatorialMap_cube_iff (N : ℕ) (f : Cube N → Cube N) :
    (StandardCube.complex N).IsCombinatorialMap (StandardCube.complex N) f ↔
      ∃ σ : CubeIsometry N, f = σ.apply := by
  have htop : ∀ e : StandardCube.Face N N, ∀ x, e.point x = x := fun e x => by
    have hid : e.free = (OrderIso.refl (Fin N)).toOrderEmbedding :=
      OrderEmbedding.range_inj.1 (by
        rw [(Finite.injective_iff_surjective.1 e.free.injective).range_eq]
        simp)
    funext j
    have := e.point_free x j
    rwa [hid] at this
  let top : StandardCube.Face N N :=
    ⟨(OrderIso.refl (Fin N)).toOrderEmbedding, fun _ => false, fun _ => rfl⟩
  constructor
  · intro h
    obtain ⟨e', σ, hσ⟩ := h N top
    refine ⟨σ, funext fun x => ?_⟩
    have := hσ x
    simp only [StandardCube.complex, StandardCube.Face.inclusion, ContinuousMap.coe_mk,
      htop] at this
    exact this.trans (htop e' _)
  · rintro ⟨σ, rfl⟩ n e
    obtain ⟨⟨m, e', y⟩, ⟨hy, hy'⟩, -⟩ := (StandardCube.complex N).existsUnique_interior
      (σ.apply (e.point (midpoint n)))
    let g : Fin n → Fin N := fun i => σ.perm.symm (e.free i)
    have hg : g.Injective := σ.perm.symm.injective.comp e.free.injective
    let s : Finset (Fin N) := Finset.univ.image g
    have hs : s.card = n := by simp [s, Finset.card_image_of_injective _ hg]
    let ι := s.orderEmbOfFin hs
    have hmem : ∀ i, ∃ k, g k = ι i := fun i => by
      obtain ⟨k, -, hk⟩ := Finset.mem_image.1 (s.orderEmbOfFin_mem hs i)
      exact ⟨k, hk⟩
    choose π hπ using hmem
    have hπinj : π.Injective := fun a b hab => ι.injective (by rw [← hπ, ← hπ, hab])
    let e₂ : StandardCube.Face N n :=
      ⟨ι, fun j => if ∃ i, ι i = j then false else xor (σ.flip j) (e.value (σ.perm j)),
        fun i => by simp⟩
    refine ⟨e₂, ⟨Equiv.ofBijective π (Finite.injective_iff_bijective.1 hπinj),
      fun i => σ.flip (ι i)⟩, fun x => funext fun j => ?_⟩
    simp only [StandardCube.complex, StandardCube.Face.inclusion, ContinuousMap.coe_mk]
    by_cases hj : ∃ i, ι i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [show e₂.point _ (ι i) = _ from e₂.point_free _ i]
      have hp : σ.perm (ι i) = e.free (π i) := by rw [← hπ i]; simp [g]
      simp [CubeIsometry.apply, hp, e.point_free]
    · have hfix : ∀ k, e.free k ≠ σ.perm j := fun k hk => hj (by
        have hk' : g k ∈ Set.range ι := by simp [ι, s]
        obtain ⟨i, hi⟩ := hk'
        exact ⟨i, by simp [hi, g, hk]⟩)
      push Not at hj
      rw [e₂.point_fixed _ hj]
      simp only [CubeIsometry.apply, e.point_fixed _ hfix]
      have : ¬∃ i, ι i = j := fun ⟨i, hi⟩ => hj i hi
      simp only [e₂, if_neg this]
      cases σ.flip j <;> cases e.value (σ.perm j) <;> simp [endPoint]

/-- A homeomorphism of the interval that keeps both ends and is not an isometry is not
combinatorial. -/
theorem not_isCombinatorialMap_square :
    ¬(StandardCube.complex 1).IsCombinatorialMap (StandardCube.complex 1)
      fun x i => x i * x i := fun h => by
  obtain ⟨σ, hσ⟩ := (isCombinatorialMap_cube_iff 1 _).1 h
  have := congrArg Subtype.val (congrFun (congrFun hσ (midpoint 1)) 0)
  rw [σ.apply_midpoint] at this
  simp [midpoint] at this

/-- The projection of a square onto an interval lowers dimension and is not combinatorial. -/
theorem not_isCombinatorialMap_proj :
    ¬(StandardCube.complex 2).IsCombinatorialMap (StandardCube.complex 1)
      fun x _ => x 0 := fun h => by
  obtain ⟨e', -, -⟩ := h 2
    ⟨(OrderIso.refl (Fin 2)).toOrderEmbedding, fun _ => false, fun _ => rfl⟩
  simpa using Fintype.card_le_of_injective _ e'.free.injective

/-- A trivial action is cubical: nontrivial elements may act as the identity. -/
theorem isCubicalAction_trivial {X : Type u} [TopologicalSpace X] (K : CubeComplex X)
    {G : Type v} [Group G] [MulAction G X] (h : ∀ (g : G) (x : X), g • x = x) :
    K.IsCubicalAction G :=
  fun g n e => ⟨e, CubeIsometry.id n, fun x => by simp [h]⟩

/-! ### The integers on the line -/

/-- The translation by the integer `k`. -/
def translate (k : ℤ) : Translation :=
  Multiplicative.ofAdd ⟨k, k, by simp⟩

/-- Translation adds the integer. -/
theorem translate_smul (k : ℤ) (x : ℝ) : translate k • x = k + x :=
  rfl

/-- Every translation is by an integer. -/
theorem exists_eq_translate (g : Translation) : ∃ k, g = translate k := by
  obtain ⟨k, hk⟩ := (Multiplicative.toAdd g).2
  exact ⟨k, Multiplicative.toAdd.injective (Subtype.ext (hk.symm.trans
    (show k • (1 : ℝ) = (k : ℝ) by simp)))⟩

/-- The integers act cubically on the line. -/
theorem isCubicalAction_line : Line.complex.IsCubicalAction Translation := by
  intro g n e
  obtain ⟨k, rfl⟩ := exists_eq_translate g
  match n, e with
  | 0, (l : ℤ) => exact ⟨(k + l : ℤ), CubeIsometry.id 0, fun x => by
      simp [translate_smul, Line.complex, Line.point]⟩
  | 1, (l : ℤ) => exact ⟨(k + l : ℤ), CubeIsometry.id 1, fun x => by
      simp [translate_smul, Line.complex, Line.point]; ring⟩
  | m + 2, l => exact Empty.elim l

/-- The integers act freely, properly and cocompactly on the line, which is CAT(0). -/
theorem line_free_proper_cocompact :
    IsCancelSMul Translation ℝ ∧ ProperlyDiscontinuousSMul Translation ℝ ∧
      CompactSpace (orbitRel.Quotient Translation ℝ) := by
  have hfree : IsCancelSMul Translation ℝ := isCancelSMul_iff_eq_one_of_smul_eq.2 fun g x hg => by
    obtain ⟨k, rfl⟩ := exists_eq_translate g
    rw [translate_smul, add_eq_right, Int.cast_eq_zero] at hg
    subst hg
    exact Multiplicative.toAdd.injective (Subtype.ext Int.cast_zero)
  refine ⟨hfree, isCubicalAction_line.properlyDiscontinuousSMul_iff.2 fun x => ?_,
    isCubicalAction_line.compactSpace_iff.2 ⟨{⟨0, (0 : ℤ)⟩, ⟨1, (0 : ℤ)⟩}, by simp, ?_⟩⟩
  · exact (Set.finite_singleton 1).subset fun g hg => IsCancelSMul.eq_one_of_smul hg
  · rintro ⟨_ | _ | n, l⟩
    · refine ⟨_, Or.inl rfl, translate (show ℤ from l), ?_⟩
      simp [cubeCentre, Line.complex, Line.point]
      exact (translate_smul _ _).trans (add_zero _)
    · refine ⟨_, Or.inr rfl, translate (show ℤ from l), ?_⟩
      simp [cubeCentre, Line.complex, Line.point]
      exact translate_smul _ _
    · exact Empty.elim l

/-- Translating the line by real numbers is not cubical. -/
theorem not_isCubicalAction_reals :
    ¬Line.complex.IsCubicalAction (Multiplicative ℝ) := fun h => by
  obtain ⟨(k : ℤ), σ, hk⟩ := h (Multiplicative.ofAdd (1 / 2)) 0 (0 : ℤ)
  have := hk fun i => i.elim0
  change (1 / 2 : ℝ) + ((0 : ℤ) : ℝ) = (k : ℝ) at this
  have h2 : (2 * k : ℤ) = 1 := by exact_mod_cast (show (2 : ℝ) * k = 1 by push_cast at this; linarith)
  omega

/-- The orbit space of the line by the integers is a quotient complex with one vertex and one
edge, whose edge runs from the vertex back to it. -/
theorem line_quotient :
    ∃ L, Line.complex.IsQuotientComplex Translation L ∧ Subsingleton (L.cell 0) ∧
      Subsingleton (L.cell 1) ∧ Nonempty (L.cell 1) ∧ IsEmpty (L.cell 2) ∧
      ∀ e : L.cell 1, L.map e (fun _ => 0) = L.map e (fun _ => 1) := by
  obtain ⟨hfree, -, -⟩ := line_free_proper_cocompact
  obtain ⟨L, hL⟩ := isCubicalAction_line.exists_isQuotientComplex
  have hsurj : Function.Surjective (Quotient.mk (orbitRel Translation ℝ)) :=
    Quotient.mk_surjective
  have hsub : ∀ n, n = 0 ∨ n = 1 → Subsingleton (L.cell n) := fun n hn => ⟨fun a b => by
    obtain ⟨e, σ, he⟩ := hL.exists_lift hsurj a
    obtain ⟨f, τ, hf⟩ := hL.exists_lift hsurj b
    have hg : ∃ g : Translation, g • Line.complex.map f (midpoint n) =
        Line.complex.map e (midpoint n) := by
      rcases hn with rfl | rfl <;>
      · have key : ∀ (p q : ℤ) (t : ℝ), translate (p - q) • ((q : ℝ) + t) = p + t :=
          fun p q t => by rw [translate_smul]; push_cast; ring
        have key₀ : ∀ p q : ℤ, translate (p - q) • (q : ℝ) = p :=
          fun p q => by rw [translate_smul]; push_cast; ring
        refine ⟨translate ((show ℤ from e) - (show ℤ from f)), ?_⟩
        first | exact key₀ _ _ | exact key _ _ _
    obtain ⟨g, hg⟩ := hg
    have ha := he (midpoint n)
    have hb := hf (midpoint n)
    rw [σ.apply_midpoint, ← hg] at ha
    rw [τ.apply_midpoint] at hb
    have := L.eq_of_interior_eq (isInterior_midpoint n) (isInterior_midpoint n)
      (ha.symm.trans ((Quotient.sound (show _ ∈ MulAction.orbit Translation _ from
        ⟨g, rfl⟩)).trans hb))
    simpa using this⟩
  refine ⟨L, hL, hsub 0 (Or.inl rfl), hsub 1 (Or.inr rfl), ?_, ⟨fun a => ?_⟩, fun a => ?_⟩
  · exact ⟨(hL 1 (0 : ℤ)).choose⟩
  · exact Empty.elim (hL.exists_lift hsurj a).choose
  · obtain ⟨e, σ, he⟩ := hL.exists_lift hsurj a
    rw [← he, ← he]
    refine Quotient.sound ?_
    cases hflip : σ.flip 0
    · exact ⟨translate (-1), by
        simp [translate_smul, Line.complex, Line.point, CubeIsometry.apply, hflip]⟩
    · exact ⟨translate 1, by
        simp [translate_smul, Line.complex, Line.point, CubeIsometry.apply, hflip]; ring⟩

/-- The circle of one edge is nonpositively curved and not CAT(0). -/
theorem circle_not_isCATZero :
    ∃ L : CubeComplex (orbitRel.Quotient Translation ℝ),
      Line.complex.IsQuotientComplex Translation L ∧ L.IsNonpositivelyCurved ∧ ¬L.IsCATZero := by
  obtain ⟨L, hL, -⟩ := line_quotient
  refine ⟨L, hL, L.isNonpositivelyCurved_of_isEmpty fun n => ⟨fun a => ?_⟩, fun h => ?_⟩
  · exact Empty.elim (hL.exists_lift Quotient.mk_surjective a).choose
  · have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
    let φ : orbitRel.Quotient Translation ℝ ≃ₜ AddCircle (1 : ℝ) :=
      { toFun := Quotient.lift (fun x : ℝ => (x : AddCircle (1 : ℝ))) fun x y hxy => by
          obtain ⟨g, rfl⟩ := hxy
          obtain ⟨k, rfl⟩ := exists_eq_translate g
          change ((translate k • y : ℝ) : AddCircle (1 : ℝ)) = y
          rw [translate_smul, QuotientAddGroup.eq_iff_sub_mem, add_sub_cancel_right]
          exact ⟨k, by simp⟩
        invFun := Quotient.lift (fun x : ℝ => Quotient.mk _ x) fun x y hxy => by
          obtain ⟨k, hk⟩ := QuotientAddGroup.leftRel_apply.1 hxy
          refine Quotient.sound ⟨translate (-k), ?_⟩
          simp only [zsmul_eq_mul, mul_one] at hk
          simp [translate_smul, hk]
        left_inv := fun z => Quotient.inductionOn z fun _ => rfl
        right_inv := fun z => Quotient.inductionOn z fun _ => rfl
        continuous_toFun := (AddCircle.continuous_mk' 1).quotient_lift _
        continuous_invFun := continuous_quot_mk.quotient_lift _ }
    have := h.1
    exact AddCircle.not_simplyConnectedSpace (p := (1 : ℝ))
      (φ.symm.toHomotopyEquiv.simplyConnectedSpace)

/-! ### A cubulated word-hyperbolic group -/

/-- The infinite dihedral group is word-hyperbolic and acts on the CAT(0) line cubically, properly
and cocompactly, and not freely; a subgroup of index two acts freely with special quotient. -/
theorem infiniteDihedral_line :
    Group.IsWordHyperbolic DihedralLine.Isom ∧ Line.complex.IsCATZero ∧
      Line.complex.IsCubicalAction DihedralLine.Isom ∧
      ProperlyDiscontinuousSMul DihedralLine.Isom ℝ ∧
      CompactSpace (orbitRel.Quotient DihedralLine.Isom ℝ) ∧
      ¬IsCancelSMul DihedralLine.Isom ℝ ∧
      ∃ H : Subgroup DihedralLine.Isom, H.index = 2 ∧ H.FiniteIndex ∧ IsCancelSMul H ℝ ∧
        ∃ L, Line.complex.IsQuotientComplex H L ∧ L.IsSpecial :=
  ⟨DihedralLine.isWordHyperbolic, isCATZero_line, DihedralLine.isCubicalAction,
    DihedralLine.properlyDiscontinuousSMul, DihedralLine.compactSpace_quotient,
    DihedralLine.not_isCancelSMul, DihedralLine.translations, DihedralLine.index_translations,
    DihedralLine.finiteIndex_translations, DihedralLine.isCancelSMul_translations,
    DihedralLine.exists_special_quotient⟩

/-! ### Actions with fixed points -/

/-- The reflections of a cube act on it: proper and cocompact, and cubical. -/
theorem cube_reflection {G : Type} [Group G] [Finite G] [MulAction G (Cube 1)]
    (r : G) (hr : ∀ x : Cube 1, r • x = fun i => unitInterval.symm (x i))
    (hall : ∀ g : G, (∀ x : Cube 1, g • x = x) ∨ ∀ x : Cube 1, g • x = r • x) :
    (StandardCube.complex 1).IsCubicalAction G ∧ ProperlyDiscontinuousSMul G (Cube 1) ∧
      CompactSpace (orbitRel.Quotient G (Cube 1)) ∧ ¬IsCancelSMul G (Cube 1) ∧
      ∀ L, ¬(StandardCube.complex 1).IsQuotientComplex G L := by
  have hmid : r • midpoint 1 = midpoint 1 := by
    rw [hr]
    funext i
    simp [midpoint, Subtype.ext_iff]
    norm_num
  have hcub : (StandardCube.complex 1).IsCubicalAction G := fun g => by
    refine (isCombinatorialMap_cube_iff 1 _).2 ?_
    rcases hall g with h | h
    · exact ⟨CubeIsometry.id 1, funext fun x => by simp [h]⟩
    · exact ⟨⟨1, fun _ => true⟩, funext fun x => by rw [h, hr]; rfl⟩
  refine ⟨hcub, hcub.properlyDiscontinuousSMul_iff.2 fun _ => Set.toFinite _, inferInstance,
    fun h => ?_, fun L hL => ?_⟩
  · have h1 : r = 1 := IsCancelSMul.eq_one_of_smul hmid
    have := congrArg Subtype.val (congrFun (hr fun _ => 0) 0)
    simp [h1] at this
  · let top : (StandardCube.complex 1).cell 1 :=
      ⟨(OrderIso.refl (Fin 1)).toOrderEmbedding, fun _ => false, fun _ => rfl⟩
    obtain ⟨e', σ, hσ⟩ := hL 1 top
    have htop : ∀ x, (StandardCube.complex 1).map top x = x :=
      fun x => funext fun j => top.point_free x j
    let x : Cube 1 := fun _ => oneThird
    have hx : IsInterior x := fun _ => by constructor <;> norm_num [x, oneThird]
    have hrx : IsInterior (r • x) := by
      rw [hr]
      exact fun _ => by constructor <;> norm_num [x, oneThird, unitInterval.coe_symm_eq]
    have heq : L.map e' (σ.apply (r • x)) = L.map e' (σ.apply x) := by
      rw [← hσ, ← hσ, htop, htop]
      exact Quotient.sound ⟨r, rfl⟩
    have h1 := L.eq_of_interior_eq (σ.isInterior_apply hrx) (σ.isInterior_apply hx) heq
    simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, true_and] at h1
    have h2 := congrArg σ.symm.apply h1
    rw [CubeIsometry.symm_apply, CubeIsometry.symm_apply, hr] at h2
    have := congrArg Subtype.val (congrFun h2 0)
    norm_num [x, oneThird, unitInterval.coe_symm_eq] at this

/-- The reflection `t ↦ 1 - t` of the interval. -/
def reflection : Equiv.Perm (Cube 1) :=
  Function.Involutive.toPerm (fun x i => unitInterval.symm (x i))
    fun _ => funext fun _ => unitInterval.symm_symm _

/-- The group of order two generated by the reflection acts cubically on the interval, properly
and cocompactly, not freely, and has no quotient complex. -/
theorem reflection_group :
    (StandardCube.complex 1).IsCubicalAction (Subgroup.zpowers reflection) ∧
      ProperlyDiscontinuousSMul (Subgroup.zpowers reflection) (Cube 1) ∧
      CompactSpace (orbitRel.Quotient (Subgroup.zpowers reflection) (Cube 1)) ∧
      ¬IsCancelSMul (Subgroup.zpowers reflection) (Cube 1) ∧
      ∀ L, ¬(StandardCube.complex 1).IsQuotientComplex (Subgroup.zpowers reflection) L := by
  have hsq : reflection * reflection = 1 := Equiv.ext fun x =>
    funext fun _ => unitInterval.symm_symm _
  have hall : ∀ g : Subgroup.zpowers reflection,
      g = 1 ∨ g = ⟨reflection, Subgroup.mem_zpowers _⟩ := by
    rintro ⟨g, k, rfl⟩
    rcases Int.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · refine Or.inl (Subtype.ext ?_)
      change reflection ^ k = 1
      rw [hm, ← two_mul, zpow_mul, zpow_two, hsq, one_zpow]
    · refine Or.inr (Subtype.ext ?_)
      change reflection ^ k = reflection
      rw [hm, zpow_add_one, zpow_mul, zpow_two, hsq, one_zpow, one_mul]
  have : Finite (Subgroup.zpowers reflection) :=
    Finite.of_surjective (fun b : Bool => bif b then 1 else ⟨reflection, Subgroup.mem_zpowers _⟩)
      fun g => (hall g).elim (fun h => ⟨true, h.symm⟩) fun h => ⟨false, h.symm⟩
  exact cube_reflection ⟨reflection, Subgroup.mem_zpowers _⟩ (fun _ => rfl) fun g =>
    (hall g).imp (fun h x => by rw [h, one_smul]) fun h x => by rw [h]

/-- A quotient complex is unique up to reindexing and isometries of the cubes. -/
theorem quotient_unique {X : Type u} [TopologicalSpace X] {K : CubeComplex X} {G : Type v}
    [Group G] [MulAction G X] {L L' : CubeComplex (orbitRel.Quotient G X)}
    (hL : K.IsQuotientComplex G L) (hL' : K.IsQuotientComplex G L') :
    L.IsCombinatorialMap L' id ∧ L'.IsCombinatorialMap L id :=
  ⟨hL.isCombinatorialMap_id hL', hL'.isCombinatorialMap_id hL⟩

/-- Whether the quotient complex is special does not depend on the choice of it. -/
theorem quotient_isSpecial_iff {X : Type u} [TopologicalSpace X] {K : CubeComplex X} {G : Type v}
    [Group G] [MulAction G X] {L L' : CubeComplex (orbitRel.Quotient G X)}
    (hL : K.IsQuotientComplex G L) (hL' : K.IsQuotientComplex G L') :
    L.IsSpecial ↔ L'.IsSpecial :=
  hL.isSpecial_iff hL'

/-- A free cubical action has a quotient complex, and subgroups act cubically. -/
theorem exists_quotient_subgroup {X : Type u} [TopologicalSpace X] {K : CubeComplex X}
    {G : Type v} [Group G] [MulAction G X] (h : K.IsCubicalAction G) (H : Subgroup G)
    [IsCancelSMul H X] : ∃ L, K.IsQuotientComplex H L :=
  (show K.IsCubicalAction H from fun g => h (g : G)).exists_isQuotientComplex

/-- The cubes of a quotient complex are the orbits of cubes: every cube of the quotient is the
image of a cube, and two cubes have one image exactly when one is a translate of the other. -/
theorem quotient_cells {X : Type u} [TopologicalSpace X] {K : CubeComplex X} {G : Type v}
    [Group G] [MulAction G X] {L : CubeComplex (orbitRel.Quotient G X)}
    (hL : K.IsQuotientComplex G L) :
    (∀ r, ∃ p, Quotient.mk _ (K.cubeCentre p) = L.cubeCentre r) ∧
      ∀ p q, L.openCell (Quotient.mk _ (K.cubeCentre p)) =
          L.openCell (Quotient.mk _ (K.cubeCentre q)) ↔
        ∃ g : G, g • K.cubeCentre q = K.cubeCentre p := by
  refine ⟨fun ⟨n, c⟩ => ?_, fun p q => ⟨fun h => ?_, fun ⟨g, hg⟩ => ?_⟩⟩
  · obtain ⟨e, σ, he⟩ := hL.exists_lift Quotient.mk_surjective c
    exact ⟨⟨n, e⟩, by simpa [cubeCentre] using he (midpoint n)⟩
  · have key : ∀ p, L.cubeCentre (L.openCell (Quotient.mk _ (K.cubeCentre p))) =
        Quotient.mk _ (K.cubeCentre p) := fun p => by
      rw [← hL.openCell_apply, K.openCell_cubeCentre]
    have := congrArg L.cubeCentre h
    rw [key, key] at this
    exact Quotient.exact this
  · rw [Quotient.sound (show K.cubeCentre p ∈ MulAction.orbit G (K.cubeCentre q) from ⟨g, hg⟩)]

/-- Proper and cocompact cubical actions are those with finite stabilisers and finitely many
orbits of cubes. -/
theorem proper_cocompact_iff {X : Type u} [TopologicalSpace X] {K : CubeComplex X}
    {G : Type v} [Group G] [MulAction G X] (h : K.IsCubicalAction G) :
    (ProperlyDiscontinuousSMul G X ∧ CompactSpace (orbitRel.Quotient G X)) ↔
      (∀ x : X, {g : G | g • x = x}.Finite) ∧ ∃ s : Set (Σ n, K.cell n), s.Finite ∧
        ∀ p, ∃ q ∈ s, ∃ g : G, g • K.cubeCentre q = K.cubeCentre p :=
  and_congr h.properlyDiscontinuousSMul_iff h.compactSpace_iff

end CubeComplex.CATZeroSanity

end
