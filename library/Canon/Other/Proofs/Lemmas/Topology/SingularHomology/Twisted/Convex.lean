import Canon.Other.Proofs.Lemmas.Topology.FlatBox
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Twisted.Homology
import Mathlib.Algebra.BigOperators.Field

/-!
# Twisted chains of convex sets

The cone on a singular simplex of a convex set. On a convex set every twist has a potential, a
unit at each point whose ratios are the units of the paths, and the cone then contracts the
twisted chains: cycles of positive degree bound, and so does a chain of points of weight zero.
The same for the subsets of a space that are convex sets in coordinates.
-/

noncomputable section

open Finsupp Set Filter Topology

namespace Canon

variable {k n : ℕ}

/-- The point of the face opposite the first vertex over a point of a simplex, the first vertex
itself being sent to a vertex of that face. -/
def tailPoint (t : ClosedSimplex (k + 1)) : ClosedSimplex k :=
  if h : t 0 < 1 then
    ⟨fun i ↦ t i.succ / (1 - t 0), fun i ↦ div_nonneg (stdSimplex.zero_le _ _) (by linarith), by
      have hs := stdSimplex.sum_eq_one t
      rw [Fin.sum_univ_succ] at hs
      rw [← Finset.sum_div, div_eq_one_iff_eq (by linarith)]
      linarith⟩
  else simplexVertex 0

lemma tailPoint_of_lt {t : ClosedSimplex (k + 1)} (h : t 0 < 1) (i : Fin (k + 1)) :
    tailPoint t i = t i.succ / (1 - t 0) := by
  rw [tailPoint, dif_pos h]
  rfl

/-- Coordinates of the image of a point in a face. -/
lemma stdSimplex_map_apply_of_injective {f : Fin (k + 1) → Fin (n + 1)}
    (hf : Function.Injective f) (s : ClosedSimplex k) (i : Fin (k + 1)) :
    stdSimplex.map f s (f i) = s i := by
  classical
  show (stdSimplex.map f s : Fin (n + 1) → ℝ) (f i) = s i
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter,
    Finset.sum_eq_single i]
  · simp
  · exact fun j _ hj ↦ if_neg fun h ↦ hj (hf h)
  · simp

/-- Coordinates outside a face vanish. -/
lemma stdSimplex_map_apply_of_notMem {f : Fin (k + 1) → Fin (n + 1)} (s : ClosedSimplex k)
    {j : Fin (n + 1)} (hj : ∀ i, f i ≠ j) : stdSimplex.map f s j = 0 := by
  classical
  show (stdSimplex.map f s : Fin (n + 1) → ℝ) j = 0
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
  exact Finset.sum_eq_zero fun i _ ↦ if_neg (hj i)

section Cone

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The formula of the cone with apex `b` on a map of a simplex into a normed space. -/
def coneFun (b : E) (g : C(ClosedSimplex k, E)) (t : ClosedSimplex (k + 1)) : E :=
  t 0 • b + (1 - t 0) • g (tailPoint t)

lemma continuous_coneFun (b : E) (g : C(ClosedSimplex k, E)) : Continuous (coneFun b g) := by
  have hc : ∀ j : Fin (k + 2), Continuous fun t : ClosedSimplex (k + 1) ↦ t j := fun j ↦
    (continuous_apply j).comp continuous_subtype_val
  refine continuous_iff_continuousAt.2 fun t ↦ ((hc 0).smul continuous_const).continuousAt.add ?_
  by_cases ht : t 0 < 1
  · have hev : ∀ᶠ s in 𝓝 t, s 0 < 1 := ((hc 0).continuousAt).eventually (gt_mem_nhds ht)
    refine ContinuousAt.smul (continuousAt_const.sub (hc 0).continuousAt) ?_
    refine g.continuous.continuousAt.comp ?_
    rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
    refine continuousAt_pi.2 fun i ↦ ?_
    refine ((((hc i.succ).continuousAt).div (continuousAt_const.sub (hc 0).continuousAt)
      (sub_pos.2 ht).ne').congr ?_)
    filter_upwards [hev] with s hs
    exact (tailPoint_of_lt hs i).symm
  · have h1 : t 0 = 1 := le_antisymm (stdSimplex.le_one t 0) (not_lt.1 ht)
    obtain ⟨M, hM⟩ := (isCompact_range g.continuous).isBounded.exists_norm_le
    have h0 : (1 - t 0) • g (tailPoint t) = 0 := by simp [h1]
    rw [ContinuousAt, h0]
    refine squeeze_zero_norm (a := fun s : ClosedSimplex (k + 1) ↦ |1 - s 0| * M) (fun s ↦ ?_) ?_
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hM _ ⟨_, rfl⟩) (abs_nonneg _)
    · have hcont : Continuous fun s : ClosedSimplex (k + 1) ↦ |1 - s 0| * M :=
        (continuous_const.sub (hc 0)).abs.mul continuous_const
      simpa only [h1, sub_self, abs_zero, zero_mul] using hcont.tendsto t

variable {Z : Type} [TopologicalSpace Z] {C : Set E} (hC : Convex ℝ C) (e : Z ≃ₜ C) (b : Z)

/-- The cone with apex `b` on a singular simplex of a space with convex coordinates. -/
def coneSimplex (σ : SingularSimplex Z k) : SingularSimplex Z (k + 1) where
  toFun t := e.symm ⟨coneFun (e b : E) ⟨fun s ↦ (e (σ s) : E), by fun_prop⟩ t,
    hC (e b).2 (e (σ (tailPoint t))).2 (stdSimplex.zero_le t 0)
      (sub_nonneg.2 (stdSimplex.le_one t 0)) (add_sub_cancel _ _)⟩
  continuous_toFun := e.symm.continuous.comp ((continuous_coneFun _ _).subtype_mk _)

lemma coe_coneSimplex (σ : SingularSimplex Z k) (t : ClosedSimplex (k + 1)) :
    (e (coneSimplex hC e b σ t) : E) =
      t 0 • (e b : E) + (1 - t 0) • (e (σ (tailPoint t)) : E) := by
  show (e (e.symm _) : E) = _
  rw [e.apply_symm_apply]
  rfl

/-- The first face of a cone is its base. -/
lemma coneSimplex_face_zero (σ : SingularSimplex Z k) :
    (coneSimplex hC e b σ).face 0 = σ := by
  refine ContinuousMap.ext fun s ↦ e.injective (Subtype.ext ?_)
  show (e (coneSimplex hC e b σ (stdSimplex.map (Fin.succAbove 0) s)) : E) = _
  have h0 : stdSimplex.map (Fin.succAbove (0 : Fin (k + 2))) s 0 = 0 :=
    stdSimplex_map_apply_of_notMem s fun i ↦ Fin.succAbove_ne 0 i
  have ht : tailPoint (stdSimplex.map (Fin.succAbove (0 : Fin (k + 2))) s) = s := by
    refine Subtype.ext (funext fun i ↦ ?_)
    show tailPoint _ i = s i
    rw [tailPoint_of_lt (by rw [h0]; exact one_pos), h0, sub_zero, div_one,
      show i.succ = Fin.succAbove 0 i from (Fin.succAbove_zero_apply i).symm,
      stdSimplex_map_apply_of_injective Fin.succAbove_right_injective]
  rw [coe_coneSimplex, h0, zero_smul, zero_add, sub_zero, one_smul, ht]

/-- The other faces of a cone are the cones on the faces of the base. -/
lemma coneSimplex_face_succ (σ : SingularSimplex Z (k + 1)) (i : Fin (k + 2)) :
    (coneSimplex hC e b σ).face i.succ = coneSimplex hC e b (σ.face i) := by
  refine ContinuousMap.ext fun s ↦ e.injective (Subtype.ext ?_)
  show (e (coneSimplex hC e b σ (stdSimplex.map i.succ.succAbove s)) : E) = _
  have h0 : stdSimplex.map i.succ.succAbove s 0 = s 0 := by
    conv_lhs => rw [show (0 : Fin (k + 3)) = i.succ.succAbove 0 from
      (Fin.succ_succAbove_zero i).symm]
    exact stdSimplex_map_apply_of_injective Fin.succAbove_right_injective s 0
  rw [coe_coneSimplex, coe_coneSimplex, h0]
  by_cases hs : s 0 < 1
  · congr 2
    show (e (σ (tailPoint (stdSimplex.map i.succ.succAbove s))) : E) =
      e (σ (stdSimplex.map i.succAbove (tailPoint s)))
    congr 3
    refine Subtype.ext (funext fun j ↦ ?_)
    show tailPoint (stdSimplex.map i.succ.succAbove s) j =
      stdSimplex.map i.succAbove (tailPoint s) j
    rw [tailPoint_of_lt (h0.trans_lt hs), h0]
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨l, rfl⟩
    · rw [stdSimplex_map_apply_of_notMem _ fun l ↦ Fin.succAbove_ne j l,
        stdSimplex_map_apply_of_notMem s fun l h ↦ ?_, zero_div]
      exact Fin.succAbove_ne _ _ h
    · rw [stdSimplex_map_apply_of_injective Fin.succAbove_right_injective,
        ← Fin.succ_succAbove_succ, stdSimplex_map_apply_of_injective Fin.succAbove_right_injective,
        tailPoint_of_lt hs]
  · rw [show s 0 = 1 from le_antisymm (stdSimplex.le_one s 0) (not_lt.1 hs)]
    simp

/-- The last face of the cone on a point is the apex. -/
lemma coneSimplex_face_one (σ : SingularSimplex Z 0) :
    (coneSimplex hC e b σ).face 1 = ContinuousMap.const _ b := by
  refine ContinuousMap.ext fun s ↦ e.injective (Subtype.ext ?_)
  show (e (coneSimplex hC e b σ (stdSimplex.map (Fin.succAbove 1) s)) : E) = _
  have h0 : stdSimplex.map (Fin.succAbove (1 : Fin 2)) s 0 = 1 := by
    conv_lhs => rw [show (0 : Fin 2) = Fin.succAbove (1 : Fin 2) (0 : Fin 1) from rfl]
    rw [stdSimplex_map_apply_of_injective Fin.succAbove_right_injective]
    exact (Fintype.sum_unique (fun i : Fin 1 ↦ s i)).symm.trans (stdSimplex.sum_eq_one s)
  rw [coe_coneSimplex, h0]
  simp

/-- The first edge of a cone is the segment from the apex to the first vertex. -/
lemma coneSimplex_comp_edge (σ : SingularSimplex Z k) :
    (coneSimplex hC e b σ).comp (affineSimplex ![simplexVertex 0, simplexVertex 1]) =
      coneSimplex hC e b (ContinuousMap.const _ (σ (simplexVertex 0))) := by
  refine ContinuousMap.ext fun t ↦ e.injective (Subtype.ext ?_)
  show (e (coneSimplex hC e b σ (affineSimplex _ t)) : E) = _
  have hv : (![simplexVertex 0, simplexVertex 1] : Fin 2 → ClosedSimplex (k + 1)) =
      simplexVertex ∘ ![0, 1] := by
    ext i : 1; fin_cases i <;> rfl
  rw [hv, ← map_eq_affineSimplex]
  have hinj : Function.Injective (![0, 1] : Fin 2 → Fin (k + 2)) := by
    intro x y h; fin_cases x <;> fin_cases y <;> first | rfl | simp at h
  have h0 : stdSimplex.map (![0, 1] : Fin 2 → Fin (k + 2)) t 0 = t 0 :=
    stdSimplex_map_apply_of_injective hinj t 0
  rw [coe_coneSimplex, coe_coneSimplex, h0]
  by_cases ht : t 0 < 1
  · congr 2
    show (e (σ _) : E) = e (σ (simplexVertex 0))
    congr 3
    refine Subtype.ext (funext fun j ↦ ?_)
    show tailPoint _ j = simplexVertex 0 j
    rw [tailPoint_of_lt (h0.trans_lt ht), h0]
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨l, rfl⟩
    · rw [show ((0 : Fin (k + 1)).succ) = (![0, 1] : Fin 2 → Fin (k + 2)) 1 from rfl,
        stdSimplex_map_apply_of_injective hinj t 1]
      have := stdSimplex.add_eq_one t
      rw [show t 1 = 1 - t 0 by linarith, div_self (by linarith)]
      simp [simplexVertex]
    · rw [stdSimplex_map_apply_of_notMem _ fun i h ↦ ?_, zero_div]
      · simp [simplexVertex, Fin.succ_ne_zero]
      · fin_cases i <;> simp [Fin.ext_iff] at h
  · rw [show t 0 = 1 from le_antisymm (stdSimplex.le_one t 0) (not_lt.1 ht)]
    simp

/-- A cone starts at its apex. -/
lemma coneSimplex_vertex_zero (σ : SingularSimplex Z k) :
    coneSimplex hC e b σ (simplexVertex 0) = b := by
  refine e.injective (Subtype.ext ?_)
  rw [coe_coneSimplex]
  simp [simplexVertex]

/-- The second vertex of a cone is the first vertex of its base. -/
lemma coneSimplex_vertex_one (σ : SingularSimplex Z k) :
    coneSimplex hC e b σ (simplexVertex 1) = σ (simplexVertex 0) := by
  have h := DFunLike.congr_fun (coneSimplex_face_zero hC e b σ) (simplexVertex 0)
  rw [← h]
  exact (congrArg (coneSimplex hC e b σ) (stdSimplex.map_vertex (Fin.succAbove 0) 0)).symm

end Cone

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R]

/-- A potential of a twist on a set: a unit at each point whose ratios are the units of the
paths in the set. -/
def EdgeTwist.IsPotential (θ : EdgeTwist X R) (A : Set X) (w : X → Rˣ) : Prop :=
  ∀ γ : SingularSimplex X 1, range γ ⊆ A →
    θ.val γ = w (γ (simplexVertex 0)) / w (γ (simplexVertex 1))

/-- The weighted number of points of a chain of points. -/
def weightSum (w : X → Rˣ) : TwistedChains X R 0 →ₗ[R] R :=
  linearCombination R fun σ ↦ (w (σ (simplexVertex 0)) : R)

namespace EdgeTwist

variable (θ : EdgeTwist X R)

/-- The unit of an edge of a simplex, in a potential. -/
lemma IsPotential.height_eq {θ : EdgeTwist X R} {A : Set X} {w : X → Rˣ}
    (hw : θ.IsPotential A w) {σ : SingularSimplex X n} (hσ : range σ ⊆ A) (p : ClosedSimplex n) :
    θ.height σ p = w (σ (simplexVertex 0)) / w (σ p) := by
  rw [height, segment, hw _ ((range_comp_subset_range _ σ).trans hσ)]
  simp only [ContinuousMap.comp_apply, affineSimplex_vertex]
  rfl

/-- The height of the vertex `1` of a path is the unit of the path. -/
lemma height_vertex_one (σ : SingularSimplex X 1) :
    θ.height σ (simplexVertex 1) = θ.val σ := by
  refine congrArg θ.val (ContinuousMap.ext fun u ↦ congrArg σ ?_)
  rw [show (![simplexVertex 0, simplexVertex 1] : Fin 2 → ClosedSimplex 1) = simplexVertex by
    ext i : 1; fin_cases i <;> rfl, affineSimplex_simplexVertex]

/-- The boundary of a path. -/
lemma boundary_single_one (σ : SingularSimplex X 1) :
    θ.boundary 0 (single σ 1) =
      (θ.height σ (simplexVertex 1) : R) • single (σ.face 0) 1 - single (σ.face 1) 1 := by
  rw [boundary, linearCombination_single, one_smul]
  show ∑ i : Fin 2, _ = _
  rw [Fin.sum_univ_two, show (0 : Fin 2).succAbove (0 : Fin 1) = 1 from rfl,
    show (1 : Fin 2).succAbove (0 : Fin 1) = 0 from rfl, height_zero]
  simp [sub_eq_add_neg]

/-- The boundary of a path, in terms of its unit and its ends. -/
lemma boundary_single_ends (σ : SingularSimplex X 1) :
    θ.boundary 0 (single σ 1) =
      (θ.val σ : R) • single (ContinuousMap.const _ (σ (simplexVertex 1))) 1 -
        single (ContinuousMap.const _ (σ (simplexVertex 0))) 1 := by
  rw [boundary_single_one, height_vertex_one, face_eq_const, face_eq_const]
  rfl

/-- The weighted number of points of a boundary vanishes. -/
lemma IsPotential.weightSum_boundary {θ : EdgeTwist X R} {A : Set X} {w : X → Rˣ}
    (hw : θ.IsPotential A w) {c : TwistedChains X R 1} (hc : c ∈ twistedWithin R A 1) :
    weightSum w (θ.boundary 0 c) = 0 := by
  rw [← sum_single c, Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_eq_zero fun σ hσ ↦ ?_
  rw [← smul_single_one, map_smul, map_smul]
  refine smul_eq_zero_of_right _ ?_
  have hv : ∀ i : Fin 2, σ.face i (simplexVertex 0) = σ (simplexVertex (i.succAbove 0)) :=
    fun i ↦ congrArg σ (stdSimplex.map_vertex _ _)
  rw [θ.boundary_single_one, map_sub, map_smul]
  simp only [weightSum, linearCombination_single, hv, hw.height_eq (hc hσ), smul_eq_mul]
  rw [show (0 : Fin 2).succAbove (0 : Fin 1) = 1 from rfl,
    show (1 : Fin 2).succAbove (0 : Fin 1) = 0 from rfl, one_mul, one_mul, ← Units.val_mul,
    div_mul_cancel, sub_self]

section ConvexSpace

variable {Z : Type} [TopologicalSpace Z] (η : EdgeTwist Z R) {C : Set (Fin n → ℝ)}
  (hC : Convex ℝ C) (e : Z ≃ₜ C) (b : Z)

/-- The potential of a twist on a space with convex coordinates. -/
def conePotential (p : Z) : Rˣ :=
  (η.val (coneSimplex hC e b (ContinuousMap.const _ p)))⁻¹

lemma isPotential_conePotential : η.IsPotential univ (η.conePotential hC e b) := by
  intro γ _
  have h := η.val_face_one (coneSimplex hC e b γ)
  rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl, show (2 : Fin 3) = (1 : Fin 2).succ from rfl,
    coneSimplex_face_succ, coneSimplex_face_succ, coneSimplex_face_zero] at h
  have hf : ∀ i : Fin 2, γ.face i = ContinuousMap.const _ (γ (simplexVertex (i.succAbove 0))) :=
    fun i ↦ by
      ext u
      obtain rfl : u = simplexVertex 0 := @Subsingleton.elim (stdSimplex ℝ (Fin 1)) _ _ _
      exact congrArg γ (stdSimplex.map_vertex _ _)
  rw [hf, hf, show (0 : Fin 2).succAbove (0 : Fin 1) = 1 from rfl,
    show (1 : Fin 2).succAbove (0 : Fin 1) = 0 from rfl] at h
  rw [conePotential, conePotential, inv_div_inv, h, mul_div_cancel_left]

/-- The cone contraction of twisted chains. -/
def coneHomotopy (k : ℕ) : TwistedChains Z R k →ₗ[R] TwistedChains Z R (k + 1) :=
  linearCombination R fun σ ↦
    (η.conePotential hC e b (σ (simplexVertex 0)) : R) • single (coneSimplex hC e b σ) 1

lemma height_cone_one (σ : SingularSimplex Z k) :
    η.height (coneSimplex hC e b σ) (simplexVertex 1) =
      (η.conePotential hC e b (σ (simplexVertex 0)))⁻¹ := by
  rw [height, segment, coneSimplex_comp_edge, conePotential, inv_inv]

/-- The contraction joins the identity to zero in positive degrees. -/
lemma boundary_coneHomotopy (c : TwistedChains Z R (k + 1)) :
    η.boundary (k + 1) (η.coneHomotopy hC e b (k + 1) c) +
      η.coneHomotopy hC e b k (η.boundary k c) = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add]; rw [add_add_add_comm, hx, hy]
  | single σ a =>
    rw [← smul_single_one σ a]
    simp only [map_smul, ← smul_add]
    congr 1
    have hw := η.isPotential_conePotential hC e b
    simp only [coneHomotopy, boundary, linearCombination_single, map_sum, map_smul,
      Finset.smul_sum, smul_smul]
    rw [Fin.sum_univ_succ, add_assoc, ← Finset.sum_add_distrib]
    rw [Finset.sum_eq_zero, add_zero]
    · simp [coneSimplex_face_zero, height_cone_one]
    intro i _
    rw [coneSimplex_face_succ, ← add_smul,
      show i.succ.succAbove (0 : Fin (k + 2)) = 0 from Fin.succ_succAbove_zero i, height_zero,
      show (σ.face i) (simplexVertex 0) = σ (simplexVertex (i.succAbove 0)) from
        congrArg σ (stdSimplex.map_vertex _ _),
      hw.height_eq (subset_univ _), Fin.val_succ, pow_succ, Units.val_one]
    convert zero_smul R _
    simp only [one_mul, mul_one]
    rw [mul_assoc ((-1 : R) ^ _), ← Units.val_mul, div_mul_cancel]
    ring

/-- A chain of points differs by a boundary from its weight at the apex. -/
lemma boundary_coneHomotopy_zero (c : TwistedChains Z R 0) :
    η.boundary 0 (η.coneHomotopy hC e b 0 c) =
      c - weightSum (η.conePotential hC e b) c • single (ContinuousMap.const _ b) 1 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, add_smul]; abel
  | single σ a =>
    rw [← smul_single_one σ a]
    simp only [map_smul, smul_assoc, ← smul_sub]
    congr 1
    simp only [coneHomotopy, weightSum, linearCombination_single, one_smul, map_smul,
      boundary_single_one, coneSimplex_face_zero, coneSimplex_face_one, height_cone_one, smul_sub,
      smul_smul, one_mul, Units.mul_inv]

end ConvexSpace

variable {θ} {A : Set X}

/-- On a convex piece there is a potential such that cycles of positive degree bound and so do the
chains of points of weight zero. -/
theorem exists_potential_of_isConvexPiece (hA : IsConvexPiece A) :
    ∃ w : X → Rˣ, θ.IsPotential A w ∧
      (∀ k, ∀ z ∈ twistedWithin R A (k + 1), θ.boundary k z = 0 →
        ∃ c ∈ twistedWithin R A (k + 2), θ.boundary (k + 1) c = z) ∧
      ∀ z ∈ twistedWithin R A 0, weightSum w z = 0 →
        ∃ c ∈ twistedWithin R A 1, θ.boundary 0 c = z := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hne
  · have h0 : ∀ m, ∀ z ∈ twistedWithin R (∅ : Set X) m, z = 0 := fun m z hz ↦
      support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun σ hσ ↦
        (range_nonempty σ).ne_empty (subset_empty_iff.1 (hz hσ)))
    exact ⟨fun _ ↦ 1, fun γ hγ ↦ absurd (subset_empty_iff.1 hγ) (range_nonempty γ).ne_empty,
      fun k z hz _ ↦ ⟨0, zero_mem _, by simp [h0 _ z hz]⟩,
      fun z hz _ ↦ ⟨0, zero_mem _, by simp [h0 _ z hz]⟩⟩
  · obtain ⟨n, C, hC, ⟨e⟩⟩ := hA
    set η := θ.comap (subtypeInclusion A)
    let b : A := ⟨_, hne.some_mem⟩
    let w : X → Rˣ := fun p ↦ if h : p ∈ A then η.conePotential hC e b ⟨p, h⟩ else 1
    have hw : ∀ p : A, w p = η.conePotential hC e b p := fun p ↦ dif_pos p.2
    have hmem : ∀ {m} (c : TwistedChains A R m),
        pushTwisted R (subtypeInclusion A) m c ∈ twistedWithin R A m := fun c ↦
      pushTwisted_mem_within _ (A := univ) (fun x _ ↦ x.2) (by rw [twistedWithin_univ]; trivial)
    refine ⟨w, fun γ hγ ↦ ?_, fun k z hz hdz ↦ ?_, fun z hz hsum ↦ ?_⟩
    · let γ' : SingularSimplex A 1 := ⟨fun t ↦ ⟨γ t, hγ ⟨t, rfl⟩⟩, by fun_prop⟩
      rw [show θ.val γ = η.val γ' from rfl,
        η.isPotential_conePotential hC e b γ' (subset_univ _), ← hw, ← hw]
      rfl
    · obtain ⟨z', rfl⟩ := exists_pushTwisted_eq hz
      rw [← boundary_pushTwisted, map_eq_zero_iff _ (pushTwisted_subtype_injective A)] at hdz
      refine ⟨_, hmem (η.coneHomotopy hC e b (k + 1) z'), ?_⟩
      have h := η.boundary_coneHomotopy hC e b z'
      rw [show η.boundary k z' = 0 from hdz, map_zero, add_zero] at h
      rw [← boundary_pushTwisted, h]
    · obtain ⟨z', rfl⟩ := exists_pushTwisted_eq hz
      refine ⟨_, hmem (η.coneHomotopy hC e b 0 z'), ?_⟩
      have hs : weightSum (η.conePotential hC e b) z' = 0 := by
        rw [← hsum]
        simp only [weightSum, pushTwisted, lmapDomain_apply, linearCombination_mapDomain]
        congr 2
        funext σ
        exact congrArg Units.val (hw _).symm
      rw [← boundary_pushTwisted, η.boundary_coneHomotopy_zero hC e b, hs, zero_smul, sub_zero]

/-- Two potentials on a convex piece are proportional. -/
theorem IsPotential.div_eq (hA : IsConvexPiece A) {w w' : X → Rˣ} (hw : θ.IsPotential A w)
    (hw' : θ.IsPotential A w') {p q : X} (hp : p ∈ A) (hq : q ∈ A) : w p / w' p = w q / w' q := by
  obtain ⟨n, C, hC, ⟨e⟩⟩ := hA
  let γ : SingularSimplex X 1 :=
    (subtypeInclusion A).comp (coneSimplex hC e ⟨p, hp⟩ (ContinuousMap.const _ ⟨q, hq⟩))
  have h0 : γ (simplexVertex 0) = p :=
    congrArg Subtype.val (coneSimplex_vertex_zero hC e ⟨p, hp⟩ _)
  have h1 : γ (simplexVertex 1) = q :=
    congrArg Subtype.val (coneSimplex_vertex_one hC e ⟨p, hp⟩ _)
  have hr : range γ ⊆ A := by rintro _ ⟨t, rfl⟩; exact Subtype.property _
  have h := (hw γ hr).symm.trans (hw' γ hr)
  rw [h0, h1] at h
  rw [div_eq_div_iff_mul_eq_mul] at h ⊢
  rw [h, mul_comm]

/-- The twisted homology of a convex piece is finitely generated. -/
theorem finite_homology_of_isConvexPiece [IsNoetherianRing R] (hA : IsConvexPiece A) :
    ∀ k, Module.Finite R (θ.Homology A k) := by
  obtain ⟨w, hw, hpos, hzero⟩ := exists_potential_of_isConvexPiece (θ := θ) hA
  rintro (_ | k)
  · let f : θ.Homology A 0 →ₗ[R] R := Submodule.liftQ _
      (weightSum w ∘ₗ (relCycles θ.boundary (twistedWithin R A) (fun _ ↦ ⊥) 0).subtype) (by
        intro z hz
        have hz' : relClass θ.boundary (twistedWithin R A) (fun _ ↦ ⊥) 0 z = 0 :=
          (Submodule.Quotient.mk_eq_zero _).2 hz
        obtain ⟨c, hc, h⟩ := relClass_eq_zero.1 hz'
        rw [Submodule.mem_bot, sub_eq_zero] at h
        show weightSum w _ = 0
        rw [Submodule.subtype_apply, h]
        exact hw.weightSum_boundary hc)
    have : IsNoetherian R (θ.Homology A 0) := isNoetherian_of_injective f <| by
      refine (injective_iff_map_eq_zero _).2 fun a ha ↦ ?_
      obtain ⟨⟨z, hz⟩, rfl⟩ := relClass_surjective a
      obtain ⟨c, hc, h⟩ := hzero z hz ha
      exact relClass_eq_zero.2 ⟨c, hc, by simp [h]⟩
    infer_instance
  · have : Subsingleton (θ.Homology A (k + 1)) := subsingleton_of_forall_eq 0 fun a ↦ by
      obtain ⟨⟨z, hz⟩, rfl⟩ := relClass_surjective a
      obtain ⟨c, hc, h⟩ := hpos k z hz.1 ((Submodule.mem_bot R).1 hz.2)
      exact relClass_eq_zero.2 ⟨c, hc, by simp [h]⟩
    infer_instance

end EdgeTwist

end Canon
