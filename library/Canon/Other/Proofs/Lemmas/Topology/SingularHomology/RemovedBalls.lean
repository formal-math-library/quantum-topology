import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerAdditivity
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.ModTwo
import Canon.Other.Proofs.Lemmas.Topology.SphereConnectivity

/-!
# First homology across a sphere of dimension two

A round shell in three-space is a sphere up to homotopy, so it has no first homology. Hence
taking a closed ball out of a chart keeps the rank of the first homology, and an open cover by two
pieces that meet in shells adds the ranks, with one more for every further shell.

## Main results

* `Canon.subsingleton_reducedHomology_shell`
* `Canon.rank_reducedHomology_one_eq_add`, `Canon.rank_reducedHomology_one_eq_add_add`
* `Canon.rank_reducedHomology_one_compl_closedBall`,
  `Canon.subsingleton_reducedHomology_zero_compl_closedBall`
* `Canon.nonempty_reducedHomology_zero_equiv_int`
-/

noncomputable section

open Set Function Metric Topology

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

/-! ### Degree zero -/

/-- A path connected space has no reduced homology in degree zero. -/
theorem subsingleton_reducedHomology_zero [PathConnectedSpace X] :
    Subsingleton (ReducedHomology X 0) := by
  refine subsingleton_of_forall_eq 0 fun a ↦ ?_
  obtain ⟨z, rfl⟩ := reducedClass_surjective a
  exact reducedClass_eq_zero.2 (exists_boundary_eq_of_chainAugmentation_eq_zero z.2)

/-- Maps that are pointwise joined agree on reduced homology of degree zero. -/
theorem reducedMap_zero_eq_of_joined {f g : C(X, Y)} (h : ∀ p, Joined (f p) (g p)) :
    reducedMap f 0 = reducedMap g 0 := by
  refine AddMonoidHom.ext fun a ↦ ?_
  obtain ⟨z, rfl⟩ := reducedClass_surjective a
  obtain ⟨w, hw⟩ : ∃ w, singularBoundary Y 0 w = pushChain g 0 z.1 - pushChain f 0 z.1 := by
    refine chainsOf_le (H := (singularBoundary Y 0).range.comap (pushChain g 0 - pushChain f 0))
      (fun σ _ ↦ ?_) (by rw [chainsOf_true]; exact AddSubgroup.mem_top z.1)
    obtain ⟨γ⟩ := h (σ (stdSimplex.vertex 0))
    refine ⟨(pathSimplex γ.toContinuousMap).toChain, ?_⟩
    rw [singularBoundary_pathSimplex, AddMonoidHom.sub_apply, pushChain_toChain, pushChain_toChain]
    congr 2
    · exact ContinuousMap.ext fun t ↦ γ.target.trans
        (congrArg (fun t ↦ g (σ t)) (Subsingleton.elim _ t))
    · exact ContinuousMap.ext fun t ↦ γ.source.trans
        (congrArg (fun t ↦ f (σ t)) (Subsingleton.elim _ t))
  exact (reducedClass_eq_of_sub_eq (a := reducedCyclesMap g 0 z) (b := reducedCyclesMap f 0 z)
    hw).symm

/-- An empty space has no reduced homology. -/
theorem subsingleton_reducedHomology_of_isEmpty [IsEmpty X] :
    Subsingleton (ReducedHomology X n) := by
  refine subsingleton_of_forall_eq 0 fun a ↦ ?_
  rw [← reducedMap_id a]
  obtain ⟨z, rfl⟩ := reducedClass_surjective a
  have h0 : pushChain (ContinuousMap.id X) n z.1 = 0 := DFunLike.congr_fun
    (singularChains_addHom_ext (f := pushChain (ContinuousMap.id X) n) (g := 0)
      fun σ ↦ isEmptyElim (σ (stdSimplex.vertex 0))) z.1
  rw [reducedMap_reducedClass,
    show reducedCyclesMap (ContinuousMap.id X) n z = 0 from Subtype.ext h0, map_zero]

/-- Two path connected pieces give a reduced homology of rank one in degree zero. -/
theorem nonempty_reducedHomology_zero_equiv_int (c : C(X, Bool)) (s : Bool → X)
    (hs : ∀ b, c (s b) = b) (hj : ∀ p, Joined p (s (c p))) :
    Nonempty (ReducedHomology X 0 ≃+ ℤ) := by
  let t : C(Bool, X) := ⟨s, continuous_of_discreteTopology⟩
  have hl : ∀ a, reducedMap t 0 (reducedMap c 0 a) = a := fun a ↦ by
    rw [← reducedMap_comp, reducedMap_zero_eq_of_joined (f := t.comp c) (g := ContinuousMap.id X)
      fun p ↦ (hj p).symm, reducedMap_id]
  have hr : ∀ a, reducedMap c 0 (reducedMap t 0 a) = a := fun a ↦ by
    rw [← reducedMap_comp, show c.comp t = ContinuousMap.id Bool from ContinuousMap.ext hs,
      reducedMap_id]
  let e : ReducedHomology X 0 ≃+ ReducedHomology Bool 0 :=
    { reducedMap c 0 with invFun := reducedMap t 0, left_inv := hl, right_inv := hr }
  exact ((reducedHomology_two_points (X := Bool) (p := true) (q := false) (by decide)
    (by decide)).1).map e.trans

/-! ### Ranks along a cover -/

section Cover

variable {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hc : U ∪ V = univ)
include hU hV hc

/-- Two open pieces meeting in a connected set without first homology add the ranks of their first
homology. -/
theorem rank_reducedHomology_one_eq_add [Subsingleton (ReducedHomology ↥(U ∩ V) 1)]
    [Subsingleton (ReducedHomology ↥(U ∩ V) 0)] :
    Module.rank ℤ (ReducedHomology X 1) =
      Module.rank ℤ (ReducedHomology U 1) + Module.rank ℤ (ReducedHomology V 1) := by
  have hb : Bijective (coverSum U V 1) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun p hp ↦ ?_, fun x ↦ ?_⟩
    · obtain ⟨y, rfl⟩ := (exact_coverInclusion_coverSum hU hV hc 1 p).1 hp
      rw [Subsingleton.elim y 0, map_zero]
    · exact (exact_coverSum_connectingMap hU hV hc 0 x).1 (Subsingleton.elim _ 0)
  rw [← (AddEquiv.ofBijective _ hb).toIntLinearEquiv.rank_eq, rank_prod_int]

/-- Two connected open pieces meeting in a set without first homology add the ranks of their first
homology and the rank of the reduced homology of degree zero of the intersection. -/
theorem rank_reducedHomology_one_eq_add_add [Subsingleton (ReducedHomology ↥(U ∩ V) 1)]
    [Subsingleton (ReducedHomology U 0)] [Subsingleton (ReducedHomology V 0)] :
    Module.rank ℤ (ReducedHomology X 1) =
      Module.rank ℤ (ReducedHomology U 1) + Module.rank ℤ (ReducedHomology V 1) +
        Module.rank ℤ (ReducedHomology ↥(U ∩ V) 0) := by
  have hinj : Injective (coverSum U V 1) := (injective_iff_map_eq_zero _).2 fun p hp ↦ by
    obtain ⟨y, rfl⟩ := (exact_coverInclusion_coverSum hU hV hc 1 p).1 hp
    rw [Subsingleton.elim y 0, map_zero]
  set f := connectingMap hU hV hc 0 with hf
  have hsurj : f.toIntLinearMap.range = ⊤ := LinearMap.range_eq_top.2 fun y ↦
    (exact_connectingMap_coverInclusion hU hV hc 0 y).1 (Subsingleton.elim _ 0)
  have hker : f.toIntLinearMap.ker = (coverSum U V 1).toIntLinearMap.range := SetLike.ext fun x ↦
    exact_coverSum_connectingMap hU hV hc 0 x
  rw [rank_eq_rank_range_add_rank_ker f, hsurj, rank_top, hker,
    ← (LinearEquiv.ofInjective (coverSum U V 1).toIntLinearMap hinj).rank_eq, rank_prod_int,
    add_comm]

/-- A piece beside a connected one has no reduced homology of degree zero in a connected space, if
their intersection has none. -/
theorem subsingleton_reducedHomology_zero_left [Subsingleton (ReducedHomology ↥(U ∩ V) 0)]
    [Subsingleton (ReducedHomology X 0)] : Subsingleton (ReducedHomology U 0) := by
  refine subsingleton_of_forall_eq 0 fun u ↦ ?_
  obtain ⟨y, hy⟩ := (exact_coverInclusion_coverSum hU hV hc 0 (u, 0)).1 (Subsingleton.elim _ 0)
  rw [Subsingleton.elim y 0, map_zero] at hy
  exact (Prod.ext_iff.1 hy).1.symm

end Cover

/-! ### Shells -/

/-- The open round shell between the radii `a` and `b`. -/
def roundShell (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) := {v | a < ‖v‖ ∧ ‖v‖ < b}

private def shellToSphere {a b : ℝ} (ha : 0 ≤ a) : C(roundShell a b, sphere (0 : E3) 1) :=
  ⟨fun v ↦ ⟨‖(v : E3)‖⁻¹ • (v : E3), by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (ha.trans_lt v.2.1).ne']⟩,
    ((continuous_subtype_val.norm.inv₀ fun v ↦ (ha.trans_lt v.2.1).ne').smul
      continuous_subtype_val).subtype_mk _⟩

private def sphereToShell {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    C(sphere (0 : E3) 1, roundShell a b) :=
  ⟨fun u ↦ ⟨((a + b) / 2) • (u : E3), by
      show a < ‖_‖ ∧ ‖_‖ < b
      rw [norm_smul, mem_sphere_zero_iff_norm.1 u.2, mul_one,
        Real.norm_of_nonneg (by linarith : 0 ≤ (a + b) / 2)]
      constructor <;> linarith⟩, Continuous.subtype_mk (by fun_prop) _⟩

private theorem shellToSphere_comp {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    (shellToSphere ha).comp (sphereToShell ha hab) = ContinuousMap.id _ := by
  refine ContinuousMap.ext fun u ↦ Subtype.ext ?_
  show ‖((a + b) / 2) • (u : E3)‖⁻¹ • ((a + b) / 2) • (u : E3) = u
  rw [norm_smul, mem_sphere_zero_iff_norm.1 u.2, mul_one,
    Real.norm_of_nonneg (by linarith : 0 ≤ (a + b) / 2), smul_smul,
    inv_mul_cancel₀ (by linarith : (a + b) / 2 ≠ 0), one_smul]

/-- A round shell is homotopy equivalent to the sphere. -/
def roundShellHomotopyEquiv {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ContinuousMap.HomotopyEquiv (roundShell a b) (sphere (0 : E3) 1) where
  toFun := shellToSphere ha
  invFun := sphereToShell ha hab
  left_inv := ⟨{
    toFun := fun p ↦ ⟨((1 - (p.1 : ℝ)) * ((a + b) / 2 / ‖(p.2 : E3)‖) + p.1) • (p.2 : E3), by
      have hv : 0 < ‖(p.2 : E3)‖ := ha.trans_lt p.2.2.1
      have hs := p.1.2.1
      have hs' := p.1.2.2
      have h0 : 0 ≤ (1 - (p.1 : ℝ)) * ((a + b) / 2 / ‖(p.2 : E3)‖) + p.1 :=
        add_nonneg (mul_nonneg (by linarith) (div_nonneg (by linarith) hv.le)) hs
      show a < ‖_‖ ∧ ‖_‖ < b
      rw [norm_smul, Real.norm_of_nonneg h0, add_mul, mul_assoc, div_mul_cancel₀ _ hv.ne']
      constructor <;> nlinarith [p.2.2.1, p.2.2.2]⟩
    continuous_toFun := by
      have h1 : Continuous fun p : unitInterval × roundShell a b ↦ ‖(p.2 : E3)‖ := by fun_prop
      have h2 : Continuous fun p : unitInterval × roundShell a b ↦
          ((1 - (p.1 : ℝ)) * ((a + b) / 2 / ‖(p.2 : E3)‖) + p.1) :=
        (Continuous.mul (by fun_prop)
          (continuous_const.div h1 fun p ↦ (ha.trans_lt p.2.2.1).ne')).add (by fun_prop)
      exact (h2.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _
    map_zero_left := fun v ↦ Subtype.ext (by
      show ((1 - (0 : ℝ)) * ((a + b) / 2 / ‖(v : E3)‖) + 0) • (v : E3) =
        ((a + b) / 2) • ‖(v : E3)‖⁻¹ • (v : E3)
      rw [sub_zero, one_mul, add_zero, smul_smul, div_eq_mul_inv ((a + b) / 2)])
    map_one_left := fun v ↦ Subtype.ext (by
      show ((1 - (1 : ℝ)) * ((a + b) / 2 / ‖(v : E3)‖) + 1) • (v : E3) = v
      rw [sub_self, zero_mul, zero_add, one_smul]) }⟩
  right_inv := by rw [shellToSphere_comp ha hab]

/-- A round shell has no reduced homology in degrees zero and one. -/
theorem subsingleton_reducedHomology_shell {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {k : ℕ}
    (hk : k ≠ 2) : Subsingleton (ReducedHomology (roundShell a b) k) := by
  have := (reducedHomology_sphere 2 E3 (by simp)).2 k hk
  exact (reducedEquivOfHomotopyEquiv (roundShellHomotopyEquiv ha hab) k).injective.subsingleton

/-- A round shell is path connected. -/
theorem isPathConnected_roundShell {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    IsPathConnected (roundShell a b) := by
  have hs : IsPathConnected (sphere (0 : E3) 1) :=
    isPathConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one
  have hi : IsPathConnected (Ioo a b) := (convex_Ioo a b).isPathConnected (nonempty_Ioo.2 hab)
  convert (hs.prod hi).image (f := fun p : E3 × ℝ ↦ p.2 • p.1) (by fun_prop) using 1
  ext v
  refine ⟨fun hv ↦ ⟨(‖v‖⁻¹ • v, ‖v‖), ⟨?_, hv⟩, ?_⟩, ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (ha.trans_lt hv.1).ne']
  · simp [smul_smul, (ha.trans_lt hv.1).ne']
  · rintro ⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩
    show a < ‖t • u‖ ∧ ‖t • u‖ < b
    rw [norm_smul, mem_sphere_zero_iff_norm.1 hu, mul_one,
      Real.norm_of_nonneg (ha.trans ht.1.le)]
    exact ht

/-! ### Taking a closed ball out of a chart -/

section Ball

variable {R : ℝ} {ψ : ↥(ball (0 : EuclideanSpace ℝ (Fin 3)) R) → X} (hψ : IsOpenEmbedding ψ)
  [T2Space X] {a : ℝ} (ha : 0 ≤ a) (haR : a < R)
include hψ ha haR

omit ha in
private lemma isOpen_compl_image :
    IsOpen (ψ '' {v | ‖(v : E3)‖ ≤ a})ᶜ := by
  refine (IsCompact.image ?_ hψ.continuous).isClosed.isOpen_compl
  rw [IsEmbedding.subtypeVal.isCompact_iff]
  refine (congrArg IsCompact ?_).mpr (isCompact_closedBall (0 : E3) a)
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact mem_closedBall_zero_iff.2 hw
  · intro hv
    rw [mem_closedBall_zero_iff] at hv
    exact mem_image_of_mem Subtype.val
      (show (⟨v, mem_ball_zero_iff.2 (hv.trans_lt haR)⟩ : ↥(ball (0 : E3) R)) ∈
        {w : ↥(ball (0 : E3) R) | ‖(w : E3)‖ ≤ a} from hv)

omit hψ [T2Space X] ha haR [TopologicalSpace X] in
private lemma compl_image_union_range :
    (ψ '' {v | ‖(v : E3)‖ ≤ a})ᶜ ∪ range ψ = univ :=
  eq_univ_of_forall fun x ↦ (em (x ∈ range ψ)).elim Or.inr fun h ↦
    Or.inl fun ⟨v, _, hv⟩ ↦ h ⟨v, hv⟩

private def capHomeomorph :
    roundShell a R ≃ₜ ↥((ψ '' {v | ‖(v : E3)‖ ≤ a})ᶜ ∩ range ψ) :=
  let j : roundShell a R → X := fun v ↦ ψ ⟨v.1, mem_ball_zero_iff.2 v.2.2⟩
  have hj : IsEmbedding j :=
    hψ.isEmbedding.comp (IsEmbedding.subtypeVal.codRestrict _ _)
  hj.toHomeomorph.trans (Homeomorph.setCongr (Subset.antisymm
    (range_subset_iff.2 fun v ↦ ⟨fun ⟨w, hw, e⟩ ↦ by
      obtain rfl := hψ.injective e
      exact absurd hw (not_le.2 v.2.1), mem_range_self _⟩)
    fun x ⟨hx, w, hw⟩ ↦ ⟨⟨w.1, lt_of_not_ge fun h ↦ hx ⟨w, h, hw⟩,
      mem_ball_zero_iff.1 w.2⟩, hw⟩))

/-- Taking a closed ball out of a chart keeps the rank of the first homology. -/
theorem rank_reducedHomology_one_compl_closedBall :
    Module.rank ℤ (ReducedHomology ↥(ψ '' {v | ‖(v : E3)‖ ≤ a})ᶜ 1) =
      Module.rank ℤ (ReducedHomology X 1) := by
  have hs : ∀ k, k ≠ 2 → Subsingleton
      (ReducedHomology ↥((ψ '' {v | ‖(v : E3)‖ ≤ a})ᶜ ∩ range ψ) k) := fun k hk ↦
    have := subsingleton_reducedHomology_shell ha haR hk
    (reducedEquivOfHomotopyEquiv
      (capHomeomorph hψ (a := a)).toHomotopyEquiv k).symm.injective.subsingleton
  have := hs 1 (by norm_num)
  have := hs 0 (by norm_num)
  have : ContractibleSpace ↥(ball (0 : E3) R) :=
    (convex_ball _ _).contractibleSpace (nonempty_ball.2 (ha.trans_lt haR))
  have : ContractibleSpace ↥(range ψ) := hψ.isEmbedding.toHomeomorph.symm.contractibleSpace
  have := subsingleton_reducedHomology_of_contractible (X := ↥(range ψ)) (n := 1)
  rw [rank_reducedHomology_one_eq_add (isOpen_compl_image hψ haR) hψ.isOpen_range
    (compl_image_union_range),
    rank_subsingleton' ℤ (ReducedHomology ↥(range ψ) 1), add_zero]

/-- Taking a closed ball out of a chart of a connected space leaves no reduced homology of degree
zero. -/
theorem subsingleton_reducedHomology_zero_compl_closedBall [Subsingleton (ReducedHomology X 0)] :
    Subsingleton (ReducedHomology ↥(ψ '' {v | ‖(v : E3)‖ ≤ a})ᶜ 0) := by
  have := subsingleton_reducedHomology_shell ha haR (k := 0) (by norm_num)
  have : Subsingleton (ReducedHomology ↥((ψ '' {v | ‖(v : E3)‖ ≤ a})ᶜ ∩ range ψ) 0) :=
    (reducedEquivOfHomotopyEquiv
      (capHomeomorph hψ (a := a)).toHomotopyEquiv 0).symm.injective.subsingleton
  exact subsingleton_reducedHomology_zero_left (isOpen_compl_image hψ haR) hψ.isOpen_range
    (compl_image_union_range)

end Ball

end Canon

end
