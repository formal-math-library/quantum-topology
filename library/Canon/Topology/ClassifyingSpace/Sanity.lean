import Canon.Lemmas.Topology.ClassifyingSpacePoints
import Canon.Lemmas.Topology.UniversalSpaceContractible
import Canon.Topology.ClassifyingSpace
import Mathlib.Topology.Instances.Int

/-!
# Tests for the classifying space of a topological group
-/

namespace ClassifyingSpace

universe u

open TopologicalSpace Topology

variable {G : Type u} [Group G] [TopologicalSpace G]

/-! ### The orbit space of a free action -/

/-- The classifying space is the orbit space of the universal space: two points of `EG` have
the same image in `BG` exactly when a group element carries one to the other. -/
theorem proj_eq_proj_iff (x y : UniversalSpace G) : proj G x = proj G y ↔ ∃ a : G, a • x = y :=
  proj_eq_proj_iff_exists_smul x y

/-- The action is free: the fibres of the projection `EG → BG` are principal homogeneous, two
points of one fibre differ by exactly one group element. -/
theorem existsUnique_smul_eq_of_proj_eq {x y : UniversalSpace G} (h : proj G x = proj G y) :
    ∃! a : G, a • x = y := by
  obtain ⟨a, rfl⟩ := (proj_eq_proj_iff x y).1 h
  refine ⟨a, rfl, fun b hb ↦ ?_⟩
  have h1 : (a⁻¹ * b) • x = x := by rw [mul_smul, hb, inv_smul_smul]
  exact (inv_mul_eq_one.1 ((UniversalSpace.smul_eq_self_iff _ x).1 h1)).symm

/-- `BG` is the quotient of a contractible space by a free action: the universal space `EG` is
contractible, and two points of `EG` over the same point of `BG` differ by exactly one group
element. -/
theorem contractibleSpace_universalSpace :
    ContractibleSpace (UniversalSpace G) ∧
      ∀ x y : UniversalSpace G, proj G x = proj G y → ∃! a : G, a • x = y :=
  ⟨inferInstance, fun _ _ h ↦ existsUnique_smul_eq_of_proj_eq h⟩

/-- Only the identity sends a simplex of `EG` to itself. -/
theorem simplex_smul_eq_iff {n : ℕ} (a : G) (g : Fin (n + 1) → G)
    (x : stdSimplex ℝ (Fin (n + 1))) :
    (a • UniversalSpace.simplex g x = UniversalSpace.simplex g x ↔ a = 1) ∧
      proj G (a • UniversalSpace.simplex g x) = proj G (UniversalSpace.simplex g x) :=
  ⟨UniversalSpace.smul_eq_self_iff a _, (proj_eq_proj_iff _ _).2 ⟨a⁻¹, inv_smul_smul a _⟩⟩

/-- The projection `EG → BG` is an open quotient map: `BG` carries the quotient topology. -/
theorem isOpenQuotientMap_proj [ContinuousMul G] : IsOpenQuotientMap (proj G) :=
  MulAction.isOpenQuotientMap_quotientMk

/-! ### Simplices and the bar notation -/

/-- The group carries the simplex `[g₀, …, gₙ]` of `EG` to `[a g₀, …, a gₙ]`, and the two have
the same image in `BG`. -/
theorem proj_simplex_mul {n : ℕ} (a : G) (g : Fin (n + 1) → G) (x : stdSimplex ℝ (Fin (n + 1))) :
    a • UniversalSpace.simplex g x = UniversalSpace.simplex (fun i ↦ a * g i) x ∧
      proj G (UniversalSpace.simplex (fun i ↦ a * g i) x) = proj G (UniversalSpace.simplex g x) :=
  ⟨rfl, (proj_eq_proj_iff _ _).2
    ⟨a⁻¹, show a⁻¹ • (a • UniversalSpace.simplex g x) = _ from inv_smul_smul a _⟩⟩

/-- Every simplex of `EG` is `g₀ · [e, g₁, g₁ g₂, …, g₁ ⋯ gₙ]`, so its image in `BG` is the bar
simplex `[g₁ | ⋯ | gₙ]` of the successive quotients `gᵢ = hᵢ₋₁⁻¹ hᵢ` of its entries. -/
theorem proj_simplex {n : ℕ} (h : Fin (n + 1) → G) (x : stdSimplex ℝ (Fin (n + 1))) :
    proj G (UniversalSpace.simplex h x) = bar (fun i : Fin n ↦ (h i.castSucc)⁻¹ * h i.succ) x := by
  have e := Fin.partialProd_left_inv h
  refine (proj_eq_proj_iff _ _).2 ⟨(h 0)⁻¹, ?_⟩
  rw [inv_smul_eq_iff]
  exact congrArg (fun k ↦ UniversalSpace.simplex k x) e.symm

/-- Every point of `BG` lies in a bar simplex. -/
theorem exists_bar_eq (p : ClassifyingSpace G) :
    ∃ (n : ℕ) (g : Fin n → G) (x : stdSimplex ℝ (Fin (n + 1))), bar g x = p := by
  obtain ⟨q, rfl⟩ := Quotient.mk_surjective p
  obtain ⟨n, h, x, rfl⟩ := UniversalSpace.exists_mk_eq q
  exact ⟨n, _, x, (proj_simplex h x).symm⟩

/-- `BG` has exactly one vertex: all vertices `[g]` of `EG` have the same image. -/
theorem proj_vertex (g h : G) (x y : stdSimplex ℝ (Fin 1)) :
    proj G (UniversalSpace.simplex ![g] x) = proj G (UniversalSpace.simplex ![h] y) := by
  rw [Subsingleton.elim y x]
  refine (proj_eq_proj_iff _ _).2 ⟨h * g⁻¹, ?_⟩
  refine congrArg (fun k ↦ UniversalSpace.simplex k x) (funext fun i ↦ ?_)
  fin_cases i
  simp

/-- The vertices `[1]` and `[0]` of `Eℤ` have the same image, the one vertex of `Bℤ`. -/
theorem proj_vertex_int :
    proj (Multiplicative ℤ)
        (UniversalSpace.simplex ![Multiplicative.ofAdd 1] (default : stdSimplex ℝ (Fin 1))) =
      proj (Multiplicative ℤ) (UniversalSpace.simplex ![1] (default : stdSimplex ℝ (Fin 1))) :=
  proj_vertex _ _ _ _

/-! ### Faces and degeneracies of the bar simplices -/

/-- The face of `[g₁ | ⋯ | gₙ]` opposite to the vertex `0` is `[g₂ | ⋯ | gₙ]`. -/
theorem bar_face_zero {n : ℕ} (g : Fin (n + 1) → G) (x : stdSimplex ℝ (Fin (n + 1))) :
    bar g (stdSimplex.map (Fin.succAbove 0) x) = bar (Fin.tail g) x := by
  have h1 : UniversalSpace.simplex (Fin.partialProd g) (stdSimplex.map (Fin.succAbove 0) x) =
      UniversalSpace.simplex (Fin.partialProd g ∘ Fin.succAbove 0) x :=
    (UniversalSpace.mk_comp (Fin.succAboveOrderEmb 0).toOrderHom (Fin.partialProd g) x).symm
  have h2 : Fin.partialProd g ∘ Fin.succAbove 0 = fun i ↦ g 0 * Fin.partialProd (Fin.tail g) i :=
    funext fun i ↦ by
      rw [Function.comp_apply, Fin.succAbove_zero, Fin.partialProd_succ']
  change proj G _ = proj G _
  rw [h1, h2]
  exact (proj_simplex_mul (g 0) _ x).2

/-- The other faces of `[g₁ | ⋯ | gₙ]`: the face opposite to the vertex `i`, `1 ≤ i ≤ n - 1`, is
`[g₁ | ⋯ | gᵢ gᵢ₊₁ | ⋯ | gₙ]`, and the face opposite to the last vertex is `[g₁ | ⋯ | gₙ₋₁]`. -/
theorem bar_face_succ {n : ℕ} (g : Fin (n + 1) → G) (a : Fin (n + 1))
    (x : stdSimplex ℝ (Fin (n + 1))) :
    bar g (stdSimplex.map (Fin.succAbove a.succ) x) = bar (Fin.contractNth a (· * ·) g) x := by
  have h1 : UniversalSpace.simplex (Fin.partialProd g) (stdSimplex.map (Fin.succAbove a.succ) x) =
      UniversalSpace.simplex (Fin.partialProd g ∘ Fin.succAbove a.succ) x :=
    (UniversalSpace.mk_comp (Fin.succAboveOrderEmb a.succ).toOrderHom (Fin.partialProd g) x).symm
  change proj G _ = proj G _
  rw [h1, Fin.partialProd_contractNth]

/-- The three faces of the triangle `[g | h]` are the loops `[h]`, `[g h]` and `[g]`. -/
theorem bar_pair_faces (g h : G) (x : stdSimplex ℝ (Fin 2)) :
    bar ![g, h] (stdSimplex.map (Fin.succAbove 0) x) = bar ![h] x ∧
      bar ![g, h] (stdSimplex.map (Fin.succAbove 1) x) = bar ![g * h] x ∧
      bar ![g, h] (stdSimplex.map (Fin.succAbove 2) x) = bar ![g] x := by
  refine ⟨?_, ?_, ?_⟩
  · rw [bar_face_zero]
    exact congrArg (fun k ↦ bar k x) (funext fun i ↦ by fin_cases i; rfl)
  · rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl, bar_face_succ]
    exact congrArg (fun k ↦ bar k x) (funext fun i ↦ by fin_cases i; rfl)
  · rw [show (2 : Fin 3) = (1 : Fin 2).succ from rfl, bar_face_succ]
    exact congrArg (fun k ↦ bar k x) (funext fun i ↦ by fin_cases i; rfl)

/-- Degenerate simplices are collapsed: the loop `[e]` of the identity is constant at the one
vertex of `BG`. -/
theorem bar_one (x : stdSimplex ℝ (Fin 2)) (y : stdSimplex ℝ (Fin 1)) :
    bar ![(1 : G)] x = bar ![] y := by
  have h : UniversalSpace.simplex (Fin.partialProd ![(1 : G)]) x =
      UniversalSpace.simplex (Fin.partialProd (![] : Fin 0 → G))
        (stdSimplex.map (fun _ : Fin 2 ↦ (0 : Fin 1)) x) := by
    refine Eq.trans ?_ (UniversalSpace.mk_comp (⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl⟩ : Fin 2 →o Fin 1)
      (Fin.partialProd (![] : Fin 0 → G)) x)
    refine congrArg (fun k ↦ UniversalSpace.simplex k x) (funext fun i ↦ ?_)
    have e : ∀ j : Fin 2, Fin.partialProd ![(1 : G)] j = 1 := fun j ↦ by
      fin_cases j
      · exact Fin.partialProd_zero _
      · change Fin.partialProd ![(1 : G)] (Fin.succ 0) = 1
        rw [Fin.partialProd_succ, Fin.castSucc_zero, Fin.partialProd_zero, one_mul]
        rfl
    exact (e i).trans (Fin.partialProd_zero _).symm
  change proj G _ = proj G _
  rw [h, Subsingleton.elim (stdSimplex.map (fun _ : Fin 2 ↦ (0 : Fin 1)) x) y]

/-! ### The trivial group, and groups that are not trivial -/

/-- The classifying space of the trivial group is a point. -/
theorem subsingleton_of_subsingleton [Subsingleton G] : Subsingleton (ClassifyingSpace G) :=
  inferInstance

/-- The classifying space of the group with one element is a point. -/
theorem subsingleton_unit : Subsingleton (ClassifyingSpace Unit) :=
  subsingleton_of_subsingleton

/-- The bar notation is unambiguous on loops: away from the end points, the loops `[g]` and
`[h]` of `BG` meet only if `g = h`. -/
theorem bar_singleton_injective {g h : G} {x : stdSimplex ℝ (Fin 2)} (h0 : 0 < x 0)
    (h1 : 0 < x 1) (e : bar ![g] x = bar ![h] x) : g = h :=
  eq_of_bar_singleton_eq h0 h1 e

/-- The loop `[g]` passes through the vertex of `BG` away from its end points only for
`g = e`. -/
theorem bar_singleton_eq_vertex_iff (g : G) {x : stdSimplex ℝ (Fin 2)} (h0 : 0 < x 0)
    (h1 : 0 < x 1) (y : stdSimplex ℝ (Fin 1)) : bar ![g] x = bar ![] y ↔ g = 1 := by
  rw [← bar_one x y]
  exact ⟨fun e ↦ bar_singleton_injective h0 h1 e, fun e ↦ by rw [e]⟩

/-- The classifying space of a group that is not trivial is not a point. -/
theorem nontrivial_of_nontrivial [Nontrivial G] : Nontrivial (ClassifyingSpace G) := by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have hb : ∀ i, 0 < (stdSimplex.barycenter : stdSimplex ℝ (Fin 2)) i := fun i ↦ by
    change 0 < ((Fintype.card (Fin 2) : ℝ))⁻¹
    simp
  exact ⟨⟨bar ![g] stdSimplex.barycenter, bar ![] (default : stdSimplex ℝ (Fin 1)),
    fun e ↦ hg ((bar_singleton_eq_vertex_iff g (hb 0) (hb 1) _).1 e)⟩⟩

/-- The source's example `Bℤ`: the loops `[m]`, `m` an integer, are pairwise distinct away from
their end points, and the triangle `[m | n]` has the loop `[m + n]` as its middle face. -/
theorem bar_int (m n : ℤ) {x : stdSimplex ℝ (Fin 2)} (h0 : 0 < x 0) (h1 : 0 < x 1) :
    ((bar ![Multiplicative.ofAdd m] x : ClassifyingSpace (Multiplicative ℤ)) =
        bar ![Multiplicative.ofAdd n] x ↔ m = n) ∧
      (bar ![Multiplicative.ofAdd m, Multiplicative.ofAdd n] (stdSimplex.map (Fin.succAbove 1) x) :
        ClassifyingSpace (Multiplicative ℤ)) = bar ![Multiplicative.ofAdd (m + n)] x :=
  ⟨⟨fun e ↦ Multiplicative.ofAdd.injective (bar_singleton_injective h0 h1 e), fun e ↦ by rw [e]⟩,
    (bar_pair_faces _ _ x).2.1⟩

/-! ### The induced maps -/

section Map

variable {H : Type u} [Group H] [TopologicalSpace H]

/-- The map `Bf` carries the point with coordinate `x` of `[g₁ | ⋯ | gₙ]` to the point with
coordinate `x` of `[f g₁ | ⋯ | f gₙ]`. -/
theorem map_bar (f : G →ₜ* H) {n : ℕ} (g : Fin n → G) (x : stdSimplex ℝ (Fin (n + 1))) :
    map f (bar g x) = bar (f ∘ g) x :=
  map_bar_apply f g x

/-- The map `Bf` is covered by the map `Ef` of the universal spaces. -/
theorem map_proj (f : G →ₜ* H) (p : UniversalSpace G) :
    map f (proj G p) = proj H (UniversalSpace.map f p) :=
  rfl

/-- The construction is functorial: the identity goes to the identity. -/
theorem map_id : map (ContinuousMonoidHom.id G) = ContinuousMap.id (ClassifyingSpace G) := by
  ext p
  obtain ⟨n, g, x, rfl⟩ := exists_bar_eq p
  rw [map_bar]
  rfl

/-- The construction is functorial: composites go to composites. -/
theorem map_comp {K : Type u} [Group K] [TopologicalSpace K] (f' : H →ₜ* K) (f : G →ₜ* H) :
    map (f'.comp f) = (map f').comp (map f) := by
  ext p
  obtain ⟨n, g, x, rfl⟩ := exists_bar_eq p
  rw [ContinuousMap.comp_apply, map_bar, map_bar, map_bar]
  rfl

end Map

/-! ### The topology -/

/-- `BG` is path connected: any two of its points are joined by a path. -/
theorem joined_and_pathConnectedSpace (p q : ClassifyingSpace G) :
    Joined p q ∧ PathConnectedSpace (ClassifyingSpace G) :=
  ⟨joined p q, inferInstance⟩

/-- Over a first countable topological group, such as a discrete group or a Lie group, `BG` is
a quotient of the disjoint union `⊔ₙ G^{n+1} × Δⁿ` with its usual topology. -/
theorem isQuotientMap_proj_comp_mk [FirstCountableTopology G] [ContinuousMul G] :
    IsQuotientMap fun c : UniversalSpace.Cells G ↦ proj G (UniversalSpace.mk c) :=
  isOpenQuotientMap_proj.isQuotientMap.comp UniversalSpace.isQuotientMap_mk

/-- Over a first countable topological group the point with coordinate `x` of the bar simplex
`[g₁ | ⋯ | gₙ]` depends continuously on `(g₁, …, gₙ)` and `x` together: the topology of the
group enters the topology of `BG`. -/
theorem continuous_bar [FirstCountableTopology G] [ContinuousMul G] (n : ℕ) :
    Continuous fun p : (Fin n → G) × stdSimplex ℝ (Fin (n + 1)) ↦ bar p.1 p.2 := by
  have h : Continuous fun p : (Fin n → G) × stdSimplex ℝ (Fin (n + 1)) ↦
      (⟨n, Fin.partialProd p.1, p.2⟩ : UniversalSpace.Cells G) :=
    (continuous_sigmaMk (σ := fun n : ℕ ↦ (Fin (n + 1) → G) × stdSimplex ℝ (Fin (n + 1)))
      (i := n)).comp ((Fin.continuous_partialProd.comp continuous_fst).prodMk continuous_snd)
  exact (proj G).continuous.comp (UniversalSpace.isQuotientMap_mk.continuous.comp h)

end ClassifyingSpace
