import Canon.Topology.Homotopy.HSpaces.Samelson
import Mathlib.Algebra.Group.Commutator
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Instances.Real.Lemmas

open ContinuousMap unitInterval Set Topology
open scoped commutatorElement

namespace HSpace.Sanity

/-- In a discrete space a homotopy is constant in time, so its two ends agree pointwise (helper
lemma). -/
theorem samelson_homotopy_ends_eq_of_discrete {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [DiscreteTopology Y] {f₀ f₁ : C(X, Y)} (H : ContinuousMap.Homotopy f₀ f₁) (x : X) :
    f₀ x = f₁ x := by
  have h := PreconnectedSpace.constant (inferInstance : PreconnectedSpace I)
    (f := fun t : I => H (t, x)) (H.continuous.comp (continuous_id.prodMk continuous_const))
    (x := 0) (y := 1)
  simpa only [H.apply_zero, H.apply_one] using h

/-- The inversion of a topological group as a continuous map. -/
def invMap (G : Type*) [TopologicalSpace G] [Group G] [IsTopologicalGroup G] : C(G, G) :=
  ⟨fun x => x⁻¹, continuous_inv⟩

/-- The symmetric group `S₃` with the discrete topology. -/
def SamelsonDiscreteS3 : Type := Equiv.Perm (Fin 3)

/-- The group structure of `S₃` (helper instance). -/
instance : Group SamelsonDiscreteS3 := inferInstanceAs (Group (Equiv.Perm (Fin 3)))

/-- The discrete topology on `S₃` (helper instance). -/
instance : TopologicalSpace SamelsonDiscreteS3 := ⊥

/-- `S₃` is discrete (helper instance). -/
instance : DiscreteTopology SamelsonDiscreteS3 := ⟨rfl⟩

/-- In a topological group the strict commutator map `(j, k) ↦ ⁅f j, g k⁆` of based maps is `1`
on the wedge `J × {k₀} ∪ {j₀} × K`. -/
theorem samelsonMap_invMap_eq_one {G : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] {J K : Type*} [TopologicalSpace J] [TopologicalSpace K] {j₀ : J}
    {k₀ : K} {f : C(J, G)} {g : C(K, G)} (hf : f j₀ = 1) (hg : g k₀ = 1) {p : J × K}
    (hp : p.1 = j₀ ∨ p.2 = k₀) : samelsonMap (invMap G) f g p = 1 := by
  change f p.1 * g p.2 * ((f p.1)⁻¹ * (g p.2)⁻¹) = 1
  rcases hp with hp | hp
  · rw [hp, hf]; group
  · rw [hp, hg]; group

/-- The strict commutator map of based maps into a topological group, descended to the smash
product `J ∧ K`. -/
def samelsonSmashMap {G : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    {J K : Type*} [TopologicalSpace J] [TopologicalSpace K] (j₀ : J) (k₀ : K) (f : C(J, G))
    (g : C(K, G)) (hf : f j₀ = 1) (hg : g k₀ = 1) : C(SmashProduct j₀ k₀, G) :=
  ⟨Quot.lift (samelsonMap (invMap G) f g) fun _ _ hpq =>
      (samelsonMap_invMap_eq_one hf hg hpq.1).trans (samelsonMap_invMap_eq_one hf hg hpq.2).symm,
    continuous_quot_lift _ (samelsonMap (invMap G) f g).continuous⟩

/-- For a topological group with `χ` the inversion, May's map `φ(x, y) = (xy)(χx χy)` is the group
commutator `⁅x, y⁆ = x y x⁻¹ y⁻¹`. Catalogue: ht-def-samelson-product. -/
theorem commutatorMap_invMap_apply {G : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] (x y : G) : commutatorMap (invMap G) (x, y) = ⁅x, y⁆ := by
  change x * y * (x⁻¹ * y⁻¹) = ⁅x, y⁆
  rw [commutatorElement_def]; group

/-- In a topological group the strict commutator map `(j, k) ↦ ⁅f j, g k⁆` of based maps is trivial
on the wedge, so it descends to a based map `J ∧ K → G` which is itself a representative of the
Samelson product `⟨f, g⟩`. Catalogue: ht-def-samelson-product. -/
theorem isSamelsonProduct_samelsonMap {G : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] {J K : Type*} [TopologicalSpace J] [TopologicalSpace K] (j₀ : J)
    (k₀ : K) (f : C(J, G)) (g : C(K, G)) (hf : f j₀ = 1) (hg : g k₀ = 1) :
    IsSamelsonProduct (invMap G) j₀ k₀ f g (samelsonSmashMap j₀ k₀ f g hf hg) :=
  ⟨hf, hg, samelsonMap_invMap_eq_one hf hg (Or.inl rfl), HomotopicRel.refl _⟩

/-- On the discrete non-abelian group `S₃`, the Samelson product of the identity with itself is
not trivial: the constant map at `1` does not represent it. Catalogue: ht-def-samelson-product. -/
theorem not_isSamelsonProduct_one_discreteS3 :
    ¬ IsSamelsonProduct (invMap SamelsonDiscreteS3) 1 1 (ContinuousMap.id SamelsonDiscreteS3)
      (ContinuousMap.id SamelsonDiscreteS3) (ContinuousMap.const _ 1) := by
  rintro ⟨-, -, -, ⟨H⟩⟩
  have h := samelson_homotopy_ends_eq_of_discrete H.toHomotopy
    ((Equiv.swap 0 1 : Equiv.Perm (Fin 3)), (Equiv.swap 1 2 : Equiv.Perm (Fin 3)))
  exact absurd h (by decide : (1 : Equiv.Perm (Fin 3)) ≠
    Equiv.swap 0 1 * Equiv.swap 1 2 * ((Equiv.swap 0 1)⁻¹ * (Equiv.swap 1 2)⁻¹))

/-- On the additive group `ℝ`: with the unbased `χ ≡ 1` (so `φ(x, y) = x + y + 2`), the constant
map at `2` on `ℝ ∧ ℝ`, although its composite with `ℝ × ℝ → ℝ ∧ ℝ` is homotopic to
`φ ∘ (id × id)` relative to `(0, 0)`, is not a Samelson representative since it is not based; and
with `χ = -(·)` the zero map does not represent a Samelson product of the unbased constant map at
`1` with the identity. Catalogue: ht-def-samelson-product. -/
theorem not_isSamelsonProduct_real :
    ¬ IsSamelsonProduct (ContinuousMap.const ℝ 1) (0 : ℝ) (0 : ℝ)
        (ContinuousMap.id ℝ) (ContinuousMap.id ℝ) (ContinuousMap.const _ 2) ∧
      ¬ IsSamelsonProduct (⟨Neg.neg, continuous_neg⟩ : C(ℝ, ℝ)) (0 : ℝ) (0 : ℝ)
        (ContinuousMap.const ℝ 1) (ContinuousMap.id ℝ) (ContinuousMap.const _ 0) := by
  refine ⟨fun ⟨_, _, hb, _⟩ => two_ne_zero (hb : (2 : ℝ) = 0),
    fun ⟨hf, _⟩ => one_ne_zero (hf : (1 : ℝ) = 0)⟩

/-- The Samelson loop `(γ δ)(γ⁻¹ δ⁻¹)` of `γ = f j`, `δ = g k` in `ΩX` at time `9/16` is `γ(3/4)`:
the third quarter runs through `γ` backwards. Catalogue: ht-def-samelson-product-2. -/
theorem samelsonMap_loopInverse_nine_sixteenths {X : Type*} [TopologicalSpace X] {x : X}
    {J K : Type*} [TopologicalSpace J] [TopologicalSpace K] (f : C(J, Path x x))
    (g : C(K, Path x x)) (j : J) (k : K) :
    samelsonMap (Path.loopInverse x) f g (j, k) ⟨9 / 16, by norm_num, by norm_num⟩ =
      f j ⟨3 / 4, by norm_num, by norm_num⟩ := by
  change ((f j).trans (g k)).trans ((f j).symm.trans (g k).symm) _ = _
  rw [Path.trans_apply, dif_neg (by norm_num), Path.trans_apply, dif_pos (by norm_num),
    Path.symm_apply]
  refine congrArg (f j) (Subtype.ext ?_)
  simp only [coe_symm_eq]
  norm_num

/-- The Samelson loop `(γ δ)(γ⁻¹ δ⁻¹)` of `γ = f j`, `δ = g k` in `ΩX` at time `13/16` is `δ(3/4)`:
the last quarter runs through `δ` backwards. Catalogue: ht-def-samelson-product-2. -/
theorem samelsonMap_loopInverse_thirteen_sixteenths {X : Type*} [TopologicalSpace X] {x : X}
    {J K : Type*} [TopologicalSpace J] [TopologicalSpace K] (f : C(J, Path x x))
    (g : C(K, Path x x)) (j : J) (k : K) :
    samelsonMap (Path.loopInverse x) f g (j, k) ⟨13 / 16, by norm_num, by norm_num⟩ =
      g k ⟨3 / 4, by norm_num, by norm_num⟩ := by
  change ((f j).trans (g k)).trans ((f j).symm.trans (g k).symm) _ = _
  rw [Path.trans_apply, dif_neg (by norm_num), Path.trans_apply, dif_neg (by norm_num),
    Path.symm_apply]
  refine congrArg (g k) (Subtype.ext ?_)
  simp only [coe_symm_eq]
  norm_num

/-- Degenerate case: the generalized Samelson product of the constant maps at the constant loop is
represented by the constant map at the constant loop. Catalogue: ht-def-samelson-product-2. -/
theorem loop_isSamelsonProduct_const {X : Type*} [TopologicalSpace X] (x : X) {J K : Type*}
    [TopologicalSpace J] [TopologicalSpace K] (j₀ : J) (k₀ : K) :
    Path.IsSamelsonProduct x j₀ k₀ (ContinuousMap.const J (Path.refl x))
      (ContinuousMap.const K (Path.refl x))
      (ContinuousMap.const (SmashProduct j₀ k₀) (Path.refl x)) := by
  have hs : samelsonMap (Path.loopInverse x) (ContinuousMap.const J (Path.refl x))
      (ContinuousMap.const K (Path.refl x)) = ContinuousMap.const (J × K) (Path.refl x) := by
    ext p : 1
    change ((Path.refl x).trans (Path.refl x)).trans ((Path.refl x).symm.trans (Path.refl x).symm)
      = Path.refl x
    simp only [Path.refl_symm, Path.refl_trans_refl]
  refine ⟨rfl, rfl, rfl, ?_⟩
  rw [hs]
  exact HomotopicRel.refl _

/-- Exclusion: a map `f : J → ΩX` not based at the constant loop has no generalized Samelson
product with any `g`. Catalogue: ht-def-samelson-product-2. -/
theorem loop_not_isSamelsonProduct_of_unbased {X : Type*} [TopologicalSpace X] (x : X)
    {J K : Type*} [TopologicalSpace J] [TopologicalSpace K] (j₀ : J) (k₀ : K)
    (f : C(J, Path x x)) (g : C(K, Path x x)) (h : C(SmashProduct j₀ k₀, Path x x))
    (hf : f j₀ ≠ Path.refl x) : ¬ Path.IsSamelsonProduct x j₀ k₀ f g h :=
  fun H => hf H.1

end HSpace.Sanity

namespace Topology.Sanity

/-- After May, the one-point space has category `0`.
Catalogue: ht-def-lusternik-schnirelmann-category. -/
theorem lsCategory_unit : lsCategory () = 0 := by
  refine le_antisymm ((iInf₂_le 0 ⟨ContinuousMap.const _ fun _ => (), fun _ => rfl,
    fun _ => ⟨0, rfl⟩, fun _ => ⟨0, rfl⟩⟩).trans
    (by simp only [CharP.cast_eq_zero, Std.le_refl])) bot_le

/-- The contractible line `(ℝ, 0)` has category `0`: the straight-line homotopy `(t, x) ↦ (1 - t) x`
deforms it to its basepoint. Catalogue: ht-def-lusternik-schnirelmann-category. -/
theorem lsCategory_real : lsCategory (0 : ℝ) = 0 := by
  let H : C(I × ℝ, Fin (0 + 1) → ℝ) :=
    ⟨fun p _ => (1 - (p.1 : ℝ)) * p.2, continuous_pi fun _ => by fun_prop⟩
  refine le_antisymm ((iInf₂_le 0 ⟨H, fun x => ?_, fun x => ⟨0, ?_⟩, fun t => ⟨0, ?_⟩⟩).trans
    (by simp only [CharP.cast_eq_zero, Std.le_refl])) bot_le
  · funext; simp only [Nat.reduceAdd, coe_mk, Icc.coe_zero, sub_zero, one_mul, H]
  · simp only [Nat.reduceAdd, Fin.isValue, coe_mk, Icc.coe_one, sub_self, zero_mul, H]
  · simp only [Nat.reduceAdd, Fin.isValue, coe_mk, mul_zero, H]

/-- The discrete two-point space `S⁰ = Bool` (not connected) has no finite category: the diagonal
of `true` can never be moved into the fat wedge.
Catalogue: ht-def-lusternik-schnirelmann-category. -/
theorem lsCategory_bool : lsCategory false = ⊤ := by
  refine iInf_eq_top.2 fun k => iInf_eq_top.2 fun ⟨H, h0, h1, _⟩ => ?_
  have hc := PreconnectedSpace.constant (inferInstance : PreconnectedSpace I)
    (f := fun t : I => H (t, true)) (H.continuous.comp (continuous_id.prodMk continuous_const))
    (x := 0) (y := 1)
  obtain ⟨i, hi⟩ := h1 true
  rw [← hc, h0] at hi
  exact Bool.noConfusion hi

/-- The fat wedge `F₂X³`: a triple with exactly one coordinate at the basepoint lies in it, a
triple with none does not. Catalogue: ht-def-lusternik-schnirelmann-category. -/
theorem fatWedge_three_bool :
    ![false, true, true] ∈ fatWedge false 3 ∧ ![true, true, true] ∉ fatWedge false 3 := by
  unfold fatWedge
  decide

/-- The empty space as a CW complex (helper instance). -/
instance : CWSpace Empty := {}

/-- The point as a CW complex (helper instance). -/
instance : CWSpace Unit := {}

/-- The discrete two-point space as a CW complex (helper instance). -/
instance : CWSpace Bool := {}

/-- The empty CW complex has no stratification of any height, since `F₀X` must be a point.
Catalogue: ht-def-stratification-of-a-cw-complex-of-height-k. -/
theorem isEmpty_stratification_empty (k : ℕ) : IsEmpty (CWSpace.Stratification Empty k) :=
  ⟨fun S => by
    obtain ⟨x, _⟩ := S.exists_stratum_zero_eq
    exact x.elim⟩

/-- The point has a stratification of height `0`. Catalogue:
ht-def-stratification-of-a-cw-complex-of-height-k. -/
theorem nonempty_stratification_unit : Nonempty (CWSpace.Stratification Unit 0) :=
  ⟨{ stratum := fun _ => RelCWComplex.skeletonLT (univ : Set Unit) ⊤
     monotone := monotone_const
     exists_stratum_zero_eq := ⟨(), by
       rw [RelCWComplex.skeletonLT_top]; ext; simp only [mem_univ, mem_singleton_iff]⟩
     cellFrontier_subset := fun _ _ _ _ _ => by
       rw [RelCWComplex.skeletonLT_top]; exact subset_univ _
     stratum_eq_univ := RelCWComplex.skeletonLT_top }⟩

/-- The discrete two-point space has no stratification of height `0`: `F₀X = X` would be a point.
Catalogue: ht-def-stratification-of-a-cw-complex-of-height-k. -/
theorem isEmpty_stratification_bool_zero : IsEmpty (CWSpace.Stratification Bool 0) :=
  ⟨fun S => by
    obtain ⟨x, hx⟩ := S.exists_stratum_zero_eq
    have h := S.stratum_eq_univ
    rw [hx] at h
    have ht : true ∈ ({x} : Set Bool) := h ▸ mem_univ true
    have hf : false ∈ ({x} : Set Bool) := h ▸ mem_univ false
    exact Bool.noConfusion ((mem_singleton_iff.1 ht).trans (mem_singleton_iff.1 hf).symm)⟩

open RelCWComplex in
/-- In a stratification of height `1` every cell is attached to one point: the boundary of each
cell lies in the point `F₀X`. Catalogue: ht-def-stratification-of-a-cw-complex-of-height-k. -/
theorem cellFrontier_subset_singleton_of_height_one {X : Type*} [TopologicalSpace X] [CWSpace X]
    (s : CWSpace.Stratification X 1) :
    ∃ x : X, ∀ (n : ℕ) (i : cell (univ : Set X) n), cellFrontier n i ⊆ {x} := by
  obtain ⟨x, hx⟩ := s.exists_stratum_zero_eq
  refine ⟨x, fun n i => ?_⟩
  have h := s.cellFrontier_subset 1 one_pos n i (by rw [s.stratum_eq_univ]; exact subset_univ _)
  simpa only [Nat.sub_self, hx] using h

end Topology.Sanity
