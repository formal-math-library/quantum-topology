/-
Tests for invariance of domain, of dimension and of the boundary.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.TopManifold.Basic
import Canon.Published2.InvarianceOfDomain.Domain

/-!
# Tests for invariance of domain, of dimension and of the boundary

Brouwer's theorems for Euclidean spaces, manifolds and half-spaces, and spaces for which the three
properties fail.
-/

namespace Published2.InvarianceOfDomain.DomainSanity

open Module Set TopologicalSpace Topology
open scoped Manifold

variable {X Y X' Y' : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X']
  [TopologicalSpace Y']

/-! ### Invariance of domain -/

/-- **Brouwer's theorem**: invariance of domain holds between normed spaces of the same finite
dimension. -/
theorem hasInvarianceOfDomain_of_finrank_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (h : finrank ℝ E = finrank ℝ F) : HasInvarianceOfDomain E F := fun U f hf => by
  have hN : ∀ p : U, ∃ φ : OpenPartialHomeomorph U E, p ∈ φ.source := fun p =>
    have : Nonempty U := ⟨p⟩
    ⟨U.isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _, by simp⟩
  exact (Brouwer.isOpenMap_of_continuous_of_injective h continuous_id Function.injective_id hN
    (fun q => ⟨OpenPartialHomeomorph.refl F, mem_univ q⟩) f.continuous hf).isOpen_range

/-- Invariance of domain holds between manifolds of the same dimension without boundary. -/
theorem hasInvarianceOfDomain_of_chartedSpace (n : ℕ) [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y] : HasInvarianceOfDomain X Y := fun U f hf =>
  (Brouwer.isOpenMap_of_continuous_of_injective rfl continuous_id Function.injective_id
    (fun p : U => ⟨_, mem_chart_source (EuclideanSpace ℝ (Fin n)) p⟩)
    (fun q : Y => ⟨_, mem_chart_source (EuclideanSpace ℝ (Fin n)) q⟩) f.continuous hf).isOpen_range

/-- Then an injective continuous map is an open embedding. -/
theorem isOpenEmbedding_of_hasInvarianceOfDomain (h : HasInvarianceOfDomain X Y) {f : X → Y}
    (hf : Continuous f) (hi : Function.Injective f) : IsOpenEmbedding f :=
  .of_continuous_injective_isOpenMap hf hi fun U hU => by
    have := h ⟨U, hU⟩ ⟨fun x => f x, hf.comp continuous_subtype_val⟩
      (hi.comp Subtype.val_injective)
    rwa [ContinuousMap.coe_mk, show (fun x : (⟨U, hU⟩ : Opens X) => f x) = f ∘ Subtype.val from rfl,
      range_comp, Subtype.range_coe] at this

/-- In a space with invariance of domain a subset homeomorphic to an open subset is open. -/
theorem isOpen_of_homeomorph (h : HasInvarianceOfDomain X X) {s t : Set X} (hs : IsOpen s)
    (e : s ≃ₜ t) : IsOpen t := by
  have := h ⟨s, hs⟩ ⟨fun x => e x, continuous_subtype_val.comp e.continuous⟩
    (Subtype.val_injective.comp e.injective)
  rwa [ContinuousMap.coe_mk, show (fun x : (⟨s, hs⟩ : Opens X) => (e x : X)) = Subtype.val ∘ e
    from rfl, e.surjective.range_comp, Subtype.range_coe] at this

/-- It fails from the line to the plane, since a line in the plane is not open. -/
theorem not_hasInvarianceOfDomain_line_plane : ¬ HasInvarianceOfDomain ℝ (ℝ × ℝ) := fun h => by
  have h₁ := (isOpenEmbedding_of_hasInvarianceOfDomain h (f := fun x => (x, 0)) (by fun_prop)
    fun x y e => congrArg Prod.fst e).isOpen_range
  have h₂ : IsOpen ((fun y : ℝ => ((0 : ℝ), y)) ⁻¹' range fun x : ℝ => (x, (0 : ℝ))) :=
    h₁.preimage (by fun_prop)
  have h₃ : ((fun y : ℝ => ((0 : ℝ), y)) ⁻¹' range fun x : ℝ => (x, (0 : ℝ))) = {0} := by
    ext y
    simp [eq_comm]
  rw [h₃] at h₂
  exact not_isOpen_singleton (0 : ℝ) h₂

/-- It fails for a manifold with boundary: the translation of the half-line `[0, ∞)` by one has the
image `[1, ∞)`. -/
theorem not_hasInvarianceOfDomain_halfLine : ¬ HasInvarianceOfDomain (Ici (0 : ℝ)) (Ici (0 : ℝ)) :=
  fun h => by
    let f : Ici (0 : ℝ) → Ici (0 : ℝ) := fun x => ⟨x + 1, add_nonneg (mem_Ici.1 x.2) zero_le_one⟩
    have hf : Continuous f := (continuous_subtype_val.add continuous_const).subtype_mk _
    have h₁ := (isOpenEmbedding_of_hasInvarianceOfDomain h hf fun x y e => by
      simpa [f, Subtype.ext_iff] using e).isOpen_range
    have h₂ : (fun t : ℝ => (⟨max t 0, mem_Ici.2 (le_max_right _ _)⟩ : Ici (0 : ℝ))) ⁻¹' range f = Ici 1 := by
      ext t
      constructor
      · rintro ⟨x, hx⟩
        have h₃ : (x : ℝ) + 1 = max t 0 := congrArg Subtype.val hx
        have h₄ : (0 : ℝ) ≤ x := x.2
        rcases max_cases t 0 with ⟨h₅, -⟩ | ⟨h₅, -⟩
        · rw [mem_Ici]; linarith
        · linarith
      · intro ht
        have ht' : (1 : ℝ) ≤ t := ht
        exact ⟨⟨t - 1, mem_Ici.2 (by linarith)⟩, Subtype.ext (by
          simp only [f, sub_add_cancel]
          exact (max_eq_left (by linarith)).symm)⟩
    have h₃ : IsOpen (Ici (1 : ℝ)) := h₂ ▸ h₁.preimage (by fun_prop)
    have h₄ := h₃.interior_eq
    rw [interior_Ici] at h₄
    exact lt_irrefl (1 : ℝ) (h₄.symm ▸ self_mem_Ici : (1 : ℝ) ∈ Ioi 1)

/-- It fails in infinite dimension: the shift of the real sequences is injective and continuous,
and its image is not open. -/
theorem not_hasInvarianceOfDomain_sequences : ¬ HasInvarianceOfDomain (ℕ → ℝ) (ℕ → ℝ) := fun h => by
  let f : (ℕ → ℝ) → ℕ → ℝ := fun x => Nat.rec 0 fun n _ => x n
  have hf : Continuous f := continuous_pi fun n => by
    cases n with
    | zero => exact continuous_const
    | succ n => exact continuous_apply n
  have h₁ := (isOpenEmbedding_of_hasInvarianceOfDomain h hf fun x y e =>
    funext fun n => congrFun e (n + 1)).isOpen_range
  have h₂ : (fun (t : ℝ) (_ : ℕ) => t) ⁻¹' range f = {0} := by
    ext t
    constructor
    · rintro ⟨x, hx⟩
      exact (congrFun hx 0).symm
    · rintro rfl
      exact ⟨0, funext fun n => by cases n <;> rfl⟩
  exact not_isOpen_singleton (0 : ℝ) (h₂ ▸ h₁.preimage (by fun_prop))

/-! ### Invariance of dimension -/

/-- **Brouwer's theorem**: normed spaces of finite dimension have a common open piece exactly when
their dimensions are equal. -/
theorem haveCommonOpenPiece_iff_finrank_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] :
    HaveCommonOpenPiece E F ↔ finrank ℝ E = finrank ℝ F := by
  constructor
  · rintro ⟨U, V, ⟨x⟩, ⟨e⟩⟩
    exact Brouwer.finrank_eq_of_homeomorph U.isOpen V.isOpen ⟨x, x.2⟩ e
  · intro h
    let L : E ≃L[ℝ] F := ContinuousLinearEquiv.ofFinrankEq h
    exact ⟨⊤, ⊤, ⟨0, trivial⟩, ⟨(Homeomorph.Set.univ E).trans
      (L.toHomeomorph.trans (Homeomorph.Set.univ F).symm)⟩⟩

/-- The relation is symmetric. -/
theorem haveCommonOpenPiece_comm : HaveCommonOpenPiece X Y ↔ HaveCommonOpenPiece Y X := by
  constructor <;>
  · rintro ⟨U, V, ⟨x⟩, ⟨e⟩⟩
    exact ⟨V, U, ⟨e x⟩, ⟨e.symm⟩⟩

/-- Two spaces have a common open piece when a nonempty partial homeomorphism between open subsets
leads from one to the other. -/
theorem haveCommonOpenPiece_iff :
    HaveCommonOpenPiece X Y ↔ ∃ e : OpenPartialHomeomorph X Y, e.source.Nonempty := by
  constructor
  · rintro ⟨U, V, ⟨x⟩, ⟨e⟩⟩
    have : Nonempty U := ⟨x⟩
    have : Nonempty V := ⟨e x⟩
    exact ⟨(U.openPartialHomeomorphSubtypeCoe ⟨x⟩).symm.trans
      (e.toOpenPartialHomeomorph.trans (V.openPartialHomeomorphSubtypeCoe ⟨e x⟩)), x, by simp⟩
  · rintro ⟨e, x, hx⟩
    exact ⟨⟨e.source, e.open_source⟩, ⟨e.target, e.open_target⟩, ⟨⟨x, hx⟩⟩,
      ⟨e.toHomeomorphSourceTarget⟩⟩

/-- Nonempty manifolds of dimensions `m` and `n` have a common open piece exactly when `m = n`; so
the line and the circle have one, though they are not homeomorphic. -/
theorem haveCommonOpenPiece_manifold_iff (m n : ℕ) [Nonempty X] [Nonempty Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y] :
    HaveCommonOpenPiece X Y ↔ m = n := by
  rw [haveCommonOpenPiece_iff]
  constructor
  · rintro ⟨e, x, hx⟩
    have := Brouwer.finrank_eq_of_mem_source (𝓡 m) (𝓡 n) (chartAt (EuclideanSpace ℝ (Fin m)) x)
      (e.trans (chartAt (EuclideanSpace ℝ (Fin n)) (e x))) (mem_chart_source _ x)
      (by simp [hx])
    simpa using this
  · rintro rfl
    obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨y⟩ := ‹Nonempty Y›
    let φ := chartAt (EuclideanSpace ℝ (Fin m)) x
    let ψ := chartAt (EuclideanSpace ℝ (Fin m)) y
    refine ⟨φ.trans ((Homeomorph.addRight (ψ y - φ x)).toOpenPartialHomeomorph.trans ψ.symm), x, ?_⟩
    simp [φ, ψ]

/-! ### Invariance of the boundary -/

section Boundary

variable {n : ℕ} [NeZero n]

/-- A continuous injective map from an open subset of Euclidean space to the half-space misses the
bounding hyperplane. -/
theorem pos_of_injective {N : Type*} [TopologicalSpace N]
    (hN : ∀ p : N, ∃ φ : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin n)), p ∈ φ.source)
    {g : N → EuclideanHalfSpace n} (hg : Continuous g) (hi : Function.Injective g) (x : N) :
    0 < (g x).1 0 := by
  have h := (Brouwer.isOpenMap_of_continuous_of_injective (M := EuclideanSpace ℝ (Fin n)) rfl
    continuous_id Function.injective_id hN (fun q => ⟨OpenPartialHomeomorph.refl _, mem_univ q⟩)
    (continuous_subtype_val.comp hg) (Subtype.val_injective.comp hi)).isOpen_range
  have h' : range (Subtype.val ∘ g) ⊆ range (𝓡∂ n) := by
    rintro _ ⟨y, rfl⟩
    exact ⟨g y, rfl⟩
  have := interior_maximal h' h (mem_range_self x)
  rwa [interior_range_modelWithCornersEuclideanHalfSpace] at this

/-- The map of Euclidean space onto the half-space that folds it along the hyperplane. -/
private noncomputable def fold (x : EuclideanSpace ℝ (Fin n)) : EuclideanHalfSpace n :=
  ⟨x + (|x 0| - x 0) • EuclideanSpace.single 0 1, by simp⟩

private theorem fold_zero (x : EuclideanSpace ℝ (Fin n)) : (fold x).1 0 = |x 0| := by
  simp [fold]

private theorem fold_of_nonneg {x : EuclideanSpace ℝ (Fin n)} (h : 0 ≤ x 0) : (fold x).1 = x := by
  simp [fold, abs_of_nonneg h]

private theorem continuous_fold : Continuous (fold (n := n)) :=
  (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin n) =>
    x + (|x 0| - x 0) • EuclideanSpace.single (0 : Fin n) (1 : ℝ)).subtype_mk _

private theorem fold_injOn {x y : EuclideanSpace ℝ (Fin n)} (h : fold x = fold y)
    (h' : x 0 = y 0) : x = y := by
  have := congrArg Subtype.val h
  simp only [fold, h'] at this
  exact add_right_cancel this

/-- **Invariance of domain for half-spaces**: an injective continuous map from an open subset of the
half-space to the half-space which keeps the hyperplane has an open image. -/
theorem isOpen_range_halfSpace (V : Opens (EuclideanHalfSpace n)) (h : C(V, EuclideanHalfSpace n))
    (hi : Function.Injective h) (h₀ : ∀ x : V, x.1.1 0 = 0 ↔ (h x).1 0 = 0) :
    IsOpen (range h) := by
  let V' : Opens (EuclideanSpace ℝ (Fin n)) := ⟨fold ⁻¹' V, V.isOpen.preimage continuous_fold⟩
  let p : V' → V := fun x => ⟨fold x.1, x.2⟩
  have hp : Continuous p := (continuous_fold.comp continuous_subtype_val).subtype_mk _
  let G : V' → EuclideanSpace ℝ (Fin n) := fun x =>
    if 0 ≤ x.1 0 then (h (p x)).1 else
      (h (p x)).1 - (2 * (h (p x)).1 0) • EuclideanSpace.single 0 1
  have hG : Continuous G := by
    have h₁ : Continuous fun x : V' => (h (p x)).1 :=
      continuous_subtype_val.comp (h.continuous.comp hp)
    refine Continuous.if_le h₁ (by fun_prop) continuous_const (by fun_prop) fun x hx => ?_
    have : (h (p x)).1 0 = 0 := (h₀ (p x)).1 (by
      change (fold x.1).1 0 = 0
      rw [fold_zero, ← hx, abs_zero])
    simp [this]
  have hpos : ∀ x : V', x.1 0 < 0 → 0 < (h (p x)).1 0 := fun x hx =>
    lt_of_le_of_ne (h (p x)).2 fun e => by
      have : (fold x.1).1 0 = 0 := (h₀ (p x)).2 e.symm
      rw [fold_zero, abs_eq_zero] at this
      exact hx.ne this
  have hG0 : ∀ x : V', x.1 0 < 0 → G x 0 < 0 := fun x hx => by
    have := hpos x hx
    simp only [G, not_le.2 hx, if_false]
    simp
    linarith
  have hfold : ∀ x : V', fold (G x) = h (p x) := fun x => by
    rcases le_or_gt 0 (x.1 0) with hx | hx
    · simp only [G, hx, if_true]
      exact Subtype.ext (fold_of_nonneg (h (p x)).2)
    · have h₁ := hG0 x hx
      refine Subtype.ext ?_
      simp only [fold, abs_of_neg h₁]
      simp only [G, not_le.2 hx, if_false]
      simp
      module
  have hGi : Function.Injective G := fun x y e => by
    have h₁ : p x = p y := hi (by rw [← hfold, ← hfold, e])
    have h₂ : fold x.1 = fold y.1 := congrArg Subtype.val h₁
    have h₃ : |x.1 0| = |y.1 0| := by rw [← fold_zero, ← fold_zero, h₂]
    have h₄ : ∀ z : V', 0 ≤ z.1 0 → 0 ≤ G z 0 := fun z hz => by
      simp only [G, hz, if_true]
      exact (h (p z)).2
    refine Subtype.ext (fold_injOn h₂ ?_)
    rcases le_or_gt 0 (x.1 0) with hx | hx <;> rcases le_or_gt 0 (y.1 0) with hy | hy
    · rwa [abs_of_nonneg hx, abs_of_nonneg hy] at h₃
    · exact absurd (e ▸ h₄ x hx) (not_le.2 (hG0 y hy))
    · exact absurd (e ▸ hG0 x hx) (not_lt.2 (h₄ y hy))
    · rwa [abs_of_neg hx, abs_of_neg hy, neg_inj] at h₃
  have hopen : IsOpen (range G) := hasInvarianceOfDomain_of_finrank_eq rfl V' ⟨G, hG⟩ hGi
  suffices h' : range h = (fun y : EuclideanHalfSpace n => y.1) ⁻¹' range G from
    h' ▸ hopen.preimage continuous_subtype_val
  ext y
  constructor
  · rintro ⟨v, rfl⟩
    have hv : fold v.1.1 = v.1 := Subtype.ext (fold_of_nonneg v.1.2)
    have hv' : v.1.1 ∈ V' := by
      change fold v.1.1 ∈ V
      rw [hv]
      exact v.2
    refine ⟨⟨v.1.1, hv'⟩, ?_⟩
    have h₁ : p ⟨v.1.1, hv'⟩ = v := Subtype.ext hv
    have h₂ : 0 ≤ v.1.1 0 := v.1.2
    simp only [G, h₂, if_true, h₁]
  · rintro ⟨x, hx⟩
    refine ⟨p x, Subtype.ext ?_⟩
    rw [← hfold, fold_of_nonneg (by rw [hx]; exact y.2)]
    exact hx

/-- **Invariance of the boundary** holds between manifolds of the same dimension with boundary. -/
theorem hasInvarianceOfBoundary (hX : TopManifold.IsTopologicalManifold n X)
    (hY : TopManifold.IsTopologicalManifold n Y) : HasInvarianceOfBoundary n X Y := by
  intro U h hi
  have h₁ : ∀ x : U, x.1 ∉ TopManifold.boundary n X → h x ∉ TopManifold.boundary n Y := by
    rintro x hx ⟨Ψ, hΨ, h₀⟩
    rw [hX.mem_boundary_iff, not_not] at hx
    obtain ⟨Φ, hΦ⟩ := hx
    let N : Set U := {u | u.1 ∈ Φ.source ∧ h u ∈ Ψ.source}
    have hN : IsOpen N := (Φ.open_source.preimage continuous_subtype_val).inter
      (Ψ.open_source.preimage h.continuous)
    refine (pos_of_injective (N := N) (g := fun u => Ψ (h u)) (fun u => ?_) ?_ ?_
      ⟨x, hΦ, hΨ⟩).ne' h₀
    · have : Nonempty N := ⟨u⟩
      exact ⟨((U.isOpen.isOpenEmbedding_subtypeVal.comp
        hN.isOpenEmbedding_subtypeVal).toOpenPartialHomeomorph _).trans Φ, by simp [u.2.1]⟩
    · exact Ψ.continuousOn.comp_continuous (h.continuous.comp continuous_subtype_val) fun u => u.2.2
    · exact fun u v e => Subtype.ext (hi (Ψ.injOn u.2.2 v.2.2 e))
  refine ⟨h₁, fun h₂ => isOpen_iff_mem_nhds.2 ?_⟩
  rintro _ ⟨x, rfl⟩
  obtain ⟨Φ, hΦ⟩ := hX.exists_halfSpace_chart x.1
  obtain ⟨Ψ, hΨ⟩ := hY.exists_halfSpace_chart (h x)
  have hW : IsOpen (Subtype.val '' (h ⁻¹' Ψ.source)) :=
    U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ (Ψ.open_source.preimage h.continuous)
  let V : Opens (EuclideanHalfSpace n) :=
    ⟨Φ.target ∩ Φ.symm ⁻¹' (Subtype.val '' (h ⁻¹' Ψ.source)), Φ.isOpen_inter_preimage_symm hW⟩
  have hV : ∀ v : V, ∃ hv : Φ.symm v.1 ∈ U, h ⟨Φ.symm v.1, hv⟩ ∈ Ψ.source := fun v => by
    obtain ⟨u, hu, huv⟩ := v.2.2
    refine ⟨huv ▸ u.2, ?_⟩
    rwa [show (⟨Φ.symm v.1, huv ▸ u.2⟩ : U) = u from Subtype.ext huv.symm]
  let q : V → U := fun v => ⟨Φ.symm v.1, (hV v).1⟩
  have hq : Continuous q :=
    (Φ.continuousOn_symm.comp_continuous continuous_subtype_val fun v => v.2.1).subtype_mk _
  have hqΨ : ∀ v, h (q v) ∈ Ψ.source := fun v => (hV v).2
  have hk := isOpen_range_halfSpace V
    ⟨fun v => Ψ (h (q v)), Ψ.continuousOn.comp_continuous (h.continuous.comp hq) hqΨ⟩
    (fun v w e => Subtype.ext (Φ.symm.injOn v.2.1 w.2.1 (congrArg Subtype.val
      (hi (Ψ.injOn (hqΨ v) (hqΨ w) e))))) fun v => by
    have e₁ := TopManifold.mem_boundary_iff_of_mem_source Φ (Φ.map_target v.2.1)
    have e₂ := TopManifold.mem_boundary_iff_of_mem_source Ψ (hqΨ v)
    rw [Φ.right_inv v.2.1] at e₁
    rw [← e₁, ContinuousMap.coe_mk, ← e₂]
    exact ⟨h₂ (q v), not_imp_not.1 (h₁ (q v))⟩
  have hs : range (fun v => Ψ (h (q v))) ⊆ Ψ.symm.source := by
    rintro _ ⟨v, rfl⟩
    exact Ψ.map_source (hqΨ v)
  refine Filter.mem_of_superset ((Ψ.symm.isOpen_image_of_subset_source hk hs).mem_nhds
    ⟨_, ⟨⟨Φ x.1, Φ.map_source hΦ, ?_⟩, rfl⟩, ?_⟩) ?_
  · exact ⟨x, hΨ, (Φ.left_inv hΦ).symm⟩
  · have : q ⟨Φ x.1, Φ.map_source hΦ, x, hΨ, (Φ.left_inv hΦ).symm⟩ = x :=
      Subtype.ext (Φ.left_inv hΦ)
    simp only [ContinuousMap.coe_mk, this, Ψ.left_inv hΨ]
  · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨q v, (Ψ.left_inv (hqΨ v)).symm⟩

/-- In particular it holds for the closed half-space. -/
theorem hasInvarianceOfBoundary_halfSpace :
    HasInvarianceOfBoundary n (EuclideanHalfSpace n) (EuclideanHalfSpace n) :=
  hasInvarianceOfBoundary TopManifold.isTopologicalManifold_halfSpace
    TopManifold.isTopologicalManifold_halfSpace

/-- It fails in dimension two for the maps from the line to the half-plane, since the line can be
embedded as the boundary of the half-plane. -/
theorem not_hasInvarianceOfBoundary_line :
    ¬ HasInvarianceOfBoundary 2 ℝ (EuclideanHalfSpace 2) := fun h => by
  let f : (⊤ : Opens ℝ) → EuclideanHalfSpace 2 := fun t =>
    ⟨t.1 • EuclideanSpace.single 1 1, by simp⟩
  have hf : Continuous f := (continuous_subtype_val.smul continuous_const).subtype_mk _
  have hi : Function.Injective f := fun s t e => by
    have h₁ : (f s).1 1 = (f t).1 1 := by rw [e]
    exact Subtype.ext (by simpa [f] using h₁)
  refine (h ⊤ ⟨f, hf⟩ hi).1 ⟨0, trivial⟩ ?_ ?_
  · rintro ⟨Φ, hΦ, -⟩
    have := Brouwer.finrank_eq_of_mem_source (𝓡∂ 2) 𝓘(ℝ, ℝ) Φ (OpenPartialHomeomorph.refl ℝ) hΦ
      (mem_univ _)
    simp at this
  · rw [TopManifold.boundary_halfSpace]
    simp [f]

end Boundary

end Published2.InvarianceOfDomain.DomainSanity
