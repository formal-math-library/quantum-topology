import Canon.RepresentationTheory.GeometricLanglands.DrinfeldCompactification
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Laumon AlgebraicGeometry.Drinfeld
  TensorProduct

namespace DrinfeldCompactificationSanity

/-- In `R ⊗_R R`, `r ⊗ s = s ⊗ r`. -/
theorem tmul_comm_self {R : Type*} [CommRing R] (r s : R) : r ⊗ₜ[R] s = s ⊗ₜ[R] r :=
  (TensorProduct.lid R R).injective (by simp only [TensorProduct.lid_tmul, smul_eq_mul, mul_comm])

/-- Any map `Fin 1 → Fin 1` is onto, so extending along it is `g`. -/
theorem extend_fin_one {γ : Type*} (f : Fin 1 → Fin 1) (g e' : Fin 1 → γ) :
    Function.extend f g e' = g := by
  funext i
  have hf : Function.Injective f := fun a b _ ↦ Subsingleton.elim a b
  rw [show i = f 0 from Subsingleton.elim _ _, hf.extend_apply, Subsingleton.elim (f 0) 0]

/-- Precomposing with a map `Fin 1 → Fin 1` changes nothing. -/
theorem comp_fin_one {γ : Type*} (g : Fin 1 → γ) (h : Fin 1 → Fin 1) : g ∘ h = g :=
  funext fun _ ↦ congrArg g (Subsingleton.elim _ _)

/-- The `1`-form `x_1 = id : Λ^1 M → M`. -/
def idForm (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] : M [⋀^Fin 1]→ₗ[R] M :=
  AlternatingMap.ofSubsingleton R M M (0 : Fin 1) LinearMap.id

/-- The rank-one Plücker relations: `x_1 = id` satisfies them on a module where `r ⊗ s = s ⊗ r`
(so `v ⊗ w = w ⊗ v`, with no sign).
Catalogue: rt-con-drinfeld-compactification-bun-n. -/
theorem isPlucker_of_idForm {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (x : ∀ i, 0 < i → i ≤ 1 → M [⋀^Fin i]→ₗ[R] M) (hx : ∀ h h', x 1 h h' = idForm R M)
    (hM : ∀ r s : M, r ⊗ₜ[R] s = s ⊗ₜ[R] r) : AlternatingMap.IsPlucker (N := fun _ ↦ M) 1 x := by
  intro a b hb hba ha m hm hm0 v w
  obtain rfl : a = 1 := by omega
  obtain rfl : b = 1 := by omega
  obtain rfl : m = 1 := by omega
  have hs : (Finset.univ : Finset (Fin 1)).powersetCard 1 = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin 1))
  rw [hs, Finset.sum_singleton, dif_pos (Finset.card_fin 1), hx]
  simp only [idForm, AlternatingMap.ofSubsingleton_apply_apply, LinearMap.id_apply, comp_fin_one,
    extend_fin_one]
  exact hM _ _

/-- `O_Y` as an `O_Y`-module. -/
abbrev unitM (Y : Scheme.{u}) : Y.Modules := SheafOfModules.unit Y.ringCatSheaf

/-- `O ≅ O^1`. -/
def unitIsoFree (Y : Scheme.{u}) : unitM Y ≅ SheafOfModules.free (ULift.{u} (Fin 1)) where
  hom := (coproductUniqueIso fun _ : ULift.{u} (Fin 1) ↦ SheafOfModules.unit Y.ringCatSheaf).inv
  inv := (coproductUniqueIso fun _ : ULift.{u} (Fin 1) ↦ SheafOfModules.unit Y.ringCatSheaf).hom
  hom_inv_id := (coproductUniqueIso _).inv_hom_id
  inv_hom_id := (coproductUniqueIso _).hom_inv_id

/-- `O_Y` is a line bundle. -/
theorem unitM_rank (Y : Scheme.{u}) : IsLocallyFreeWithRank (fun _ ↦ 1) (unitM Y) :=
  fun y ↦ ⟨_, 𝟙 _, inferInstance, ⟨y, rfl⟩, ⟨Scheme.Modules.restrictUnitIso _ ≪≫ unitIsoFree _⟩⟩

/-- `κ_1 = id : Λ^1 O → O`. -/
def unitKappa (Y : Scheme.{u}) : (unitM Y).AlternatingHom (unitM Y) 1 where
  app _ := idForm _ _
  naturality _ _ := rfl

/-- The family `κ_1 = id`, nothing in other degrees. -/
def unitKappas (Y : Scheme.{u}) : ∀ i, 0 < i → i ≤ 1 → (unitM Y).AlternatingHom (unitM Y) i
  | 1, _, _ => unitKappa Y
  | 0, h, _ => absurd h (lt_irrefl 0)
  | _ + 2, _, h => absurd h (by omega)

/-- `x_1 = e_3^*` (the line `⟨e_3⟩`) and `x_2 = e_1^* ∧ e_2^*` (the plane `⟨e_1, e_2⟩ ∌ e_3`). -/
def skewFlag : ∀ i, 0 < i → i ≤ 2 → (Fin 3 → ℚ) [⋀^Fin i]→ₗ[ℚ] ℚ
  | 1, _, _ => AlternatingMap.ofSubsingleton ℚ _ ℚ 0 (LinearMap.proj 2)
  | 2, _, _ => Matrix.detRowAlternating.compLinearMap
      (LinearMap.pi ![LinearMap.proj 0, LinearMap.proj 1])
  | 0, h, _ => absurd h (lt_irrefl 0)
  | _ + 3, _, h => absurd h (by omega)

/-- The rank-one form `x_1 = id` on `ℚ` satisfies the Plücker relations (`v ⊗ w = w ⊗ v`).
Catalogue: rt-con-drinfeld-compactification-bun-n. -/
theorem isPlucker_rankOne :
    AlternatingMap.IsPlucker (N := fun _ ↦ ℚ) 1 (fun i _ _ ↦ match i with
      | 1 => idForm ℚ ℚ
      | _ => 0) :=
  isPlucker_of_idForm _ (fun _ _ ↦ rfl) tmul_comm_self

/-- `x_2(e_1, e_2) = 1`. -/
theorem skewFlag_two : skewFlag 2 (by norm_num) le_rfl ![![1, 0, 0], ![0, 1, 0]] = 1 := by
  simp only [skewFlag, AlternatingMap.compLinearMap_apply]
  show Matrix.det (Matrix.of fun i j ↦ _) = 1
  rw [Matrix.det_fin_two]
  simp

/-- `x_1(e_3) = 1`. -/
theorem skewFlag_one : skewFlag 1 one_pos (by norm_num) ![![0, 0, 1]] = 1 := by
  simp [skewFlag]

/-- A line not contained in a plane violates the incidence Plücker relation
`x_2(e_1, e_2) x_1(e_3) = x_2(e_3, e_2) x_1(e_1) + x_2(e_1, e_3) x_1(e_2)`.
Catalogue: rt-con-drinfeld-compactification-bun-n. -/
theorem not_isPlucker_skewFlag : ¬ AlternatingMap.IsPlucker (N := fun _ ↦ ℚ) 2 skewFlag := by
  intro h
  have key := h 2 1 one_pos (by norm_num) le_rfl 1 le_rfl one_pos ![![1, 0, 0], ![0, 1, 0]]
    ![![0, 0, 1]]
  rw [Finset.sum_eq_zero, skewFlag_two, skewFlag_one] at key
  · simpa using congrArg (TensorProduct.lid ℚ ℚ) key
  · intro s _
    split_ifs with hs
    · simp only [skewFlag, AlternatingMap.ofSubsingleton_apply_apply, LinearMap.proj_apply,
        extend_fin_one, Function.comp_apply]
      generalize s.orderEmbOfFin hs 0 = j
      fin_cases j <;> simp
    · rfl

/-- The forms `x_1 = c f_1`, `x_2 = c (f_1 ∧ f_2)` of a flag, valued in `R`. -/
def flagForms {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E] (c : R)
    (f₁ f₂ : E →ₗ[R] R) : ∀ i, 0 < i → i ≤ 2 → E [⋀^Fin i]→ₗ[R] R
  | 1, _, _ => c • AlternatingMap.ofSubsingleton R E R 0 f₁
  | 2, _, _ => c • Matrix.detRowAlternating.compLinearMap (LinearMap.pi ![f₁, f₂])
  | 0, h, _ => absurd h (lt_irrefl 0)
  | _ + 3, _, h => absurd h (by omega)

/-- `Finset.univ.powersetCard 1` of `Fin 2`. -/
theorem powersetCard_one_fin_two :
    (Finset.univ : Finset (Fin 2)).powersetCard 1 = {{0}, {1}} := by decide

/-- `Finset.univ.powersetCard 2` of `Fin 2`. -/
theorem powersetCard_two_fin_two :
    (Finset.univ : Finset (Fin 2)).powersetCard 2 = {Finset.univ} := by decide

/-- `Finset.univ.powersetCard 1` of `Fin 1`. -/
theorem powersetCard_one_fin_one :
    (Finset.univ : Finset (Fin 1)).powersetCard 1 = {Finset.univ} := by decide

/-- A `2 × 2` determinant of rows. -/
theorem detRowAlternating_fin_two {R : Type*} [CommRing R] (u : Fin 2 → Fin 2 → R) :
    Matrix.detRowAlternating u = u 0 0 * u 1 1 - u 0 1 * u 1 0 :=
  Matrix.det_fin_two u

/-- The forms of a flag satisfy the Plücker relations of degree `≤ 2`, incidence included. -/
theorem isPlucker_flagForms {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E] (c : R)
    (f₁ f₂ : E →ₗ[R] R) : AlternatingMap.IsPlucker (N := fun _ ↦ R) 2 (flagForms c f₁ f₂) := by
  intro a b hb hba ha m hm hm0 v w
  apply (TensorProduct.lid R R).injective
  rw [map_sum]
  obtain ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ :
      (a = 1 ∧ b = 1 ∧ m = 1) ∨ (a = 2 ∧ b = 1 ∧ m = 1) ∨ (a = 2 ∧ b = 2 ∧ m = 1) ∨
        (a = 2 ∧ b = 2 ∧ m = 2) := by omega
  · rw [powersetCard_one_fin_one, Finset.sum_singleton, dif_pos (by decide)]
    simp only [flagForms, TensorProduct.lid_tmul, extend_fin_one, comp_fin_one,
      AlternatingMap.smul_apply, AlternatingMap.ofSubsingleton_apply_apply, smul_eq_mul]
    ring
  · rw [powersetCard_one_fin_two, Finset.sum_pair (by decide), dif_pos (by decide),
      dif_pos (by decide)]
    simp only [flagForms, TensorProduct.lid_tmul, extend_fin_one, AlternatingMap.smul_apply,
      AlternatingMap.ofSubsingleton_apply_apply, smul_eq_mul,
      AlternatingMap.compLinearMap_apply, detRowAlternating_fin_two]
    simp [Function.extend_def, Finset.orderEmbOfFin_singleton,
      Fin.fin_one_eq_zero]
    ring
  · rw [powersetCard_one_fin_two, Finset.sum_pair (by decide), dif_pos (by decide),
      dif_pos (by decide)]
    simp only [flagForms, TensorProduct.lid_tmul, AlternatingMap.smul_apply, smul_eq_mul,
      AlternatingMap.compLinearMap_apply, detRowAlternating_fin_two]
    simp [Function.extend_def, Finset.orderEmbOfFin_singleton,
      Fin.fin_one_eq_zero, Fin.castLE]
    ring
  · rw [powersetCard_two_fin_two, Finset.sum_singleton, dif_pos (by decide)]
    have hσ : ⇑((Finset.univ : Finset (Fin 2)).orderEmbOfFin (by decide)) = id :=
      (Finset.orderEmbOfFin_unique _ (fun x ↦ Finset.mem_univ x) strictMono_id).symm
    have hc : Fin.castLE (le_refl 2) = id := funext fun _ ↦ rfl
    have he : ∀ (g e : Fin 2 → E), Function.extend id g e = g := fun g e ↦
      funext fun i ↦ Function.injective_id.extend_apply g e i
    simp only [hσ, hc, Function.comp_id, he, TensorProduct.lid_tmul, smul_eq_mul]
    exact mul_comm _ _

/-- In `ℚ³`, the flag `x_1 = e_1^*`, `x_2 = e_1^* ∧ e_2^*` (the line `⟨e_1⟩`... dually, the
quotients `ℚ³ ↠ ℚ² ↠ ℚ` by the first coordinates) satisfies the Plücker relations at `k = 2`.
Catalogue: rt-con-drinfeld-compactification-bun-n. -/
theorem isPlucker_flag_rat :
    AlternatingMap.IsPlucker (N := fun _ ↦ ℚ) 2
      (flagForms (1 : ℚ) (LinearMap.proj 0 : (Fin 3 → ℚ) →ₗ[ℚ] ℚ) (LinearMap.proj 1)) :=
  isPlucker_flagForms _ _ _

/-- `x_1(v) = c f_1(v)`. -/
theorem flagForms_one_apply {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E] (c : R)
    (f₁ f₂ : E →ₗ[R] R) (hi : 0 < 1) (hk : 1 ≤ 2) (v : Fin 1 → E) :
    flagForms c f₁ f₂ 1 hi hk v = c * f₁ (v 0) := rfl

/-- `x_2(v, w) = c (f_1(v) f_2(w) - f_2(v) f_1(w))`. -/
theorem flagForms_two_apply {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E] (c : R)
    (f₁ f₂ : E →ₗ[R] R) (hi : 0 < 2) (hk : 2 ≤ 2) (v : Fin 2 → E) :
    flagForms c f₁ f₂ 2 hi hk v = c * (f₁ (v 0) * f₂ (v 1) - f₂ (v 0) * f₁ (v 1)) := by
  simp only [flagForms, AlternatingMap.smul_apply, AlternatingMap.compLinearMap_apply,
    detRowAlternating_fin_two, LinearMap.pi_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_eq_mul]

/-- `pluckerDegree n i = (n-1) + ⋯ + (n-i)`: `2, 3, 3` for `n = 3` and `0` for `n = 1`.
Catalogue: rt-con-drinfeld-compactification-bun-n. -/
theorem pluckerDegree_values : pluckerDegree 3 1 = 2 ∧ pluckerDegree 3 2 = 3 ∧
    pluckerDegree 3 3 = 3 ∧ pluckerDegree 1 1 = 0 := by
  simp [pluckerDegree, Finset.sum_range_succ]

variable {X S : Scheme.{u}} (p : X ⟶ S) (T : Over S)

/-- `Q_0 = Bun_n`: every rank-`n` bundle, with no `κ`, is a point of `Q_0`.
Catalogue: rt-def-interpolating-stacks-q-k-between-bun-n-q. -/
theorem exists_pluckerData_zero (L : ℕ → (family p T).Modules) (n : ℕ) (E : (family p T).Modules)
    (hE : IsLocallyFreeWithRank (fun _ ↦ n) E) : ∃ q : PluckerData p T L n 0, q.dual = E :=
  ⟨⟨E, hE, fun _ hi hk ↦ absurd hk (by omega), fun _ hi hk ↦ absurd hk (by omega),
    fun _ _ ↦ by intro a b hb hba ha; exact absurd ha (by omega)⟩, rfl⟩

/-- `Q_1` for `GL_1` with target `O` contains `(O, κ_1 = id)` when `X_T → T` is onto (over a
field: `Bun'_1 ∋ (O, 1 : O → O)`).
Catalogue: rt-def-interpolating-stacks-q-k-between-bun-n-q. -/
theorem exists_pluckerData_rankOne [Surjective (pullback.snd p T.hom)] :
    Nonempty (PluckerData p T (fun _ ↦ unitM _) 1 1) :=
  ⟨{ dual := unitM _
     dual_rank := unitM_rank _
     kappa := unitKappas _
     nonzero := fun
      | 1, _, _ => by
        intro t
        obtain ⟨y, rfl⟩ := (pullback.snd p T.hom).surjective t
        exact ⟨y, rfl, ⊤, by simp, fun V _ _ ↦
          eq_top_iff.2 fun x _ ↦ Submodule.subset_span ⟨fun _ ↦ x, rfl⟩⟩
      | 0, h, _ => absurd h (lt_irrefl 0)
      | _ + 2, _, h => absurd h (by omega)
     plucker := fun V _ ↦ isPlucker_of_idForm _ (fun _ _ ↦ rfl)
      fun r s ↦ tmul_comm_self (R := Γ(family p T, V)) r s }⟩

/-- In `Q_2` for `GL_3`, `κ_2^* : Λ^2 M^* → Ω^{-3}` (`s_2 : Ω^{2+1} → Λ^2 M`).
Catalogue: rt-def-interpolating-stacks-q-k-between-bun-n-q. -/
theorem interpolatingQ_degree (ω : X.CharacterLineBundles ℤ) (q : InterpolatingQ p T ω 3 2) :
    Nonempty (q.dual.AlternatingHom (family.const p T (ω.line (-3))) 2) := by
  rw [show (-3 : ℤ) = -(pluckerDegree 3 2 : ℤ) by simp [pluckerDegree, Finset.sum_range_succ]]
  exact ⟨q.kappa 2 two_pos le_rfl⟩

/-- Drinfeld's `Q` for `GL_2` carries the top map `κ_2^* : Λ^2 M^* → Ω^{-1}` (`Q = Q_n`).
Catalogue: rt-con-drinfeld-compactification-bun-n. -/
theorem drinfeldQ_top_kappa (ω : X.CharacterLineBundles ℤ) (q : DrinfeldQ p T ω 2) :
    Nonempty (q.dual.AlternatingHom (family.const p T (ω.line (-1))) 2) := by
  rw [show (-1 : ℤ) = -(pluckerDegree 2 2 : ℤ) by simp [pluckerDegree, Finset.sum_range_succ]]
  exact ⟨q.kappa 2 two_pos le_rfl⟩

variable {p T}

/-- At every point of `Q_k` (`k ≥ 1`) with target `O`, over a nonempty `T`, `κ_1 ≠ 0`.
Catalogue: rt-def-interpolating-stacks-q-k-between-bun-n-q. -/
theorem kappa_ne_zero {n k : ℕ} (q : PluckerData p T (fun _ ↦ unitM _) n k) (hk : 0 < k)
    (t : T.left) : ∃ (V : (family p T).Opens) (v : Fin 1 → Γ(q.dual, V)),
      (q.kappa 1 one_pos hk).app V v ≠ 0 := by
  obtain ⟨y, -, U, hyU, hU⟩ := q.nonzero 1 one_pos hk t
  obtain ⟨V, hV, hyV, hVU⟩ := exists_isAffineOpen_mem_and_subset hyU
  by_contra! h0
  have hspan := hU V hVU hV
  rw [Submodule.span_eq_bot.2 (by rintro _ ⟨v, rfl⟩; exact h0 V v)] at hspan
  have : Nonempty V := ⟨⟨y, hyV⟩⟩
  have h1 : ∀ z : Γ(unitM (family p T), V), z = 0 := fun z ↦
    (Submodule.mem_bot _).1 (by rw [hspan]; exact Submodule.mem_top)
  have h2 : (1 : Γ(family p T, V)) = 0 := h1 (1 : Γ(family p T, V))
  exact one_ne_zero h2

/-- Where `κ_1` is injective on sections, `-1 : E ≅ E` is an automorphism only if `2 = 0` on `E`.
Catalogue: rt-def-interpolating-stacks-q-k-between-bun-n-q. -/
theorem neg_aut_char_two {n : ℕ} {L : ℕ → (family p T).Modules} (q : PluckerData p T L n 1)
    (φ : q ⟶ q) (hφ : ∀ V x, (PluckerData.Hom.iso φ).hom.app V x = -x) (V : (family p T).Opens)
    (hinj : Function.Injective fun x : Γ(q.dual, V) ↦ (q.kappa 1 one_pos le_rfl).app V fun _ ↦ x)
    (r : Γ(q.dual, V)) : r + r = 0 := by
  have key := PluckerData.Hom.comm φ 1 one_pos le_rfl V (fun _ ↦ r)
  simp only [hφ] at key
  exact neg_eq_iff_add_eq_zero.1 (hinj (a₁ := -r) (a₂ := r) key)

/-- For `μ_1 = α = (1, -1)`: `c_0 = 0`, `c_1 = 1`, `c_2 = 0` (sums of the first `i` entries).
Catalogue: rt-con-stack-q. -/
theorem partialWeight_coroot :
    partialWeight ![![(1 : ℤ), -1]] 0 0 = 0 ∧ partialWeight ![![(1 : ℤ), -1]] 0 1 = 1 ∧
      partialWeight ![![(1 : ℤ), -1]] 0 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [partialWeight, Finset.sum_filter, Fin.sum_univ_two]

/-- Zero weights: `Q̄^{0,x} = Q`, every point of `Q` is one of `Q̄^{0,x}`.
Catalogue: rt-con-stack-q. -/
theorem twisted_zero_weight {ω : X.CharacterLineBundles ℤ} {n m : ℕ} (x : Fin m → (T ⟶ Over.mk p))
    (q : DrinfeldQ p T ω n) : ∃ q' : DrinfeldQ.Twisted p T ω n (0 : Fin m → Fin n → ℤ)
      (fun _ _ ↦ by simp [partialWeight]) x, q'.toPluckerData = q := by
  refine ⟨{ q with vanish := fun _ _ _ _ _ _ ↦ ?_ }, rfl⟩
  simp [partialWeight, Ideal.one_eq_top, Ideal.top_pow, Submodule.top_smul]

/-- On a nonempty `T`, two marked points of `Q̄^μ` are distinct.
Catalogue: rt-con-stack-q. -/
theorem marked_pts_ne {ω : X.CharacterLineBundles ℤ} {n : ℕ} {μ : Fin 2 → Fin n → ℤ}
    {hμ : ∀ j i, 0 ≤ partialWeight μ j i} (q : DrinfeldQ.Marked p T ω n μ hμ) (t : T.left) :
    q.pts 0 ≠ q.pts 1 := by
  intro h
  have hd : Disjoint (Set.range (graph p T (q.pts 0))) (Set.range (graph p T (q.pts 1))) :=
    q.disjoint (show (0 : Fin 2) ≠ 1 by decide)
  rw [h] at hd
  exact Set.disjoint_left.1 hd ⟨t, rfl⟩ ⟨t, rfl⟩

/-- The graphs of two `T`-points that agree on an open part of `T` agree there. -/
theorem graph_apply_eq {x y : T ⟶ Over.mk p} {U : T.left.Opens} (h : U.ι ≫ x.left = U.ι ≫ y.left)
    {s : T.left} (hs : s ∈ U) : graph p T x s = graph p T y s := by
  have h' : U.ι ≫ graph p T x = U.ι ≫ graph p T y := by
    apply pullback.hom_ext
    · simpa only [graph, Category.assoc, pullback.lift_fst] using h
    · simp only [graph, Category.assoc, pullback.lift_snd]
  exact congrArg (fun f : (U : Scheme.{u}) ⟶ family p T ↦ f ⟨s, hs⟩) h'

/-- **The marked points have no order, locally on `T`.** Two points of `Q̄^μ` are isomorphic if and only
if their points of `Q` are, and near every point of `T` the marked points agree up to a permutation that
preserves the weights. The permutation need not be the same on all of `T`.
Catalogue: rt-con-stack-q. -/
theorem nonempty_marked_hom_iff {ω : X.CharacterLineBundles ℤ} {n m : ℕ} {μ : Fin m → Fin n → ℤ}
    {hμ : ∀ j i, 0 ≤ partialWeight μ j i} (q q' : DrinfeldQ.Marked p T ω n μ hμ) :
    Nonempty (q ⟶ q') ↔ Nonempty (q.point.toPluckerData ⟶ q'.point.toPluckerData) ∧
      ∀ t : T.left, ∃ U : T.left.Opens, t ∈ U ∧ ∃ σ : Equiv.Perm (Fin m), (∀ j, μ (σ j) = μ j) ∧
        ∀ j, U.ι ≫ (q'.pts (σ j)).left = U.ι ≫ (q.pts j).left := by
  constructor
  · rintro ⟨f⟩
    have f : DrinfeldQ.Marked.Hom q q' := f
    refine ⟨⟨f.iso⟩, fun t ↦ ?_⟩
    obtain ⟨U, hU, -, h⟩ := f.pts t
    exact ⟨U, hU, f.perm t, f.weight t, h⟩
  · rintro ⟨⟨e⟩, h⟩
    choose U hU σ hσ hp using h
    have hd {i j : Fin m} {s : T.left} (h : graph p T (q'.pts i) s = graph p T (q'.pts j) s) :
        i = j := by
      by_contra hij
      exact Set.disjoint_left.1 (q'.disjoint hij) ⟨s, rfl⟩ ⟨s, h.symm⟩
    exact ⟨(⟨σ, hσ, fun t ↦ ⟨U t, hU t, fun s hs ↦ Equiv.ext fun j ↦ hd
      ((graph_apply_eq (hp s j) (hU s)).trans (graph_apply_eq (hp t j) hs).symm), hp t⟩, e⟩ :
        DrinfeldQ.Marked.Hom q q')⟩

/-- `M ≅ M'` and `N ≅ N'` give `M ⊗ N ≅ M' ⊗ N'`. -/
def tensorObjIso {Y : Scheme.{u}} {M M' N N' : Y.Modules} (e : M ≅ M') (e' : N ≅ N') :
    Scheme.Modules.tensorObj M N ≅ Scheme.Modules.tensorObj M' N' :=
  (PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).mapIso
    (MonoidalCategory.tensorIso (C := _root_.PresheafOfModules.{u} (Y.presheaf ⋙ forget₂ _ _))
      ((SheafOfModules.forget _).mapIso e) ((SheafOfModules.forget _).mapIso e'))

variable {R : CommRingCat.{u}} {f : X ⟶ Spec R} {θ : Scheme.ThetaCharacteristic f}
  {Λ : Type*} [AddCommGroup Λ]

/-- `P = G` (`2ρ̌_P = 0`): `ρ_P(ω_X)` is the trivial torsor, every `L^χ ≅ O`.
Catalogue: rt-not-shift-special-case-p-z-m-p. -/
theorem rhoShift_zero (half : θ.Powers) (χ : Λ) :
    Nonempty ((half.rhoShift (0 : Λ →+ ℤ)).line χ ≅ SheafOfModules.unit X.ringCatSheaf) :=
  ⟨eqToIso (congrArg half.line (AddMonoidHom.zero_apply χ)) ≪≫ half.zero⟩

/-- For `PGL_2`, `P = B` (`X^*(T) = ℤα`, `2ρ̌ = 2 • id`), `⟨α, 2ρ̌⟩ = 2`:
`ρ(ω_X)^α = (ω_X^{1/2})^{⊗2} ≅ Ω_X`, for the powers of a theta characteristic of the curve.
Catalogue: rt-not-shift-special-case-p-z-m-p. -/
theorem rhoShift_two_omega (half : θ.Powers) :
    Nonempty ((half.rhoShift (2 • AddMonoidHom.id ℤ)).line 1 ≅ Scheme.relativeDifferentials f) :=
  ⟨eqToIso (congrArg half.line (by decide : (2 • AddMonoidHom.id ℤ) 1 = 1 + 1)) ≪≫
    half.add 1 1 ≪≫ tensorObjIso half.one half.one ≪≫ θ.iso⟩

/-- `τ_M(ρ_P(ω_X)) = -ρ_P(ω_X)` for `PGL_2`, `P = B` (`X^*(T) = ℤα`, `2ρ̌ = 2 • id`): the
`-α`-line of the Chevalley translate of `ρ(ω_X)` is `Ω_X`.
Catalogue: rt-not-shift-special-case-p-z-m-p. -/
theorem chevalleyTranslate_rhoShift_omega (half : θ.Powers) :
    Nonempty ((half.rhoShift (2 • AddMonoidHom.id ℤ)).chevalleyTranslate.line (-1) ≅
      Scheme.relativeDifferentials f) :=
  ⟨eqToIso (congrArg half.line
      (by decide : (2 • AddMonoidHom.id ℤ) ((-AddMonoidHom.id ℤ) (-1)) = 1 + 1)) ≪≫
    half.add 1 1 ≪≫ tensorObjIso half.one half.one ≪≫ θ.iso⟩

/-- The `O_Y`-linear map of sections of a morphism of `O_Y`-modules. -/
def appLinear {Y : Scheme.{u}} {M N : Y.Modules} (φ : M ⟶ N) (U : Y.Opens) :
    Γ(M, U) →ₗ[Γ(Y, U)] Γ(N, U) where
  toFun := φ.app U
  map_add' := map_add _
  map_smul' := Scheme.Modules.Hom.app_smul φ

/-- `κ_1 = e : O ≅ L`, as a map out of `Λ^1 O`. -/
def lineKappa {Y : Scheme.{u}} {L : Y.Modules} (e : unitM Y ≅ L) :
    (unitM Y).AlternatingHom L 1 where
  app U := (appLinear e.hom U).compAlternatingMap (idForm _ _)
  naturality h v := by
    simp [idForm, appLinear]
    exact congrArg (fun f ↦ f (v 0)) (e.hom.mapPresheaf.naturality (homOfLE h).op)

/-- Rank-one Plücker relations for `x_1 = f ∘ id` with `f` linear, on a module where
`r ⊗ s = s ⊗ r`. -/
theorem isPlucker_of_comp_idForm {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {N : ℕ → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)] (f : M →ₗ[R] N 1)
    (x : ∀ i, 0 < i → i ≤ 1 → M [⋀^Fin i]→ₗ[R] N i)
    (hx : ∀ h h', x 1 h h' = f.compAlternatingMap (idForm R M))
    (hM : ∀ r s : M, r ⊗ₜ[R] s = s ⊗ₜ[R] r) : AlternatingMap.IsPlucker 1 x := by
  intro a b hb hba ha m hm hm0 v w
  obtain rfl : a = 1 := by omega
  obtain rfl : b = 1 := by omega
  obtain rfl : m = 1 := by omega
  have hs : (Finset.univ : Finset (Fin 1)).powersetCard 1 = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin 1))
  rw [hs, Finset.sum_singleton, dif_pos (Finset.card_fin 1), hx]
  simp only [idForm, LinearMap.compAlternatingMap_apply,
    AlternatingMap.ofSubsingleton_apply_apply, LinearMap.id_apply, comp_fin_one, extend_fin_one]
  rw [← TensorProduct.map_tmul, hM, TensorProduct.map_tmul]

/-- `e (e⁻¹ x) = x` on sections. -/
theorem iso_app_inv_hom {Y : Scheme.{u}} {M N : Y.Modules} (e : M ≅ N) (U : Y.Opens)
    (x : Γ(N, U)) : e.hom.app U (e.inv.app U x) = x := by
  have := congrArg (fun f ↦ Scheme.Modules.Hom.app f U x) e.inv_hom_id
  rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app] at this
  exact this

/-- The point `(O, κ_1 = e)` of `Q_1` for `GL_1`, for any `e : O ≅ L_1`, when `X_T → T` is onto. -/
def linePoint {X S : Scheme.{u}} (p : X ⟶ S) (T : Over S) [Surjective (pullback.snd p T.hom)]
    (L : ℕ → (family p T).Modules) (e : unitM _ ≅ L 1) : PluckerData p T L 1 1 where
  dual := unitM _
  dual_rank := unitM_rank _
  kappa
    | 1, _, _ => lineKappa e
    | 0, h, _ => absurd h (lt_irrefl 0)
    | _ + 2, _, h => absurd h (by omega)
  nonzero
    | 1, _, _ => by
      intro t
      obtain ⟨y, rfl⟩ := (pullback.snd p T.hom).surjective t
      refine ⟨y, rfl, ⊤, by simp, fun V _ _ ↦ eq_top_iff.2 fun x _ ↦ Submodule.subset_span ?_⟩
      exact ⟨fun _ ↦ e.inv.app V x, by simp [lineKappa, idForm, appLinear, iso_app_inv_hom]⟩
    | 0, h, _ => absurd h (lt_irrefl 0)
    | _ + 2, _, h => absurd h (by omega)
  plucker V _ := isPlucker_of_comp_idForm (appLinear e.hom V) _ (fun _ _ ↦ rfl)
    fun r s ↦ tmul_comm_self (R := Γ(family p T, V)) r s

/-- `O_{X_T} ≅ O_X ⊠ O_T` when `T → S` is an open immersion (so `X_T → X` is one). -/
def constUnitIso {X S : Scheme.{u}} (p : X ⟶ S) (T : Over S) [IsOpenImmersion T.hom] :
    unitM (family p T) ≅ family.const p T (unitM X) :=
  (Scheme.Modules.restrictUnitIso _).symm ≪≫
    (Scheme.Modules.restrictFunctorIsoPullback (pullback.fst p T.hom)).app _

/-- The base `S = Spec ℚ`. -/
abbrev S0 : Scheme.{0} := Spec (CommRingCat.of ℚ)

/-- The curve `X = 𝔸¹_ℚ = Spec ℚ[t]`. -/
abbrev A1 : Scheme.{0} := Spec (CommRingCat.of (Polynomial ℚ))

/-- The structure map `𝔸¹_ℚ → Spec ℚ`. -/
def a1Proj : A1 ⟶ S0 := Spec.map (CommRingCat.ofHom (algebraMap ℚ (Polynomial ℚ)))

/-- The test scheme `T = S`. -/
abbrev T0 : Over S0 := Over.mk (𝟙 S0)

instance : IsOpenImmersion T0.hom := inferInstanceAs (IsOpenImmersion (𝟙 S0))

instance : Surjective a1Proj :=
  ⟨fun _ ↦ ⟨(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (Polynomial ℚ)), Subsingleton.elim _ _⟩⟩

instance : IsIso (pullback.fst a1Proj T0.hom) :=
  inferInstanceAs (IsIso (pullback.fst a1Proj (𝟙 S0)))

instance : Unique T0.left := inferInstanceAs (Unique (Spec (CommRingCat.of ℚ)))

/-- The coordinate `t ∈ Γ(𝔸¹, O)`. -/
def coordT : Γ(A1, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℚ))).inv Polynomial.X

/-- Restriction of a global section to `V`. -/
abbrev resTop {Y : Scheme.{u}} (s : Γ(Y, ⊤)) (V : Y.Opens) : Γ(Y, V) :=
  Y.presheaf.map (homOfLE le_top).op s

/-- `κ_1 = e ∘ (s ·)`: multiplication by a global section `s`, followed by `e : O ≅ L`. -/
def mulKappa {Y : Scheme.{u}} {L : Y.Modules} (s : Γ(Y, ⊤)) (e : unitM Y ≅ L) :
    (unitM Y).AlternatingHom L 1 where
  app U := (appLinear e.hom U ∘ₗ (resTop s U • LinearMap.id)).compAlternatingMap (idForm _ _)
  naturality {U V} h v := by
    simp only [idForm, appLinear, LinearMap.compAlternatingMap_apply,
      AlternatingMap.ofSubsingleton_apply_apply, LinearMap.coe_comp, LinearMap.coe_mk,
      AddHom.coe_mk, Function.comp_apply, LinearMap.smul_apply, LinearMap.id_apply]
    have hn : ∀ x, L.presheaf.map (homOfLE h).op (e.hom.app U x) =
        e.hom.app V ((unitM Y).presheaf.map (homOfLE h).op x) := fun x ↦
      (congrArg (fun f ↦ f x) (e.hom.mapPresheaf.naturality (homOfLE h).op)).symm
    rw [hn, Scheme.Modules.map_smul]
    congr 2
    simp only [resTop, ← CommRingCat.comp_apply, ← Functor.map_comp]
    exact congrArg (fun i ↦ ConcreteCategory.hom (Y.presheaf.map i) s) (Subsingleton.elim _ _)

/-- `t` pulled back to `X_T = 𝔸¹ ×_S S`. -/
def coordTT : Γ(family a1Proj T0, ⊤) := (pullback.fst a1Proj T0.hom).appTop coordT

/-- The generic point `(0)` of `𝔸¹`. -/
def genericPt : A1 := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (Polynomial ℚ))

/-- `t` is nonzero at the generic point. -/
theorem genericPt_mem : genericPt ∈ (A1.basicOpen (U := ⊤) coordT : Set A1) := by
  rw [coordT, basicOpen_eq_of_affine]
  exact Polynomial.X_ne_zero

/-- `D(t) ⊆ X_T` is nonempty. -/
theorem exists_mem_basicOpen_coordTT :
    ∃ y : family a1Proj T0, y ∈ (family a1Proj T0).basicOpen coordTT := by
  obtain ⟨y, hy⟩ := (pullback.fst a1Proj T0.hom).surjective genericPt
  refine ⟨y, ?_⟩
  rw [coordTT, ← Scheme.preimage_basicOpen_top]
  show (pullback.fst a1Proj T0.hom) y ∈ A1.basicOpen coordT
  rw [hy]; exact genericPt_mem

/-- A global section is a unit on every open inside its basic open. -/
theorem isUnit_resTop_of_le {Y : Scheme.{u}} (s : Γ(Y, ⊤)) {V : Y.Opens}
    (hV : V ≤ Y.basicOpen s) : IsUnit (resTop s V) := by
  have h := (Y.toRingedSpace.isUnit_res_basicOpen s).map (Y.presheaf.map (homOfLE hV).op).hom
  rw [resTop, show (homOfLE le_top).op = (homOfLE (Y.basicOpen_le s)).op ≫ (homOfLE hV).op
    from rfl, Functor.map_comp, CommRingCat.comp_apply]
  exact h

/-- `O ⊗ O ≅ O`: the left unitor, sheafified. -/
def tensorUnitIso (Y : Scheme.{u}) : Scheme.Modules.tensorObj (unitM Y) (unitM Y) ≅ unitM Y :=
  (PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).mapIso
      (MonoidalCategory.leftUnitor
        (C := _root_.PresheafOfModules.{u} (Y.presheaf ⋙ forget₂ _ _)) (unitM Y).val) ≪≫
    (asIso (PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).counit).app
      (unitM Y)

/-- The trivial torsor: `L^χ = O` for every character. -/
def trivialLines (Y : Scheme.{u}) (Λ : Type*) [AddCommGroup Λ] : Y.CharacterLineBundles Λ where
  line _ := unitM Y
  line_rank _ := unitM_rank Y
  zero := Iso.refl _
  add _ _ := (tensorUnitIso Y).symm

/-- `Ω^a` on `𝔸¹`: `Ω_{𝔸¹} = O dt ≅ O`, so every power is `O`. -/
abbrev omegaA1 : A1.CharacterLineBundles ℤ := trivialLines A1 ℤ

/-- `O_{X_T} ≅ O_{𝔸¹} ⊠ O_T`. -/
def eConst : unitM (family a1Proj T0) ≅ family.const a1Proj T0 (unitM A1) := constUnitIso _ _

/-- `κ_1^* = t : Λ^1 O → O ⊠ O_T` on `𝔸¹_ℚ`: the dual of `s_1 = t : O ↪ O`, the divisor `[0]`.
Catalogue: rt-con-drinfeld-compactification-bun-n. -/
def coordKappa :
    (unitM (family a1Proj T0)).AlternatingHom (family.const a1Proj T0 (unitM A1)) 1 :=
  mulKappa coordTT eConst

/-- Evaluation at `t = 0`. -/
def ev0 : CommRingCat.of (Polynomial ℚ) ⟶ CommRingCat.of ℚ :=
  CommRingCat.ofHom (Polynomial.evalRingHom 0)

/-- The `S`-point `x = 0` of `𝔸¹`. -/
def origin : T0 ⟶ Over.mk a1Proj := Over.homMk (Spec.map ev0) (by
  show Spec.map ev0 ≫ Spec.map _ = 𝟙 _
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext x
  simp [ev0])

/-- `t` vanishes along the graph of `x = 0`. -/
theorem graph_coordTT (V : (family a1Proj T0).Opens) :
    (graph a1Proj T0 origin).app V (resTop coordTT V) = 0 := by
  have h1 : (graph a1Proj T0 origin).appTop coordTT = 0 := by
    rw [coordTT, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, graph, pullback.lift_fst]
    show (Spec.map ev0).appTop coordT = 0
    rw [coordT, ← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality,
      CommRingCat.comp_apply]
    simp [ev0]
  rw [resTop, ← CommRingCat.comp_apply, Scheme.Hom.naturality, CommRingCat.comp_apply,
    show (graph a1Proj T0 origin).app ⊤ coordTT = 0 from h1, map_zero]

/-- The weight `μ_1 = (1)` of `GL_1`. -/
abbrev mu1 : Fin 1 → Fin 1 → ℤ := ![![1]]

/-- `c_i = d_1 + ⋯ + d_i ≥ 0` for `μ_1 = (1)`. -/
theorem mu1_nonneg : ∀ j i, 0 ≤ partialWeight mu1 j i := fun j _ ↦
  Finset.sum_nonneg fun l _ ↦ by rw [Subsingleton.elim j 0, Subsingleton.elim l 0]; simp

/-- `c_1 = 1`. -/
theorem mu1_weight : (partialWeight mu1 0 1).toNat = 1 := by decide

/-- `X_T = 𝔸¹ ×_S S` is affine. -/
instance : IsAffine (family a1Proj T0) := by dsimp [family]; infer_instance

/-- A linear map carries `I • ⊤` into `I • ⊤`. -/
theorem map_mem_smul_top {A M N : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (g : M →ₗ[A] N) (I : Ideal A) {x : M}
    (hx : x ∈ I • (⊤ : Submodule A M)) : g x ∈ I • (⊤ : Submodule A N) := by
  have := Submodule.mem_map_of_mem (f := g) hx
  rw [Submodule.map_smul''] at this
  exact Submodule.smul_mono le_rfl le_top this

/-- Sections of `O` are the ring of sections, as `Γ(Y, U)`-modules. -/
def unitSecEquiv (Y : Scheme.{u}) (U : Y.Opens) : Γ(unitM Y, U) ≃ₗ[Γ(Y, U)] Γ(Y, U) where
  toFun x := x
  invFun x := x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Vanish` excludes points: for `GL_1`, `μ = (1)` at `x = 0`, the point `(O, κ_1^* = 1)` of `Q`
over `𝔸¹_ℚ` (`s_1 = 1` does not vanish at `0`) is not in `Q̄^{μ,x}`.
Catalogue: rt-con-stack-q. -/
theorem not_twisted_linePoint :
    ¬ ∃ q : DrinfeldQ.Twisted a1Proj T0 omegaA1 1 mu1 mu1_nonneg ![origin],
      q.toPluckerData = linePoint a1Proj T0
        (fun i ↦ family.const a1Proj T0 (omegaA1.line (-(pluckerDegree 1 i : ℤ)))) eConst := by
  rintro ⟨⟨q, hv⟩, rfl⟩
  have h := hv 1 one_pos le_rfl ⊤ (isAffineOpen_top _) (fun _ ↦ (1 : Γ(family a1Proj T0, ⊤)))
  rw [Fin.prod_univ_one, mu1_weight, pow_one] at h
  have h1 := map_mem_smul_top ((unitSecEquiv _ ⊤).toLinearMap ∘ₗ appLinear eConst.inv ⊤) _ h
  have h2 : ((unitSecEquiv _ ⊤).toLinearMap ∘ₗ appLinear eConst.inv ⊤)
      (eConst.hom.app ⊤ (1 : Γ(family a1Proj T0, ⊤))) = 1 :=
    iso_app_inv_hom eConst.symm ⊤ (1 : Γ(family a1Proj T0, ⊤))
  change ((unitSecEquiv _ ⊤).toLinearMap ∘ₗ appLinear eConst.inv ⊤)
      (eConst.hom.app ⊤ (1 : Γ(family a1Proj T0, ⊤))) ∈
    RingHom.ker ((graph a1Proj T0 origin).app ⊤).hom • (⊤ : Ideal Γ(family a1Proj T0, ⊤)) at h1
  rw [h2] at h1
  have h3 := h1
  rw [Ideal.smul_eq_mul, Ideal.mul_top, RingHom.mem_ker, map_one] at h3
  have : Nonempty ((graph a1Proj T0 origin) ⁻¹ᵁ (⊤ : (family a1Proj T0).Opens)) := by
    simp only [Scheme.Hom.preimage_top]
    exact ⟨⟨Classical.arbitrary T0.left, trivial⟩⟩
  exact one_ne_zero h3

/-- `IsPlucker` is carried along linear maps of the targets. -/
theorem isPlucker_map {A E : Type*} [CommRing A] [AddCommGroup E] [Module A E]
    {N : ℕ → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Module A (N i)] {k : ℕ}
    {y : ∀ i, 0 < i → i ≤ k → E [⋀^Fin i]→ₗ[A] A}
    (hy : AlternatingMap.IsPlucker (N := fun _ ↦ A) k y) (g : ∀ i, A →ₗ[A] N i) :
    AlternatingMap.IsPlucker k fun i hi hk ↦ (g i).compAlternatingMap (y i hi hk) := by
  intro a b hb hba ha m hm hm0 v w
  simp only [LinearMap.compAlternatingMap_apply]
  rw [← TensorProduct.map_tmul, hy a b hb hba ha m hm hm0 v w, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  split_ifs
  · exact TensorProduct.map_tmul _ _ _ _
  · exact map_zero _

/-- `O²`. -/
abbrev freeTwo (Y : Scheme.{u}) : Y.Modules := SheafOfModules.free (ULift.{u} (Fin 2))

/-- `O²` has rank `2`. -/
theorem freeTwo_rank (Y : Scheme.{u}) : IsLocallyFreeWithRank (fun _ ↦ 2) (freeTwo Y) :=
  fun y ↦ ⟨_, 𝟙 _, inferInstance, ⟨y, rfl⟩, ⟨Scheme.Modules.restrictFunctorId.app _⟩⟩

/-- The coordinate `e_j^* : O² → O`. -/
def coordProj (Y : Scheme.{u}) (j : Fin 2) : freeTwo Y ⟶ unitM Y :=
  Cofan.IsColimit.desc (SheafOfModules.isColimitFreeCofan _)
    fun i : ULift.{u} (Fin 2) ↦ (if i.down = j then 𝟙 (unitM Y) else 0 : unitM Y ⟶ unitM Y)

/-- The basis vector `e_j : O → O²`. -/
def basisVec (Y : Scheme.{u}) (j : Fin 2) : unitM Y ⟶ freeTwo Y := SheafOfModules.ιFree ⟨j⟩

/-- `e_l^* e_j = δ_{jl}`. -/
theorem basisVec_coordProj (Y : Scheme.{u}) (j l : Fin 2) :
    basisVec Y j ≫ coordProj Y l = if j = l then 𝟙 _ else 0 := by
  rw [basisVec, coordProj, ← SheafOfModules.freeCofan_inj]
  exact Cofan.IsColimit.fac _ _ _

/-- `e_l^*(e_j r) = δ_{jl} r` on sections. -/
theorem coordProj_basisVec_app (Y : Scheme.{u}) (j l : Fin 2) (U : Y.Opens)
    (r : Γ(unitM Y, U)) :
    (coordProj Y l).app U ((basisVec Y j).app U r) = if j = l then r else 0 := by
  have h := congrArg (fun φ ↦ Scheme.Modules.Hom.app φ U r) (basisVec_coordProj Y j l)
  simp only [Scheme.Modules.Hom.comp_app] at h
  rw [ConcreteCategory.comp_apply] at h
  rw [h]
  split_ifs <;> rfl

/-- The coordinate `e_j^*` on sections, valued in the ring `Γ(Y, U)`. -/
def coordLin (Y : Scheme.{u}) (j : Fin 2) (U : Y.Opens) : Γ(freeTwo Y, U) →ₗ[Γ(Y, U)] Γ(Y, U) :=
  (unitSecEquiv Y U).toLinearMap ∘ₗ appLinear (coordProj Y j) U

/-- Restriction on `O` is restriction on `O_Y`. -/
theorem unit_map_symm {Y : Scheme.{u}} {U V : Y.Opens} (h : V ≤ U) (r : Γ(Y, U)) :
    (unitM Y).presheaf.map (homOfLE h).op ((unitSecEquiv Y U).symm r) =
      (unitSecEquiv Y V).symm (Y.presheaf.map (homOfLE h).op r) := rfl

/-- `e_j^*` commutes with restriction. -/
theorem coordLin_map {Y : Scheme.{u}} {U V : Y.Opens} (h : V ≤ U) (j : Fin 2)
    (x : Γ(freeTwo Y, U)) : Y.presheaf.map (homOfLE h).op (coordLin Y j U x) =
      coordLin Y j V ((freeTwo Y).presheaf.map (homOfLE h).op x) :=
  (congrArg (fun g ↦ g x) ((coordProj Y j).mapPresheaf.naturality (homOfLE h).op)).symm

/-- `κ_1^* = e(s e_1^*)`, `κ_2^* = e(s (e_1^* ∧ e_2^*))` on `O²`, through `e : O ≅ L`. -/
def flagKappa {Y : Scheme.{u}} {L : Y.Modules} (s : Γ(Y, ⊤)) (e : unitM Y ≅ L) (i : ℕ)
    (hi : 0 < i) (hk : i ≤ 2) : (freeTwo Y).AlternatingHom L i where
  app U := (appLinear e.hom U ∘ₗ (unitSecEquiv Y U).symm.toLinearMap).compAlternatingMap
    (flagForms (resTop s U) (coordLin Y 0 U) (coordLin Y 1 U) i hi hk)
  naturality {U V} h v := by
    have hn : ∀ x, L.presheaf.map (homOfLE h).op (e.hom.app U x) =
        e.hom.app V ((unitM Y).presheaf.map (homOfLE h).op x) := fun x ↦
      (congrArg (fun g ↦ g x) (e.hom.mapPresheaf.naturality (homOfLE h).op)).symm
    have hs : Y.presheaf.map (homOfLE h).op (resTop s U) = resTop s V := by
      simp only [resTop, ← CommRingCat.comp_apply, ← Functor.map_comp]
      exact congrArg (fun i ↦ ConcreteCategory.hom (Y.presheaf.map i) s) (Subsingleton.elim _ _)
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearEquiv.coe_coe, appLinear, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hn, unit_map_symm]
    congr 2
    obtain rfl | rfl : i = 1 ∨ i = 2 := by omega
    · simp only [flagForms, AlternatingMap.smul_apply, AlternatingMap.ofSubsingleton_apply_apply,
        smul_eq_mul, map_mul, hs, coordLin_map]
    · simp only [flagForms, AlternatingMap.smul_apply, AlternatingMap.compLinearMap_apply,
        detRowAlternating_fin_two, LinearMap.pi_apply, smul_eq_mul, map_mul, map_sub, hs,
        Matrix.cons_val_zero, Matrix.cons_val_one, coordLin_map]

/-- The targets `Ω^{-d_i} ⊠ O_T = O` of `Q` for `GL_2` over `𝔸¹_ℚ`. -/
abbrev gl2Target : ℕ → (family a1Proj T0).Modules :=
  fun i ↦ family.const a1Proj T0 (omegaA1.line (-(pluckerDegree 2 i : ℤ)))

/-- Sections of `O²` with prescribed coordinates `(a, b)`. -/
def pairSection {Y : Scheme.{u}} (U : Y.Opens) (a b : Γ(unitM Y, U)) : Γ(freeTwo Y, U) :=
  (basisVec Y 0).app U a + (basisVec Y 1).app U b

/-- `e_1^*(a, b) = a`. -/
theorem coordProj_zero_pairSection {Y : Scheme.{u}} (U : Y.Opens) (a b : Γ(unitM Y, U)) :
    (coordProj Y 0).app U (pairSection U a b) = a := by
  simp [pairSection, coordProj_basisVec_app]

/-- `e_2^*(a, b) = b`. -/
theorem coordProj_one_pairSection {Y : Scheme.{u}} (U : Y.Opens) (a b : Γ(unitM Y, U)) :
    (coordProj Y 1).app U (pairSection U a b) = b := by
  simp [pairSection, coordProj_basisVec_app]

/-- The point `(O², κ_1^* = t e_1^*, κ_2^* = t (e_1^* ∧ e_2^*))` of `Q` for `GL_2` over `𝔸¹_ℚ`
(`T = S = Spec ℚ`): the complete flag `O² ↠ O` degenerating at `0`; `κ_i^*` is onto on `D(t)`.
Catalogue: rt-def-interpolating-stacks-q-k-between-bun-n-q. -/
def gl2Point : PluckerData a1Proj T0 gl2Target 2 2 where
  dual := freeTwo _
  dual_rank := freeTwo_rank _
  kappa i hi hk := flagKappa coordTT eConst i hi hk
  nonzero i hi hk := by
    intro t
    obtain ⟨y, hy⟩ := exists_mem_basicOpen_coordTT
    refine ⟨y, Subsingleton.elim _ _, _, hy, fun V hV _ ↦
      eq_top_iff.2 fun x _ ↦ Submodule.subset_span ?_⟩
    obtain ⟨c, hc⟩ := isUnit_resTop_of_le coordTT hV
    set a : Γ(family a1Proj T0, V) := ↑c⁻¹ * unitSecEquiv _ V (eConst.inv.app V x) with ha
    have key : appLinear eConst.hom V ((unitSecEquiv _ V).symm (resTop coordTT V * a)) = x := by
      rw [ha, ← hc, ← mul_assoc, Units.mul_inv, one_mul, LinearEquiv.symm_apply_apply]
      exact iso_app_inv_hom eConst V x
    have h0 : coordLin _ 0 V (pairSection V ((unitSecEquiv _ V).symm a) 0) = a := by
      simp [coordLin, appLinear, coordProj_zero_pairSection]
    obtain rfl | rfl : i = 1 ∨ i = 2 := by omega
    · refine ⟨fun _ ↦ pairSection V ((unitSecEquiv _ V).symm a) 0, ?_⟩
      show appLinear eConst.hom V ((unitSecEquiv _ V).symm (flagForms (resTop coordTT V)
        (coordLin _ 0 V) (coordLin _ 1 V) 1 hi hk _)) = x
      rw [flagForms_one_apply, h0]
      exact key
    · refine ⟨![pairSection V ((unitSecEquiv _ V).symm a) 0,
        pairSection V 0 ((unitSecEquiv _ V).symm 1)], ?_⟩
      have h1 : coordLin _ 1 V (pairSection V ((unitSecEquiv _ V).symm a) 0) = 0 := by
        simp [coordLin, appLinear, coordProj_one_pairSection]
      have h2 : coordLin _ 0 V (pairSection V 0 ((unitSecEquiv _ V).symm 1)) = 0 := by
        simp [coordLin, appLinear, coordProj_zero_pairSection]
      have h3 : coordLin _ 1 V (pairSection V 0 ((unitSecEquiv _ V).symm 1)) = 1 := by
        simp [coordLin, appLinear, coordProj_one_pairSection]
      show appLinear eConst.hom V ((unitSecEquiv _ V).symm (flagForms (resTop coordTT V)
        (coordLin _ 0 V) (coordLin _ 1 V) 2 hi hk _)) = x
      rw [flagForms_two_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h0, h1, h2, h3, mul_one, mul_zero,
        sub_zero]
      exact key
  plucker V _ := isPlucker_map (isPlucker_flagForms _ _ _) fun _ ↦
    appLinear eConst.hom V ∘ₗ (unitSecEquiv _ V).symm.toLinearMap

/-- The weight `μ_1 = (1, 0)` of `GL_2`. -/
abbrev mu2 : Fin 1 → Fin 2 → ℤ := ![![1, 0]]

/-- `c_i = d_1 + ⋯ + d_i ≥ 0` for `μ_1 = (1, 0)`. -/
theorem mu2_nonneg : ∀ j i, 0 ≤ partialWeight mu2 j i := fun j _ ↦
  Finset.sum_nonneg fun l _ ↦ by rw [Subsingleton.elim j 0]; fin_cases l <;> simp

/-- `c_1 = c_2 = 1` for `μ_1 = (1, 0)`. -/
theorem mu2_weight {i : ℕ} (hi : 0 < i) : (partialWeight mu2 0 i).toNat = 1 := by
  simp [partialWeight, Finset.sum_filter, Fin.sum_univ_two, hi]

/-- The point of `Q̄^{μ,x}` for `GL_2` over `𝔸¹_ℚ`, `μ_1 = (1, 0)`, `x = 0`: `κ_1^*`, `κ_2^*`
vanish to order `c_1 = c_2 = 1` along the graph of `0`.
Catalogue: rt-con-stack-q. -/
def gl2Twisted : DrinfeldQ.Twisted a1Proj T0 omegaA1 2 mu2 mu2_nonneg ![origin] where
  toPluckerData := gl2Point
  vanish i hi hk V _ v := by
    rw [Fin.prod_univ_one, mu2_weight hi, pow_one]
    have key : ∀ z : Γ(family a1Proj T0, V),
        (appLinear eConst.hom V ∘ₗ (unitSecEquiv _ V).symm.toLinearMap) (resTop coordTT V • z) ∈
          RingHom.ker ((graph a1Proj T0 origin).app V).hom •
            (⊤ : Submodule Γ(family a1Proj T0, V) _) := fun z ↦ by
      rw [map_smul]
      exact Submodule.smul_mem_smul (RingHom.mem_ker.2 (graph_coordTT V)) Submodule.mem_top
    obtain rfl | rfl : i = 1 ∨ i = 2 := by omega
    · exact key _
    · exact key _

/-- The point `(x = 0, (O², t e_1^*, t det))` of `Q̄^μ` for `GL_2` over `𝔸¹_ℚ`, `μ_1 = (1, 0)`.
Catalogue: rt-con-stack-q. -/
def gl2Marked : DrinfeldQ.Marked a1Proj T0 omegaA1 2 mu2 mu2_nonneg :=
  ⟨![origin], fun j l h ↦ absurd (Subsingleton.elim j l) h, gl2Twisted⟩

/-- `e_1^* e_2 = 0`. -/
theorem basisVec_one_coordProj_zero (Y : Scheme.{u}) : basisVec Y 1 ≫ coordProj Y 0 = 0 := by
  rw [basisVec_coordProj]; rfl

/-- `e_2^* e_2 = 1`. -/
theorem basisVec_one_coordProj_one (Y : Scheme.{u}) : basisVec Y 1 ≫ coordProj Y 1 = 𝟙 _ := by
  rw [basisVec_coordProj]; rfl

/-- The unipotent automorphism `v ↦ v + e_1^*(v) e_2` of `O²`. -/
def unipotentIso (Y : Scheme.{u}) : freeTwo Y ≅ freeTwo Y where
  hom := 𝟙 _ + coordProj Y 0 ≫ basisVec Y 1
  inv := 𝟙 _ - coordProj Y 0 ≫ basisVec Y 1
  hom_inv_id := by
    simp only [Preadditive.add_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id,
      Category.assoc, reassoc_of% (basisVec_one_coordProj_zero Y), zero_comp, comp_zero]
    abel
  inv_hom_id := by
    simp only [Preadditive.sub_comp, Preadditive.comp_add, Category.id_comp, Category.comp_id,
      Category.assoc, reassoc_of% (basisVec_one_coordProj_zero Y), zero_comp, comp_zero]
    abel

/-- `e_1^*(φ v) = e_1^*(v)`. -/
theorem coordProj_zero_unipotent (Y : Scheme.{u}) (U : Y.Opens) (v : Γ(freeTwo Y, U)) :
    (coordProj Y 0).app U ((unipotentIso Y).hom.app U v) = (coordProj Y 0).app U v := by
  have h : (unipotentIso Y).hom ≫ coordProj Y 0 = coordProj Y 0 := by
    simp [unipotentIso, Preadditive.add_comp, basisVec_one_coordProj_zero]
  exact congrArg (fun φ ↦ Scheme.Modules.Hom.app φ U v) h

/-- `e_2^*(φ v) = e_2^*(v) + e_1^*(v)`. -/
theorem coordProj_one_unipotent (Y : Scheme.{u}) (U : Y.Opens) (v : Γ(freeTwo Y, U)) :
    (coordProj Y 1).app U ((unipotentIso Y).hom.app U v) =
      (coordProj Y 1).app U v + (coordProj Y 0).app U v := by
  have h : (unipotentIso Y).hom ≫ coordProj Y 1 = coordProj Y 1 + coordProj Y 0 := by
    simp [unipotentIso, Preadditive.add_comp, basisVec_one_coordProj_one]
  exact congrArg (fun φ ↦ Scheme.Modules.Hom.app φ U v) h

/-- `κ_i^* = flagKappa` is invariant under the unipotent automorphism. -/
theorem flagKappa_unipotent {Y : Scheme.{u}} {L : Y.Modules} (s : Γ(Y, ⊤)) (e : unitM Y ≅ L)
    (i : ℕ) (hi : 0 < i) (hk : i ≤ 2) (U : Y.Opens) (v : Fin i → Γ(freeTwo Y, U)) :
    (flagKappa s e i hi hk).app U (fun j ↦ (unipotentIso Y).hom.app U (v j)) =
      (flagKappa s e i hi hk).app U v := by
  have hz : ∀ x, coordLin Y 0 U ((unipotentIso Y).hom.app U x) = coordLin Y 0 U x := fun x ↦
    congrArg (unitSecEquiv Y U) (coordProj_zero_unipotent Y U x)
  have ho : ∀ x, coordLin Y 1 U ((unipotentIso Y).hom.app U x) =
      coordLin Y 1 U x + coordLin Y 0 U x := fun x ↦
    congrArg (unitSecEquiv Y U) (coordProj_one_unipotent Y U x)
  show appLinear e.hom U ((unitSecEquiv Y U).symm (flagForms (resTop s U) (coordLin Y 0 U)
      (coordLin Y 1 U) i hi hk fun j ↦ (unipotentIso Y).hom.app U (v j))) =
    appLinear e.hom U ((unitSecEquiv Y U).symm (flagForms (resTop s U) (coordLin Y 0 U)
      (coordLin Y 1 U) i hi hk v))
  obtain rfl | rfl : i = 1 ∨ i = 2 := by omega
  · rw [flagForms_one_apply, flagForms_one_apply, hz]
  · rw [flagForms_two_apply, flagForms_two_apply, hz, hz, ho, ho]
    congr 3
    ring

/-- The unipotent automorphism `v ↦ v + e_1^*(v) e_2` of the `GL_2` point: it fixes
`κ_1^* = t e_1^*` and `κ_2^* = t det` (an element of `N`, not the identity).
Catalogue: rt-def-interpolating-stacks-q-k-between-bun-n-q. -/
def unipotentHom : PluckerData.Hom gl2Point gl2Point where
  iso := unipotentIso _
  comm i hi hk U v := flagKappa_unipotent coordTT eConst i hi hk U v

/-- The automorphism of the marked `GL_2` point: the identity of `x` with the unipotent
automorphism.
Catalogue: rt-con-stack-q. -/
def gl2MarkedHom : DrinfeldQ.Marked.Hom gl2Marked gl2Marked :=
  ⟨1, fun _ _ ↦ rfl, fun _ ↦ ⟨⊤, trivial, fun _ _ ↦ rfl, fun _ ↦ rfl⟩, unipotentHom⟩

/-- The empty scheme `Spec 0`. -/
abbrev E0 : Scheme.{0} := Spec (CommRingCat.of PUnit)

/-- `0 = 1` in every ring of sections of `Spec 0`. -/
theorem zero_eq_one_E0 (U : E0.Opens) : (0 : Γ(E0, U)) = 1 := by
  have h : (0 : Γ(E0, ⊤)) = 1 := by
    rw [← map_zero (Scheme.ΓSpecIso (CommRingCat.of PUnit)).inv.hom,
      ← map_one (Scheme.ΓSpecIso (CommRingCat.of PUnit)).inv.hom]
  have h' := congrArg (E0.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom h
  rwa [map_zero, map_one] at h'

/-- Every module on `Spec 0` is zero. -/
theorem isZero_E0 (M : E0.Modules) : IsZero M := by
  rw [IsZero.iff_id_eq_zero]
  refine Scheme.Modules.hom_ext _ _ fun U ↦ ?_
  ext x
  change x = 0
  rw [← one_smul Γ(E0, U) x, ← zero_eq_one_E0, zero_smul]

/-- The powers of `Ω` on `Spec 0` (degenerate: the empty scheme). -/
def canonicalPowersE0 : Scheme.CanonicalPowers (𝟙 E0) :=
  { trivialLines E0 ℤ with one := (isZero_E0 _).iso (isZero_E0 _) }

/-- The theta characteristic `O` of `Spec 0` (degenerate: the empty scheme). -/
def thetaE0 : Scheme.ThetaCharacteristic (𝟙 E0) := ⟨unitM E0, (isZero_E0 _).iso (isZero_E0 _),
  Scheme.Modules.isInvertible_unit _⟩

/-- The powers of `θ = O` on `Spec 0` (degenerate: the empty scheme). -/
def thetaPowersE0 : thetaE0.Powers := { trivialLines E0 ℤ with one := Iso.refl _ }

end DrinfeldCompactificationSanity

end
