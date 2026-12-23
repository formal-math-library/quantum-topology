import Canon.Skein.Teichmuller.FockGoncharov.PositiveConfiguration
import Mathlib.Order.Circular.ZMod

noncomputable section
open MulAction CategoryTheory AlgebraicGeometry Matrix
open scoped MatrixGroups Pointwise

universe w

namespace Matrix.SpecialLinearGroup

/-- The flag `B⁺` has Borel `B⁺` (catches a Borel taken at the wrong basepoint).
Catalogue: qt-not-notation-u-b-for-the-conjugation-action-on-flags. -/
theorem FlagVariety.borel_flagPlus (n : ℕ) (K : Type*) [Field K] :
    (flagPlus n K).borel = upperBorel := by
  show MulAut.conj (1 : SL(n + 1, K)) • (upperBorel : Subgroup SL(n + 1, K)) = upperBorel
  rw [map_one, one_smul]

/-- The Borel of `u • x` is `u·B = u B u⁻¹` for `B` the Borel of `x` (catches a Borel that does
not move with the flag, or conjugation by `u⁻¹`).
Catalogue: qt-not-notation-u-b-for-the-conjugation-action-on-flags. -/
theorem FlagVariety.borel_smul {n : ℕ} {K : Type*} [Field K] (u : SL(n + 1, K))
    (x : FlagVariety n K) : (u • x).borel = MulAut.conj u • x.borel := by
  refine QuotientGroup.induction_on x fun g => ?_
  show MulAut.conj (u * g) • (upperBorel : Subgroup SL(n + 1, K)) =
    MulAut.conj u • MulAut.conj g • (upperBorel : Subgroup SL(n + 1, K))
  rw [map_mul, mul_smul]

/-- `β` is `B`-equivariant for left multiplication: `β(b) = b · β(1)` (catches `β(b) = wbU`).
Catalogue: qt-con-two-positive-structures-on-g-u-via-borel-embeddings-and-the. -/
theorem borelEmbedding_eq_smul {n : ℕ} {K : Type*} [Field K] (U B : Subgroup SL(n + 1, K))
    (w : SL(n + 1, K)) (b : B) :
    borelEmbedding U B w b = (b : SL(n + 1, K)) • borelEmbedding U B w 1 := by
  show (QuotientGroup.mk ((b : SL(n + 1, K)) * w) : SL(n + 1, K) ⧸ U) =
    (b : SL(n + 1, K)) • (QuotientGroup.mk (((1 : B) : SL(n + 1, K)) * w) : SL(n + 1, K) ⧸ U)
  rw [OneMemClass.coe_one, _root_.one_mul]
  rfl

section SL2

/-- `SL₂(ℚ)`. -/
abbrev G2 := SpecialLinearGroup (Fin 2) ℚ

/-- The library's lift `w̄₀` of the longest Weyl element for `SL₂`. -/
abbrev w0 : G2 := (List.map simpleReflectionLift (longestWord 1)).prod

/-- `w̄₀ = !![0, -1; 1, 0]`. -/
theorem w0_coe : (w0 : Matrix (Fin 2) (Fin 2) ℚ) = !![0, -1; 1, 0] := by
  have : longestWord 1 = [0] := by decide
  simp only [w0, this, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, _root_.mul_one]
  simp only [simpleReflectionLift]
  change Matrix.transvection (1 : Fin 2) 0 (1 : ℚ) * Matrix.transvection (0 : Fin 2) 1 (-1) *
    Matrix.transvection (1 : Fin 2) 0 1 = _
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.transvection, Matrix.mul_apply, Fin.sum_univ_two]

/-- `g ∈ B⁺` iff its lower-left entry vanishes. -/
theorem mem_upperBorel_two (g : G2) :
    g ∈ (upperBorel : Subgroup G2) ↔ (g : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0 := by
  simp only [upperBorel, blockTriangularSubgroup, Subgroup.mem_mk, Submonoid.mem_mk,
    Subsemigroup.mem_mk, Set.mem_ofPred_eq, Matrix.BlockTriangular]
  constructor
  · intro h; exact h (by decide)
  · intro h i j hij; fin_cases i <;> fin_cases j <;> simp_all

/-- `g ∈ B⁻` iff its upper-right entry vanishes. -/
theorem mem_lowerBorel_two (g : G2) :
    g ∈ (lowerBorel : Subgroup G2) ↔ (g : Matrix (Fin 2) (Fin 2) ℚ) 0 1 = 0 := by
  simp only [lowerBorel, blockTriangularSubgroup, Subgroup.mem_mk, Submonoid.mem_mk,
    Subsemigroup.mem_mk, Set.mem_ofPred_eq, Matrix.BlockTriangular]
  constructor
  · intro h; exact h (by decide)
  · intro h i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp_all

/-- `x(t) = !![1, t; 0, 1]`. -/
theorem upperUnipotent_coe (t : ℚ) :
    (upperUnipotent t : Matrix (Fin 2) (Fin 2) ℚ) = !![1, t; 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [upperUnipotent, SpecialLinearGroup.transvection_coe]

/-- `y(t) = !![1, 0; t, 1]`. -/
theorem lowerUnipotent_coe (t : ℚ) :
    (lowerUnipotent t : Matrix (Fin 2) (Fin 2) ℚ) = !![1, 0; t, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [lowerUnipotent, SpecialLinearGroup.transvection_coe]

/-- Membership in `U⁺` for `SL₂`. -/
theorem mem_unipotent_two (g : G2) (hb : Function.Injective (id : Fin 2 → Fin 2)) :
    g ∈ unitriangularSubgroup (R := ℚ) id hb ↔ (g : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0 ∧
      (g : Matrix (Fin 2) (Fin 2) ℚ) 0 0 = 1 ∧ (g : Matrix (Fin 2) (Fin 2) ℚ) 1 1 = 1 := by
  simp only [unitriangularSubgroup, diagonalHom, Subgroup.mem_map, MonoidHom.mem_ker]
  simp [funext_iff, Fin.forall_fin_two]
  rw [show g ∈ blockTriangularSubgroup id ↔ _ from mem_upperBorel_two g]
  tauto

/-- `y(1) ∈ B⁻`. -/
theorem lowerUnipotent_mem : lowerUnipotent (1 : ℚ) ∈ (lowerBorel : Subgroup G2) := by
  rw [mem_lowerBorel_two, lowerUnipotent_coe]; simp

/-- `x(1) ∈ B⁺`. -/
theorem upperUnipotent_mem : upperUnipotent (1 : ℚ) ∈ (upperBorel : Subgroup G2) := by
  rw [mem_upperBorel_two, upperUnipotent_coe]; simp

/-- For `SL₂(ℚ)`, `Φ(y(1)) = x(1)` (`y(1)U⁺ = x(1)w̄₀U⁺`); catches `Φ` built with `w = 1`
in place of `w̄₀`, or with the two embeddings exchanged.
Catalogue: qt-con-two-positive-structures-on-g-u-via-borel-embeddings-and-the. -/
theorem borelComparison_lowerUnipotent_one :
    ∃ h : (borelComparison (n := 1) (K := ℚ) ⟨lowerUnipotent 1, lowerUnipotent_mem⟩).Dom,
      (((borelComparison (n := 1) (K := ℚ) ⟨lowerUnipotent 1, lowerUnipotent_mem⟩).get h :
        (upperBorel : Subgroup G2)) : G2) = upperUnipotent 1 := by
  have uniq : ∀ c : (upperBorel : Subgroup G2), ((c : G2) * w0)⁻¹ * (lowerUnipotent 1 * 1) ∈
      unitriangularSubgroup (R := ℚ) id Function.injective_id → (c : G2) = upperUnipotent 1 := by
    intro c hc'
    rw [mem_unipotent_two] at hc'
    have hc0 := (mem_upperBorel_two (c : G2)).mp c.2
    have hdet := (c : G2).2
    rw [Matrix.det_fin_two] at hdet
    simp [w0_coe, coe_inv, adjugate_fin_two, mul_apply, Fin.sum_univ_two, hc0] at hc'
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hc0] <;> linarith
  have dom :
      (borelComparison (n := 1) (K := ℚ) ⟨lowerUnipotent 1, lowerUnipotent_mem⟩).Dom := by
    refine ⟨⟨upperUnipotent 1, upperUnipotent_mem⟩, QuotientGroup.eq.mpr ?_⟩
    rw [mem_unipotent_two]
    simp [w0_coe, coe_inv, adjugate_fin_two, mul_apply, Fin.sum_univ_two]
  exact ⟨dom, uniq _ (QuotientGroup.eq.mp (Exists.choose_spec dom))⟩

/-- Degenerate: for `SL₂(ℚ)`, `Φ` is undefined at `1` (`1 ∉ B⁺w̄₀U⁺`); catches a total `Φ` or
one built with `w = 1` (then `Φ(1) = 1`).
Catalogue: qt-con-two-positive-structures-on-g-u-via-borel-embeddings-and-the. -/
theorem borelComparison_one_not_dom :
    ¬ (borelComparison (n := 1) (K := ℚ) (1 : (lowerBorel : Subgroup G2))).Dom := by
  rintro ⟨c, hc⟩
  have hc' : ((c : G2) * w0)⁻¹ * (((1 : (lowerBorel : Subgroup G2)) : G2) * 1) ∈
      unitriangularSubgroup (R := ℚ) id Function.injective_id := QuotientGroup.eq.mp hc
  rw [mem_unipotent_two] at hc'
  have hc0 := (mem_upperBorel_two (c : G2)).mp c.2
  have hdet := (c : G2).2
  rw [Matrix.det_fin_two] at hdet
  simp [w0_coe, coe_inv, adjugate_fin_two, mul_apply, Fin.sum_univ_two, hc0] at hc'

/-- For `SL₂(ℚ)`, `β₁⁺ : B⁺ → G/U⁺`, `b ↦ bw̄₀U⁺`, is injective (catches `w = 1`: `bU⁺` forgets
the unipotent part of `b`).
Catalogue: qt-con-two-positive-structures-on-g-u-via-borel-embeddings-and-the. -/
theorem borelEmbedding_injective_two :
    Function.Injective (borelEmbedding (n := 1) (K := ℚ)
      (unitriangularSubgroup id Function.injective_id) upperBorel w0) := by
  intro b b' h
  have h' : ((b : G2) * w0)⁻¹ * ((b' : G2) * w0) ∈
      unitriangularSubgroup (R := ℚ) id Function.injective_id := QuotientGroup.eq.mp h
  rw [mem_unipotent_two] at h'
  have hb := (mem_upperBorel_two (b : G2)).mp b.2
  have hb' := (mem_upperBorel_two (b' : G2)).mp b'.2
  have hd := (b : G2).2
  have hd' := (b' : G2).2
  rw [Matrix.det_fin_two] at hd hd'
  simp [w0_coe, coe_inv, adjugate_fin_two, mul_apply, Fin.sum_univ_two, hb, hb'] at h'
  obtain ⟨h1, h2, h3⟩ := h'
  rw [hb, MulZeroClass.mul_zero, sub_zero] at hd
  apply Subtype.ext; apply Subtype.ext
  set p := ((b : G2) : Matrix (Fin 2) (Fin 2) ℚ) 0 0
  set q := ((b : G2) : Matrix (Fin 2) (Fin 2) ℚ) 0 1
  set r := ((b : G2) : Matrix (Fin 2) (Fin 2) ℚ) 1 1
  set p' := ((b' : G2) : Matrix (Fin 2) (Fin 2) ℚ) 0 0
  set q' := ((b' : G2) : Matrix (Fin 2) (Fin 2) ℚ) 0 1
  set r' := ((b' : G2) : Matrix (Fin 2) (Fin 2) ℚ) 1 1
  ext i j
  fin_cases i <;> fin_cases j
  · show p = p'; linear_combination (-p) * h3 + p' * hd
  · show q = q'; linear_combination p * h1 - q * h2 + q' * hd
  · exact hb.trans hb'.symm
  · show r = r'; linear_combination (-r) * h2 + r' * hd

end SL2

namespace FlagConfigurationFunctor
variable {n : ℕ} {C : Type} [CircularOrder C] (F : FlagConfigurationFunctor n C)
variable (P : Type w) [ClusterAlgebra.CoefficientSemifield P]

/-- `Res` along `f` depends only on `f`. -/
theorem resPoints_congr {s t : Finset C} {f g : s → t} (hfg : f = g) (hf : Function.Injective f)
    (hf' : ∀ a b c, sbtw a b c → sbtw (f a) (f b) (f c)) (hg : Function.Injective g)
    (hg' : ∀ a b c, sbtw a b c → sbtw (g a) (g b) (g c)) :
    F.resPoints P f hf hf' = F.resPoints P g hg hg' := by
  subst hfg; rfl

/-- `Res` along the identity of `s` is the identity of `Conf_s(B)(P)` (catches a structure
without the functor law `Res_id = id`).
Catalogue: qt-con-restriction-map-and-the-configuration-functor-on-finite-cycl. -/
theorem resPoints_id (s : Finset C) (x : (F.torus s).Point P) :
    F.resPoints P (id : s → s) Function.injective_id (fun _ _ _ h => h) x = x := by
  simp only [resPoints]
  rw [F.res_id, CategoryTheory.Functor.map_id]; rfl

/-- `Res_{g ∘ f} = Res_f ∘ Res_g` on `P`-points (catches the covariant order `Res_g ∘ Res_f`, or a
`Res` that ignores its map).
Catalogue: qt-con-restriction-map-and-the-configuration-functor-on-finite-cycl. -/
theorem resPoints_comp {s t u : Finset C} (f : s → t) (g : t → u) (hf : Function.Injective f)
    (hf' : ∀ a b c, sbtw a b c → sbtw (f a) (f b) (f c)) (hg : Function.Injective g)
    (hg' : ∀ a b c, sbtw a b c → sbtw (g a) (g b) (g c)) (x : (F.torus u).Point P) :
    F.resPoints P (g ∘ f) (hg.comp hf) (fun a b c h => hg' _ _ _ (hf' a b c h)) x =
      F.resPoints P f hf hf' (F.resPoints P g hg hg' x) := by
  simp only [resPoints]
  rw [F.res_comp f g hf hf' hg hg', CategoryTheory.Functor.map_comp]; rfl

/-- Degenerate: `Conf_∅(B)(ℝ>0)` is at most a point (catches a chart whose `ℝ>0`-points are not
pinned to `Conf⁺_s(B)`).
Catalogue: qt-con-restriction-map-and-the-configuration-functor-on-finite-cycl. -/
theorem subsingleton_torus_empty : Subsingleton ((F.torus ∅).Point {x : ℝ // 0 < x}) := by
  have : IsEmpty (↥(∅ : Finset C)) := ⟨fun c => Finset.notMem_empty c.1 c.2⟩
  exact (F.realPoints ∅).subsingleton

/-- For a point of `Conf_C(B)(P)`, `Res_f(x_t)` only depends on `f` as a map `s → C` (catches
`Conf_C(B)(P)` without the compatibility of the family).
Catalogue: qt-con-extension-of-the-configuration-functor-to-the-category-cyc-a. -/
theorem resPoints_eq_of_val {x : (s : Finset C) → (F.torus s).Point P} (hx : x ∈ F.points P)
    {s t t' : Finset C} (f : s → t) (f' : s → t') (hf : Function.Injective f)
    (hf₁ : ∀ a b c, sbtw a b c → sbtw (f a) (f b) (f c)) (hf' : Function.Injective f')
    (hf'₁ : ∀ a b c, sbtw a b c → sbtw (f' a) (f' b) (f' c)) (h : ∀ c, (f c).1 = (f' c).1) :
    F.resPoints P f hf hf₁ (x t) = F.resPoints P f' hf' hf'₁ (x t') := by
  classical
  rw [← hx t (t ∪ t') Finset.subset_union_left, ← hx t' (t ∪ t') Finset.subset_union_right]
  refine (F.resPoints_comp P _ _ _ _ _ _ _).symm.trans
    (Eq.trans ?_ (F.resPoints_comp P _ _ _ _ _ _ _))
  exact congrFun (F.resPoints_congr P (funext fun c => Subtype.ext (h c)) _ _ _ _) _

/-- Degenerate: over the empty cyclic set every family is a point of `Conf_C(B)(P)` (catches a
compatibility condition that is not vacuous on `∅`).
Catalogue: qt-con-extension-of-the-configuration-functor-to-the-category-cyc-a. -/
theorem points_of_isEmpty [IsEmpty C] : F.points P = Set.univ := by
  refine Set.eq_univ_of_forall fun x s t h => ?_
  obtain rfl : s = t := Finset.ext fun c => isEmptyElim c
  exact F.resPoints_id P s (x s)

/-- Degenerate: for a trivial group, `Conf_{C,π}(B)(P) = Conf_C(B)(P)` (catches an equivariance
condition that is not vacuous for `π = 1`, or `Conf_C(B)(P)` without compatibility).
Catalogue: qt-def-equivariant-k-positive-configurations-of-flags. -/
theorem equivariantPoints_of_subsingleton (π : Type*) [Group π] [Subsingleton π]
    [MulAction π C] (hπ : ∀ (γ : π) (a b c : C), sbtw a b c → sbtw (γ • a) (γ • b) (γ • c)) :
    F.equivariantPoints P π hπ = F.points P := by
  refine Set.Subset.antisymm (fun x hx => hx.1) fun x hx => ⟨hx, fun γ s t h => ?_⟩
  obtain rfl := Subsingleton.elim γ 1
  have hst : s ⊆ t := fun c hc => by simpa using h c hc
  rw [← hx s t hst]
  exact congrFun (F.resPoints_congr P (funext fun c => Subtype.ext (one_smul π c.1)) _ _ _ _) _

/-- `γ ↦ translate γ` is an action on `Conf_C(B)(P)`: `(γδ)x = γ(δx)` (catches translation by
`γ` instead of `γ⁻¹`, an anti-action).
Catalogue: qt-con-action-on-the-set-of-equivariant-k-positive-configurations. -/
theorem translate_mul {Γ : Type*} [Group Γ] [MulAction Γ C]
    (hΓ : ∀ (γ : Γ) (a b c : C), sbtw a b c → sbtw (γ • a) (γ • b) (γ • c)) (γ δ : Γ)
    {x : (s : Finset C) → (F.torus s).Point P} (hx : x ∈ F.points P) :
    F.translate P hΓ (γ * δ) x = F.translate P hΓ γ (F.translate P hΓ δ x) := by
  funext s
  simp only [translate]
  refine Eq.trans ?_ (F.resPoints_comp P _ _ _ _ _ _ _)
  refine F.resPoints_eq_of_val P hx _ _ _ _ _ _ fun c => ?_
  show (γ * δ)⁻¹ • c.1 = δ⁻¹ • γ⁻¹ • c.1
  rw [_root_.mul_inv_rev, SemigroupAction.mul_smul]

/-- Restrictions along maps with the same values into equal finite sets agree. -/
theorem resPoints_heq (x : (s : Finset C) → (F.torus s).Point P) {s t t' : Finset C}
    (h : t = t') (f : s → t) (f' : s → t') (hf : Function.Injective f)
    (hf' : ∀ a b c, sbtw a b c → sbtw (f a) (f b) (f c)) (hg : Function.Injective f')
    (hg' : ∀ a b c, sbtw a b c → sbtw (f' a) (f' b) (f' c)) (hv : ∀ c, (f c : C) = f' c) :
    F.resPoints P f hf hf' (x t) = F.resPoints P f' hg hg' (x t') := by
  subst h
  exact congrFun (F.resPoints_congr P (funext fun c => Subtype.ext (hv c)) _ _ _ _) _

/-- Degenerate: the identity of `Γ` acts as the identity on every family (catches a translate
reading the family at another finite set, or along a non-identity map, for `γ = 1`).
Catalogue: qt-con-action-on-the-set-of-equivariant-k-positive-configurations. -/
theorem translate_one {Γ : Type*} [Group Γ] [MulAction Γ C]
    (hΓ : ∀ (γ : Γ) (a b c : C), sbtw a b c → sbtw (γ • a) (γ • b) (γ • c))
    (x : (s : Finset C) → (F.torus s).Point P) : F.translate P hΓ 1 x = x := by
  funext s
  exact (F.resPoints_heq P x (t' := s) (by ext; simp) _ id _ _ Function.injective_id
    (fun _ _ _ h => h) (fun c => by simp)).trans (F.resPoints_id P _ _)

/-- The action preserves `Conf_C(B)(P)` (catches a translate mixing `γ` and `γ⁻¹` between the
index set and the restriction map).
Catalogue: qt-con-action-on-the-set-of-equivariant-k-positive-configurations. -/
theorem translate_mem_points {Γ : Type*} [Group Γ] [MulAction Γ C]
    (hΓ : ∀ (γ : Γ) (a b c : C), sbtw a b c → sbtw (γ • a) (γ • b) (γ • c)) (γ : Γ)
    {x : (s : Finset C) → (F.torus s).Point P} (hx : x ∈ F.points P) :
    F.translate P hΓ γ x ∈ F.points P := by
  intro s t hst
  have hsub : Finset.map (MulAction.toPerm γ⁻¹).toEmbedding s ⊆
      Finset.map (MulAction.toPerm γ⁻¹).toEmbedding t := Finset.map_subset_map.mpr hst
  simp only [translate]
  rw [← hx _ _ hsub]
  refine (F.resPoints_comp P _ _ _ _ _ _ _).symm.trans
    (Eq.trans ?_ (F.resPoints_comp P _ _ _ _ _ _ _))
  exact F.resPoints_heq P x rfl _ _ _ _ _ _ (fun c => rfl)

/-- `Conf_{C,Γ}(B)(P)` is the set of invariants of `Γ` acting on `Conf_C(B)(P)` (the source's
definition; catches a dropped or one-sided equivariance condition).
Catalogue: qt-def-equivariant-k-positive-configurations-of-flags. -/
theorem mem_equivariantPoints_iff {Γ : Type*} [Group Γ] [MulAction Γ C]
    (hΓ : ∀ (γ : Γ) (a b c : C), sbtw a b c → sbtw (γ • a) (γ • b) (γ • c))
    (x : (s : Finset C) → (F.torus s).Point P) :
    x ∈ F.equivariantPoints P Γ hΓ ↔ x ∈ F.points P ∧ ∀ γ, F.translate P hΓ γ x = x := by
  refine ⟨fun hx => ⟨hx.1, fun γ => funext fun s =>
    hx.2 γ⁻¹ s _ fun c hc => Finset.mem_map_of_mem _ hc⟩, fun hx => ⟨hx.1, fun γ s t h => ?_⟩⟩
  rw [← congrFun (hx.2 γ⁻¹) s]
  refine F.resPoints_eq_of_val P hx.1 _ _ _ _ _ _ fun c => ?_
  show γ • c.1 = γ⁻¹⁻¹ • c.1
  rw [_root_.inv_inv]

/-- With `Γ` acting on `π` compatibly (`γ(pc) = (γp)(γc)`), `γ ∈ Γ` preserves
`Conf_{C,π}(B)(P)` (FG §6.8, Remark 2); catches an anti-action or a missing equivariance.
Catalogue: qt-con-action-on-the-set-of-equivariant-k-positive-configurations. -/
theorem translate_mem_equivariantPoints {Γ π : Type*} [Group Γ] [Group π] [MulAction Γ C]
    [MulAction π C] [MulDistribMulAction Γ π]
    (hΓ : ∀ (γ : Γ) (a b c : C), sbtw a b c → sbtw (γ • a) (γ • b) (γ • c))
    (hπ : ∀ (γ : π) (a b c : C), sbtw a b c → sbtw (γ • a) (γ • b) (γ • c))
    (hcomp : ∀ (γ : Γ) (p : π) (c : C), γ • (p • c) = (γ • p) • (γ • c)) (γ : Γ)
    {x : (s : Finset C) → (F.torus s).Point P} (hx : x ∈ F.equivariantPoints P π hπ) :
    F.translate P hΓ γ x ∈ F.equivariantPoints P π hπ := by
  rw [mem_equivariantPoints_iff] at hx ⊢
  refine ⟨F.translate_mem_points P hΓ γ hx.1, fun p => ?_⟩
  have key : F.translate P hπ p (F.translate P hΓ γ x) =
      F.translate P hΓ γ (F.translate P hπ (γ⁻¹ • p) x) := by
    funext s
    simp only [translate]
    refine (F.resPoints_comp P _ _ _ _ _ _ _).symm.trans
      (Eq.trans ?_ (F.resPoints_comp P _ _ _ _ _ _ _))
    refine F.resPoints_eq_of_val P hx.1 _ _ _ _ _ _ fun c => ?_
    show γ⁻¹ • p⁻¹ • c.1 = (γ⁻¹ • p)⁻¹ • γ⁻¹ • c.1
    rw [hcomp, smul_inv']
  rw [key, hx.2]

/-- If `Γ` acts trivially on `C`, it acts trivially on `Conf_C(B)(P)`. -/
theorem translate_eq_self_of_trivial {Γ : Type*} [Group Γ] [MulAction Γ C]
    (hΓ : ∀ (γ : Γ) (a b c : C), sbtw a b c → sbtw (γ • a) (γ • b) (γ • c))
    (htriv : ∀ (γ : Γ) (c : C), γ • c = c) (γ : Γ)
    {x : (s : Finset C) → (F.torus s).Point P} (hx : x ∈ F.points P) :
    F.translate P hΓ γ x = x := by
  funext s
  exact (F.resPoints_eq_of_val P hx _ (id : s → s) _ _ Function.injective_id
    (fun _ _ _ h => h) fun c => htriv γ⁻¹ c.1).trans (F.resPoints_id P s (x s))

/-- Degenerate: if `π` acts trivially on `C`, `Conf_{C,π}(B)(P) = Conf_C(B)(P)` (catches an
equivariance condition comparing `x_s` with a restriction along the wrong map).
Catalogue: qt-def-equivariant-k-positive-configurations-of-flags. -/
theorem equivariantPoints_of_trivial {π : Type*} [Group π] [MulAction π C]
    (hπ : ∀ (γ : π) (a b c : C), sbtw a b c → sbtw (γ • a) (γ • b) (γ • c))
    (htriv : ∀ (γ : π) (c : C), γ • c = c) :
    F.equivariantPoints P π hπ = F.points P := by
  ext x
  rw [mem_equivariantPoints_iff]
  exact ⟨fun h => h.1, fun hx => ⟨hx, fun γ => F.translate_eq_self_of_trivial P hπ htriv γ hx⟩⟩

/-- Degenerate: if `π` acts trivially, `X⁺ = Conf_{C,π}(B)(ℝ>0)` is all of `Conf_C(B)(ℝ>0)`
(catches a condition on `X⁺` beyond `π`-invariance).
Catalogue: qt-def-higher-teichm-ller-space-2. -/
theorem equivariantPoints_posReal_of_trivial {π : Type*} [Group π] [MulAction π C]
    (hπ : ∀ (γ : π) (a b c : C), sbtw a b c → sbtw (γ • a) (γ • b) (γ • c))
    (htriv : ∀ (γ : π) (c : C), γ • c = c) :
    F.equivariantPoints {x : ℝ // 0 < x} π hπ = F.points {x : ℝ // 0 < x} :=
  F.equivariantPoints_of_trivial _ hπ htriv

/-- Degenerate: if `π` acts trivially, the `A`-laminations are all of `Conf_C(B)(A^t)` (catches
laminations carrying a condition beyond `π`-invariance).
Catalogue: qt-def-higher-teichm-ller-space-lamination-space. -/
theorem laminations_of_trivial {π : Type*} [Group π] [MulAction π C]
    (hπ : ∀ (γ : π) (a b c : C), sbtw a b c → sbtw (γ • a) (γ • b) (γ • c))
    (htriv : ∀ (γ : π) (c : C), γ • c = c)
    (A : Type) [AddCommGroup A] [LinearOrder A] [IsOrderedAddMonoid A] :
    F.laminations π hπ A = F.points (MaxPlusTropical A) :=
  F.equivariantPoints_of_trivial _ hπ htriv

/-- The `A`-laminations are `π`-invariant: `γx = x` (catches laminations without
`π`-invariance, i.e. all tropical points of `Conf_C(B)`).
Catalogue: qt-def-higher-teichm-ller-space-lamination-space. -/
theorem laminations_invariant {π : Type*} [Group π] [MulAction π C]
    (hπ : ∀ (γ : π) (a b c : C), sbtw a b c → sbtw (γ • a) (γ • b) (γ • c))
    (A : Type) [AddCommGroup A] [LinearOrder A] [IsOrderedAddMonoid A]
    {x : (s : Finset C) → (F.torus s).Point (MaxPlusTropical A)}
    (hx : x ∈ F.laminations π hπ A) (γ : π) : F.translate (MaxPlusTropical A) hπ γ x = x :=
  ((F.mem_equivariantPoints_iff _ hπ x).mp hx).2 γ

/-- Restriction along `D ⊆ E` maps `Conf_E(B)(P)` to `Conf_D(B)(P)` (catches a restriction that
reads the family at sets not contained in `E`).
Catalogue: qt-con-extension-of-the-configuration-functor-to-the-category-cyc-a. -/
theorem restrictPoints_mem_pointsOn {D E : Set C} (h : D ⊆ E)
    {x : (s : {s : Finset C // (s : Set C) ⊆ E}) → (F.torus s.1).Point P}
    (hx : x ∈ F.pointsOn P E) : F.restrictPoints P h x ∈ F.pointsOn P D :=
  fun s t hst => hx ⟨s.1, s.2.trans h⟩ ⟨t.1, t.2.trans h⟩ hst

/-- `Conf_C(B)(P)` is `Conf_D(B)(P)` at `D = C` (catches `pointsOn` or `points` without the
compatibility of the family).
Catalogue: qt-con-extension-of-the-configuration-functor-to-the-category-cyc-a. -/
theorem mem_points_iff_mem_pointsOn_univ (x : (s : Finset C) → (F.torus s).Point P) :
    x ∈ F.points P ↔
      (fun s : {s : Finset C // (s : Set C) ⊆ Set.univ} => x s.1) ∈ F.pointsOn P Set.univ :=
  ⟨fun hx _ _ h => hx _ _ h, fun hx s t h =>
    hx ⟨s, Set.subset_univ _⟩ ⟨t, Set.subset_univ _⟩ h⟩

/-- A homomorphism of semifields maps `Conf_{C,π}(B)(P)` to `Conf_{C,π}(B)(Q)` (so
`L(ℤ) → L(ℚ) → L(ℝ)`, Definition 6.7 (ii), is stateable); catches a map of points that does not
commute with `Res`.
Catalogue: qt-def-higher-teichm-ller-space-lamination-space. -/
theorem mapPoints_mem_equivariantPoints {Q : Type w} [ClusterAlgebra.CoefficientSemifield Q]
    (φ : P →* Q) (hφ : ∀ a b, φ (a + b) = φ a + φ b) {π : Type*} [Group π] [MulAction π C]
    (hπ : ∀ (γ : π) (a b c : C), sbtw a b c → sbtw (γ • a) (γ • b) (γ • c))
    {x : (s : Finset C) → (F.torus s).Point P} (hx : x ∈ F.equivariantPoints P π hπ) :
    F.mapPoints P φ hφ x ∈ F.equivariantPoints Q π hπ :=
  ⟨fun s t h => PositiveTorus.Point.ext (funext fun f =>
      congrArg (fun l : (F.torus s).Point P => φ (l.toFun f)) (hx.1 s t h)),
    fun γ s t h => PositiveTorus.Point.ext (funext fun f =>
      congrArg (fun l : (F.torus s).Point P => φ (l.toFun f)) (hx.2 γ s t h))⟩

/-- Degenerate: the identity of `P` maps every family to itself (catches a map of points that
ignores `φ` or the point).
Catalogue: qt-con-extension-of-the-configuration-functor-to-the-category-cyc-a. -/
theorem mapPoints_id (x : (s : Finset C) → (F.torus s).Point P) :
    F.mapPoints P (MonoidHom.id P) (fun _ _ => rfl) x = x :=
  rfl

/-- `comap g ∘ comap f = comap (f ∘ g)` on configurations. -/
theorem configurationSpace_comap_comap {G X A B D : Type*} [Group G] [MulAction G X]
    (f : B → A) (g : D → B) (y : configurationSpace G X A) :
    configurationSpace.comap g (configurationSpace.comap f y) =
      configurationSpace.comap (f ∘ g) y :=
  Quotient.inductionOn y fun _ => rfl

/-- `comap id` is the identity on configurations. -/
theorem configurationSpace_comap_id {G X A : Type*} [Group G] [MulAction G X]
    (y : configurationSpace G X A) : configurationSpace.comap id y = y :=
  Quotient.inductionOn y fun _ => rfl

/-- Restricting a positive configuration along a cyclic injection keeps it positive. -/
theorem comap_mem_positiveMapConfigurations {D D' : Type*} [CircularOrder D] [CircularOrder D']
    {y : configurationSpace SL(n + 1, ℝ) (FlagVariety n ℝ) D}
    (hy : y ∈ positiveMapConfigurations n D) (ι : D' → D) (hι : Function.Injective ι)
    (hι' : ∀ a b c, sbtw a b c → sbtw (ι a) (ι b) (ι c)) :
    configurationSpace.comap ι y ∈ positiveMapConfigurations n D' := by
  obtain ⟨β, hβ, rfl⟩ := hy
  exact ⟨β ∘ ι, fun k x hx hs => hβ k (ι ∘ x) (hι.comp hx)
    (fun i j l hij hjl => hι' _ _ _ (hs i j l hij hjl)), rfl⟩

section Finite
variable [Fintype C] {π : Type*} [Group π] [MulAction π C]
  (hπ : ∀ (γ : π) (a b c : C), sbtw a b c → sbtw (γ • a) (γ • b) (γ • c))

/-- `C → Finset.univ`. -/
abbrev univEmb (C : Type) [Fintype C] : C → (Finset.univ : Finset C) :=
  fun c => ⟨c, Finset.mem_univ c⟩

/-- `x ∈ Conf_{C,π}(B)(ℝ>0)` read on `C` through `realPoints` at `s = C`. -/
def toHigherTeichmuller (x : F.equivariantPoints {x : ℝ // 0 < x} π hπ) :
    higherTeichmullerSpace n C π :=
  ⟨configurationSpace.comap (univEmb C) (F.realPoints _ (x.1 Finset.univ)).1,
    comap_mem_positiveMapConfigurations (F.realPoints _ (x.1 Finset.univ)).2 (univEmb C)
      (fun a b h => congrArg Subtype.val h) (fun _ _ _ h => h), fun γ => by
      have e1 := x.2.2 γ⁻¹ Finset.univ Finset.univ (fun c _ => Finset.mem_univ _)
      have e3 := (F.realPoints_res (s := Finset.univ) (t := Finset.univ)
        (fun c => ⟨γ⁻¹ • c.1, Finset.mem_univ _⟩) _ (fun _ _ _ h => hπ γ⁻¹ _ _ _ h)
        (x.1 Finset.univ)).symm.trans
        (congrArg (fun z => (F.realPoints Finset.univ z).1) e1)
      rw [configurationSpace_comap_comap]
      exact (configurationSpace_comap_comap _ (univEmb C) _).symm.trans
        (congrArg (configurationSpace.comap (univEmb C)) e3)⟩

/-- The family of `realPoints`-preimages of the restrictions of `y ∈ X⁺`. -/
def ofHigherTeichmuller (y : higherTeichmullerSpace n C π) :
    F.equivariantPoints {x : ℝ // 0 < x} π hπ :=
  ⟨fun s => (F.realPoints s).symm ⟨configurationSpace.comap (fun c : s => (c : C)) y.1,
      comap_mem_positiveMapConfigurations y.2.1 _ Subtype.val_injective (fun _ _ _ h => h)⟩,
    fun s t h => (F.realPoints s).injective (Subtype.ext (by
      refine (F.realPoints_res _ _ _ _).trans ?_
      simp only [Equiv.apply_symm_apply, configurationSpace_comap_comap]
      rfl)), fun γ s t h => (F.realPoints s).injective (Subtype.ext (by
      refine (F.realPoints_res _ _ _ _).trans ?_
      simp only [Equiv.apply_symm_apply, configurationSpace_comap_comap]
      have hy := y.2.2 γ⁻¹
      simp only [inv_inv] at hy
      conv_rhs => rw [← hy]
      rw [configurationSpace_comap_comap]
      rfl))⟩

/-- Characterisation (Definition 6.7 (i), Definition 1.6), for a finite cyclic set `C`:
`Conf_{C,π}(B)(ℝ>0)` is `X⁺ = higherTeichmullerSpace n C π`, compatibly with `realPoints`
(catches a dropped equivariance condition or a `Res` that is not restriction on `ℝ>0`-points).
Catalogue: qt-def-higher-teichm-ller-space-2. -/
theorem equivariantPoints_equiv_higherTeichmullerSpace :
    ∃ e : F.equivariantPoints {x : ℝ // 0 < x} π hπ ≃ higherTeichmullerSpace n C π,
      ∀ x (s : Finset C), (F.realPoints s (x.1 s)).1 =
        configurationSpace.comap (fun c : s => (c : C)) (e x).1 := by
  refine ⟨⟨F.toHigherTeichmuller hπ, F.ofHigherTeichmuller hπ, fun x => ?_, fun y => ?_⟩,
    fun x s => ?_⟩
  · refine Subtype.ext (funext fun s => (F.realPoints s).injective (Subtype.ext ?_))
    simp only [ofHigherTeichmuller, toHigherTeichmuller, Equiv.apply_symm_apply,
      configurationSpace_comap_comap]
    rw [← x.2.1 s Finset.univ (Finset.subset_univ s)]
    exact (F.realPoints_res _ _ _ _).symm
  · refine Subtype.ext ?_
    simp only [ofHigherTeichmuller, toHigherTeichmuller, Equiv.apply_symm_apply,
      configurationSpace_comap_comap]
    exact configurationSpace_comap_id _
  · show _ = configurationSpace.comap _ (configurationSpace.comap (univEmb C) _)
    rw [configurationSpace_comap_comap, ← x.2.1 s Finset.univ (Finset.subset_univ s)]
    exact F.realPoints_res _ _ _ _

end Finite

end FlagConfigurationFunctor

/-- A `ρ`-equivariant `ψ` (`ψ(ga) = u_g ψ(a)`) satisfies the gluing requirement (catches the
requirement read as equality of maps rather than of configurations).
Catalogue: qt-def-gluing-requirement-for-consistency-of-the-infinite-gluing-co. -/
theorem isGluingConsistent_of_equivariant {n : ℕ} (Γ : Subgroup (GL (Fin 2) ℝ))
    (A : Set (OnePoint ℝ)) (ψ : OnePoint ℝ → FlagVariety n ℝ)
    (h : ∀ g ∈ Γ, ∃ u : SL(n + 1, ℝ), ∀ a, ψ (g • a) = u • ψ a) : IsGluingConsistent Γ A ψ := by
  intro g hg
  obtain ⟨u, hu⟩ := h g hg
  exact Quotient.sound ⟨u, funext fun a => (hu a.1).symm⟩

/-- Degenerate: the gluing requirement is empty for the empty boundary (catches a requirement
that constrains `ψ` off `A`).
Catalogue: qt-def-gluing-requirement-for-consistency-of-the-infinite-gluing-co. -/
theorem isGluingConsistent_empty {n : ℕ} (Γ : Subgroup (GL (Fin 2) ℝ))
    (ψ : OnePoint ℝ → FlagVariety n ℝ) : IsGluingConsistent Γ ∅ ψ :=
  fun _ _ => congrArg _ (funext fun a => a.2.elim)

end Matrix.SpecialLinearGroup

namespace Set

/-- `P = (0, 2, 3)`, a cyclic subset of `P¹(ℤ)`. -/
abbrev gluePieceP : Set (OnePoint ℤ) :=
  {((0 : ℤ) : OnePoint ℤ), ((2 : ℤ) : OnePoint ℤ), ((3 : ℤ) : OnePoint ℤ)}

/-- `Q = (2, 0, 1)`, a cyclic subset of `P¹(ℤ)`. -/
abbrev gluePieceQ : Set (OnePoint ℤ) :=
  {((0 : ℤ) : OnePoint ℤ), ((1 : ℤ) : OnePoint ℤ), ((2 : ℤ) : OnePoint ℤ)}

/-- In `P * Q` with `p₊ = 0`, `p₋ = 2`, the point `q₁ = 1` of `Q` is kept (catches the
two arcs swapped).
Catalogue: qt-con-gluing-two-cyclic-sets-along-a-shared-two-element-subset. -/
theorem one_mem_cyclicGlue :
    ((1 : ℤ) : OnePoint ℤ) ∈
      cyclicGlue gluePieceP gluePieceQ ((0 : ℤ) : OnePoint ℤ) ((2 : ℤ) : OnePoint ℤ) :=
  Or.inl ⟨Or.inr (Or.inl rfl), Or.inl ⟨WithTop.coe_le_coe.2 (by norm_num),
    WithTop.coe_le_coe.2 (by norm_num)⟩⟩

/-- In `P * Q` with `p₊ = 0`, `p₋ = 2`, the point `p₁ = 3` of `P` is kept (catches the
two arcs swapped).
Catalogue: qt-con-gluing-two-cyclic-sets-along-a-shared-two-element-subset. -/
theorem three_mem_cyclicGlue :
    ((3 : ℤ) : OnePoint ℤ) ∈
      cyclicGlue gluePieceP gluePieceQ ((0 : ℤ) : OnePoint ℤ) ((2 : ℤ) : OnePoint ℤ) :=
  Or.inr ⟨Or.inr (Or.inr rfl), Or.inr (Or.inr ⟨WithTop.coe_le_coe.2 (by norm_num),
    WithTop.coe_le_coe.2 (by norm_num)⟩)⟩

/-- `Q' = (2, 5, 0, 1)`, a cyclic subset of `P¹(ℤ)`, with `5` on the arc from `2` to `0`. -/
abbrev gluePieceQ' : Set (OnePoint ℤ) :=
  {((0 : ℤ) : OnePoint ℤ), ((1 : ℤ) : OnePoint ℤ), ((2 : ℤ) : OnePoint ℤ), ((5 : ℤ) : OnePoint ℤ)}

/-- With `p₊ = 0`, `p₋ = 2`, the point `5` of `Q'` on the arc from `p₋` to `p₊`, not in `P`,
is dropped from `P * Q'` (catches a gluing that keeps all of `Q`, e.g. `P ∪ Q`).
Catalogue: qt-con-gluing-two-cyclic-sets-along-a-shared-two-element-subset. -/
theorem five_notMem_cyclicGlue :
    ((5 : ℤ) : OnePoint ℤ) ∉
      cyclicGlue gluePieceP gluePieceQ' ((0 : ℤ) : OnePoint ℤ) ((2 : ℤ) : OnePoint ℤ) := by
  have hs : sbtw ((2 : ℤ) : OnePoint ℤ) ((5 : ℤ) : OnePoint ℤ) ((0 : ℤ) : OnePoint ℤ) :=
    Or.inr (Or.inr ⟨WithTop.coe_lt_coe.2 (by norm_num), WithTop.coe_lt_coe.2 (by norm_num)⟩)
  rintro (⟨-, h⟩ | ⟨h, -⟩)
  · exact sbtw_iff_not_btw.1 hs h
  · simp at h

/-- Degenerate: gluing two empty sets gives the empty set (catches a gluing that adds the marked
points `p₊`, `p₋` or other points not in `P ∪ Q`).
Catalogue: qt-con-gluing-two-cyclic-sets-along-a-shared-two-element-subset. -/
theorem cyclicGlue_empty {X : Type*} [CircularOrder X] (pp pm : X) :
    cyclicGlue (∅ : Set X) ∅ pp pm = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun _ h => h.elim (fun h => h.1) fun h => h.1

/-- Degenerate: gluing `P = Q = {p₊, p₋}` along `p₊, p₋` gives `{p₊, p₋}` (catches a gluing that
drops an endpoint of an arc, e.g. with open arcs `sbtw`).
Catalogue: qt-con-gluing-two-cyclic-sets-along-a-shared-two-element-subset. -/
theorem cyclicGlue_pair_self {X : Type*} [CircularOrder X] (pp pm : X) :
    cyclicGlue {pp, pm} {pp, pm} pp pm = {pp, pm} := by
  ext x
  refine ⟨fun h => h.elim (fun h => h.1) fun h => h.1, fun h => Or.inl ⟨h, ?_⟩⟩
  rcases h with rfl | rfl
  · exact btw_rfl_left
  · exact btw_rfl_right

end Set

namespace Subgroup

/-- Degenerate: for the trivial group the glued set is the closure of the piece (catches a glued
set adding points not coming from the pieces).
Catalogue: qt-con-1-s-and-g-s-glued-from-the-pieces-attached-to-s1-s2. -/
theorem gluedSet_bot (A : Set (OnePoint ℝ)) :
    (⊥ : Subgroup (GL (Fin 2) ℝ)).gluedSet A = _root_.closure A := by
  have : {x | ∃ g ∈ (⊥ : Subgroup (GL (Fin 2) ℝ)), ∃ a ∈ A, g • a = x} = A := by
    ext x
    refine ⟨?_, fun hx => ⟨1, one_mem _, x, hx, one_smul _ _⟩⟩
    rintro ⟨g, hg, a, ha, rfl⟩
    rw [Subgroup.mem_bot.1 hg, one_smul]
    exact ha
  rw [gluedSet, this]

/-- The glued set contains every `Γ`-translate of the pieces (catches a glued set without the
`Γ`-translates).
Catalogue: qt-con-1-s-and-g-s-glued-from-the-pieces-attached-to-s1-s2. -/
theorem smul_mem_gluedSet (Γ : Subgroup (GL (Fin 2) ℝ)) (A : Set (OnePoint ℝ))
    {g : GL (Fin 2) ℝ} (hg : g ∈ Γ) {a : OnePoint ℝ} (ha : a ∈ A) : g • a ∈ Γ.gluedSet A :=
  _root_.subset_closure ⟨g, hg, a, ha, rfl⟩

/-- `1 ∈ GL₂(ℝ)` is neither parabolic nor hyperbolic. -/
theorem one_not_parabolic_hyperbolic :
    ¬ (1 : GL (Fin 2) ℝ).IsParabolic ∧ ¬ (1 : GL (Fin 2) ℝ).IsHyperbolic := by
  refine ⟨fun h => h.1 ⟨1, by simp⟩, fun h => ?_⟩
  have h' : (0 : ℝ) < (1 : Matrix (Fin 2) (Fin 2) ℝ).discr := h
  rw [discr_fin_two, trace_one, det_one] at h'
  norm_num at h'

/-- The trivial group has empty limit set. -/
theorem limitSet_bot : (⊥ : Subgroup (GL (Fin 2) ℝ)).limitSet = ∅ := by
  have : ((⊥ : Subgroup (GL (Fin 2) ℝ)).extendedFareySet : Set (OnePoint ℝ)) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun c hc => ?_
    rcases hc with ⟨g, hg, hp, -⟩ | ⟨g, hg, -, hh, -⟩
    · rw [Subgroup.mem_bot.1 hg] at hp; exact one_not_parabolic_hyperbolic.1 hp
    · rw [Subgroup.mem_bot.1 hg] at hh; exact one_not_parabolic_hyperbolic.2 hh
  rw [limitSet, this, _root_.closure_empty]

/-- Degenerate: self-gluing the empty piece (`Γ' = 1`) gives nothing, even for `Γ = GL₂(ℝ)`
(catches self-gluing from `Λ(Γ)` instead of the piece `Λ(Γ')`).
Catalogue: qt-con-universal-cover-of-s-glued-from-two-copies-of-the-universal. -/
theorem selfGluedSet_top_bot :
    (⊤ : Subgroup (GL (Fin 2) ℝ)).selfGluedSet ⊥ = ∅ := by
  rw [selfGluedSet, gluedSet, limitSet_bot]
  have : {x | ∃ g ∈ (⊤ : Subgroup (GL (Fin 2) ℝ)), ∃ a ∈ (∅ : Set (OnePoint ℝ)), g • a = x} = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun _ ⟨_, _, _, ha, _⟩ => ha
  rw [this, _root_.closure_empty]

/-- The self-glued set contains the copy `Λ(Γ')` of `∂∞π₁(S')` (catches a self-gluing not built
on the piece `Λ(Γ')`).
Catalogue: qt-con-universal-cover-of-s-glued-from-two-copies-of-the-universal. -/
theorem limitSet_subset_selfGluedSet (Γ Γ' : Subgroup (GL (Fin 2) ℝ)) :
    Γ'.limitSet ⊆ Γ.selfGluedSet Γ' :=
  fun x hx => _root_.subset_closure (s := {x | ∃ g ∈ Γ, ∃ a ∈ Γ'.limitSet, g • a = x})
    ⟨1, Γ.one_mem, x, hx, one_smul _ _⟩

/-- Non-instance: no point is opposite to itself (catches a definition without `s ≠ s'`).
Catalogue: qt-def-opposite-points-in-g-s. -/
theorem not_isOppositePoint_self (Γ : Subgroup (GL (Fin 2) ℝ)) (s : OnePoint ℝ) :
    ¬ Γ.IsOppositePoint s s :=
  fun h => h.1 rfl

/-- Degenerate: the trivial group has no opposite points, no closed geodesics (catches a
definition without hyperbolicity of `g`).
Catalogue: qt-def-opposite-points-in-g-s. -/
theorem not_isOppositePoint_bot (s s' : OnePoint ℝ) :
    ¬ (⊥ : Subgroup (GL (Fin 2) ℝ)).IsOppositePoint s s' := by
  rintro ⟨-, g, hg, -, hh, -⟩
  rw [Subgroup.mem_bot.1 hg] at hh
  exact one_not_parabolic_hyperbolic.2 hh

/-- `diag(2, 1/2) ∈ GL₂(ℝ)`. -/
def diagTwo : GL (Fin 2) ℝ :=
  ⟨!![2, 0; 0, 1 / 2], !![1 / 2, 0; 0, 2], by rw [mul_fin_two, one_fin_two]; norm_num,
    by rw [mul_fin_two, one_fin_two]; norm_num⟩

/-- `0` and `∞` are opposite for any `Γ ∋ diag(2, 1/2)` (the axis `iℝ>0`); catches a
definition asking for the fixed points in the wrong order or for a parabolic `g`.
Catalogue: qt-def-opposite-points-in-g-s. -/
theorem isOppositePoint_zero_infty :
    (⊤ : Subgroup (GL (Fin 2) ℝ)).IsOppositePoint ((0 : ℝ) : OnePoint ℝ) OnePoint.infty := by
  refine ⟨OnePoint.coe_ne_infty 0, diagTwo, trivial, ?_, ?_, ?_, ?_⟩
  · simp only [diagTwo, one_div, GeneralLinearGroup.val_det_apply, det_fin_two_of, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, mul_inv_cancel₀, mul_zero, sub_zero, zero_lt_one]
  · show (0 : ℝ) < Matrix.discr _
    simp only [diagTwo, one_div, discr_fin_two, trace_fin_two, Fin.isValue, of_apply, cons_val',
      cons_val_zero, cons_val_fin_one, cons_val_one, det_fin_two_of, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, mul_inv_cancel₀, mul_zero, sub_zero, mul_one, sub_pos]
    norm_num
  · rw [OnePoint.smul_some_eq_ite]
    simp only [diagTwo, one_div, Fin.isValue, of_apply, cons_val', cons_val_zero,
      cons_val_fin_one, cons_val_one, mul_zero, zero_add, inv_eq_zero, OfNat.ofNat_ne_zero,
      reduceIte, add_zero, div_inv_eq_mul, zero_mul]
  · exact OnePoint.smul_infty_eq_self_iff.2 (by
      simp only [diagTwo, one_div, Fin.isValue, of_apply, cons_val', cons_val_zero,
        cons_val_fin_one, cons_val_one])

end Subgroup

namespace Matrix.SpecialLinearGroup.FourPointPrep

theorem le_two_of_strictMono {k : ℕ} {r : Fin k → Fin 2} (hr : StrictMono r) : k ≤ 2 := by
  simpa using Fintype.card_le_of_injective r hr.injective

theorem strictMono_fin_one (f : Fin 1 → Fin 2) : StrictMono f :=
  fun a b h => absurd h (by rw [Subsingleton.elim a b]; exact lt_irrefl b)

theorem strictMono_zero {r : Fin 2 → Fin 2} (hr : StrictMono r) : r 0 = 0 := by
  have h1 := (r 1).isLt
  have h2 : (r 0).val < (r 1).val := hr (show (0 : Fin 2) < 1 by decide)
  exact Fin.ext (by show (r 0).val = 0; omega)

theorem strictMono_one {r : Fin 2 → Fin 2} (hr : StrictMono r) : r 1 = 1 := by
  have h1 := (r 1).isLt
  have h2 : (r 0).val < (r 1).val := hr (show (0 : Fin 2) < 1 by decide)
  exact Fin.ext (by show (r 1).val = 1; omega)

/-- Every element of `ℚ[ℤ⁰]` is a constant. -/
theorem eq_single (a : AddMonoidAlgebra ℚ (Fin 0 →₀ ℤ)) :
    a = AddMonoidAlgebra.single 0 (a.coeff 0) := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun v => ?_)
  rw [Subsingleton.elim v 0, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]

theorem coeff_zero_mul (a b : AddMonoidAlgebra ℚ (Fin 0 →₀ ℤ)) :
    (a * b).coeff 0 = a.coeff 0 * b.coeff 0 := by
  conv_lhs => rw [eq_single a, eq_single b, AddMonoidAlgebra.single_mul_single, add_zero]
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]

theorem coeff_zero_pos {a : AddMonoidAlgebra ℚ (Fin 0 →₀ ℤ)} (ha : a ≠ 0)
    (hn : ∀ v, 0 ≤ a.coeff v) : 0 < a.coeff 0 :=
  lt_of_le_of_ne (hn 0) fun h => ha (by rw [eq_single a, ← h, AddMonoidAlgebra.single_zero])

theorem single_mul_single_zero (p q : ℚ) :
    (AddMonoidAlgebra.single (0 : Fin 0 →₀ ℤ) p) * AddMonoidAlgebra.single 0 q =
      AddMonoidAlgebra.single 0 (p * q) := by
  rw [AddMonoidAlgebra.single_mul_single, add_zero]

theorem coeff_one_nonneg' {Λ : Type} [AddCommGroup Λ] (v : Λ) :
    0 ≤ (1 : AddMonoidAlgebra ℚ Λ).coeff v := by
  classical
  simp only [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs <;> norm_num

theorem single_nonneg {Λ : Type} [AddCommGroup Λ] (m : Λ) {q : ℚ} (hq : 0 ≤ q) (v : Λ) :
    0 ≤ (AddMonoidAlgebra.single m q).coeff v := by
  classical
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs <;> simp [hq]

theorem sbtw_fin_iff {k : ℕ} (a b c : Fin k) :
    sbtw a b c ↔ (a < b ∧ b < c ∨ b < c ∧ c < a ∨ c < a ∧ a < b) := Iff.rfl

theorem rotation_fin4 : ∀ a b c d : Fin 4,
    (a < b ∧ b < c ∨ b < c ∧ c < a ∨ c < a ∧ a < b) →
    (a < b ∧ b < d ∨ b < d ∧ d < a ∨ d < a ∧ a < b) →
    (a < c ∧ c < d ∨ c < d ∧ d < a ∨ d < a ∧ a < c) →
    (b < c ∧ c < d ∨ c < d ∧ d < b ∨ d < b ∧ b < c) →
    b = a + 1 ∧ c = a + 2 ∧ d = a + 3 := by decide

theorem even_add_fin4 : ∀ a b : Fin 4, (Even (a + b).val ↔ (Even a.val ↔ Even b.val)) := by
  decide

theorem cast_cast_eq {α β : Type} (h₁ : α = β) (h₂ : β = α) (z : α) :
    cast h₂ (cast h₁ z) = z := by
  subst h₁; rfl

/-- Two tuples define the same configuration iff they differ by one element of `G`. -/
theorem mk_eq_mk_iff {G X C : Type*} [Group G] [MulAction G X] (x y : C → X) :
    configurationSpace.mk (G := G) x = configurationSpace.mk y ↔ ∃ g : G, g • y = x :=
  Quotient.eq

section Flags

variable {K : Type*} [Field K]

/-- The Weyl element `!![0, -1; 1, 0]`. -/
def W (K : Type*) [Field K] : SpecialLinearGroup (Fin 2) K :=
  ⟨!![0, -1; 1, 0], by simp [det_fin_two]⟩

theorem weyl_eq : ((((longestWord 1).map simpleReflectionLift).prod :
    SpecialLinearGroup (Fin (1 + 1)) K) : Matrix (Fin 2) (Fin 2) K) = !![0, -1; 1, 0] := by
  have hw : longestWord 1 = [0] := by decide
  simp only [hw, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  show Matrix.transvection (1 : Fin 2) 0 (1 : K) * Matrix.transvection 0 1 (-1) *
    Matrix.transvection 1 0 1 = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mul_apply, Fin.sum_univ_two, Matrix.transvection, single_apply, one_apply]

theorem minus_eq : flagMinus 1 K = QuotientGroup.mk (W K) := by
  unfold flagMinus
  congr 1
  ext i j
  rw [weyl_eq]
  rfl

/-- `gB⁺ = hB⁺` iff the first columns of `g` and `h` are proportional. -/
theorem flag_eq_iff (a b : SpecialLinearGroup (Fin 2) K) :
    (QuotientGroup.mk a : FlagVariety 1 K) = QuotientGroup.mk b ↔
      (a : Matrix (Fin 2) (Fin 2) K) 0 0 * b 1 0 = a 1 0 * b 0 0 := by
  rw [QuotientGroup.eq]
  have e : ((a⁻¹ * b : SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 1 0 =
      a 0 0 * b 1 0 - a 1 0 * b 0 0 := by
    rw [coe_mul, coe_inv, adjugate_fin_two]
    simp [mul_apply, Fin.sum_univ_two]
    ring
  change ((a⁻¹ * b : SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).BlockTriangular id
    ↔ _
  constructor
  · intro h
    have := h (show id (0 : Fin 2) < id 1 by decide)
    rw [e] at this
    linear_combination this
  · intro h i j hij
    fin_cases i <;> fin_cases j
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact e.trans (by linear_combination h)
    · exact absurd hij (by decide)

/-- `aB⁺` and `bB⁺` are opposite when the first columns of `a` and `b` are independent. -/
theorem isOpposite_mk_of_det (a b : SpecialLinearGroup (Fin 2) K)
    (h : (a : Matrix (Fin 2) (Fin 2) K) 0 0 * b 1 0 - a 1 0 * b 0 0 ≠ 0) :
    FlagVariety.IsOpposite (QuotientGroup.mk a : FlagVariety 1 K) (QuotientGroup.mk b) := by
  set d := (a : Matrix (Fin 2) (Fin 2) K) 0 0 * b 1 0 - a 1 0 * b 0 0 with hd
  let g : SpecialLinearGroup (Fin 2) K := ⟨!![a 0 0, b 0 0 / d; a 1 0, b 1 0 / d], by
    rw [det_fin_two_of]; field_simp; ring⟩
  refine ⟨g, ?_, ?_⟩
  · rw [flagPlus, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, flag_eq_iff]
    simp [g]
    ring
  · rw [minus_eq, MulAction.Quotient.smul_mk, smul_eq_mul, flag_eq_iff, coe_mul]
    simp [g, W, mul_apply, Fin.sum_univ_two]
    field_simp

end Flags

theorem tput_fin_two {A : Matrix (Fin 2) (Fin 2) ℝ} (h10 : A 1 0 = 0) (h00 : 0 < A 0 0)
    (h01 : 0 < A 0 1) (h11 : 0 < A 1 1) : A.IsTotallyPositiveUpperTriangular := by
  refine ⟨fun i j hij => ?_, fun k r c hr hc hB => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all
  · have hk := le_two_of_strictMono hr
    interval_cases k
    · rw [det_isEmpty]; norm_num
    · obtain ⟨B, hBt, hBd⟩ := hB
      rw [det_unique] at hBd ⊢
      simp only [submatrix_apply] at hBd ⊢
      generalize r default = i at hBd ⊢
      generalize c default = j at hBd ⊢
      fin_cases i <;> fin_cases j
      · exact h00
      · exact h01
      · exact absurd (hBt (show id (0 : Fin 2) < id 1 by decide)) hBd
      · exact h11
    · rw [det_fin_two]
      simp only [submatrix_apply, strictMono_zero hr, strictMono_one hr, strictMono_zero hc,
        strictMono_one hc, h10, mul_zero, sub_zero]
      exact mul_pos h00 h11

/-- The upper unitriangular matrix `!![1, a; 0, 1]`. -/
def unitri (a : ℝ) : SpecialLinearGroup (Fin 2) ℝ := ⟨!![1, a; 0, 1], by simp [det_fin_two]⟩

theorem unitri_mem_positive : unitri 1 ∈ positiveUpperUnipotent := by
  refine ⟨fun i => by fin_cases i <;> rfl,
    tput_fin_two (by simp [unitri]) (by simp [unitri]) (by simp [unitri]) (by simp [unitri])⟩

theorem coe_W (K : Type*) [Field K] :
    ((W K : SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) = !![0, -1; 1, 0] := rfl

theorem unitri_mul_W (a : ℝ) :
    ((unitri a * W ℝ : SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![a, -1; 1, 0] := by
  rw [coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [unitri, W, mul_apply, Fin.sum_univ_two]

theorem tuple_three (u : ℕ → SpecialLinearGroup (Fin 2) ℝ) :
    (positiveFlagTuple 1 u : Fin 3 → FlagVariety 1 ℝ) =
      ![flagPlus 1 ℝ, flagMinus 1 ℝ, u 0 • flagMinus 1 ℝ] := by
  funext i
  fin_cases i <;> simp [positiveFlagTuple]

/-- Every configuration of one flag is positive (the degenerate case `k = 1`). -/
theorem isPositive_fin_one
    (c : configurationSpace (SpecialLinearGroup (Fin 2) ℝ) (FlagVariety 1 ℝ) (Fin 1)) :
    IsPositiveConfiguration 1 c := by
  induction c using Quotient.ind with | _ x => ?_
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (x 0)
  refine ⟨fun _ => unitri 1, fun _ => unitri_mem_positive, (mk_eq_mk_iff _ _).2 ⟨a⁻¹, ?_⟩⟩
  funext i
  rw [Subsingleton.elim i 0]
  show a⁻¹ • x 0 = flagPlus 1 ℝ
  rw [← ha]
  show (QuotientGroup.mk (a⁻¹ * a) : FlagVariety 1 ℝ) = QuotientGroup.mk 1
  rw [inv_mul_cancel]

theorem isPositive_fin_zero
    (c : configurationSpace (SpecialLinearGroup (Fin 2) ℝ) (FlagVariety 1 ℝ) (Fin 0)) :
    IsPositiveConfiguration 1 c :=
  ⟨fun _ => unitri 1, fun _ => unitri_mem_positive,
    Quotient.inductionOn c fun _ => congrArg _ (Subsingleton.elim _ _)⟩

/-- An entry on or above the diagonal of a matrix in `U⁺(ℝ>0)` of `SL_2` is positive. -/
theorem pos_entry_of_tput {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsTotallyPositiveUpperTriangular)
    (i j : Fin 2) (hij : i ≤ j) : 0 < A i j := by
  have h := hA.2 1 (fun _ => i) (fun _ => j) (strictMono_fin_one _) (strictMono_fin_one _)
    ⟨!![1, 1; 0, 1], fun a b hab => by fin_cases a <;> fin_cases b <;> simp_all, by
      rw [det_unique]; fin_cases i <;> fin_cases j <;> simp_all⟩
  rwa [det_unique] at h

/-- A pair of opposite flags is a positive configuration (`k = 2`). -/
theorem isPositive_of_isOpposite (y : Fin 2 → FlagVariety 1 ℝ)
    (h : FlagVariety.IsOpposite (y 0) (y 1)) :
    IsPositiveConfiguration 1 (configurationSpace.mk y) := by
  obtain ⟨g, h0, h1⟩ := h
  refine ⟨fun _ => unitri 1, fun _ => unitri_mem_positive, (mk_eq_mk_iff _ _).2 ⟨g⁻¹, ?_⟩⟩
  funext i
  fin_cases i
  · exact (congrArg (g⁻¹ • ·) h0.symm).trans (inv_smul_smul g _)
  · exact ((congrArg (g⁻¹ • ·) h1.symm).trans (inv_smul_smul g _)).trans
      (by simp [positiveFlagTuple])

/-- `g(aB⁺) = bB⁺` when the first columns of `ga` and `b` are proportional. -/
theorem smul_mk_eq_mk (g a b : SpecialLinearGroup (Fin 2) ℝ)
    (h : ((g * a : SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * b 1 0 =
      (g * a : SpecialLinearGroup (Fin 2) ℝ) 1 0 * b 0 0) :
    g • (QuotientGroup.mk a : FlagVariety 1 ℝ) = QuotientGroup.mk b := by
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, flag_eq_iff]
  exact h

/-- The positive chart `𝔾_m⁰ = Spec ℚ[ℤ⁰]` of a configuration space that is a point. -/
abbrev torusZero : PositiveTorus := PositiveTorus.standard 0

/-- `ℝ>0`, the semifield of positive reals. -/
abbrev PosReal : Type := {x : ℝ // 0 < x}

/-- The function field `ℚ(ℤ⁰)` of `𝔾_m⁰`. -/
abbrev fieldZero : Type := (torusScheme ℚ (Fin 0 →₀ ℤ)).functionField

/-- `ℚ[ℤ⁰] → ℚ(ℤ⁰)`. -/
abbrev algZero : AddMonoidAlgebra ℚ (Fin 0 →₀ ℤ) →+* fieldZero :=
  algebraMap (AddMonoidAlgebra ℚ (Fin 0 →₀ ℤ)) fieldZero

theorem coeff_cross {f : fieldZero} {a b a' b' : AddMonoidAlgebra ℚ (Fin 0 →₀ ℤ)}
    (h : f * algZero b = algZero a) (h' : f * algZero b' = algZero a') :
    a.coeff 0 * b'.coeff 0 = a'.coeff 0 * b.coeff 0 := by
  have e : a * b' = a' * b := IsFractionRing.injective (AddMonoidAlgebra ℚ (Fin 0 →₀ ℤ))
    fieldZero (by rw [map_mul, map_mul, ← h, ← h']; ring)
  rw [← coeff_zero_mul, ← coeff_zero_mul, e]

/-- The value `a/b ∈ ℚ>0` of a positive function `f = a/b` on `𝔾_m⁰`. -/
def ratio (f : torusZero.positiveFunctions) : ℚ :=
  (Classical.choose f.2).coeff 0 / (Classical.choose (Classical.choose_spec f.2)).coeff 0

theorem ratio_eq (f : torusZero.positiveFunctions) {a b : AddMonoidAlgebra ℚ (Fin 0 →₀ ℤ)}
    (hb : 0 < b.coeff 0) (h : (f : fieldZero) * algZero b = algZero a) :
    ratio f = a.coeff 0 / b.coeff 0 := by
  obtain ⟨-, hb₀, -, hnb, hf⟩ := Classical.choose_spec (Classical.choose_spec f.2)
  rw [ratio, div_eq_div_iff (coeff_zero_pos hb₀ hnb).ne' hb.ne']
  exact coeff_cross hf h

theorem ratio_pos (f : torusZero.positiveFunctions) : 0 < ratio f := by
  obtain ⟨ha₀, hb₀, hna, hnb, -⟩ := Classical.choose_spec (Classical.choose_spec f.2)
  exact div_pos (coeff_zero_pos ha₀ hna) (coeff_zero_pos hb₀ hnb)

/-- The `ℝ>0`-point of `𝔾_m⁰`: `a/b ↦ a/b`. -/
def pointZero : torusZero.Point PosReal where
  toFun f := ⟨(ratio f : ℝ), by exact_mod_cast ratio_pos f⟩
  map_add' f g h e := by
    obtain ⟨af, bf, -, hbf, -, hnbf, hf⟩ := f.2
    obtain ⟨ag, bg, -, hbg, -, hnbg, hg⟩ := g.2
    have pf := coeff_zero_pos hbf hnbf
    have pg := coeff_zero_pos hbg hnbg
    have hh : (h : fieldZero) * algZero (bf * bg) = algZero (af * bg + ag * bf) := by
      rw [e, map_mul, map_add, map_mul, map_mul, ← hf, ← hg]; ring
    apply Subtype.ext
    show (ratio h : ℝ) = ratio f + ratio g
    rw [ratio_eq h (by rw [coeff_zero_mul]; positivity) hh, ratio_eq f pf hf, ratio_eq g pg hg,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_zero_mul, coeff_zero_mul,
      coeff_zero_mul]
    push_cast
    field_simp
  map_mul' f g h e := by
    obtain ⟨af, bf, -, hbf, -, hnbf, hf⟩ := f.2
    obtain ⟨ag, bg, -, hbg, -, hnbg, hg⟩ := g.2
    have pf := coeff_zero_pos hbf hnbf
    have pg := coeff_zero_pos hbg hnbg
    have hh : (h : fieldZero) * algZero (bf * bg) = algZero (af * ag) := by
      rw [e, map_mul, map_mul, ← hf, ← hg]; ring
    apply Subtype.ext
    show (ratio h : ℝ) = ratio f * ratio g
    rw [ratio_eq h (by rw [coeff_zero_mul]; positivity) hh, ratio_eq f pf hf, ratio_eq g pg hg,
      coeff_zero_mul, coeff_zero_mul]
    push_cast
    field_simp

/-- The positive constant `q ∈ ℚ>0` as a positive function on `𝔾_m⁰`. -/
def const (q : ℚ) (hq : 0 < q) : torusZero.positiveFunctions := by
  classical
  refine ⟨algZero (AddMonoidAlgebra.single 0 q), .single 0 q, 1,
    AddMonoidAlgebra.single_ne_zero.mpr hq.ne', one_ne_zero, fun m => ?_, fun m => ?_,
    by rw [map_one, mul_one]⟩ <;>
  simp only [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] <;>
  split_ifs <;> linarith

/-- An `ℝ>0`-point of `𝔾_m⁰` is the identity on positive constants: on `1`. -/
theorem point_const_one (l : torusZero.Point PosReal) : l.toFun (const 1 one_pos) = 1 := by
  have h := l.map_mul' (const 1 one_pos) (const 1 one_pos) (const 1 one_pos) (by
    show algZero _ = algZero _ * algZero _
    rw [← map_mul, single_mul_single_zero, mul_one])
  exact (mul_left_cancel ((mul_one _).trans h)).symm

/-- An `ℝ>0`-point of `𝔾_m⁰` is the identity on positive integers. -/
theorem point_const_nat (l : torusZero.Point PosReal) (m : ℕ) :
    (l.toFun (const (m + 1) (by positivity)) : ℝ) = m + 1 := by
  induction m with
  | zero =>
    have h := point_const_one l
    simp only [Nat.cast_zero, zero_add] at h ⊢
    rw [h]; rfl
  | succ m ih =>
    have h := l.map_add' (const (m + 1) (by positivity)) (const 1 one_pos)
      (const ((m + 1 : ℕ) + 1) (by positivity)) (by
        show algZero _ = algZero _ + algZero _
        rw [← map_add, ← AddMonoidAlgebra.single_add]; push_cast; rfl)
    rw [h, point_const_one l]
    show (l.toFun (const (m + 1) _) : ℝ) + 1 = _
    rw [ih]; push_cast; ring

/-- An `ℝ>0`-point of `𝔾_m⁰` is the identity on positive constants. -/
theorem point_const (l : torusZero.Point PosReal) (q : ℚ) (hq : 0 < q) :
    (l.toFun (const q hq) : ℝ) = q := by
  have hn : 0 < q.num := Rat.num_pos.2 hq
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (q.num : ℚ) = m + 1 := by
    obtain ⟨m, hm⟩ := Int.eq_succ_of_zero_lt hn
    exact ⟨m, by rw [hm]; push_cast; ring⟩
  obtain ⟨d, hd⟩ : ∃ d : ℕ, (q.den : ℚ) = d + 1 := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero q.den_nz
    exact ⟨d, by rw [hd]; push_cast; ring⟩
  have h := l.map_mul' (const q hq) (const (d + 1) (by positivity)) (const (m + 1) (by positivity))
    (by
      show algZero _ = algZero _ * algZero _
      rw [← map_mul, single_mul_single_zero, ← hm, ← hd, Rat.mul_den_eq_num])
  have h' := congrArg Subtype.val h
  change (l.toFun (const (m + 1) _) : ℝ) =
    (l.toFun (const q hq) : ℝ) * (l.toFun (const (d + 1) _) : ℝ) at h'
  rw [point_const_nat, point_const_nat] at h'
  have hq' : (q : ℝ) = (m + 1) / (d + 1) := by
    rw [← Rat.num_div_den q]
    have hm' : ((q.num : ℚ) : ℝ) = m + 1 := by exact_mod_cast hm
    have hd' : ((q.den : ℚ) : ℝ) = d + 1 := by exact_mod_cast hd
    push_cast at hm' hd' ⊢
    rw [hm', hd']
  rw [hq', eq_div_iff (by positivity)]
  exact h'.symm

/-- Every `ℝ>0`-point of `𝔾_m⁰` takes `f = a/b` to `a/b`. -/
theorem point_eq_ratio (l : torusZero.Point PosReal) (f : torusZero.positiveFunctions) :
    (l.toFun f : ℝ) = ratio f := by
  obtain ⟨a, b, ha, hb, hna, hnb, hf⟩ := f.2
  have pa := coeff_zero_pos ha hna
  have pb := coeff_zero_pos hb hnb
  have h := l.map_mul' f (const _ pb) (const _ pa) (by
    show algZero _ = _ * algZero _
    rw [← eq_single, ← eq_single]; exact hf.symm)
  have h' := congrArg Subtype.val h
  change (l.toFun (const _ pa) : ℝ) = (l.toFun f : ℝ) * (l.toFun (const _ pb) : ℝ) at h'
  rw [point_const, point_const] at h'
  rw [ratio_eq f pb hf, Rat.cast_div, eq_div_iff (by exact_mod_cast pb.ne')]
  exact h'.symm

instance subsingleton_point_torusZero : Subsingleton (torusZero.Point PosReal) :=
  ⟨fun l l' => PositiveTorus.Point.ext (funext fun f =>
    Subtype.ext ((point_eq_ratio l f).trans (point_eq_ratio l' f).symm))⟩

/-- Positivity is inherited along cyclic injections. -/
theorem isPositiveMap_comp {n : ℕ} {C D : Type*} [CircularOrder C] [CircularOrder D]
    {β : C → FlagVariety n ℝ} (hβ : IsPositiveMap n β) (g : D → C) (hg : Function.Injective g)
    (hg' : ∀ a b c, sbtw a b c → sbtw (g a) (g b) (g c)) : IsPositiveMap n (β ∘ g) :=
  fun k x hx hs => hβ k (g ∘ x) (hg.comp hx) fun i j l hij hjl => hg' _ _ _ (hs i j l hij hjl)

/-- For `k ≤ 2` the tuple of Definition 1.4 does not depend on the `u_i`. -/
theorem positiveFlagTuple_eq_of_le_two {k : ℕ} (hk : k ≤ 2)
    (u u' : ℕ → SpecialLinearGroup (Fin 2) ℝ) :
    (positiveFlagTuple 1 u : Fin k → FlagVariety 1 ℝ) = positiveFlagTuple 1 u' := by
  funext i
  have : i.val - 1 = 0 := by omega
  simp only [positiveFlagTuple, this, List.range_zero, List.map_nil]

/-- The diagonal matrix `diag(t, t⁻¹)`. -/
def diagSL (t : ℝ) (ht : t ≠ 0) : SpecialLinearGroup (Fin 2) ℝ :=
  ⟨!![t, 0; 0, t⁻¹], by simp [det_fin_two, ht]⟩

/-- `Conf⁺_3(B)` of `SL_2` is a point: `(B⁺, B⁻, u₀B⁻)` and `(B⁺, B⁻, u₀'B⁻)` are conjugate by
a diagonal matrix. -/
theorem positiveFlagTuple_three_conj (u u' : ℕ → SpecialLinearGroup (Fin 2) ℝ)
    (hu : u 0 ∈ positiveUpperUnipotent) (hu' : u' 0 ∈ positiveUpperUnipotent) :
    configurationSpace.mk (G := SpecialLinearGroup (Fin 2) ℝ)
        (positiveFlagTuple 1 u : Fin 3 → FlagVariety 1 ℝ) =
      configurationSpace.mk (positiveFlagTuple 1 u') := by
  set p := (u' 0 : Matrix (Fin 2) (Fin 2) ℝ) 0 1
  set q := (u' 0 : Matrix (Fin 2) (Fin 2) ℝ) 1 1
  set r := (u 0 : Matrix (Fin 2) (Fin 2) ℝ) 0 1
  set s := (u 0 : Matrix (Fin 2) (Fin 2) ℝ) 1 1
  have hp : 0 < p := pos_entry_of_tput hu'.2 0 1 (by decide)
  have hq : 0 < q := pos_entry_of_tput hu'.2 1 1 le_rfl
  have hr : 0 < r := pos_entry_of_tput hu.2 0 1 (by decide)
  have hs : 0 < s := pos_entry_of_tput hu.2 1 1 le_rfl
  set t := Real.sqrt (q * r / (p * s))
  have ht : 0 < t := Real.sqrt_pos.2 (by positivity)
  have ht2 : t * t = q * r / (p * s) := Real.mul_self_sqrt (by positivity)
  rw [tuple_three, tuple_three, mk_eq_mk_iff]
  refine ⟨diagSL t ht.ne', ?_⟩
  rw [minus_eq, flagPlus]
  funext i
  fin_cases i
  · exact smul_mk_eq_mk _ _ _ (by simp only [coe_mul, coe_one]; simp [diagSL])
  · exact smul_mk_eq_mk _ _ _ (by
      simp only [coe_mul]; simp [diagSL, W, mul_apply, Fin.sum_univ_two])
  · show diagSL t ht.ne' • u' 0 • (QuotientGroup.mk (W ℝ) : FlagVariety 1 ℝ) =
      u 0 • (QuotientGroup.mk (W ℝ) : FlagVariety 1 ℝ)
    rw [MulAction.Quotient.smul_mk, MulAction.Quotient.smul_mk]
    refine smul_mk_eq_mk _ (u' 0 * W ℝ) (u 0 * W ℝ) ?_
    have e1 : ((diagSL t ht.ne' * (u' 0 * W ℝ) : SpecialLinearGroup (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ) 0 0 = t * p := by
      simp only [coe_mul]; simp [diagSL, W, mul_apply, Fin.sum_univ_two, p]
    have e2 : ((diagSL t ht.ne' * (u' 0 * W ℝ) : SpecialLinearGroup (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ) 1 0 = t⁻¹ * q := by
      simp only [coe_mul]; simp [diagSL, W, mul_apply, Fin.sum_univ_two, q]
    have e3 : ((u 0 * W ℝ : SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = s := by
      simp only [coe_mul]; simp [W, mul_apply, Fin.sum_univ_two, s]
    have e4 : ((u 0 * W ℝ : SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = r := by
      simp only [coe_mul]; simp [W, mul_apply, Fin.sum_univ_two, r]
    rw [e1, e2, e3, e4]
    have key : t * t * (p * s) = q * r := by rw [ht2]; field_simp
    field_simp
    linear_combination key

/-- Two positive maps on a cyclic set with a cyclically ordered listing of `k ≤ 3` points are
`SL_2(ℝ)`-conjugate. -/
theorem mk_eq_of_isPositiveMap {D : Type*} [CircularOrder D] {k : ℕ} (hk : k ≤ 3)
    (x : Fin k → D) (hx : Function.Bijective x)
    (hs : ∀ i j l, i < j → j < l → sbtw (x i) (x j) (x l)) {β β' : D → FlagVariety 1 ℝ}
    (hβ : IsPositiveMap 1 β) (hβ' : IsPositiveMap 1 β') :
    configurationSpace.mk (G := SpecialLinearGroup (Fin 2) ℝ) β = configurationSpace.mk β' := by
  obtain ⟨u, hu, e⟩ := hβ k x hx.1 hs
  obtain ⟨u', hu', e'⟩ := hβ' k x hx.1 hs
  have key : configurationSpace.mk (G := SpecialLinearGroup (Fin 2) ℝ) (β ∘ x) =
      configurationSpace.mk (β' ∘ x) := by
    rw [← e, ← e']
    rcases Nat.lt_or_ge k 3 with h | h
    · rw [positiveFlagTuple_eq_of_le_two (by omega) u u']
    · obtain rfl : k = 3 := by omega
      exact positiveFlagTuple_three_conj u u' (hu 0) (hu' 0)
  obtain ⟨g, hg⟩ := (mk_eq_mk_iff _ _).1 key
  refine (mk_eq_mk_iff _ _).2 ⟨g, funext fun d => ?_⟩
  obtain ⟨i, rfl⟩ := hx.2 d
  exact congrFun hg i

/-- The function field `ℚ(Λ)` of a torus. -/
abbrev FF (H : PositiveTorus) : Type := (torusScheme ℚ H.Λ).functionField

/-- The constants `ℚ → ℚ(Λ)`. -/
def cst (H : PositiveTorus) : ℚ →+* FF H :=
  (algebraMap (AddMonoidAlgebra ℚ H.Λ) (FF H)).comp AddMonoidAlgebra.singleZeroRingHom

/-- A non-zero Laurent polynomial with non-negative coefficients, as a positive function. -/
def posPoly (H : PositiveTorus) (a : AddMonoidAlgebra ℚ H.Λ) (ha : a ≠ 0)
    (hn : ∀ v, 0 ≤ a.coeff v) : H.positiveFunctions :=
  ⟨algebraMap _ (FF H) a, a, 1, ha, one_ne_zero, hn, coeff_one_nonneg', by rw [map_one, mul_one]⟩

/-- The positive constant `q ∈ ℚ>0` on a torus. -/
def constP (H : PositiveTorus) (q : ℚ) (hq : 0 < q) : H.positiveFunctions :=
  posPoly H (.single 0 q) (AddMonoidAlgebra.single_ne_zero.mpr hq.ne') (single_nonneg 0 hq.le)

theorem constP_val (H : PositiveTorus) (q : ℚ) (hq : 0 < q) :
    ((constP H q hq : H.positiveFunctions) : FF H) = cst H q := rfl

/-- A map on positive functions preserving `+`, `×` and valued in non-zero elements of a field
is the identity on positive constants. -/
theorem map_constP {K : Type*} [Field K] (c : ℚ →+* K) (H : PositiveTorus)
    (φ : H.positiveFunctions → K) (hne : ∀ f, φ f ≠ 0)
    (hadd : ∀ f g h : H.positiveFunctions, (h : FF H) = f + g → φ h = φ f + φ g)
    (hmul : ∀ f g h : H.positiveFunctions, (h : FF H) = f * g → φ h = φ f * φ g)
    (q : ℚ) (hq : 0 < q) : φ (constP H q hq) = c q := by
  have h1 : φ (constP H 1 one_pos) = 1 := by
    have h := hmul (constP H 1 one_pos) (constP H 1 one_pos) (constP H 1 one_pos)
      (by rw [constP_val, ← map_mul, mul_one])
    exact (mul_left_cancel₀ (hne _) ((mul_one _).trans h)).symm
  have hnat (m : ℕ) : φ (constP H (m + 1) (by positivity)) = m + 1 := by
    induction m with
    | zero => simpa using h1
    | succ m ih =>
      have h := hadd (constP H (m + 1) (by positivity)) (constP H 1 one_pos)
        (constP H ((m + 1 : ℕ) + 1) (by positivity)) (by
          rw [constP_val, constP_val, constP_val, ← map_add]; push_cast; rfl)
      rw [h, ih, h1]; push_cast; ring
  have hn : 0 < q.num := Rat.num_pos.2 hq
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (q.num : ℚ) = m + 1 := by
    obtain ⟨m, hm⟩ := Int.eq_succ_of_zero_lt hn
    exact ⟨m, by rw [hm]; push_cast; ring⟩
  obtain ⟨d, hd⟩ : ∃ d : ℕ, (q.den : ℚ) = d + 1 := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero q.den_nz
    exact ⟨d, by rw [hd]; push_cast; ring⟩
  have hqd : q * (d + 1) = m + 1 := by rw [← hm, ← hd, Rat.mul_den_eq_num]
  have h := hmul (constP H q hq) (constP H (d + 1) (by positivity))
    (constP H (m + 1) (by positivity)) (by rw [constP_val, constP_val, constP_val, ← map_mul, hqd])
  rw [hnat, hnat] at h
  have hd0 : ((d : K) + 1) ≠ 0 := by
    have : c ((d : ℚ) + 1) ≠ 0 := (map_ne_zero c).2 (by positivity)
    rwa [map_add, map_natCast, map_one] at this
  have hc : c q * ((d : K) + 1) = m + 1 := by
    have := congrArg c hqd
    rwa [map_mul, map_add, map_add, map_natCast, map_natCast, map_one] at this
  exact mul_right_cancel₀ hd0 (h.symm.trans hc.symm)

/-- Such a map on `Q₊(𝔾_m⁰)` is `f ↦ ratio f`. -/
theorem map_eq_ratio {K : Type*} [Field K] (c : ℚ →+* K)
    (φ : torusZero.positiveFunctions → K) (hne : ∀ f, φ f ≠ 0)
    (hadd : ∀ f g h : torusZero.positiveFunctions, (h : FF torusZero) = f + g →
      φ h = φ f + φ g)
    (hmul : ∀ f g h : torusZero.positiveFunctions, (h : FF torusZero) = f * g →
      φ h = φ f * φ g)
    (f : torusZero.positiveFunctions) : φ f = c (ratio f) := by
  obtain ⟨a, b, ha, hb, hna, hnb, hf⟩ := f.2
  have pa := coeff_zero_pos ha hna
  have pb := coeff_zero_pos hb hnb
  have h := hmul f (constP _ _ pb) (constP _ _ pa) (by
    rw [constP_val, constP_val]
    change algZero (.single 0 (a.coeff 0)) = _ * algZero (.single 0 (b.coeff 0))
    rw [← eq_single, ← eq_single]; exact hf.symm)
  rw [map_constP c _ φ hne hadd hmul, map_constP c _ φ hne hadd hmul] at h
  rw [ratio_eq f pb hf, map_div₀]
  have : c (b.coeff 0) ≠ 0 := (map_ne_zero c).2 pb.ne'
  field_simp
  exact h.symm

theorem pullback_eq_cst {H : PositiveTorus} (ψ : H ⟶ torusZero) (f : torusZero.positiveFunctions) :
    ((PositiveMap.pullback ψ f : H.positiveFunctions) : FF H) = cst H (ratio f) :=
  map_eq_ratio (cst H) (fun f => (PositiveMap.pullback ψ f : FF H))
    (fun f => latticeTorus.ne_zero_of_mem_positiveRationalFunctions (PositiveMap.pullback ψ f).2)
    (PositiveMap.map_add' ψ) (PositiveMap.map_mul' ψ) f

/-- There is at most one positive map into `𝔾_m⁰`. -/
instance subsingleton_hom_torusZero (H : PositiveTorus) : Subsingleton (H ⟶ torusZero) :=
  ⟨fun ψ ψ' => PositiveMap.ext (funext fun f => Subtype.ext
    ((pullback_eq_cst ψ f).trans (pullback_eq_cst ψ' f).symm))⟩

theorem ratio_add {f g h : torusZero.positiveFunctions} (e : (h : FF torusZero) = f + g) :
    ratio h = ratio f + ratio g := by
  have : (ratio h : ℝ) = ratio f + ratio g := congrArg Subtype.val (pointZero.map_add' f g h e)
  exact_mod_cast this

theorem ratio_mul {f g h : torusZero.positiveFunctions} (e : (h : FF torusZero) = f * g) :
    ratio h = ratio f * ratio g := by
  have : (ratio h : ℝ) = ratio f * ratio g := congrArg Subtype.val (pointZero.map_mul' f g h e)
  exact_mod_cast this

/-- The positive map `H → 𝔾_m⁰` (a point is the final object): `f ↦ ratio f`. -/
def toZero (H : PositiveTorus) : H ⟶ torusZero :=
  show PositiveMap H torusZero from
  { pullback := fun f => constP H (ratio f) (ratio_pos f)
    map_add' := fun f g h e => by
      simp only [constP_val]; rw [ratio_add e, map_add]
    map_mul' := fun f g h e => by
      simp only [constP_val]; rw [ratio_mul e, map_mul] }

/-- The rank-one torus `𝔾_m¹ = Spec ℚ[ℤ¹]`. -/
abbrev torusOne : PositiveTorus := PositiveTorus.standard 1

/-- The generator `e₁ ∈ ℤ¹`. -/
abbrev e1 : Fin 1 →₀ ℤ := Finsupp.single 0 1

/-- The coordinate `X = X^{e₁}` of `𝔾_m¹`. -/
abbrev Xc : torusOne.positiveFunctions := PositiveTorus.character torusOne e1

theorem eq_smul_e1 (m : Fin 1 →₀ ℤ) : m = (m 0) • e1 :=
  Finsupp.ext fun i => by fin_cases i; simp

/-- The character `m ↦ x^{m₀}` of `ℤ¹` at `x ∈ ℝ>0`. -/
def powHom (x : PosReal) : Multiplicative (Fin 1 →₀ ℤ) →* ℝ where
  toFun m := (x : ℝ) ^ (Multiplicative.toAdd m 0)
  map_one' := by simp
  map_mul' a b := by simp [zpow_add₀ x.2.ne']

/-- Evaluation `ℚ[ℤ¹] → ℝ` at `x ∈ ℝ>0`. -/
def ev (x : PosReal) : AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ) →ₐ[ℚ] ℝ :=
  AddMonoidAlgebra.lift ℚ ℝ _ (powHom x)

theorem ev_single (x : PosReal) (m : Fin 1 →₀ ℤ) (q : ℚ) :
    ev x (.single m q) = q * (x : ℝ) ^ (m 0) := by
  rw [ev, AddMonoidAlgebra.lift_single, Rat.smul_def]; rfl

theorem ev_pos (x : PosReal) {a : AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ)} (ha : a ≠ 0)
    (hn : ∀ v, 0 ≤ a.coeff v) : 0 < ev x a := by
  rw [ev, AddMonoidAlgebra.lift_apply, Finsupp.sum]
  have hs : a.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h; exact ha (AddMonoidAlgebra.ext h)
  refine Finset.sum_pos (fun m hm => ?_) hs
  have hc : 0 < a.coeff m := lt_of_le_of_ne (hn m) (Ne.symm (Finsupp.mem_support_iff.1 hm))
  rw [Rat.smul_def]
  exact mul_pos (by exact_mod_cast hc) (zpow_pos x.2 _)

/-- The value `ev_x(a)/ev_x(b)` at `x` of a positive function `f = a/b` on `𝔾_m¹`. -/
def evalF (x : PosReal) (f : torusOne.positiveFunctions) : ℝ :=
  ev x (Classical.choose f.2) / ev x (Classical.choose (Classical.choose_spec f.2))

theorem ev_div_eq (x : PosReal) (f : torusOne.positiveFunctions)
    {a b a' b' : AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ)} (hb : ev x b ≠ 0) (hb' : ev x b' ≠ 0)
    (h : (f : FF torusOne) * algebraMap _ _ b = algebraMap _ _ a)
    (h' : (f : FF torusOne) * algebraMap _ _ b' = algebraMap _ _ a') :
    ev x a' / ev x b' = ev x a / ev x b := by
  rw [div_eq_div_iff hb' hb]
  have e : a' * b = a * b' :=
    IsFractionRing.injective (AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ)) (FF torusOne)
      (by rw [map_mul, map_mul, ← h, ← h']; ring)
  have := congrArg (ev x) e
  rwa [map_mul, map_mul] at this

theorem evalF_eq (x : PosReal) (f : torusOne.positiveFunctions)
    {a b : AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ)} (hb : ev x b ≠ 0)
    (h : (f : FF torusOne) * algebraMap _ _ b = algebraMap _ _ a) :
    evalF x f = ev x a / ev x b := by
  obtain ⟨-, hb₀, -, hnb₀, hf⟩ := Classical.choose_spec (Classical.choose_spec f.2)
  exact ev_div_eq x f hb (ev_pos x hb₀ hnb₀).ne' h hf

theorem evalF_pos (x : PosReal) (f : torusOne.positiveFunctions) : 0 < evalF x f := by
  obtain ⟨ha₀, hb₀, hna, hnb, -⟩ := Classical.choose_spec (Classical.choose_spec f.2)
  exact div_pos (ev_pos x ha₀ hna) (ev_pos x hb₀ hnb)

/-- The `ℝ>0`-point of `𝔾_m¹` at `x`: `a/b ↦ a(x)/b(x)`. -/
def evalPoint (x : PosReal) : torusOne.Point PosReal where
  toFun f := ⟨evalF x f, evalF_pos x f⟩
  map_add' f g h e := by
    obtain ⟨af, bf, -, hbf, -, hnbf, hf⟩ := f.2
    obtain ⟨ag, bg, -, hbg, -, hnbg, hg⟩ := g.2
    have pf := ev_pos x hbf hnbf
    have pg := ev_pos x hbg hnbg
    have hh : (h : FF torusOne) * algebraMap _ _ (bf * bg) =
        algebraMap _ _ (af * bg + ag * bf) := by
      rw [e, map_mul, map_add, map_mul, map_mul, ← hf, ← hg]; ring
    apply Subtype.ext
    show evalF x h = evalF x f + evalF x g
    rw [evalF_eq x h (by rw [map_mul]; positivity) hh, evalF_eq x f pf.ne' hf,
      evalF_eq x g pg.ne' hg, map_mul, map_add, map_mul, map_mul]
    field_simp
  map_mul' f g h e := by
    obtain ⟨af, bf, -, hbf, -, hnbf, hf⟩ := f.2
    obtain ⟨ag, bg, -, hbg, -, hnbg, hg⟩ := g.2
    have pf := ev_pos x hbf hnbf
    have pg := ev_pos x hbg hnbg
    have hh : (h : FF torusOne) * algebraMap _ _ (bf * bg) = algebraMap _ _ (af * ag) := by
      rw [e, map_mul, map_mul, ← hf, ← hg]; ring
    apply Subtype.ext
    show evalF x h = evalF x f * evalF x g
    rw [evalF_eq x h (by rw [map_mul]; positivity) hh, evalF_eq x f pf.ne' hf,
      evalF_eq x g pg.ne' hg, map_mul, map_mul]
    field_simp

section Classify

variable (l : torusOne.Point PosReal)

/-- The real value of an `ℝ>0`-point. -/
def lv (f : torusOne.positiveFunctions) : ℝ := ((l.toFun f : PosReal) : ℝ)

theorem lv_add {f g h : torusOne.positiveFunctions} (e : (h : FF torusOne) = f + g) :
    lv l h = lv l f + lv l g := congrArg Subtype.val (l.map_add' f g h e)

theorem lv_mul {f g h : torusOne.positiveFunctions} (e : (h : FF torusOne) = f * g) :
    lv l h = lv l f * lv l g := congrArg Subtype.val (l.map_mul' f g h e)

theorem lv_pos (f : torusOne.positiveFunctions) : 0 < lv l f := (l.toFun f).2

theorem lv_const (q : ℚ) (hq : 0 < q) : lv l (constP torusOne q hq) = q :=
  map_constP (Rat.castHom ℝ) torusOne (lv l) (fun f => (lv_pos l f).ne')
    (fun _ _ _ e => lv_add l e) (fun _ _ _ e => lv_mul l e) q hq

theorem character_add (v w : Fin 1 →₀ ℤ) :
    ((PositiveTorus.character torusOne (v + w) : torusOne.positiveFunctions) : FF torusOne) =
      PositiveTorus.character torusOne v * PositiveTorus.character torusOne w := by
  show algebraMap _ (FF torusOne) _ = algebraMap _ _ _ * algebraMap _ _ _
  rw [← map_mul, AddMonoidAlgebra.single_mul_single, one_mul]

theorem lv_char (k : ℤ) :
    lv l (PositiveTorus.character torusOne (k • e1)) = (lv l Xc) ^ k := by
  induction k using Int.induction_on with
  | zero =>
    rw [zero_smul, zpow_zero]
    have : PositiveTorus.character torusOne 0 = constP torusOne 1 one_pos := Subtype.ext rfl
    rw [this, lv_const]; simp
  | succ k ih =>
    rw [add_smul, one_smul, lv_mul l (character_add _ _), ih, zpow_add_one₀ (lv_pos l Xc).ne']
  | pred k ih =>
    have h := lv_mul l (character_add ((-(k : ℤ) - 1) • e1) e1)
    have hk : (-(k : ℤ) - 1) • e1 + e1 = (-(k : ℤ)) • e1 := by
      rw [sub_smul, one_smul, sub_add_cancel]
    rw [hk, ih] at h
    rw [zpow_sub_one₀ (lv_pos l Xc).ne', h]
    field_simp [(lv_pos l Xc).ne']

theorem lv_monomial (m : Fin 1 →₀ ℤ) (q : ℚ) (hq : 0 < q) :
    lv l (posPoly torusOne (.single m q) (AddMonoidAlgebra.single_ne_zero.mpr hq.ne')
      (single_nonneg m hq.le)) = q * (lv l Xc) ^ (m 0) := by
  have h := lv_mul l (f := constP torusOne q hq) (g := PositiveTorus.character torusOne m)
    (h := posPoly torusOne (.single m q) (AddMonoidAlgebra.single_ne_zero.mpr hq.ne')
      (single_nonneg m hq.le)) (by
      show algebraMap _ (FF torusOne) _ = algebraMap _ _ _ * algebraMap _ _ _
      rw [← map_mul]; congr 1
      change _ = AddMonoidAlgebra.single 0 q * _
      rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one])
  rw [h, lv_const]
  conv_lhs => rw [eq_smul_e1 m]
  rw [lv_char]

theorem lv_poly (a : AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ)) (ha : a ≠ 0) (hn : ∀ v, 0 ≤ a.coeff v) :
    lv l (posPoly torusOne a ha hn) = ev (l.toFun Xc) a := by
  obtain ⟨p⟩ := a
  induction p using Finsupp.induction with
  | zero => exact absurd rfl ha
  | single_add m b f hm hb ih =>
    have hb' : 0 < b := by
      have := hn m
      simp only [Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.notMem_support_iff.1 hm, add_zero] at this
      exact lt_of_le_of_ne this (Ne.symm hb)
    have hsplit : (AddMonoidAlgebra.ofCoeff (Finsupp.single m b + f) :
        AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ)) = .single m b + .ofCoeff f := rfl
    by_cases hf0 : f = 0
    · subst hf0
      have e : (AddMonoidAlgebra.ofCoeff (Finsupp.single m b + 0) :
          AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ)) = .single m b := by rw [add_zero]; rfl
      have hp : posPoly torusOne _ ha hn = posPoly torusOne (.single m b)
          (AddMonoidAlgebra.single_ne_zero.mpr hb) (single_nonneg m hb'.le) :=
        Subtype.ext (congrArg (algebraMap _ (FF torusOne)) e)
      rw [hp, lv_monomial l m b hb', e, ev_single]; rfl
    · have hnf : ∀ v, 0 ≤ (AddMonoidAlgebra.ofCoeff f : AddMonoidAlgebra ℚ _).coeff v := by
        intro v
        by_cases hv : v = m
        · subst hv; show 0 ≤ f v; rw [Finsupp.notMem_support_iff.1 hm]
        · have := hn v
          simpa [Finsupp.single_apply, Ne.symm hv] using this
      have hf0' : (AddMonoidAlgebra.ofCoeff f : AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ)) ≠ 0 :=
        fun h => hf0 (congrArg AddMonoidAlgebra.coeff h)
      have h := lv_add l (f := posPoly torusOne (.single m b)
        (AddMonoidAlgebra.single_ne_zero.mpr hb) (single_nonneg m hb'.le))
        (g := posPoly torusOne (.ofCoeff f) hf0' hnf)
        (h := posPoly torusOne _ ha hn) (by
          show algebraMap _ (FF torusOne) _ = algebraMap _ _ _ + algebraMap _ _ _
          rw [← map_add, hsplit])
      rw [h, lv_monomial l m b hb', ih hf0' hnf, hsplit, map_add, ev_single]; rfl

theorem lv_eq (f : torusOne.positiveFunctions) {a b : AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ)}
    (ha : a ≠ 0) (hb : b ≠ 0) (hna : ∀ v, 0 ≤ a.coeff v) (hnb : ∀ v, 0 ≤ b.coeff v)
    (h : (f : FF torusOne) * algebraMap _ _ b = algebraMap _ _ a) :
    lv l f = ev (l.toFun Xc) a / ev (l.toFun Xc) b := by
  have e := lv_mul l (f := f) (g := posPoly torusOne b hb hnb) (h := posPoly torusOne a ha hna)
    h.symm
  rw [lv_poly, lv_poly] at e
  rw [e, mul_div_assoc, div_self (ev_pos _ hb hnb).ne', mul_one]

end Classify

/-- `𝔾_m¹(ℝ>0) = ℝ>0`, `l ↦ l(X)`. -/
def pointOneEquiv : torusOne.Point PosReal ≃ PosReal where
  toFun l := l.toFun Xc
  invFun := evalPoint
  left_inv l := by
    refine PositiveTorus.Point.ext (funext fun f => Subtype.ext ?_)
    obtain ⟨a, b, ha, hb, hna, hnb, hf⟩ := f.2
    show evalF _ f = lv l f
    rw [lv_eq l f ha hb hna hnb hf, evalF_eq _ f (ev_pos _ hb hnb).ne' hf]
  right_inv x := by
    apply Subtype.ext
    show evalF x Xc = x
    rw [evalF_eq x Xc (b := 1) (a := .single e1 1) (by rw [map_one]; exact one_ne_zero)
      (by rw [map_one, mul_one]; rfl), ev_single, map_one]
    simp

/-- The lattice automorphism `-1` of `ℤ¹`. -/
def negE : (Fin 1 →₀ ℤ) ≃+ (Fin 1 →₀ ℤ) := AddEquiv.neg _

/-- The inversion `X ↦ X⁻¹` of `𝔾_m¹`, a positive map. -/
def invHom : torusOne ⟶ torusOne :=
  show PositiveMap torusOne torusOne from
  { pullback := fun f => ⟨latticeTorus.monomialPullback negE f,
      (PositiveTorus.monomialIso (H₁ := torusOne) (H₂ := torusOne) negE).mapsTo_pullback f.2⟩
    map_add' := fun _ _ _ e => by simp only [e, map_add]
    map_mul' := fun _ _ _ e => by simp only [e, map_mul] }

theorem monomialPullback_negE_negE (z : FF torusOne) :
    latticeTorus.monomialPullback negE (latticeTorus.monomialPullback negE z) = z := by
  have : ((latticeTorus.monomialPullback negE).toRingHom.comp
      (latticeTorus.monomialPullback negE).toRingHom) = RingHom.id (FF torusOne) := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors (AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ)))
      (RingHom.ext fun a => ?_)
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      latticeTorus.monomialPullback_algebraMap, RingHom.id_apply]
    congr 1
    refine AddMonoidAlgebra.ext (Finsupp.ext fun v => ?_)
    simp [AddMonoidAlgebra.domCongr, negE]
  exact congrArg (fun φ : FF torusOne →+* FF torusOne => φ z) this

theorem invHom_invHom : invHom ≫ invHom = 𝟙 torusOne :=
  PositiveMap.ext (funext fun f => Subtype.ext (monomialPullback_negE_negE f))

theorem invHom_X (l : torusOne.Point PosReal) :
    (((PositiveTorus.pointsFunctor PosReal).map invHom l).toFun Xc : ℝ) =
      ((l.toFun Xc : PosReal) : ℝ)⁻¹ := by
  have e : PositiveMap.pullback invHom Xc = PositiveTorus.character torusOne ((-1 : ℤ) • e1) := by
    apply Subtype.ext
    show latticeTorus.monomialPullback negE (algebraMap _ _ _) = algebraMap _ _ _
    rw [latticeTorus.monomialPullback_algebraMap]
    congr 1
    refine AddMonoidAlgebra.ext (Finsupp.ext fun v => ?_)
    simp [AddMonoidAlgebra.domCongr, negE]
  show lv l (PositiveMap.pullback invHom Xc) = _
  rw [e, lv_char, _root_.zpow_neg_one]; rfl

section FourPoint
open Fin.NatCast

/-- `SL_2(ℝ)`. -/
abbrev SLR : Type := SpecialLinearGroup (Fin 2) ℝ

/-- The flag `x₁(z)B⁻`, the point `z` of `ℝ ⊆ P¹(ℝ)`. -/
def pt (z : ℝ) : FlagVariety 1 ℝ := QuotientGroup.mk (unitri z * W ℝ)

/-- The flag `B⁺`, the point `∞` of `P¹(ℝ)`. -/
def inf : FlagVariety 1 ℝ := QuotientGroup.mk 1

theorem mk_eq_pt_iff (a : SLR) (z : ℝ) :
    (QuotientGroup.mk a : FlagVariety 1 ℝ) = pt z ↔
      (a : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = a 1 0 * z := by
  rw [pt, flag_eq_iff, unitri_mul_W]
  simp

theorem mk_eq_inf_iff (a : SLR) :
    (QuotientGroup.mk a : FlagVariety 1 ℝ) = inf ↔ (a : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := by
  rw [inf, flag_eq_iff]
  simp [eq_comm]

/-- The element `!![a, b; c, d]` of `SL_2(ℝ)`. -/
def mat (a b c d : ℝ) (h : a * d - b * c = 1) : SLR :=
  ⟨!![a, b; c, d], by rw [det_fin_two_of]; exact h⟩

theorem smul_pt (g : SLR) (z : ℝ) :
    g • pt z = QuotientGroup.mk (g * (unitri z * W ℝ)) := by
  rw [pt, MulAction.Quotient.smul_mk, smul_eq_mul]

theorem col_pt (g : SLR) (z : ℝ) :
    ((g * (unitri z * W ℝ) : SLR) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = g 0 0 * z + g 0 1 ∧
    ((g * (unitri z * W ℝ) : SLR) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = g 1 0 * z + g 1 1 := by
  rw [coe_mul, unitri_mul_W]
  simp [mul_apply, Fin.sum_univ_two]

theorem mat_smul_pt {a b c d : ℝ} (h : a * d - b * c = 1) {z w : ℝ}
    (e : a * z + b = (c * z + d) * w) : mat a b c d h • pt z = pt w := by
  rw [smul_pt, mk_eq_pt_iff, (col_pt _ _).1, (col_pt _ _).2]
  simpa [mat] using e

theorem mat_smul_pt_inf {a b c d : ℝ} (h : a * d - b * c = 1) {z : ℝ}
    (e : c * z + d = 0) : mat a b c d h • pt z = inf := by
  rw [smul_pt, mk_eq_inf_iff, (col_pt _ _).2]
  simpa [mat] using e

theorem mat_smul_inf {a b c d : ℝ} (h : a * d - b * c = 1) {w : ℝ}
    (e : a = c * w) : mat a b c d h • inf = pt w := by
  rw [inf, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, mk_eq_pt_iff]
  simpa [mat] using e

theorem mat_smul_inf_inf {a b c d : ℝ} (h : a * d - b * c = 1)
    (e : c = 0) : mat a b c d h • inf = inf := by
  show (QuotientGroup.mk (mat a b c d h * 1) : FlagVariety 1 ℝ) = inf
  rw [mul_one, mk_eq_inf_iff]
  simpa [mat] using e

theorem inf_eq : flagPlus 1 ℝ = inf := rfl

theorem minus_eq_pt : flagMinus 1 ℝ = pt 0 := by
  rw [minus_eq, mk_eq_pt_iff]; simp [W]

theorem unitri_smul_minus (a : ℝ) : unitri a • flagMinus 1 ℝ = pt a := by
  rw [minus_eq, MulAction.Quotient.smul_mk, smul_eq_mul]; rfl

theorem unitri_mem_positive' {a : ℝ} (ha : 0 < a) : unitri a ∈ positiveUpperUnipotent := by
  refine ⟨fun i => by fin_cases i <;> rfl,
    tput_fin_two (by simp [unitri]) (by simp [unitri]) (by simp [unitri, ha]) (by simp [unitri])⟩

/-- The sequence `u₀ = x₁(a)`, `u_j = x₁(b)` (`j ≥ 1`). -/
def uab (a b : ℝ) : ℕ → SLR := fun j => if j = 0 then unitri a else unitri b

theorem uab_mem {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (j : ℕ) :
    uab a b j ∈ positiveUpperUnipotent := by
  unfold uab; split_ifs
  exacts [unitri_mem_positive' ha, unitri_mem_positive' hb]

theorem tuple_uab_three (a b : ℝ) :
    (positiveFlagTuple 1 (uab a b) : Fin 3 → FlagVariety 1 ℝ) = ![inf, pt 0, pt a] := by
  funext i
  fin_cases i
  · simp [positiveFlagTuple, inf_eq]
  · simp [positiveFlagTuple, minus_eq_pt]
  · simp [positiveFlagTuple, uab, unitri_smul_minus]

theorem tuple_uab_four (a b : ℝ) :
    (positiveFlagTuple 1 (uab a b) : Fin 4 → FlagVariety 1 ℝ) =
      ![inf, pt 0, pt a, pt (a + b)] := by
  funext i
  fin_cases i
  · simp [positiveFlagTuple, inf_eq]
  · simp [positiveFlagTuple, minus_eq_pt]
  · simp [positiveFlagTuple, uab, unitri_smul_minus]
  · simp [positiveFlagTuple, uab, List.range_succ, minus_eq, MulAction.Quotient.smul_mk]
    rw [mk_eq_pt_iff, coe_mul, coe_mul]
    simp [unitri, W, mul_apply, Fin.sum_univ_two]
    ring

theorem pos_three {y : Fin 3 → FlagVariety 1 ℝ} (g : SLR) {a : ℝ} (ha : 0 < a)
    (h : g • y = ![inf, pt 0, pt a]) : IsPositiveConfiguration 1 (configurationSpace.mk y) :=
  ⟨uab a a, uab_mem ha ha, (mk_eq_mk_iff _ _).2 ⟨g, h.trans (tuple_uab_three a a).symm⟩⟩

theorem pos_four {y : Fin 4 → FlagVariety 1 ℝ} (g : SLR) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : g • y = ![inf, pt 0, pt a, pt (a + b)]) :
    IsPositiveConfiguration 1 (configurationSpace.mk y) :=
  ⟨uab a b, uab_mem ha hb, (mk_eq_mk_iff _ _).2 ⟨g, h.trans (tuple_uab_four a b).symm⟩⟩

/-- The Möbius map `z ↦ (z - q)/((q - p)(z - p))`, sending `(p, q, ∞)` to `(∞, 0, 1/(q - p))`. -/
def mob (p q : ℝ) (h : p ≠ q) : SLR :=
  mat (1 / (q - p)) (-q / (q - p)) 1 (-p) (by
    have : q - p ≠ 0 := sub_ne_zero.2 h.symm
    field_simp; ring)

theorem pos_inf_pt_pt {p q : ℝ} (h : p < q) :
    IsPositiveConfiguration 1 (configurationSpace.mk ![inf, pt p, pt q]) := by
  refine pos_three (mat 1 (-p) 0 1 (by ring)) (a := q - p) (by linarith) ?_
  funext i
  fin_cases i
  · exact mat_smul_inf_inf _ rfl
  · exact mat_smul_pt _ (by ring)
  · exact mat_smul_pt _ (by ring)

theorem pos_pt_pt_inf {p q : ℝ} (h : p < q) :
    IsPositiveConfiguration 1 (configurationSpace.mk ![pt p, pt q, inf]) := by
  have hqp : q - p ≠ 0 := by linarith
  refine pos_three (mob p q h.ne) (a := 1 / (q - p)) (by simp; linarith) ?_
  funext i
  fin_cases i
  · exact mat_smul_pt_inf _ (by ring)
  · exact mat_smul_pt _ (by field_simp; ring)
  · exact mat_smul_inf _ (by ring)

theorem pos_pt_inf_pt {p q : ℝ} (h : p < q) :
    IsPositiveConfiguration 1 (configurationSpace.mk ![pt q, inf, pt p]) := by
  have hqp : q - p ≠ 0 := by linarith
  refine pos_three (mat 0 (-1) 1 (-q) (by ring)) (a := 1 / (q - p)) (by simp; linarith) ?_
  funext i
  fin_cases i
  · exact mat_smul_pt_inf _ (by ring)
  · exact mat_smul_inf _ (by ring)
  · exact mat_smul_pt _ (by field_simp; ring)

theorem pos_pt_pt_pt {p q z : ℝ} (hpq : p ≠ q) (hzp : z ≠ p)
    (hw : 0 < (z - q) / ((q - p) * (z - p))) :
    IsPositiveConfiguration 1 (configurationSpace.mk ![pt p, pt q, pt z]) := by
  have hqp : q - p ≠ 0 := sub_ne_zero.2 hpq.symm
  have hzp' : z - p ≠ 0 := sub_ne_zero.2 hzp
  refine pos_three (mob p q hpq) hw ?_
  funext i
  fin_cases i
  · exact mat_smul_pt_inf _ (by ring)
  · exact mat_smul_pt _ (by field_simp; ring)
  · exact mat_smul_pt _ (by field_simp; ring)

theorem isOpposite_pt_pt {p q : ℝ} (h : p ≠ q) : FlagVariety.IsOpposite (pt p) (pt q) :=
  isOpposite_mk_of_det _ _ (by rw [unitri_mul_W, unitri_mul_W]; simpa [sub_eq_zero] using h)

theorem isOpposite_inf_pt (p : ℝ) : FlagVariety.IsOpposite inf (pt p) :=
  isOpposite_mk_of_det _ _ (by rw [unitri_mul_W]; simp)

theorem isOpposite_pt_inf (p : ℝ) : FlagVariety.IsOpposite (pt p) inf :=
  isOpposite_mk_of_det _ _ (by rw [unitri_mul_W]; simp)

/-- The positive map `0 ↦ B⁺ = ∞`, `1 ↦ B⁻ = 0`, `2 ↦ x₁(1)B⁻ = 1`, `3 ↦ x₁(1 + r)B⁻ = 1 + r` on
the cyclic set `ℤ/4 = Fin 4`: four flags with cross-ratio `r`. -/
def beta (r : ℝ) : Fin 4 → FlagVariety 1 ℝ := ![inf, pt 0, pt 1, pt (1 + r)]

theorem beta_isOpposite {r : ℝ} (hr : 0 < r) {i j : Fin 4} (h : i ≠ j) :
    FlagVariety.IsOpposite (beta r i) (beta r j) := by
  fin_cases i <;> fin_cases j <;> simp only [beta] <;>
    first
    | exact absurd rfl h
    | exact isOpposite_inf_pt _
    | exact isOpposite_pt_inf _
    | exact isOpposite_pt_pt (by simp; linarith)
    | exact isOpposite_pt_pt (by norm_num)

/-- Rotating the four points by one step inverts the cross-ratio: `(0, 1, 1 + r, ∞)` is moved onto
`(∞, 0, 1, 1 + r⁻¹)` by `z ↦ c(z - 1)/z`, `c = (1 + r)/r`. -/
theorem beta_rotate_one {r : ℝ} (hr : 0 < r) :
    ∃ g : SLR, ∀ i : Fin 4, g • beta r (i + 1) = beta r⁻¹ i := by
  set t := Real.sqrt ((1 + r) / r)
  have ht : 0 < t := Real.sqrt_pos.2 (by positivity)
  have ht2 : t * t = (1 + r) / r := Real.mul_self_sqrt (by positivity)
  refine ⟨mat t (-t) t⁻¹ 0 (by field_simp; ring), fun i => ?_⟩
  fin_cases i
  · exact mat_smul_pt_inf _ (by ring)
  · exact mat_smul_pt _ (by ring)
  · change _ • pt (1 + r) = pt 1
    refine mat_smul_pt _ ?_
    field_simp
    field_simp at ht2
    linear_combination ht2
  · change _ • inf = pt (1 + r⁻¹)
    refine mat_smul_inf _ ?_
    field_simp
    field_simp at ht2
    linear_combination ht2

theorem beta_rotate (m : ℕ) : ∀ {r : ℝ}, 0 < r →
    ∃ g : SLR, ∀ i : Fin 4, g • beta r (i + (m : Fin 4)) = beta (if Even m then r else r⁻¹) i := by
  induction m with
  | zero => intro r _; exact ⟨1, fun i => by simp⟩
  | succ m ih =>
    intro r hr
    obtain ⟨g₁, h₁⟩ := beta_rotate_one hr
    obtain ⟨g₂, h₂⟩ := ih (inv_pos.2 hr)
    refine ⟨g₂ * g₁, fun i => ?_⟩
    rw [mul_smul, Nat.cast_succ, ← add_assoc, h₁, h₂]
    congr 1
    rcases Nat.even_or_odd m with h | h
    · simp [h, Nat.even_add_one]
    · simp [Nat.not_even_iff_odd.2 h, Nat.even_add_one]

theorem isPositiveMap_beta {r : ℝ} (hr : 0 < r) : IsPositiveMap 1 (beta r) := by
  intro k x hx hs
  have hk : k ≤ 4 := by simpa using Fintype.card_le_of_injective x hx
  interval_cases k
  · exact isPositive_fin_zero _
  · exact isPositive_fin_one _
  · exact isPositive_of_isOpposite _ (beta_isOpposite hr (hx.ne (by decide)))
  · have e : beta r ∘ x = ![beta r (x 0), beta r (x 1), beta r (x 2)] := by
      funext i; fin_cases i <;> rfl
    have h := hs 0 1 2 (by decide) (by decide)
    rw [e]
    rw [sbtw_fin_iff] at h
    generalize x 0 = a at h ⊢
    generalize x 1 = b at h ⊢
    generalize x 2 = c at h ⊢
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp only [beta] <;>
      first
      | exact absurd h (by decide)
      | exact pos_inf_pt_pt (by linarith)
      | exact pos_pt_pt_inf (by linarith)
      | exact pos_pt_inf_pt (by linarith)
      | exact pos_pt_pt_pt (by intro h; linarith) (by intro h; linarith)
          (by rw [div_pos_iff]; first
                | (left; constructor <;> nlinarith)
                | (right; constructor <;> nlinarith))
  · have h := rotation_fin4 (x 0) (x 1) (x 2) (x 3)
      ((sbtw_fin_iff _ _ _).1 (hs 0 1 2 (by decide) (by decide)))
      ((sbtw_fin_iff _ _ _).1 (hs 0 1 3 (by decide) (by decide)))
      ((sbtw_fin_iff _ _ _).1 (hs 0 2 3 (by decide) (by decide)))
      ((sbtw_fin_iff _ _ _).1 (hs 1 2 3 (by decide) (by decide)))
    have e : beta r ∘ x = fun i => beta r (i + ((x 0).val : Fin 4)) := by
      funext i
      simp only [Function.comp_apply, Fin.cast_val_eq_self]
      fin_cases i
      · simp
      · show beta r (x 1) = beta r (1 + x 0); rw [h.1, add_comm]
      · show beta r (x 2) = beta r (2 + x 0); rw [h.2.1, add_comm]
      · show beta r (x 3) = beta r (3 + x 0); rw [h.2.2, add_comm]
    obtain ⟨g, hg⟩ := beta_rotate (x 0).val hr
    have hr' : 0 < (if Even (x 0).val then r else r⁻¹) := by split_ifs <;> positivity
    rw [e]
    exact pos_four g one_pos hr' (funext fun i => (hg i).trans (by simp [beta]))

theorem smul_inf_eq_inf {g : SLR} (h : g • inf = inf) : (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := by
  have h' : (QuotientGroup.mk (g * 1) : FlagVariety 1 ℝ) = inf := h
  rwa [mul_one, mk_eq_inf_iff] at h'

theorem smul_pt_eq_pt {g : SLR} {z w : ℝ} (h : g • pt z = pt w) :
    (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * z + g 0 1 = (g 1 0 * z + g 1 1) * w := by
  rwa [smul_pt, mk_eq_pt_iff, (col_pt _ _).1, (col_pt _ _).2] at h

/-- The cross-ratio `r` of `beta r` is an invariant: `g • beta r' = beta r` forces `r = r'`. -/
theorem eq_of_smul_beta {g : SLR} {r r' : ℝ} (h : ∀ i, g • beta r' i = beta r i) : r = r' := by
  have h0 := smul_inf_eq_inf (h 0)
  have h1 := smul_pt_eq_pt (h 1)
  have h2 := smul_pt_eq_pt (h 2)
  have h3 := smul_pt_eq_pt (h 3)
  have hd : (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    rw [← det_fin_two]; exact g.2
  rw [h0] at h1 h2 h3 hd
  simp only [zero_mul, zero_add, mul_zero, mul_one, sub_zero] at h1 h2 h3 hd
  rw [h1] at h2 h3
  simp only [add_zero] at h2 h3
  rw [← h2] at h3 hd
  have hne : (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ≠ 0 := fun e => by rw [e] at hd; simp at hd
  have := mul_left_cancel₀ hne h3
  linarith

theorem smul_minus_eq_pt (M : SLR) (h : (M : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ≠ 0) :
    M • flagMinus 1 ℝ = pt ((M : Matrix (Fin 2) (Fin 2) ℝ) 0 1 / M 1 1) := by
  rw [minus_eq, MulAction.Quotient.smul_mk, smul_eq_mul, mk_eq_pt_iff, coe_mul, coe_W]
  simp [mul_apply, Fin.sum_univ_two]
  field_simp

/-- Every positive configuration of four flags is `SL_2(ℝ)`-conjugate to some `beta r`. -/
theorem exists_smul_beta {u : ℕ → SLR} (hu : ∀ j, u j ∈ positiveUpperUnipotent) :
    ∃ r : ℝ, 0 < r ∧ ∃ g : SLR,
      g • (positiveFlagTuple 1 u : Fin 4 → FlagVariety 1 ℝ) = beta r := by
  have hl0 : (u 0 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := (hu 0).2.1 (show (0 : Fin 2) < 1 by decide)
  have a00 := pos_entry_of_tput (hu 0).2 0 0 le_rfl
  have a01 := pos_entry_of_tput (hu 0).2 0 1 (by decide)
  have a11 := pos_entry_of_tput (hu 0).2 1 1 le_rfl
  have b01 := pos_entry_of_tput (hu 1).2 0 1 (by decide)
  have b11 := pos_entry_of_tput (hu 1).2 1 1 le_rfl
  set p := (u 0 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 / (u 0 : Matrix (Fin 2) (Fin 2) ℝ) 1 1
  set q := ((u 0 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (u 1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 +
      (u 0 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * (u 1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1) /
    ((u 0 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * (u 1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1)
  have hp : 0 < p := div_pos a01 a11
  have hpq : p < q := by
    rw [div_lt_div_iff₀ a11 (mul_pos a11 b11)]
    nlinarith [mul_pos (mul_pos a00 b01) a11]
  have e2 : (positiveFlagTuple 1 u : Fin 4 → FlagVariety 1 ℝ) 2 = pt p := by
    simp only [positiveFlagTuple]
    simp only [Fin.isValue, Fin.val_two, OfNat.ofNat_ne_zero, if_false]
    simp [smul_minus_eq_pt _ a11.ne', p]
  have e3 : (positiveFlagTuple 1 u : Fin 4 → FlagVariety 1 ℝ) 3 = pt q := by
    simp only [positiveFlagTuple]
    have h11 : ((u 0 * u 1 : SLR) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ≠ 0 := by
      simp [coe_mul, mul_apply, Fin.sum_univ_two, hl0]; exact ⟨a11.ne', b11.ne'⟩
    simp [List.range_succ, smul_minus_eq_pt _ h11]
    simp [q, mul_apply, Fin.sum_univ_two, hl0]
  set t := Real.sqrt p
  have ht : 0 < t := Real.sqrt_pos.2 hp
  have ht2 : t * t = p := Real.mul_self_sqrt hp.le
  set g := mat t⁻¹ 0 0 t (by field_simp; ring)
  refine ⟨q / p - 1, by rw [sub_pos, one_lt_div hp]; exact hpq, g, funext fun i => ?_⟩
  fin_cases i
  · exact mat_smul_inf_inf _ rfl
  · change g • (positiveFlagTuple 1 u : Fin 4 → FlagVariety 1 ℝ) 1 = beta (q / p - 1) 1
    rw [show (positiveFlagTuple 1 u : Fin 4 → FlagVariety 1 ℝ) 1 = pt 0 by
      simp [positiveFlagTuple, minus_eq_pt]]
    exact mat_smul_pt _ (by simp)
  · change g • (positiveFlagTuple 1 u : Fin 4 → FlagVariety 1 ℝ) 2 = beta (q / p - 1) 2
    rw [e2]
    refine mat_smul_pt _ ?_
    field_simp
    linarith
  · change g • (positiveFlagTuple 1 u : Fin 4 → FlagVariety 1 ℝ) 3 = beta (q / p - 1) 3
    rw [e3]
    refine mat_smul_pt _ ?_
    field_simp
    linear_combination (-q) * ht2

/-- The positive chart of `Conf_s(B)`, `s ⊆ ℤ/4`: `𝔾_m¹` (the cross-ratio) for `s = ℤ/4`, and
`𝔾_m⁰` for `|s| ≤ 3` (then `Conf_s(B)` is a point). -/
def torusFour (s : Finset (Fin 4)) : PositiveTorus :=
  if s = Finset.univ then torusOne else torusZero

theorem torusFour_univ {s : Finset (Fin 4)} (h : s = Finset.univ) : torusFour s = torusOne :=
  if_pos h

theorem torusFour_ne {s : Finset (Fin 4)} (h : s ≠ Finset.univ) : torusFour s = torusZero :=
  if_neg h

theorem hom_eq_of_eq_zero {X Y : PositiveTorus} (h : Y = torusZero) (a b : X ⟶ Y) : a = b := by
  subst h; exact Subsingleton.elim a b

theorem eq_univ_of_injective {s t : Finset (Fin 4)} (hs : s = Finset.univ) (f : s → t)
    (hf : Function.Injective f) : t = Finset.univ := by
  subst hs
  refine Finset.eq_univ_of_card t (le_antisymm (Finset.card_le_univ t) ?_)
  simpa using Fintype.card_le_of_injective f hf

/-- A cyclic self-map of `ℤ/4` is a rotation `a ↦ a + f(0)`. -/
theorem rotation_of_cyclic {s t : Finset (Fin 4)} (hs : s = Finset.univ) (ht : t = Finset.univ)
    (f : s → t) (hf' : ∀ a b c, sbtw a b c → sbtw (f a) (f b) (f c)) (a : s) :
    (f a).1 = a.1 + (f ⟨0, hs ▸ Finset.mem_univ 0⟩).1 := by
  subst hs ht
  have key := fun (i j l : Fin 4) (h : sbtw i j l) =>
    (sbtw_fin_iff _ _ _).1 (hf' ⟨i, Finset.mem_univ i⟩ ⟨j, Finset.mem_univ j⟩
      ⟨l, Finset.mem_univ l⟩ h)
  have h := rotation_fin4 _ _ _ _ (key 0 1 2 (by rw [sbtw_fin_iff]; decide))
    (key 0 1 3 (by rw [sbtw_fin_iff]; decide)) (key 0 2 3 (by rw [sbtw_fin_iff]; decide))
    (key 1 2 3 (by rw [sbtw_fin_iff]; decide))
  obtain ⟨a, ha⟩ := a
  fin_cases a
  · simp
  · exact h.1.trans (add_comm _ _)
  · exact h.2.1.trans (add_comm _ _)
  · exact h.2.2.trans (add_comm _ _)

/-- `Res` on the chart `𝔾_m¹` along a rotation by `m`: `X ↦ X` for `m` even, `X ↦ X⁻¹` for `m`
odd. -/
def rotHom (m : Fin 4) : torusOne ⟶ torusOne :=
  if Even m.val then 𝟙 torusOne else invHom

theorem rotHom_add (a b : Fin 4) : rotHom (a + b) = rotHom b ≫ rotHom a := by
  unfold rotHom
  have h := even_add_fin4 a b
  by_cases ha : Even a.val <;> by_cases hb : Even b.val
  · rw [if_pos (h.2 (iff_of_true ha hb)), if_pos ha, if_pos hb, Category.comp_id]
  · rw [if_neg (fun e => hb ((h.1 e).1 ha)), if_pos ha, if_neg hb, Category.comp_id]
  · rw [if_neg (fun e => ha ((h.1 e).2 hb)), if_neg ha, if_pos hb, Category.id_comp]
  · rw [if_pos (h.2 (iff_of_false ha hb)), if_neg ha, if_neg hb, invHom_invHom]

/-- `Res` along a cyclic injection `f : s → t` of subsets of `ℤ/4`. -/
def resFour {s t : Finset (Fin 4)} (f : s → t) (hf : Function.Injective f) :
    torusFour t ⟶ torusFour s :=
  if hs : s = Finset.univ then
    eqToHom (torusFour_univ (eq_univ_of_injective hs f hf)) ≫
      rotHom (f ⟨0, hs ▸ Finset.mem_univ 0⟩).1 ≫ eqToHom (torusFour_univ hs).symm
  else toZero _ ≫ eqToHom (torusFour_ne hs).symm

theorem resFour_id (s : Finset (Fin 4)) :
    resFour (id : s → s) Function.injective_id = 𝟙 (torusFour s) := by
  by_cases hs : s = Finset.univ
  · have h : rotHom ((id (⟨0, hs ▸ Finset.mem_univ 0⟩ : s)).1) = 𝟙 torusOne := by
      simp [rotHom]
    unfold resFour
    rw [dif_pos hs, h]
    simp
  · exact hom_eq_of_eq_zero (torusFour_ne hs) _ _

theorem resFour_comp {s t u : Finset (Fin 4)} (f : s → t) (g : t → u)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hg' : ∀ a b c, sbtw a b c → sbtw (g a) (g b) (g c)) :
    resFour (g ∘ f) (hg.comp hf) = resFour g hg ≫ resFour f hf := by
  by_cases hs : s = Finset.univ
  · have ht := eq_univ_of_injective hs f hf
    have hu := eq_univ_of_injective ht g hg
    unfold resFour
    rw [dif_pos hs, dif_pos ht, dif_pos hs]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [Function.comp_apply, rotation_of_cyclic ht hu g hg', rotHom_add]
    simp only [Category.assoc]
  · exact hom_eq_of_eq_zero (torusFour_ne hs) _ _

/-- The class of `beta r` restricted to `s ⊆ ℤ/4`, a point of `Conf⁺_s(B)`. -/
def confBeta (s : Finset (Fin 4)) (r : PosReal) : positiveMapConfigurations 1 s :=
  ⟨_, beta r.1 ∘ Subtype.val,
    isPositiveMap_comp (isPositiveMap_beta r.2) _ Subtype.val_injective fun _ _ _ h => h, rfl⟩

/-- `Conf⁺_4(B) = ℝ>0` for `SL_2`: `r ↦ [(∞, 0, 1, 1 + r)]` is a bijection. -/
theorem confBeta_bijective : Function.Bijective (confBeta Finset.univ) := by
  refine ⟨fun r r' h => ?_, ?_⟩
  · obtain ⟨g, hg⟩ := (mk_eq_mk_iff _ _).1 (congrArg Subtype.val h)
    exact Subtype.ext (eq_of_smul_beta fun i => congrFun hg ⟨i, Finset.mem_univ i⟩)
  · rintro ⟨_, β, hβ, rfl⟩
    let x : Fin 4 → (Finset.univ : Finset (Fin 4)) := fun i => ⟨i, Finset.mem_univ i⟩
    obtain ⟨u, hu, e⟩ := hβ 4 x (fun i j h => congrArg Subtype.val h)
      (fun i j l hij hjl => (sbtw_fin_iff i j l).2 (Or.inl ⟨hij, hjl⟩))
    obtain ⟨r, hr, g, hg⟩ := exists_smul_beta hu
    obtain ⟨g', hg'⟩ := (mk_eq_mk_iff _ _).1 e
    refine ⟨⟨r, hr⟩, Subtype.ext ((mk_eq_mk_iff _ _).2 ⟨g * g', funext fun a => ?_⟩)⟩
    have h1 := congrFun hg' a.1
    have h2 := congrFun hg a.1
    simp only [Pi.smul_apply, Function.comp_apply] at h1 h2 ⊢
    rw [mul_smul]
    exact (congrArg (g • ·) h1).trans h2

/-- `Conf⁺_s(B)` is a point for `s ⊊ ℤ/4` (at most three flags). -/
theorem subsingleton_conf {s : Finset (Fin 4)} (hs : s ≠ Finset.univ) :
    Subsingleton (positiveMapConfigurations 1 s) := by
  refine ⟨?_⟩
  rintro ⟨_, β, hβ, rfl⟩ ⟨_, β', hβ', rfl⟩
  refine Subtype.ext ?_
  have hk : s.card ≤ 3 := by
    have := Finset.card_lt_card (Finset.ssubset_univ_iff.2 hs)
    simp at this; omega
  let x : Fin s.card → s := fun i => ⟨s.orderEmbOfFin rfl i, s.orderEmbOfFin_mem rfl i⟩
  have hx : Function.Injective x := fun i j h =>
    (s.orderEmbOfFin rfl).injective (congrArg Subtype.val h)
  refine mk_eq_of_isPositiveMap hk x
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨hx, by simp⟩) ?_ hβ hβ'
  intro i j l hij hjl
  exact (sbtw_fin_iff _ _ _).2 (Or.inl ⟨(s.orderEmbOfFin rfl).strictMono hij,
    (s.orderEmbOfFin rfl).strictMono hjl⟩)

/-- `Conf_s(B)(ℝ>0) = Conf⁺_s(B)`: for `s = ℤ/4`, `l ↦ [(∞, 0, 1, 1 + l(X))]`; for `s ⊊ ℤ/4`
the unique map between points. -/
def realPointsFour (s : Finset (Fin 4)) :
    (torusFour s).Point PosReal ≃ positiveMapConfigurations 1 s :=
  if hs : s = Finset.univ then
    (Equiv.cast (congrArg (fun H => H.Point PosReal) (torusFour_univ hs))).trans
      (pointOneEquiv.trans (Equiv.ofBijective (confBeta s) (by subst hs; exact confBeta_bijective)))
  else
    haveI := subsingleton_conf hs
    haveI : Subsingleton ((torusFour s).Point PosReal) := by
      rw [torusFour_ne hs]; infer_instance
    equivOfSubsingletonOfSubsingleton (fun _ => confBeta s ⟨1, one_pos⟩)
      fun _ => cast (congrArg (fun H => H.Point PosReal) (torusFour_ne hs)).symm pointZero

theorem map_eqToHom_comp {A D : PositiveTorus} (h₁ : A = torusOne) (b : torusOne ⟶ torusOne)
    (h₂ : torusOne = D) (z : A.Point PosReal) :
    (PositiveTorus.pointsFunctor PosReal).map (eqToHom h₁ ≫ b ≫ eqToHom h₂) z =
      cast (congrArg (fun K => K.Point PosReal) h₂)
        ((PositiveTorus.pointsFunctor PosReal).map b
          (cast (congrArg (fun K => K.Point PosReal) h₁) z)) := by
  subst h₁ h₂
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

theorem pointOneEquiv_rotHom (m : Fin 4) (y : torusOne.Point PosReal) :
    ((pointOneEquiv ((PositiveTorus.pointsFunctor PosReal).map (rotHom m) y) : PosReal) : ℝ) =
      if Even m.val then ((pointOneEquiv y : PosReal) : ℝ)
      else ((pointOneEquiv y : PosReal) : ℝ)⁻¹ := by
  unfold rotHom
  split_ifs
  · rfl
  · exact invHom_X y

theorem realPointsFour_res {s t : Finset (Fin 4)} (f : s → t) (hf : Function.Injective f)
    (hf' : ∀ a b c, sbtw a b c → sbtw (f a) (f b) (f c)) (x : (torusFour t).Point PosReal) :
    (realPointsFour s ((PositiveTorus.pointsFunctor _).map (resFour f hf) x)).1 =
      configurationSpace.comap f (realPointsFour t x).1 := by
  by_cases hs : s = Finset.univ
  · have ht := eq_univ_of_injective hs f hf
    subst hs ht
    have hrot := rotation_of_cyclic rfl rfl f hf'
    set m := (f ⟨0, Finset.mem_univ 0⟩).1
    unfold realPointsFour resFour
    simp only [↓reduceDIte]
    rw [map_eqToHom_comp]
    simp only [Equiv.trans_apply, Equiv.cast_apply, Equiv.ofBijective_apply]
    set y := cast (congrArg (fun H => H.Point PosReal) (torusFour_univ rfl)) x
    have hm := pointOneEquiv_rotHom m y
    set r := pointOneEquiv y
    set r' := pointOneEquiv ((PositiveTorus.pointsFunctor PosReal).map (rotHom m) y)
    obtain ⟨g, hg⟩ := beta_rotate m.val r.2
    refine (mk_eq_mk_iff _ _).2 ⟨g, funext fun a => ?_⟩
    simp only [Pi.smul_apply, Function.comp_apply]
    rw [hrot a, ← Fin.cast_val_eq_self m, hg]
    congr 1
    rw [← hm]
    exact congrArg (fun w => ((pointOneEquiv w : PosReal) : ℝ)) (cast_cast_eq _ _ _).symm
  · have := subsingleton_conf hs
    have hmem : configurationSpace.comap f (realPointsFour t x).1 ∈
        positiveMapConfigurations 1 s := by
      obtain ⟨β, hβ, e⟩ := (realPointsFour t x).2
      rw [← e]
      exact ⟨β ∘ f, isPositiveMap_comp hβ f hf hf', rfl⟩
    exact congrArg Subtype.val (Subsingleton.elim (realPointsFour s _) ⟨_, hmem⟩)

/-- The configuration functor of `SL_2` on the cyclic set `ℤ/4 = Fin 4` (FG §6.8, eq. (6.18)):
`Conf_{ℤ/4}(B)` has the positive chart `𝔾_m¹` whose coordinate `X` is the cross-ratio `r` of
`(∞, 0, 1, 1 + r)`; `Conf_s(B)` for `s ⊊ ℤ/4` is a point with chart `𝔾_m⁰`; `Res` along a rotation
by `m` is `X ↦ X^{(-1)^m}`, `Res` to a proper subset is the map to the point; and
`Conf_s(B)(ℝ>0) = Conf⁺_s(B)`: every positive configuration of four flags of `SL_2(ℝ)` is the
class of `(∞, 0, 1, 1 + r)` for exactly one `r > 0`.
Catalogue: qt-con-restriction-map-and-the-configuration-functor-on-finite-cycl. -/
def fourPointConfigurationFunctor_prepWitness : FlagConfigurationFunctor 1 (Fin 4) where
  torus := torusFour
  res f hf _ := resFour f hf
  res_id s := resFour_id s
  res_comp f g hf _ hg hg' := resFour_comp f g hf hg hg'
  realPoints := realPointsFour
  realPoints_res f hf hf' x := realPointsFour_res f hf hf' x

/-- The witness is non-degenerate: its chart of `Conf_{ℤ/4}(B)` is the rank-one torus `𝔾_m¹`,
whose `ℝ>0`-points are all of `ℝ>0` (the cross-ratio), not a point.
Catalogue: qt-con-restriction-map-and-the-configuration-functor-on-finite-cycl. -/
theorem fourPointConfigurationFunctor_prepWitness_torus_univ :
    fourPointConfigurationFunctor_prepWitness.torus Finset.univ = torusOne :=
  torusFour_univ rfl

/-- `Conf_{ℤ/4}(B)(ℝ>0)` of the witness has two distinct points (`r = 1` and `r = 2`), so the
structure is not the degenerate all-points model.
Catalogue: qt-con-restriction-map-and-the-configuration-functor-on-finite-cycl. -/
theorem fourPointConfigurationFunctor_prepWitness_nontrivial :
    Nontrivial ((fourPointConfigurationFunctor_prepWitness.torus Finset.univ).Point PosReal) := by
  rw [fourPointConfigurationFunctor_prepWitness_torus_univ]
  exact ⟨⟨pointOneEquiv.symm ⟨1, one_pos⟩, pointOneEquiv.symm ⟨2, two_pos⟩, fun h => by
    have := congrArg (fun l => ((pointOneEquiv l : PosReal) : ℝ)) h
    simp at this⟩⟩

end FourPoint

end Matrix.SpecialLinearGroup.FourPointPrep

